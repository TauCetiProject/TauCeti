/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.LieAlgebroid.Tangent
public import TauCeti.Geometry.Manifold.Multivector.Bivector
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Contract
public import TauCeti.LinearAlgebra.Alternating.Schouten
import Mathlib.Data.Fin.Tuple.Reflection
import TauCeti.Data.Fin.VecNotation
import TauCeti.LinearAlgebra.Alternating.Basic
import TauCeti.LinearAlgebra.Alternating.OfCyclic
import TauCeti.LinearAlgebra.BilinearMap.Multilinear

/-!
# The Schouten bracket of multivector fields and Poisson bivector fields

The Schouten bracket of a `p`-vector field `P` and a `q`-vector field `Q` on a finite-dimensional
Hausdorff real manifold `M` is the `(p + q - 1)`-vector field `[P, Q]`
(`TauCeti.MultivectorField.schoutenBracket`) whose multiderivation is the Schouten bracket of the
multiderivations `(f₁, …, fₖ) ↦ P(df₁, …, dfₖ)` of `P` and `Q`
(`TauCeti.MultivectorField.multiderivation_schoutenBracket`, `AlternatingMap.schoutenBracket`). It
is characterized by its values in degree zero, `[X, f] = X(f)`, `[f, X] = -X(f)` and `[f, g] = 0`
for a vector field `X` and functions `f` and `g`, and by the rule
`ι_{df} [P, Q] = [ι_{df} P, Q] + (-1)^(p + 1) [P, ι_{df} Q]` for the interior product with `df`,
which vanishes in degree zero (`TauCeti.MultivectorField.interior_schoutenBracket`).
The value of this bracket of multiderivations at a point only depends on the differentials of the
functions there, so it defines a multivector field, without assuming the manifold boundaryless.

The bracket is `ℝ`-bilinear (`TauCeti.MultivectorField.add_schoutenBracket` and its companions)
and graded antisymmetric, `[P, Q] = -(-1)^((p + 1)(q + 1)) [Q, P]`
(`TauCeti.MultivectorField.schoutenBracket_comm`). In low degrees:

* `[X, f] = X(f)` for a vector field `X` and a function `f`
  (`TauCeti.MultivectorField.degreeZeroEquiv_schoutenBracket_one_zero`), and `[f, X] = -X(f)`
  (`TauCeti.MultivectorField.degreeZeroEquiv_schoutenBracket_zero_one`);
* `[f, g] = 0` for functions `f` and `g`
  (`TauCeti.MultivectorField.schoutenBracket_zero_zero`);
* `[X, Y]` is the Lie bracket `VectorField.mlieBracket` of vector fields
  (`TauCeti.MultivectorField.degreeOneEquiv_schoutenBracket_one_one_apply`);
* `[π, f] = -π♯df` for a bivector field `π`
  (`TauCeti.MultivectorField.degreeOneEquiv_schoutenBracket_two_zero`), where `♯` is the sharp map
  of `TauCeti.MultivectorField.sharp`.

For two bivector fields `π` and `σ`, the trivector field `[π, σ]` takes three covector fields `α`,
`β`, `γ` to the cyclic sum over `(α, β, γ)` of

`α([π♯β, σ♯γ] + [σ♯β, π♯γ]) - (π♯α)(σ(β, γ)) - (σ♯α)(π(β, γ))`

(`TauCeti.MultivectorField.schoutenBracket_apply`), where `[·, ·]` is the Lie bracket of vector
fields and `(π♯α)(f)` is the derivative of `f` along `π♯α`. On the differentials of smooth
functions it is computed by the brackets of functions `{f, g} = π(df, dg)`
(`TauCeti.MultivectorField.poissonBracket`):

* `[π, σ](df, dg, dh)` is the cyclic sum over `(f, g, h)` of `{f, {g, h}_σ}_π + {f, {g, h}_π}_σ`
  (`TauCeti.MultivectorField.evalAlternating_schoutenBracket_mvfderivDerivation`);
* in particular `[π, π](df, dg, dh) = 2 ({f, {g, h}} + {g, {h, f}} + {h, {f, g}})`
  (`TauCeti.MultivectorField.evalAlternating_schoutenBracket_self_mvfderivDerivation`), so in
  coordinates `[π, π]^{ijk} = 2 Σ_l (π^{il} ∂_l π^{jk} + cyclic)`.

A bivector field is *Poisson* when `[π, π] = 0` (`TauCeti.MultivectorField.IsPoisson`). Since any
covectors at a point are differentials of smooth functions, this happens exactly when its bracket
satisfies the Jacobi identity (`TauCeti.MultivectorField.isPoisson_iff_jacobi`). Every bivector
field on a manifold of dimension at most two is Poisson
(`TauCeti.MultivectorField.isPoisson_of_finrank_le_two`), and so is the zero bivector field.

## Implementation notes

The value at a point of the bracket of the multiderivations of `P` and `Q` only depends on the
differentials of the functions there, by induction on its degree. In degree one it is `[π, g]`,
`[X, Y]` or `[g, π]` for a bivector field `π`, vector fields `X`, `Y` and a function `g`, and these
are computed pointwise. In higher degree, fixing the first argument `f` gives brackets of the
interior products of `P` and `Q` with `df`, which are again multiderivations of multivector fields,
and the alternation moves any other argument to the front. The bracket of two bivector fields is
then compared with the trilinear form on covector fields that gives its covector formula, on
differentials of smooth functions.

## References

* M. Crainic, R. L. Fernandes, I. Marcut, *Lectures on Poisson Geometry*, Graduate Studies in
  Mathematics 217, American Mathematical Society (2021), Chapter 2 (the Schouten bracket,
  Theorem 2.8, and Poisson bivectors).
* I. Vaisman, *Lectures on the Geometry of Poisson Manifolds*, Progress in Mathematics 118,
  Birkhäuser (1994), Chapter 1.
-/

public section

noncomputable section

open Manifold VectorField
open scoped ContDiff

namespace TauCeti.MultivectorField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

local notation "Ω¹" => Cₛ^∞⟮I; E →L[ℝ] ℝ, fun x : M ↦ TangentSpace I x →L[ℝ] ℝ⟯
local notation "𝔛" => Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯

/-! ### Auxiliary operations on covector fields -/

/-- `β(π♯α) = π(α, β)`. -/
private theorem contractSection_sharp (π : MultivectorField I M 2) (α β : Ω¹) :
    contractSection β.contMDiff (π.sharp α) = π.evalAlternating ![α, β] := by
  ext x
  simp only [contractSection_apply, apply_sharp_apply, ContMDiffSection.evalAlternating_apply]
  congr 1
  exact (Matrix.comp_vec2 (fun s : Ω¹ ↦ s x) α β).symm

/-- The differential `df` pairs with a vector field `X` to the derivative `X f`. -/
private theorem contractSection_mvfderivDerivation (f : C^∞⟮I, M; ℝ⟯) (X : 𝔛) :
    contractSection (mvfderivDerivation I M f).contMDiff X =
      (LieAlgebroid.tangent I M).anchorDeriv X f := by
  ext x; simp

/-- The derivative of `g` along `π♯df` is the bracket `{f, g}`. -/
theorem anchorDeriv_sharp_mvfderivDerivation (π : MultivectorField I M 2)
    (f g : C^∞⟮I, M; ℝ⟯) :
    (LieAlgebroid.tangent I M).anchorDeriv (π.sharp (mvfderivDerivation I M f)) g =
      π.poissonBracket f g := by
  ext x
  rw [LieAlgebroid.anchorDeriv_apply, LieAlgebroid.tangent_anchor_apply,
    poissonBracket_apply_eq_mvfderiv_sharp]

/-! ### The trilinear form of the Schouten bracket -/

/-- One of the three cyclic blocks of the Schouten bracket of `π` and `σ` on covector fields:
`α([π♯β, σ♯γ] + [σ♯β, π♯γ]) - (π♯α)(σ(β, γ)) - (σ♯α)(π(β, γ))`. -/
private def schoutenTerm (π σ : MultivectorField I M 2) (α β γ : Ω¹) : C^∞⟮I, M; ℝ⟯ :=
  contractSection α.contMDiff ((LieAlgebroid.tangent I M).bracket (π.sharp β) (σ.sharp γ)) +
    contractSection α.contMDiff ((LieAlgebroid.tangent I M).bracket (σ.sharp β) (π.sharp γ)) -
    (LieAlgebroid.tangent I M).anchorDeriv (π.sharp α) (σ.evalAlternating ![β, γ]) -
    (LieAlgebroid.tangent I M).anchorDeriv (σ.sharp α) (π.evalAlternating ![β, γ])

/-- The Schouten bracket of `π` and `σ` on three covector fields, the cyclic sum of
`schoutenTerm`. -/
private def schoutenFun (π σ : MultivectorField I M 2) (α β γ : Ω¹) : C^∞⟮I, M; ℝ⟯ :=
  schoutenTerm π σ α β γ + schoutenTerm π σ β γ α + schoutenTerm π σ γ α β

private theorem schoutenFun_rotate (π σ : MultivectorField I M 2) (α β γ : Ω¹) :
    schoutenFun π σ α β γ = schoutenFun π σ β γ α := by
  simp only [schoutenFun]
  abel

private theorem schoutenFun_add_left (π σ : MultivectorField I M 2) (α α' β γ : Ω¹) :
    schoutenFun π σ (α + α') β γ = schoutenFun π σ α β γ + schoutenFun π σ α' β γ := by
  simp only [schoutenFun, schoutenTerm, map_add, LinearMap.add_apply, contractSection_add,
    contractSection_add_left, AlternatingMap.map_vecCons_add, AlternatingMap.map_vecCons_add_right,
    LieAlgebroid.anchorDeriv_add_left, LieAlgebroid.anchorDeriv_add_right]
  abel

private theorem schoutenFun_smul_left (π σ : MultivectorField I M 2) (u : C^∞⟮I, M; ℝ⟯)
    (α β γ : Ω¹) : schoutenFun π σ (u • α) β γ = u * schoutenFun π σ α β γ := by
  -- Expanding by the Leibniz rules, the terms differentiating `u` cancel in pairs by the
  -- antisymmetry of `π` and `σ`.
  simp only [schoutenFun, schoutenTerm, map_smul, LieAlgebroid.bracket_smul_right,
    LieAlgebroid.bracket_smul_left, contractSection_add, contractSection_sub, contractSection_smul,
    contractSection_smul_left, contractSection_sharp, AlternatingMap.map_vecCons_smul_right,
    AlternatingMap.map_vecCons_smul, smul_eq_mul, LieAlgebroid.anchorDeriv_smul_left,
    LieAlgebroid.anchorDeriv_mul_right]
  linear_combination
    (-(LieAlgebroid.tangent I M).anchorDeriv (π.sharp β) u) *
      σ.evalAlternating.map_vecCons_swap γ α +
    (-(LieAlgebroid.tangent I M).anchorDeriv (σ.sharp β) u) *
      π.evalAlternating.map_vecCons_swap γ α

private theorem schoutenFun_self_left (π σ : MultivectorField I M 2) (α γ : Ω¹) :
    schoutenFun π σ α α γ = 0 := by
  have hb (X Y : 𝔛) (β : Ω¹) :
      contractSection β.contMDiff ((LieAlgebroid.tangent I M).bracket X Y) =
        -contractSection β.contMDiff ((LieAlgebroid.tangent I M).bracket Y X) := by
    ext x; simp [(LieAlgebroid.tangent I M).bracket_swap X Y]
  simp only [schoutenFun, schoutenTerm, AlternatingMap.map_vecCons_self,
    LieAlgebroid.anchorDeriv_zero_right, AlternatingMap.map_vecCons_swap _ α γ,
    LieAlgebroid.anchorDeriv_neg_right, hb (π.sharp γ), hb (σ.sharp γ), hb (σ.sharp α) (π.sharp α)]
  ring

private theorem schoutenFun_smul_mid (π σ : MultivectorField I M 2) (u : C^∞⟮I, M; ℝ⟯)
    (α β γ : Ω¹) : schoutenFun π σ α (u • β) γ = u * schoutenFun π σ α β γ := by
  rw [schoutenFun_rotate, schoutenFun_smul_left, ← schoutenFun_rotate]

private theorem schoutenFun_smul_right (π σ : MultivectorField I M 2) (u : C^∞⟮I, M; ℝ⟯)
    (α β γ : Ω¹) : schoutenFun π σ α β (u • γ) = u * schoutenFun π σ α β γ := by
  rw [← schoutenFun_rotate, schoutenFun_smul_left, schoutenFun_rotate]

private theorem schoutenFun_add_mid (π σ : MultivectorField I M 2) (α β β' γ : Ω¹) :
    schoutenFun π σ α (β + β') γ = schoutenFun π σ α β γ + schoutenFun π σ α β' γ := by
  rw [schoutenFun_rotate π σ α, schoutenFun_add_left, ← schoutenFun_rotate π σ α,
    ← schoutenFun_rotate π σ α]

private theorem schoutenFun_add_right (π σ : MultivectorField I M 2) (α β γ γ' : Ω¹) :
    schoutenFun π σ α β (γ + γ') = schoutenFun π σ α β γ + schoutenFun π σ α β γ' := by
  rw [← schoutenFun_rotate π σ (γ + γ'), schoutenFun_add_left, schoutenFun_rotate π σ γ,
    schoutenFun_rotate π σ γ']

/-- The Schouten bracket of `π` and `σ` as a `C^∞(M)`-trilinear alternating map on covector
fields. -/
private def schoutenAlternating (π σ : MultivectorField I M 2) :
    Ω¹ [⋀^Fin 3]→ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯ where
  toFun v := schoutenFun π σ (v 0) (v 1) (v 2)
  map_update_add' := fun [_] v i a b ↦ by
    -- Work with the standard decidable equality on `Fin 3`, for which `simp` decides `i ≠ j`.
    obtain rfl : ‹DecidableEq (Fin 3)› = instDecidableEqFin 3 := Subsingleton.elim _ _
    fin_cases i <;>
      simp [schoutenFun_add_left, schoutenFun_add_mid, schoutenFun_add_right]
  map_update_smul' := fun [_] v i u a ↦ by
    obtain rfl : ‹DecidableEq (Fin 3)› = instDecidableEqFin 3 := Subsingleton.elim _ _
    fin_cases i <;>
      simp [schoutenFun_smul_left, schoutenFun_smul_mid, schoutenFun_smul_right]
  map_eq_zero_of_eq' _ _ _ hij hne :=
    apply_eq_zero_of_cyclic_of_apply_self (schoutenFun_rotate π σ) (schoutenFun_self_left π σ)
      hij hne

private theorem schoutenAlternating_apply (π σ : MultivectorField I M 2) (v : Fin 3 → Ω¹) :
    schoutenAlternating π σ v = schoutenFun π σ (v 0) (v 1) (v 2) :=
  (rfl)

/-! ### The Schouten bracket in all degrees -/

/-- The derivative of `g` along the vector field of a degree-one multivector field `X`. -/
private theorem multiderivation_one_eq_anchorDeriv (X : MultivectorField I M 1)
    (g : C^∞⟮I, M; ℝ⟯) :
    X.multiderivation ![g] = (LieAlgebroid.tangent I M).anchorDeriv (degreeOneEquiv I M X) g := by
  ext x
  rw [multiderivation_one_apply, LieAlgebroid.anchorDeriv_apply, LieAlgebroid.tangent_anchor_apply]

/-- The bracket of the multiderivations of two vector fields `X` and `Y` differentiates along their
Lie bracket. -/
private theorem schoutenBracket_one_one_multiderivation_apply (X Y : MultivectorField I M 1)
    (f : Fin 1 → C^∞⟮I, M; ℝ⟯) (x : M) :
    AlternatingMap.schoutenBracket 1 1 1 X.multiderivation Y.multiderivation f x =
      mvfderiv I (f 0) x
        (mlieBracket I (degreeOneEquiv I M X) (degreeOneEquiv I M Y) x) := by
  rw [AlternatingMap.schoutenBracket_one_one_apply, multiderivation_one_eq_anchorDeriv,
    multiderivation_one_eq_anchorDeriv, multiderivation_one_eq_anchorDeriv,
    multiderivation_one_eq_anchorDeriv, ← LieAlgebroid.tangent_anchorDeriv_bracket,
    LieAlgebroid.anchorDeriv_apply, LieAlgebroid.tangent_anchor_apply,
    LieAlgebroid.tangent_bracket_apply]

/-- In degree one, the values of the bracket of the multiderivations of multivector fields only
depend on the differentials of its arguments. -/
private theorem dependsOnMVFDeriv_schoutenBracket_one (p q : ℕ) (P : MultivectorField I M p)
    (Q : MultivectorField I M q) :
    (AlternatingMap.schoutenBracket 1 p q P.multiderivation
      Q.multiderivation).DependsOnMVFDeriv := by
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hpq :
      (p = 2 ∧ q = 0) ∨ (p = 1 ∧ q = 1) ∨ (p = 0 ∧ q = 2) ∨ p + q ≠ 1 + 1 := by omega
  · refine AlternatingMap.dependsOnMVFDeriv_iff.2 fun f f' x h ↦ ?_
    rw [AlternatingMap.schoutenBracket_two_zero_apply,
      AlternatingMap.schoutenBracket_two_zero_apply,
      ← poissonBracket_eq_multiderivation, ← poissonBracket_eq_multiderivation,
      poissonBracket_apply, poissonBracket_apply, h 0]
  · refine AlternatingMap.dependsOnMVFDeriv_iff.2 fun f f' x h ↦ ?_
    rw [schoutenBracket_one_one_multiderivation_apply,
      schoutenBracket_one_one_multiderivation_apply, h 0]
  · refine AlternatingMap.dependsOnMVFDeriv_iff.2 fun f f' x h ↦ ?_
    rw [AlternatingMap.schoutenBracket_zero_two_apply,
      AlternatingMap.schoutenBracket_zero_two_apply,
      ← poissonBracket_eq_multiderivation, ← poissonBracket_eq_multiderivation,
      poissonBracket_apply, poissonBracket_apply, h 0]
  · rw [AlternatingMap.schoutenBracket_eq_zero_of_ne hpq, LinearMap.zero_apply,
      LinearMap.zero_apply]
    exact .zero

/-- **The values of the Schouten bracket of multiderivations of multivector fields only depend on
the differentials of its arguments.** Fixing the first argument `f` of the bracket gives brackets of
the interior products with `df`, which are again multiderivations of multivector fields. -/
private theorem dependsOnMVFDeriv_schoutenBracket (n p q : ℕ) (P : MultivectorField I M p)
    (Q : MultivectorField I M q) :
    (AlternatingMap.schoutenBracket n p q P.multiderivation
      Q.multiderivation).DependsOnMVFDeriv := by
  induction n generalizing p q with
  | zero =>
    exact AlternatingMap.dependsOnMVFDeriv_iff.2 fun f f' x _ ↦ by rw [Subsingleton.elim f f']
  | succ n ih =>
    rcases n with _ | n
    · exact dependsOnMVFDeriv_schoutenBracket_one p q P Q
    refine AlternatingMap.dependsOnMVFDeriv_of_curryLeft fun a ↦ ?_
    rcases p with _ | p <;> rcases q with _ | q
    · rw [AlternatingMap.schoutenBracket_zero_zero, LinearMap.zero_apply, LinearMap.zero_apply,
        AlternatingMap.curryLeft_zero]
      exact .zero
    · rw [AlternatingMap.curryLeft_schoutenBracket_zero_left, curryLeft_multiderivation]
      exact (ih _ _ _ _).neg
    · rw [AlternatingMap.curryLeft_schoutenBracket_zero_right, curryLeft_multiderivation]
      exact ih _ _ _ _
    · rw [AlternatingMap.curryLeft_schoutenBracket, curryLeft_multiderivation,
        curryLeft_multiderivation]
      exact (ih _ _ _ _).add ((ih _ _ _ _).smul _)

variable [T2Space M]

/-- The **Schouten bracket** `[P, Q]` of a `p`-vector field `P` and a `q`-vector field `Q`, a
`(p + q - 1)`-vector field. Its multiderivation is the Schouten bracket of the multiderivations
of `P` and `Q` (`TauCeti.MultivectorField.multiderivation_schoutenBracket`): it is determined by
`[X, f] = X(f)`, `[f, X] = -X(f)` and `[f, g] = 0` for a vector field `X` and functions `f` and `g`,
and by the rule `ι_{df} [P, Q] = [ι_{df} P, Q] + (-1)^(p + 1) [P, ι_{df} Q]`, where `ι_{df}`
vanishes in degree zero. -/
def schoutenBracket {p q : ℕ} (P : MultivectorField I M p) (Q : MultivectorField I M q) :
    MultivectorField I M (p + q - 1) :=
  (AlternatingMap.schoutenBracket (p + q - 1) p q P.multiderivation
    Q.multiderivation).toMultivectorFieldOfDependsOnMVFDeriv
    (dependsOnMVFDeriv_schoutenBracket (p + q - 1) p q P Q)

/-- The multiderivation of the Schouten bracket `[P, Q]` is the Schouten bracket of the
multiderivations of `P` and `Q`. -/
@[simp]
theorem multiderivation_schoutenBracket {p q : ℕ} (P : MultivectorField I M p)
    (Q : MultivectorField I M q) :
    (P.schoutenBracket Q).multiderivation =
      AlternatingMap.schoutenBracket (p + q - 1) p q P.multiderivation Q.multiderivation :=
  multiderivation_toMultivectorFieldOfDependsOnMVFDeriv _

/-- The multiderivation of the Schouten bracket `[P, Q]`, transported to a degree `n` equal to
`p + q - 1`, is the Schouten bracket of the multiderivations in `n` arguments. -/
theorem multiderivation_cast_schoutenBracket {n p q : ℕ} (h : p + q - 1 = n)
    (P : MultivectorField I M p) (Q : MultivectorField I M q) :
    (LinearEquiv.cast (R := ℝ) (M := MultivectorField I M) h
        (P.schoutenBracket Q)).multiderivation =
      AlternatingMap.schoutenBracket n p q P.multiderivation Q.multiderivation := by
  subst h
  simp

section Bilinear

variable {p q : ℕ} (P P' : MultivectorField I M p) (Q Q' : MultivectorField I M q)

@[simp]
theorem zero_schoutenBracket : (0 : MultivectorField I M p).schoutenBracket Q = 0 :=
  multiderivation_injective (by simp)

@[simp]
theorem schoutenBracket_zero : P.schoutenBracket (0 : MultivectorField I M q) = 0 :=
  multiderivation_injective (by simp)

@[simp]
theorem add_schoutenBracket :
    (P + P').schoutenBracket Q = P.schoutenBracket Q + P'.schoutenBracket Q :=
  multiderivation_injective (by simp)

@[simp]
theorem schoutenBracket_add :
    P.schoutenBracket (Q + Q') = P.schoutenBracket Q + P.schoutenBracket Q' :=
  multiderivation_injective (by simp)

@[simp]
theorem neg_schoutenBracket : (-P).schoutenBracket Q = -P.schoutenBracket Q :=
  multiderivation_injective (by simp)

@[simp]
theorem schoutenBracket_neg : P.schoutenBracket (-Q) = -P.schoutenBracket Q :=
  multiderivation_injective (by simp)

@[simp]
theorem sub_schoutenBracket :
    (P - P').schoutenBracket Q = P.schoutenBracket Q - P'.schoutenBracket Q :=
  multiderivation_injective (by simp)

@[simp]
theorem schoutenBracket_sub :
    P.schoutenBracket (Q - Q') = P.schoutenBracket Q - P.schoutenBracket Q' :=
  multiderivation_injective (by simp)

@[simp]
theorem const_smul_schoutenBracket (c : ℝ) : (c • P).schoutenBracket Q = c • P.schoutenBracket Q :=
  multiderivation_injective (by simp)

@[simp]
theorem schoutenBracket_const_smul (c : ℝ) : P.schoutenBracket (c • Q) = c • P.schoutenBracket Q :=
  multiderivation_injective (by simp)

end Bilinear

/-- **Graded antisymmetry of the Schouten bracket.** For a `p`-vector field `P` and a `q`-vector
field `Q`, `[P, Q] = -(-1)^((p + 1)(q + 1)) [Q, P]`, where `[Q, P]` is transported from
degree `q + p - 1` to degree `p + q - 1`. -/
theorem schoutenBracket_comm {p q : ℕ} (P : MultivectorField I M p) (Q : MultivectorField I M q) :
    P.schoutenBracket Q = -(-1 : ℝ) ^ ((p + 1) * (q + 1)) •
      LinearEquiv.cast (R := ℝ) (M := MultivectorField I M) (congrArg (· - 1) (Nat.add_comm q p))
        (Q.schoutenBracket P) := by
  refine multiderivation_injective ?_
  rw [multiderivation_const_smul, multiderivation_cast_schoutenBracket,
    multiderivation_schoutenBracket, AlternatingMap.schoutenBracket_comm]

/-! ### The insertion rule -/

/-- **The insertion rule for the Schouten bracket.** For a `(p + 1)`-vector field `P`, a
`(q + 1)`-vector field `Q` and a function `f`,
`ι_{df} [P, Q] = [ι_{df} P, Q] + (-1)^p [P, ι_{df} Q]`, the brackets being transported to degrees
`p + q + 1` and `p + q`. -/
theorem interior_schoutenBracket {p q : ℕ} (P : MultivectorField I M (p + 1))
    (Q : MultivectorField I M (q + 1)) (f : C^∞⟮I, M; ℝ⟯) :
    (LinearEquiv.cast (R := ℝ) (M := MultivectorField I M)
        (show p + 1 + (q + 1) - 1 = p + q + 1 by omega) (P.schoutenBracket Q)).interior
          (mvfderivDerivation I M f) =
      LinearEquiv.cast (R := ℝ) (M := MultivectorField I M)
          (show p + (q + 1) - 1 = p + q by omega)
          (schoutenBracket (P.interior (mvfderivDerivation I M f)) Q) +
        (-1 : ℝ) ^ p • LinearEquiv.cast (R := ℝ) (M := MultivectorField I M)
          (show p + 1 + q - 1 = p + q by omega)
          (P.schoutenBracket (Q.interior (mvfderivDerivation I M f))) := by
  refine multiderivation_injective ?_
  rw [← curryLeft_multiderivation, multiderivation_add, multiderivation_const_smul,
    multiderivation_cast_schoutenBracket, multiderivation_cast_schoutenBracket,
    multiderivation_cast_schoutenBracket, AlternatingMap.curryLeft_schoutenBracket,
    curryLeft_multiderivation, curryLeft_multiderivation]

/-- The insertion rule for a function `g` on the left: `ι_{df} [g, Q] = -[g, ι_{df} Q]` for a
`(q + 2)`-vector field `Q`, the brackets being transported to degrees `q + 1` and `q`. -/
theorem interior_schoutenBracket_zero_left {q : ℕ} (g : MultivectorField I M 0)
    (Q : MultivectorField I M (q + 2)) (f : C^∞⟮I, M; ℝ⟯) :
    (LinearEquiv.cast (R := ℝ) (M := MultivectorField I M)
        (show 0 + (q + 2) - 1 = q + 1 by omega) (g.schoutenBracket Q)).interior
          (mvfderivDerivation I M f) =
      -LinearEquiv.cast (R := ℝ) (M := MultivectorField I M)
        (show 0 + (q + 1) - 1 = q by omega)
        (g.schoutenBracket (Q.interior (mvfderivDerivation I M f))) := by
  refine multiderivation_injective ?_
  rw [← curryLeft_multiderivation, multiderivation_neg, multiderivation_cast_schoutenBracket,
    multiderivation_cast_schoutenBracket, AlternatingMap.curryLeft_schoutenBracket_zero_left,
    curryLeft_multiderivation]

/-- The insertion rule for a function `g` on the right: `ι_{df} [P, g] = [ι_{df} P, g]` for a
`(p + 2)`-vector field `P`, the brackets being transported to degrees `p + 1` and `p`. -/
theorem interior_schoutenBracket_zero_right {p : ℕ} (P : MultivectorField I M (p + 2))
    (g : MultivectorField I M 0) (f : C^∞⟮I, M; ℝ⟯) :
    (LinearEquiv.cast (R := ℝ) (M := MultivectorField I M)
        (show p + 2 + 0 - 1 = p + 1 by omega) (P.schoutenBracket g)).interior
          (mvfderivDerivation I M f) =
      LinearEquiv.cast (R := ℝ) (M := MultivectorField I M)
        (show p + 1 + 0 - 1 = p by omega)
        (schoutenBracket (P.interior (mvfderivDerivation I M f)) g) := by
  refine multiderivation_injective ?_
  rw [← curryLeft_multiderivation, multiderivation_cast_schoutenBracket,
    multiderivation_cast_schoutenBracket, AlternatingMap.curryLeft_schoutenBracket_zero_right,
    curryLeft_multiderivation]

/-! ### The Schouten bracket in low degrees -/

/-- The Schouten bracket `[X, f]` of a vector field `X` and a function `f` is the derivative
`X(f)`. -/
@[simp]
theorem degreeZeroEquiv_schoutenBracket_one_zero (X : MultivectorField I M 1)
    (f : MultivectorField I M 0) :
    degreeZeroEquiv I M (X.schoutenBracket f) =
      vectorFieldDerivation (degreeOneEquiv I M X) (degreeZeroEquiv I M f) := by
  ext x
  rw [← multiderivation_eq_degreeZeroEquiv _ ![], multiderivation_schoutenBracket,
    AlternatingMap.schoutenBracket_one_zero_apply, multiderivation_eq_degreeZeroEquiv,
    multiderivation_one_apply, ContMDiffSection.vectorFieldDerivation_apply_apply]

/-- The Schouten bracket `[f, X]` of a function `f` and a vector field `X` is `-X(f)`, the negative
of the derivative of `f` along `X`. -/
@[simp]
theorem degreeZeroEquiv_schoutenBracket_zero_one (f : MultivectorField I M 0)
    (X : MultivectorField I M 1) :
    degreeZeroEquiv I M (f.schoutenBracket X) =
      -vectorFieldDerivation (degreeOneEquiv I M X) (degreeZeroEquiv I M f) := by
  ext x
  rw [← multiderivation_eq_degreeZeroEquiv _ ![], multiderivation_schoutenBracket,
    AlternatingMap.schoutenBracket_zero_one_apply, multiderivation_eq_degreeZeroEquiv,
    ContMDiffMap.coe_neg, ContMDiffMap.coe_neg, Pi.neg_apply, Pi.neg_apply,
    multiderivation_one_apply, ContMDiffSection.vectorFieldDerivation_apply_apply]

/-- The Schouten bracket `[f, g]` of two functions `f` and `g` vanishes. -/
@[simp]
theorem schoutenBracket_zero_zero (f g : MultivectorField I M 0) : f.schoutenBracket g = 0 :=
  multiderivation_injective (by simp)

/-- The Schouten bracket `[X, Y]` of vector fields `X` and `Y` is their Lie bracket. -/
@[simp]
theorem degreeOneEquiv_schoutenBracket_one_one_apply (X Y : MultivectorField I M 1) (x : M) :
    degreeOneEquiv I M (X.schoutenBracket Y) x =
      mlieBracket I (degreeOneEquiv I M X) (degreeOneEquiv I M Y) x := by
  rw [← LieAlgebroid.tangent_bracket_apply]
  refine congr($(degreeOneEquiv_eq_of_multiderivation _ _ fun g x ↦ ?_) x)
  rw [multiderivation_schoutenBracket, schoutenBracket_one_one_multiderivation_apply,
    LieAlgebroid.tangent_bracket_apply, Matrix.cons_val_zero]

/-- The Schouten bracket `[π, f]` of a bivector field `π` and a function `f` is the vector field
`-π♯df`. -/
@[simp]
theorem degreeOneEquiv_schoutenBracket_two_zero (π : MultivectorField I M 2)
    (f : MultivectorField I M 0) :
    degreeOneEquiv I M (π.schoutenBracket f) =
      -π.sharp (mvfderivDerivation I M (degreeZeroEquiv I M f)) := by
  refine degreeOneEquiv_eq_of_multiderivation _ _ fun g x ↦ ?_
  rw [multiderivation_schoutenBracket, AlternatingMap.schoutenBracket_two_zero_apply,
    multiderivation_eq_degreeZeroEquiv, ← poissonBracket_eq_multiderivation, ← poissonBracket_skew,
    ContMDiffMap.coe_neg, Pi.neg_apply, poissonBracket_apply_eq_mvfderiv_sharp]
  simp

/-! ### The Schouten bracket of two bivector fields -/

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- On smooth functions `f`, `g`, `h`, the bracket of the multiderivations of
bivector fields `π` and `σ` is the cyclic sum of `{f, {g, h}_σ}_π + {f, {g, h}_π}_σ`. -/
private theorem schoutenBracket_two_two_multiderivation_apply (π σ : MultivectorField I M 2)
    (f g h : C^∞⟮I, M; ℝ⟯) :
    AlternatingMap.schoutenBracket 3 2 2 π.multiderivation σ.multiderivation ![f, g, h] =
      π.poissonBracket f (σ.poissonBracket g h) + σ.poissonBracket f (π.poissonBracket g h) +
        (π.poissonBracket g (σ.poissonBracket h f) + σ.poissonBracket g (π.poissonBracket h f)) +
        (π.poissonBracket h (σ.poissonBracket f g) +
          σ.poissonBracket h (π.poissonBracket f g)) := by
  simp only [AlternatingMap.schoutenBracket_succ_succ_apply,
    AlternatingMap.schoutenBracket_zero_succ_apply, AlternatingMap.schoutenBracket_succ_zero_apply,
    AlternatingMap.schoutenBracket_one_zero_apply, AlternatingMap.schoutenBracket_zero_one_apply,
    AlternatingMap.curryLeft_apply_apply, Nat.reduceAdd, Fin.tail, Matrix.cons_val_zero,
    Matrix.cons_val_succ, pow_zero, pow_one, one_smul, neg_smul, neg_neg,
    ← poissonBracket_eq_multiderivation]
  rw [← poissonBracket_skew π h f, ← poissonBracket_skew σ h f, poissonBracket_neg_right,
    poissonBracket_neg_right]
  abel

/-- On a Hausdorff manifold, a trivector field is determined by its values on triples of
differentials of smooth functions. -/
private theorem eq_of_evalAlternating_three_mvfderivDerivation_eq {P Q : MultivectorField I M 3}
    (h : ∀ f g h : C^∞⟮I, M; ℝ⟯,
      P.evalAlternating ![mvfderivDerivation I M f, mvfderivDerivation I M g,
          mvfderivDerivation I M h] =
        Q.evalAlternating ![mvfderivDerivation I M f, mvfderivDerivation I M g,
          mvfderivDerivation I M h]) :
    P = Q :=
  eq_of_evalAlternating_mvfderivDerivation_eq fun v ↦ by
    have hv : (fun i ↦ mvfderivDerivation I M (v i)) =
        ![mvfderivDerivation I M (v 0), mvfderivDerivation I M (v 1),
          mvfderivDerivation I M (v 2)] :=
      (FinVec.etaExpand_eq _).symm
    rw [hv, h]

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem evalAlternating_mvfderivDerivation_vec3 (P : MultivectorField I M 3)
    (f g h : C^∞⟮I, M; ℝ⟯) :
    P.multiderivation ![f, g, h] = P.evalAlternating
      ![mvfderivDerivation I M f, mvfderivDerivation I M g, mvfderivDerivation I M h] := by
  rw [← evalAlternating_mvfderivDerivation]
  congr 1
  exact (FinVec.etaExpand_eq _).symm

omit [T2Space M] in
/-- On differentials, `schoutenFun π σ` is the cyclic sum of `{f, {g, h}_σ}_π + {f, {g, h}_π}_σ`. -/
private theorem schoutenFun_mvfderivDerivation (π σ : MultivectorField I M 2)
    (f g h : C^∞⟮I, M; ℝ⟯) :
    schoutenFun π σ (mvfderivDerivation I M f) (mvfderivDerivation I M g)
        (mvfderivDerivation I M h) =
      π.poissonBracket f (σ.poissonBracket g h) + σ.poissonBracket f (π.poissonBracket g h) +
        (π.poissonBracket g (σ.poissonBracket h f) + σ.poissonBracket g (π.poissonBracket h f)) +
        (π.poissonBracket h (σ.poissonBracket f g) +
          σ.poissonBracket h (π.poissonBracket f g)) := by
  -- Read `α([X, Y])` for `α = df` as `X (Y f) - Y (X f)`; the inner brackets come in the wrong
  -- order in half of the terms, which the antisymmetry of the bracket corrects.
  have key (π σ : MultivectorField I M 2) (a b c : C^∞⟮I, M; ℝ⟯) :
      π.poissonBracket a (σ.poissonBracket c b) = -π.poissonBracket a (σ.poissonBracket b c) := by
    rw [← poissonBracket_skew σ b c, poissonBracket_neg_right, neg_neg]
  simp only [schoutenFun, schoutenTerm, contractSection_mvfderivDerivation,
    LieAlgebroid.tangent_anchorDeriv_bracket, anchorDeriv_sharp_mvfderivDerivation,
    ← poissonBracket_def]
  rw [key σ π h f g, key π σ h f g, key σ π f g h, key π σ f g h, key σ π g h f, key π σ g h f]
  ring

/-- The Schouten bracket of two bivector fields is the trivector field of the trilinear form
`schoutenAlternating`: both agree on differentials of smooth functions. -/
private theorem schoutenBracket_eq_ofAlternating (π σ : MultivectorField I M 2) :
    π.schoutenBracket σ = ContMDiffSection.ofAlternating (schoutenAlternating π σ) :=
  eq_of_evalAlternating_three_mvfderivDerivation_eq fun f g h ↦ by
    rw [← evalAlternating_mvfderivDerivation_vec3, multiderivation_schoutenBracket,
      schoutenBracket_two_two_multiderivation_apply,
      ContMDiffSection.evalAlternating_ofAlternating, schoutenAlternating_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    rw [schoutenFun_mvfderivDerivation]

private theorem evalAlternating_schoutenBracket (π σ : MultivectorField I M 2) (α β γ : Ω¹) :
    (π.schoutenBracket σ).evalAlternating ![α, β, γ] = schoutenFun π σ α β γ := by
  rw [schoutenBracket_eq_ofAlternating, ContMDiffSection.evalAlternating_ofAlternating,
    schoutenAlternating_apply]
  simp

/-- **The Schouten bracket of two bivector fields on covector fields.** At `x`, `[π, σ]` takes the
values of the covector fields `α`, `β`, `γ` to the cyclic sum over `(α, β, γ)` of
`α([π♯β, σ♯γ] + [σ♯β, π♯γ]) - (π♯α)(σ(β, γ)) - (σ♯α)(π(β, γ))`. -/
theorem schoutenBracket_apply (π σ : MultivectorField I M 2) (α β γ : Ω¹) (x : M) :
    π.schoutenBracket σ x ![α x, β x, γ x] =
      (α x (mlieBracket I (π.sharp β) (σ.sharp γ) x + mlieBracket I (σ.sharp β) (π.sharp γ) x) -
          mvfderiv I (σ.evalAlternating ![β, γ]) x (π.sharp α x) -
          mvfderiv I (π.evalAlternating ![β, γ]) x (σ.sharp α x)) +
        (β x (mlieBracket I (π.sharp γ) (σ.sharp α) x + mlieBracket I (σ.sharp γ) (π.sharp α) x) -
          mvfderiv I (σ.evalAlternating ![γ, α]) x (π.sharp β x) -
          mvfderiv I (π.evalAlternating ![γ, α]) x (σ.sharp β x)) +
        (γ x (mlieBracket I (π.sharp α) (σ.sharp β) x + mlieBracket I (σ.sharp α) (π.sharp β) x) -
          mvfderiv I (σ.evalAlternating ![α, β]) x (π.sharp γ x) -
          mvfderiv I (π.evalAlternating ![α, β]) x (σ.sharp γ x)) := by
  have hv : ![α x, β x, γ x] = fun i ↦ ![α, β, γ] i x :=
    (Matrix.comp_vec3 (fun s : Ω¹ ↦ s x) α β γ).symm
  rw [hv, ← ContMDiffSection.evalAlternating_apply, evalAlternating_schoutenBracket]
  simp only [schoutenFun, schoutenTerm, ContMDiffMap.coe_add, ContMDiffMap.coe_sub, Pi.add_apply,
    Pi.sub_apply, contractSection_apply, LieAlgebroid.tangent_bracket_apply,
    LieAlgebroid.anchorDeriv_apply, LieAlgebroid.tangent_anchor_apply, map_add]

/-- **The Schouten bracket of two bivector fields on differentials.** On the differentials of
smooth functions `f`, `g`, `h`, the Schouten bracket `[π, σ]` is the cyclic sum of
`{f, {g, h}_σ}_π + {f, {g, h}_π}_σ`. -/
theorem evalAlternating_schoutenBracket_mvfderivDerivation (π σ : MultivectorField I M 2)
    (f g h : C^∞⟮I, M; ℝ⟯) :
    (π.schoutenBracket σ).evalAlternating
        ![mvfderivDerivation I M f, mvfderivDerivation I M g, mvfderivDerivation I M h] =
      π.poissonBracket f (σ.poissonBracket g h) + σ.poissonBracket f (π.poissonBracket g h) +
        (π.poissonBracket g (σ.poissonBracket h f) + σ.poissonBracket g (π.poissonBracket h f)) +
        (π.poissonBracket h (σ.poissonBracket f g) +
          σ.poissonBracket h (π.poissonBracket f g)) := by
  rw [← evalAlternating_mvfderivDerivation_vec3, multiderivation_schoutenBracket,
    schoutenBracket_two_two_multiderivation_apply]

/-- On the differentials of `f`, `g`, `h`, the Schouten square `[π, π]` of a bivector field is
twice the Jacobiator `{f, {g, h}} + {g, {h, f}} + {h, {f, g}}` of its bracket. -/
theorem evalAlternating_schoutenBracket_self_mvfderivDerivation (π : MultivectorField I M 2)
    (f g h : C^∞⟮I, M; ℝ⟯) :
    (π.schoutenBracket π).evalAlternating
        ![mvfderivDerivation I M f, mvfderivDerivation I M g, mvfderivDerivation I M h] =
      (2 : ℝ) • (π.poissonBracket f (π.poissonBracket g h) +
        π.poissonBracket g (π.poissonBracket h f) + π.poissonBracket h (π.poissonBracket f g)) := by
  rw [evalAlternating_schoutenBracket_mvfderivDerivation, two_smul]
  abel

/-- The Schouten bracket of two bivector fields is symmetric. -/
theorem schoutenBracket_comm_two (π σ : MultivectorField I M 2) :
    π.schoutenBracket σ = σ.schoutenBracket π := by
  refine multiderivation_injective ?_
  rw [multiderivation_schoutenBracket, multiderivation_schoutenBracket,
    AlternatingMap.schoutenBracket_comm,
    show -(-1 : ℝ) ^ ((2 + 1) * (2 + 1)) = 1 by norm_num, one_smul]

/-! ### Poisson bivector fields -/

/-- A bivector field `π` is *Poisson* when its Schouten square `[π, π]` vanishes. On a Hausdorff
manifold this says that its bracket `{f, g} = π(df, dg)` satisfies the Jacobi identity
(`TauCeti.MultivectorField.isPoisson_iff_jacobi`). -/
def IsPoisson (π : MultivectorField I M 2) : Prop :=
  π.schoutenBracket π = 0

theorem isPoisson_iff_schoutenBracket_self_eq_zero (π : MultivectorField I M 2) :
    π.IsPoisson ↔ π.schoutenBracket π = 0 :=
  Iff.rfl

/-- **Poisson bivector fields are those whose bracket satisfies the Jacobi identity.** A bivector
field `π` on a Hausdorff manifold has `[π, π] = 0` exactly when
`{f, {g, h}} + {g, {h, f}} + {h, {f, g}} = 0` for all smooth functions `f`, `g`, `h`. -/
theorem isPoisson_iff_jacobi (π : MultivectorField I M 2) :
    π.IsPoisson ↔ ∀ f g h : C^∞⟮I, M; ℝ⟯,
      π.poissonBracket f (π.poissonBracket g h) + π.poissonBracket g (π.poissonBracket h f) +
        π.poissonBracket h (π.poissonBracket f g) = 0 := by
  constructor
  · intro hπ f g h
    ext x
    have hx := congr($(evalAlternating_schoutenBracket_self_mvfderivDerivation π f g h) x)
    rw [(isPoisson_iff_schoutenBracket_self_eq_zero π).1 hπ] at hx
    simp only [ContMDiffSection.evalAlternating_zero, _root_.zero_apply,
      ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul, ContMDiffMap.coe_zero,
      Pi.zero_apply] at hx ⊢
    linarith
  · intro hJ
    refine eq_of_evalAlternating_three_mvfderivDerivation_eq fun f g h ↦ ?_
    rw [evalAlternating_schoutenBracket_self_mvfderivDerivation, hJ]
    simp

/-- The bracket of a Poisson bivector field satisfies the Jacobi identity. -/
theorem IsPoisson.jacobi {π : MultivectorField I M 2} (hπ : π.IsPoisson) (f g h : C^∞⟮I, M; ℝ⟯) :
    π.poissonBracket f (π.poissonBracket g h) + π.poissonBracket g (π.poissonBracket h f) +
      π.poissonBracket h (π.poissonBracket f g) = 0 :=
  (isPoisson_iff_jacobi π).1 hπ f g h

/-- The zero bivector field is Poisson. -/
@[simp]
theorem isPoisson_zero : (0 : MultivectorField I M 2).IsPoisson :=
  zero_schoutenBracket 0

/-- On a manifold of dimension at most two, every bivector field is Poisson: its Schouten square
is a trivector field, which vanishes. -/
theorem isPoisson_of_finrank_le_two (π : MultivectorField I M 2)
    (hE : Module.finrank ℝ E ≤ 2) : π.IsPoisson :=
  eq_zero_of_finrank_lt _ (by omega)

end TauCeti.MultivectorField
