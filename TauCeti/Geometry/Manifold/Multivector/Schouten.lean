/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.LieAlgebroid.Tangent
public import TauCeti.Geometry.Manifold.Multivector.Bivector
import TauCeti.Geometry.Manifold.MFDeriv.Localized
import TauCeti.LinearAlgebra.Alternating.Basic
import TauCeti.LinearAlgebra.BilinearMap.Multilinear

/-!
# The Schouten bracket of bivector fields and Poisson bivector fields

The Schouten bracket of two bivector fields `π` and `σ` on a finite-dimensional Hausdorff real
manifold `M` is the trivector field `[π, σ]` (`TauCeti.MultivectorField.schoutenBracket`) whose
value on three covector fields `α`, `β`, `γ` is the cyclic sum over `(α, β, γ)` of

`α([π♯β, σ♯γ] + [σ♯β, π♯γ]) - (π♯α)(σ(β, γ)) - (σ♯α)(π(β, γ))`

(`TauCeti.MultivectorField.schoutenBracket_apply`), where `♯` is the sharp map of
`TauCeti.MultivectorField.sharp`, `[·, ·]` is the Lie bracket of vector fields and `(π♯α)(f)` is the
derivative of `f` along `π♯α`. Each term is only `ℝ`-linear in the covector fields, but the terms
differentiating a coefficient cancel by the antisymmetry of `π` and `σ`, so the cyclic sum is
`C^∞(M)`-trilinear and alternating, and it defines a smooth trivector field through
`ContMDiffSection.ofAlternating`. This is the component of the Schouten bracket of multivector
fields in bidegree `(2, 2)`: it is symmetric (`TauCeti.MultivectorField.schoutenBracket_comm`), as
graded antisymmetry `[P, Q] = -(-1)^((p-1)(q-1)) [Q, P]` requires in degrees `p = q = 2`. It is
`ℝ`-bilinear (`TauCeti.MultivectorField.add_schoutenBracket`,
`TauCeti.MultivectorField.const_smul_schoutenBracket` and their companions).

On the differentials of smooth functions it is computed by the brackets of functions
`{f, g} = π(df, dg)` (`TauCeti.MultivectorField.poissonBracket`):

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

/-- The smooth function `α(X)` pairing a covector field with a vector field. -/
private def pairing (α : Ω¹) (X : 𝔛) : C^∞⟮I, M; ℝ⟯ :=
  ((degreeOneEquiv I M).symm X).evalAlternating ![α]

@[simp]
private theorem pairing_apply (α : Ω¹) (X : 𝔛) (x : M) : pairing α X x = α x (X x) := by
  simp [pairing]

private theorem pairing_add_right (α : Ω¹) (X Y : 𝔛) :
    pairing α (X + Y) = pairing α X + pairing α Y := by
  ext x; simp

private theorem pairing_sub_right (α : Ω¹) (X Y : 𝔛) :
    pairing α (X - Y) = pairing α X - pairing α Y := by
  ext x; simp

private theorem pairing_smul_right (α : Ω¹) (u : C^∞⟮I, M; ℝ⟯) (X : 𝔛) :
    pairing α (u • X) = u * pairing α X := by
  ext x; simp

private theorem pairing_add_left (α β : Ω¹) (X : 𝔛) :
    pairing (α + β) X = pairing α X + pairing β X := by
  ext x; simp

private theorem pairing_smul_left (u : C^∞⟮I, M; ℝ⟯) (α : Ω¹) (X : 𝔛) :
    pairing (u • α) X = u * pairing α X := by
  ext x; simp

/-- `β(π♯α) = π(α, β)`. -/
private theorem pairing_sharp (π : MultivectorField I M 2) (α β : Ω¹) :
    pairing β (π.sharp α) = π.evalAlternating ![α, β] := by
  ext x
  simp only [pairing_apply, apply_sharp_apply, ContMDiffSection.evalAlternating_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The differential `df` pairs with a vector field `X` to the derivative `X f`. -/
private theorem pairing_mvfderivDerivation (f : C^∞⟮I, M; ℝ⟯) (X : 𝔛) :
    pairing (mvfderivDerivation I M f) X = (LieAlgebroid.tangent I M).anchorDeriv X f := by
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
  pairing α ((LieAlgebroid.tangent I M).bracket (π.sharp β) (σ.sharp γ)) +
    pairing α ((LieAlgebroid.tangent I M).bracket (σ.sharp β) (π.sharp γ)) -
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

private theorem schoutenFun_comm (π σ : MultivectorField I M 2) (α β γ : Ω¹) :
    schoutenFun π σ α β γ = schoutenFun σ π α β γ := by
  simp only [schoutenFun, schoutenTerm]
  abel

private theorem schoutenFun_add_left (π σ : MultivectorField I M 2) (α α' β γ : Ω¹) :
    schoutenFun π σ (α + α') β γ = schoutenFun π σ α β γ + schoutenFun π σ α' β γ := by
  simp only [schoutenFun, schoutenTerm, map_add, LinearMap.add_apply, pairing_add_right,
    pairing_add_left, AlternatingMap.map_vecCons_add, AlternatingMap.map_vecCons_add_right,
    LieAlgebroid.anchorDeriv_add_left, LieAlgebroid.anchorDeriv_add_right]
  abel

private theorem schoutenFun_smul_left (π σ : MultivectorField I M 2) (u : C^∞⟮I, M; ℝ⟯)
    (α β γ : Ω¹) : schoutenFun π σ (u • α) β γ = u * schoutenFun π σ α β γ := by
  -- Expanding by the Leibniz rules, the terms differentiating `u` cancel in pairs by the
  -- antisymmetry of `π` and `σ`.
  simp only [schoutenFun, schoutenTerm, map_smul, LieAlgebroid.bracket_smul_right,
    LieAlgebroid.bracket_smul_left, pairing_add_right, pairing_sub_right, pairing_smul_right,
    pairing_smul_left, pairing_sharp, AlternatingMap.map_vecCons_smul_right,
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
      pairing β ((LieAlgebroid.tangent I M).bracket X Y) =
        -pairing β ((LieAlgebroid.tangent I M).bracket Y X) := by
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
  map_eq_zero_of_eq' v i j hij hne := by
    fin_cases i <;> fin_cases j <;> simp only [Fin.reduceFinMk, Fin.isValue] at hij hne ⊢ <;>
      try contradiction
    · rw [hij, schoutenFun_self_left]
    · rw [hij, ← schoutenFun_rotate, schoutenFun_self_left]
    · rw [hij, schoutenFun_self_left]
    · rw [hij, schoutenFun_rotate, schoutenFun_self_left]
    · rw [hij, ← schoutenFun_rotate, schoutenFun_self_left]
    · rw [hij, schoutenFun_rotate, schoutenFun_self_left]

private theorem schoutenAlternating_apply (π σ : MultivectorField I M 2) (v : Fin 3 → Ω¹) :
    schoutenAlternating π σ v = schoutenFun π σ (v 0) (v 1) (v 2) :=
  (rfl)

/-! ### The Schouten bracket of two bivector fields -/

variable [T2Space M]

/-- The Schouten bracket `[π, σ]` of two bivector fields `π` and `σ`, a trivector field. On covector
fields `α`, `β`, `γ` it is the cyclic sum over `(α, β, γ)` of
`α([π♯β, σ♯γ] + [σ♯β, π♯γ]) - (π♯α)(σ(β, γ)) - (σ♯α)(π(β, γ))`
(`TauCeti.MultivectorField.schoutenBracket_apply`); on the differentials of smooth functions `f`,
`g`, `h` it is the cyclic sum of `{f, {g, h}_σ}_π + {f, {g, h}_π}_σ`
(`TauCeti.MultivectorField.evalAlternating_schoutenBracket_mvfderivDerivation`). -/
def schoutenBracket (π σ : MultivectorField I M 2) : MultivectorField I M 3 :=
  ContMDiffSection.ofAlternating (schoutenAlternating π σ)

private theorem evalAlternating_schoutenBracket (π σ : MultivectorField I M 2) (α β γ : Ω¹) :
    (π.schoutenBracket σ).evalAlternating ![α, β, γ] = schoutenFun π σ α β γ := by
  rw [schoutenBracket, ContMDiffSection.evalAlternating_ofAlternating, schoutenAlternating_apply]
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
  have hv : ![α x, β x, γ x] = fun i ↦ ![α, β, γ] i x := by
    funext i
    fin_cases i <;> rfl
  rw [hv, ← ContMDiffSection.evalAlternating_apply, evalAlternating_schoutenBracket]
  simp only [schoutenFun, schoutenTerm, ContMDiffMap.coe_add, ContMDiffMap.coe_sub, Pi.add_apply,
    Pi.sub_apply, pairing_apply, LieAlgebroid.tangent_bracket_apply,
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
  -- Read `α([X, Y])` for `α = df` as `X (Y f) - Y (X f)`; the inner brackets come in the wrong
  -- order in half of the terms, which the antisymmetry of the bracket corrects.
  have key (π σ : MultivectorField I M 2) (a b c : C^∞⟮I, M; ℝ⟯) :
      π.poissonBracket a (σ.poissonBracket c b) = -π.poissonBracket a (σ.poissonBracket b c) := by
    rw [← poissonBracket_skew σ b c, poissonBracket_neg_right, neg_neg]
  rw [evalAlternating_schoutenBracket]
  simp only [schoutenFun, schoutenTerm, pairing_mvfderivDerivation,
    LieAlgebroid.anchorDeriv_bracket, anchorDeriv_sharp_mvfderivDerivation, ← poissonBracket_def]
  rw [key σ π h f g, key π σ h f g, key σ π f g h, key π σ f g h, key σ π g h f, key π σ g h f]
  ring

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
theorem schoutenBracket_comm (π σ : MultivectorField I M 2) :
    π.schoutenBracket σ = σ.schoutenBracket π := by
  rw [schoutenBracket, schoutenBracket]
  congr 1
  exact AlternatingMap.ext fun v ↦ schoutenFun_comm π σ _ _ _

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
          mvfderivDerivation I M (v 2)] := by
      funext i
      fin_cases i <;> rfl
    rw [hv, h]

@[simp]
theorem zero_schoutenBracket (σ : MultivectorField I M 2) :
    (0 : MultivectorField I M 2).schoutenBracket σ = 0 :=
  eq_of_evalAlternating_three_mvfderivDerivation_eq fun f g h ↦ by
    simp [evalAlternating_schoutenBracket_mvfderivDerivation]

@[simp]
theorem schoutenBracket_zero (π : MultivectorField I M 2) :
    π.schoutenBracket 0 = 0 := by
  rw [schoutenBracket_comm, zero_schoutenBracket]

@[simp]
theorem add_schoutenBracket (π π' σ : MultivectorField I M 2) :
    (π + π').schoutenBracket σ = π.schoutenBracket σ + π'.schoutenBracket σ :=
  eq_of_evalAlternating_three_mvfderivDerivation_eq fun f g h ↦ by
    simp only [ContMDiffSection.evalAlternating_add, _root_.add_apply,
      evalAlternating_schoutenBracket_mvfderivDerivation, add_poissonBracket,
      poissonBracket_add_right]
    abel

@[simp]
theorem schoutenBracket_add (π σ σ' : MultivectorField I M 2) :
    π.schoutenBracket (σ + σ') = π.schoutenBracket σ + π.schoutenBracket σ' := by
  rw [schoutenBracket_comm, add_schoutenBracket, schoutenBracket_comm σ, schoutenBracket_comm σ']

@[simp]
theorem neg_schoutenBracket (π σ : MultivectorField I M 2) :
    (-π).schoutenBracket σ = -π.schoutenBracket σ :=
  eq_of_evalAlternating_three_mvfderivDerivation_eq fun f g h ↦ by
    simp only [ContMDiffSection.evalAlternating_neg, _root_.neg_apply,
      evalAlternating_schoutenBracket_mvfderivDerivation, neg_poissonBracket,
      poissonBracket_neg_right]
    abel

@[simp]
theorem schoutenBracket_neg (π σ : MultivectorField I M 2) :
    π.schoutenBracket (-σ) = -π.schoutenBracket σ := by
  rw [schoutenBracket_comm, neg_schoutenBracket, schoutenBracket_comm]

@[simp]
theorem const_smul_schoutenBracket (c : ℝ) (π σ : MultivectorField I M 2) :
    (c • π).schoutenBracket σ = c • π.schoutenBracket σ :=
  eq_of_evalAlternating_three_mvfderivDerivation_eq fun f g h ↦ by
    have hc (f g : C^∞⟮I, M; ℝ⟯) : (c • π).poissonBracket f g = c • π.poissonBracket f g := by
      rw [poissonBracket_def, poissonBracket_def, ContMDiffSection.evalAlternating_const_smul,
        _root_.smul_apply]
    simp only [ContMDiffSection.evalAlternating_const_smul, _root_.smul_apply,
      evalAlternating_schoutenBracket_mvfderivDerivation, hc, poissonBracket_smul_right,
      smul_add]

@[simp]
theorem schoutenBracket_const_smul (c : ℝ) (π σ : MultivectorField I M 2) :
    π.schoutenBracket (c • σ) = c • π.schoutenBracket σ := by
  rw [schoutenBracket_comm, const_smul_schoutenBracket, schoutenBracket_comm]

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
