/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.LieAlgebroid.Tangent
public import TauCeti.Geometry.Manifold.Multivector.Bivector
import TauCeti.Geometry.Manifold.MFDeriv.Localized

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
graded antisymmetry `[P, Q] = -(-1)^((p-1)(q-1)) [Q, P]` requires in degrees `p = q = 2`.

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
private theorem anchorDeriv_sharp_mvfderivDerivation (π : MultivectorField I M 2)
    (f g : C^∞⟮I, M; ℝ⟯) :
    (LieAlgebroid.tangent I M).anchorDeriv (π.sharp (mvfderivDerivation I M f)) g =
      π.poissonBracket f g := by
  ext x
  rw [LieAlgebroid.anchorDeriv_apply, LieAlgebroid.tangent_anchor_apply,
    poissonBracket_apply_eq_mvfderiv_sharp]

omit [FiniteDimensional ℝ E] in
private theorem evalAlternating_mvfderivDerivation (π : MultivectorField I M 2)
    (f g : C^∞⟮I, M; ℝ⟯) :
    π.evalAlternating ![mvfderivDerivation I M f, mvfderivDerivation I M g] =
      π.poissonBracket f g := by
  ext x
  rw [poissonBracket_apply, ContMDiffSection.evalAlternating_apply]
  congr 1
  funext i
  fin_cases i <;> simp

omit [FiniteDimensional ℝ E] in
private theorem evalAlternating_swap (π : MultivectorField I M 2) (α β : Ω¹) :
    π.evalAlternating ![β, α] = -π.evalAlternating ![α, β] := by
  have hswap : ![β, α] = ![α, β] ∘ Equiv.swap (0 : Fin 2) 1 := by
    funext i
    fin_cases i <;> rfl
  rw [hswap, AlternatingMap.map_swap _ _ (by decide)]

omit [FiniteDimensional ℝ E] in
private theorem evalAlternating_smul_right (π : MultivectorField I M 2) (α β : Ω¹)
    (u : C^∞⟮I, M; ℝ⟯) :
    π.evalAlternating ![α, u • β] = u * π.evalAlternating ![α, β] := by
  have h : ![α, u • β] = Function.update ![α, β] 1 (u • β) := by
    funext i
    fin_cases i <;> rfl
  rw [h, AlternatingMap.map_update_smul, smul_eq_mul]
  congr 2
  funext i
  fin_cases i <;> rfl

omit [FiniteDimensional ℝ E] in
private theorem evalAlternating_smul_left (π : MultivectorField I M 2) (α β : Ω¹)
    (u : C^∞⟮I, M; ℝ⟯) :
    π.evalAlternating ![u • α, β] = u * π.evalAlternating ![α, β] := by
  rw [evalAlternating_swap, evalAlternating_smul_right, evalAlternating_swap π β α, mul_neg]

omit [FiniteDimensional ℝ E] in
private theorem evalAlternating_add_left (π : MultivectorField I M 2) (α α' β : Ω¹) :
    π.evalAlternating ![α + α', β] = π.evalAlternating ![α, β] + π.evalAlternating ![α', β] := by
  have h (γ : Ω¹) : ![γ, β] = Function.update ![α, β] 0 γ := by
    funext i
    fin_cases i <;> rfl
  rw [h, AlternatingMap.map_update_add, ← h, ← h]

omit [FiniteDimensional ℝ E] in
private theorem evalAlternating_add_right (π : MultivectorField I M 2) (α β β' : Ω¹) :
    π.evalAlternating ![α, β + β'] = π.evalAlternating ![α, β] + π.evalAlternating ![α, β'] := by
  rw [evalAlternating_swap, evalAlternating_add_left, neg_add, ← evalAlternating_swap,
    ← evalAlternating_swap]

omit [FiniteDimensional ℝ E] in
private theorem evalAlternating_self (π : MultivectorField I M 2) (α : Ω¹) :
    π.evalAlternating ![α, α] = 0 :=
  π.evalAlternating.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)

private theorem anchorDeriv_neg_right (X : 𝔛) (f : C^∞⟮I, M; ℝ⟯) :
    (LieAlgebroid.tangent I M).anchorDeriv X (-f) =
      -(LieAlgebroid.tangent I M).anchorDeriv X f :=
  eq_neg_of_add_eq_zero_left <| by
    rw [← LieAlgebroid.anchorDeriv_add_right, neg_add_cancel,
      LieAlgebroid.anchorDeriv_zero_right]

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
    pairing_add_left, evalAlternating_add_left, evalAlternating_add_right,
    LieAlgebroid.anchorDeriv_add_left, LieAlgebroid.anchorDeriv_add_right]
  abel

private theorem schoutenFun_smul_left (π σ : MultivectorField I M 2) (u : C^∞⟮I, M; ℝ⟯)
    (α β γ : Ω¹) : schoutenFun π σ (u • α) β γ = u * schoutenFun π σ α β γ := by
  -- Expanding by the Leibniz rules, the terms differentiating `u` cancel in pairs by the
  -- antisymmetry of `π` and `σ`.
  simp only [schoutenFun, schoutenTerm, map_smul, LieAlgebroid.bracket_smul_right,
    LieAlgebroid.bracket_smul_left, pairing_add_right, pairing_sub_right, pairing_smul_right,
    pairing_smul_left, pairing_sharp, evalAlternating_smul_right, evalAlternating_smul_left,
    LieAlgebroid.anchorDeriv_smul_left, LieAlgebroid.anchorDeriv_mul_right]
  linear_combination
    (-(LieAlgebroid.tangent I M).anchorDeriv (π.sharp β) u) * evalAlternating_swap σ α γ +
    (-(LieAlgebroid.tangent I M).anchorDeriv (σ.sharp β) u) * evalAlternating_swap π α γ

private theorem schoutenFun_self_left (π σ : MultivectorField I M 2) (α γ : Ω¹) :
    schoutenFun π σ α α γ = 0 := by
  have hb (X Y : 𝔛) (β : Ω¹) :
      pairing β ((LieAlgebroid.tangent I M).bracket X Y) =
        -pairing β ((LieAlgebroid.tangent I M).bracket Y X) := by
    ext x; simp [(LieAlgebroid.tangent I M).bracket_swap X Y]
  simp only [schoutenFun, schoutenTerm, evalAlternating_self,
    LieAlgebroid.anchorDeriv_zero_right, evalAlternating_swap _ γ α, anchorDeriv_neg_right,
    hb (π.sharp γ), hb (σ.sharp γ), hb (σ.sharp α) (π.sharp α)]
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
    LieAlgebroid.anchorDeriv_bracket, anchorDeriv_sharp_mvfderivDerivation,
    evalAlternating_mvfderivDerivation]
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
    ext x v
    obtain ⟨f, -, hf⟩ := exists_contMDiffMap_mvfderiv_eq (I := I) x (0 : ℝ) (v 0)
    obtain ⟨g, -, hg⟩ := exists_contMDiffMap_mvfderiv_eq (I := I) x (0 : ℝ) (v 1)
    obtain ⟨h, -, hh⟩ := exists_contMDiffMap_mvfderiv_eq (I := I) x (0 : ℝ) (v 2)
    have hv : v = fun i ↦
        ![mvfderivDerivation I M f, mvfderivDerivation I M g, mvfderivDerivation I M h] i x := by
      funext i
      fin_cases i <;> simp [hf, hg, hh]
    rw [hv, ← ContMDiffSection.evalAlternating_apply,
      evalAlternating_schoutenBracket_self_mvfderivDerivation, hJ]
    simp

/-- The bracket of a Poisson bivector field satisfies the Jacobi identity. -/
theorem IsPoisson.jacobi {π : MultivectorField I M 2} (hπ : π.IsPoisson) (f g h : C^∞⟮I, M; ℝ⟯) :
    π.poissonBracket f (π.poissonBracket g h) + π.poissonBracket g (π.poissonBracket h f) +
      π.poissonBracket h (π.poissonBracket f g) = 0 :=
  (isPoisson_iff_jacobi π).1 hπ f g h

/-- The zero bivector field is Poisson. -/
theorem isPoisson_zero : (0 : MultivectorField I M 2).IsPoisson :=
  (isPoisson_iff_jacobi _).2 fun _ _ _ ↦ by simp

/-- On a manifold of dimension at most two, every bivector field is Poisson: its Schouten square
is a trivector field, which vanishes. -/
theorem isPoisson_of_finrank_le_two (π : MultivectorField I M 2)
    (hE : Module.finrank ℝ E ≤ 2) : π.IsPoisson :=
  eq_zero_of_finrank_lt _ (by omega)

end TauCeti.MultivectorField
