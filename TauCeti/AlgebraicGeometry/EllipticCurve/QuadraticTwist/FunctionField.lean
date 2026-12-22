/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Negation
public import TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.Basic
public import TauCeti.RingTheory.TensorProduct.QuadraticTwist
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Genus
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Lift
import TauCeti.FieldTheory.AlgebraicClosure

/-!
# The function field of a quadratic twist of an elliptic curve

Let `W` be an elliptic curve over a field `K`, let `M / K` be a finite Galois extension and let
`δ` be a sign character of its Galois group. The twist of `W` by the cocycle `g ↦ [δ g]` has two
descriptions.

* On functions, it is the algebra of invariants in `K(W) ⊗[K] M` of the coefficient action twisted
  by `[-1]` (`AlgEquiv.quadraticTwist`, for the involution `W.negFunctionFieldEquiv`).
* By an equation, it is the Weierstrass curve `W.quadraticTwistOf t n`, where `θ ∈ M` is a root of
  a separable polynomial `X ^ 2 - t X + n` over `K` that `g` fixes when `δ g = 1` and exchanges
  with the other root `t - θ` when `δ g = -1`.

This file identifies the two. Put `D = t ^ 2 - 4 n`. The functions `D x` and
`D ((t - 2 θ) y - θ (a₁ x + a₃))` are invariant under the twisted action, satisfy the equation of
`W.quadraticTwistOf t n`, and generate the invariants. The isomorphism carries negation of the
twisted curve to the involution of the twist induced by `[-1]`.

No restriction is made on the characteristic, and `δ` may be trivial.

## Main definitions

* `WeierstrassCurve.Affine.quadraticTwistFunctionFieldEquiv`: the function field of
  `W.quadraticTwistOf t n` is the quadratic twist of the function field of `W` by negation.

## Main results

* `WeierstrassCurve.Affine.coe_quadraticTwistFunctionFieldEquiv_genericX` and
  `WeierstrassCurve.Affine.coe_quadraticTwistFunctionFieldEquiv_genericY`: the coordinates.
* `WeierstrassCurve.Affine.quadraticTwistFunctionFieldEquiv_negFunctionFieldEquiv`: compatibility
  with negation.
* `WeierstrassCurve.Affine.nonempty_quadraticTwist_functionField_equiv`: the case of the twist
  `W.quadraticTwist M` by a separable quadratic extension `M / K`.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], X.§2 and X.§5
-/

public section

open scoped TensorProduct IntermediateField

namespace WeierstrassCurve.Affine

variable {K : Type*} [Field K] (W : Affine K) {t n : K}

section Coordinates

/-! ### The twisted curve in a field containing the functions on the curve

Here `S` is a field containing `K(W)` through `i` and a root `θ` of `X ^ 2 - t X + n`. It is given
as a commutative ring satisfying `IsField`, so that the results apply to a tensor product. -/

variable {W} {S : Type*} [CommRing S] [Algebra K S] {i : W.FunctionField →ₐ[K] S} {θ : S}

/-- The functions `D x` and `D ((t - 2 θ) y - θ (a₁ x + a₃))` satisfy the equation of the twist. -/
private theorem equation_twist (hi : Function.Injective i)
    (hθ : θ ^ 2 - algebraMap K S t * θ + algebraMap K S n = 0) :
    ((W.quadraticTwistOf t n)⁄S).toAffine.Equation
      (algebraMap K S (t ^ 2 - 4 * n) * i W.genericX)
      (algebraMap K S (t ^ 2 - 4 * n) * ((algebraMap K S t - 2 * θ) * i W.genericY -
        θ * (algebraMap K S W.a₁ * i W.genericX + algebraMap K S W.a₃))) := by
  have h := equation_quadraticTwistOf
    ((baseChange_equation W hi _ _).2 W.equation_genericX_genericY) hθ
  rw [← baseChange_quadraticTwistOf] at h
  simpa [map_ofNat] using h

/-- The function `D x` is nonconstant. -/
private theorem transcendental_twist (hi : Function.Injective i) (hD : t ^ 2 - 4 * n ≠ 0) :
    Transcendental K (algebraMap K S (t ^ 2 - 4 * n) * i W.genericX) := by
  intro h
  refine W.transcendental_genericX ((isAlgebraic_algHom_iff i hi).1 ?_)
  have h' := (isAlgebraic_algebraMap (R := K) (A := S) (t ^ 2 - 4 * n)⁻¹).mul h
  rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hD, map_one, one_mul] at h'

variable (hS : IsField S) (hi : Function.Injective i) (hD : t ^ 2 - 4 * n ≠ 0)
  (hθ : θ ^ 2 - algebraMap K S t * θ + algebraMap K S n = 0)

/-- The embedding of the function field of the twisted curve in `S`. -/
private noncomputable def twistHom : (W.quadraticTwistOf t n).toAffine.FunctionField →ₐ[K] S :=
  letI := hS.toField
  functionFieldLift (equation_twist hi hθ) (transcendental_twist hi hD)

private theorem twistHom_genericX :
    twistHom hS hi hD hθ (genericX (W.quadraticTwistOf t n)) =
      algebraMap K S (t ^ 2 - 4 * n) * i W.genericX :=
  letI := hS.toField
  functionFieldLift_genericX (equation_twist hi hθ) (transcendental_twist hi hD)

private theorem twistHom_genericY :
    twistHom hS hi hD hθ (genericY (W.quadraticTwistOf t n)) =
      algebraMap K S (t ^ 2 - 4 * n) * ((algebraMap K S t - 2 * θ) * i W.genericY -
        θ * (algebraMap K S W.a₁ * i W.genericX + algebraMap K S W.a₃)) :=
  letI := hS.toField
  functionFieldLift_genericY (equation_twist hi hθ) (transcendental_twist hi hD)

/-- A subfield of `S` containing `θ` and the functions on the twisted curve contains `K(W)`. -/
private theorem range_le_range_of_twistHom_mem {T : Type*} [CommRing T] [Algebra K T]
    (hT : IsField T) (ψ : T →ₐ[K] S) (hψθ : θ ∈ ψ.range)
    (hψ : ∀ f, twistHom hS hi hD hθ f ∈ ψ.range) : i.range ≤ ψ.range := by
  have hx := hψ (genericX _)
  have hy := hψ (genericY _)
  rw [twistHom_genericX] at hx
  rw [twistHom_genericY] at hy
  let _ := hS.toField
  let _ := hT.toField
  have hc (c : K) : algebraMap K S c ∈ ψ.fieldRange := IntermediateField.algebraMap_mem _ c
  have hD' : algebraMap K S (t ^ 2 - 4 * n) ≠ 0 := (map_ne_zero _).2 hD
  have h2 : algebraMap K S t - 2 * θ ≠ 0 := fun h ↦ hD' <| by
    simp only [map_sub, map_mul, map_pow, map_ofNat]
    linear_combination (algebraMap K S t - 2 * θ) * h - 4 * hθ
  have h2mem : algebraMap K S t - 2 * θ ∈ ψ.fieldRange :=
    sub_mem (hc t) (mul_mem (ofNat_mem _ 2) hψθ)
  have hxmem : i W.genericX ∈ ψ.fieldRange := by
    have h := mul_mem (inv_mem (hc (t ^ 2 - 4 * n))) hx
    rwa [inv_mul_cancel_left₀ hD'] at h
  have hymem : i W.genericY ∈ ψ.fieldRange := by
    have h := mul_mem (inv_mem (hc (t ^ 2 - 4 * n))) hy
    rw [inv_mul_cancel_left₀ hD'] at h
    have h' := mul_mem (inv_mem h2mem) (add_mem h
      (mul_mem hψθ (add_mem (mul_mem (hc W.a₁) hxmem) (hc W.a₃))))
    rwa [sub_add_cancel, inv_mul_cancel_left₀ h2] at h'
  have h : i.fieldRange ≤ ψ.fieldRange := by
    rw [fieldRange_eq_adjoin_genericX_genericY, IntermediateField.adjoin_le_iff]
    exact Set.pair_subset hxmem hymem
  exact h

/-- An algebra map from a ring satisfying `IsField` to a nontrivial ring is injective. -/
private theorem injective_of_isField [Nontrivial S] {T : Type*} [CommRing T] [Algebra K T]
    (hT : IsField T) (ψ : T →ₐ[K] S) : Function.Injective ψ :=
  letI := hT.toField
  ψ.toRingHom.injective

end Coordinates

variable {M : Type*} [Field M] [Algebra K M] {θ : M}

section Bijective

variable [W.IsElliptic] [IsGalois K M] (hD : t ^ 2 - 4 * n ≠ 0)
  (hθ : θ ^ 2 - algebraMap K M t * θ + algebraMap K M n = 0)

/-- The functions on `W` over `M` form a field. -/
private theorem isField_functionField_tensorProduct : IsField (W.FunctionField ⊗[K] M) :=
  TauCeti.isField_tensorProduct_of_isIntegrallyClosedIn W.isIntegrallyClosedIn_functionField M

omit [W.IsElliptic] [IsGalois K M] in
private theorem includeLeft_functionField_injective : Function.Injective
    (Algebra.TensorProduct.includeLeft : W.FunctionField →ₐ[K] W.FunctionField ⊗[K] M) :=
  Algebra.TensorProduct.includeLeft_injective (S := K) (algebraMap K M).injective

omit [W.IsElliptic] [IsGalois K M] in
include hθ in
private theorem one_tmul_root :
    ((1 : W.FunctionField) ⊗ₜ[K] θ) ^ 2 - algebraMap K _ t * 1 ⊗ₜ[K] θ + algebraMap K _ n = 0 := by
  have h := congr((Algebra.TensorProduct.includeRight : M →ₐ[K] W.FunctionField ⊗[K] M) $hθ)
  simpa only [map_add, map_sub, map_mul, map_pow, map_zero, AlgHom.commutes,
    Algebra.TensorProduct.includeRight_apply] using h

/-- The embedding of the function field of the twisted curve in the functions on `W` over `M`. -/
private noncomputable def twistTensorHom :
    (W.quadraticTwistOf t n).toAffine.FunctionField →ₐ[K] W.FunctionField ⊗[K] M :=
  twistHom W.isField_functionField_tensorProduct W.includeLeft_functionField_injective hD
    (W.one_tmul_root hθ)

/-- The `x`-coordinate of the twisted curve, as a function on `W` over `M`. -/
private theorem twistTensorHom_genericX :
    W.twistTensorHom hD hθ (genericX (W.quadraticTwistOf t n)) =
      algebraMap K _ (t ^ 2 - 4 * n) * W.genericX ⊗ₜ[K] 1 :=
  twistHom_genericX ..

/-- The `y`-coordinate of the twisted curve, as a function on `W` over `M`. -/
private theorem twistTensorHom_genericY :
    W.twistTensorHom hD hθ (genericY (W.quadraticTwistOf t n)) =
      algebraMap K _ (t ^ 2 - 4 * n) * ((algebraMap K _ t - 2 * 1 ⊗ₜ[K] θ) * W.genericY ⊗ₜ[K] 1 -
        1 ⊗ₜ[K] θ * (algebraMap K _ W.a₁ * W.genericX ⊗ₜ[K] 1 + algebraMap K _ W.a₃)) :=
  twistHom_genericY ..

/-- The extension of `twistTensorHom` to functions over `M`. -/
private noncomputable def twistBaseChangeHom :
    (W.quadraticTwistOf t n).toAffine.FunctionField ⊗[K] M →ₐ[K] W.FunctionField ⊗[K] M :=
  Algebra.TensorProduct.lift (W.twistTensorHom hD hθ) Algebra.TensorProduct.includeRight
    fun _ _ ↦ Commute.all _ _

private theorem twistBaseChangeHom_tmul (f : (W.quadraticTwistOf t n).toAffine.FunctionField)
    (c : M) : W.twistBaseChangeHom hD hθ (f ⊗ₜ c) = W.twistTensorHom hD hθ f * 1 ⊗ₜ c := by
  rw [twistBaseChangeHom, Algebra.TensorProduct.lift_tmul,
    Algebra.TensorProduct.includeRight_apply]

/-- The functions on `W` over `M` are generated by those on the twisted curve over `M`. -/
private theorem bijective_twistBaseChangeHom :
    Function.Bijective (W.twistBaseChangeHom hD hθ) := by
  have := W.isElliptic_quadraticTwistOf t n hD
  have hT := isField_functionField_tensorProduct (W.quadraticTwistOf t n) (M := M)
  have hS := W.isField_functionField_tensorProduct (M := M)
  have := hS.nontrivial
  have hl (f) : W.twistTensorHom hD hθ f ∈ (W.twistBaseChangeHom hD hθ).range :=
    (AlgHom.mem_range _).2 ⟨f ⊗ₜ 1, by
      rw [twistBaseChangeHom_tmul, ← Algebra.TensorProduct.one_def, mul_one]⟩
  have hr (c : M) : (1 : W.FunctionField) ⊗ₜ[K] c ∈ (W.twistBaseChangeHom hD hθ).range :=
    (AlgHom.mem_range _).2 ⟨1 ⊗ₜ c, by rw [twistBaseChangeHom_tmul, map_one, one_mul]⟩
  have hle := range_le_range_of_twistHom_mem hS W.includeLeft_functionField_injective hD
    (W.one_tmul_root hθ) hT _ (hr θ) hl
  refine ⟨injective_of_isField hT _, fun z ↦ (AlgHom.mem_range _).1 ?_⟩
  induction z with
  | add x y hx hy => exact add_mem hx hy
  | tmul a c =>
    have h := mul_mem (hle ((AlgHom.mem_range _).2 ⟨a, rfl⟩)) (hr c)
    rwa [Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      one_mul] at h

/-- The functions on the twisted curve over `M` are the functions on `W` over `M`. -/
private noncomputable def twistTensorEquiv :
    (W.quadraticTwistOf t n).toAffine.FunctionField ⊗[K] M ≃ₐ[K] W.FunctionField ⊗[K] M :=
  .ofBijective (W.twistBaseChangeHom hD hθ) (W.bijective_twistBaseChangeHom hD hθ)

private theorem twistTensorEquiv_tmul (f : (W.quadraticTwistOf t n).toAffine.FunctionField)
    (c : M) : W.twistTensorEquiv hD hθ (f ⊗ₜ c) = W.twistTensorHom hD hθ f * 1 ⊗ₜ c :=
  W.twistBaseChangeHom_tmul hD hθ f c

end Bijective

section Action

variable (δ : (M ≃ₐ[K] M) →* ℤˣ)
  (hδ : ∀ g, g θ = if δ g = 1 then θ else algebraMap K M t - θ)

/-- Negation of the `y`-coordinate, as a function on `W` over `M`. -/
private theorem negY_genericY_tmul_one :
    (W⁄W.FunctionField).toAffine.negY W.genericX W.genericY ⊗ₜ[K] (1 : M) =
      -(W.genericY ⊗ₜ[K] 1) - algebraMap K _ W.a₁ * W.genericX ⊗ₜ[K] 1 - algebraMap K _ W.a₃ := by
  simp [negY, TensorProduct.sub_tmul, TensorProduct.neg_tmul,
    Algebra.TensorProduct.algebraMap_apply]

include hδ in
/-- The `y`-coordinate of the twisted curve is invariant under the twisted action. -/
private theorem quadraticTwistAction_twistY (g : M ≃ₐ[K] M) :
    W.negFunctionFieldEquiv.quadraticTwistAction W.negFunctionFieldEquiv_mul_self δ g
        ((algebraMap K _ t - 2 * 1 ⊗ₜ[K] θ) * W.genericY ⊗ₜ[K] 1 -
          1 ⊗ₜ[K] θ * (algebraMap K _ W.a₁ * W.genericX ⊗ₜ[K] 1 + algebraMap K _ W.a₃)) =
      (algebraMap K _ t - 2 * 1 ⊗ₜ[K] θ) * W.genericY ⊗ₜ[K] 1 -
        1 ⊗ₜ[K] θ * (algebraMap K _ W.a₁ * W.genericX ⊗ₜ[K] 1 + algebraMap K _ W.a₃) := by
  by_cases h : δ g = 1
  · simp [h, hδ, map_ofNat]
  · have hsub : (1 : W.FunctionField) ⊗ₜ[K] (algebraMap K M t - θ) =
        algebraMap K _ t - 1 ⊗ₜ[K] θ := by
      rw [TensorProduct.tmul_sub, ← Algebra.TensorProduct.algebraMap_apply']
    simp only [map_mul, map_sub, map_add, AlgEquiv.commutes, map_ofNat,
      AlgEquiv.quadraticTwistAction_tmul, h, ite_false, hδ, map_one, hsub,
      negFunctionFieldEquiv_genericX, negFunctionFieldEquiv_genericY, negY_genericY_tmul_one]
    ring

variable [W.IsElliptic] [IsGalois K M] (hD : t ^ 2 - 4 * n ≠ 0)
  (hθ : θ ^ 2 - algebraMap K M t * θ + algebraMap K M n = 0)

include hδ in
/-- The identification over `M` carries the coefficient action to the action twisted by negation. -/
private theorem twistTensorEquiv_congr (g : M ≃ₐ[K] M)
    (z : (W.quadraticTwistOf t n).toAffine.FunctionField ⊗[K] M) :
    W.twistTensorEquiv hD hθ (Algebra.TensorProduct.congr (1 : _ ≃ₐ[K] _) g z) =
      W.negFunctionFieldEquiv.quadraticTwistAction W.negFunctionFieldEquiv_mul_self δ g
        (W.twistTensorEquiv hD hθ z) := by
  have hfix : ((W.negFunctionFieldEquiv.quadraticTwistAction W.negFunctionFieldEquiv_mul_self δ g :
      _ →ₐ[K] W.FunctionField ⊗[K] M).comp (W.twistTensorHom hD hθ)) = W.twistTensorHom hD hθ := by
    refine AlgHom.toRingHom_injective (FunctionField.ringHom_ext (fun a ↦ by simp) ?_ ?_)
    · simp [twistTensorHom_genericX]
    · rw [AlgHom.coe_toRingHom, AlgHom.comp_apply, twistTensorHom_genericY, AlgEquiv.coe_toAlgHom,
        map_mul, AlgEquiv.commutes, W.quadraticTwistAction_twistY δ hδ g, AlgHom.coe_toRingHom,
        twistTensorHom_genericY]
  induction z with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul f c =>
    have hf := DFunLike.congr_fun hfix f
    rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] at hf
    simp [Algebra.TensorProduct.congr_apply, twistTensorEquiv_tmul, hf]

end Action

section Main

variable [W.IsElliptic] [IsGalois K M] (δ : (M ≃ₐ[K] M) →* ℤˣ) (hD : t ^ 2 - 4 * n ≠ 0)
  (hθ : θ ^ 2 - algebraMap K M t * θ + algebraMap K M n = 0)
  (hδ : ∀ g, g θ = if δ g = 1 then θ else algebraMap K M t - θ)

/-- **The function field of a quadratic twist.** Let `θ ∈ M` be a root of a separable polynomial
`X ^ 2 - t X + n` over `K`, fixed by the automorphisms with `δ g = 1` and exchanged with the other
root `t - θ` by those with `δ g = -1`. The function field of `W.quadraticTwistOf t n` is then the
quadratic twist, by negation along `δ`, of the function field of `W`. -/
noncomputable def quadraticTwistFunctionFieldEquiv :
    (W.quadraticTwistOf t n).toAffine.FunctionField ≃ₐ[K]
      W.negFunctionFieldEquiv.quadraticTwist W.negFunctionFieldEquiv_mul_self δ :=
  W.negFunctionFieldEquiv.equivQuadraticTwist _ δ (W.twistTensorEquiv hD hθ)
    (W.twistTensorEquiv_congr δ hδ hD hθ)

/-- The `x`-coordinate of the twisted curve is the function `D x` on `W`, for `D = t ^ 2 - 4 n`. -/
@[simp]
theorem coe_quadraticTwistFunctionFieldEquiv_genericX :
    (W.quadraticTwistFunctionFieldEquiv δ hD hθ hδ (genericX (W.quadraticTwistOf t n)) :
        W.FunctionField ⊗[K] M) =
      algebraMap K _ (t ^ 2 - 4 * n) * W.genericX ⊗ₜ[K] 1 := by
  rw [quadraticTwistFunctionFieldEquiv, AlgEquiv.coe_equivQuadraticTwist_apply,
    twistTensorEquiv_tmul, twistTensorHom_genericX, ← Algebra.TensorProduct.one_def, mul_one]

/-- The `y`-coordinate of the twisted curve is the function `D ((t - 2 θ) y - θ (a₁ x + a₃))` on
`W` over `M`, for `D = t ^ 2 - 4 n`. -/
@[simp]
theorem coe_quadraticTwistFunctionFieldEquiv_genericY :
    (W.quadraticTwistFunctionFieldEquiv δ hD hθ hδ (genericY (W.quadraticTwistOf t n)) :
        W.FunctionField ⊗[K] M) =
      algebraMap K _ (t ^ 2 - 4 * n) * ((algebraMap K _ t - 2 * 1 ⊗ₜ[K] θ) * W.genericY ⊗ₜ[K] 1 -
        1 ⊗ₜ[K] θ * (algebraMap K _ W.a₁ * W.genericX ⊗ₜ[K] 1 + algebraMap K _ W.a₃)) := by
  rw [quadraticTwistFunctionFieldEquiv, AlgEquiv.coe_equivQuadraticTwist_apply,
    twistTensorEquiv_tmul, twistTensorHom_genericY, ← Algebra.TensorProduct.one_def, mul_one]

/-- **Negation of the twisted curve.** The identification carries negation on the twisted curve to
the involution of the quadratic twist induced by negation on `W`. -/
theorem quadraticTwistFunctionFieldEquiv_negFunctionFieldEquiv
    (f : (W.quadraticTwistOf t n).toAffine.FunctionField) :
    W.quadraticTwistFunctionFieldEquiv δ hD hθ hδ
        (negFunctionFieldEquiv (W.quadraticTwistOf t n) f) =
      W.negFunctionFieldEquiv.quadraticTwistInvolution W.negFunctionFieldEquiv_mul_self δ
        (W.quadraticTwistFunctionFieldEquiv δ hD hθ hδ f) := by
  let e := W.quadraticTwistFunctionFieldEquiv δ hD hθ hδ
  let v := (W.negFunctionFieldEquiv.quadraticTwist W.negFunctionFieldEquiv_mul_self δ).val
  let u := W.negFunctionFieldEquiv.quadraticTwistInvolution W.negFunctionFieldEquiv_mul_self δ
  have h : (v.comp e.toAlgHom).comp (negFunctionFieldEquiv (W.quadraticTwistOf t n)).toAlgHom =
      (v.comp u.toAlgHom).comp e.toAlgHom := by
    refine AlgHom.toRingHom_injective (FunctionField.ringHom_ext (fun a ↦ by simp) ?_ ?_)
    · simp [e, v, u, Algebra.TensorProduct.congr_apply]
    · have hY : e ((quadraticTwistOf W t n)⁄(FunctionField (W.quadraticTwistOf t n))
          |>.toAffine.negY (genericX _) (genericY _)) =
          -e (genericY (W.quadraticTwistOf t n)) -
            algebraMap K _ (W.quadraticTwistOf t n).a₁ * e (genericX (W.quadraticTwistOf t n)) -
            algebraMap K _ (W.quadraticTwistOf t n).a₃ := by
        have h₁ : e ((W.quadraticTwistOf t n)⁄(FunctionField (W.quadraticTwistOf t n))
            |>.toAffine.a₁) = algebraMap K _ (W.quadraticTwistOf t n).a₁ :=
          (congrArg e (map_a₁ _ _)).trans (e.commutes _)
        have h₃ : e ((W.quadraticTwistOf t n)⁄(FunctionField (W.quadraticTwistOf t n))
            |>.toAffine.a₃) = algebraMap K _ (W.quadraticTwistOf t n).a₃ :=
          (congrArg e (map_a₃ _ _)).trans (e.commutes _)
        rw [negY, map_sub, map_sub, map_neg, map_mul, h₁, h₃]
      simp only [AlgHom.coe_toRingHom, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
        negFunctionFieldEquiv_genericY, hY, a₁_quadraticTwistOf, a₃_quadraticTwistOf]
      simp only [e, v, u, Subalgebra.coe_val, AlgEquiv.coe_quadraticTwistInvolution_apply,
        coe_quadraticTwistFunctionFieldEquiv_genericX,
        coe_quadraticTwistFunctionFieldEquiv_genericY, Subalgebra.coe_sub, Subalgebra.coe_neg,
        Subalgebra.coe_mul, Subalgebra.coe_algebraMap]
      simp only [map_sub, map_mul, map_add, map_pow, map_ofNat, AlgEquiv.commutes,
        Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul, AlgEquiv.coe_toAlgHom,
        map_one, AlgEquiv.one_apply,
        negFunctionFieldEquiv_genericX, negFunctionFieldEquiv_genericY, negY_genericY_tmul_one]
      ring
  exact Subtype.ext (DFunLike.congr_fun h f)

end Main

open Algebra.IsQuadraticExtension in
/-- **The function field of the twist by a separable quadratic extension** `M / K` is isomorphic to
the quadratic twist, by negation along the quadratic character of `M / K`, of the function field
of `W`. -/
theorem nonempty_quadraticTwist_functionField_equiv [W.IsElliptic]
    [Algebra.IsQuadraticExtension K M] [Algebra.IsSeparable K M] :
    Nonempty ((W.quadraticTwist M).toAffine.FunctionField ≃ₐ[K]
      W.negFunctionFieldEquiv.quadraticTwist W.negFunctionFieldEquiv_mul_self
        (quadraticCharacter K M)) := by
  obtain ⟨σ, hσ⟩ := exists_algEquiv_ne_one K M
  have := isGalois_of_algEquiv_ne_one K M hσ
  obtain ⟨θ, hθ, h⟩ := W.exists_quadraticTwist_eq M
  rw [h]
  refine ⟨W.quadraticTwistFunctionFieldEquiv (θ := θ) _ (discrim_ne_zero K M hθ) ?_ fun g ↦ ?_⟩
  · rw [algebraMap_trace_eq_add K M hσ, algebraMap_norm_eq_mul K M hσ]
    ring
  · rcases algEquiv_eq_one_or_eq K M hσ g with rfl | rfl
    · simp
    · simp [hσ, algebraMap_trace_eq_add K M hσ]

end WeierstrassCurve.Affine
