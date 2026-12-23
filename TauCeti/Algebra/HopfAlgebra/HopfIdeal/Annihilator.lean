/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Basic
import Mathlib.RingTheory.Ideal.Cotangent
import TauCeti.Algebra.HopfAlgebra.TensorShear

/-!
# The annihilator of a Hopf ideal

Let `H` be a commutative Hopf algebra over a commutative ring `R`, let `G = Spec H`, and let the
Hopf ideal `J` define the closed subgroup `V(J)` of `G`. On the locus where an element `u` of the
annihilator of `J` is invertible, `V(J)` agrees with `G`. This file proves that if `V(J)` is flat
over `R` and `u` has value `1` at the identity, then `J` is idempotent. When `J` is moreover
finitely generated, this says that `V(J)` is open in `G`: **a flat closed subgroup that agrees with
the group near the identity is open.**

The reason is translation. The function `(g, t) ↦ u (g t)` on `G × V(J)` is annihilated by the
functions `(g, t) ↦ x (g)` with `x ∈ J`. Setting `t = g⁻¹`, which is possible to first order
around `V(J)`, gives `x = u(1) x = 0` in `J ⧸ J ^ 2`.

Flatness cannot be dropped. For `R = ℤ` let `G` be the constant group of order two, with
`H = ℤ × ℤ`, and let `J = 0 × 2ℤ`. The function `u = (1, 0)` annihilates `J` and has value `1` at
the identity, but `J` is not idempotent.

## Main results

* `TauCeti.HopfIdeal.tmul_one_mul_map_comul_eq_zero`: the coaction of `V(J)` maps the annihilator
  of `J` to elements that `J ⊗ 1` annihilates.
* `TauCeti.HopfIdeal.isIdempotentElem_toIdeal_of_mem_annihilator`: a Hopf ideal with flat quotient
  is idempotent if its annihilator contains a function with value `1` at the identity.
-/

public section

open scoped TensorProduct

namespace TauCeti.HopfIdeal

variable {R H : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]

/-- **The coaction of the subgroup `V(J)` maps the annihilator of `J` to elements that `J ⊗ 1`
annihilates.** If `u` annihilates `J`, then `x (g) u (g t) = 0` for `x ∈ J` and points `g` of `G`
and `t` of `V(J)`: the locus on which `V(J)` agrees with `G` is stable under translation by
`V(J)`. -/
theorem tmul_one_mul_map_comul_eq_zero (J : HopfIdeal R H) {u x : H}
    (hu : u ∈ J.toIdeal.annihilator) (hx : x ∈ J) :
    (x ⊗ₜ[R] (1 : H ⧸ J.toIdeal)) *
      Algebra.TensorProduct.map (AlgHom.id R H) (Ideal.Quotient.mkₐ R J.toIdeal)
        (Coalgebra.comul (R := R) u) = 0 := by
  let p := Algebra.TensorProduct.map (AlgHom.id R H) (Ideal.Quotient.mkₐ R J.toIdeal)
  -- The pullback of functions along `(g, t) ↦ (g t, t⁻¹)` carries `Δ x` to `x ⊗ 1`.
  let θ : H ⊗[R] H →ₐ[R] H ⊗[R] (H ⧸ J.toIdeal) := p.comp HopfAlgebra.tensorShearMulLeftInvRight
  have hθ : θ (Coalgebra.comul (R := R) x) = x ⊗ₜ 1 := by
    simp [θ, p, HopfAlgebra.tensorShearMulLeftInvRight_comul]
  -- It carries `J ⊗ H + H ⊗ J`, which contains `Δ x`, to functions that annihilate `u (g t)`.
  have hle : Ideal.leftTensorIdeal R H J.toIdeal ⊔ Ideal.rightTensorIdeal R H J.toIdeal ≤
      (Ideal.span {p (Coalgebra.comul (R := R) u)}).annihilator.comap θ := by
    refine sup_le ((Ideal.leftTensorIdeal_le_iff R H).mpr fun a ha ↦ ?_)
      ((Ideal.rightTensorIdeal_le_iff R H).mpr fun a ha ↦ ?_)
    · have hau : a * u = 0 := by
        rw [mul_comm]
        exact Submodule.mem_annihilator.mp hu a ha
      have h : θ (a ⊗ₜ 1) = p (Coalgebra.comul (R := R) a) := by
        simp [θ, ← Algebra.TensorProduct.one_def]
      simp [h, ← map_mul, ← Bialgebra.comul_mul, hau]
    · have h : θ (1 ⊗ₜ a) = 0 := by
        have hq : Ideal.Quotient.mk J.toIdeal (HopfAlgebra.antipode R a) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (mem_toIdeal.mpr (J.antipode_mem ha))
        simp [θ, p, hq]
      simp [h]
  have h := hle (J.comul_mem hx)
  rwa [Ideal.mem_comap, RingHom.coe_coe, hθ, Submodule.mem_annihilator_span_singleton,
    smul_eq_mul] at h

/-- **A flat closed subgroup that agrees with the group near the identity has an idempotent
ideal.** Let `J` be a Hopf ideal with `H ⧸ J` flat over `R`. If the annihilator of `J` contains a
function with value `1` at the identity, then `J` is idempotent. -/
theorem isIdempotentElem_toIdeal_of_mem_annihilator (J : HopfIdeal R H)
    [Module.Flat R (H ⧸ J.toIdeal)] {u : H} (hu : u ∈ J.toIdeal.annihilator)
    (hu1 : Coalgebra.counit (R := R) u = 1) : IsIdempotentElem J.toIdeal := by
  let B := H ⧸ J.toIdeal
  let q : H →ₗ[R] B := (Ideal.Quotient.mkₐ R J.toIdeal).toLinearMap
  rw [← Ideal.cotangent_subsingleton_iff]
  refine subsingleton_of_forall_eq 0 fun y ↦ ?_
  obtain ⟨x, rfl⟩ := J.toIdeal.toCotangent_surjective y
  -- The function `x (g) u (g t)` vanishes already in `J ⊗ (H ⧸ J)`, by flatness.
  let m : H →ₗ[R] J.toIdeal := (LinearMap.toSpanSingleton H J.toIdeal x).restrictScalars R
  have hzero : TensorProduct.map m q (Coalgebra.comul (R := R) u) = 0 := by
    apply Module.Flat.rTensor_preserves_injective_linearMap (M := B)
      (J.toIdeal.subtype.restrictScalars R) J.toIdeal.subtype_injective
    rw [map_zero, ← J.tmul_one_mul_map_comul_eq_zero hu (mem_toIdeal.mp x.property)]
    generalize Coalgebra.comul (R := R) u = c
    induction c with
    | tmul a b => simp [m, q, mul_comm]
    | add a b ha hb => simp only [map_add, mul_add, ha, hb]
  -- Substitute `t = g⁻¹`; this makes sense on `J ⊗ (H ⧸ J)` with values in `J ⧸ J ^ 2`.
  have : IsScalarTower R B J.toIdeal.Cotangent := .to₁₃₄ R H B _
  let Λ : J.toIdeal ⊗[R] B →ₗ[R] J.toIdeal.Cotangent :=
    TensorProduct.lift (((Algebra.lsmul R R J.toIdeal.Cotangent).toLinearMap ∘ₗ
      HopfAlgebra.antipode R (A := B)).flip ∘ₗ J.toIdeal.toCotangent.restrictScalars R)
  have hΛ (c : H ⊗[R] H) : Λ (TensorProduct.map m q c) =
      LinearMap.mul' R H ((HopfAlgebra.antipode R).lTensor H c) • J.toIdeal.toCotangent x := by
    induction c with
    | tmul a b =>
      have hab : Λ (m a ⊗ₜ q b) =
          Ideal.Quotient.mk J.toIdeal (HopfAlgebra.antipode R b) •
            J.toIdeal.toCotangent (a • x) := by
        simp [Λ, m, q, B]
      rw [TensorProduct.map_tmul, hab, ← Ideal.Quotient.algebraMap_eq, algebraMap_smul]
      simp [mul_smul, smul_comm a]
    | add a b ha hb => simp only [map_add, add_smul, ha, hb]
  have h := hΛ (Coalgebra.comul (R := R) u)
  rw [hzero, map_zero, HopfAlgebra.mul_antipode_lTensor_comul_apply, hu1, map_one, one_smul] at h
  exact h.symm

end TauCeti.HopfIdeal
