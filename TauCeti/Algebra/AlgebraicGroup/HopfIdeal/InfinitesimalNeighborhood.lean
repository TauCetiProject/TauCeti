/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Finiteness.Nakayama
import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Connected
import TauCeti.LinearAlgebra.TensorProduct.Basis

/-!
# Closed subgroups containing every infinitesimal neighbourhood of the identity

Let `G = Spec H` be a connected affine group scheme of finite type over a field, with augmentation
ideal `I`. The closed subscheme `Spec (H ⧸ I ^ n)` is the infinitesimal neighbourhood of order
`n - 1` of the identity. This file proves that **a closed subgroup of `G` that contains every
infinitesimal neighbourhood of the identity is all of `G`**: a Hopf ideal `J` with `J ≤ I ^ n` for
all `n` is zero.

Neither the group nor the subgroup need be smooth. If the subgroup is smooth, the first-order
neighbourhood suffices: a smooth closed subgroup with the full Lie algebra is everything
(`TauCeti.HopfIdeal.eq_bot_of_lieSubalgebra_eq_top`). For a general subgroup this fails, and all
orders are needed: in characteristic `p`, the kernel of Frobenius in the additive group has the full
Lie algebra.

## Proof

By Krull's intersection theorem there is `u` in the annihilator `A` of `J` with `ε u = 1`: the
subgroup `V(J)` agrees with `G` near the identity. Translation by the points of `V(J)` spreads this
over `V(J)`. In formulas, the coaction of `V(J)` maps `A` into `A ⊗ (H ⧸ J)`, so `A` and `J`
generate the unit ideal and `J` is idempotent. Then `V(J)` is open and closed in the connected
`G`.

## Main results

* `TauCeti.HopfIdeal.eq_bot_of_forall_toIdeal_le_pow_augmentationIdeal`: over a field, a Hopf ideal
  of a finite-type commutative Hopf algebra with connected spectrum that lies in every power of the
  augmentation ideal is zero.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 10.
-/

public section

open scoped TensorProduct
open WithConv Algebra.TensorProduct

namespace TauCeti.HopfIdeal

section Annihilator

variable {R H : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]

/-- The morphism `(g, t) ↦ g t⁻¹` from `G × V(J)` to `G` carries `V(J) × V(J)` into `V(J)`: it pulls
`J` back into the extension of `J` along the first factor. -/
private theorem mul_inv_ofConv_mem_map (J : HopfIdeal R H) {x : H} (hx : x ∈ J) :
    ((toConv includeLeft : WithConv (H →ₐ[R] H ⊗[R] (H ⧸ J.toIdeal))) *
      (BialgHom.mapDomain (Bialgebra.Quotient.mkBialgHom (R := R) J.toIdeal)
        (toConv includeRight))⁻¹).ofConv x ∈
      J.toIdeal.map (includeLeftRingHom : H →+* H ⊗[R] (H ⧸ J.toIdeal)) := by
  let B := H ⧸ J.toIdeal
  let q := Bialgebra.Quotient.mkBialgHom (R := R) J.toIdeal
  let r : WithConv (B →ₐ[R] H ⊗[R] B) := toConv includeRight
  let θ : H ⊗[R] B →ₐ[R] B ⊗[R] B :=
    Algebra.TensorProduct.map (Ideal.Quotient.mkₐ R J.toIdeal) (AlgHom.id R B)
  have hker : RingHom.ker (θ : H ⊗[R] B →+* B ⊗[R] B) = J.toIdeal.map includeLeftRingHom := by
    rw [rTensor_ker _ (Ideal.Quotient.mkₐ_surjective R J.toIdeal), Ideal.Quotient.mkₐ_ker]
  rw [← hker, RingHom.mem_ker]
  -- Both factors become points of the subgroup, so their product kills `J`.
  let s : WithConv (B →ₐ[R] B ⊗[R] B) := toConv includeLeft * (toConv includeRight)⁻¹
  have hθ : AlgHom.mapValue θ (toConv includeLeft * (BialgHom.mapDomain q r)⁻¹) =
      BialgHom.mapDomain q s := by
    have hg : AlgHom.mapValue θ (toConv includeLeft) =
        BialgHom.mapDomain q (toConv includeLeft) := by
      apply ofConv_injective
      ext a
      simp [θ, q, B, AlgHom.mapValue_apply, BialgHom.mapDomain_apply]
    have ht : AlgHom.mapValue θ (BialgHom.mapDomain q r) =
        BialgHom.mapDomain q (toConv includeRight) := by
      apply ofConv_injective
      ext a
      simp [θ, r, AlgHom.mapValue_apply, BialgHom.mapDomain_apply]
    rw [map_mul, map_inv (AlgHom.mapValue θ) (BialgHom.mapDomain q r), hg, ht, map_mul,
      map_inv (BialgHom.mapDomain (A := B ⊗[R] B) q)]
  have hq : q x = 0 := by
    rw [Bialgebra.Quotient.mkBialgHom_apply, Ideal.Quotient.eq_zero_iff_mem]
    exact mem_toIdeal.mpr hx
  have h : (AlgHom.mapValue θ (toConv includeLeft * (BialgHom.mapDomain q r)⁻¹)).ofConv x = 0 := by
    rw [hθ, BialgHom.mapDomain_apply]
    simp [hq]
  rwa [AlgHom.mapValue_apply] at h

/-- The coaction of the subgroup `V(J)` maps the annihilator of `J` to elements that `J ⊗ 1`
annihilates: the open set on which `V(J)` agrees with `G` is stable under translation by `V(J)`. -/
private theorem tmul_one_mul_map_comul_eq_zero (J : HopfIdeal R H) {u x : H}
    (hu : u ∈ J.toIdeal.annihilator) (hx : x ∈ J) :
    (x ⊗ₜ[R] (1 : H ⧸ J.toIdeal)) *
      Algebra.TensorProduct.map (AlgHom.id R H) (Ideal.Quotient.mkₐ R J.toIdeal)
        (Coalgebra.comul (R := R) u) = 0 := by
  let B := H ⧸ J.toIdeal
  let q := Bialgebra.Quotient.mkBialgHom (R := R) J.toIdeal
  let g : WithConv (H →ₐ[R] H ⊗[R] B) := toConv includeLeft
  let r : WithConv (B →ₐ[R] H ⊗[R] B) := toConv includeRight
  let t : WithConv (H →ₐ[R] H ⊗[R] B) := BialgHom.mapDomain q r
  -- The shear `(g, t) ↦ (g t, t)` carries the function `y (g, t) = x (g t⁻¹)` to `x ⊗ 1`.
  let φ : H ⊗[R] B →ₐ[R] H ⊗[R] B := lift (g * t).ofConv includeRight fun _ _ ↦ .all _ _
  let y : H ⊗[R] B := (g * t⁻¹).ofConv x
  have hφ (a : H) : φ (a ⊗ₜ 1) = (g * t).ofConv a := by
    rw [lift_tmul, map_one, mul_one]
  have hφy : φ y = x ⊗ₜ 1 := by
    have hg : AlgHom.mapValue φ g = g * t := by
      apply ofConv_injective
      simp [φ, g, AlgHom.mapValue_apply]
    have ht : AlgHom.mapValue φ t = t := by
      apply ofConv_injective
      ext a
      simp [φ, t, r, AlgHom.mapValue_apply, BialgHom.mapDomain_apply]
    have h : AlgHom.mapValue φ (g * t⁻¹) = g := by
      rw [map_mul, map_inv (AlgHom.mapValue φ) t, hg, ht]
      exact mul_inv_cancel_right g t
    simpa [AlgHom.mapValue_apply, g] using congrArg (fun p ↦ p.ofConv x) h
  have hyu : y * (u ⊗ₜ 1) = 0 := by
    have hle : J.toIdeal.map (includeLeftRingHom : H →+* H ⊗[R] B) ≤
        (Ideal.span {u ⊗ₜ[R] (1 : B)}).annihilator := by
      refine Ideal.map_le_iff_le_comap.mpr fun a ha ↦ ?_
      rw [Ideal.mem_comap, Submodule.mem_annihilator_span_singleton, includeLeftRingHom_apply,
        smul_eq_mul, tmul_mul_tmul, mul_one, mul_comm a u, ← smul_eq_mul u,
        Submodule.mem_annihilator.mp hu a ha, TensorProduct.zero_tmul]
    exact (Submodule.mem_annihilator_span_singleton _ _).mp (hle (J.mul_inv_ofConv_mem_map hx))
  have h := congrArg φ hyu
  rw [map_mul, map_zero, hφy, hφ] at h
  rw [← h, AlgHom.convMul_apply]
  congr 1
  induction Coalgebra.comul (R := R) u with
  | tmul a b => simp [g, t, r, q, BialgHom.mapDomain_apply]
  | add a b ha hb => simp only [map_add, ha, hb]

/-- The annihilator of a Hopf ideal is stable under the coaction of the subgroup it defines. -/
private theorem map_comul_mem_range (J : HopfIdeal R H) [Module.Projective R (H ⧸ J.toIdeal)]
    {u : H} (hu : u ∈ J.toIdeal.annihilator) :
    Algebra.TensorProduct.map (AlgHom.id R H) (Ideal.Quotient.mkₐ R J.toIdeal)
        (Coalgebra.comul (R := R) u) ∈
      LinearMap.range (TensorProduct.map (J.toIdeal.annihilator.restrictScalars R).subtype
        (LinearMap.id : (H ⧸ J.toIdeal) →ₗ[R] _)) := by
  rw [Submodule.tensor_mem_range_iff_forall_tensorComponent_mem]
  intro f
  rw [Submodule.restrictScalars_mem, Submodule.mem_annihilator]
  intro x hx
  have h := congrArg (LinearMap.tensorComponent f)
    (J.tmul_one_mul_map_comul_eq_zero hu (mem_toIdeal.mp hx))
  rw [map_zero] at h
  rw [smul_eq_mul, mul_comm, ← h]
  generalize Algebra.TensorProduct.map (AlgHom.id R H) (Ideal.Quotient.mkₐ R J.toIdeal)
      (Coalgebra.comul (R := R) u) = c
  induction c with
  | tmul a b => simp
  | add a b ha hb => simp only [map_add, mul_add, ha, hb]

/-- The antipode preserves the annihilator of a Hopf ideal. -/
private theorem antipode_mem_annihilator (J : HopfIdeal R H) {a : H}
    (ha : a ∈ J.toIdeal.annihilator) : HopfAlgebra.antipode R a ∈ J.toIdeal.annihilator := by
  rw [Submodule.mem_annihilator] at ha ⊢
  intro x hx
  have h := congrArg (HopfAlgebra.antipode R)
    (ha _ (mem_toIdeal.mpr (J.antipode_mem (mem_toIdeal.mp hx))))
  rwa [smul_eq_mul, HopfAlgebra.antipode_mul_antidistrib, map_zero,
    show HopfAlgebra.antipode R (HopfAlgebra.antipode R x) = x from
      AlgHom.apply_antipode_antipode (AlgHom.id R H) x, mul_comm] at h

/-- If the annihilator of a Hopf ideal contains a function with value `1` at the identity, the Hopf
ideal is idempotent: a closed subgroup that agrees with `G` near the identity is open. -/
private theorem isIdempotentElem_toIdeal_of_mem_annihilator (J : HopfIdeal R H)
    [Module.Projective R (H ⧸ J.toIdeal)] {u : H} (hu : u ∈ J.toIdeal.annihilator)
    (hu1 : Coalgebra.counit (R := R) u = 1) : IsIdempotentElem J.toIdeal := by
  let A := J.toIdeal.annihilator
  have htop : J.toIdeal ⊔ A = ⊤ := by
    let K := J.toIdeal ⊔ A
    -- Evaluate the coaction of `u` at `(r⁻¹, r)` for the universal point `r` of `V(K) ≤ V(J)`:
    -- the result is the value `1` of `u` at the identity, and it is zero because `A ≤ K`.
    let r : WithConv (H →ₐ[R] H ⧸ K) := toConv (Ideal.Quotient.mkₐ R K)
    let Θ : H ⊗[R] (H ⧸ J.toIdeal) →ₐ[R] H ⧸ K := lift r⁻¹.ofConv
      (Ideal.Quotient.factorₐ R le_sup_left) fun _ _ ↦ .all _ _
    have h1 : Θ (Algebra.TensorProduct.map (AlgHom.id R H) (Ideal.Quotient.mkₐ R J.toIdeal)
        (Coalgebra.comul (R := R) u)) = 1 := by
      have h := congrArg (fun p ↦ p.ofConv u) (inv_mul_cancel r)
      simp only [AlgHom.convOne_apply, hu1, map_one] at h
      rw [← h, AlgHom.convMul_apply]
      generalize Coalgebra.comul (R := R) u = c
      induction c with
      | tmul a b => simp [Θ, r]
      | add a b ha hb => simp only [map_add, ha, hb]
    obtain ⟨w, hw⟩ := J.map_comul_mem_range hu
    rw [← hw] at h1
    have h0 : Θ (TensorProduct.map (A.restrictScalars R).subtype LinearMap.id w) = 0 := by
      clear hw h1
      induction w with
      | tmul a b =>
        have ha : r⁻¹.ofConv (a : H) = 0 :=
          (WithConv.algHom_inv_apply r _).trans (Ideal.Quotient.eq_zero_iff_mem.mpr
            (Ideal.mem_sup_right (J.antipode_mem_annihilator a.property)))
        rw [TensorProduct.map_tmul, lift_tmul, Submodule.subtype_apply, ha, zero_mul]
      | add a b ha hb => simp only [map_add, ha, hb, add_zero]
    rw [h1] at h0
    exact Ideal.Quotient.subsingleton_iff.mp (subsingleton_of_zero_eq_one h0.symm)
  have hA : J.toIdeal * A = ⊥ := by
    rw [mul_comm]
    exact Submodule.annihilator_smul _
  calc J.toIdeal * J.toIdeal = J.toIdeal * (J.toIdeal ⊔ A) := by
        rw [Ideal.mul_sup, hA, sup_bot_eq]
    _ = J.toIdeal := by rw [htop, Ideal.mul_top]

end Annihilator

variable {k H : Type*} [Field k] [CommRing H] [HopfAlgebra k H]

/-- **A closed subgroup of a connected group that contains every infinitesimal neighbourhood of the
identity is the whole group.** Let `H` be a commutative Hopf algebra of finite type over a field
with connected spectrum. A Hopf ideal that lies in every power of the augmentation ideal is zero.
No smoothness is needed. -/
theorem eq_bot_of_forall_toIdeal_le_pow_augmentationIdeal [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] {J : HopfIdeal k H}
    (hJ : ∀ n, J.toIdeal ≤ Bialgebra.AugmentationIdeal k H ^ n) : J = ⊥ := by
  have : IsNoetherianRing H := Algebra.FiniteType.isNoetherianRing k H
  let I := Bialgebra.AugmentationIdeal k H
  -- By Krull's intersection theorem, one element of the augmentation ideal acts as the identity
  -- on the intersection of its powers.
  obtain ⟨r, hrI, hr⟩ := Submodule.exists_mem_and_smul_eq_self_of_fg_of_le_smul I
    (⨅ n : ℕ, I ^ n • ⊤ : Submodule H H) (IsNoetherian.noetherian _) fun x hx ↦ by
      obtain ⟨r, hr⟩ := (I.mem_iInf_smul_pow_eq_bot_iff x).mp hx
      exact hr ▸ Submodule.smul_mem_smul r.property hx
  refine eq_bot_of_isIdempotentElem J (IsNoetherian.noetherian _)
    (J.isIdempotentElem_toIdeal_of_mem_annihilator (u := 1 - r) ?_ ?_)
  · refine Submodule.mem_annihilator.mpr fun x hx ↦ ?_
    rw [sub_smul, one_smul, hr x (Submodule.mem_iInf _ |>.mpr fun n ↦ by simpa using hJ n hx),
      sub_self]
  · have h : Coalgebra.counit (R := k) r = 0 := hrI
    rw [map_sub, Bialgebra.counit_one, h, sub_zero]

end TauCeti.HopfIdeal
