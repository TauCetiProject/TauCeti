/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Cyclotomic.Stickelberger.Smoothing
public import TauCeti.NumberTheory.NumberField.Cyclotomic.ClassGroupAction
import TauCeti.NumberTheory.NumberField.Cyclotomic.RootsOfUnity
import TauCeti.NumberTheory.NumberField.PowerResidueSymbol.StickelbergerPhi.Smoothing

/-!
# Stickelberger's theorem: the integral Stickelberger ideal annihilates the class group

Let `K` be the `m`-th cyclotomic field, `m ≥ 2`, and let `(ZMod m)ˣ ≃* Gal(K/ℚ)` act covariantly
on its ideal class group by `σ_a [𝔞] = [σ_a 𝔞]` (`TauCeti.cyclotomicClassGroupAction`). An element
`x = ∑_a n_a [a]` of the integral group ring `ℤ[(ZMod m)ˣ]` acts on an ideal class `c` by
`c ↦ ∏_a (σ_a c) ^ n_a`. **Stickelberger's theorem** says that every element of the integral
Stickelberger ideal `I_m = ℤ[G] θ_m ∩ ℤ[G]` (`TauCeti.stickelbergerIdeal`) acts trivially on the
whole class group, not only on its odd part, and for every conductor `m ≥ 2`, not only for primes.

The proof combines two earlier results. The positive smoothings `s_{m,b} = (b - [b]) θ_m`, for
`b` prime to `m`, generate `I_m` as an ideal (`TauCeti.stickelbergerIdeal_eq_span`), and each of
them annihilates the class group, because the smoothed Gauss sum `Ψ_b(A)` generates the ideal
`∏_σ (σ⁻¹ A) ^ ⌊b c(σ) / m⌋` (`Ideal.isPrincipal_prod_inv_smul_pow_mul_div`). The elements of
`ℤ[(ZMod m)ˣ]` acting trivially form an ideal, the kernel of the action of the group ring, so the
whole of `I_m` annihilates.

The statement is also given for the scalar extension `R ⊗[ℤ] Additive (ClassGroup (𝓞 K))` with its
Galois action `TauCeti.cyclotomicClassAction R m K`, the module in which the `p`-adic character
components of the class group are cut out: there `I_m` acts by zero through
`MonoidAlgebra.lift`.

## Main results

* `TauCeti.lift_cyclotomicClassAction_tmul`: `x = ∑_a n_a [a]` sends `r ⊗ c` to
  `r ⊗ ∏_a (σ_a c) ^ n_a`.
* `TauCeti.lift_cyclotomicClassAction_eq_zero`: every element of `I_m` acts by zero on
  `R ⊗[ℤ] Additive (ClassGroup (𝓞 K))`.
* `TauCeti.stickelbergerIdeal_annihilates`: **Stickelberger's theorem**. For `x = ∑_a n_a [a]` in
  `I_m` and every ideal class `c`, `∏_a (σ_a c) ^ n_a = 1`.

## References

* R. Sharifi, *Iwasawa theory* (lecture notes), Theorem 4.5.6.
* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., §6.2, Theorem 6.10.
-/

public section

open NumberField IsCyclotomicExtension.Rat MonoidAlgebra
open scoped TensorProduct Pointwise nonZeroDivisors

namespace TauCeti

variable {R : Type*} [Ring R] {m : ℕ} [NeZero m] {K : Type*} [Field K] [NumberField K]
  [IsCyclotomicExtension {m} ℚ K]

/-- **The group-ring action on pure tensors.** The element `x = ∑_a n_a [a]` of `ℤ[(ZMod m)ˣ]`
acts on `R ⊗[ℤ] Additive (ClassGroup (𝓞 K))` through the cyclotomic class action by sending
`r ⊗ c` to `r ⊗ ∏_a (σ_a c) ^ n_a`. -/
@[simp]
theorem lift_cyclotomicClassAction_tmul (x : MonoidAlgebra ℤ (ZMod m)ˣ) (r : R)
    (c : ClassGroup (𝓞 K)) :
    lift ℤ _ (ZMod m)ˣ (cyclotomicClassAction R m K) x (r ⊗ₜ Additive.ofMul c) =
      r ⊗ₜ Additive.ofMul (∏ a : (ZMod m)ˣ, cyclotomicClassGroupAction m K a c ^ x.coeff a) := by
  rw [lift_apply, Finsupp.sum_fintype _ _ (by simp), LinearMap.sum_apply,
    ofMul_prod, TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [LinearMap.smul_apply, cyclotomicClassAction_tmul, ofMul_zpow, TensorProduct.tmul_smul]

/-- A positive smoothing `s_{m,b}`, `b` prime to `m`, annihilates the class group: this is
`Ideal.isPrincipal_prod_inv_smul_pow_mul_div`, reindexed from `Gal(K/ℚ)` to `(ZMod m)ˣ` and read
on ideal classes. -/
private theorem prod_cyclotomicClassGroupAction_zpow_coeff_smoothedStickelberger (hm : 2 ≤ m)
    {b : ℕ} (hb : b.Coprime m) (c : ClassGroup (𝓞 K)) :
    ∏ a : (ZMod m)ˣ,
      cyclotomicClassGroupAction m K a c ^ (smoothedStickelberger m b).coeff a = 1 := by
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective c
  have key (J : (Ideal (𝓞 K))⁰) (hJ : J.val.IsPrincipal) : ClassGroup.mk0 J = 1 :=
    (ClassGroup.mk0_eq_one_iff J.property).2 hJ
  simp only [coeff_smoothedStickelberger, zpow_natCast, cyclotomicClassGroupAction_mk0,
    ← map_pow, ← map_prod]
  refine key _ ?_
  simp only [Submonoid.coe_finsetProd, SubmonoidClass.coe_pow]
  convert Ideal.isPrincipal_prod_inv_smul_pow_mul_div hm hb I.val using 1
  -- Reindex `Gal(K/ℚ)` by `a ↦ σ_{a⁻¹}`: then `σ⁻¹ = σ_a`, and the class of `σ` is `a⁻¹`.
  refine Fintype.prod_equiv ((Equiv.inv _).trans (galEquivZMod m K).symm.toEquiv) _ _ fun a ↦ ?_
  simp only [Equiv.trans_apply, Equiv.inv_apply, MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv,
    MulEquiv.apply_symm_apply, map_inv, inv_inv, Ideal.pointwise_smul_def]
  -- The restriction of `σ_a` to `𝓞 K` is the action of `σ_a` on integers.
  have hσ : (RingOfIntegers.mapRingEquiv ((galEquivZMod m K).symm a).toRingEquiv : 𝓞 K →+* 𝓞 K) =
      MulSemiringAction.toRingHom Gal(K/ℚ) (𝓞 K) ((galEquivZMod m K).symm a) :=
    RingHom.ext fun y ↦ RingOfIntegers.ext <| by
      simp [RingOfIntegers.mapRingEquiv_apply, RingOfIntegers.coe_smul', AlgEquiv.smul_def]
  rw [hσ]

variable (R K) in
/-- **The integral Stickelberger ideal acts by zero on the scalar-extended class group.** Let `K`
be the `m`-th cyclotomic field, `m ≥ 2`. Every element of the integral Stickelberger ideal `I_m`
acts by zero on `R ⊗[ℤ] Additive (ClassGroup (𝓞 K))` through the cyclotomic class action. -/
theorem lift_cyclotomicClassAction_eq_zero (hm : 2 ≤ m) {x : MonoidAlgebra ℤ (ZMod m)ˣ}
    (hx : x ∈ stickelbergerIdeal m) :
    lift ℤ _ (ZMod m)ˣ (cyclotomicClassAction R m K) x = 0 := by
  -- The elements acting by zero form the kernel of the action, an ideal containing every
  -- generator `s_{m,b}` of `I_m`.
  rw [stickelbergerIdeal_eq_span] at hx
  refine (Ideal.span_le (I := RingHom.ker
    (lift ℤ _ (ZMod m)ˣ (cyclotomicClassAction R m K)).toRingHom)).2 ?_ hx
  rintro _ ⟨b, rfl⟩
  rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  refine TensorProduct.AlgebraTensorModule.ext fun r c ↦ ?_
  rw [← ofMul_toMul c, lift_cyclotomicClassAction_tmul,
    prod_cyclotomicClassGroupAction_zpow_coeff_smoothedStickelberger hm b.property, ofMul_one,
    TensorProduct.tmul_zero, LinearMap.zero_apply]

/-- **Stickelberger's theorem.** Let `K` be the `m`-th cyclotomic field, `m ≥ 2`, with
`(ZMod m)ˣ` acting on its ideal class group by `σ_a [𝔞] = [σ_a 𝔞]`. Every element
`x = ∑_a n_a [a]` of the integral Stickelberger ideal `I_m = ℤ[G] θ_m ∩ ℤ[G]` annihilates the
whole class group: `∏_a (σ_a c) ^ n_a = 1` for every ideal class `c`. -/
theorem stickelbergerIdeal_annihilates (hm : 2 ≤ m) {x : MonoidAlgebra ℤ (ZMod m)ˣ}
    (hx : x ∈ stickelbergerIdeal m) (c : ClassGroup (𝓞 K)) :
    ∏ a : (ZMod m)ˣ, cyclotomicClassGroupAction m K a c ^ x.coeff a = 1 := by
  have h := congrArg (TensorProduct.lid ℤ _)
    (LinearMap.congr_fun (lift_cyclotomicClassAction_eq_zero ℤ K hm hx)
      (1 ⊗ₜ Additive.ofMul c))
  rw [lift_cyclotomicClassAction_tmul, TensorProduct.lid_tmul, one_smul, LinearMap.zero_apply,
    map_zero, ofMul_eq_zero] at h
  exact h

end TauCeti
