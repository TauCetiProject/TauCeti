/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wentao Li
-/
module
public import TauCeti.NumberTheory.QuadraticOrder.Basic
public import TauCeti.NumberTheory.QuadraticOrder.Product
import TauCeti.Data.Int.MulPred

/-!
# Square-discriminant quadratic orders

For a nonzero integer `s`, the canonical order of discriminant `s²` is isomorphic to
`{(x, y) : ℤ × ℤ | s ∣ x - y}`. The isomorphism agrees with the rational splitting
at the two roots `s` and `-s`, so it identifies the actual embedded orders.

This transfers the congruence product order's unit count to the canonical order.
At discriminant one the order is the full integer product, with four units.

## References

* D. A. Cox, *Primes of the Form x² + ny²*, §7.
-/

public section
open QuadraticAlgebra
namespace TauCeti.QuadraticOrder

private theorem two_mul_sq_sub_ediv_two (s : ℤ) :
    2 * ((s ^ 2 - s) / 2) = s ^ 2 - s :=
  Int.mul_ediv_cancel' (Int.two_dvd_sq_sub_self s)

private def integralEquivProductModel (s : ℤ) :
    QuadraticAlgebra ℤ ((s ^ 2 - (s ^ 2) ^ 2) / 4) (s ^ 2) ≃ₐ[ℤ]
      QuadraticAlgebra ℤ 0 s :=
  QuadraticAlgebra.changeGeneratorEquiv 0 s 1 ((s ^ 2 - s) / 2)
    (by
      have hd := parameter_discr (s ^ 2) (by rw [Int.sq_emod_four]; omega)
      rw [QuadraticAlgebra.discr_def] at hd
      have hq := two_mul_sq_sub_ediv_two s
      simp only [Units.val_one, one_pow, mul_zero, one_mul, zero_sub]
      nlinarith [sq_nonneg (s ^ 2 - 2 * ((s ^ 2 - s) / 2) - s)])
    (by simp only [Units.val_one, one_mul]; have hq := two_mul_sq_sub_ediv_two s; omega)

private theorem integralEquivProductModel_apply (s : ℤ)
    (z : QuadraticAlgebra ℤ ((s ^ 2 - (s ^ 2) ^ 2) / 4) (s ^ 2)) :
    integralEquivProductModel s z = ⟨z.re + ((s ^ 2 - s) / 2) * z.im, z.im⟩ := by
  ext <;> simp [integralEquivProductModel, mul_comm]

/-- The canonical order of nonzero square discriminant is the integer congruence product order. -/
noncomputable def equivProductOfSq (s : ℤ) (hs : s ≠ 0) :
    toSubalgebra (s ^ 2) (by rw [Int.sq_emod_four]; omega) ≃ₐ[ℤ] productSubalgebra s :=
  (equivToSubalgebra (s ^ 2) (by rw [Int.sq_emod_four]; omega)).symm.trans
    ((integralEquivProductModel s).trans
      (equivProductSubalgebra s (IsRegular.of_ne_zero hs).left))

private theorem coe_shift (s : ℤ) :
    (((s ^ 2 - s) / 2 : ℤ) : ℚ) = ((s : ℚ) ^ 2 - s) / 2 := by
  have h : (2 : ℚ) * (((s ^ 2 - s) / 2 : ℤ) : ℚ) = (s : ℚ) ^ 2 - s := by
    exact_mod_cast two_mul_sq_sub_ediv_two s
  linarith

/-- The order isomorphism evaluates the shifted integral generator in both coordinates. -/
@[simp] theorem coe_equivProductOfSq_apply (s : ℤ) (hs : s ≠ 0)
    (z : QuadraticAlgebra ℤ ((s ^ 2 - (s ^ 2) ^ 2) / 4) (s ^ 2)) :
    (equivProductOfSq s hs
      (equivToSubalgebra (s ^ 2) (by rw [Int.sq_emod_four]; omega) z) : ℤ × ℤ) =
      (z.re + (((s ^ 2 - s) / 2) + s) * z.im, z.re + ((s ^ 2 - s) / 2) * z.im) := by
  simp [equivProductOfSq, AlgEquiv.trans_apply, integralEquivProductModel_apply]
  ring

/-- The first rational coordinate of `equivProductOfSq` evaluates at the root `s`. -/
theorem coe_equivProductOfSq_fst (s : ℤ) (hs : s ≠ 0)
    (z : toSubalgebra (s ^ 2) (by rw [Int.sq_emod_four]; omega)) :
    ((equivProductOfSq s hs z : ℤ × ℤ).1 : ℚ) =
      (z : QuadraticAlgebra ℚ ((s ^ 2 : ℤ) : ℚ) 0).re +
        s * (z : QuadraticAlgebra ℚ ((s ^ 2 : ℤ) : ℚ) 0).im := by
  obtain ⟨w, rfl⟩ := (equivToSubalgebra (s ^ 2) (by rw [Int.sq_emod_four]; omega)).surjective z
  rw [coe_equivToSubalgebra_apply, lift_apply, coe_equivProductOfSq_apply]
  simp [Algebra.smul_def, coe_shift]
  ring

/-- The second rational coordinate of `equivProductOfSq` evaluates at the root `-s`. -/
theorem coe_equivProductOfSq_snd (s : ℤ) (hs : s ≠ 0)
    (z : toSubalgebra (s ^ 2) (by rw [Int.sq_emod_four]; omega)) :
    ((equivProductOfSq s hs z : ℤ × ℤ).2 : ℚ) =
      (z : QuadraticAlgebra ℚ ((s ^ 2 : ℤ) : ℚ) 0).re -
        s * (z : QuadraticAlgebra ℚ ((s ^ 2 : ℤ) : ℚ) 0).im := by
  obtain ⟨w, rfl⟩ := (equivToSubalgebra (s ^ 2) (by rw [Int.sq_emod_four]; omega)).surjective z
  rw [coe_equivToSubalgebra_apply, lift_apply, coe_equivProductOfSq_apply]
  simp [Algebra.smul_def, coe_shift]
  ring

/-- The order isomorphism agrees with any unital additive map sending `ω` to `(s, -s)`,
in particular Mathlib's `QuadraticAlgebra.algEquivProdOfDiscrSq`. -/
theorem equivProductOfSq_commutes {F : Type*} (s : ℤ) (hs : s ≠ 0)
    [FunLike F (QuadraticAlgebra ℚ ((s ^ 2 : ℤ) : ℚ) 0) (ℚ × ℚ)]
    [AddMonoidHomClass F (QuadraticAlgebra ℚ ((s ^ 2 : ℤ) : ℚ) 0) (ℚ × ℚ)]
    [OneHomClass F (QuadraticAlgebra ℚ ((s ^ 2 : ℤ) : ℚ) 0) (ℚ × ℚ)]
    (f : F) (hf : f ω = ((s : ℚ), -(s : ℚ)))
    (z : toSubalgebra (s ^ 2) (by rw [Int.sq_emod_four]; omega)) :
    f (z : QuadraticAlgebra ℚ ((s ^ 2 : ℤ) : ℚ) 0) =
      (((equivProductOfSq s hs z : ℤ × ℤ).1 : ℚ),
        ((equivProductOfSq s hs z : ℤ × ℤ).2 : ℚ)) := by
  rw [← re_smul_add_im_smul (z : QuadraticAlgebra ℚ ((s ^ 2 : ℤ) : ℚ) 0),
    map_add, map_rat_smul, map_rat_smul, map_one, hf]
  ext <;> simp [coe_equivProductOfSq_fst, coe_equivProductOfSq_snd, mul_comm, sub_eq_add_neg]

private theorem map_toSubalgebra_of_eq (s : ℤ)
    (e : QuadraticAlgebra ℚ ((s ^ 2 : ℤ) : ℚ) 0 ≃ₐ[ℚ] ℚ × ℚ)
    (he : e ω = ((s : ℚ), -(s : ℚ))) :
    (toSubalgebra (s ^ 2) (by rw [Int.sq_emod_four]; omega)).map
      (e.toAlgHom.restrictScalars ℤ) =
      (productSubalgebra s).map
        (AlgHom.prodMap (Algebra.ofId ℤ ℚ) (Algebra.ofId ℤ ℚ)) := by
  have hs : s ≠ 0 := by
    rintro rfl
    have h : (ω : QuadraticAlgebra ℚ ((0 ^ 2 : ℤ) : ℚ) 0) = 0 :=
      e.injective (by rw [he, map_zero]; simp)
    exact one_ne_zero (congrArg QuadraticAlgebra.im h)
  ext y
  rw [Subalgebra.mem_map, Subalgebra.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    let z : toSubalgebra (s ^ 2) (by rw [Int.sq_emod_four]; omega) := ⟨x, hx⟩
    exact ⟨(equivProductOfSq s hs z : ℤ × ℤ), (equivProductOfSq s hs z).property,
      (equivProductOfSq_commutes s hs e he z).symm⟩
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨z, hz⟩ := (equivProductOfSq s hs).surjective ⟨v, hv⟩
    refine ⟨z, z.property, ?_⟩
    have hvz : (equivProductOfSq s hs z : ℤ × ℤ) = v := congrArg Subtype.val hz
    rw [← hvz]
    exact equivProductOfSq_commutes s hs e he z

/-- Any rational splitting identifies the embedded canonical order with the embedded congruence
product order. -/
theorem map_toSubalgebra_of_sq (s : ℤ)
    (e : QuadraticAlgebra ℚ ((s ^ 2 : ℤ) : ℚ) 0 ≃ₐ[ℚ] ℚ × ℚ) :
    (toSubalgebra (s ^ 2) (by rw [Int.sq_emod_four]; omega)).map
      (e.toAlgHom.restrictScalars ℤ) =
      (productSubalgebra s).map
        (AlgHom.prodMap (Algebra.ofId ℤ ℚ) (Algebra.ofId ℤ ℚ)) := by
  have hω := congrArg e (omega_mul_omega_eq_add (R := ℚ) (a := ((s ^ 2 : ℤ) : ℚ)) (b := 0))
  have h1 : (e ω).1 ^ 2 = (s : ℚ) ^ 2 := by simpa [sq] using congrArg Prod.fst hω
  have h2 : (e ω).2 ^ 2 = (s : ℚ) ^ 2 := by simpa [sq] using congrArg Prod.snd hω
  have hne : (e ω).1 ≠ (e ω).2 := by
    intro heq
    have h10 := congrArg e (re_smul_add_im_smul (e.symm (1, 0)))
    simp only [AlgEquiv.apply_symm_apply, map_add, map_smul, map_one, Prod.ext_iff,
      Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_one, Prod.snd_one,
      smul_eq_mul, mul_one, heq] at h10
    exact one_ne_zero (h10.1.symm.trans h10.2)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with h1' | h1' <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2 with h2' | h2'
  · exact (hne (h1'.trans h2'.symm)).elim
  · exact map_toSubalgebra_of_eq s e (Prod.ext h1' h2')
  · let sw : (ℚ × ℚ) ≃ₐ[ℚ] (ℚ × ℚ) := { RingEquiv.prodComm with map_smul' := fun _ _ ↦ rfl }
    have hsw : ((productSubalgebra s).map
        (AlgHom.prodMap (Algebra.ofId ℤ ℚ) (Algebra.ofId ℤ ℚ))).map
          (sw.toAlgHom.restrictScalars ℤ) =
        (productSubalgebra s).map
          (AlgHom.prodMap (Algebra.ofId ℤ ℚ) (Algebra.ofId ℤ ℚ)) := by
      have hswap (v : ℤ × ℤ) : v.swap ∈ productSubalgebra s ↔ v ∈ productSubalgebra s := by
        simp [dvd_sub_comm]
      ext y
      simp only [Subalgebra.mem_map]
      constructor
      · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        exact ⟨v.swap, (hswap v).mpr hv, rfl⟩
      · rintro ⟨v, hv, rfl⟩
        exact ⟨(v.2, v.1), ⟨v.swap, (hswap v).mpr hv, rfl⟩, rfl⟩
    have hcomp : (sw.toAlgHom.restrictScalars ℤ).comp
        ((e.trans sw).toAlgHom.restrictScalars ℤ) = e.toAlgHom.restrictScalars ℤ := by
      ext x <;> rfl
    have h' := congrArg (Subalgebra.map (sw.toAlgHom.restrictScalars ℤ))
      (map_toSubalgebra_of_eq s (e.trans sw) (Prod.ext h2' h1'))
    rwa [Subalgebra.map_map, hcomp, hsw] at h'
  · exact (hne (h1'.trans h2'.symm)).elim

/-- The unit group of the square-discriminant order has cardinality four when `s ∣ 2`,
and two otherwise. -/
theorem card_units_toSubalgebra_sq (s : ℤ) (hs : s ≠ 0) :
    Nat.card (Units (toSubalgebra (s ^ 2) (by rw [Int.sq_emod_four]; omega))) =
      if s ∣ 2 then 4 else 2 := by
  rw [Nat.card_congr (Units.mapEquiv (equivProductOfSq s hs).toRingEquiv.toMulEquiv).toEquiv]
  exact card_units_productSubalgebra s

/-- At discriminant one the canonical order is the full integer product. -/
noncomputable def equivProdOfOne : toSubalgebra 1 (by decide) ≃ₐ[ℤ] ℤ × ℤ :=
  (equivProductOfSq 1 (by decide)).trans
    ((Subalgebra.equivOfEq _ _ productSubalgebra_one).trans (Subalgebra.topEquiv))

/-- The rational coordinates of the discriminant-one order equivalence evaluate at both roots. -/
@[simp↓] theorem coe_equivProdOfOne_apply (z : toSubalgebra 1 (by decide)) :
    (((equivProdOfOne z).1 : ℚ), ((equivProdOfOne z).2 : ℚ)) =
      ((z : QuadraticAlgebra ℚ ((1 : ℤ) : ℚ) 0).re +
        (z : QuadraticAlgebra ℚ ((1 : ℤ) : ℚ) 0).im,
       (z : QuadraticAlgebra ℚ ((1 : ℤ) : ℚ) 0).re -
        (z : QuadraticAlgebra ℚ ((1 : ℤ) : ℚ) 0).im) := by
  have h₁ := coe_equivProductOfSq_fst 1 (by decide) z
  have h₂ := coe_equivProductOfSq_snd 1 (by decide) z
  ext
  · simpa [equivProdOfOne] using h₁
  · simpa [equivProdOfOne] using h₂

/-- The discriminant-one order has four units. -/
theorem card_units_toSubalgebra_one :
    Nat.card (Units (toSubalgebra 1 (by decide))) = 4 := by
  simpa using card_units_toSubalgebra_sq 1 (by decide)

end TauCeti.QuadraticOrder
