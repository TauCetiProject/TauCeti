/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wentao Li
-/
module
public import TauCeti.NumberTheory.QuadraticOrder.Basic
public import TauCeti.NumberTheory.QuadraticOrder.Product
import Mathlib.Algebra.Algebra.Hom.Rat
import TauCeti.Algebra.QuadraticAlgebra.Split
import TauCeti.Data.Int.MulPred

/-!
# Square-discriminant quadratic orders

For a nonzero integer `s`, the canonical order of discriminant `s²` is isomorphic to
`{(x, y) : ℤ × ℤ | s ∣ x - y}`. On rational coordinates the isomorphism evaluates at the
roots `s` and `-s` (`re ± s·im`), agreeing with any unital additive map sending `ω` to
`(s, -s)`. Consequently, any injective `ℤ`-algebra map `QuadraticAlgebra ℚ (s²) 0 →ₐ[ℤ] ℚ × ℚ`
(in particular Mathlib's `QuadraticAlgebra.algEquivProdOfDiscrSq`) identifies the embedded
canonical order with the embedded congruence product order.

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
@[simp] theorem coe_equivProductOfSq_fst (s : ℤ) (hs : s ≠ 0)
    (z : toSubalgebra (s ^ 2) (by rw [Int.sq_emod_four]; omega)) :
    ((equivProductOfSq s hs z : ℤ × ℤ).1 : ℚ) =
      (z : QuadraticAlgebra ℚ ((s ^ 2 : ℤ) : ℚ) 0).re +
        s * (z : QuadraticAlgebra ℚ ((s ^ 2 : ℤ) : ℚ) 0).im := by
  obtain ⟨w, rfl⟩ := (equivToSubalgebra (s ^ 2) (by rw [Int.sq_emod_four]; omega)).surjective z
  rw [coe_equivToSubalgebra_apply, lift_apply, coe_equivProductOfSq_apply]
  simp [Algebra.smul_def, coe_shift]
  ring

/-- The second rational coordinate of `equivProductOfSq` evaluates at the root `-s`. -/
@[simp] theorem coe_equivProductOfSq_snd (s : ℤ) (hs : s ≠ 0)
    (z : toSubalgebra (s ^ 2) (by rw [Int.sq_emod_four]; omega)) :
    ((equivProductOfSq s hs z : ℤ × ℤ).2 : ℚ) =
      (z : QuadraticAlgebra ℚ ((s ^ 2 : ℤ) : ℚ) 0).re -
        s * (z : QuadraticAlgebra ℚ ((s ^ 2 : ℤ) : ℚ) 0).im := by
  obtain ⟨w, rfl⟩ := (equivToSubalgebra (s ^ 2) (by rw [Int.sq_emod_four]; omega)).surjective z
  rw [coe_equivToSubalgebra_apply, lift_apply, coe_equivProductOfSq_apply]
  simp [Algebra.smul_def, coe_shift]
  ring

/-- The order isomorphism agrees with any unital additive map sending `ω` to `(s, -s)`,
in particular Mathlib's `QuadraticAlgebra.algEquivProdOfDiscrSq` taken at the root `2 * s`. -/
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
  ext <;> simp [mul_comm, sub_eq_add_neg]

private theorem map_swap_productSubalgebra (s : ℤ) :
    ((productSubalgebra s).map
      (AlgHom.prodMap (Algebra.ofId ℤ ℚ) (Algebra.ofId ℤ ℚ))).map
        (AlgHom.prod (AlgHom.snd ℤ ℚ ℚ) (AlgHom.fst ℤ ℚ ℚ)) =
      (productSubalgebra s).map
        (AlgHom.prodMap (Algebra.ofId ℤ ℚ) (Algebra.ofId ℤ ℚ)) := by
  have hswap (v : ℤ × ℤ) : v.swap ∈ productSubalgebra s ↔ v ∈ productSubalgebra s := by
    simp [dvd_sub_comm]
  ext y
  simp only [Subalgebra.mem_map]
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    refine ⟨v.swap, (hswap v).mpr hv, ?_⟩
    ext <;> simp [AlgHom.prodMap]
  · rintro ⟨v, hv, rfl⟩
    refine ⟨(AlgHom.prodMap (Algebra.ofId ℤ ℚ) (Algebra.ofId ℤ ℚ)) v.swap,
      ⟨v.swap, (hswap v).mpr hv, rfl⟩, ?_⟩
    ext <;> simp [AlgHom.prodMap]

private theorem map_toSubalgebra_of_sq_of_apply_omega (s : ℤ)
    (g : QuadraticAlgebra ℚ ((s ^ 2 : ℤ) : ℚ) 0 →ₐ[ℤ] ℚ × ℚ)
    (hg : Function.Injective g) (hgω : g ω = ((s : ℚ), -(s : ℚ))) :
    (toSubalgebra (s ^ 2) (by rw [Int.sq_emod_four]; omega)).map g =
      (productSubalgebra s).map
        (AlgHom.prodMap (Algebra.ofId ℤ ℚ) (Algebra.ofId ℤ ℚ)) := by
  have hs : s ≠ 0 := by
    rintro rfl
    have h : (ω : QuadraticAlgebra ℚ ((0 ^ 2 : ℤ) : ℚ) 0) = 0 :=
      hg (by rw [hgω, map_zero]; simp)
    exact one_ne_zero (congrArg QuadraticAlgebra.im h)
  ext y
  rw [Subalgebra.mem_map, Subalgebra.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    let z : toSubalgebra (s ^ 2) (by rw [Int.sq_emod_four]; omega) := ⟨x, hx⟩
    exact ⟨(equivProductOfSq s hs z : ℤ × ℤ), (equivProductOfSq s hs z).property,
      (equivProductOfSq_commutes s hs g hgω z).symm⟩
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨z, hz⟩ := (equivProductOfSq s hs).surjective ⟨v, hv⟩
    refine ⟨z, z.property, ?_⟩
    have hvz : (equivProductOfSq s hs z : ℤ × ℤ) = v := congrArg Subtype.val hz
    rw [← hvz]
    exact equivProductOfSq_commutes s hs g hgω z

/-- Any injective `ℤ`-algebra map from the rational square-discriminant algebra into `ℚ × ℚ`
(in particular any rational splitting such as Mathlib's `QuadraticAlgebra.algEquivProdOfDiscrSq`)
identifies the embedded canonical order with the embedded congruence product order. -/
theorem map_toSubalgebra_of_sq (s : ℤ)
    (f : QuadraticAlgebra ℚ ((s ^ 2 : ℤ) : ℚ) 0 →ₐ[ℤ] ℚ × ℚ)
    (hf : Function.Injective f) :
    (toSubalgebra (s ^ 2) (by rw [Int.sq_emod_four]; omega)).map f =
      (productSubalgebra s).map
        (AlgHom.prodMap (Algebra.ofId ℤ ℚ) (Algebra.ofId ℤ ℚ)) := by
  let fℚ := f.toRingHom.toRatAlgHom
  have hfℚ : Function.Injective fℚ := fun x y h ↦
    hf (by simpa only [fℚ, RingHom.toRatAlgHom_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe] using h)
  have htr : (f ω).1 + (f ω).2 = 0 := by
    simpa [fℚ] using (trace_eq_fst_add_snd_of_algHom_prod fℚ hfℚ ω).symm
  have h2 : (f ω).2 = -(f ω).1 := eq_neg_of_add_eq_zero_right htr
  have hnm : (f ω).1 * (f ω).2 = -((s ^ 2 : ℤ) : ℚ) := by
    simpa [fℚ, norm_def] using (norm_eq_fst_mul_snd_of_algHom_prod fℚ hfℚ ω).symm
  have h1 : (f ω).1 ^ 2 = (s : ℚ) ^ 2 := by
    rw [h2] at hnm
    push_cast at hnm
    linear_combination -hnm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with h1' | h1'
  · exact map_toSubalgebra_of_sq_of_apply_omega s f hf (Prod.ext h1' (by rw [h2, h1']))
  · let sw := AlgHom.prod (AlgHom.snd ℤ ℚ ℚ) (AlgHom.fst ℤ ℚ ℚ)
    have hsw_inj : Function.Injective sw :=
      Function.LeftInverse.injective (g := sw) fun p ↦ by ext <;> simp [sw]
    have hcomp : sw.comp (sw.comp f) = f := by
      ext x <;> simp [sw]
    have h' := congrArg (Subalgebra.map sw)
      (map_toSubalgebra_of_sq_of_apply_omega s (sw.comp f) (hsw_inj.comp hf)
        (by ext <;> simp [sw, h2, h1']))
    rwa [Subalgebra.map_map, hcomp, map_swap_productSubalgebra] at h'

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

/-- `equivProdOfOne` agrees with `equivProductOfSq 1` on underlying integer pairs. -/
theorem equivProdOfOne_apply (z : toSubalgebra 1 (by decide)) :
    equivProdOfOne z = (equivProductOfSq 1 (by decide) z : ℤ × ℤ) := by
  simp [equivProdOfOne]

/-- The rational coordinates of the discriminant-one order equivalence evaluate at both roots. -/
@[simp↓] theorem coe_equivProdOfOne_apply (z : toSubalgebra 1 (by decide)) :
    (((equivProdOfOne z).1 : ℚ), ((equivProdOfOne z).2 : ℚ)) =
      ((z : QuadraticAlgebra ℚ ((1 : ℤ) : ℚ) 0).re +
        (z : QuadraticAlgebra ℚ ((1 : ℤ) : ℚ) 0).im,
       (z : QuadraticAlgebra ℚ ((1 : ℤ) : ℚ) 0).re -
        (z : QuadraticAlgebra ℚ ((1 : ℤ) : ℚ) 0).im) := by
  ext
  · rw [equivProdOfOne_apply, coe_equivProductOfSq_fst 1 (by decide) z]
    simp only [Int.cast_one, one_mul]
  · rw [equivProdOfOne_apply, coe_equivProductOfSq_snd 1 (by decide) z]
    simp only [Int.cast_one, one_mul]

/-- The discriminant-one order has four units. -/
theorem card_units_toSubalgebra_one :
    Nat.card (Units (toSubalgebra 1 (by decide))) = 4 := by
  simpa using card_units_toSubalgebra_sq 1 (by decide)

end TauCeti.QuadraticOrder
