/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.RingTheory.Etale.Deformation.Constructions
import Mathlib.RingTheory.AdicCompletion.Completeness
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.AdicCompletion.Regular.Reduction

/-!
# Checks for completions of marked étale deformations

* Over the zero ideal, the completed lift of `D` is `D`.
* Over the unit ideal, the completed lift is zero.
* The completion of the split lift `B × B` of `(B ⧸ I) × (B ⧸ I)` is the product of two copies of
  the completion of `B`. If `I` is a proper ideal, the exchange of the two factors of the reduction
  lifts to a map of completions which is not the identity.
* For `B = ℤ[X]` and `I = (X)`, the localization `ℤ[X][1/2]` is a lift of `ℤ[1/2]`. Its completion
  is `ℤ[1/2]⟦X⟧`. This is larger than `ℤ⟦X⟧[1/2]`: no power of `2` clears the denominators of
  `∑ Xⁿ / 2ⁿ`. So completing the lift after localizing is not localizing the completion of `ℤ[X]`.
-/

public section

open scoped Polynomial PowerSeries TensorProduct

namespace TauCeti.Examples.EtaleDeformationCompletion

open EtaleDeformation

section General

variable {B : Type*} [CommRing B]

-- Over the zero ideal, the marking identifies the completed lift of `D` with `D`.
example {D : Type*} [CommRing D] [Algebra (B ⧸ (⊥ : Ideal B)) D]
    (L : EtaleDeformation (⊥ : Ideal B) D) :
    Function.Bijective fun x : L.completion ↦
      L.completionMarking Submodule.fg_bot (1 ⊗ₜ x) :=
  (L.completionMarking _).bijective.comp <| Algebra.TensorProduct.includeRight_bijective
    ((Ideal.Quotient.mk_bijective_iff_eq_bot ⊥).2 rfl)

-- Over the unit ideal, the completed lift is zero.
example {D : Type*} [CommRing D] [Algebra (B ⧸ (⊤ : Ideal B)) D]
    (L : EtaleDeformation (⊤ : Ideal B) D) : Subsingleton L.completion :=
  L.subsingleton_completion_iff.2 <|
    have := Ideal.Quotient.subsingleton_iff.2 (rfl : (⊤ : Ideal B) = ⊤)
    Module.subsingleton (B ⧸ (⊤ : Ideal B)) D

variable (I : Ideal B)

/-- The completion of the split lift `B × B` is the product of two copies of the completion of
`B`. -/
noncomputable def completionSplitEquiv :
    ((unit I).prod (unit I)).completion ≃ₐ[B] AdicCompletion I B × AdicCompletion I B :=
  ((unit I).completionProdEquiv (unit I)).trans
    (AlgEquiv.prodCongr (completionUnitEquiv I) (completionUnitEquiv I))

/-- `completionSplitEquiv` extends the identity of `B × B`. -/
theorem completionSplitEquiv_of (x : B × B) :
    completionSplitEquiv I (AdicCompletion.of _ _ x) =
      (AdicCompletion.of I B x.1, AdicCompletion.of I B x.2) := by
  rw [completionSplitEquiv, AlgEquiv.trans_apply, completionProdEquiv_of]
  simp

-- For a proper ideal, the lift of the exchange of the two factors is not the identity.
example (hI : I.FG) (h : I ≠ ⊤) :
    ((unit I).prod (unit I)).completionMap ((unit I).prod (unit I)) hI
        ((AlgHom.snd (B ⧸ I) (B ⧸ I) (B ⧸ I)).prod (AlgHom.fst (B ⧸ I) (B ⧸ I) (B ⧸ I))) ≠
      AlgHom.id B _ := by
  intro h'
  have key := completionProdEquiv_completionMap_swap (unit I) (unit I) hI
    (((unit I).completionProdEquiv (unit I)).symm (1, 0))
  rw [h', AlgHom.id_apply, AlgEquiv.apply_symm_apply, Prod.swap_prod_mk, Prod.mk.injEq] at key
  have := subsingleton_of_zero_eq_one key.1.symm
  exact h <| Ideal.subsingleton_adicCompletion_iff.1
    (completionUnitEquiv I).symm.toEquiv.subsingleton

end General

section Localization

variable (E A : Type*) [CommRing E] [Algebra ℤ[X] E] [IsLocalization.Away (2 : ℤ[X]) E]
  [CommRing A] [IsLocalization.Away (2 : ℤ) A]

include A in
private theorem isUnit_algebraMap_two : IsUnit (algebraMap ℤ[X] A⟦X⟧ 2) := by
  simpa only [map_ofNat] using
    (IsLocalization.Away.algebraMap_isUnit (S := A) (2 : ℤ)).map (PowerSeries.C (R := A))

/-- The map `ℤ[X][1/2] → ℤ[1/2]⟦X⟧` of `ℤ[X]`-algebras. -/
private noncomputable def toPowerSeries : E →ₐ[ℤ[X]] A⟦X⟧ :=
  IsLocalization.liftAlgHom (M := Submonoid.powers (2 : ℤ[X])) (f := Algebra.ofId ℤ[X] A⟦X⟧) <| by
    rintro ⟨_, n, rfl⟩
    simpa only [Algebra.ofId_apply, map_pow] using (isUnit_algebraMap_two A).pow n

private theorem toPowerSeries_X :
    toPowerSeries E A (algebraMap ℤ[X] E Polynomial.X) = PowerSeries.X := by
  simp [PowerSeries.algebraMap_apply']

/-- If `x = p / 2 ^ n`, the constant coefficient of the power series of `x` is `p(0) / 2 ^ n`. -/
private theorem constantCoeff_toPowerSeries_mul {x : E} {p : ℤ[X]} {n : ℕ}
    (hx : x * algebraMap ℤ[X] E 2 ^ n = algebraMap ℤ[X] E p) :
    PowerSeries.constantCoeff (toPowerSeries E A x) * algebraMap ℤ A 2 ^ n =
      algebraMap ℤ A (p.coeff 0) := by
  have hc (q : ℤ[X]) :
      PowerSeries.constantCoeff (algebraMap ℤ[X] A⟦X⟧ q) = algebraMap ℤ A (q.coeff 0) := by
    simp [PowerSeries.algebraMap_apply', ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simpa only [map_mul, map_pow, AlgHom.commutes, hc, Polynomial.coeff_ofNat_zero] using
    congr(PowerSeries.constantCoeff (toPowerSeries E A $hx))

private theorem dvd_of_X_dvd_toPowerSeries (x : E) (hx : PowerSeries.X ∣ toPowerSeries E A x) :
    algebraMap ℤ[X] E Polynomial.X ∣ x := by
  obtain ⟨n, p, hp⟩ := IsLocalization.Away.surj (2 : ℤ[X]) x
  have hu : IsUnit (algebraMap ℤ[X] E 2 ^ n) :=
    (IsLocalization.Away.algebraMap_isUnit (S := E) (2 : ℤ[X])).pow n
  rw [← hu.dvd_mul_right, hp]
  refine map_dvd _ (Polynomial.X_dvd_iff.2 ?_)
  have h := constantCoeff_toPowerSeries_mul E A hp
  rw [PowerSeries.X_dvd_iff.1 hx, zero_mul] at h
  exact (injective_iff_map_eq_zero _).1 (IsLocalization.injective A
    (powers_le_nonZeroDivisors_of_noZeroDivisors (two_ne_zero (α := ℤ)))) _ h.symm

private theorem exists_X_dvd_sub_toPowerSeries (y : A⟦X⟧) :
    ∃ x : E, PowerSeries.X ∣ y - toPowerSeries E A x := by
  obtain ⟨n, m, hm⟩ := IsLocalization.Away.surj (2 : ℤ) (PowerSeries.constantCoeff y)
  obtain ⟨x, hx⟩ := ((IsLocalization.Away.algebraMap_isUnit (S := E) (2 : ℤ[X])).pow n).dvd
    (a := algebraMap ℤ[X] E (Polynomial.C m))
  have h := constantCoeff_toPowerSeries_mul E A ((mul_comm _ _).trans hx.symm)
  rw [Polynomial.coeff_C_zero, ← hm] at h
  refine ⟨x, PowerSeries.X_dvd_iff.2 ?_⟩
  rw [map_sub, sub_eq_zero]
  exact ((IsLocalization.Away.algebraMap_isUnit (S := A) (2 : ℤ)).pow n).mul_right_cancel h.symm

private theorem bijective_liftOfComplete_toPowerSeries {J : Ideal E}
    (hJ : J = Ideal.span {algebraMap ℤ[X] E Polynomial.X})
    (h : J.map (toPowerSeries E A : E →+* A⟦X⟧) ≤ Ideal.span {PowerSeries.X}) :
    Function.Bijective (AdicCompletion.liftOfComplete (toPowerSeries E A : E →+* A⟦X⟧) h) := by
  subst hJ
  have hX : (toPowerSeries E A : E →+* A⟦X⟧) (algebraMap ℤ[X] E Polynomial.X) = PowerSeries.X := by
    rw [RingHom.coe_coe, toPowerSeries_X]
  refine AdicCompletion.liftOfComplete_bijective_of_bijective_mod_regular _
    (by rw [Ideal.map_span, Set.image_singleton, hX]) ?_ (fun x hx ↦ ?_) fun y ↦ ?_
  · rw [hX]
    exact ⟨PowerSeries.X_mul_injective, PowerSeries.mul_X_injective⟩
  · rw [hX, RingHom.coe_coe] at hx
    exact dvd_of_X_dvd_toPowerSeries E A x hx
  · obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨x, hx⟩ := exists_X_dvd_sub_toPowerSeries E A y
    refine ⟨x, ?_⟩
    rwa [RingHom.comp_apply, RingHom.coe_coe, eq_comm, Ideal.Quotient.eq, Ideal.mem_span_singleton]

variable (D : Type*) [CommRing D] [Algebra (ℤ[X] ⧸ Ideal.span {(Polynomial.X : ℤ[X])}) D]
  [IsLocalization.Away (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : ℤ[X])}) 2) D]

/-- The completion of the lift `ℤ[X][1/2]` along `(X)` is `ℤ[1/2]⟦X⟧`. -/
noncomputable def completionAwayEquiv :
    (away (I := Ideal.span {Polynomial.X}) (2 : ℤ[X]) E D).completion ≃ₐ[ℤ[X]] A⟦X⟧ :=
  have h : ((Ideal.span {Polynomial.X}).map (algebraMap ℤ[X] E)).map
      (toPowerSeries E A : E →+* A⟦X⟧) ≤ Ideal.span {PowerSeries.X} := by
    rw [Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton, RingHom.coe_coe,
      toPowerSeries_X]
  have hc (p : ℤ[X]) : AdicCompletion.liftOfComplete (toPowerSeries E A : E →+* A⟦X⟧) h
      (algebraMap ℤ[X] _ p) = algebraMap ℤ[X] A⟦X⟧ p := by
    rw [IsScalarTower.algebraMap_apply ℤ[X] E, AdicCompletion.liftOfComplete_algebraMap,
      RingHom.coe_coe, AlgHom.commutes]
  AlgEquiv.ofBijective
    { AdicCompletion.liftOfComplete (toPowerSeries E A : E →+* A⟦X⟧) h with
      commutes' := hc }
    (bijective_liftOfComplete_toPowerSeries E A
      (by rw [Ideal.map_span, Set.image_singleton]) h)

/-- On the image of `ℤ[X][1/2]`, `completionAwayEquiv` is the only map of `ℤ[X]`-algebras
`φ : ℤ[X][1/2] → ℤ[1/2]⟦X⟧`. -/
theorem completionAwayEquiv_algebraMap (φ : E →ₐ[ℤ[X]] A⟦X⟧) (x : E) :
    completionAwayEquiv E A D (algebraMap E (away 2 E D).completion x) = φ x := by
  have h : (completionAwayEquiv E A D).toAlgHom.comp
      (IsScalarTower.toAlgHom ℤ[X] E (away 2 E D).completion) = φ :=
    IsLocalization.algHom_ext (Submonoid.powers (2 : ℤ[X])) (Subsingleton.elim _ _)
  simp [← h]

-- No power of `2` moves `∑ Xⁿ / 2ⁿ` into `ℤ⟦X⟧`: this element of the completed lift is not in the
-- localization `ℤ⟦X⟧[1/2]` of the completion of `ℤ[X]`.
example (N : ℕ) (g : ℤ⟦X⟧) :
    2 ^ N * PowerSeries.mk (fun n ↦ (IsLocalization.Away.invSelf (2 : ℤ) : A) ^ n) ≠
      PowerSeries.map (algebraMap ℤ A) g := by
  intro h
  have h2 : (2 : A) * IsLocalization.Away.invSelf (2 : ℤ) = 1 := by
    simpa using IsLocalization.Away.mul_invSelf (S := A) (2 : ℤ)
  -- Compare the coefficients of `X ^ (N + 1)`.
  have hc : (2 : A) ^ N * IsLocalization.Away.invSelf (2 : ℤ) ^ (N + 1) =
      algebraMap ℤ A (PowerSeries.coeff (N + 1) g) := by
    have hC : (2 : A⟦X⟧) ^ N = PowerSeries.C (2 ^ N) := by simp only [map_pow, map_ofNat]
    simpa [hC, PowerSeries.coeff_C_mul, -map_pow] using congrArg (PowerSeries.coeff (N + 1)) h
  have h' : algebraMap ℤ A 1 = algebraMap ℤ A (2 * PowerSeries.coeff (N + 1) g) := by
    rw [map_mul, ← hc]
    simp [← mul_assoc, ← pow_succ', ← mul_pow, h2]
  have := IsLocalization.injective A
    (powers_le_nonZeroDivisors_of_noZeroDivisors (two_ne_zero (α := ℤ))) h'
  omega

end Localization

end TauCeti.Examples.EtaleDeformationCompletion
