/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.Unramified.LocalRing
import TauCeti.RingTheory.DedekindDomain.Different.Kaehler
import TauCeti.RingTheory.Kaehler.FiniteStage
import TauCeti.RingTheory.Kaehler.UnramifiedBase

/-!
# Descent of unramifiedness from an arbitrary field to a number field

If `K` is a number field in a field `L`, an unramified prime of `𝓞 L` contracts to an
unramified prime of `𝓞 K`. In fact `NumberField.not_dvd_differentIdeal_under_of_forall_D_eq_zero`
shows that the contracted prime does not divide the different as soon as the differentials of
the integers of `K` vanish locally in `𝓞 L`. No algebraicity or finiteness of `L/K` is required.

The differentials of a finite set of module generators of `𝓞 K` vanish locally at the prime.
Each vanishing has finitely many witnesses, which fit in a single number field `E` between
`K` and `L`. There the two localized modules of differentials over `ℤ` and `𝓞 K` coincide.
Their zeroth Fitting ideals compute the differents. Cancelling the relative different in the
tower formula shows that the different of `K` is a unit at the contracted prime.

Every element of the maximal ideal in characteristic zero comes from a number field.
Applying the local criterion there gives `NumberField.map_under_eq_maximalIdeal_of_isUnramifiedAt`
for `𝓞 L` itself.
-/

public section

open KaehlerDifferential TauCeti
open scoped NumberField

universe u

namespace NumberField

variable {K E : Type*} [Field K] [Field E] [NumberField K] [NumberField E] [Algebra K E]

private theorem local_different_eq (Q : Ideal (𝓞 E)) [Q.IsMaximal]
    (h : ∀ a : 𝓞 K, D ℤ (Localization.AtPrime Q) (algebraMap (𝓞 K) _ a) = 0) :
    (differentIdeal ℤ (𝓞 E)).map (algebraMap (𝓞 E) (Localization.AtPrime Q)) =
      (differentIdeal (𝓞 K) (𝓞 E)).map (algebraMap (𝓞 E) (Localization.AtPrime Q)) := by
  let T := Localization.AtPrime Q
  have := Ideal.IsMaximal.under ℤ Q
  have := Ideal.IsMaximal.under (𝓞 K) Q
  let e := LinearEquiv.ofBijective (KaehlerDifferential.map ℤ (𝓞 K) T T)
    (map_bijective_of_forall_D_eq_zero _ _ _ h)
  rw [← fittingIdeal_kaehlerDifferential_map_eq_differentIdeal_map ℚ E (p := Q.under ℤ) Q T,
    ← fittingIdeal_kaehlerDifferential_map_eq_differentIdeal_map K E (p := Q.under (𝓞 K)) Q T,
    ← (isBaseChange_of_formallyEtale ℤ (𝓞 E) T).fittingIdeal_eq_map,
    ← (isBaseChange_of_formallyEtale (𝓞 K) (𝓞 E) T).fittingIdeal_eq_map]
  exact fittingIdeal_congr e 0

-- Cancel the nonzero relative different in the finite tower.
private theorem not_dvd_differentIdeal_of_forall_D_eq_zero (Q : Ideal (𝓞 E)) [Q.IsPrime]
    (h : ∀ a : 𝓞 K, D ℤ (Localization.AtPrime Q) (algebraMap (𝓞 K) _ a) = 0) :
    ¬ Q.under (𝓞 K) ∣ differentIdeal ℤ (𝓞 K) := by
  let T := Localization.AtPrime Q
  by_cases hQ : Q = ⊥
  · rw [hQ, Ideal.under_bot, ← Ideal.zero_eq_bot, zero_dvd_iff]
    exact differentIdeal_ne_bot
  have := Ideal.IsPrime.isMaximal inferInstance hQ
  have he := local_different_eq Q h
  rw [differentIdeal_eq_differentIdeal_mul_differentIdeal ℤ (𝓞 K) (𝓞 E), Ideal.map_mul] at he
  have hn : (differentIdeal (𝓞 K) (𝓞 E)).map (algebraMap (𝓞 E) T) ≠ ⊥ :=
    (Ideal.map_eq_bot_iff_of_injective
      (IsLocalization.injective T Q.primeCompl_le_nonZeroDivisors)).not.mpr differentIdeal_ne_bot
  have ht := mul_left_cancel₀ hn (he.trans (mul_one _).symm)
  rw [Ideal.dvd_iff_le]
  intro hle
  rw [Ideal.under_def] at hle
  apply (IsLocalRing.maximalIdeal.isMaximal T).ne_top
  apply top_unique
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal Q T, ← Ideal.one_eq_top]
  exact ht ▸ Ideal.map_mono (f := algebraMap (𝓞 E) T) (Ideal.map_le_iff_le_comap.mpr hle)

variable {L : Type u} [Field L]

private theorem exists_finite_stage {F : Type*} [Field F] [Algebra F L] (t : Finset (𝓞 L)) :
    ∃ E : IntermediateField F L, FiniteDimensional F E ∧
      ↑t ⊆ Set.range (algebraMap (𝓞 E) (𝓞 L)) := by
  let s := (algebraMap (𝓞 L) L) '' (↑t : Set (𝓞 L))
  let E := IntermediateField.adjoin F s
  have hs : ∀ x ∈ s, IsIntegral F x := by
    rintro _ ⟨x, _, rfl⟩
    exact x.isIntegral_coe.tower_top
  have : Finite s := Set.finite_coe_iff.mpr (t.finite_toSet.image _)
  refine ⟨E, IntermediateField.finiteDimensional_adjoin hs, fun x hx ↦ ?_⟩
  let a : E := ⟨algebraMap (𝓞 L) L x, IntermediateField.subset_adjoin F s ⟨x, hx, rfl⟩⟩
  have ha : algebraMap E L a = algebraMap (𝓞 L) L x := IntermediateField.algebraMap_apply E a
  have hi : a ∈ integralClosure ℤ E := by
    rw [mem_integralClosure_iff]
    apply IsIntegral.tower_bot (algebraMap E L).injective
    rw [ha]
    exact x.isIntegral_coe
  let y : 𝓞 E := ⟨a, hi⟩
  have hy : algebraMap (𝓞 E) E y = a := RingOfIntegers.map_mk a hi
  refine ⟨y, RingOfIntegers.coe_injective ?_⟩
  rw [← IsScalarTower.algebraMap_apply (𝓞 E) (𝓞 L) L, IsScalarTower.algebraMap_apply (𝓞 E) E L,
    hy, ha]

/-- A prime contracts to a prime not dividing the different of a number field `K` if the
differentials of all integers of `K` vanish locally above it. In particular this holds at
an unramified prime of the integers of an arbitrary extension of `K`. -/
theorem not_dvd_differentIdeal_under_of_forall_D_eq_zero [Algebra K L]
    (P : Ideal (𝓞 L)) [P.IsPrime]
    (h : ∀ a : 𝓞 K, D ℤ (Localization.AtPrime P) (algebraMap (𝓞 K) _ a) = 0) :
    ¬ P.under (𝓞 K) ∣ differentIdeal ℤ (𝓞 K) := by
  classical
  choose t ht using fun x : 𝓞 K ↦ exists_finset_D_eq_zero_at ℤ P (algebraMap (𝓞 K) (𝓞 L) x)
    (by rw [← IsScalarTower.algebraMap_apply, h])
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℤ) (M := 𝓞 K)
  obtain ⟨E, hE, hstage⟩ := exists_finite_stage (F := K) (s.biUnion t)
  have : NumberField E := .of_module_finite K _
  let Q := P.under (𝓞 E)
  suffices h : ¬ Q.under (𝓞 K) ∣ differentIdeal ℤ (𝓞 K) by
    simpa only [Q, Ideal.under_under] using h
  apply not_dvd_differentIdeal_of_forall_D_eq_zero
  intro x
  have hx : x ∈ Submodule.span ℤ (↑s : Set (𝓞 K)) := by rw [hs]; trivial
  induction hx using Submodule.span_induction with
  | mem a ha =>
    have hinj := FaithfulSMul.algebraMap_injective (𝓞 E) (𝓞 L)
    rw [IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 E) (Localization.AtPrime Q)]
    exact ht a (𝓞 E) hinj (fun z hz ↦ hstage (Finset.mem_biUnion.mpr ⟨a, ha, hz⟩))
      _ (IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 E) (𝓞 L) a).symm
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | smul n x _ hx => rw [map_zsmul, map_zsmul, hx, smul_zero]

private theorem mem_map_under_of_mem {F : Type*} [Field F] [NumberField F] [Algebra F L]
    (P : Ideal (𝓞 L)) [P.IsPrime] [Algebra.IsUnramifiedAt ℤ P]
    (x : 𝓞 F) (hx : algebraMap (𝓞 F) (𝓞 L) x ∈ P) :
    algebraMap (𝓞 L) (Localization.AtPrime P) (algebraMap (𝓞 F) (𝓞 L) x) ∈
      (P.under ℤ).map (algebraMap ℤ (Localization.AtPrime P)) := by
  let Q := P.under (𝓞 F)
  let T := Localization.AtPrime Q
  let U := Localization.AtPrime P
  let := Localization.AtPrime.algebraOfLiesOver Q P
  let := Localization.AtPrime.algebraOfLiesOver (Q.under ℤ) Q
  have h : Algebra.IsUnramifiedAt ℤ Q := not_dvd_differentIdeal_iff.mp
    (not_dvd_differentIdeal_under_of_forall_D_eq_zero (K := F) P fun _ ↦ Subsingleton.elim _ _)
  have he := ((Algebra.isUnramifiedAt_iff_map_eq ℤ (Q.under ℤ) Q).mp h).2
  have hm : algebraMap (𝓞 F) T x ∈ (Q.under ℤ).map (algebraMap ℤ T) := by
    rw [he, ← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.mem_map_of_mem _ ((Ideal.mem_under (𝓞 F) P).mpr hx)
  rw [← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 L) U,
    IsScalarTower.algebraMap_apply (𝓞 F) T U,
    ← Ideal.under_under (B := 𝓞 F) P, IsScalarTower.algebraMap_eq ℤ T U, ← Ideal.map_map]
  exact Ideal.mem_map_of_mem _ hm

/-- At an unramified prime of the integral closure of `ℤ` in any field, the prime below
generates the maximal ideal of the localization. -/
theorem map_under_eq_maximalIdeal_of_isUnramifiedAt (P : Ideal (𝓞 L)) [P.IsPrime]
    [Algebra.IsUnramifiedAt ℤ P] :
    (P.under ℤ).map (algebraMap ℤ (Localization.AtPrime P)) =
      IsLocalRing.maximalIdeal (Localization.AtPrime P) := by
  let U := Localization.AtPrime P
  rw [← Localization.AtPrime.map_eq_maximalIdeal, IsScalarTower.algebraMap_eq ℤ (𝓞 L) U,
    ← Ideal.map_map]
  refine le_antisymm (Ideal.map_mono ?_) (Ideal.map_le_iff_le_comap.mpr ?_)
  · rw [Ideal.under_def]
    exact Ideal.map_comap_le
  intro x hx
  rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq, Ideal.mem_comap]
  by_cases hP : P = ⊥
  · have hx0 : x = 0 := Ideal.mem_bot.mp (hP ▸ hx)
    rw [hx0, map_zero]
    exact Ideal.zero_mem _
  -- A nonzero prime forces characteristic zero by incomparability over ℤ.
  have hbot : (⊥ : Ideal (𝓞 L)).under ℤ = ⊥ := by
    by_contra h
    have hm := Ideal.IsPrime.isMaximal inferInstance h
    have hlt := Ideal.IsIntegral.under_lt_under (R := ℤ) (bot_lt_iff_ne_bot.mpr hP)
    exact hlt.ne (hm.eq_of_le (Ideal.IsPrime.ne_top inferInstance) hlt.le)
  rw [Ideal.under_def, ← RingHom.ker_eq_comap_bot] at hbot
  have : CharZero (𝓞 L) := charZero_of_injective_algebraMap (R := ℤ)
    ((RingHom.injective_iff_ker_eq_bot _).mpr hbot)
  have : CharZero L := charZero_of_injective_algebraMap (R := 𝓞 L) RingOfIntegers.coe_injective
  obtain ⟨F, hF, hs⟩ := exists_finite_stage (F := ℚ) ({x} : Finset (𝓞 L))
  have : NumberField F := .of_module_finite ℚ _
  obtain ⟨a, ha⟩ := hs (show x ∈ ({x} : Finset (𝓞 L)) by simp)
  rw [← ha] at hx ⊢
  exact mem_map_under_of_mem P a hx

end NumberField
