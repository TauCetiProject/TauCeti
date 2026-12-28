/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Triangular
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Localization
import TauCeti.Algebra.Group.Subgroup.Map
import TauCeti.RingTheory.DedekindDomain.AdicValuation.FaithfullyFlat
import TauCeti.RingTheory.DedekindDomain.AdicValuation.GeneralLinearGroup

/-!
# Parahoric cosets over localizations and completions

Let `R` be a Dedekind domain with fraction field `K`, and let `w` be a height-one prime of `R`.
For any block labelling `τ : ι → α` into a linear order `α`, the canonical map `R_w → 𝒪_w` induces
a bijection between the parahoric cosets over `Localization.AtPrime w.asIdeal` and over
`w.adicCompletionIntegers K`.

## Main definitions

* `IsDedekindDomain.HeightOneSpectrum.parahoricCosetsEquiv`: the canonical bijection between
  `GL ι (Localization.AtPrime w.asIdeal) ⧸ parahoricSubgroup τ (maximalIdeal _)` and
  `GL ι (w.adicCompletionIntegers K) ⧸ parahoricSubgroup τ (maximalIdeal _)`.
-/

public section
noncomputable section

open IsLocalRing Matrix TauCeti

namespace IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  (w : HeightOneSpectrum R)

private lemma parahoricSubgroup_eq_comap
    {ι α : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder α] (τ : ι → α) :
    parahoricSubgroup τ (maximalIdeal (Localization.AtPrime w.asIdeal)) =
      (parahoricSubgroup τ (maximalIdeal (w.adicCompletionIntegers K))).comap
        (GeneralLinearGroup.map (w.localizationToCompletionIntegers (K := K))) := by
  ext g
  simp only [Subgroup.mem_comap, mem_parahoricSubgroup, GeneralLinearGroup.map_apply]
  refine forall₂_congr fun a b ↦ imp_congr_right fun _ ↦ ?_
  rw [mem_maximalIdeal, mem_maximalIdeal, mem_nonunits_iff, mem_nonunits_iff,
    ← w.algebraMap_localization_adicCompletionIntegers (K := K), isUnit_map_iff]

private lemma surjective_mk_map_localizationToCompletionIntegers
    {ι α : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder α] (τ : ι → α) :
    Function.Surjective fun g : GL ι (Localization.AtPrime w.asIdeal) ↦
      (QuotientGroup.mk (GeneralLinearGroup.map (w.localizationToCompletionIntegers (K := K)) g) :
        GL ι (w.adicCompletionIntegers K) ⧸
          parahoricSubgroup τ (maximalIdeal (w.adicCompletionIntegers K))) := fun q ↦ by
  induction q using QuotientGroup.induction_on with | H u =>
  obtain ⟨g, hg⟩ := w.exists_gl_localization_map_residue_eq (K := K) u
  refine ⟨g, QuotientGroup.eq.mpr ?_⟩
  rw [mem_parahoricSubgroup]
  intro a b hab
  have hmul : (((GeneralLinearGroup.map (w.localizationToCompletionIntegers (K := K)) g)⁻¹ * u :
      GL ι (w.adicCompletionIntegers K)).val.map (residue _)) = 1 := by
    rw [Units.val_mul, Matrix.map_mul, ← hg, ← Matrix.map_mul, ← Units.val_mul,
      inv_mul_cancel, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _)]
  have hne : a ≠ b := fun h ↦ by subst h; exact lt_irrefl _ hab
  rw [← residue_eq_zero_iff]
  simpa [Matrix.one_apply_ne hne] using congrFun (congrFun hmul a) b

/-- The canonical bijection between the parahoric cosets for `τ : ι → α` over
`Localization.AtPrime w.asIdeal` and over `w.adicCompletionIntegers K`. -/
def parahoricCosetsEquiv {ι α : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder α] (τ : ι → α) :
    (GL ι (Localization.AtPrime w.asIdeal) ⧸
        parahoricSubgroup τ (maximalIdeal (Localization.AtPrime w.asIdeal))) ≃
      (GL ι (w.adicCompletionIntegers K) ⧸
        parahoricSubgroup τ (maximalIdeal (w.adicCompletionIntegers K))) :=
  (Subgroup.quotientEquivOfEq (parahoricSubgroup_eq_comap (K := K) w τ)).trans
    (TauCeti.QuotientGroup.congrComapOfSurjectiveMk
      (GeneralLinearGroup.map (w.localizationToCompletionIntegers (K := K)))
      (parahoricSubgroup τ (maximalIdeal (w.adicCompletionIntegers K)))
      (surjective_mk_map_localizationToCompletionIntegers (K := K) w τ))

@[simp]
theorem parahoricCosetsEquiv_mk {ι α : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder α]
    (τ : ι → α) (g : GL ι (Localization.AtPrime w.asIdeal)) :
    w.parahoricCosetsEquiv (K := K) τ (QuotientGroup.mk g) =
      QuotientGroup.mk
        (GeneralLinearGroup.map (w.localizationToCompletionIntegers (K := K)) g) := by
  rw [parahoricCosetsEquiv, Equiv.trans_apply, Subgroup.quotientEquivOfEq_mk,
    TauCeti.QuotientGroup.congrComapOfSurjectiveMk_mk]

end IsDedekindDomain.HeightOneSpectrum
