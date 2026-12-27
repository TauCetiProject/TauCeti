/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.EdgeHecke
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Localization
import TauCeti.RingTheory.DedekindDomain.AdicValuation.FaithfullyFlat
import TauCeti.RingTheory.DedekindDomain.AdicValuation.GeneralLinearGroup

/-!
# Parahoric cosets over localizations and completions

Let `R` be a Dedekind domain with fraction field `K`, and let `w` be a height-one prime of `R`.
The canonical map `R_w → 𝒪_w` induces a bijection between the two-block parahoric cosets over
`Localization.AtPrime w.asIdeal` and over `w.adicCompletionIntegers K`.

## Main definitions

* `IsDedekindDomain.HeightOneSpectrum.parahoricCosetsEquiv`: the canonical bijection between
  `ParahoricCosets (Localization.AtPrime w.asIdeal) n j` and
  `ParahoricCosets (w.adicCompletionIntegers K) n j`.
-/

public section
noncomputable section

open IsLocalRing Matrix TauCeti TauCeti.FrobeniusCycle TauCeti.GeneralLinear

namespace IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  (w : HeightOneSpectrum R)

private lemma map_localizationToCompletionIntegers_mem_parahoricSubgroup_iff {n j : ℕ}
    (g : GL (Fin n) (Localization.AtPrime w.asIdeal)) :
    GeneralLinearGroup.map (w.localizationToCompletionIntegers (K := K)) g ∈
        parahoricSubgroup (twoBlockLabel j) (maximalIdeal (w.adicCompletionIntegers K)) ↔
      g ∈ parahoricSubgroup (twoBlockLabel j) (maximalIdeal (Localization.AtPrime w.asIdeal)) := by
  simp only [mem_parahoricSubgroup, GeneralLinearGroup.map_apply]
  refine forall₂_congr fun a b ↦ imp_congr_right fun _ ↦ ?_
  rw [mem_maximalIdeal, mem_maximalIdeal, mem_nonunits_iff, mem_nonunits_iff,
    ← w.algebraMap_localization_adicCompletionIntegers (K := K), isUnit_map_iff]

/-- The canonical bijection between the two-block parahoric cosets over
`Localization.AtPrime w.asIdeal` and over `w.adicCompletionIntegers K`. -/
def parahoricCosetsEquiv (n j : ℕ) :
    ParahoricCosets (Localization.AtPrime w.asIdeal) n j ≃
      ParahoricCosets (w.adicCompletionIntegers K) n j := by
  let ι := w.localizationToCompletionIntegers (K := K)
  let toFun : ParahoricCosets (Localization.AtPrime w.asIdeal) n j →
      ParahoricCosets (w.adicCompletionIntegers K) n j :=
    Quotient.lift (fun g ↦ QuotientGroup.mk (GeneralLinearGroup.map ι g)) fun g₁ g₂ h ↦ by
      have h' : g₁⁻¹ * g₂ ∈ parahoricSubgroup (twoBlockLabel j)
          (maximalIdeal (Localization.AtPrime w.asIdeal)) := QuotientGroup.leftRel_apply.mp h
      exact QuotientGroup.eq.mpr (by
        rw [← map_inv, ← map_mul]
        exact (map_localizationToCompletionIntegers_mem_parahoricSubgroup_iff (K := K) w _).mpr h')
  have hmk (g : GL (Fin n) (Localization.AtPrime w.asIdeal)) :
      toFun (QuotientGroup.mk g) = QuotientGroup.mk (GeneralLinearGroup.map ι g) := rfl
  refine Equiv.ofBijective toFun ⟨?_, ?_⟩
  · intro q₁ q₂ hq
    induction q₁ using QuotientGroup.induction_on with | H g₁ =>
    induction q₂ using QuotientGroup.induction_on with | H g₂ =>
    rw [hmk, hmk, QuotientGroup.eq, ← map_inv, ← map_mul] at hq
    exact QuotientGroup.eq.mpr
      ((map_localizationToCompletionIntegers_mem_parahoricSubgroup_iff (K := K) w _).mp hq)
  · intro q
    induction q using QuotientGroup.induction_on with | H u =>
    obtain ⟨g, hg⟩ := w.exists_lift_gl_localization (K := K) u
    refine ⟨QuotientGroup.mk g, ?_⟩
    rw [hmk, QuotientGroup.eq, mem_parahoricSubgroup]
    intro a b hab
    have hmul : (((GeneralLinearGroup.map ι g)⁻¹ * u :
        GL (Fin n) (w.adicCompletionIntegers K)).val.map (residue _)) = 1 := by
      rw [Units.val_mul, Matrix.map_mul, ← hg, ← Matrix.map_mul, ← Units.val_mul,
        inv_mul_cancel, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _)]
    have hne : a ≠ b := fun h ↦ by subst h; exact lt_irrefl _ hab
    rw [← residue_eq_zero_iff]
    simpa [Matrix.one_apply_ne hne] using congrFun (congrFun hmul a) b

@[simp]
theorem parahoricCosetsEquiv_mk {n j : ℕ} (g : GL (Fin n) (Localization.AtPrime w.asIdeal)) :
    w.parahoricCosetsEquiv (K := K) n j (QuotientGroup.mk g) =
      QuotientGroup.mk (GeneralLinearGroup.map (w.localizationToCompletionIntegers (K := K)) g) :=
  (rfl)

end IsDedekindDomain.HeightOneSpectrum
