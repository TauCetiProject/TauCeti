/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.GeneralizedGlobalField.Extension
import all Mathlib.NumberTheory.Height.Basic
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.Analysis.AbsoluteValue.Nonarchimedean
import TauCeti.FieldTheory.Separable.GeometricallyReduced
import TauCeti.RingTheory.Artinian.EquivPi

/-!
# Base change of tuple heights over generalized global fields

For a finite extension `L / K`, equip `L` with `Height.GeneralizedGlobalField.extendAbsValues K L`.
Then the logarithmic height of a tuple from `K` is multiplied by `[L : K]`. This is the degree
factor one divides out when computing a normalized projective height in a field of definition.

Above an archimedean place the local maximum is repeated with multiplicity. Above a
nonarchimedean place each maximum is raised to a local degree. Reducedness of the completed
tensor product makes these degrees sum to the global degree even for inseparable extensions.

We use `import all` for Mathlib's private finite support lemma
`Height.hasFiniteMulSupport_iSup_nonarchAbsVal`.

## References

* B. Conrad, *Chow's K/k-image and K/k-trace, and the Lang–Néron theorem*, §9,
  Remarks 9.1–9.2.
-/

public section

namespace Height.GeneralizedGlobalField

open AdmissibleAbsValues Module
open scoped TensorProduct

variable {K : Type*} [Field K] (L : Type*) [Field L] [Algebra K L] [FiniteDimensional K L]
  {ι : Type*}

/-- The product of the local suprema above an archimedean place, with multiplicities. -/
theorem prod_map_extendArch_iSup_algebraMap {v : AbsoluteValue K ℝ}
    (hv : ¬ IsNonarchimedean v) (x : ι → K) :
    ((extendArch L v).map fun w ↦ ⨆ i, w (algebraMap K L (x i))).prod =
      (⨆ i, v (x i)) ^ finrank K L := by
  have h (w) (hw : w ∈ extendArch L v) :
      (⨆ i, w (algebraMap K L (x i))) = ⨆ i, v (x i) := by
    have := liesOver_of_mem_extendArch L hw
    simp only [AbsoluteValue.LiesOver.apply_algebraMap v]
  rw [Multiset.map_congr rfl h, Multiset.map_const', Multiset.prod_replicate,
    card_extendArch L hv]

/-- The product of the local suprema above a nonarchimedean place, with the local degrees
incorporated in the extended absolute values. -/
theorem finprod_extendNonarch_iSup_algebraMap [AdmissibleAbsValues K]
    (v : ↥(nonarchAbsVal : Set (AbsoluteValue K ℝ)))
    [IsReduced (v.val.Completion ⊗[K] L)] (x : ι → K) :
    (∏ᶠ P : MaximalSpectrum (v.val.Completion ⊗[K] L),
      ⨆ i, extendNonarch ⟨v, P⟩ (algebraMap K L (x i))) =
        (⨆ i, v.val (x i)) ^ finrank K L := by
  have : IsArtinianRing (v.val.Completion ⊗[K] L) := .of_finite v.val.Completion _
  let := Fintype.ofFinite (MaximalSpectrum (v.val.Completion ⊗[K] L))
  rw [finprod_eq_prod_of_fintype]
  simp only [extendNonarch_algebraMap]
  have hpow (P : MaximalSpectrum (v.val.Completion ⊗[K] L)) :=
    Real.iSup_pow_of_ne_zero (fun i ↦ v.val.nonneg (x i))
      (finrank_pos (R := v.val.Completion) (M := v.val.Completion ⊗[K] L ⧸ P.asIdeal)).ne'
  simp_rw [← hpow]
  rw [Finset.prod_pow_eq_pow_sum, IsArtinianRing.sum_finrank_quotient_maximalSpectrum,
    finrank_baseChange]

variable [GeneralizedGlobalField K] [Finite ι]

/-- Extending the places raises the multiplicative height of a tuple to the extension degree. -/
theorem mulHeight_algebraMap (x : ι → K) :
    letI := extendAbsValues K L
    mulHeight (algebraMap K L ∘ x) = mulHeight x ^ finrank K L := by
  let := extendAbsValues K L
  by_cases hx : x = 0
  · simp [hx, Function.comp_def]
  have hx' : algebraMap K L ∘ x ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    exact Function.ne_iff.mpr ⟨i, (map_ne_zero (algebraMap K L)).mpr hi⟩
  rw [mulHeight_eq hx', mulHeight_eq hx, mul_pow]
  congr 1
  · rw [archAbsVal_extendAbsValues, Multiset.map_bind, Multiset.prod_bind,
      ← Multiset.prod_map_pow]
    exact congrArg Multiset.prod (Multiset.map_congr rfl fun v hv ↦
      prod_map_extendArch_iSup_algebraMap L (not_isNonarchimedean_of_mem_archAbsVal hv) x)
  · let e := (Equiv.ofInjective _ (extendNonarch_injective (K := K) L)).trans
      (Set.equivOfEq (nonarchAbsVal_extendAbsValues (K := K) L).symm)
    rw [← finprod_comp_equiv e, finprod_pow (hasFiniteMulSupport_iSup_nonarchAbsVal hx)]
    refine (TauCeti.finprod_sigma _ ?_).trans (finprod_congr fun v ↦ ?_)
    · simpa only [Function.comp_def, Function.HasFiniteMulSupport] using
        (hasFiniteMulSupport_iSup_nonarchAbsVal hx').comp_of_injective e.injective
    · have := isGeometricallyReduced_completion v.property
      have : IsReduced (v.val.Completion ⊗[K] L) :=
        TauCeti.isReduced_tensorProduct_of_isGeometricallyReduced L
      simpa only [e, Equiv.trans_apply, Set.equivOfEq_apply, Equiv.ofInjective_apply,
        Function.comp_apply] using finprod_extendNonarch_iSup_algebraMap L v x

/-- Extending the places multiplies the logarithmic height of a tuple by the extension degree. -/
theorem logHeight_algebraMap (x : ι → K) :
    letI := extendAbsValues K L
    logHeight (algebraMap K L ∘ x) = finrank K L * logHeight x := by
  let := extendAbsValues K L
  rw [logHeight_eq_log_mulHeight, mulHeight_algebraMap, Real.log_pow, logHeight_eq_log_mulHeight]

end Height.GeneralizedGlobalField
