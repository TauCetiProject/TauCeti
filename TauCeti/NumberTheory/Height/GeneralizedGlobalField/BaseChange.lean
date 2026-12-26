/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.GeneralizedGlobalField.Extension.Basic
import all Mathlib.NumberTheory.Height.Basic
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
The reduction of such a height comparison to these place-by-place comparisons over `K` is
`Height.GeneralizedGlobalField.mulHeight_ringHom_comp_eq_pow`.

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

/-- **Comparing heights place by place of `K`.** Let `F` be a field with an admissible family of
absolute values, `φ : F →+* L` and `x` a tuple from `F`. Suppose that the products of the local
suprema of `φ ∘ x` over the archimedean and over the nonarchimedean places of `L`, grouped by the
places of `K` below them, are the corresponding products for `x` over the places of `F` raised to
`n`. Then the height of `φ ∘ x` in `L`, with the places extended from `K`, is the height of `x` in
`F` raised to `n`. -/
theorem mulHeight_ringHom_comp_eq_pow {F : Type*} [Field F] [AdmissibleAbsValues F] (φ : F →+* L)
    (n : ℕ) {x : ι → F}
    (harch : ((archAbsVal : Multiset (AbsoluteValue K ℝ)).map
        fun v ↦ ((extendArch L v).map fun w ↦ ⨆ i, w (φ (x i))).prod).prod =
      ((archAbsVal : Multiset (AbsoluteValue F ℝ)).map fun u ↦ ⨆ i, u (x i)).prod ^ n)
    (hnonarch : (fun u : (nonarchAbsVal : Set (AbsoluteValue F ℝ)) ↦
        ⨆ i, u.val (x i)).HasFiniteMulSupport →
      ∏ᶠ v : (nonarchAbsVal : Set (AbsoluteValue K ℝ)),
          ∏ᶠ P : MaximalSpectrum (v.val.Completion ⊗[K] L), ⨆ i, extendNonarch ⟨v, P⟩ (φ (x i)) =
        ∏ᶠ u : (nonarchAbsVal : Set (AbsoluteValue F ℝ)), (⨆ i, u.val (x i)) ^ n) :
    (letI := extendAbsValues K L; mulHeight (φ ∘ x)) = mulHeight x ^ n := by
  let := extendAbsValues K L
  by_cases hx : x = 0
  · simp [hx, Function.comp_def]
  have hx' : φ ∘ x ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    exact Function.ne_iff.mpr ⟨i, (map_ne_zero φ).mpr hi⟩
  have hfin := hasFiniteMulSupport_iSup_nonarchAbsVal hx
  rw [mulHeight_eq hx', mulHeight_eq hx, mul_pow, finprod_pow hfin, ← harch, ← hnonarch hfin,
    archAbsVal_extendAbsValues, Multiset.map_bind, Multiset.prod_bind,
    finprod_nonarchAbsVal_extendAbsValues (K := K) L (fun w ↦ ⨆ i, w ((φ ∘ x) i))
      (hasFiniteMulSupport_iSup_nonarchAbsVal hx')]
  simp only [Function.comp_apply]

/-- Extending the places raises the multiplicative height of a tuple to the extension degree. -/
@[simp]
theorem mulHeight_algebraMap (x : ι → K) :
    letI := extendAbsValues K L
    mulHeight (algebraMap K L ∘ x) = mulHeight x ^ finrank K L := by
  refine mulHeight_ringHom_comp_eq_pow L (algebraMap K L) _ ?_ fun _ ↦ finprod_congr fun v ↦ ?_
  · rw [← Multiset.prod_map_pow]
    exact congrArg Multiset.prod (Multiset.map_congr rfl fun v hv ↦
      prod_map_extendArch_iSup_algebraMap L (not_isNonarchimedean_of_mem_archAbsVal hv) x)
  · have := isGeometricallyReduced_completion v.property
    have : IsReduced (v.val.Completion ⊗[K] L) :=
      TauCeti.isReduced_tensorProduct_of_isGeometricallyReduced L
    exact finprod_extendNonarch_iSup_algebraMap L v x

/-- Extending the places multiplies the logarithmic height of a tuple by the extension degree. -/
@[simp]
theorem logHeight_algebraMap (x : ι → K) :
    letI := extendAbsValues K L
    logHeight (algebraMap K L ∘ x) = finrank K L * logHeight x := by
  let := extendAbsValues K L
  rw [logHeight_eq_log_mulHeight, mulHeight_algebraMap, Real.log_pow, logHeight_eq_log_mulHeight]

end Height.GeneralizedGlobalField
