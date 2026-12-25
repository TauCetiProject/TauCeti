/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Quasiregular.InnerOuter
import TauCeti.MeasureTheory.OuterMeasure.AE
import TauCeti.Topology.Instances.ENNReal.OfRealBiInf

/-!
# Outer, inner and maximal dilatation of a Euclidean quasiregular map

Let `E` be a real inner product space of finite dimension `n`, `Ω ⊆ E` open and `f : E → E`. For a
map `f` that is quasiregular on `Ω` (`TauCeti.IsQuasiregularOn`), with weak derivative `Du`,

* the *outer dilatation* `K_O(f)` is the least `K ≥ 1` with `‖Du‖ⁿ ≤ K det Du` almost everywhere;
* the *inner dilatation* `K_I(f)` is the least `K ≥ 1` with `det Du ≤ K ℓ(Du)ⁿ` almost everywhere,
  where `ℓ` is the minimal stretch (`LinearMap.minimalStretch`);
* the *maximal dilatation* `K(f)` is the larger of the two;

and all three are `∞` for a map that is not quasiregular. We define them as infima in `[0, ∞]` of
the admissible constants, the infimum of the empty set being `∞`, and prove that a finite infimum is
attained. No weak derivative is chosen, since any two agree almost everywhere.

The definitions follow Martio, Rickman and Väisälä, with a weak derivative in place of their formal
derivative of an `ACLⁿ` map. On `EuclideanSpace ℝ (Fin n)` the two forms agree, by
`TauCeti.isLeast_outerDilatationOn_formalDeriv`, `TauCeti.isLeast_innerDilatationOn_formalDeriv` and
`TauCeti.maximalDilatationOn_le_ofReal_iff_isACLpOn`.

## Main definitions

* `TauCeti.outerDilatationOn`, `TauCeti.innerDilatationOn`, `TauCeti.maximalDilatationOn`: the three
  dilatations of `f` on `Ω`, in `ℝ≥0∞`.

## Main results

* `TauCeti.outerDilatationOn_le_ofReal_iff`, `TauCeti.innerDilatationOn_le_ofReal_iff`: the real
  constants that bound a dilatation are exactly the admissible ones.
* `TauCeti.isLeast_outerDilatationOn`, `TauCeti.isLeast_innerDilatationOn`: a finite dilatation is
  the least admissible constant.
* `TauCeti.outerDilatationOn_lt_top_iff`, `TauCeti.innerDilatationOn_lt_top_iff`,
  `TauCeti.maximalDilatationOn_lt_top_iff`: each dilatation is finite exactly for the quasiregular
  maps.
* `TauCeti.innerDilatationOn_le_outerDilatationOn_pow`,
  `TauCeti.outerDilatationOn_le_innerDilatationOn_pow` and
  `TauCeti.maximalDilatationOn_le_outerDilatationOn_pow`: for a quasiregular map,
  `K_I ≤ K_O ^ (n - 1)`, `K_O ≤ K_I ^ (n - 1)` and `K ≤ K_O ^ (n - 1)`.
* `TauCeti.outerDilatationOn_eq_one_iff`, `TauCeti.innerDilatationOn_eq_one_iff`,
  `TauCeti.maximalDilatationOn_eq_one_iff`: each dilatation is one exactly for the `1`-quasiregular
  maps.

## References

* O. Martio, S. Rickman, J. Väisälä, *Definitions for quasiregular mappings*, Ann. Acad. Sci.
  Fenn. Ser. A I 448 (1969), 2.20, p. 14, and (2.25).
-/

public section

open MeasureTheory Module Set TopologicalSpace
open scoped ENNReal

noncomputable section

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {K : ℝ} {Ω Ω' : Opens E} {f : E → E} {Du : E → E →L[ℝ] E}

/-- The **outer dilatation** `K_O(f)` of a map `f` on an open set `Ω`: the infimum of the real `K`
for which `f` is `K`-quasiregular on `Ω`, and `∞` when `f` is not quasiregular on `Ω`. A finite
value is attained (`TauCeti.isLeast_outerDilatationOn`). -/
def outerDilatationOn (Ω : Opens E) (f : E → E) : ℝ≥0∞ :=
  ⨅ K ∈ {K : ℝ | IsQuasiregularOn K Ω f}, ENNReal.ofReal K

/-- The **inner dilatation** `K_I(f)` of a map `f` on an open set `Ω`: for a quasiregular map, the
infimum of the real `K ≥ 1` with `det Du ≤ K ℓ(Du)ⁿ` almost everywhere on `Ω`, for a weak derivative
`Du` of `f` and the minimal stretch `ℓ`. It is `∞` when `f` is not quasiregular on `Ω`. A finite
value is attained (`TauCeti.isLeast_innerDilatationOn`). -/
def innerDilatationOn (Ω : Opens E) (f : E → E) : ℝ≥0∞ :=
  ⨅ K ∈ {K : ℝ | 1 ≤ K ∧ (∃ K', IsQuasiregularOn K' Ω f) ∧
    ∃ Du : E → E →L[ℝ] E, HasWeakFDerivOn volume Ω f Du ∧
      ∀ᵐ x ∂volume.restrict (Ω : Set E), LinearMap.det (Du x : E →ₗ[ℝ] E) ≤
        K * (Du x : E →ₗ[ℝ] E).minimalStretch ^ finrank ℝ E}, ENNReal.ofReal K

/-- The **maximal dilatation** `K(f)` of a map `f` on an open set `Ω`: the maximum of its outer and
inner dilatations. -/
def maximalDilatationOn (Ω : Opens E) (f : E → E) : ℝ≥0∞ :=
  max (outerDilatationOn Ω f) (innerDilatationOn Ω f)

theorem maximalDilatationOn_def (Ω : Opens E) (f : E → E) :
    maximalDilatationOn Ω f = max (outerDilatationOn Ω f) (innerDilatationOn Ω f) :=
  (rfl)

/-! ### Admissible constants -/

/-- **The outer dilatation is attained.** A map has outer dilatation at most `K` on `Ω` exactly
when it is `K`-quasiregular on `Ω`. -/
theorem outerDilatationOn_le_ofReal_iff :
    outerDilatationOn Ω f ≤ ENNReal.ofReal K ↔ IsQuasiregularOn K Ω f := by
  refine ENNReal.biInf_ofReal_le_ofReal_iff (S := {K | IsQuasiregularOn K Ω f}) ?_
    (fun _ _ hK h ↦ IsQuasiregularOn.weaken h hK)
    fun K hK ↦ zero_lt_one.trans_le (IsQuasiregularOn.one_le hK)
  by_cases h : ∃ K, IsQuasiregularOn K Ω f
  · obtain ⟨K₀, h₀⟩ := h
    obtain ⟨Du, hDu⟩ := h₀.exists_hasWeakFDerivOn
    simp only [isQuasiregularOn_iff hDu, ofPred_and]
    exact isClosed_Ici.inter (isClosed_const.inter (isClosed_const.inter
      (isClosed_setOf_ae_le_mul _ _)))
  · rw [show {K | IsQuasiregularOn K Ω f} = ∅ from
      eq_empty_of_forall_notMem fun K hK ↦ h ⟨K, hK⟩]
    exact isClosed_empty

/-- **The inner dilatation is attained.** Let `Du` be a weak derivative of `f` on `Ω`. Then `f` has
inner dilatation at most `K` on `Ω` exactly when `1 ≤ K`, `f` is quasiregular on `Ω`, and
`det Du ≤ K ℓ(Du)ⁿ` almost everywhere on `Ω`. -/
theorem innerDilatationOn_le_ofReal_iff (hDu : HasWeakFDerivOn volume Ω f Du) :
    innerDilatationOn Ω f ≤ ENNReal.ofReal K ↔ 1 ≤ K ∧ (∃ K', IsQuasiregularOn K' Ω f) ∧
      ∀ᵐ x ∂volume.restrict (Ω : Set E), LinearMap.det (Du x : E →ₗ[ℝ] E) ≤
        K * (Du x : E →ₗ[ℝ] E).minimalStretch ^ finrank ℝ E := by
  -- The admissible set, for the given weak derivative.
  have hS : {K : ℝ | 1 ≤ K ∧ (∃ K', IsQuasiregularOn K' Ω f) ∧
      ∃ Du : E → E →L[ℝ] E, HasWeakFDerivOn volume Ω f Du ∧
        ∀ᵐ x ∂volume.restrict (Ω : Set E), LinearMap.det (Du x : E →ₗ[ℝ] E) ≤
          K * (Du x : E →ₗ[ℝ] E).minimalStretch ^ finrank ℝ E} =
      {K : ℝ | 1 ≤ K ∧ (∃ K', IsQuasiregularOn K' Ω f) ∧
        ∀ᵐ x ∂volume.restrict (Ω : Set E), LinearMap.det (Du x : E →ₗ[ℝ] E) ≤
          K * (Du x : E →ₗ[ℝ] E).minimalStretch ^ finrank ℝ E} := by
    ext K
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, fun h ↦ ⟨Du, hDu, h⟩⟩
    rintro ⟨Du', hDu', h⟩
    filter_upwards [h, hDu'.ae_eq hDu] with x hx hD
    rwa [← hD]
  rw [innerDilatationOn, hS]
  refine ENNReal.biInf_ofReal_le_ofReal_iff ?_ ?_ ?_
  · simp only [ofPred_and]
    exact isClosed_Ici.inter (isClosed_const.inter (isClosed_setOf_ae_le_mul _ _))
  · rintro K K' hKK' ⟨hK, hq, h⟩
    refine ⟨hK.trans hKK', hq, h.mono fun x hx ↦ hx.trans ?_⟩
    exact mul_le_mul_of_nonneg_right hKK' (pow_nonneg (LinearMap.minimalStretch_nonneg _) _)
  · exact fun K hK ↦ zero_lt_one.trans_le hK.1

/-- A map has maximal dilatation at most `K` on `Ω` exactly when it is `K`-quasiregular on `Ω` and
`det Du ≤ K ℓ(Du)ⁿ` almost everywhere on `Ω`. On `EuclideanSpace ℝ (Fin n)` this is
`K`-quasiregularity in the sense of Martio, Rickman and Väisälä
(`TauCeti.maximalDilatationOn_le_ofReal_iff_isACLpOn`). -/
theorem maximalDilatationOn_le_ofReal_iff (hDu : HasWeakFDerivOn volume Ω f Du) :
    maximalDilatationOn Ω f ≤ ENNReal.ofReal K ↔ IsQuasiregularOn K Ω f ∧
      ∀ᵐ x ∂volume.restrict (Ω : Set E), LinearMap.det (Du x : E →ₗ[ℝ] E) ≤
        K * (Du x : E →ₗ[ℝ] E).minimalStretch ^ finrank ℝ E := by
  rw [maximalDilatationOn_def, max_le_iff, outerDilatationOn_le_ofReal_iff,
    innerDilatationOn_le_ofReal_iff hDu]
  exact and_congr_right fun h ↦ ⟨fun h' ↦ h'.2.2, fun h' ↦ ⟨h.one_le, ⟨K, h⟩, h'⟩⟩

@[simp]
theorem one_le_outerDilatationOn : 1 ≤ outerDilatationOn Ω f :=
  le_iInf₂ fun _ hK ↦ ENNReal.one_le_ofReal.2 (IsQuasiregularOn.one_le hK)

@[simp]
theorem one_le_innerDilatationOn : 1 ≤ innerDilatationOn Ω f :=
  le_iInf₂ fun _ hK ↦ ENNReal.one_le_ofReal.2 hK.1

theorem outerDilatationOn_le_maximalDilatationOn :
    outerDilatationOn Ω f ≤ maximalDilatationOn Ω f :=
  le_max_left _ _

theorem innerDilatationOn_le_maximalDilatationOn :
    innerDilatationOn Ω f ≤ maximalDilatationOn Ω f :=
  le_max_right _ _

@[simp]
theorem one_le_maximalDilatationOn : 1 ≤ maximalDilatationOn Ω f :=
  one_le_outerDilatationOn.trans outerDilatationOn_le_maximalDilatationOn

/-- A map with maximal dilatation at most `K` on `Ω` is `K`-quasiregular on `Ω`. -/
theorem isQuasiregularOn_of_maximalDilatationOn_le
    (h : maximalDilatationOn Ω f ≤ ENNReal.ofReal K) : IsQuasiregularOn K Ω f :=
  outerDilatationOn_le_ofReal_iff.1 (outerDilatationOn_le_maximalDilatationOn.trans h)

/-! ### Finiteness -/

/-- The outer dilatation is finite exactly for the quasiregular maps. -/
theorem outerDilatationOn_lt_top_iff :
    outerDilatationOn Ω f < ⊤ ↔ ∃ K, IsQuasiregularOn K Ω f :=
  ⟨fun h ↦ ⟨_, outerDilatationOn_le_ofReal_iff.1 (ENNReal.ofReal_toReal h.ne).ge⟩,
    fun ⟨_, h⟩ ↦ (outerDilatationOn_le_ofReal_iff.2 h).trans_lt ENNReal.ofReal_lt_top⟩

/-- The inner dilatation is finite exactly for the quasiregular maps. -/
theorem innerDilatationOn_lt_top_iff :
    innerDilatationOn Ω f < ⊤ ↔ ∃ K, IsQuasiregularOn K Ω f := by
  refine ⟨fun h ↦ ?_, fun ⟨K, h⟩ ↦ ?_⟩
  · by_contra hq
    refine h.ne ?_
    simp [innerDilatationOn, hq]
  · obtain ⟨Du, hDu⟩ := h.exists_hasWeakFDerivOn
    exact ((innerDilatationOn_le_ofReal_iff hDu).2 ⟨one_le_pow₀ h.one_le, ⟨K, h⟩,
      h.det_le_pow_mul_minimalStretch_pow hDu⟩).trans_lt ENNReal.ofReal_lt_top

/-- The maximal dilatation is finite exactly for the quasiregular maps. -/
theorem maximalDilatationOn_lt_top_iff :
    maximalDilatationOn Ω f < ⊤ ↔ ∃ K, IsQuasiregularOn K Ω f := by
  rw [maximalDilatationOn_def, max_lt_iff, outerDilatationOn_lt_top_iff,
    innerDilatationOn_lt_top_iff, and_self_iff]

/-- The outer dilatation is `∞` exactly for the maps that are not quasiregular. -/
theorem outerDilatationOn_eq_top_iff :
    outerDilatationOn Ω f = ⊤ ↔ ¬ ∃ K, IsQuasiregularOn K Ω f := by
  rw [← outerDilatationOn_lt_top_iff, not_lt_top_iff]

/-- The inner dilatation is `∞` exactly for the maps that are not quasiregular. -/
theorem innerDilatationOn_eq_top_iff :
    innerDilatationOn Ω f = ⊤ ↔ ¬ ∃ K, IsQuasiregularOn K Ω f := by
  rw [← innerDilatationOn_lt_top_iff, not_lt_top_iff]

/-- The maximal dilatation is `∞` exactly for the maps that are not quasiregular. -/
theorem maximalDilatationOn_eq_top_iff :
    maximalDilatationOn Ω f = ⊤ ↔ ¬ ∃ K, IsQuasiregularOn K Ω f := by
  rw [← maximalDilatationOn_lt_top_iff, not_lt_top_iff]

/-- The outer dilatation of a quasiregular map is the least `K` for which the map is
`K`-quasiregular. -/
theorem isLeast_outerDilatationOn (hf : ∃ K, IsQuasiregularOn K Ω f) :
    IsLeast {K : ℝ | IsQuasiregularOn K Ω f} (outerDilatationOn Ω f).toReal := by
  have htop := (outerDilatationOn_lt_top_iff.2 hf).ne
  refine ⟨outerDilatationOn_le_ofReal_iff.1 (ENNReal.ofReal_toReal htop).ge, fun K hK ↦ ?_⟩
  exact ENNReal.toReal_le_of_le_ofReal (zero_le_one.trans (IsQuasiregularOn.one_le hK))
    (outerDilatationOn_le_ofReal_iff.2 hK)

/-- The inner dilatation of a quasiregular map with weak derivative `Du` is the least `K ≥ 1` with
`det Du ≤ K ℓ(Du)ⁿ` almost everywhere on `Ω`. -/
theorem isLeast_innerDilatationOn (hf : ∃ K, IsQuasiregularOn K Ω f)
    (hDu : HasWeakFDerivOn volume Ω f Du) :
    IsLeast {K : ℝ | 1 ≤ K ∧ ∀ᵐ x ∂volume.restrict (Ω : Set E),
      LinearMap.det (Du x : E →ₗ[ℝ] E) ≤ K * (Du x : E →ₗ[ℝ] E).minimalStretch ^ finrank ℝ E}
      (innerDilatationOn Ω f).toReal := by
  have htop := (innerDilatationOn_lt_top_iff.2 hf).ne
  have h := (innerDilatationOn_le_ofReal_iff hDu).1 (ENNReal.ofReal_toReal htop).ge
  refine ⟨⟨h.1, h.2.2⟩, fun K hK ↦ ENNReal.toReal_le_of_le_ofReal (zero_le_one.trans hK.1) ?_⟩
  exact (innerDilatationOn_le_ofReal_iff hDu).2 ⟨hK.1, hf, hK.2⟩

/-! ### Comparison of the dilatations -/

/-- **`K_I ≤ K_O ^ (n - 1)`** for a quasiregular map, `n = dim E`. For `n = 1` the right side is
`1`, so quasiregularity cannot be dropped. -/
theorem innerDilatationOn_le_outerDilatationOn_pow (hf : ∃ K, IsQuasiregularOn K Ω f) :
    innerDilatationOn Ω f ≤ outerDilatationOn Ω f ^ (finrank ℝ E - 1) := by
  have h := (isLeast_outerDilatationOn hf).1
  obtain ⟨Du, hDu⟩ := IsQuasiregularOn.exists_hasWeakFDerivOn h
  rw [← ENNReal.ofReal_toReal (outerDilatationOn_lt_top_iff.2 hf).ne,
    ← ENNReal.ofReal_pow ENNReal.toReal_nonneg, innerDilatationOn_le_ofReal_iff hDu]
  exact ⟨one_le_pow₀ h.one_le, hf, h.det_le_pow_mul_minimalStretch_pow hDu⟩

/-- **`K_O ≤ K_I ^ (n - 1)`** for a quasiregular map, `n = dim E`. For `n = 1` the right side is
`1`, so quasiregularity cannot be dropped. -/
theorem outerDilatationOn_le_innerDilatationOn_pow (hf : ∃ K, IsQuasiregularOn K Ω f) :
    outerDilatationOn Ω f ≤ innerDilatationOn Ω f ^ (finrank ℝ E - 1) := by
  obtain ⟨K, hK⟩ := hf
  obtain ⟨Du, hDu⟩ := hK.exists_hasWeakFDerivOn
  have h := (isLeast_innerDilatationOn ⟨K, hK⟩ hDu).1
  rw [← ENNReal.ofReal_toReal (innerDilatationOn_lt_top_iff.2 ⟨K, hK⟩).ne,
    ← ENNReal.ofReal_pow ENNReal.toReal_nonneg, outerDilatationOn_le_ofReal_iff]
  exact hK.of_det_le_mul_minimalStretch_pow h.1 hDu h.2

/-- **`K ≤ K_O ^ (n - 1)`** for a quasiregular map, `n = dim E`. With
`TauCeti.outerDilatationOn_le_maximalDilatationOn`, a bound on `K_O` and a bound on `K` single out
the same class of maps. -/
theorem maximalDilatationOn_le_outerDilatationOn_pow (hf : ∃ K, IsQuasiregularOn K Ω f) :
    maximalDilatationOn Ω f ≤ outerDilatationOn Ω f ^ (finrank ℝ E - 1) := by
  refine max_le ?_ (innerDilatationOn_le_outerDilatationOn_pow hf)
  rcases Nat.eq_zero_or_pos (finrank ℝ E - 1) with hn | hn
  · simpa [hn] using outerDilatationOn_le_innerDilatationOn_pow hf
  · exact le_self_pow₀ one_le_outerDilatationOn hn.ne'

/-- A `K`-quasiregular map has maximal dilatation at most `K ^ (n - 1)`, `n = dim E`. -/
theorem IsQuasiregularOn.maximalDilatationOn_le_pow (hf : IsQuasiregularOn K Ω f) :
    maximalDilatationOn Ω f ≤ ENNReal.ofReal (K ^ (finrank ℝ E - 1)) := by
  rw [ENNReal.ofReal_pow (zero_le_one.trans hf.one_le)]
  exact (maximalDilatationOn_le_outerDilatationOn_pow ⟨K, hf⟩).trans
    (pow_le_pow_left (outerDilatationOn_le_ofReal_iff.2 hf) _)

/-! ### Restriction to smaller open sets -/

/-- The outer dilatation does not increase under restriction to a smaller open set. -/
theorem outerDilatationOn_mono (hΩ : Ω' ≤ Ω) : outerDilatationOn Ω' f ≤ outerDilatationOn Ω f :=
  biInf_mono fun _ hK ↦ IsQuasiregularOn.mono hK hΩ

/-- The inner dilatation does not increase under restriction to a smaller open set. -/
theorem innerDilatationOn_mono (hΩ : Ω' ≤ Ω) : innerDilatationOn Ω' f ≤ innerDilatationOn Ω f :=
  biInf_mono fun _ ⟨hK, ⟨K', hK'⟩, Du, hDu, h⟩ ↦ ⟨hK, ⟨K', hK'.mono hΩ⟩, Du, hDu.mono hΩ,
    ae_restrict_of_ae_restrict_of_subset hΩ h⟩

/-- The maximal dilatation does not increase under restriction to a smaller open set. -/
theorem maximalDilatationOn_mono (hΩ : Ω' ≤ Ω) :
    maximalDilatationOn Ω' f ≤ maximalDilatationOn Ω f :=
  max_le_max (outerDilatationOn_mono hΩ) (innerDilatationOn_mono hΩ)

/-! ### Dilatation one -/

/-- The outer dilatation is one exactly for the `1`-quasiregular maps. -/
theorem outerDilatationOn_eq_one_iff : outerDilatationOn Ω f = 1 ↔ IsQuasiregularOn 1 Ω f := by
  rw [← outerDilatationOn_le_ofReal_iff, ENNReal.ofReal_one, one_le_outerDilatationOn.ge_iff_eq']

/-- The maximal dilatation is one exactly for the `1`-quasiregular maps. -/
theorem maximalDilatationOn_eq_one_iff :
    maximalDilatationOn Ω f = 1 ↔ IsQuasiregularOn 1 Ω f := by
  refine ⟨fun h ↦ isQuasiregularOn_of_maximalDilatationOn_le (by simp [h]), fun h ↦ ?_⟩
  exact le_antisymm (by simpa using h.maximalDilatationOn_le_pow) one_le_maximalDilatationOn

/-- The inner dilatation is one exactly for the `1`-quasiregular maps. -/
theorem innerDilatationOn_eq_one_iff : innerDilatationOn Ω f = 1 ↔ IsQuasiregularOn 1 Ω f := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hf := innerDilatationOn_lt_top_iff.1 (h ▸ ENNReal.one_lt_top)
    exact outerDilatationOn_eq_one_iff.1 (le_antisymm
      (by simpa [h] using outerDilatationOn_le_innerDilatationOn_pow hf) one_le_outerDilatationOn)
  · rw [← maximalDilatationOn_eq_one_iff] at h
    exact le_antisymm (h ▸ innerDilatationOn_le_maximalDilatationOn) one_le_innerDilatationOn

/-- In dimension at most one every quasiregular map has maximal dilatation one. -/
theorem maximalDilatationOn_eq_one_of_finrank_le_one (hE : finrank ℝ E ≤ 1)
    (hf : ∃ K, IsQuasiregularOn K Ω f) : maximalDilatationOn Ω f = 1 :=
  le_antisymm
    (by simpa [Nat.sub_eq_zero_of_le hE] using maximalDilatationOn_le_outerDilatationOn_pow hf)
    one_le_maximalDilatationOn

@[simp]
theorem outerDilatationOn_id : outerDilatationOn Ω (id : E → E) = 1 :=
  outerDilatationOn_eq_one_iff.2 (isQuasiregularOn_id Ω)

@[simp]
theorem innerDilatationOn_id : innerDilatationOn Ω (id : E → E) = 1 :=
  innerDilatationOn_eq_one_iff.2 (isQuasiregularOn_id Ω)

@[simp]
theorem maximalDilatationOn_id : maximalDilatationOn Ω (id : E → E) = 1 :=
  maximalDilatationOn_eq_one_iff.2 (isQuasiregularOn_id Ω)

end TauCeti
