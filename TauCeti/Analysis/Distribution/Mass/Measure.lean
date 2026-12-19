/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.Mass.Basic
public import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
public import TauCeti.MeasureTheory.Measure.ContentOfOpens
import TauCeti.MeasureTheory.Integral.Lebesgue.Support
import TauCeti.MeasureTheory.Measure.LevelSetCover

/-!
# The mass measure of a functional of locally finite mass

Let `Ω` be an open set of a real normed space `E` and let
`T : 𝓓^{n}(Ω, F) → ℝ` be a real-linear map on `F`-valued test functions with locally finite mass
(`Distribution.HasLocallyFiniteMass`). With `F = E [⋀^Fin k]→L[ℝ] ℝ` this is a `k`-current of
locally finite mass. This file constructs its **mass measure** `‖T‖`, a regular Borel measure on
the subtype `Ω`, finite on compact subsets of `Ω`, such that:

* on every open set `U` of `E`, `‖T‖ (Ω ∩ U)` is the local mass of `T` on `U`, the supremum of
  `|T φ|` over the tests `φ` supported in `U` with `‖φ x‖ ≤ 1`; in particular `‖T‖ Ω = mass T`;
* `|T φ| ≤ ∫ ‖φ‖ d‖T‖` for every test `φ`;
* `‖T‖` is the least outer regular measure with this domination property; in particular
  `‖S₁ + S₂‖ ≤ ‖S₁‖ + ‖S₂‖` for `S₁`, `S₂` of locally finite mass.

The measure lives on `Ω` and not on `E`: it need not be finite near the frontier of `Ω`. None of
this uses finite dimension: on an infinite-dimensional space every test function is zero, so
`T` has zero mass and `‖T‖` is the zero measure
(`Distribution.massMeasure_eq_zero_of_not_finiteDimensional`).
No Radon representation is claimed for functionals that do not have locally finite mass; for
these `Distribution.massMeasure` is the zero measure by convention.

The construction follows the proof of the Riesz representation theorem. The local mass is
countably subadditive on open sets, by a smooth partition of unity, and additive on disjoint
sets, by changing the signs of the tests. Its outer regularization on compact sets is therefore a
`MeasureTheory.Content` (`TauCeti.contentOfOpens`), whose induced measure is `‖T‖`. The
domination is obtained by cutting the support of `φ` into the level sets of `‖φ‖` and covering
them by open sets of almost the same measure
(`MeasureTheory.Measure.exists_isOpen_cover_sum_measure_mul_le`).

## Main declarations

* `Distribution.enorm_apply_le_sum_localMass_mul`: a test whose support is covered by finitely
  many open sets `Vᵢ`, on which `‖φ‖ ≤ cᵢ`, satisfies `|T φ| ≤ ∑ᵢ localMass T Vᵢ * cᵢ`.
* `Distribution.localMass_union_of_disjoint`: the local mass is additive on disjoint open sets.
* `Distribution.massMeasure`: the mass measure `‖T‖`.
* `Distribution.massMeasure_congr`: it depends only on the underlying function of `T`.
* `Distribution.massMeasure_preimage_coe`, `Distribution.massMeasure_univ`: its values on open
  sets and its total mass.
* `Distribution.isFiniteMeasure_massMeasure_iff`: it is finite exactly when `T` has finite mass.
* `Distribution.massMeasure_eq_zero_iff`: for functionals of locally finite mass, the mass
  measure is zero exactly when the functional vanishes.
* `Distribution.massMeasure_eq_zero_of_not_finiteDimensional`: on an infinite-dimensional space
  the mass measure is zero.
* The mass measure is regular and σ-finite (instances).
* `Distribution.lintegral_massMeasure_le_mul_mass`: a function bounded by `L` has integral at most
  `L M(T)`.
* `Distribution.enorm_apply_le_lintegral_massMeasure`: the domination `|T φ| ≤ ∫ ‖φ‖ d‖T‖`, and
  `Distribution.enorm_apply_le_massMeasure_mul` its form `|T φ| ≤ ‖T‖ (W) sup ‖φ‖` for a test
  supported in `W`.
* `Distribution.massMeasure_le_mass`: the mass measure of a set is at most the mass.
* `Distribution.massMeasure_le_of_enorm_apply_le`: minimality among outer regular measures.
* `Distribution.massMeasure_add_le`, `Distribution.massMeasure_sub_le`: `‖S₁ ± S₂‖ ≤ ‖S₁‖ + ‖S₂‖`
  for `S₁`, `S₂` of locally finite mass.
* `Distribution.massMeasure_neg`: `‖-S‖ = ‖S‖`.

## References

* H. Federer, *Geometric Measure Theory*, §4.1.5 and §4.1.7 (the variation measure `‖T‖` of a
  current representable by integration).
* L. Simon, *Introduction to Geometric Measure Theory*, Chapter 6, §2, and Chapter 1, §4 (the
  Riesz representation theorem for functionals on vector-valued functions).
* W. Rudin, *Real and Complex Analysis*, third edition, Theorem 2.14 (the level-set argument
  for the domination).
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace Filter Set Function TauCeti
open scoped BoundedContinuousFunction ENNReal NNReal Distributions Topology

namespace Distribution

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Opens E} {n : ℕ∞}
  {𝓕 : Type*} [FunLike 𝓕 𝓓^{n}(Ω, F) ℝ] [LinearMapClass 𝓕 ℝ 𝓓^{n}(Ω, F) ℝ]

section LocalMass

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Localization of the mass bound.** If the support of a test `φ` is covered by finitely many
open sets `W i`, and `‖φ‖ ≤ c i` on `W i`, then `‖T φ‖ ≤ ∑ i, localMass T (W i) * c i`. -/
theorem enorm_apply_le_sum_localMass_mul {𝓖 : Type*} [FunLike 𝓖 𝓓^{n}(Ω, F) V]
    [LinearMapClass 𝓖 ℝ 𝓓^{n}(Ω, F) V] (T : 𝓖) {ι : Type*} [Fintype ι] {φ : 𝓓^{n}(Ω, F)}
    {W : ι → Set E} (hW : ∀ i, IsOpen (W i)) (hφW : tsupport φ ⊆ ⋃ i, W i) {c : ι → ℝ≥0∞}
    (hφc : ∀ i, ∀ x ∈ W i, ‖φ x‖ₑ ≤ c i) :
    ‖T φ‖ₑ ≤ ∑ i, localMass T (W i) * c i := by
  classical
  obtain ⟨s, ψ, hψW, rfl, hψφ⟩ := φ.exists_sum_subordinate W hW hφW
  -- Each piece `ψ i` is bounded by `c i`: on `W i` by `‖ψ i‖ ≤ ‖φ‖`, and off `W i` it vanishes.
  have hψc (i : s) (x : E) : ‖ψ i x‖ₑ ≤ c i := by
    by_cases hx : x ∈ W i
    · refine le_trans ?_ (hφc i x hx)
      rw [← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hψφ i x)
    · simp [image_eq_zero_of_notMem_tsupport fun h => hx (hψW i h)]
  calc ‖T (∑ i, ψ i)‖ₑ ≤ ∑ i, ‖T (ψ i)‖ₑ := by rw [map_sum]; exact eNorm_sum_le _ _
    _ ≤ ∑ i : s, localMass T (W i) * c i := Finset.sum_le_sum fun i _ =>
        enorm_apply_le_localMass_mul_of_forall_enorm_le T (hψW i) (hψc i)
    _ ≤ ∑ i, localMass T (W i) * c i := by
        rw [Finset.sum_coe_sort s fun i => localMass T (W i) * c i]
        exact Finset.sum_le_sum_of_subset (Finset.subset_univ s)

/-- The local mass is subadditive on pairs of open sets. -/
theorem localMass_union_le {𝓖 : Type*} [FunLike 𝓖 𝓓^{n}(Ω, F) V]
    [LinearMapClass 𝓖 ℝ 𝓓^{n}(Ω, F) V] (T : 𝓖) {U U' : Set E} (hU : IsOpen U)
    (hU' : IsOpen U') : localMass T (U ∪ U') ≤ localMass T U + localMass T U' := by
  refine localMass_le_iff.2 fun φ hφ hφ1 => ?_
  have h := enorm_apply_le_sum_localMass_mul T (W := fun b : Bool => cond b U U') (c := fun _ => 1)
    (fun b => by cases b <;> assumption) (by rwa [← union_eq_iUnion])
    (fun _ x _ => by simpa [← ofReal_norm] using hφ1 x)
  simpa [add_comm] using h

/-- **Additivity of the local mass on disjoint open sets.** -/
theorem localMass_union_of_disjoint (T : 𝓕) {U U' : Set E} (hU : IsOpen U) (hU' : IsOpen U')
    (h : Disjoint U U') : localMass T (U ∪ U') = localMass T U + localMass T U' :=
  le_antisymm (localMass_union_le T hU hU') (localMass_add_localMass_le T h)

end LocalMass

section Content

/-- A compact subset of `Ω` has an open neighbourhood of finite local mass. The target may
be any real normed space, not just the scalars. -/
theorem HasLocallyFiniteMass.exists_open_localMass_ne_top
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {𝓖 : Type*} [FunLike 𝓖 𝓓^{n}(Ω, F) V] [LinearMapClass 𝓖 ℝ 𝓓^{n}(Ω, F) V]
    {T : 𝓖} (hT : HasLocallyFiniteMass T) {K : Set E}
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) : ∃ U : Opens E, K ⊆ (U : Set E) ∧ localMass T U ≠ ⊤ := by
  by_cases hE : FiniteDimensional ℝ E
  swap
  · -- Every test function is zero, so `T` has zero local mass on `Ω`.
    refine ⟨Ω, hKΩ, ne_top_of_le_ne_top ENNReal.zero_ne_top (localMass_le_iff.2 fun φ _ _ => ?_)⟩
    simp [TestFunction.eq_zero_of_not_finiteDimensional φ hE]
  obtain ⟨U, hU, hKU, hclΩ, hcl⟩ := exists_open_between_and_isCompact_closure hK Ω.isOpen hKΩ
  exact ⟨⟨U, hU⟩, hKU, ne_top_of_le_ne_top
    ((hasLocallyFiniteMass_iff_localMass_ne_top T).1 hT _ hcl hclΩ) (localMass_mono subset_closure)⟩

/-- The content on the compact subsets of `Ω` whose induced measure is the mass measure: the
outer regularization of the local mass. -/
private def massContent {T : 𝓕} (hT : HasLocallyFiniteMass T) : Content Ω :=
  contentOfOpens (m := fun U => localMass T U) (fun _ _ h => localMass_mono h)
    (fun U V _ _ => localMass_union_le T U.isOpen V.isOpen)
    (fun _ _ _ _ h => localMass_add_localMass_le T (Opens.coe_disjoint.2 h))
    fun _ hK hKΩ => hT.exists_open_localMass_ne_top hK hKΩ

end Content

section Measure

variable [MeasurableSpace E] [BorelSpace E]

/-- The **mass measure** `‖T‖` of a real-valued linear map `T` on test functions with locally
finite mass: the regular Borel measure on `Ω` whose value on `Ω ∩ U`, for `U` open, is the local
mass of `T` on `U` (`Distribution.massMeasure_preimage_coe`). It dominates evaluation,
`|T φ| ≤ ∫ ‖φ‖ d‖T‖` (`Distribution.enorm_apply_le_lintegral_massMeasure`), and is the least
outer regular measure doing so (`Distribution.massMeasure_le_of_enorm_apply_le`). If `T` does not
have locally finite mass, it is the zero measure by convention. -/
def massMeasure (T : 𝓕) : Measure Ω :=
  open scoped Classical in
  if hT : HasLocallyFiniteMass T then (massContent hT).measure else 0

variable {T : 𝓕}

private theorem massMeasure_eq (hT : HasLocallyFiniteMass T) :
    massMeasure T = (massContent hT).measure := by
  simp [massMeasure, hT]

@[simp]
theorem massMeasure_of_not_hasLocallyFiniteMass (hT : ¬HasLocallyFiniteMass T) :
    massMeasure T = 0 := by
  simp [massMeasure, hT]

/-- The mass measure depends only on the underlying function of `T`, so for instance a continuous
linear map and its underlying linear map have the same mass measure. -/
theorem massMeasure_congr {𝓖 : Type*} [FunLike 𝓖 𝓓^{n}(Ω, F) ℝ]
    [LinearMapClass 𝓖 ℝ 𝓓^{n}(Ω, F) ℝ] {S : 𝓖} (h : ⇑T = ⇑S) :
    massMeasure T = massMeasure S := by
  by_cases hT : HasLocallyFiniteMass T
  · have hS : HasLocallyFiniteMass S := h ▸ hT
    rw [massMeasure_eq hT, massMeasure_eq hS]
    congr 1
    simp only [massContent, h]
  · rw [massMeasure_of_not_hasLocallyFiniteMass hT,
      massMeasure_of_not_hasLocallyFiniteMass (h ▸ hT : ¬HasLocallyFiniteMass S)]

/-- **The mass measure on open sets.** For an open set `U` of `E`, the mass measure of `Ω ∩ U` is
the local mass of `T` on `U`. -/
theorem massMeasure_preimage_coe (hT : HasLocallyFiniteMass T) {U : Set E} (hU : IsOpen U) :
    massMeasure T ((↑) ⁻¹' U) = localMass T U := by
  rw [massMeasure_eq hT]
  refine contentOfOpens_measure_preimage_coe (U := ⟨U, hU⟩) _ _ _ _
    (localMass_le_iff.2 fun φ hφU hφ => ?_)
  -- The support of `φ` is a compact subset of `Ω ∩ U`.
  have hK : ((↑) '' ((↑) ⁻¹' tsupport φ : Set Ω) : Set E) = tsupport φ := by
    refine image_preimage_eq_of_subset ?_
    simpa using φ.tsupport_subset
  let K : Compacts Ω := ⟨(↑) ⁻¹' tsupport φ, Subtype.isCompact_iff.2 <| by
    rw [hK]; exact φ.hasCompactSupport.isCompact⟩
  exact le_iSup₂_of_le K (preimage_mono hφU)
    (le_opensInf fun V hφV _ => enorm_le_localMass (hK.symm.subset.trans hφV) hφ)

/-- The total mass of the mass measure is the mass. -/
@[simp]
theorem massMeasure_univ (hT : HasLocallyFiniteMass T) : massMeasure T univ = mass T := by
  simpa using massMeasure_preimage_coe hT isOpen_univ

/-- The mass measure is finite exactly when the functional has finite mass. -/
theorem isFiniteMeasure_massMeasure_iff (hT : HasLocallyFiniteMass T) :
    IsFiniteMeasure (massMeasure T) ↔ mass T ≠ ⊤ := by
  rw [isFiniteMeasure_iff, massMeasure_univ hT, lt_top_iff_ne_top]

/-- For a linear functional `T` of locally finite mass, its `Distribution.massMeasure` is zero
if and only if `T` vanishes on all test functions. -/
@[simp]
theorem massMeasure_eq_zero_iff (hT : HasLocallyFiniteMass T) : massMeasure T = 0 ↔ ⇑T = 0 := by
  rw [← Measure.measure_univ_eq_zero, massMeasure_univ hT, mass_eq_zero_iff]

/-- The mass measure of the zero distribution is zero. -/
@[simp]
theorem massMeasure_zero [Zero 𝓕] [IsZeroApply 𝓕] : massMeasure (0 : 𝓕) = 0 := by
  have h : HasLocallyFiniteMass (⇑(0 : 𝓕)) := by
    rw [FunLike.coe_zero]
    exact hasLocallyFiniteMass_zero
  rw [massMeasure_eq_zero_iff h]
  exact FunLike.coe_zero

/-- On an infinite-dimensional space the mass measure is zero: every test function is zero, so
`T` has zero mass. -/
theorem massMeasure_eq_zero_of_not_finiteDimensional (hE : ¬FiniteDimensional ℝ E) :
    massMeasure T = 0 := by
  by_cases hT : HasLocallyFiniteMass T
  · rw [← Measure.measure_univ_eq_zero, massMeasure_univ hT,
      mass_eq_zero_of_not_finiteDimensional hE T]
  · exact massMeasure_of_not_hasLocallyFiniteMass hT

/-- The mass measure is regular. In finite dimension `Ω` is locally compact; otherwise the mass
measure is zero. -/
instance : (massMeasure T).Regular := by
  by_cases hE : FiniteDimensional ℝ E
  · have : LocallyCompactSpace Ω := Ω.isOpen.locallyCompactSpace
    unfold massMeasure
    split_ifs <;> infer_instance
  · rw [massMeasure_eq_zero_of_not_finiteDimensional hE]
    infer_instance

/-- The mass measure is σ-finite. In finite dimension `Ω` is locally compact and second countable,
so the locally finite mass measure is σ-finite; otherwise the mass measure is zero. -/
instance : SigmaFinite (massMeasure T) := by
  by_cases hE : FiniteDimensional ℝ E
  · have : LocallyCompactSpace Ω := Ω.isOpen.locallyCompactSpace
    infer_instance
  · rw [massMeasure_eq_zero_of_not_finiteDimensional hE]
    infer_instance

/-- A function bounded by `L` on `Ω` has integral at most `L M(T)` against the mass measure. -/
theorem lintegral_massMeasure_le_mul_mass (hT : HasLocallyFiniteMass T) {f : Ω → ℝ≥0∞}
    {L : ℝ≥0∞} (hf : ∀ x, f x ≤ L) : ∫⁻ x, f x ∂massMeasure T ≤ L * mass T := by
  calc ∫⁻ x, f x ∂massMeasure T ≤ ∫⁻ _, L ∂massMeasure T := lintegral_mono hf
    _ = L * mass T := by rw [lintegral_const, massMeasure_univ hT]

/-- **Domination by the mass measure.** For a linear map `T` with locally finite mass,
`‖T φ‖ ≤ ∫ ‖φ‖ d‖T‖` for every test `φ`. -/
theorem enorm_apply_le_lintegral_massMeasure (hT : HasLocallyFiniteMass T) (φ : 𝓓^{n}(Ω, F)) :
    ‖T φ‖ₑ ≤ ∫⁻ x, ‖φ x‖ₑ ∂massMeasure T := by
  have hφΩ : ((↑) '' ((↑) ⁻¹' tsupport φ : Set Ω) : Set E) = tsupport φ :=
    image_preimage_eq_of_subset (by simpa using φ.tsupport_subset)
  have hK : IsCompact ((↑) ⁻¹' tsupport φ : Set Ω) := Subtype.isCompact_iff.2 <| by
    rw [hφΩ]
    exact φ.hasCompactSupport.isCompact
  simp only [eNorm_eq_nnNorm (φ _)]
  -- It suffices to bound `T φ` for each cover of the support by open sets `V j` of `Ω`, on which
  -- `‖φ‖ ≤ c j`.
  refine ((massMeasure T).le_setLIntegral_of_forall_isOpen_cover (g := fun x : Ω => ‖φ x‖₊)
    (φ.continuous.comp continuous_subtypeVal).nnNorm hK fun N V c hV hφV hc => ?_).trans
    (setLIntegral_le_lintegral _ _)
  have hVo (j : Fin N) : IsOpen ((↑) '' V j : Set E) := Ω.isOpen.isOpenMap_subtypeVal _ (hV j)
  have hmass (j : Fin N) : massMeasure T (V j) = localMass T ((↑) '' V j) := by
    rw [← massMeasure_preimage_coe hT (hVo j), preimage_image_eq _ Subtype.val_injective]
  simp only [hmass]
  refine enorm_apply_le_sum_localMass_mul T hVo (fun x hx => ?_) ?_
  · obtain ⟨j, hj⟩ := mem_iUnion.1 (@hφV ⟨x, φ.tsupport_subset hx⟩ hx)
    exact mem_iUnion.2 ⟨j, _, hj, rfl⟩
  · rintro j _ ⟨x, hx, rfl⟩
    rw [eNorm_eq_nnNorm]
    exact ENNReal.coe_le_coe.2 (hc j x hx)

/-- **Localized domination by the mass measure.** For a linear map `T` with locally finite mass and
a test `φ` supported in a set `W`, `‖T φ‖ ≤ ‖T‖ (Ω ∩ W) sup ‖φ‖`. The set `W` need not be
measurable. -/
theorem enorm_apply_le_massMeasure_mul (hT : HasLocallyFiniteMass T) {φ : 𝓓^{n}(Ω, F)} {W : Set E}
    (hφW : tsupport φ ⊆ W) :
    ‖T φ‖ₑ ≤ massMeasure T ((↑) ⁻¹' W) * ‖φ.toBoundedContinuousFunction‖ₑ := by
  refine (enorm_apply_le_lintegral_massMeasure hT φ).trans <| (lintegral_mono fun x => ?_).trans
    ((lintegral_indicator_const_le _ _).trans_eq (mul_comm _ _))
  by_cases hx : (x : E) ∈ W
  · rw [indicator_of_mem (mem_preimage.2 hx)]
    simpa [← ofReal_norm, TestFunction.coe_toBoundedContinuousFunction] using
      ENNReal.ofReal_le_ofReal
        (BoundedContinuousFunction.norm_coe_le_norm φ.toBoundedContinuousFunction x)
  · simp [image_eq_zero_of_notMem_tsupport fun h => hx (hφW h)]

/-- The mass measure of any set is at most the mass. -/
theorem massMeasure_le_mass (s : Set Ω) : massMeasure T s ≤ mass T := by
  by_cases hT : HasLocallyFiniteMass T
  · exact (measure_mono (subset_univ s)).trans (massMeasure_univ hT).le
  · simp [hT]

/-- **Minimality of the mass measure.** Every outer regular measure `ν` on `Ω` dominating
evaluation, `‖T φ‖ ≤ ∫ ‖φ‖ dν` for every test `φ`, is at least the mass measure. -/
theorem massMeasure_le_of_enorm_apply_le (ν : Measure Ω) [ν.OuterRegular]
    (h : ∀ φ : 𝓓^{n}(Ω, F), ‖T φ‖ₑ ≤ ∫⁻ x, ‖φ x‖ₑ ∂ν) : massMeasure T ≤ ν := by
  by_cases hT : HasLocallyFiniteMass T
  swap
  · rw [massMeasure_of_not_hasLocallyFiniteMass hT]
    exact Measure.zero_le ν
  -- The two measures compare on open sets, and both are outer regular.
  have hopen (U : Set Ω) (hU : IsOpen U) : massMeasure T U ≤ ν U := by
    obtain ⟨U', hU', rfl⟩ := isOpen_induced_iff.1 hU
    rw [massMeasure_preimage_coe hT hU']
    refine localMass_le_iff.2 fun φ hφU hφ => (h φ).trans ?_
    simpa using lintegral_enorm_le_ofReal_mul_measure ν hU.measurableSet
      (fun x hx => hφU (subset_tsupport _ hx)) fun x => hφ x
  refine Measure.le_iff'.2 fun s => ?_
  rw [s.measure_eq_iInf_isOpen (massMeasure T), s.measure_eq_iInf_isOpen ν]
  exact iInf₂_mono fun U _ => iInf_mono fun hU => hopen U hU

/-- **Uniqueness of the mass measure.** An outer regular measure on `Ω` whose value on `Ω ∩ U` is
the local mass of `T` on `U`, for every open set `U` of `E`, is the mass measure. -/
theorem eq_massMeasure_of_preimage_coe (hT : HasLocallyFiniteMass T) (ν : Measure Ω)
    [ν.OuterRegular] (h : ∀ U : Set E, IsOpen U → ν ((↑) ⁻¹' U) = localMass T U) :
    ν = massMeasure T := by
  refine Measure.OuterRegular.ext_isOpen fun U hU => ?_
  obtain ⟨U', hU', rfl⟩ := isOpen_induced_iff.1 hU
  rw [h U' hU', massMeasure_preimage_coe hT hU']

/-- **Subadditivity of the mass measure.** `‖S₁ + S₂‖ ≤ ‖S₁‖ + ‖S₂‖` for continuous linear maps of
locally finite mass. -/
theorem massMeasure_add_le {S₁ S₂ : 𝓓^{n}(Ω, F) →L[ℝ] ℝ} (h₁ : HasLocallyFiniteMass S₁)
    (h₂ : HasLocallyFiniteMass S₂) :
    massMeasure (S₁ + S₂) ≤ massMeasure S₁ + massMeasure S₂ := by
  by_cases hE : FiniteDimensional ℝ E
  swap
  · simp [massMeasure_eq_zero_of_not_finiteDimensional hE]
  have : LocallyCompactSpace Ω := Ω.isOpen.locallyCompactSpace
  have : IsFiniteMeasureOnCompacts (massMeasure S₁ + massMeasure S₂) :=
    ⟨fun K hK ↦ by simpa using ⟨hK.measure_lt_top, hK.measure_lt_top⟩⟩
  refine massMeasure_le_of_enorm_apply_le _ fun φ ↦ ?_
  rw [lintegral_add_measure, add_apply]
  exact (eNorm_add_le _ _).trans (add_le_add (enorm_apply_le_lintegral_massMeasure h₁ φ)
    (enorm_apply_le_lintegral_massMeasure h₂ φ))

/-- Scaling a functional scales its mass measure by the absolute value of the scalar,
including the convention of zero for functionals without locally finite mass. -/
@[simp]
theorem massMeasure_smul (a : ℝ) (S : 𝓓^{n}(Ω, F) →L[ℝ] ℝ) :
    massMeasure (a • S) = ‖a‖ₑ • massMeasure S := by
  by_cases ha : a = 0
  · subst a
    simp only [zero_smul, eNorm_zero]
    rw [← Measure.measure_univ_eq_zero, massMeasure_univ hasLocallyFiniteMass_zero]
    exact mass_zero
  by_cases hS : HasLocallyFiniteMass S
  · have hS' : HasLocallyFiniteMass (a • S) := hS.smul a
    have : (‖a‖ₑ • massMeasure S).OuterRegular :=
      Measure.OuterRegular.smul _ eNorm_ne_top
    refine (eq_massMeasure_of_preimage_coe hS' _ fun U hU ↦ ?_).symm
    rw [smul_apply, massMeasure_preimage_coe hS hU, FunLike.coe_smul, localMass_smul,
      smul_eq_mul]
  · have hS' : ¬HasLocallyFiniteMass (a • S) := fun h ↦ hS (by
      simpa [smul_smul, ha] using h.smul a⁻¹)
    rw [massMeasure_of_not_hasLocallyFiniteMass hS, massMeasure_of_not_hasLocallyFiniteMass hS']
    simp

/-- The mass measure of the zero functional is zero. -/
@[simp]
theorem massMeasure_zero : massMeasure (0 : 𝓓^{n}(Ω, F) →L[ℝ] ℝ) = 0 :=
  (massMeasure_eq_zero_iff (by simpa using hasLocallyFiniteMass_zero)).2 (by simp)

/-- The mass measure is invariant under negation: `‖-S‖ = ‖S‖`. -/
@[simp]
theorem massMeasure_neg (S : 𝓓^{n}(Ω, F) →L[ℝ] ℝ) : massMeasure (-S) = massMeasure S := by
  by_cases hS : HasLocallyFiniteMass S
  · have hS' : HasLocallyFiniteMass (-S) := by rw [FunLike.coe_neg]; exact hS.neg
    refine (eq_massMeasure_of_preimage_coe hS' _ fun U hU ↦ ?_).symm
    rw [massMeasure_preimage_coe hS hU, FunLike.coe_neg, localMass_neg]
  · have hS' : ¬HasLocallyFiniteMass (-S) := fun h ↦ hS (by simpa using h.neg)
    rw [massMeasure_of_not_hasLocallyFiniteMass hS, massMeasure_of_not_hasLocallyFiniteMass hS']

/-- `‖S₁ - S₂‖ ≤ ‖S₁‖ + ‖S₂‖` for continuous linear maps of locally finite mass. -/
theorem massMeasure_sub_le {S₁ S₂ : 𝓓^{n}(Ω, F) →L[ℝ] ℝ} (h₁ : HasLocallyFiniteMass S₁)
    (h₂ : HasLocallyFiniteMass S₂) :
    massMeasure (S₁ - S₂) ≤ massMeasure S₁ + massMeasure S₂ := by
  have h₂' : HasLocallyFiniteMass (-S₂) := by rw [FunLike.coe_neg]; exact h₂.neg
  simpa [sub_eq_add_neg] using massMeasure_add_le h₁ h₂'

end Measure

end Distribution
