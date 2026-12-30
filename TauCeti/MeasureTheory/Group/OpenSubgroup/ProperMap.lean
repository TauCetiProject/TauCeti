/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import TauCeti.MeasureTheory.Function.Lp.SMulMeasure
import TauCeti.MeasureTheory.Group.OpenSubgroup.Basic
import TauCeti.Topology.Maps.Proper.Basic

/-!
# Haar measures and proper homomorphisms with open range

Let `f : G →* H` be a proper homomorphism of topological groups whose range is open, where `H` is
locally compact and second countable. Examples, for such `H`, are the projection to the quotient by
a compact normal subgroup, the inclusion of an open subgroup, and `SL(n, ℝ) → PGL(n, ℝ)`. The image
under `f` of a Haar measure `ν` of `G` is then a positive multiple of the restriction to `f(G)` of
any Haar measure `μ` of `H` (`MonoidHom.exists_restrict_range_eq_smul_map`). So an almost everywhere
strongly measurable function on `H` that vanishes off `f(G)` is in `Lᵖ(μ)` exactly when its pullback
along `f` is in `Lᵖ(ν)` (`MonoidHom.memLp_comp_iff_of_isProperMap`).

## Main results

* `MonoidHom.exists_restrict_range_eq_smul_map`: `μ|_{f(G)} = c • f_* ν` with `c ≠ 0`.
* `MonoidHom.memLp_comp_iff_of_isProperMap`: the comparison of `Lᵖ` functions.
-/

public section

open MeasureTheory Measure Set
open scoped ENNReal NNReal

namespace MonoidHom

variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]

/-- Let `f : G →* H` be a proper homomorphism with open range, where `H` is locally compact and
second countable. The restriction to the range of a Haar measure of `H` is a positive multiple of
the image under `f` of a given Haar measure of `G`. -/
@[to_additive /-- Let `f : G →+ H` be a proper homomorphism with open range, where `H` is locally
compact and second countable. The restriction to the range of an additive Haar measure of `H` is a
positive multiple of the image under `f` of a given additive Haar measure of `G`. -/]
theorem exists_restrict_range_eq_smul_map (f : G →* H) (hf : IsProperMap f)
    (hr : IsOpen (Set.range f)) (ν : Measure G) [ν.IsHaarMeasure] (μ : Measure H)
    [μ.IsHaarMeasure] :
    ∃ c : ℝ≥0, c ≠ 0 ∧ μ.restrict (Set.range f) = c • ν.map f := by
  let R : OpenSubgroup H := ⟨f.range, hr⟩
  let q : G →* R := f.rangeRestrict
  have hqf : ((↑) : R → H) ∘ q = f := funext f.coe_rangeRestrict
  have hq : IsProperMap q := isProperMap_of_comp_of_inj (hf.continuous.subtype_mk _)
    continuous_subtypeVal hf Subtype.val_injective
  have hR : Topology.IsOpenEmbedding ((↑) : R → H) := hr.isOpenEmbedding_subtypeVal
  have : LocallyCompactSpace R := hR.locallyCompactSpace
  have : SecondCountableTopology R := hR.isEmbedding.secondCountableTopology
  have : (ν.map q).IsHaarMeasure :=
    isHaarMeasure_map ν q hq.continuous f.rangeRestrict_surjective hq.tendsto_cocompact
  -- Both `ν.map q` and the pullback of `μ` are Haar measures of the open subgroup `f(G)`.
  refine ⟨haarScalarFactor (μ.comap ((↑) : R → H)) (ν.map q),
    (haarScalarFactor_pos_of_isHaarMeasure _ _).ne', ?_⟩
  have hrange : Set.range ((↑) : R → H) = Set.range f := Subtype.range_coe
  calc μ.restrict (Set.range f) = (μ.comap ((↑) : R → H)).map ((↑) : R → H) := by
        rw [hR.measurableEmbedding.map_comap, hrange]
    _ = (haarScalarFactor (μ.comap ((↑) : R → H)) (ν.map q) • ν.map q).map ((↑) : R → H) := by
        rw [← isMulLeftInvariant_eq_smul (μ.comap ((↑) : R → H)) (ν.map q)]
    _ = haarScalarFactor (μ.comap ((↑) : R → H)) (ν.map q) • ν.map f := by
        rw [Measure.map_smul _ hR.measurableEmbedding.measurable.aemeasurable,
          map_map hR.measurableEmbedding.measurable hq.continuous.measurable, hqf]

/-- Let `f : G →* H` be a proper homomorphism with open range, where `H` is locally compact and
second countable, and let `u` be an almost everywhere strongly measurable function on `H` vanishing
off the range. Then `u` is in `Lᵖ` for a Haar measure of `H` exactly when `u ∘ f` is in `Lᵖ` for a
Haar measure of `G`. -/
@[to_additive /-- Let `f : G →+ H` be a proper homomorphism with open range, where `H` is locally
compact and second countable, and let `u` be an almost everywhere strongly measurable function on
`H` vanishing off the range. Then `u` is in `Lᵖ` for an additive Haar measure of `H` exactly when
`u ∘ f` is in `Lᵖ` for an additive Haar measure of `G`. -/]
theorem memLp_comp_iff_of_isProperMap {E : Type*} [NormedAddCommGroup E] (f : G →* H)
    (hf : IsProperMap f) (hr : IsOpen (Set.range f)) (ν : Measure G) [ν.IsHaarMeasure]
    (μ : Measure H) [μ.IsHaarMeasure] {p : ℝ≥0∞} {u : H → E} (hu : AEStronglyMeasurable u μ)
    (h0 : ∀ x ∉ Set.range f, u x = 0) : MemLp (u ∘ f) p ν ↔ MemLp u p μ := by
  obtain ⟨c, hc, h⟩ := f.exists_restrict_range_eq_smul_map hf hr ν μ
  have hmap : ν.map f = c⁻¹ • μ.restrict (Set.range f) := by rw [h, inv_smul_smul₀ hc]
  have hu' : AEStronglyMeasurable u (ν.map f) := hmap ▸ hu.restrict.smul_measure _
  have hind : (Set.range f).indicator u = u :=
    indicator_eq_self.2 (Function.support_subset_iff'.2 h0)
  rw [← memLp_map_measure_iff hu' hf.continuous.aemeasurable]
  nth_rw 2 [← hind]
  rw [memLp_indicator_iff_restrict hr.measurableSet.nullMeasurableSet, h]
  exact (memLp_smul_measure_nnreal_iff hc).symm

end MonoidHom
