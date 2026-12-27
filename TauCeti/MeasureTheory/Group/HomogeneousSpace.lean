/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Topology.Maps.Proper.Basic
public import TauCeti.MeasureTheory.Group.Lattice
import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic
import TauCeti.MeasureTheory.Measure.Haar.Basic
import TauCeti.MeasureTheory.Measure.Haar.Unimodular
import TauCeti.Topology.Algebra.GroupAction.Transitive

/-!
# Haar measures and invariant measures on homogeneous spaces with compact stabilizers

Let a second countable locally compact group `G` act on a space `X` so that the orbit map
`p : g ↦ g • x₀` of a point is proper, and suppose that `p` has a measurable section `s`. Then `X`
is `G ⧸ K` for the compact stabilizer `K` of `x₀`, and every nonzero `G`-invariant measure `ν` on
`X` which is finite on compact sets is the image under `p` of exactly one Haar measure on `G`.
This Haar measure is the image of `ν ⊗ κ` under `(x, k) ↦ s x * k`, where `κ` is the Haar measure
of total mass `1` on `K`.

Let `Γ` be a subgroup of `G`, and let `μ` be the Haar measure on `G` with image `ν`. The preimage
under `p` of a fundamental domain for `Γ` in `X` is a fundamental domain for the action of `Γ` on
`G` by left multiplication, of the same measure. So if `Γ` is countable and has a fundamental domain
in `X`, its covolumes on `G` and on `X` are equal. If moreover `G` is unimodular and `Γ` is
discrete, then `Γ` is a lattice exactly when it has finite covolume on `X`.

The construction of the Haar measure and the proof that it is left invariant generalize the case of
`SL(2, ℝ)` acting on the upper half-plane, the Haar measure
`Matrix.SpecialLinearGroup.instMeasureSpaceSL2R` of
`TauCeti/MeasureTheory/Measure/Haar/Matrix/SpecialLinearTwo.lean`.

## Main results

* `MeasureTheory.Measure.isHaarMeasure_map_prod_stabilizer`: the image of `ν ⊗ κ` is a Haar measure.
* `MeasureTheory.Measure.map_smul_const_map_prod_stabilizer`: its image under the orbit map is `ν`.
* `MeasureTheory.Measure.exists_isHaarMeasure_map_smul_const_eq`: existence of a Haar measure with a
  given invariant image.
* `MeasureTheory.Measure.eq_of_map_smul_const_eq`: uniqueness of this Haar measure.
* `MeasureTheory.IsFundamentalDomain.preimage_smul_const`: preimages of fundamental domains under
  the orbit map.
* `Subgroup.covolume_eq_covolume_of_measurePreserving_smul_const`,
  `Subgroup.covolume_op_eq_covolume_of_measurePreserving_smul_const`: equality of the covolumes.
* `Subgroup.isLattice_iff_discreteTopology_and_covolume_lt_top_of_measurePreserving_smul_const`: the
  criterion for lattices.

## References

* D. Witte Morris, *Introduction to Arithmetic Groups*, Deductive Press, 2015, §4.1.
-/

public section

open MeasureTheory MulAction Set Topology
open scoped ENNReal Pointwise

variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace G] [MeasurableSpace X]

namespace MeasureTheory

/-- **Fundamental domains and orbit maps**: if `F` is a fundamental domain for the action of a
subgroup `Γ` of `G` on `X`, then its preimage under the orbit map `g ↦ g • x₀` is a fundamental
domain for the action of `Γ` on `G` by left multiplication. -/
theorem IsFundamentalDomain.preimage_smul_const {Γ : Subgroup G} {μ : Measure G} {ν : Measure X}
    {x₀ : X} (hp : QuasiMeasurePreserving (fun g : G ↦ g • x₀) μ ν) {F : Set X}
    (hF : IsFundamentalDomain Γ F ν) :
    IsFundamentalDomain Γ ((fun g : G ↦ g • x₀) ⁻¹' F) μ :=
  hF.preimage_of_equiv hp Function.bijective_id fun γ g ↦ by simp [Subgroup.smul_def, mul_smul]

namespace Measure

/-- Let `s` be a measurable section of the orbit map `g ↦ g • x₀`, and `κ` a probability measure on
the stabilizer `K` of `x₀`. The orbit map carries the image of `ν ⊗ κ` under `(x, k) ↦ s x * k` to
`ν`. -/
theorem map_smul_const_map_prod_stabilizer [MeasurableMul₂ G] {x₀ : X}
    (hp : Measurable fun g : G ↦ g • x₀) {s : X → G} (hs : Measurable s)
    (hsx : ∀ x, s x • x₀ = x) (ν : Measure X)
    (κ : Measure (stabilizer G x₀)) [IsProbabilityMeasure κ] :
    ((ν.prod κ).map fun y ↦ s y.1 * y.2).map (fun g ↦ g • x₀) = ν := by
  have hm : Measurable fun y : X × stabilizer G x₀ ↦ s y.1 * y.2 :=
    (hs.comp measurable_fst).mul (measurable_subtypeVal.comp measurable_snd)
  have h : (fun g : G ↦ g • x₀) ∘ (fun y : X × stabilizer G x₀ ↦ s y.1 * y.2) = Prod.fst :=
    funext fun y ↦ by
      rw [Function.comp_apply, mul_smul, mem_stabilizer_iff.1 y.2.property, hsx]
  rw [map_map hp hm, h, map_fst_prod, measure_univ, one_smul]

variable [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [BorelSpace G] [TopologicalSpace X] [BorelSpace X]
  {x₀ : X}

/-- **The Haar measure attached to an invariant measure on a homogeneous space**: let the orbit map
`g ↦ g • x₀` be proper with a measurable section `s`, let `ν` be a nonzero invariant measure on `X`
which is finite on compact sets, and let `κ` be the invariant probability measure on the
stabilizer `K` of `x₀`. Then the image of `ν ⊗ κ` under `(x, k) ↦ s x * k` is a Haar measure. -/
theorem isHaarMeasure_map_prod_stabilizer
    (hp : IsProperMap fun g : G ↦ g • x₀) {s : X → G} (hs : Measurable s)
    (hsx : ∀ x, s x • x₀ = x) (ν : Measure X) [SMulInvariantMeasure G X ν]
    [IsFiniteMeasureOnCompacts ν] [NeZero ν] (κ : Measure (stabilizer G x₀))
    [κ.IsMulLeftInvariant] [IsProbabilityMeasure κ] :
    ((ν.prod κ).map fun y ↦ s y.1 * y.2).IsHaarMeasure := by
  -- the orbit map is a quotient map, so `X` inherits its properties from `G`
  have hsurj : Function.Surjective fun g : G ↦ g • x₀ := fun x ↦ ⟨s x, hsx x⟩
  have : ContinuousSMul G X := (hp.isClosedMap.isQuotientMap hp.continuous hsurj).continuousSMul
  have : SigmaCompactSpace X := isSigmaCompact_univ_iff.1 <| by
    simpa [hsurj.range_eq] using isSigmaCompact_range hp.continuous
  have : SecondCountableTopology (stabilizer G x₀) :=
    TopologicalSpace.Subtype.secondCountableTopology (stabilizer G x₀ : Set G)
  have hμν := map_smul_const_map_prod_stabilizer hp.continuous.measurable hs hsx ν κ
  let m : X × stabilizer G x₀ → G := fun y ↦ s y.1 * y.2
  have hm : Measurable m := (hs.comp measurable_fst).mul (measurable_subtypeVal.comp measurable_snd)
  -- left translation by `g` is `(x, k) ↦ (g • x, c x * k)` in the coordinates `m`
  have hinv : ((ν.prod κ).map m).IsMulLeftInvariant := by
    refine ⟨fun g ↦ ?_⟩
    have hcK (x : X) : (s (g • x))⁻¹ * (g * s x) ∈ stabilizer G x₀ := by
      rw [mem_stabilizer_iff, mul_smul, mul_smul, hsx, inv_smul_eq_iff, hsx]
    let c : X → stabilizer G x₀ := fun x ↦ ⟨(s (g • x))⁻¹ * (g * s x), hcK x⟩
    have hc : Measurable c :=
      ((hs.comp (measurable_const_smul g)).inv.mul (hs.const_mul g)).subtype_mk
    have hT := (measurePreserving_smul g ν).skew_product (g := fun x k ↦ c x * k)
      (μc := κ) (μd := κ)
      ((hc.comp measurable_fst).mul measurable_snd)
      (ae_of_all _ fun x ↦ map_mul_left_eq_self κ (c x))
    have hcomm : (fun x : G ↦ g * x) ∘ m = m ∘ fun y ↦ (g • y.1, c y.1 * y.2) := by
      ext y
      simp [m, c, mul_assoc]
    rw [map_map (measurable_const_mul g) hm, hcomm, ← map_map hm hT.measurable, hT.map_eq]
  have hfin : IsFiniteMeasureOnCompacts ((ν.prod κ).map m) :=
    have : IsFiniteMeasureOnCompacts (((ν.prod κ).map m).map fun g ↦ g • x₀) := hμν.symm ▸ ‹_›
    isFiniteMeasureOnCompacts_of_map _ hp.continuous hp.continuous.measurable.aemeasurable
  have : NeZero ((ν.prod κ).map m) :=
    ⟨fun h ↦ NeZero.ne ν (by rw [← hμν, show (ν.prod κ).map _ = 0 from h, Measure.map_zero])⟩
  exact {}

/-- **A Haar measure with a given invariant image**: let the orbit map `g ↦ g • x₀` be proper with a
measurable section. Then every nonzero invariant measure on `X` which is finite on compact sets is
the image under this map of a Haar measure on `G`. -/
theorem exists_isHaarMeasure_map_smul_const_eq
    (hp : IsProperMap fun g : G ↦ g • x₀) {s : X → G} (hs : Measurable s)
    (hsx : ∀ x, s x • x₀ = x) (ν : Measure X) [SMulInvariantMeasure G X ν]
    [IsFiniteMeasureOnCompacts ν] [NeZero ν] :
    ∃ μ : Measure G, μ.IsHaarMeasure ∧ μ.map (fun g ↦ g • x₀) = ν :=
  have : CompactSpace (stabilizer G x₀) :=
    isCompact_iff_compactSpace.1 (hp.isCompact_preimage isCompact_singleton)
  ⟨_, isHaarMeasure_map_prod_stabilizer hp hs hsx ν (haarMeasure ⊤),
    map_smul_const_map_prod_stabilizer hp.continuous.measurable hs hsx ν _⟩

/-- **A Haar measure is determined by its image under a proper orbit map.** -/
theorem eq_of_map_smul_const_eq (hp : IsProperMap fun g : G ↦ g • x₀) (μ μ' : Measure G)
    [μ.IsHaarMeasure] [μ'.IsHaarMeasure]
    (h : μ.map (fun g ↦ g • x₀) = μ'.map fun g ↦ g • x₀) : μ = μ' := by
  obtain ⟨C, hC, hCc, hC1⟩ : ∃ C : Set G, IsCompact C ∧ IsClosed C ∧ C ∈ 𝓝 1 :=
    let ⟨C, hC, hC1⟩ := exists_compact_mem_nhds (1 : G)
    ⟨closure C, hC.closure, isClosed_closure, Filter.mem_of_superset hC1 subset_closure⟩
  -- a compact neighbourhood of `1` which is the preimage of a compact set
  let A := (fun g : G ↦ g • x₀) ⁻¹' ((fun g : G ↦ g • x₀) '' C)
  have hpC := hC.image hp.continuous
  have hpCm : MeasurableSet ((fun g : G ↦ g • x₀) '' C) := (hp.isClosedMap _ hCc).measurableSet
  have hA : μ A = μ' A := by
    rw [← map_apply hp.continuous.measurable hpCm, h,
      map_apply hp.continuous.measurable hpCm]
  have hA0 : μ' A ≠ 0 :=
    (measure_pos_of_mem_nhds μ' (Filter.mem_of_superset hC1 (subset_preimage_image _ C))).ne'
  have hA1 : μ' A ≠ ∞ := (hp.isCompact_preimage hpC).measure_lt_top.ne
  have hμ := isMulLeftInvariant_eq_smul μ μ'
  have hc : ((haarScalarFactor μ μ' : NNReal) : ℝ≥0∞) = 1 := by
    rw [hμ, coe_nnreal_smul_apply] at hA
    exact (ENNReal.mul_eq_right hA0 hA1).1 hA
  rw [hμ, ENNReal.coe_eq_one.1 hc, one_smul]

/-- **Haar measures and invariant measures**: if the orbit map `g ↦ g • x₀` is proper with a
measurable section, every nonzero invariant measure on `X` which is finite on compact sets is the
image of exactly one Haar measure on `G`. -/
theorem existsUnique_isHaarMeasure_map_smul_const_eq
    (hp : IsProperMap fun g : G ↦ g • x₀) {s : X → G} (hs : Measurable s)
    (hsx : ∀ x, s x • x₀ = x) (ν : Measure X) [SMulInvariantMeasure G X ν]
    [IsFiniteMeasureOnCompacts ν] [NeZero ν] :
    ∃! μ : Measure G, μ.IsHaarMeasure ∧ μ.map (fun g ↦ g • x₀) = ν := by
  obtain ⟨μ, hμ, hμν⟩ := exists_isHaarMeasure_map_smul_const_eq hp hs hsx ν
  exact ⟨μ, ⟨hμ, hμν⟩, fun μ' ⟨_, hμ'ν⟩ ↦ eq_of_map_smul_const_eq hp μ' μ (hμ'ν.trans hμν.symm)⟩

end Measure

end MeasureTheory

namespace Subgroup

variable {Γ : Subgroup G} {μ : Measure G} {ν : Measure X} {x₀ : X} [MeasurableConstSMul G X]

/-- **Equality of covolumes**: let the orbit map `g ↦ g • x₀` carry the left invariant measure `μ`
to `ν`. A countable subgroup `Γ` of `G` with a fundamental domain in `X` has the same covolume for
its action on `G` by left multiplication as for its action on `X`. -/
theorem covolume_eq_covolume_of_measurePreserving_smul_const [Countable Γ] [MeasurableMul G]
    [μ.IsMulLeftInvariant] (hp : MeasurePreserving (fun g : G ↦ g • x₀) μ ν)
    (h : HasFundamentalDomain Γ X ν) : covolume Γ G μ = covolume Γ X ν := by
  have : SMulInvariantMeasure G X ν :=
    hp.map_eq ▸ smulInvariantMeasure_map μ _ (fun g h ↦ mul_smul g h x₀) hp.measurable
  obtain ⟨F, hF⟩ := h.ExistsIsFundamentalDomain
  rw [(hF.preimage_smul_const hp.quasiMeasurePreserving).covolume_eq_volume, hF.covolume_eq_volume,
    hp.measure_preimage hF.nullMeasurableSet]

/-- **Equality of covolumes, for right multiplication**: let the orbit map `g ↦ g • x₀` carry the
left invariant and inversion invariant measure `μ` to `ν`. A countable subgroup `Γ` of `G` with a
fundamental domain in `X` has the same covolume for its action on `G` by right multiplication as for
its action on `X`. -/
theorem covolume_op_eq_covolume_of_measurePreserving_smul_const [Countable Γ] [MeasurableMul G]
    [MeasurableInv G] [μ.IsMulLeftInvariant] [μ.IsInvInvariant]
    (hp : MeasurePreserving (fun g : G ↦ g • x₀) μ ν) (h : HasFundamentalDomain Γ X ν) :
    covolume Γ.op G μ = covolume Γ X ν := by
  obtain ⟨F, hF⟩ := h.ExistsIsFundamentalDomain
  rw [covolume_op_eq_covolume
    ((hF.preimage_smul_const hp.quasiMeasurePreserving).hasFundamentalDomain _),
    covolume_eq_covolume_of_measurePreserving_smul_const hp h]

/-- **Lattices and covolumes on a homogeneous space**: let the orbit map `g ↦ g • x₀` carry the
bi-invariant Haar measure `μ` on `G` to `ν`, and suppose that `Γ` has a fundamental domain in `X` if
it is discrete. Then `Γ` is a lattice exactly when it is discrete and its covolume on `X` is
finite. -/
theorem isLattice_iff_discreteTopology_and_covolume_lt_top_of_measurePreserving_smul_const
    [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (hp : MeasurePreserving (fun g : G ↦ g • x₀) μ ν)
    (h : DiscreteTopology Γ → HasFundamentalDomain Γ X ν) :
    Γ.IsLattice μ ↔ DiscreteTopology Γ ∧ covolume Γ X ν < ∞ := by
  rw [isLattice_iff_discreteTopology_and_covolume_lt_top]
  refine and_congr_right fun hΓ ↦ ?_
  have : Countable Γ := countable_of_Lindelof_of_discrete
  have : μ.IsInvInvariant := Measure.isInvInvariant_of_isMulRightInvariant μ
  rw [covolume_op_eq_covolume_of_measurePreserving_smul_const hp (h hΓ)]

end Subgroup
