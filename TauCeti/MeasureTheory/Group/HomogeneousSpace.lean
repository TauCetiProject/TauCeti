/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Topology.Maps.Proper.Basic
public import TauCeti.MeasureTheory.Group.Lattice
import TauCeti.MeasureTheory.Measure.Haar.Unimodular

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
`G` by left multiplication, of the same measure. So the covolumes of `Γ` for its actions on `G` and
on `X` are equal, and a discrete subgroup of a unimodular group `G` is a lattice exactly when it has
finite covolume on `X`.

## Main results

* `MeasureTheory.Measure.exists_isHaarMeasure_map_smul_const_eq`: existence of a Haar measure with a
  given invariant image.
* `MeasureTheory.Measure.eq_of_map_smul_const_eq`: uniqueness of this Haar measure.
* `MeasureTheory.IsFundamentalDomain.preimage_smul_const`: preimages of fundamental domains under
  the orbit map.
* `Subgroup.covolume_eq_covolume_of_measurePreserving_smul_const`,
  `Subgroup.covolume_op_eq_covolume_of_measurePreserving_smul_const`: equality of the covolumes.
* `Subgroup.isLattice_iff_covolume_lt_top_of_measurePreserving_smul_const`: the criterion for
  lattices.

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

variable [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [BorelSpace G] [TopologicalSpace X] [BorelSpace X]
  {x₀ : X}

omit [MeasurableSpace G] [MeasurableSpace X] [LocallyCompactSpace G] [SecondCountableTopology G]
  [BorelSpace G] [BorelSpace X] in
/-- If an orbit map is a quotient map, the group acts by continuous maps. -/
private theorem continuousConstSMul_of_isQuotientMap_smul_const
    (hp : IsQuotientMap fun g : G ↦ g • x₀) : ContinuousConstSMul G X :=
  ⟨fun g ↦ hp.continuous_iff.2 <| (hp.continuous.comp (continuous_const_mul g)).congr fun h ↦
    mul_smul g h x₀⟩

/-- **A Haar measure with a given invariant image**: let the orbit map `g ↦ g • x₀` be proper with a
measurable section. Then every nonzero invariant measure on `X` which is finite on compact sets is
its image of a Haar measure on `G`. -/
theorem exists_isHaarMeasure_map_smul_const_eq
    (hp : IsProperMap fun g : G ↦ g • x₀) {s : X → G} (hs : Measurable s)
    (hsx : ∀ x, s x • x₀ = x) (ν : Measure X) [SMulInvariantMeasure G X ν]
    [IsFiniteMeasureOnCompacts ν] [NeZero ν] :
    ∃ μ : Measure G, μ.IsHaarMeasure ∧ μ.map (fun g ↦ g • x₀) = ν := by
  -- the orbit map is a quotient map, so `X` inherits its properties from `G`
  have hsurj : Function.Surjective fun g : G ↦ g • x₀ := fun x ↦ ⟨s x, hsx x⟩
  have : ContinuousConstSMul G X := continuousConstSMul_of_isQuotientMap_smul_const <|
    hp.isClosedMap.isQuotientMap hp.continuous hsurj
  have : SigmaCompactSpace X := isSigmaCompact_univ_iff.1 <| by
    simpa [hsurj.range_eq] using isSigmaCompact_range hp.continuous
  -- the normalized Haar measure `κ` of the compact stabilizer
  let K := stabilizer G x₀
  have hK : IsCompact (K : Set G) := hp.isCompact_preimage isCompact_singleton
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have : SecondCountableTopology K :=
    TopologicalSpace.Subtype.secondCountableTopology (K : Set G)
  let κ : Measure K := haarMeasure ⊤
  have hκ : κ univ = 1 := by
    simpa using haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts K))
  have : IsProbabilityMeasure κ := ⟨hκ⟩
  let m : X × K → G := fun y ↦ s y.1 * y.2
  have hm : Measurable m := (hs.comp measurable_fst).mul (measurable_subtypeVal.comp measurable_snd)
  have hmp (y : X × K) : m y • x₀ = y.1 := by
    rw [mul_smul, mem_stabilizer_iff.1 y.2.property, hsx]
  let μ : Measure G := (ν.prod κ).map m
  have hμp : μ.map (fun g ↦ g • x₀) = ν := by
    rw [map_map hp.continuous.measurable hm,
      show (fun g : G ↦ g • x₀) ∘ m = Prod.fst from funext hmp, map_fst_prod, hκ, one_smul]
  -- left translation by `g` is `(x, k) ↦ (g • x, c x * k)` in the coordinates `m`
  have hinv : μ.IsMulLeftInvariant := by
    refine ⟨fun g ↦ ?_⟩
    have hcK (x : X) : (s (g • x))⁻¹ * (g * s x) ∈ K := by
      rw [mem_stabilizer_iff, mul_smul, mul_smul, hsx, inv_smul_eq_iff, hsx]
    let c : X → K := fun x ↦ ⟨(s (g • x))⁻¹ * (g * s x), hcK x⟩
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
  have hfin : IsFiniteMeasureOnCompacts μ := ⟨fun C hC ↦ by
    have hpC := hC.closure.image hp.continuous
    refine (measure_mono (subset_closure.trans
      (subset_preimage_image (fun g : G ↦ g • x₀) (closure C)))).trans_lt ?_
    rw [← map_apply hp.continuous.measurable (hp.isClosedMap _ isClosed_closure).measurableSet, hμp]
    exact hpC.measure_lt_top⟩
  have : NeZero μ := ⟨fun h ↦ NeZero.ne ν (by rw [← hμp, h, Measure.map_zero])⟩
  exact ⟨μ, {}, hμp⟩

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
theorem isLattice_iff_covolume_lt_top_of_measurePreserving_smul_const [TopologicalSpace G]
    [IsTopologicalGroup G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (hp : MeasurePreserving (fun g : G ↦ g • x₀) μ ν)
    (h : DiscreteTopology Γ → HasFundamentalDomain Γ X ν) :
    Γ.IsLattice μ ↔ DiscreteTopology Γ ∧ covolume Γ X ν < ∞ := by
  rw [isLattice_iff_discreteTopology_and_covolume_lt_top]
  refine and_congr_right fun hΓ ↦ ?_
  have : Countable Γ := countable_of_Lindelof_of_discrete
  have : μ.IsInvInvariant := Measure.isInvInvariant_of_isMulRightInvariant μ
  rw [covolume_op_eq_covolume_of_measurePreserving_smul_const hp (h hΓ)]

end Subgroup
