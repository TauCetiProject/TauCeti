/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.OrbitLabel
import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic
public import TauCeti.Dynamics.Ergodic.Action.Leaf.Entropy
public import TauCeti.InformationTheory.ConditionalLabelEntropy.Monotonicity
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Coding

/-!
# Restricting an increasing partition to a smaller leaf group

For a closed subgroup, each restricted atom is the intersection of an
original atom and a subgroup orbit. On a free full leaf, compactness of
the original set of representatives gives the required compactness for
the smaller leaf. An orbit support restriction then preserves entropy.
-/

public section

open MeasureTheory MeasurableSpace Set MulAction
open scoped ENNReal Topology

namespace TauCeti

section Restrict

variable {X G H Y : Type*} [MeasurableSpace X] [CountablyGenerated X]
  [TopologicalSpace X] [T2Space X] [OpensMeasurableSpace X]
  [Group H] [TopologicalSpace H] [MulAction H X] {W : Subgroup H}
  [Group G] [TopologicalSpace G] [MulAction G X] {V : Subgroup G}
  [IsTopologicalGroup V] [MeasurableSpace V]
  [BorelSpace V] [SigmaCompactSpace V] [ContinuousSMul V X]
  [MeasurableSMul₂ V X] [MeasurableSpace Y] [StandardBorelSpace Y] {μ : Measure X}
  (ι : V →* W) (hi : Topology.IsClosedEmbedding ι)
  (ha : ∀ (v : V) (x : X), ι v • x = v • x)
  (m : Measure V) [m.IsHaarMeasure] [m.IsMulRightInvariant]
  (η : SubordinatePartition H μ W Y)

include m in
/-- Cut measurable atoms down to single orbits when the corresponding
group subsets are bounded and contain identity neighborhoods. -/
theorem exists_subordinate_leafOrbitLabel {a : X → Y} (ha : Measurable a)
    (hb : ∀ᵐ x ∂μ, ∃ K : Set V, IsCompact K ∧ leafSet V a x ⊆ K)
    (hopen : ∀ᵐ x ∂μ, leafSet V a x ∈ 𝓝 1) :
    ∃ ξ : SubordinatePartition G μ V (Y × (ℕ → ℝ≥0∞)),
      ∀ᵐ x ∂μ, ξ.label ⁻¹' {ξ.label x} = a ⁻¹' {a x} ∩ orbit V x := by
  have heq : ∀ᵐ x ∂μ, leafOrbitLabel m a ⁻¹' {leafOrbitLabel m a x} = a ⁻¹' {a x} ∩ orbit V x := by
    filter_upwards [hb, hopen] with x h hx
    obtain ⟨K, hk, hsub⟩ := h
    have ho : MeasurableSet (orbit V x) :=
      (isSigmaCompact_range (show Continuous (fun v : V ↦ v • x) from
        continuous_id.smul continuous_const)).measurableSet
    apply preimage_leafOrbitLabel_singleton m ho
    · rw [leafVolume_def]
      exact (m.measure_pos_of_mem_nhds hx).ne'
    · rw [leafVolume_def]
      exact ((measure_mono hsub).trans_lt hk.measure_lt_top).ne
  -- Enumerate the countable generating algebra to keep a fixed label space.
  let : Nonempty (MeasureTheory.ProbabilityMeasureCodeIndex X) :=
    ⟨⟨Set.univ, isSetAlgebra_generateSetAlgebra.univ_mem⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat (MeasureTheory.ProbabilityMeasureCodeIndex X)
  let c : Y × (MeasureTheory.ProbabilityMeasureCodeIndex X → ℝ≥0∞) → Y × (ℕ → ℝ≥0∞) :=
    fun z ↦ (z.1, z.2 ∘ e)
  have hc : Measurable c :=
    measurable_fst.prodMk (Measurable.of_eval fun n ↦
      (measurable_pi_apply (e n)).comp measurable_snd)
  have hi : Function.Injective c := by
    intro u v h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    apply Prod.ext
    · exact h₁
    funext i
    obtain ⟨n, rfl⟩ := he i
    exact congrFun h₂ n
  have heq' : ∀ᵐ x ∂μ,
      (c ∘ leafOrbitLabel m a) ⁻¹' {(c ∘ leafOrbitLabel m a) x} = a ⁻¹' {a x} ∩ orbit V x := by
    filter_upwards [heq] with x hx
    rw [← hx]
    ext y
    simp only [mem_preimage, mem_singleton_iff, Function.comp_apply, hi.eq_iff]
  refine ⟨⟨c ∘ leafOrbitLabel m a, hc.comp (measurable_leafOrbitLabel m ha), ?_⟩, heq'⟩
  filter_upwards [hb, hopen, heq'] with x h hx he
  obtain ⟨K, hk, hsub⟩ := h
  obtain ⟨U, hu, ho, h1⟩ := mem_nhds_iff.mp hx
  rw [isSubordinateAt_iff, he]
  refine ⟨⟨K, hk, ?_⟩, U, ho, h1, ?_⟩
  · rintro _ ⟨hy, v, rfl⟩
    exact ⟨v, hsub (mem_leafSet.mpr hy), rfl⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact ⟨(mem_leafSet (v := v)).mp (hu hv), v, rfl⟩

include hi ha m in
/-- A subordinate partition restricts to every closed subgroup on almost
surely free leaves. The new label space is standard Borel if `Y` is. -/
theorem exists_subordinate_inter_orbit
    (hf : ∀ᵐ x ∂μ, Function.Injective (fun w : W ↦ w • x)) :
    ∃ ξ : SubordinatePartition G μ V (Y × (ℕ → ℝ≥0∞)),
      ∀ᵐ x ∂μ, ξ.label ⁻¹' {ξ.label x} = η.label ⁻¹' {η.label x} ∩ orbit V x := by
  have hb : ∀ᵐ x ∂μ, ∃ K : Set V, IsCompact K ∧ leafSet V η.label x ⊆ K := by
    filter_upwards [η.ae_isSubordinateAt, hf] with x hx hinj
    obtain ⟨K, hk, hsub⟩ := (isSubordinateAt_iff.mp hx).1
    refine ⟨ι ⁻¹' K, hi.isCompact_preimage hk, ?_⟩
    intro v hv
    obtain ⟨w, hw, he⟩ := @hsub (v • x) (mem_leafSet.mp hv)
    have he' : w = ι v := hinj (he.trans (ha v x).symm)
    exact Set.mem_preimage.mpr (he' ▸ hw)
  have hopen : ∀ᵐ x ∂μ, leafSet V η.label x ∈ 𝓝 1 := by
    filter_upwards [η.ae_isSubordinateAt] with x hx
    obtain ⟨U, ho, h1, hu⟩ := (isSubordinateAt_iff.mp hx).2
    have hn : leafSet W η.label x ∈ 𝓝 1 :=
      Filter.mem_of_superset (ho.mem_nhds h1) fun w hw ↦ mem_leafSet.mpr (hu ⟨w, hw, rfl⟩)
    have h : ι ⁻¹' leafSet W η.label x ∈ 𝓝 1 :=
      hi.continuous.continuousAt.preimage_mem_nhds (by rw [map_one]; exact hn)
    refine Filter.mem_of_superset h fun v hv ↦ ?_
    simpa only [mem_preimage, mem_leafSet, ha] using hv
  exact exists_subordinate_leafOrbitLabel m η.measurable_label hb hopen

end Restrict

variable {X G H Y R : Type*} [MeasurableSpace X]
  [Group H] [TopologicalSpace H] [MulAction H X] {W : Subgroup H}
  [Group G] [TopologicalSpace G] [MulAction G X] {V : Subgroup G}
  [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace R] [StandardBorelSpace R]
  {μ : Measure X} (A : ExpandingAction μ V)
  {η : SubordinatePartition H μ W Y} {ξ : SubordinatePartition G μ V R}

/-- Intersecting each atom with the smaller orbit preserves refinement. -/
theorem increasing_inter_orbit (hη : η.Increasing A.T)
    (he : ∀ᵐ x ∂μ, ξ.label ⁻¹' {ξ.label x} = η.label ⁻¹' {η.label x} ∩ orbit V x) :
    ξ.Increasing A.T := by
  rw [SubordinatePartition.increasing_iff] at hη ⊢
  filter_upwards [hη, he, A.preserving.quasiMeasurePreserving.ae he] with x h hx ht
  rw [hx]
  intro y hy
  change A.T y ∈ ξ.label ⁻¹' {ξ.label (A.T x)} at hy
  rw [ht] at hy
  obtain ⟨hy, v, hv⟩ := hy
  refine ⟨h hy, A.D.symm v, A.T.injective ?_⟩
  rw [A.equivariant, A.D.apply_symm_apply]
  exact hv

variable [StandardBorelSpace X] [IsProbabilityMeasure μ]
  [Nonempty Y] [Nonempty R]

/-- When points of the support in a full orbit all lie on a single
smaller orbit, restriction preserves the conditional entropy. -/
theorem conditionalLabelEntropy_eq_of_support
    (he : ∀ᵐ x ∂μ, ξ.label ⁻¹' {ξ.label x} = η.label ⁻¹' {η.label x} ∩ orbit V x)
    {s : Set X} (hs : ∀ᵐ x ∂μ, x ∈ s)
    (h : ∀ x ∈ s, ∀ y ∈ s, y ∈ orbit W x → y ∈ orbit V x) :
    conditionalLabelEntropy μ (η.label ∘ A.T) η.label =
      conditionalLabelEntropy μ (ξ.label ∘ A.T) ξ.label := by
  let u := {x | x ∈ s ∧ ξ.label ⁻¹' {ξ.label x} = η.label ⁻¹' {η.label x} ∩ orbit V x ∧
    η.label ⁻¹' {η.label x} ⊆ orbit W x}
  have hu : ∀ᵐ x ∂μ, x ∈ u := hs.and (he.and η.ae_atom_subset_orbit)
  have heq : ∀ x ∈ u, ∀ y ∈ u, η.label y = η.label x ↔ ξ.label y = ξ.label x := by
    intro x hx y hy
    change y ∈ η.label ⁻¹' {η.label x} ↔ y ∈ ξ.label ⁻¹' {ξ.label x}
    rw [hx.2.1]
    exact ⟨fun hm ↦ ⟨hm, h x hx.1 y hy.1 (hx.2.2 hm)⟩, And.left⟩
  exact conditionalLabelEntropy_congr_of_atoms (s := u ∩ A.T ⁻¹' u) η.measurable_label
    (η.measurable_label.comp A.T.measurable) ξ.measurable_label
    (ξ.measurable_label.comp A.T.measurable) (hu.and (A.preserving.quasiMeasurePreserving.ae hu))
    (fun x hx y hy ↦ heq x hx.1 y hy.1)
    (fun x hx y hy ↦ heq (A.T x) hx.2 (A.T y) hy.2)

/-- On a restricted atom the translated labels have the same fibers.
The conditioning partition is finer, so its conditional entropy is smaller. -/
theorem conditionalLabelEntropy_le_inter_orbit
    (he : ∀ᵐ x ∂μ, ξ.label ⁻¹' {ξ.label x} = η.label ⁻¹' {η.label x} ∩ orbit V x) :
    conditionalLabelEntropy μ (ξ.label ∘ A.T) ξ.label ≤
      conditionalLabelEntropy μ (η.label ∘ A.T) η.label := by
  let := nonempty_of_isProbabilityMeasure μ
  have h : conditionalLabelEntropy μ (ξ.label ∘ A.T) ξ.label =
      conditionalLabelEntropy μ (η.label ∘ A.T) ξ.label := by
    rw [conditionalLabelEntropy_eq_lintegral_mass ξ.measurable_label
      (ξ.measurable_label.comp A.T.measurable),
      conditionalLabelEntropy_eq_lintegral_mass ξ.measurable_label
        (η.measurable_label.comp A.T.measurable)]
    apply lintegral_congr_ae
    filter_upwards [he, A.preserving.quasiMeasurePreserving.ae he,
      ae_ae_conditionalMeasure_eq ξ.measurable_label μ] with x hx htx hm
    apply congrArg atomInformation
    rw [conditionalMass_def, conditionalMass_def]
    apply measure_congr
    filter_upwards [hm] with y hy
    change A.T y ∈ ξ.label ⁻¹' {ξ.label (A.T x)} ↔ A.T y ∈ η.label ⁻¹' {η.label (A.T x)}
    rw [htx, mem_inter_iff]
    change y ∈ ξ.label ⁻¹' {ξ.label x} at hy
    rw [hx] at hy
    obtain ⟨-, v, rfl⟩ := hy
    exact and_iff_left_of_imp fun _ ↦ ⟨A.D v, (A.equivariant v x).symm⟩
  rw [h]
  apply conditionalLabelEntropy_anti_of_ae ξ.measurable_label
    (η.measurable_label.comp A.T.measurable) η.measurable_label
  filter_upwards [he, ae_ae_conditionalMeasure_eq ξ.measurable_label μ] with x hx hm
  filter_upwards [hm] with y hy
  change y ∈ ξ.label ⁻¹' {ξ.label x} at hy
  rw [hx] at hy
  exact hy.1

end TauCeti
