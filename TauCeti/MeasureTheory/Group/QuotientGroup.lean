/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
public import Mathlib.MeasureTheory.Group.Measure
public import TauCeti.GroupTheory.QuotientGroup.LiftPeriodic
import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic
import TauCeti.MeasureTheory.Function.Gluing
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Quotient
import TauCeti.MeasureTheory.Group.Measure
import TauCeti.MeasureTheory.Group.Subgroup
import TauCeti.Topology.Covering.Quotient

/-!
# Push-forward measures on a quotient group

Let `N` be a normal subgroup of a group `G` and give `G ⧸ N` the quotient σ-algebra. The
projection `G → G ⧸ N` is a group homomorphism, so it carries left invariant and right invariant
measures on `G` to measures on `G ⧸ N` with the same invariance. This gives the invariance of the
Haar measure of a quotient such as `PSL(2, ℝ) = SL(2, ℝ) ⧸ {±1}`. For any subgroup `s`, the
function on `G ⧸ s` induced by a measurable function invariant under `s` is measurable, and it is
strongly measurable when the function is.

## Main results

* `QuotientGroup.instMeasurableMul`, `QuotientGroup.instMeasurableInv`: multiplication by a
  constant on either side and inversion are measurable on `G ⧸ N`.
* `QuotientGroup.exists_measurableSpace_borelSpace_measurableMul`: for a topological group `G` there
  is a σ-algebra on `G` with measurable translations whose quotient is the Borel σ-algebra of
  `G ⧸ N`.
* `QuotientGroup.isMulLeftInvariant_map_mk`, `QuotientGroup.isMulRightInvariant_map_mk`: the
  push-forward of an invariant measure is invariant.
* `QuotientGroup.measurable_liftPeriodic`, `QuotientGroup.stronglyMeasurable_liftPeriodic`: the
  function induced on `G ⧸ s` by a (strongly) measurable function invariant under right
  multiplication by `s` is (strongly) measurable.
* `QuotientGroup.aestronglyMeasurable_of_comp_mk`: for a countable discrete subgroup `s` of a
  Lindelöf Borel topological group `G`, a.e.-strong measurability descends from
  `g ∘ QuotientGroup.mk` to `g` for any pushforward measure `σ.map QuotientGroup.mk`.
* `QuotientGroup.relIndex_mul_measure_image_mk`: the volumes of the images of two subgroups
  `U ≤ V` in `G ⧸ N` are in the ratio given by the index of `U N ∩ V` in `V`.
-/

public section

open MeasureTheory Measure Set

variable {G : Type*} [Group G] [MeasurableSpace G]

namespace QuotientGroup

/-- On the quotient of a group by a normal subgroup, with the quotient σ-algebra, multiplication
by a constant on either side is measurable: it lifts to multiplication by a constant on `G`. -/
@[to_additive /-- On the quotient of an additive group by a normal subgroup, with the quotient
σ-algebra, addition of a constant on either side is measurable. -/]
instance instMeasurableMul [MeasurableMul G] (N : Subgroup G) [N.Normal] :
    MeasurableMul (G ⧸ N) where
  measurable_const_mul c := by
    obtain ⟨g, rfl⟩ := mk_surjective c
    refine measurable_from_quotient.mpr ?_
    simpa only [Function.comp_def, mk_mul] using
      (measurable_coe (S := N)).comp (measurable_const_mul g)
  measurable_mul_const c := by
    obtain ⟨g, rfl⟩ := mk_surjective c
    refine measurable_from_quotient.mpr ?_
    simpa only [Function.comp_def, mk_mul] using
      (measurable_coe (S := N)).comp (measurable_mul_const g)

/-- On the quotient of a group by a normal subgroup, with the quotient σ-algebra, inversion is
measurable: it lifts to inversion on `G`. -/
@[to_additive /-- On the quotient of an additive group by a normal subgroup, with the quotient
σ-algebra, negation is measurable. -/]
instance instMeasurableInv [MeasurableInv G] (N : Subgroup G) [N.Normal] :
    MeasurableInv (G ⧸ N) where
  measurable_inv := by
    refine measurable_from_quotient.mpr ?_
    simpa only [Function.comp_def, mk_inv] using
      (measurable_coe (S := N)).comp (measurable_inv (G := G))

omit [MeasurableSpace G] in
/-- **The Borel σ-algebra of `G ⧸ N` is the quotient of a σ-algebra on `G` with measurable
translations**, namely of its own pullback. The quotient of the Borel σ-algebra of `G` can be
larger than the Borel σ-algebra of `G ⧸ N`, for instance for `ℚ` in `ℝ`. -/
@[to_additive /-- **The Borel σ-algebra of `G ⧸ N` is the quotient of a σ-algebra on `G` with
measurable translations**, namely of its own pullback. The quotient of the Borel σ-algebra of `G`
can be larger than the Borel σ-algebra of `G ⧸ N`, for instance for `ℚ` in `ℝ`. -/]
theorem exists_measurableSpace_borelSpace_measurableMul [TopologicalSpace G] (N : Subgroup G)
    [N.Normal] [SeparatelyContinuousMul (G ⧸ N)] :
    ∃ _ : MeasurableSpace G, BorelSpace (G ⧸ N) ∧ MeasurableMul G := by
  let _ : MeasurableSpace G := (borel (G ⧸ N)).comap mk
  have hB : BorelSpace (G ⧸ N) := ⟨by
    ext s
    rw [measurableSet_quotient]
    exact ⟨fun ⟨t, ht, hts⟩ ↦ by rwa [← mk_surjective.preimage_injective hts],
      fun hs ↦ ⟨s, hs, rfl⟩⟩⟩
  have hG {f : G → G} (hf : Measurable fun g ↦ (f g : G ⧸ N)) : Measurable f := by
    rintro _ ⟨t, ht, rfl⟩
    exact hf (by rwa [BorelSpace.measurable_eq (X := G ⧸ N)])
  exact ⟨_, hB, ⟨fun g ↦ hG ((measurable_const_mul (g : G ⧸ N)).comp measurable_coe),
    fun g ↦ hG ((measurable_mul_const (g : G ⧸ N)).comp measurable_coe)⟩⟩

/-- The function on `G ⧸ s` induced by a measurable function invariant under right multiplication
by `s` is measurable. -/
@[to_additive /-- The function on `G ⧸ s` induced by a measurable `s`-periodic function is
measurable. -/]
theorem measurable_liftPeriodic {α : Type*} [MeasurableSpace α] (s : Subgroup G) {g : G → α}
    (hg : ∀ a, ∀ v ∈ s, g (a * v) = g a) (hm : Measurable g) :
    Measurable (liftPeriodic s g hg) :=
  measurable_from_quotient.2 <| by rwa [liftPeriodic_comp_mk]

/-- The function on `G ⧸ s` induced by a strongly measurable function invariant under right
multiplication by `s` is strongly measurable. -/
@[to_additive /-- The function on `G ⧸ s` induced by a strongly measurable `s`-periodic function
is strongly measurable. -/]
theorem stronglyMeasurable_liftPeriodic {F : Type*} [TopologicalSpace F]
    [TopologicalSpace.PseudoMetrizableSpace F]
    (s : Subgroup G) {g : G → F} (hg : ∀ a, ∀ v ∈ s, g (a * v) = g a)
    (hm : StronglyMeasurable g) : StronglyMeasurable (liftPeriodic s g hg) :=
  stronglyMeasurable_from_quotient.2 <| by rwa [liftPeriodic_comp_mk]

/-- **Descent of a.e.-strong measurability along `QuotientGroup.mk`.** For a countable discrete
subgroup `s` of a Lindelöf Borel topological group `G`, if `g ∘ QuotientGroup.mk` is
a.e.-strongly measurable for a measure `σ` on `G`, then `g` is a.e.-strongly measurable for the
pushforward measure `σ.map QuotientGroup.mk` (with the Borel σ-algebra on `G ⧸ s`). -/
@[to_additive /-- **Descent of a.e.-strong measurability along `QuotientAddGroup.mk`.** For a
countable discrete additive subgroup `s` of a Lindelöf Borel topological additive group `G`, if
`g ∘ QuotientAddGroup.mk` is a.e.-strongly measurable for a measure `σ` on `G`, then `g` is
a.e.-strongly measurable for the pushforward measure `σ.map QuotientAddGroup.mk` (with the Borel
σ-algebra on `G ⧸ s`). -/]
theorem aestronglyMeasurable_of_comp_mk [TopologicalSpace G] [IsTopologicalGroup G]
    [LindelofSpace G] [BorelSpace G] (s : Subgroup G) [DiscreteTopology s] [Countable s]
    [MeasurableSpace (G ⧸ s)] [BorelSpace (G ⧸ s)]
    {E : Type*} [TopologicalSpace E] {σ : Measure G} {g : G ⧸ s → E}
    (hg : AEStronglyMeasurable (g ∘ (mk : G → G ⧸ s)) σ) :
    AEStronglyMeasurable g (σ.map (mk : G → G ⧸ s)) := by
  set π : G → G ⧸ s := mk
  have hπ_meas : Measurable π := continuous_mk.measurable
  obtain ⟨sec, hsec_meas, hsec_ri⟩ :=
    s.isLocalHomeomorph_quotientMk.exists_measurable_rightInverse mk_surjective
  obtain ⟨h, hh_meas, hh_ae⟩ := hg
  obtain ⟨S, hSN, hS_meas, hS_null⟩ := exists_measurable_superset_of_null (ae_iff.mp hh_ae)
  -- Shift the measurable section `sec` by a measurably chosen `γ ∈ s` so the representative avoids
  -- the null set `S` where `g ∘ mk ≠ h`; this works off the `s`-saturated null set `S₀`, whose
  -- preimage under `sec` is `σ.map mk`-null.
  set S₀ : Set G := ⋂ γ : s, (fun x : G ↦ x * (γ : G)) ⁻¹' S
  have hS₀_meas : MeasurableSet S₀ :=
    MeasurableSet.iInter fun γ ↦ hS_meas.preimage (measurable_mul_const (γ : G))
  have hS₀_inv (γ : s) (x : G) : x * (γ : G) ∈ S₀ ↔ x ∈ S₀ := by
    simp only [S₀, mem_iInter, mem_preimage]
    exact ⟨fun hx δ ↦ by simpa [mul_assoc] using hx (γ⁻¹ * δ),
      fun hx δ ↦ by simpa [mul_assoc] using hx (γ * δ)⟩
  obtain ⟨f, hf_meas, hf⟩ := TauCeti.exists_measurable_eq_of_mem_iUnion (ι := s)
    (S := fun γ ↦ (fun x : G ↦ x * (γ : G)) ⁻¹' Sᶜ) (f := fun γ x ↦ x * (γ : G))
    (fun γ ↦ (hS_meas.preimage (measurable_mul_const (γ : G))).compl)
    (fun γ ↦ measurable_mul_const (γ : G))
  refine ⟨h ∘ f ∘ sec, hh_meas.comp_measurable (hf_meas.comp hsec_meas), ?_⟩
  have hpre : π ⁻¹' (sec ⁻¹' S₀) ⊆ S₀ := fun x hx ↦ by
    have hmem : x⁻¹ * sec (π x) ∈ s := QuotientGroup.eq.mp (hsec_ri (π x)).symm
    have hmul : x * (⟨x⁻¹ * sec (π x), hmem⟩ : s) = sec (π x) := by simp
    exact (hS₀_inv ⟨x⁻¹ * sec (π x), hmem⟩ x).mp (by simpa [hmul] using hx)
  have hnull : (σ.map π) (sec ⁻¹' S₀) = 0 := by
    rw [Measure.map_apply hπ_meas (hsec_meas hS₀_meas)]
    exact measure_mono_null hpre
      (measure_mono_null (iInter_subset_of_subset 1 (by simp)) hS_null)
  filter_upwards [compl_mem_ae_iff.mpr hnull] with q hq
  have hmemU : sec q ∈ ⋃ γ : s, (fun x : G ↦ x * (γ : G)) ⁻¹' Sᶜ := by
    simpa [S₀, mem_iInter, mem_iUnion] using hq
  obtain ⟨γ, hγS, hfq⟩ := hf (sec q) hmemU
  have hfg : g (π (f (sec q))) = h (f (sec q)) :=
    by_contra fun hne ↦ hγS (by simpa [hfq] using hSN hne)
  have hπf : π (f (sec q)) = q :=
    (QuotientGroup.eq.mpr (by simp [hfq, mul_assoc])).trans (hsec_ri q)
  simpa [Function.comp_apply, hπf] using hfg

variable (N : Subgroup G) [N.Normal] (μ : Measure G)

/-- The push-forward to `G ⧸ N` of a left invariant measure is left invariant. -/
@[to_additive /-- The push-forward to `G ⧸ N` of an additive left invariant measure is additive
left invariant. -/]
theorem isMulLeftInvariant_map_mk [MeasurableMul G] [μ.IsMulLeftInvariant] :
    (μ.map (mk : G → G ⧸ N)).IsMulLeftInvariant :=
  isMulLeftInvariant_map (mk' N).toMulHom measurable_coe mk_surjective

/-- The push-forward to `G ⧸ N` of a right invariant measure is right invariant. -/
@[to_additive /-- The push-forward to `G ⧸ N` of an additive right invariant measure is additive
right invariant. -/]
theorem isMulRightInvariant_map_mk [MeasurableMul G] [μ.IsMulRightInvariant] :
    (μ.map (mk : G → G ⧸ N)).IsMulRightInvariant :=
  isMulRightInvariant_map (mk' N).toMulHom measurable_coe mk_surjective

omit [MeasurableSpace G] in
/-- **Volumes of images in a quotient group.** For subgroups `U ≤ V` of `G` and a normal subgroup
`N` with `U N ∩ V` of finite index in `V`, the volumes of the images of `U` and `V` in `G ⧸ N`
satisfy `[V : U N ∩ V] · μ(U N / N) = μ(V N / N)`. -/
@[to_additive relIndex_mul_measure_image_mk
/-- For additive subgroups `U ≤ V` of `G` and a normal additive subgroup `N` with `(U + N) ∩ V` of
finite index in `V`, the volumes of the images of `U` and `V` in `G ⧸ N` satisfy
`[V : (U + N) ∩ V] · μ((U + N) / N) = μ((V + N) / N)`. -/]
theorem relIndex_mul_measure_image_mk {N U V : Subgroup G} [N.Normal] [MeasurableSpace (G ⧸ N)]
    [MeasurableMul (G ⧸ N)] [(U ⊔ N).IsFiniteRelIndex V] (hUV : U ≤ V)
    (hU : MeasurableSet ((↑) '' (U : Set G) : Set (G ⧸ N)))
    (μ : Measure (G ⧸ N)) [μ.IsMulLeftInvariant] :
    (U ⊔ N).relIndex V * μ ((↑) '' (U : Set G)) = μ ((↑) '' (V : Set G)) := by
  have h : (U.map (mk' N)).relIndex (V.map (mk' N)) = (U ⊔ N).relIndex V := by
    rw [← Subgroup.relIndex_comap, Subgroup.comap_map_eq, ker_mk']
  have : (U.map (mk' N)).IsFiniteRelIndex (V.map (mk' N)) :=
    ⟨h.symm ▸ Subgroup.relIndex_ne_zero⟩
  have e (W : Subgroup G) : (↑) '' (W : Set G) = (W.map (mk' N) : Set (G ⧸ N)) := by
    rw [Subgroup.coe_map, coe_mk']
  rw [e] at hU ⊢
  rw [e, ← h]
  have : ((U.map (mk' N)).subgroupOf (V.map (mk' N))).FiniteIndex := ⟨Subgroup.relIndex_ne_zero⟩
  have hV := Subgroup.measurableSet_of_countable_quotient (Subgroup.map_mono hUV) hU
  exact Subgroup.relIndex_mul_measure_of_le (Subgroup.map_mono hUV) hV hU μ

end QuotientGroup
