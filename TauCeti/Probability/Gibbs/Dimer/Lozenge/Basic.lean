/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tiling.Lozenge.HexGraph
public import TauCeti.Combinatorics.Tiling.Lozenge.Tiling
public import TauCeti.Probability.Gibbs.Dimer.Invariant
import TauCeti.Algebra.Group.TypeTags.Countable
import TauCeti.Dynamics.Ergodic.Action.Map
import TauCeti.MeasureTheory.Group.Arithmetic
import TauCeti.MeasureTheory.Group.TypeTags
import TauCeti.Probability.Process.Tail.ProperAction

/-!
# Lozenge Gibbs measures

A lozenge configuration is a function `ω : TriEdge → Bool`, read as the set of edges of the
triangular lattice where it is `true`; it is a plane tiling when that set meets every face in
exactly one edge. Through the bijection `TriEdge.equivHexGraphEdgeSet` between the edges of the
lattice and the edges of the dual hexagonal graph `hexGraph`, configurations on `TriEdge` are
configurations on `hexGraph.edgeSet` (`TauCeti.lozengeConfigEquiv`), and plane tilings are dimer
configurations of `hexGraph` (`TauCeti.isTiling_univ_iff_isDimerConfiguration`). The bijection
`lozengeConfigEquiv` pulls the cylinders on the images of finite sets of edges back to cylinders
(`TauCeti.preimage_lozengeConfigEquiv_setOf_forall_mem_map`).

`TauCeti.IsLozengeGibbs μ` is the cylinder form of the dimer Gibbs property for unit weights: `μ`
is a probability measure, the configurations that are not plane tilings are `μ`-null, and for
plane tilings `ω`, `ω'` agreeing off a finite set `F` of edges, and every finite `E` containing
every edge of every face that contains an edge of `F`, the cylinders of `ω` and `ω'` on `E` have
equal mass. It is `IsDimerGibbs hexGraph 1` read along `lozengeConfigEquiv`
(`TauCeti.isLozengeGibbs_iff_isDimerGibbs`), and the lozenge Gibbs measures form a convex set
(`TauCeti.convex_setOf_isLozengeGibbs`).

The translation-invariant lozenge Gibbs measures `TauCeti.lozengeGibbsInvariant` form a convex set
(`TauCeti.convex_lozengeGibbsInvariant`) and a face of the translation-invariant probability
measures (`TauCeti.isExtreme_lozengeGibbsInvariant`), and an
invariant lozenge Gibbs measure is extreme among them if and only if it is ergodic under the
translations (`TauCeti.mem_extremePoints_lozengeGibbsInvariant_iff_ergodicVAdd`). Both are
transported from the dimer statements `SimpleGraph.isExtreme_dimerGibbsInvariant` and
`ErgodicSMul.iff_mem_extremePoints` for `hexGraph`, unit weights and `Multiplicative (ℤ × ℤ)`
acting by the translations `hexGraphTranslation`; `lozengeConfigEquiv` intertwines the
translations of configurations (`TauCeti.lozengeConfigEquiv_vadd`), so a push-forward along it is
invariant exactly when the measure is (`TauCeti.smulInvariantMeasure_map_lozengeConfigEquiv_iff`)
and it pushes invariant probability measures forward to invariant probability measures
(`TauCeti.map_lozengeConfigEquiv_mem_invariantMeasuresOfMeasureUnivEq`).

## References

* V. Gorin, *Lectures on random lozenge tilings*, Cambridge Stud. Adv. Math. 193 (2021),
  Definitions 13.4-13.6 and Lemma 13.7.
* S. Sheffield, *Random surfaces*, Astérisque 304 (2005), Lemma 3.2.2.
-/

public section

noncomputable section

open MeasureTheory Set SimpleGraph TauCeti.MeasureTheory
open scoped ENNReal

namespace TauCeti

/-! ### Configurations on the lattice and on `hexGraph` -/

/-- Configurations on the edges of the triangular lattice are configurations on the edges of
`hexGraph`, through the bijection `TriEdge.equivHexGraphEdgeSet`. -/
def lozengeConfigEquiv : (TriEdge → Bool) ≃ᵐ (hexGraph.edgeSet → Bool) :=
  MeasurableEquiv.arrowCongr' TriEdge.equivHexGraphEdgeSet (MeasurableEquiv.refl Bool)

@[simp] theorem lozengeConfigEquiv_apply (ω : TriEdge → Bool) (e : TriEdge) :
    lozengeConfigEquiv ω (TriEdge.equivHexGraphEdgeSet e) = ω e := by
  simp [lozengeConfigEquiv, MeasurableEquiv.arrowCongr', ← MeasurableEquiv.coe_toEquiv]

/-- `lozengeConfigEquiv ω` at an arbitrary edge of `hexGraph`; `lozengeConfigEquiv_apply` is the
simp normal form at edges written as `TriEdge.equivHexGraphEdgeSet e`. -/
theorem lozengeConfigEquiv_apply' (ω : TriEdge → Bool) (s : hexGraph.edgeSet) :
    lozengeConfigEquiv ω s = ω (TriEdge.equivHexGraphEdgeSet.symm s) := by
  rw [← lozengeConfigEquiv_apply ω, Equiv.apply_symm_apply]

@[simp] theorem lozengeConfigEquiv_symm_apply (ω : hexGraph.edgeSet → Bool) (e : TriEdge) :
    lozengeConfigEquiv.symm ω e = ω (TriEdge.equivHexGraphEdgeSet e) := by
  obtain ⟨ω, rfl⟩ := lozengeConfigEquiv.surjective ω
  simp

/-- `lozengeConfigEquiv` pulls the cylinder of `lozengeConfigEquiv ω` on the image of a set `E` of
edges back to the cylinder of `ω` on `E`. -/
theorem preimage_lozengeConfigEquiv_setOf_forall_mem_map (E : Finset TriEdge)
    (ω : TriEdge → Bool) :
    lozengeConfigEquiv ⁻¹'
        {η | ∀ s ∈ E.map TriEdge.equivHexGraphEdgeSet.toEmbedding, η s = lozengeConfigEquiv ω s} =
      {η | ∀ e ∈ E, η e = ω e} := by
  ext η
  simp only [mem_preimage, mem_ofPred_eq]
  rw [← TriEdge.equivHexGraphEdgeSet.forall_congr_right]
  simp

/-- **Plane tilings are dimer configurations of `hexGraph`.** -/
theorem isTiling_univ_iff_isDimerConfiguration {ω : TriEdge → Bool} :
    IsTiling univ {e | ω e = true} ↔ hexGraph.IsDimerConfiguration (lozengeConfigEquiv ω) := by
  rw [isTiling_univ_iff, isDimerConfiguration_iff]
  refine forall_congr' fun f => TriEdge.equivHexGraphEdgeSet.existsUnique_congr fun e => ?_
  simp

/-! ### Lozenge Gibbs measures -/

/-- **Lozenge Gibbs measures**, in cylinder form: `μ` is a probability measure, the configurations
that are not plane tilings are `μ`-null, and for plane tilings `ω`, `ω'` agreeing off a finite set
`F` of edges and every finite `E` containing every edge of every face that contains an edge of
`F`, the cylinders of `ω` and `ω'` on `E` have equal mass. -/
def IsLozengeGibbs (μ : Measure (TriEdge → Bool)) : Prop :=
  IsProbabilityMeasure μ ∧ μ {ω | ¬ IsTiling univ {e | ω e = true}} = 0 ∧
    ∀ (F E : Finset TriEdge) (ω ω' : TriEdge → Bool),
      IsTiling univ {e | ω e = true} → IsTiling univ {e | ω' e = true} →
      (∀ e ∉ F, ω e = ω' e) →
      (∀ e ∈ F, ∀ (f : TriFace) (e' : TriEdge), e ∈ f.edges → e' ∈ f.edges → e' ∈ E) →
      μ {η | ∀ e ∈ E, η e = ω e} = μ {η | ∀ e ∈ E, η e = ω' e}

theorem isLozengeGibbs_iff {μ : Measure (TriEdge → Bool)} :
    IsLozengeGibbs μ ↔
      IsProbabilityMeasure μ ∧ μ {ω | ¬ IsTiling univ {e | ω e = true}} = 0 ∧
        ∀ (F E : Finset TriEdge) (ω ω' : TriEdge → Bool),
          IsTiling univ {e | ω e = true} → IsTiling univ {e | ω' e = true} →
          (∀ e ∉ F, ω e = ω' e) →
          (∀ e ∈ F, ∀ (f : TriFace) (e' : TriEdge), e ∈ f.edges → e' ∈ f.edges → e' ∈ E) →
          μ {η | ∀ e ∈ E, η e = ω e} = μ {η | ∀ e ∈ E, η e = ω' e} :=
  Iff.rfl

theorem IsLozengeGibbs.isProbabilityMeasure {μ : Measure (TriEdge → Bool)}
    (h : IsLozengeGibbs μ) : IsProbabilityMeasure μ :=
  h.1

theorem IsLozengeGibbs.measure_setOf_not_isTiling {μ : Measure (TriEdge → Bool)}
    (h : IsLozengeGibbs μ) : μ {ω | ¬ IsTiling univ {e | ω e = true}} = 0 :=
  h.2.1

/-- A lozenge Gibbs measure is carried by plane tilings. -/
theorem IsLozengeGibbs.ae_isTiling {μ : Measure (TriEdge → Bool)} (h : IsLozengeGibbs μ) :
    ∀ᵐ ω ∂μ, IsTiling univ {e | ω e = true} :=
  ae_iff.2 h.measure_setOf_not_isTiling

/-- The cylinder identity `μ[ω]_E = μ[ω']_E` of a lozenge Gibbs measure. -/
theorem IsLozengeGibbs.cylinder {μ : Measure (TriEdge → Bool)} (h : IsLozengeGibbs μ)
    {F E : Finset TriEdge} {ω ω' : TriEdge → Bool}
    (hω : IsTiling univ {e | ω e = true}) (hω' : IsTiling univ {e | ω' e = true})
    (hF : ∀ e ∉ F, ω e = ω' e)
    (hE : ∀ e ∈ F, ∀ (f : TriFace) (e' : TriEdge), e ∈ f.edges → e' ∈ f.edges → e' ∈ E) :
    μ {η | ∀ e ∈ E, η e = ω e} = μ {η | ∀ e ∈ E, η e = ω' e} :=
  h.2.2 F E ω ω' hω hω' hF hE

/-- **Lozenge Gibbs measures are the dimer Gibbs measures of `hexGraph`** for unit weights, read
along the bijection between the edges of the lattice and of `hexGraph`. -/
theorem isLozengeGibbs_iff_isDimerGibbs {μ : Measure (TriEdge → Bool)} :
    IsLozengeGibbs μ ↔ hexGraph.IsDimerGibbs 1 (μ.map lozengeConfigEquiv) := by
  rw [isLozengeGibbs_iff, isDimerGibbs_iff, isProbabilityMeasure_iff, isProbabilityMeasure_iff,
    lozengeConfigEquiv.map_apply, preimage_univ, lozengeConfigEquiv.map_apply]
  refine and_congr_right fun _ => and_congr ?_ ?_
  -- The non-tilings are the preimage of the non-dimer configurations.
  · congr! 2
    ext ω
    simp [isTiling_univ_iff_isDimerConfiguration]
  -- Transport the quantifiers over `F`, `E`, `ω`, `ω'` along `TriEdge.equivHexGraphEdgeSet` and
  -- `lozengeConfigEquiv`.
  simp only [dimerWeight_one, ENNReal.ofReal_one, one_mul]
  rw [← (Equiv.finsetCongr TriEdge.equivHexGraphEdgeSet).forall_congr_right]
  refine forall_congr' fun F => ?_
  rw [← (Equiv.finsetCongr TriEdge.equivHexGraphEdgeSet).forall_congr_right]
  refine forall_congr' fun E => ?_
  rw [← lozengeConfigEquiv.toEquiv.forall_congr_right]
  refine forall_congr' fun ω => ?_
  rw [← lozengeConfigEquiv.toEquiv.forall_congr_right]
  refine forall_congr' fun ω' => ?_
  -- The tiling, window and cylinder conditions now match their `hexGraph` forms; only the
  -- agreement off `F` remains.
  simp only [MeasurableEquiv.coe_toEquiv, Equiv.finsetCongr_apply, lozengeConfigEquiv.map_apply,
    preimage_lozengeConfigEquiv_setOf_forall_mem_map, ← isTiling_univ_iff_isDimerConfiguration,
    ← TriEdge.forall_mem_edges_imp_mem_iff_hexGraph]
  refine imp_congr_right fun _ => imp_congr_right fun _ => imp_congr ?_ Iff.rfl
  rw [← TriEdge.equivHexGraphEdgeSet.forall_congr_right]
  simp

/-- The lozenge Gibbs measures form a convex set. -/
theorem convex_setOf_isLozengeGibbs :
    Convex ℝ≥0∞ {μ : Measure (TriEdge → Bool) | IsLozengeGibbs μ} := by
  rintro μ ⟨_, hμ0, hμc⟩ ν ⟨_, hν0, hνc⟩ a b - - hab
  refine ⟨⟨by simp [hab]⟩, by simp [hμ0, hν0], fun F E ω ω' hω hω' hF hE => ?_⟩
  simp only [add_apply, smul_apply, smul_eq_mul, hμc F E ω ω' hω hω' hF hE,
    hνc F E ω ω' hω hω' hF hE]

/-! ### Translations -/

/-- The translations of configurations on the edges of the triangular lattice are measurable. -/
instance : MeasurableConstVAdd (ℤ × ℤ) (TriEdge → Bool) :=
  measurableConstVAdd_of_vadd_apply vadd_config_apply

/-- Under a translation-invariant measure, a family of edges and its translates have the same joint
statistics. -/
theorem _root_.MeasureTheory.Measure.measure_setOf_forall_vadd_eq
    (μ : Measure (TriEdge → Bool)) [VAddInvariantMeasure (ℤ × ℤ) (TriEdge → Bool) μ] (c : ℤ × ℤ)
    {κ : Sort*} (e : κ → TriEdge) (σ : κ → Bool) :
    μ {ω | ∀ i, ω (c +ᵥ e i) = σ i} = μ {ω | ∀ i, ω (e i) = σ i} := by
  rw [← measure_preimage_vadd μ (-c) {ω | ∀ i, ω (e i) = σ i}]
  congr 1
  ext ω
  simp

/-- The translations act on configurations on the edges of `hexGraph` by
`(g • ω) e = ω (g⁻¹ • e)`. -/
abbrev hexGraphConfigMulAction : MulAction (Multiplicative (ℤ × ℤ)) (hexGraph.edgeSet → Bool) :=
  letI := hexGraphEdgeSetMulAction
  arrowAction

theorem hexGraphConfigMulAction_smul (g : Multiplicative (ℤ × ℤ)) (ω : hexGraph.edgeSet → Bool)
    (s : hexGraph.edgeSet) :
    letI := hexGraphEdgeSetMulAction
    letI := hexGraphConfigMulAction
    (g • ω) s = ω (g⁻¹ • s) :=
  (rfl)

/-- `lozengeConfigEquiv` intertwines the translations of configurations. -/
theorem lozengeConfigEquiv_vadd (w : ℤ × ℤ) (ω : TriEdge → Bool) :
    letI := hexGraphConfigMulAction
    lozengeConfigEquiv (w +ᵥ ω) = Multiplicative.ofAdd w • lozengeConfigEquiv ω := by
  let _ := hexGraphEdgeSetMulAction
  let _ := hexGraphConfigMulAction
  funext s
  obtain ⟨e, rfl⟩ := TriEdge.equivHexGraphEdgeSet.surjective s
  rw [hexGraphConfigMulAction_smul, ← ofAdd_neg, hexGraphEdgeSetMulAction_smul,
    ← TriEdge.equivHexGraphEdgeSet_vadd, lozengeConfigEquiv_apply, lozengeConfigEquiv_apply,
    vadd_config_apply]

/-- The push-forward along `lozengeConfigEquiv` of a measure is invariant under the translations of
configurations on the edges of `hexGraph` exactly when the measure is translation-invariant. -/
theorem smulInvariantMeasure_map_lozengeConfigEquiv_iff {μ : Measure (TriEdge → Bool)} :
    letI := hexGraphConfigMulAction
    SMulInvariantMeasure (Multiplicative (ℤ × ℤ)) (hexGraph.edgeSet → Bool)
        (μ.map lozengeConfigEquiv) ↔
      VAddInvariantMeasure (ℤ × ℤ) (TriEdge → Bool) μ := by
  let _ := hexGraphConfigMulAction
  rw [vaddInvariantMeasure_iff_smulInvariantMeasure_multiplicative]
  exact lozengeConfigEquiv.measurableEmbedding.smulInvariantMeasure_map_iff
    fun g ω => lozengeConfigEquiv_vadd g.toAdd ω

/-- The push-forward along `lozengeConfigEquiv` of a translation-invariant probability measure is a
translation-invariant probability measure on configurations on the edges of `hexGraph`. -/
theorem map_lozengeConfigEquiv_mem_invariantMeasuresOfMeasureUnivEq
    (μ : Measure (TriEdge → Bool)) [IsProbabilityMeasure μ]
    [VAddInvariantMeasure (ℤ × ℤ) (TriEdge → Bool) μ] :
    letI := hexGraphConfigMulAction
    μ.map lozengeConfigEquiv ∈
      invariantMeasuresOfMeasureUnivEq (Multiplicative (ℤ × ℤ)) (hexGraph.edgeSet → Bool) 1 :=
  let _ := hexGraphConfigMulAction
  mem_invariantMeasuresOfMeasureUnivEq_iff.2
    ⟨smulInvariantMeasure_map_lozengeConfigEquiv_iff.2 inferInstance,
    by rw [lozengeConfigEquiv.map_apply, preimage_univ, measure_univ]⟩

/-- Every finite set of edges of `hexGraph` can be moved off every finite set of edges by a
translation. -/
theorem exists_forall_smul_notMem_hexGraph (F Λ : Finset hexGraph.edgeSet) :
    letI := hexGraphEdgeSetMulAction
    ∃ g : Multiplicative (ℤ × ℤ), ∀ e ∈ F, g • e ∉ Λ := by
  let _ := hexGraphEdgeSetMulAction
  exact Probability.exists_forall_smul_notMem_of_proper
    (Probability.finite_setOf_exists_smul_mem_of_injective
      hexGraphEdgeSetMulAction_smul_left_injective) F Λ

/-! ### Invariant and ergodic lozenge Gibbs measures -/

/-- The translation-invariant lozenge Gibbs measures. -/
def lozengeGibbsInvariant : Set (Measure (TriEdge → Bool)) :=
  {μ | IsLozengeGibbs μ ∧ VAddInvariantMeasure (ℤ × ℤ) (TriEdge → Bool) μ}

@[simp]
theorem mem_lozengeGibbsInvariant_iff {μ : Measure (TriEdge → Bool)} :
    μ ∈ lozengeGibbsInvariant ↔
      IsLozengeGibbs μ ∧ VAddInvariantMeasure (ℤ × ℤ) (TriEdge → Bool) μ :=
  Iff.rfl

/-- The invariant lozenge Gibbs measures form a convex set. -/
theorem convex_lozengeGibbsInvariant : Convex ℝ≥0∞ lozengeGibbsInvariant := by
  intro μ hμ ν hν a b ha hb hab
  rw [mem_lozengeGibbsInvariant_iff] at hμ hν ⊢
  have := hμ.2
  have := hν.2
  exact ⟨convex_setOf_isLozengeGibbs hμ.1 hν.1 ha hb hab, inferInstance⟩

/-- **The face property for lozenge tilings.** The invariant lozenge Gibbs measures form a face of
the translation-invariant probability measures on configurations. -/
theorem isExtreme_lozengeGibbsInvariant :
    IsExtreme ℝ≥0∞
      {μ : Measure (TriEdge → Bool) |
        IsProbabilityMeasure μ ∧ VAddInvariantMeasure (ℤ × ℤ) (TriEdge → Bool) μ}
      lozengeGibbsInvariant where
  subset _ h := ⟨h.1.1, h.2⟩
  left_mem_of_mem_openSegment := by
    rintro μ₁ ⟨hμ₁, hi₁⟩ μ₂ ⟨hμ₂, hi₂⟩ μ ⟨hμ, -⟩ ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨?_, hi₁⟩
    let _ := hexGraphEdgeSetMulAction
    let _ := hexGraphConfigMulAction
    have hface := isExtreme_dimerGibbsInvariant
      (Iso.exists_compHom_smul_eq_mapEdgeSet hexGraphTranslation) hexGraphConfigMulAction_smul
      (w := 1) (fun _ => one_pos) exists_forall_smul_notMem_hexGraph
    refine isLozengeGibbs_iff_isDimerGibbs.2 (mem_dimerGibbsInvariant_iff.1
      (hface.left_mem_of_mem_openSegment
        (map_lozengeConfigEquiv_mem_invariantMeasuresOfMeasureUnivEq μ₁)
        (map_lozengeConfigEquiv_mem_invariantMeasuresOfMeasureUnivEq μ₂)
        (mem_dimerGibbsInvariant_iff.2 ⟨?_, isLozengeGibbs_iff_isDimerGibbs.1 hμ⟩)
        ⟨a, b, ha, hb, hab, ?_⟩)).2
    · have := hμ.isProbabilityMeasure
      exact map_lozengeConfigEquiv_mem_invariantMeasuresOfMeasureUnivEq _
    · rw [Measure.map_add _ _ lozengeConfigEquiv.measurable, Measure.map_smul, Measure.map_smul]
      all_goals exact lozengeConfigEquiv.measurable.aemeasurable

/-- **Ergodic lozenge Gibbs measures are the extreme ones.** An invariant lozenge Gibbs measure is
an extreme point of the invariant lozenge Gibbs measures if and only if it is ergodic under the
translations. -/
theorem mem_extremePoints_lozengeGibbsInvariant_iff_ergodicVAdd {μ : Measure (TriEdge → Bool)}
    (hμ : μ ∈ lozengeGibbsInvariant) :
    μ ∈ extremePoints ℝ≥0∞ lozengeGibbsInvariant ↔ ErgodicVAdd (ℤ × ℤ) (TriEdge → Bool) μ := by
  have := hμ.1.isProbabilityMeasure
  have hset : {μ : Measure (TriEdge → Bool) |
      IsProbabilityMeasure μ ∧ VAddInvariantMeasure (ℤ × ℤ) (TriEdge → Bool) μ} =
      invariantMeasuresOfMeasureUnivEq (Multiplicative (ℤ × ℤ)) (TriEdge → Bool) 1 := by
    ext ν
    rw [mem_invariantMeasuresOfMeasureUnivEq_iff, mem_ofPred_eq, isProbabilityMeasure_iff,
      vaddInvariantMeasure_iff_smulInvariantMeasure_multiplicative, and_comm]
  rw [isExtreme_lozengeGibbsInvariant.extremePoints_eq, mem_inter_iff, hset,
    ergodicVAdd_iff_ergodicSMul_multiplicative, ErgodicSMul.iff_mem_extremePoints]
  exact and_iff_right hμ

end TauCeti
