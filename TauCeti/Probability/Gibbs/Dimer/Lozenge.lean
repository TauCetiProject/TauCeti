/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tiling.Lozenge.HexGraph
public import TauCeti.Combinatorics.Tiling.Lozenge.Tiling
public import TauCeti.Probability.Gibbs.Dimer.Invariant
import TauCeti.MeasureTheory.Group.Arithmetic
import TauCeti.Probability.Process.Tail.ProperAction

/-!
# Lozenge Gibbs measures

A lozenge configuration is a function `ω : TriEdge → Bool`, read as the set of edges of the
triangular lattice where it is `true`; it is a plane tiling when that set meets every face in
exactly one edge. Through the bijection `TriEdge.equivHexGraphEdgeSet` between the edges of the
lattice and the edges of the dual hexagonal graph `hexGraph`, configurations on `TriEdge` are
configurations on `hexGraph.edgeSet` (`TauCeti.lozengeConfigEquiv`), and plane tilings are dimer
configurations of `hexGraph` (`TauCeti.isTiling_univ_iff_isDimerConfiguration`).

`TauCeti.IsLozengeGibbs μ` is the cylinder form of the dimer Gibbs property for unit weights: `μ`
is a probability measure, the configurations that are not plane tilings are `μ`-null, and for
plane tilings `ω`, `ω'` agreeing off a finite set `F` of edges, and every finite `E` containing
every edge of every face that contains an edge of `F`, the cylinders of `ω` and `ω'` on `E` have
equal mass. It is `IsDimerGibbs hexGraph 1` read along `lozengeConfigEquiv`
(`TauCeti.isLozengeGibbs_iff_isDimerGibbs`), and the lozenge Gibbs measures form a convex set
(`TauCeti.convex_setOf_isLozengeGibbs`).

The translation-invariant lozenge Gibbs measures `TauCeti.lozengeGibbsInvariant` form a face of the
translation-invariant probability measures (`TauCeti.lozengeGibbsInvariant_isExtreme`), and an
invariant lozenge Gibbs measure is extreme among them if and only if it is ergodic under the
translations (`TauCeti.lozengeGibbs_extreme_iff_ergodic`). Both are transported from the dimer
statements `SimpleGraph.isExtreme_dimerGibbsInvariant` and `ErgodicSMul.iff_mem_extremePoints` for
`hexGraph`, unit weights and `Multiplicative (ℤ × ℤ)` acting by the translations
`hexGraphTranslation`; `lozengeConfigEquiv` intertwines the translations of configurations
(`TauCeti.lozengeConfigEquiv_vadd`).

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
def lozengeConfigEquiv : (TriEdge → Bool) ≃ᵐ (hexGraph.edgeSet → Bool) where
  toEquiv := TriEdge.equivHexGraphEdgeSet.arrowCongr (Equiv.refl Bool)
  measurable_toFun := measurable_pi_iff.2 fun _ => measurable_pi_apply _
  measurable_invFun := measurable_pi_iff.2 fun _ => measurable_pi_apply _

@[simp] theorem lozengeConfigEquiv_apply (ω : TriEdge → Bool) (e : TriEdge) :
    lozengeConfigEquiv ω (TriEdge.equivHexGraphEdgeSet e) = ω e := by
  simp [lozengeConfigEquiv, MeasurableEquiv.coe_mk, Equiv.arrowCongr_apply]

@[simp] theorem lozengeConfigEquiv_symm_apply (ω : hexGraph.edgeSet → Bool) (e : TriEdge) :
    lozengeConfigEquiv.symm ω e = ω (TriEdge.equivHexGraphEdgeSet e) := by
  obtain ⟨ω, rfl⟩ := lozengeConfigEquiv.surjective ω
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

/-- **Lozenge Gibbs measures are the dimer Gibbs measures of `hexGraph`** for unit weights, read
along the bijection between the edges of the lattice and of `hexGraph`. -/
theorem isLozengeGibbs_iff_isDimerGibbs {μ : Measure (TriEdge → Bool)} :
    IsLozengeGibbs μ ↔ hexGraph.IsDimerGibbs 1 (μ.map lozengeConfigEquiv) := by
  set ψ := TriEdge.equivHexGraphEdgeSet
  have hmap (s : Set (hexGraph.edgeSet → Bool)) :
      μ.map lozengeConfigEquiv s = μ (lozengeConfigEquiv ⁻¹' s) :=
    lozengeConfigEquiv.map_apply s
  have hcyl (E : Finset TriEdge) (ω : TriEdge → Bool) :
      μ.map lozengeConfigEquiv {η | ∀ s ∈ E.map ψ.toEmbedding, η s = lozengeConfigEquiv ω s} =
        μ {η | ∀ e ∈ E, η e = ω e} := by
    rw [hmap]
    congr 1
    ext η
    simp only [mem_preimage, mem_ofPred_eq]
    rw [← ψ.forall_congr_right]
    simp [ψ]
  rw [isLozengeGibbs_iff, isDimerGibbs_iff, isProbabilityMeasure_iff, isProbabilityMeasure_iff,
    hmap, preimage_univ, hmap]
  refine and_congr_right fun _ => and_congr ?_ ?_
  · congr! 2
    ext ω
    simp [isTiling_univ_iff_isDimerConfiguration]
  simp only [dimerWeight_one, ENNReal.ofReal_one, one_mul]
  rw [← (Equiv.finsetCongr ψ).forall_congr_right]
  refine forall_congr' fun F => ?_
  rw [← (Equiv.finsetCongr ψ).forall_congr_right]
  refine forall_congr' fun E => ?_
  rw [← lozengeConfigEquiv.toEquiv.forall_congr_right]
  refine forall_congr' fun ω => ?_
  rw [← lozengeConfigEquiv.toEquiv.forall_congr_right]
  refine forall_congr' fun ω' => ?_
  simp only [MeasurableEquiv.coe_toEquiv, Equiv.finsetCongr_apply, ← hcyl,
    ← isTiling_univ_iff_isDimerConfiguration]
  refine imp_congr_right fun _ => imp_congr_right fun _ => imp_congr ?_ (imp_congr ?_ Iff.rfl)
  · rw [← ψ.forall_congr_right]
    simp [ψ]
  · rw [← ψ.forall_congr_right]
    refine forall_congr' fun e => ?_
    simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply]
    refine imp_congr_right fun _ => ?_
    rw [← ψ.forall_congr_right]
    simp only [Equiv.symm_apply_apply, ψ, TriEdge.coe_equivHexGraphEdgeSet, TriEdge.mem_dualEdge]
    exact ⟨fun h e' ⟨f, hf, hf'⟩ => h f e' hf hf', fun h f e' hf hf' => h e' ⟨f, hf, hf'⟩⟩

/-- The lozenge Gibbs measures form a convex set. -/
theorem convex_setOf_isLozengeGibbs :
    Convex ℝ≥0∞ {μ : Measure (TriEdge → Bool) | IsLozengeGibbs μ} := by
  rintro μ ⟨_, hμ0, hμc⟩ ν ⟨_, hν0, hνc⟩ a b - - hab
  refine ⟨⟨by simp [hab]⟩, by simp [hμ0, hν0], fun F E ω ω' hω hω' hF hE => ?_⟩
  simp only [add_apply, smul_apply, smul_eq_mul, hμc F E ω ω' hω hω' hF hE,
    hνc F E ω ω' hω hω' hF hE]

/-! ### Translations -/

/-- The translations `Multiplicative (ℤ × ℤ)` act on the edges of `hexGraph` through the graph
automorphisms `hexGraphTranslation`. -/
abbrev hexGraphEdgeSetMulAction : MulAction (Multiplicative (ℤ × ℤ)) hexGraph.edgeSet :=
  MulAction.compHom _ hexGraphTranslation

/-- The translations act on configurations on the edges of `hexGraph` by
`(g • ω) e = ω (g⁻¹ • e)`. -/
abbrev hexGraphConfigMulAction : MulAction (Multiplicative (ℤ × ℤ)) (hexGraph.edgeSet → Bool) :=
  letI := hexGraphEdgeSetMulAction
  arrowAction

theorem hexGraphEdgeSetMulAction_smul (g : Multiplicative (ℤ × ℤ)) (s : hexGraph.edgeSet) :
    letI := hexGraphEdgeSetMulAction
    g • s = (hexGraphTranslation g).mapEdgeSet s :=
  (rfl)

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
  funext s
  obtain ⟨e, rfl⟩ := TriEdge.equivHexGraphEdgeSet.surjective s
  have h : (Multiplicative.ofAdd w)⁻¹ • TriEdge.equivHexGraphEdgeSet e =
      TriEdge.equivHexGraphEdgeSet (-w +ᵥ e) := by
    rw [TriEdge.equivHexGraphEdgeSet_vadd]
    rfl
  change lozengeConfigEquiv (w +ᵥ ω) (TriEdge.equivHexGraphEdgeSet e) =
    lozengeConfigEquiv ω ((Multiplicative.ofAdd w)⁻¹ • TriEdge.equivHexGraphEdgeSet e)
  rw [h, lozengeConfigEquiv_apply, lozengeConfigEquiv_apply, vadd_config_apply]

/-- The push-forward of a translation-invariant measure to the configurations on `hexGraph` is
invariant. -/
theorem smulInvariantMeasure_map_lozengeConfigEquiv {μ : Measure (TriEdge → Bool)}
    [VAddInvariantMeasure (ℤ × ℤ) (TriEdge → Bool) μ] :
    letI := hexGraphConfigMulAction
    SMulInvariantMeasure (Multiplicative (ℤ × ℤ)) (hexGraph.edgeSet → Bool)
      (μ.map lozengeConfigEquiv) := by
  let _ := hexGraphConfigMulAction
  refine ⟨fun g s hs => ?_⟩
  rw [lozengeConfigEquiv.map_apply, lozengeConfigEquiv.map_apply]
  have : lozengeConfigEquiv ⁻¹' ((fun x => g • x) ⁻¹' s) =
      (fun ω => Multiplicative.toAdd g +ᵥ ω) ⁻¹' (lozengeConfigEquiv ⁻¹' s) := by
    ext ω
    simp only [mem_preimage, lozengeConfigEquiv_vadd, ofAdd_toAdd]
  rw [this]
  exact VAddInvariantMeasure.measure_preimage_vadd _ (lozengeConfigEquiv.measurable hs)

/-- Every finite set of edges of `hexGraph` can be moved off every finite set of edges by a
translation. -/
theorem exists_forall_smul_notMem_hexGraph (F Λ : Finset hexGraph.edgeSet) :
    letI := hexGraphEdgeSetMulAction
    ∃ g : Multiplicative (ℤ × ℤ), ∀ e ∈ F, g • e ∉ Λ := by
  let _ := hexGraphEdgeSetMulAction
  refine Probability.exists_forall_smul_notMem_of_proper
    (Probability.finite_setOf_exists_smul_mem_of_injective fun s => ?_) F Λ
  obtain ⟨e, rfl⟩ := TriEdge.equivHexGraphEdgeSet.surjective s
  intro g g' h
  have h' : TriEdge.equivHexGraphEdgeSet (g.toAdd +ᵥ e) =
      TriEdge.equivHexGraphEdgeSet (g'.toAdd +ᵥ e) := by
    rw [TriEdge.equivHexGraphEdgeSet_vadd, TriEdge.equivHexGraphEdgeSet_vadd]
    exact h
  have := congrArg TriEdge.v (TriEdge.equivHexGraphEdgeSet.injective h')
  simp only [TriEdge.vadd_v, add_left_inj] at this
  exact Multiplicative.toAdd.injective this

/-! ### Invariant and ergodic lozenge Gibbs measures -/

/-- The translation-invariant lozenge Gibbs measures. -/
def lozengeGibbsInvariant : Set (Measure (TriEdge → Bool)) :=
  {μ | IsLozengeGibbs μ ∧ VAddInvariantMeasure (ℤ × ℤ) (TriEdge → Bool) μ}

theorem mem_lozengeGibbsInvariant_iff {μ : Measure (TriEdge → Bool)} :
    μ ∈ lozengeGibbsInvariant ↔
      IsLozengeGibbs μ ∧ VAddInvariantMeasure (ℤ × ℤ) (TriEdge → Bool) μ :=
  Iff.rfl

/-- **The face property for lozenge tilings.** The invariant lozenge Gibbs measures form a face of
the translation-invariant probability measures on configurations. -/
theorem lozengeGibbsInvariant_isExtreme :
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
    have hmem (ν : Measure (TriEdge → Bool)) [IsProbabilityMeasure ν]
        [VAddInvariantMeasure (ℤ × ℤ) (TriEdge → Bool) ν] :
        ν.map lozengeConfigEquiv ∈
          invariantMeasuresOfMeasureUnivEq (Multiplicative (ℤ × ℤ)) (hexGraph.edgeSet → Bool) 1 :=
      mem_invariantMeasuresOfMeasureUnivEq_iff.2 ⟨smulInvariantMeasure_map_lozengeConfigEquiv,
        by rw [lozengeConfigEquiv.map_apply, preimage_univ, measure_univ]⟩
    have hΓ (g : Multiplicative (ℤ × ℤ)) : ∃ φ : hexGraph ≃g hexGraph,
        ∀ e, g • e = φ.mapEdgeSet e := ⟨hexGraphTranslation g, fun _ => rfl⟩
    have hface := isExtreme_dimerGibbsInvariant hΓ (fun _ _ _ => rfl) (w := 1)
      (fun _ => one_pos) exists_forall_smul_notMem_hexGraph
    refine isLozengeGibbs_iff_isDimerGibbs.2 (mem_dimerGibbsInvariant_iff.1
      (hface.left_mem_of_mem_openSegment (hmem μ₁) (hmem μ₂)
        (mem_dimerGibbsInvariant_iff.2 ⟨?_, isLozengeGibbs_iff_isDimerGibbs.1 hμ⟩)
        ⟨a, b, ha, hb, hab, ?_⟩)).2
    · have : VAddInvariantMeasure (ℤ × ℤ) (TriEdge → Bool) (a • μ₁ + b • μ₂) :=
        ⟨fun c s hs => by
          simp only [add_apply, smul_apply, VAddInvariantMeasure.measure_preimage_vadd c hs]⟩
      have := hμ.isProbabilityMeasure
      exact hmem _
    · rw [Measure.map_add _ _ lozengeConfigEquiv.measurable, Measure.map_smul, Measure.map_smul]
      all_goals exact lozengeConfigEquiv.measurable.aemeasurable

/-- On configurations, invariance under the translations `ℤ × ℤ` is invariance under
`Multiplicative (ℤ × ℤ)`. -/
theorem vaddInvariantMeasure_iff_smulInvariantMeasure {μ : Measure (TriEdge → Bool)} :
    VAddInvariantMeasure (ℤ × ℤ) (TriEdge → Bool) μ ↔
      SMulInvariantMeasure (Multiplicative (ℤ × ℤ)) (TriEdge → Bool) μ :=
  ⟨fun h => ⟨fun c _ hs => h.measure_preimage_vadd c.toAdd hs⟩,
    fun h => ⟨fun c _ hs => h.measure_preimage_smul (.ofAdd c) hs⟩⟩

/-- On configurations, ergodicity under the translations `ℤ × ℤ` is ergodicity under
`Multiplicative (ℤ × ℤ)`. -/
theorem ergodicVAdd_iff_ergodicSMul {μ : Measure (TriEdge → Bool)} :
    ErgodicVAdd (ℤ × ℤ) (TriEdge → Bool) μ ↔
      ErgodicSMul (Multiplicative (ℤ × ℤ)) (TriEdge → Bool) μ := by
  rw [ergodicVAdd_iff, ergodicSMul_iff, vaddInvariantMeasure_iff_smulInvariantMeasure]
  exact and_congr_right fun _ => ⟨fun h _ hs hinv => h hs fun c => hinv (.ofAdd c),
    fun h _ hs hinv => h hs fun c => hinv c.toAdd⟩

/-- **Ergodic lozenge Gibbs measures are the extreme ones.** An invariant lozenge Gibbs measure is
an extreme point of the invariant lozenge Gibbs measures if and only if it is ergodic under the
translations. -/
theorem lozengeGibbs_extreme_iff_ergodic {μ : Measure (TriEdge → Bool)}
    (hμ : μ ∈ lozengeGibbsInvariant) :
    μ ∈ extremePoints ℝ≥0∞ lozengeGibbsInvariant ↔ ErgodicVAdd (ℤ × ℤ) (TriEdge → Bool) μ := by
  have := hμ.1.isProbabilityMeasure
  have : Countable (Multiplicative (ℤ × ℤ)) := inferInstanceAs (Countable (ℤ × ℤ))
  have : MeasurableConstSMul (Multiplicative (ℤ × ℤ)) (TriEdge → Bool) :=
    measurableConstSMul_of_smul_apply fun _ _ _ => rfl
  have hset : {μ : Measure (TriEdge → Bool) |
      IsProbabilityMeasure μ ∧ VAddInvariantMeasure (ℤ × ℤ) (TriEdge → Bool) μ} =
      invariantMeasuresOfMeasureUnivEq (Multiplicative (ℤ × ℤ)) (TriEdge → Bool) 1 := by
    ext ν
    rw [mem_invariantMeasuresOfMeasureUnivEq_iff, mem_ofPred_eq, isProbabilityMeasure_iff,
      vaddInvariantMeasure_iff_smulInvariantMeasure, and_comm]
  rw [lozengeGibbsInvariant_isExtreme.extremePoints_eq, mem_inter_iff, hset,
    ergodicVAdd_iff_ergodicSMul, ErgodicSMul.iff_mem_extremePoints]
  exact and_iff_right hμ

end TauCeti
