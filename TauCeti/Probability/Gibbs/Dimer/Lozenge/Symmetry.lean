/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Gibbs.Dimer.Lozenge.Basic
import TauCeti.MeasureTheory.Constructions.Cylinder.FullShift

/-!
# Translations, rotation and limits of lozenge Gibbs measures

A permutation `π` of the edges of the triangular lattice that carries faces to faces (there is a
permutation `σ` of the faces with `π e ∈ (σ f).edges ↔ e ∈ f.edges`) acts on configurations by
`ω ↦ ω ∘ π⁻¹`, whose edge set is the image under `π` of the edge set of `ω`. It carries plane
tilings to plane tilings, cylinders to cylinders and the windows of the cylinder identities to
windows, so it carries lozenge Gibbs measures to lozenge Gibbs measures
(`TauCeti.IsLozengeGibbs.map_edgePermConfig`). The translations and the rotation `ρ` of order
three are such permutations (`TauCeti.IsLozengeGibbs.map_vadd`, `TauCeti.IsLozengeGibbs.map_rot`).
Since `ρ` commutes with the translations up to `ρ` on the translation vector, it also preserves
translation invariance, hence `𝒢_inv`
(`TauCeti.map_edgePermConfig_rot_mem_lozengeGibbsInvariant`).

A measure whose cylinder masses are the limits of those of lozenge Gibbs measures is lozenge
Gibbs (`TauCeti.isLozengeGibbs_of_tendsto`): the empty cylinder gives mass one, the cylinder
identities pass to the limit, and the configurations that are not plane tilings are covered by the
countably many cylinders on the three edges of a face that do not have exactly one edge there,
each null for every measure carried by plane tilings. The measures along the way need not be
lozenge Gibbs: probability measures carried by plane tilings that satisfy each cylinder identity
from some point on suffice (`TauCeti.isLozengeGibbs_of_tendsto_of_eventually`). Translation
invariance passes to such limits too (`TauCeti.vaddInvariantMeasure_of_tendsto`), since a
translate of a cylinder is a cylinder and a finite measure is determined by its cylinders.

## Main statements

* `TauCeti.IsLozengeGibbs.map_edgePermConfig`: lozenge Gibbs measures are preserved by the
  permutations of the edges that carry faces to faces.
* `TauCeti.IsLozengeGibbs.map_vadd`, `TauCeti.IsLozengeGibbs.map_rot`: they are preserved by the
  translations and by `ρ`.
* `TauCeti.vaddInvariantMeasure_map_edgePermConfig_rot`,
  `TauCeti.map_edgePermConfig_rot_mem_lozengeGibbsInvariant`: `ρ` commutes with the translations
  up to `ρ` on the translation vector (`TauCeti.edgePermConfig_rot_vadd`), so it preserves
  translation invariance and the invariant lozenge Gibbs measures `𝒢_inv`.
* `TauCeti.ergodicVAdd_map_edgePermConfig_rot`: `ρ` preserves ergodicity under the translations.
* `TauCeti.edgePermConfig_rot_decide_k_eq`: `ρ` carries the frozen configuration of direction `k`
  to that of direction `k + 1`.
* `TauCeti.isLozengeGibbs_of_tendsto`: they are preserved by limits of cylinder probabilities.
* `TauCeti.isLozengeGibbs_of_tendsto_of_eventually`: a limit of cylinder probabilities of
  probability measures carried by plane tilings, each cylinder identity holding eventually, is
  lozenge Gibbs.
* `TauCeti.vaddInvariantMeasure_of_tendsto`: a finite limit of cylinder probabilities of
  translation-invariant measures is translation invariant.

## References

* V. Gorin, *Lectures on random lozenge tilings*, Cambridge Stud. Adv. Math. 193 (2021),
  Definition 13.4.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace TauCeti

/-! ### Permutations of edges carrying faces to faces -/

/-- A permutation `π` of the edges acts on configurations by `ω ↦ ω ∘ π⁻¹`, whose edge set is the
image under `π` of the edge set of `ω`. -/
def edgePermConfig (π : Equiv.Perm TriEdge) : (TriEdge → Bool) ≃ᵐ (TriEdge → Bool) :=
  MeasurableEquiv.arrowCongr' π (MeasurableEquiv.refl Bool)

@[simp] theorem edgePermConfig_apply (π : Equiv.Perm TriEdge) (ω : TriEdge → Bool) (e : TriEdge) :
    edgePermConfig π ω e = ω (π.symm e) :=
  (rfl)

theorem setOf_edgePermConfig_eq_true (π : Equiv.Perm TriEdge) (ω : TriEdge → Bool) :
    {e | edgePermConfig π ω e = true} = π '' {e | ω e = true} := by
  ext e
  rw [Equiv.image_eq_preimage_symm]
  simp

/-- **Lozenge Gibbs measures are preserved by the permutations of the edges that carry faces to
faces.** -/
theorem IsLozengeGibbs.map_edgePermConfig {μ : Measure (TriEdge → Bool)} (h : IsLozengeGibbs μ)
    {π : Equiv.Perm TriEdge} {σ : Equiv.Perm TriFace}
    (hπσ : ∀ e f, π e ∈ (σ f).edges ↔ e ∈ f.edges) :
    IsLozengeGibbs (μ.map (edgePermConfig π)) := by
  classical
  obtain ⟨hprob, hnull, hcyl⟩ := isLozengeGibbs_iff.1 h
  have htile : ∀ ω, IsTiling univ {e | edgePermConfig π ω e = true} ↔
      IsTiling univ {e | ω e = true} := fun ω => by
    rw [setOf_edgePermConfig_eq_true, isTiling_univ_image_iff hπσ]
  -- Cylinders pull back to cylinders on the preimage window.
  have hpre : ∀ (E : Finset TriEdge) (ω : TriEdge → Bool),
      edgePermConfig π ⁻¹' {η | ∀ e ∈ E, η e = ω e} =
        {η | ∀ e ∈ E.map π.symm.toEmbedding, η e = ω (π e)} := fun E ω => by
    ext η
    simp only [mem_preimage, mem_ofPred_eq, edgePermConfig_apply, Finset.mem_map_equiv,
      Equiv.symm_symm]
    exact ⟨fun h e he => by simpa using h (π e) he,
      fun h e he => by simpa using h (π.symm e) (by simpa using he)⟩
  refine isLozengeGibbs_iff.2 ⟨⟨?_⟩, ?_, fun F E ω ω' hω hω' hF hE => ?_⟩
  · rw [(edgePermConfig π).map_apply, preimage_univ, measure_univ]
  · rw [(edgePermConfig π).map_apply]
    convert hnull using 2
    ext η
    exact not_congr (htile η)
  · rw [(edgePermConfig π).map_apply, (edgePermConfig π).map_apply, hpre, hpre]
    refine hcyl (F.map π.symm.toEmbedding) _ (ω ∘ π) (ω' ∘ π) ?_ ?_ ?_ ?_
    · simpa using (htile (ω ∘ π)).1 (by simpa using hω)
    · simpa using (htile (ω' ∘ π)).1 (by simpa using hω')
    · intro e he
      exact hF (π e) (by simpa using he)
    · intro e he f e' hef he'f
      have he₁ : π e ∈ F := by simpa using he
      have := hE (π e) he₁ (σ f) (π e') ((hπσ e f).2 hef) ((hπσ e' f).2 he'f)
      simpa using this

/-- **Lozenge Gibbs measures are preserved by the translations.** -/
theorem IsLozengeGibbs.map_vadd {μ : Measure (TriEdge → Bool)} (h : IsLozengeGibbs μ)
    (w : ℤ × ℤ) : IsLozengeGibbs (μ.map (w +ᵥ ·)) := by
  have hπσ : ∀ e f, AddAction.toPerm w e ∈ (AddAction.toPerm w f : TriFace).edges ↔
      e ∈ f.edges := fun e f => TriEdge.vadd_mem_edges_vadd
  have hφ : (w +ᵥ · : (TriEdge → Bool) → TriEdge → Bool) =
      edgePermConfig (AddAction.toPerm w) := by
    funext ω e
    simp
  rw [hφ]
  exact h.map_edgePermConfig hπσ

/-- **Lozenge Gibbs measures are preserved by the rotation `ρ`.** -/
theorem IsLozengeGibbs.map_rot {μ : Measure (TriEdge → Bool)} (h : IsLozengeGibbs μ) :
    IsLozengeGibbs (μ.map (edgePermConfig TriEdge.rot)) :=
  h.map_edgePermConfig (σ := TriFace.rot) fun _ _ => TriEdge.rot_mem_edges_rot

/-- `ρ` commutes with the translations of configurations up to `ρ` on the translation vector. -/
@[simp] theorem edgePermConfig_rot_vadd (w : ℤ × ℤ) (ω : TriEdge → Bool) :
    edgePermConfig TriEdge.rot (w +ᵥ ω) = latticeRot w +ᵥ edgePermConfig TriEdge.rot ω := by
  funext e
  obtain ⟨e, rfl⟩ := TriEdge.rot.surjective e
  simp only [edgePermConfig_apply, vadd_config_apply, Equiv.symm_apply_apply]
  rw [← map_neg, ← TriEdge.rot_vadd, Equiv.symm_apply_apply]

/-- `ρ` carries the frozen configuration of all edges of direction `k` to that of all edges of
direction `k + 1`. -/
@[simp] theorem edgePermConfig_rot_decide_k_eq (k : Fin 3) :
    edgePermConfig TriEdge.rot (fun e => decide (e.k = k)) = fun e => decide (e.k = k + 1) := by
  funext e
  obtain ⟨e, rfl⟩ := TriEdge.rot.surjective e
  simp

/-- The rotation `ρ` carries translation-invariant measures to translation-invariant measures. -/
instance vaddInvariantMeasure_map_edgePermConfig_rot (μ : Measure (TriEdge → Bool))
    [VAddInvariantMeasure (ℤ × ℤ) (TriEdge → Bool) μ] :
    VAddInvariantMeasure (ℤ × ℤ) (TriEdge → Bool) (μ.map (edgePermConfig TriEdge.rot)) := by
  refine ⟨fun w s hs => ?_⟩
  have hpre : edgePermConfig TriEdge.rot ⁻¹' ((w +ᵥ ·) ⁻¹' s) =
      (latticeRot.symm w +ᵥ ·) ⁻¹' (edgePermConfig TriEdge.rot ⁻¹' s) := by
    ext ω
    simp
  rw [Measure.map_apply (edgePermConfig TriEdge.rot).measurable (measurable_const_vadd w hs),
    hpre, VAddInvariantMeasure.measure_preimage_vadd _
      ((edgePermConfig TriEdge.rot).measurable hs),
    Measure.map_apply (edgePermConfig TriEdge.rot).measurable hs]

/-- **The rotation preserves `𝒢_inv`.** -/
theorem map_edgePermConfig_rot_mem_lozengeGibbsInvariant {μ : Measure (TriEdge → Bool)}
    (hμ : μ ∈ lozengeGibbsInvariant) :
    μ.map (edgePermConfig TriEdge.rot) ∈ lozengeGibbsInvariant := by
  obtain ⟨hG, hinv⟩ := mem_lozengeGibbsInvariant_iff.1 hμ
  exact mem_lozengeGibbsInvariant_iff.2 ⟨hG.map_rot, inferInstance⟩

/-- **The rotation preserves ergodicity.** If `μ` is ergodic under the translations, so is
`ρ_* μ`: the preimage under `ρ` of a set invariant under the translations is invariant under the
translations, `ρ` commuting with them up to `ρ` on the translation vector. -/
theorem ergodicVAdd_map_edgePermConfig_rot {μ : Measure (TriEdge → Bool)}
    (h : ErgodicVAdd (ℤ × ℤ) (TriEdge → Bool) μ) :
    ErgodicVAdd (ℤ × ℤ) (TriEdge → Bool) (μ.map (edgePermConfig TriEdge.rot)) := by
  have := h.toVAddInvariantMeasure
  refine (ergodicVAdd_iff _ _ _).2 ⟨inferInstance, fun {s} hs hinv => ?_⟩
  have hT : MeasurePreserving (edgePermConfig TriEdge.rot) μ
      (μ.map (edgePermConfig TriEdge.rot)) :=
    (edgePermConfig TriEdge.rot).measurable.measurePreserving μ
  refine (hT.aeconst_preimage hs.nullMeasurableSet).1
    (h.aeconst_of_forall_preimage_vadd_ae_eq ((edgePermConfig TriEdge.rot).measurable hs)
      fun w => ?_)
  have hpre : (w +ᵥ ·) ⁻¹' (edgePermConfig TriEdge.rot ⁻¹' s) =
      edgePermConfig TriEdge.rot ⁻¹' ((latticeRot w +ᵥ ·) ⁻¹' s) := by
    ext ω
    simp
  rw [hpre]
  exact hT.quasiMeasurePreserving.preimage_ae_eq (hinv (latticeRot w))

/-! ### Limits of cylinder probabilities -/

/-- The configurations that meet a face `f` in other than exactly one edge lie in the cylinder on
the three edges of `f` of a pattern `p` with other than exactly one edge. -/
private theorem setOf_not_isTiling_subset :
    {ω : TriEdge → Bool | ¬ IsTiling univ {e | ω e = true}} ⊆
      ⋃ (f : TriFace) (p : Fin 3 → Bool) (_ : ¬ ∃! k, p k = true),
        {η | ∀ e ∈ f.edges, η e = p e.k} := by
  intro ω hω
  rw [mem_ofPred_eq, isTiling_univ_iff, not_forall] at hω
  obtain ⟨f, hf⟩ := hω
  refine mem_iUnion.2 ⟨f, mem_iUnion.2 ⟨fun k => ω (f.edge k), mem_iUnion.2 ⟨fun h' => hf ?_,
    fun e he => ?_⟩⟩⟩
  · exact (TriFace.existsUnique_mem_edges_iff f _).2 h'
  · simp only
    rw [TriFace.mem_edges_iff_edge_eq.1 he]

/-- A cylinder on the three edges of a face of a pattern with other than exactly one edge
contains no plane tiling, so it is null for every measure carried by plane tilings. -/
private theorem measure_cylinder_face_eq_zero {μ : Measure (TriEdge → Bool)}
    (h : μ {ω | ¬IsTiling univ {e | ω e = true}} = 0) (f : TriFace) {p : Fin 3 → Bool}
    (hp : ¬ ∃! k, p k = true) :
    μ {η | ∀ e ∈ f.edges, η e = p e.k} = 0 := by
  refine measure_mono_null (fun η hη => ?_) h
  intro hηt
  apply hp
  have hk : ∀ k, η (f.edge k) = p k := fun k => by
    simpa using hη _ (f.edge_mem_edges k)
  have := (TriFace.existsUnique_mem_edges_iff f _).1 (hηt.existsUnique (mem_univ f))
  simpa [hk] using this

/-- **Limits of cylinder probabilities satisfying the cylinder identities eventually are lozenge
Gibbs**: if, along a non-trivial filter, the measures `μ k` are eventually probability measures
carried by plane tilings, each cylinder identity of lozenge Gibbs measures eventually holds for
them, and the masses of all cylinders under `μ k` converge to their masses under `ν`, then `ν` is
lozenge Gibbs. Unlike `TauCeti.isLozengeGibbs_of_tendsto`, the `μ k` need not be lozenge Gibbs:
each cylinder identity is only required from some point on, depending on the identity, as for the
uniform measures on the tilings of growing tori. -/
theorem isLozengeGibbs_of_tendsto_of_eventually {ι : Type*} {l : Filter ι} [l.NeBot]
    {μ : ι → Measure (TriEdge → Bool)} (hprob : ∀ᶠ k in l, IsProbabilityMeasure (μ k))
    (htil : ∀ᶠ k in l, μ k {ω | ¬IsTiling univ {e | ω e = true}} = 0)
    (hcyl : ∀ (F E : Finset TriEdge) (ω ω' : TriEdge → Bool),
      IsTiling univ {e | ω e = true} → IsTiling univ {e | ω' e = true} →
      (∀ e ∉ F, ω e = ω' e) →
      (∀ e ∈ F, ∀ (f : TriFace) (e' : TriEdge), e ∈ f.edges → e' ∈ f.edges → e' ∈ E) →
      ∀ᶠ k in l, μ k {η | ∀ e ∈ E, η e = ω e} = μ k {η | ∀ e ∈ E, η e = ω' e})
    {ν : Measure (TriEdge → Bool)}
    (hν : ∀ (E : Finset TriEdge) (ω : TriEdge → Bool),
      Tendsto (fun k => μ k {η | ∀ e ∈ E, η e = ω e}) l (𝓝 (ν {η | ∀ e ∈ E, η e = ω e}))) :
    IsLozengeGibbs ν := by
  refine isLozengeGibbs_iff.2 ⟨⟨?_⟩, ?_, fun F E ω ω' hω hω' hF hE => ?_⟩
  · have h₁ := hν ∅ (fun _ => true)
    simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, ofPred_true] at h₁
    exact tendsto_nhds_unique h₁ <| tendsto_const_nhds.congr' <|
      hprob.mono fun k hk => hk.measure_univ.symm
  · refine measure_mono_null setOf_not_isTiling_subset ?_
    refine measure_iUnion_null fun f => measure_iUnion_null fun p =>
      measure_iUnion_null fun hp => ?_
    exact tendsto_nhds_unique (hν f.edges fun e => p e.k) <| tendsto_const_nhds.congr' <|
      htil.mono fun k hk => (measure_cylinder_face_eq_zero hk f hp).symm
  · exact tendsto_nhds_unique (hν E ω) <| (hν E ω').congr' <|
      (hcyl F E ω ω' hω hω' hF hE).mono fun k hk => hk.symm

/-- **Lozenge Gibbs measures are preserved by limits of cylinder probabilities**: if, along a
non-trivial filter, the masses of all cylinders under measures `μ k` that are eventually lozenge
Gibbs converge to their masses under `ν`, then `ν` is lozenge Gibbs. -/
theorem isLozengeGibbs_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {μ : ι → Measure (TriEdge → Bool)} (hμ : ∀ᶠ k in l, IsLozengeGibbs (μ k))
    {ν : Measure (TriEdge → Bool)}
    (hν : ∀ (E : Finset TriEdge) (ω : TriEdge → Bool),
      Tendsto (fun k => μ k {η | ∀ e ∈ E, η e = ω e}) l (𝓝 (ν {η | ∀ e ∈ E, η e = ω e}))) :
    IsLozengeGibbs ν :=
  isLozengeGibbs_of_tendsto_of_eventually (hμ.mono fun _ hk => hk.isProbabilityMeasure)
    (hμ.mono fun _ hk => hk.measure_setOf_not_isTiling)
    (fun _ _ _ _ hω hω' hF hE => hμ.mono fun _ hk => hk.cylinder hω hω' hF hE) hν

/-- **Translation invariance is preserved by limits of cylinder probabilities**: if, along a
non-trivial filter, the masses of all cylinders under translation-invariant measures `μ k` converge
to their masses under a finite measure `ν`, then `ν` is translation invariant. -/
theorem vaddInvariantMeasure_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {μ : ι → Measure (TriEdge → Bool)} [∀ k, VAddInvariantMeasure (ℤ × ℤ) (TriEdge → Bool) (μ k)]
    {ν : Measure (TriEdge → Bool)} [IsFiniteMeasure ν]
    (hν : ∀ (E : Finset TriEdge) (ω : TriEdge → Bool),
      Tendsto (fun k => μ k {η | ∀ e ∈ E, η e = ω e}) l (𝓝 (ν {η | ∀ e ∈ E, η e = ω e}))) :
    VAddInvariantMeasure (ℤ × ℤ) (TriEdge → Bool) ν := by
  classical
  refine ⟨fun w A hA => ?_⟩
  have hmap : ν.map (w +ᵥ ·) = ν := by
    refine SymbolicDynamics.FullShift.measure_ext_of_cylinder fun E ω => ?_
    -- The preimage of a cylinder under a translation is the cylinder of the translated pattern
    -- on the translated window.
    have hpre : (w +ᵥ ·) ⁻¹' SymbolicDynamics.FullShift.cylinder E ω =
        {η | ∀ e ∈ E.image (-w +ᵥ ·), η e = ω (w +ᵥ e)} := by
      ext η
      simp [SymbolicDynamics.FullShift.mem_cylinder]
    have hcyl : ∀ k, μ k {η | ∀ e ∈ E.image (-w +ᵥ ·), η e = ω (w +ᵥ e)} =
        μ k {η | ∀ e ∈ E, η e = ω e} := fun k => by
      rw [← hpre]
      exact VAddInvariantMeasure.measure_preimage_vadd _
        (SymbolicDynamics.FullShift.measurableSet_cylinder E ω)
    rw [Measure.map_apply (measurable_const_vadd w)
      (SymbolicDynamics.FullShift.measurableSet_cylinder E ω), hpre]
    exact tendsto_nhds_unique ((hν _ _).congr hcyl) (hν E ω)
  rw [← Measure.map_apply (measurable_const_vadd w) hA, hmap]

end TauCeti
