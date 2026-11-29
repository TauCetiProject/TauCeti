/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Gibbs.Dimer.Lozenge

/-!
# Translations, rotation and limits of lozenge Gibbs measures

A permutation `π` of the edges of the triangular lattice that carries faces to faces (there is a
permutation `σ` of the faces with `π e ∈ (σ f).edges ↔ e ∈ f.edges`) acts on configurations by
`ω ↦ ω ∘ π⁻¹`, whose edge set is the image under `π` of the edge set of `ω`. It carries plane
tilings to plane tilings, cylinders to cylinders and the windows of the cylinder identities to
windows, so it carries lozenge Gibbs measures to lozenge Gibbs measures
(`TauCeti.IsLozengeGibbs.map_edgePermConfig`). The translations and the rotation `ρ` of order
three are such permutations (`TauCeti.IsLozengeGibbs.map_vadd`, `TauCeti.IsLozengeGibbs.map_rot`).

A measure whose cylinder masses are the limits of those of lozenge Gibbs measures is lozenge
Gibbs (`TauCeti.isLozengeGibbs_of_tendsto`): the empty cylinder gives mass one, the cylinder
identities pass to the limit, and the configurations that are not plane tilings are covered by the
countably many cylinders on the three edges of a face that do not have exactly one edge there,
each null for every lozenge Gibbs measure.

## Main statements

* `TauCeti.IsLozengeGibbs.map_edgePermConfig`: lozenge Gibbs measures are preserved by the
  permutations of the edges that carry faces to faces.
* `TauCeti.IsLozengeGibbs.map_vadd`, `TauCeti.IsLozengeGibbs.map_rot`: they are preserved by the
  translations and by `ρ`.
* `TauCeti.isLozengeGibbs_of_tendsto`: they are preserved by limits of cylinder probabilities.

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

/-- A plane tiling is a set of edges meeting every face in exactly one edge. -/
private theorem isTiling_univ_iff' {M : Set TriEdge} :
    IsTiling univ M ↔ ∀ f : TriFace, ∃! e, e ∈ M ∧ e ∈ f.edges := by
  rw [isTiling_def]
  simp

/-- A permutation of the edges carrying faces to faces carries plane tilings to plane tilings. -/
theorem isTiling_univ_image_iff {π : Equiv.Perm TriEdge} {σ : Equiv.Perm TriFace}
    (hπσ : ∀ e f, π e ∈ (σ f).edges ↔ e ∈ f.edges) {M : Set TriEdge} :
    IsTiling univ (π '' M) ↔ IsTiling univ M := by
  rw [isTiling_univ_iff', isTiling_univ_iff', ← σ.forall_congr_right]
  refine forall_congr' fun f => ?_
  rw [← π.existsUnique_congr_right]
  simp [hπσ]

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
    · have := (htile (ω ∘ π)).1
      simpa using (htile (ω ∘ π)).1 (by simpa using hω)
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

/-! ### Limits of cylinder probabilities -/

/-- The configurations that meet a face `f` in other than exactly one edge lie in the cylinder on
the three edges of `f` of a pattern `p` with other than exactly one edge. -/
private theorem setOf_not_isTiling_subset :
    {ω : TriEdge → Bool | ¬ IsTiling univ {e | ω e = true}} ⊆
      ⋃ (f : TriFace) (p : Fin 3 → Bool) (_ : ¬ ∃! k, p k = true),
        {η | ∀ e ∈ f.edges, η e = p e.k} := by
  intro ω hω
  rw [mem_ofPred_eq, isTiling_univ_iff', not_forall] at hω
  obtain ⟨f, hf⟩ := hω
  refine mem_iUnion.2 ⟨f, mem_iUnion.2 ⟨fun k => ω (f.edge k), mem_iUnion.2 ⟨fun h' => hf ?_,
    fun e he => ?_⟩⟩⟩
  · exact (TriFace.existsUnique_mem_edges_iff f _).2 h'
  · simp only
    rw [TriFace.mem_edges_iff_edge_eq.1 he]

/-- A cylinder on the three edges of a face of a pattern with other than exactly one edge
contains no plane tiling, so it is null for every lozenge Gibbs measure. -/
private theorem IsLozengeGibbs.measure_cylinder_face {μ : Measure (TriEdge → Bool)}
    (h : IsLozengeGibbs μ) (f : TriFace) {p : Fin 3 → Bool} (hp : ¬ ∃! k, p k = true) :
    μ {η | ∀ e ∈ f.edges, η e = p e.k} = 0 := by
  refine measure_mono_null (fun η hη => ?_) h.measure_setOf_not_isTiling
  intro hηt
  apply hp
  have hk : ∀ k, η (f.edge k) = p k := fun k => by
    simpa using hη _ (f.edge_mem_edges k)
  have := (TriFace.existsUnique_mem_edges_iff f _).1 (hηt.existsUnique (mem_univ f))
  simpa [hk] using this

/-- **Lozenge Gibbs measures are preserved by limits of cylinder probabilities**: if the masses of
all cylinders under lozenge Gibbs measures `μ k` converge to their masses under `ν`, then `ν` is
lozenge Gibbs. -/
theorem isLozengeGibbs_of_tendsto {μ : ℕ → Measure (TriEdge → Bool)}
    (hμ : ∀ k, IsLozengeGibbs (μ k)) {ν : Measure (TriEdge → Bool)}
    (hν : ∀ (E : Finset TriEdge) (ω : TriEdge → Bool),
      Tendsto (fun k => μ k {η | ∀ e ∈ E, η e = ω e}) atTop (𝓝 (ν {η | ∀ e ∈ E, η e = ω e}))) :
    IsLozengeGibbs ν := by
  refine isLozengeGibbs_iff.2 ⟨⟨?_⟩, ?_, fun F E ω ω' hω hω' hF hE => ?_⟩
  · have h₁ := hν ∅ (fun _ => true)
    simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, ofPred_true] at h₁
    have : (fun k => μ k univ) = fun _ => 1 := funext fun k =>
      (hμ k).isProbabilityMeasure.measure_univ
    rw [this] at h₁
    exact tendsto_nhds_unique h₁ tendsto_const_nhds
  · refine measure_mono_null setOf_not_isTiling_subset ?_
    refine measure_iUnion_null fun f => measure_iUnion_null fun p =>
      measure_iUnion_null fun hp => ?_
    have h₀ := hν f.edges fun e => p e.k
    simp only [(hμ _).measure_cylinder_face f hp] at h₀
    exact tendsto_nhds_unique h₀ tendsto_const_nhds
  · refine tendsto_nhds_unique (hν E ω) ?_
    simp only [(hμ _).cylinder hω hω' hF hE]
    exact hν E ω'

end TauCeti
