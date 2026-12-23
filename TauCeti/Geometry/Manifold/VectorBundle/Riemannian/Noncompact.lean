/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Cone
import TauCeti.Geometry.Manifold.VectorBundle.Section.Neighborhood
import TauCeti.Topology.FiberBundle.Trivialization

/-!
# The metric cone on a noncompact base

Consider a real vector bundle over a finite-dimensional Hausdorff manifold, at any
differentiability order up to smooth. In the compact derivative topology a neighbourhood of
a metric allows arbitrary changes of its value at a point sufficiently far out. Thus on a
noncompact base the metric cone of a positive-rank bundle has empty interior. For a covering
frame system it is even nowhere dense. Every neighbourhood of a metric admits a section
negative definite at some point, whereas limits of metrics are positive semidefinite everywhere.

For covering frames on any bundle admitting a metric, the closure consists exactly of the
positive semidefinite sections. Adding a small positive multiple of a fixed metric approximates
such a section by metrics. For a nonempty cone in finite positive rank, openness characterizes
compactness of the base. The rank restriction matters because every form on a zero-dimensional
fibre is positive definite.
-/

public noncomputable section

open Bundle Filter Set TopologicalSpace Topology
open scoped ContDiff Manifold

namespace TauCeti.Manifold

variable
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {n : ℕ∞ω}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB n B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle n F V IB]
  {ι : Type*}
  (e : ι → Trivialization (symmetricBilinearMaps ℝ F ℝ)
    (π (symmetricBilinearMaps ℝ F ℝ) (fun x ↦ symmetricBilinearMaps ℝ (V x) ℝ)))
  [∀ i, MemTrivializationAtlas (e i)]
  (U : ι → Opens B) (hU : ∀ i, (U i : Set B) ⊆ (e i).baseSet)

/-- If there is a positive-definite section, the closure of the metric cone in the compact
derivative topology of a covering frame system consists of the positive semidefinite sections. -/
theorem closure_positiveDefiniteSymmetricSections_frameTopology
    (hcover : ∀ x, ∃ i, x ∈ U i) (hne : (positiveDefiniteSymmetricSections IB n F V).Nonempty) :
    let _ := ContMDiffSection.frameTopology (I := IB) (n := n) e U hU
    closure (positiveDefiniteSymmetricSections IB n F V) =
      {σ | ∀ x v, 0 ≤ (σ x : V x →L[ℝ] V x →L[ℝ] ℝ) v v} := by
  intro _
  ext σ
  constructor
  · intro hσ x v
    have := VectorBundle.continuousSMul ℝ F V x
    have hc := ContMDiffSection.continuous_eval_const (I := IB) (n := n) e U hU hcover x
    have heval := ((continuous_subtypeVal.comp hc).eval_const v).eval_const v
    refine le_on_closure (fun τ hτ ↦ ?_) continuousOn_const heval.continuousOn hσ
    by_cases hv : v = 0
    · simp [hv]
    exact ((mem_positiveDefiniteSymmetricSections τ).1 hτ x v hv).le
  · intro hσ
    obtain ⟨g, hg⟩ := hne
    let := ContMDiffSection.isTopologicalAddGroup_frameTopology (I := IB) (n := n) e U hU
    let := ContMDiffSection.continuousSMul_frameTopology (I := IB) (n := n) e U hU
    have hc : Continuous (fun r : ℝ ↦ σ + r • g) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have ht : Tendsto (fun r : ℝ ↦ σ + r • g) (𝓝[>] 0) (𝓝 σ) := by
      simpa only [zero_smul ℝ g, add_zero σ] using (hc.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    refine mem_closure_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    refine (mem_positiveDefiniteSymmetricSections _).2 fun x v hv ↦ ?_
    simp only [ContMDiffSection.coe_add, ContMDiffSection.coe_smul, Pi.add_apply,
      Pi.smul_apply, Submodule.coe_add, Submodule.coe_smul_of_tower]
    exact add_pos_of_nonneg_of_pos (hσ x v)
      (mul_pos (mem_Ioi.mp hr) ((mem_positiveDefiniteSymmetricSections _).1 hg x v hv))

variable [FiniteDimensional ℝ EB] [T2Space B] [ENat.LEInfty n] [Nontrivial F]

/-- On a noncompact manifold the metric cone of a positive-rank bundle has empty interior
in the compact derivative topology, even for a family of frames which does not cover. -/
theorem interior_positiveDefiniteSymmetricSections_eq_empty [NoncompactSpace B] :
    let _ := ContMDiffSection.frameTopology (I := IB) (n := n) e U hU
    interior (positiveDefiniteSymmetricSections IB n F V) = ∅ := by
  intro _
  refine ContMDiffSection.interior_eq_empty_of_forall_not_surjOn_eval e U hU fun x hx ↦ ?_
  obtain ⟨τ, hτ, heq⟩ := hx (mem_univ 0)
  have : Nontrivial (V x) := (VectorBundle.continuousLinearEquivAt ℝ F V x).toEquiv.nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : V x)
  simpa [heq] using (mem_positiveDefiniteSymmetricSections _).1 hτ x v hv

/-- With covering frames on a noncompact base, even the closure of the metric cone of a
positive-rank bundle has empty interior. -/
theorem isNowhereDense_positiveDefiniteSymmetricSections_frameTopology [NoncompactSpace B]
    (hcover : ∀ x, ∃ i, x ∈ U i) :
    let _ := ContMDiffSection.frameTopology (I := IB) (n := n) e U hU
    IsNowhereDense (positiveDefiniteSymmetricSections IB n F V) := by
  intro _
  rcases (positiveDefiniteSymmetricSections IB n F V).eq_empty_or_nonempty with h | h
  · rw [h]
    exact isNowhereDense_empty
  rw [IsNowhereDense, closure_positiveDefiniteSymmetricSections_frameTopology e U hU hcover h]
  obtain ⟨g, hg⟩ := h
  refine ContMDiffSection.interior_eq_empty_of_forall_not_surjOn_eval e U hU fun x hx ↦ ?_
  obtain ⟨τ, hτ, heq⟩ := hx (mem_univ (-g x))
  have : Nontrivial (V x) := (VectorBundle.continuousLinearEquivAt ℝ F V x).toEquiv.nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : V x)
  exact ((mem_positiveDefiniteSymmetricSections _).1 hg x v hv).not_ge
    (by simpa [heq] using hτ x v)

omit [Nontrivial F] in
/-- For a finite-rank bundle admitting a metric, the metric cone is open in the compact
derivative topology of covering frames exactly when the base is compact or the rank is zero. -/
theorem isOpen_positiveDefiniteSymmetricSections_frameTopology_iff [FiniteDimensional ℝ F]
    (hcover : ∀ x, ∃ i, x ∈ U i) (hne : (positiveDefiniteSymmetricSections IB n F V).Nonempty) :
    let _ := ContMDiffSection.frameTopology (I := IB) (n := n) e U hU
    IsOpen (positiveDefiniteSymmetricSections IB n F V) ↔ CompactSpace B ∨ Subsingleton F := by
  intro _
  constructor
  · intro hopen
    refine or_iff_not_imp_left.mpr fun h ↦ ?_
    by_contra! hF
    have := not_compactSpace_iff.mp h
    exact hne.ne_empty (hopen.interior_eq.symm.trans
      (interior_positiveDefiniteSymmetricSections_eq_empty e U hU))
  · rintro (hB | hF)
    · exact isOpen_positiveDefiniteSymmetricSections_frameTopology e U hU hcover
    · -- In rank zero there are no nonzero diagonal vectors to test.
      have hall : positiveDefiniteSymmetricSections IB n F V = univ := by
        refine eq_univ_of_forall fun σ ↦ (mem_positiveDefiniteSymmetricSections σ).2 ?_
        intro x v hv
        have := subsingleton_fiber_of_subsingleton F V x
        exact (hv (Subsingleton.elim _ _)).elim
      rw [hall]
      exact isOpen_univ

end TauCeti.Manifold
