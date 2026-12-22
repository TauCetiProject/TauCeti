/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Smooth right and left inverses of vector bundle maps

A smooth bundle map with a continuous linear right inverse in every fibre admits a smooth
family of right inverses, and one with a continuous linear left inverse in every fibre admits a
smooth family of left inverses. The continuous precursors are
`ContinuousOn.exists_continuousOn_clm_bundle_rightInverse`,
`Continuous.exists_continuous_clm_bundle_rightInverse` and their versions for left inverses.

Local inverses are corrected in the target (for left inverses, the source) endomorphism bundle.
`exists_contMDiffSection_forall_mem_convex_of_local` then glues them in the affine space of
right (left) inverses. A right inverse identifies a smooth quotient with a smooth complement
of its kernel, and a left inverse is a smooth projection onto a smooth subbundle.
-/

public noncomputable section
open Bundle Set Filter Module Topology ContinuousLinearMap
open scoped Manifold ContDiff

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {I : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold I ∞ B]
  [T2Space B] [SigmaCompactSpace B]
  {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ∞}
  {E W : B → Type*}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContMDiffVectorBundle n F E I]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)]
  [TopologicalSpace (TotalSpace G W)] [FiberBundle G W] [VectorBundle ℝ G W]
  [ContMDiffVectorBundle n G W I]

omit [FiniteDimensional ℝ EB] [IsManifold I ∞ B] [T2Space B] [SigmaCompactSpace B]
  [ContMDiffVectorBundle n F E I] in
/-- A smooth family of endomorphisms that is the identity at `x₀` is invertible near `x₀`, with
smooth inverses. -/
private theorem exists_mem_nhds_contMDiffOn_clm_bundle_inverse [CompleteSpace F]
    {φ : ∀ x, E x →L[ℝ] E x} {U : Set B} {x₀ : B} (hU : U ∈ 𝓝 x₀)
    (hφ : ContMDiffOn I (I.prod 𝓘(ℝ, F →L[ℝ] F)) n
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun x ↦ E x →L[ℝ] E x) x (φ x)) U)
    (h₀ : φ x₀ = ContinuousLinearMap.id ℝ (E x₀)) :
    ∃ A ∈ 𝓝 x₀, A ⊆ U ∧ (∀ x ∈ A, (φ x).IsInvertible) ∧
      ContMDiffOn I (I.prod 𝓘(ℝ, F →L[ℝ] F)) n
        (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun x ↦ E x →L[ℝ] E x) x (φ x).inverse) A := by
  have hInv₀ : (φ x₀).IsInvertible := by
    rw [h₀, ← ContinuousLinearEquiv.coe_refl]
    exact ContinuousLinearMap.isInvertible_equiv
  exact ⟨U ∩ {x | (φ x).IsInvertible}, inter_mem hU
    ((hφ.continuousOn.continuousAt hU).eventually_clm_bundle_isInvertible hInv₀),
    inter_subset_left, fun _ hx ↦ hx.2,
    fun x hx ↦ ((hφ x hx.1).clm_bundle_inverse hx.2).mono inter_subset_left⟩

/-- A smooth family of fibrewise split surjections admits a smooth family of right inverses. -/
theorem ContMDiff.exists_contMDiff_clm_bundle_rightInverse [CompleteSpace G]
    {p : ∀ x, E x →L[ℝ] W x}
    (hp : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] G)) n
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] G) (E := fun x ↦ E x →L[ℝ] W x) x (p x)))
    (h : ∀ x, (p x).HasRightInverse) :
    ∃ s : ∀ x, W x →L[ℝ] E x,
      ContMDiff I (I.prod 𝓘(ℝ, G →L[ℝ] F)) n
        (fun x ↦ TotalSpace.mk' (G →L[ℝ] F) (E := fun x ↦ W x →L[ℝ] E x) x (s x)) ∧
      ∀ x, (p x).comp (s x) = ContinuousLinearMap.id ℝ (W x) := by
  let V := fun x ↦ W x →L[ℝ] E x
  let t (x : B) : Set (V x) :=
    (ContinuousLinearMap.postcomp (W x) (p x)).toLinearMap ⁻¹' {ContinuousLinearMap.id ℝ (W x)}
  have ht (x : B) : Convex ℝ (t x) := (convex_singleton _).linear_preimage _
  suffices ∃ s : Cₛ^n⟮I; G →L[ℝ] F, V⟯, ∀ x, s x ∈ t x by
    obtain ⟨s, hs⟩ := this
    exact ⟨s, s.contMDiff, hs⟩
  refine exists_contMDiffSection_forall_mem_convex_of_local I V t ht fun x₀ ↦ ?_
  let r := FiberBundle.extend (G →L[ℝ] F) (E := V) (h x₀).rightInverse
  obtain ⟨U, hU, hr⟩ := FiberBundle.exists_contMDiffOn_extend (I := I) (k := n)
    (G →L[ℝ] F) (V := fun x ↦ W x →L[ℝ] E x) (h x₀).rightInverse
  have hpr : ContMDiffOn I (I.prod 𝓘(ℝ, G →L[ℝ] G)) n
      (fun x ↦ TotalSpace.mk' (G →L[ℝ] G) (E := fun x ↦ W x →L[ℝ] W x) x ((p x).comp (r x))) U :=
    fun x hx ↦ (hp.contMDiffOn x hx).clm_bundle_comp (hr x hx)
  have hid : (p x₀).comp (r x₀) = ContinuousLinearMap.id ℝ (W x₀) := by
    apply ContinuousLinearMap.ext
    intro v
    simp [r, FiberBundle.extend_apply_self, (h x₀).rightInverse_rightInverse v]
  obtain ⟨A, hA, hAU, hAi, hAs⟩ := exists_mem_nhds_contMDiffOn_clm_bundle_inverse hU hpr hid
  refine ⟨A, hA, fun x ↦ (r x).comp ((p x).comp (r x)).inverse,
    fun x hx ↦ ((hr x (hAU hx)).mono hAU).clm_bundle_comp (hAs x hx), fun x hx ↦ ?_⟩
  -- Read membership in the affine fibre as the right-inverse equation.
  change (p x).comp ((r x).comp ((p x).comp (r x)).inverse) = _
  rw [← ContinuousLinearMap.comp_assoc]
  exact (hAi x hx).self_comp_inverse

/-- A smooth family of fibrewise split injections admits a smooth family of left inverses. -/
theorem ContMDiff.exists_contMDiff_clm_bundle_leftInverse [CompleteSpace F]
    {i : ∀ x, E x →L[ℝ] W x}
    (hi : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] G)) n
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] G) (E := fun x ↦ E x →L[ℝ] W x) x (i x)))
    (h : ∀ x, (i x).HasLeftInverse) :
    ∃ r : ∀ x, W x →L[ℝ] E x,
      ContMDiff I (I.prod 𝓘(ℝ, G →L[ℝ] F)) n
        (fun x ↦ TotalSpace.mk' (G →L[ℝ] F) (E := fun x ↦ W x →L[ℝ] E x) x (r x)) ∧
      ∀ x, (r x).comp (i x) = ContinuousLinearMap.id ℝ (E x) := by
  let V := fun x ↦ W x →L[ℝ] E x
  let t (x : B) : Set (V x) :=
    (ContinuousLinearMap.precomp (E x) (i x)).toLinearMap ⁻¹' {ContinuousLinearMap.id ℝ (E x)}
  have ht (x : B) : Convex ℝ (t x) := (convex_singleton _).linear_preimage _
  suffices ∃ r : Cₛ^n⟮I; G →L[ℝ] F, V⟯, ∀ x, r x ∈ t x by
    obtain ⟨r, hr⟩ := this
    exact ⟨r, r.contMDiff, hr⟩
  refine exists_contMDiffSection_forall_mem_convex_of_local I V t ht fun x₀ ↦ ?_
  let l := FiberBundle.extend (G →L[ℝ] F) (E := V) (h x₀).leftInverse
  obtain ⟨U, hU, hl⟩ := FiberBundle.exists_contMDiffOn_extend (I := I) (k := n)
    (G →L[ℝ] F) (V := fun x ↦ W x →L[ℝ] E x) (h x₀).leftInverse
  have hli : ContMDiffOn I (I.prod 𝓘(ℝ, F →L[ℝ] F)) n
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun x ↦ E x →L[ℝ] E x) x ((l x).comp (i x))) U :=
    fun x hx ↦ (hl x hx).clm_bundle_comp (hi.contMDiffOn x hx)
  have hid : (l x₀).comp (i x₀) = ContinuousLinearMap.id ℝ (E x₀) := by
    apply ContinuousLinearMap.ext
    intro v
    simp [l, FiberBundle.extend_apply_self, (h x₀).leftInverse_leftInverse v]
  obtain ⟨A, hA, hAU, hAi, hAs⟩ := exists_mem_nhds_contMDiffOn_clm_bundle_inverse hU hli hid
  refine ⟨A, hA, fun x ↦ ((l x).comp (i x)).inverse.comp (l x),
    fun x hx ↦ (hAs x hx).clm_bundle_comp ((hl x (hAU hx)).mono hAU), fun x hx ↦ ?_⟩
  -- Read membership in the affine fibre as the left-inverse equation.
  change (((l x).comp (i x)).inverse.comp (l x)).comp (i x) = _
  rw [ContinuousLinearMap.comp_assoc]
  exact (hAi x hx).inverse_comp_self
