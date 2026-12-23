/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import Mathlib.Analysis.Normed.Module.ContinuousInverse
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Smooth right and left inverses of vector bundle maps, and splittings of short exact sequences

A smooth bundle map with a continuous linear right inverse in every fibre admits a smooth
family of right inverses, and one with a continuous linear left inverse in every fibre admits a
smooth family of left inverses. The continuous precursors are
`ContinuousOn.exists_continuousOn_clm_bundle_rightInverse`,
`Continuous.exists_continuous_clm_bundle_rightInverse` and their versions for left inverses.

Local inverses are corrected in the target (for left inverses, the source) endomorphism bundle. This
step is `ContMDiffOn.exists_mem_nhds_clm_bundle_rightInverse`, respectively
`ContMDiffOn.exists_mem_nhds_clm_bundle_leftInverse`; it holds over manifolds of any dimension and
without a partition of unity.
`exists_contMDiffSection_forall_mem_convex_of_local` then glues them in the affine space of
right (left) inverses. A right inverse identifies a smooth quotient with a smooth complement
of its kernel, and composing a left inverse with the map gives a smooth projection onto its image, a
smooth subbundle.

A short exact sequence `0 → E → W → X → 0` of smooth vector bundles of finite rank
(`TauCeti.BundleShortExact`) therefore splits smoothly
(`TauCeti.BundleShortExact.exists_splitting`).
-/

public noncomputable section
open Bundle Set Filter Module Topology ContinuousLinearMap
open scoped Manifold ContDiff

section Local

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {I : ModelWithCorners 𝕜 EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F G : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {n : WithTop ℕ∞}
  {E W : B → Type*}
  [∀ x, AddCommGroup (E x)] [∀ x, Module 𝕜 (E x)] [∀ x, TopologicalSpace (E x)]
  [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul 𝕜 (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle 𝕜 F E]
  [ContMDiffVectorBundle n F E I]
  [∀ x, AddCommGroup (W x)] [∀ x, Module 𝕜 (W x)] [∀ x, TopologicalSpace (W x)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul 𝕜 (W x)]
  [TopologicalSpace (TotalSpace G W)] [FiberBundle G W] [VectorBundle 𝕜 G W]
  [ContMDiffVectorBundle n G W I]

/-- **Local right inverses.** Let `p x : E x → W x` be a family of fibre maps that is `C^n` on a
neighbourhood `s` of `x₀`, and let `p x₀` have a continuous linear right inverse. Then on a smaller
neighbourhood of `x₀` the maps `p x` have right inverses that depend `C^n` on `x`. -/
theorem ContMDiffOn.exists_mem_nhds_clm_bundle_rightInverse [CompleteSpace G]
    {p : ∀ x, E x →L[𝕜] W x} {s : Set B} {x₀ : B}
    (hp : ContMDiffOn I (I.prod 𝓘(𝕜, F →L[𝕜] G)) n
      (fun x ↦ TotalSpace.mk' (F →L[𝕜] G) (E := fun x ↦ E x →L[𝕜] W x) x (p x)) s)
    (hs : s ∈ 𝓝 x₀) (h : (p x₀).HasRightInverse) :
    ∃ t ∈ 𝓝 x₀, t ⊆ s ∧ ∃ r : ∀ x, W x →L[𝕜] E x,
      ContMDiffOn I (I.prod 𝓘(𝕜, G →L[𝕜] F)) n
        (fun x ↦ TotalSpace.mk' (G →L[𝕜] F) (E := fun x ↦ W x →L[𝕜] E x) x (r x)) t ∧
      ∀ x ∈ t, (p x).comp (r x) = ContinuousLinearMap.id 𝕜 (W x) := by
  let l := FiberBundle.extend (G →L[𝕜] F) (E := fun x ↦ W x →L[𝕜] E x) h.rightInverse
  obtain ⟨U, hU, hl⟩ := FiberBundle.exists_contMDiffOn_extend (I := I) (k := n)
    (G →L[𝕜] F) (V := fun x ↦ W x →L[𝕜] E x) h.rightInverse
  have hpl : ContMDiffOn I (I.prod 𝓘(𝕜, G →L[𝕜] G)) n
      (fun x ↦ TotalSpace.mk' (G →L[𝕜] G) (E := fun x ↦ W x →L[𝕜] W x) x ((p x).comp (l x)))
      (U ∩ s) :=
    fun x hx ↦ ((hp x hx.2).mono inter_subset_right).clm_bundle_comp
      ((hl x hx.1).mono inter_subset_left)
  have hid : (p x₀).comp (l x₀) = ContinuousLinearEquiv.refl 𝕜 (W x₀) := by
    apply ContinuousLinearMap.ext
    intro v
    simp [l, FiberBundle.extend_apply_self, h.rightInverse_rightInverse v]
  -- Near `x₀` the endomorphism `p x ∘ l x` is invertible, and its inverse corrects `l x`.
  obtain ⟨A, hA, hAU, hAi, hAs⟩ := hpl.exists_mem_nhds_clm_bundle_inverse (inter_mem hU hs)
    (hid ▸ ContinuousLinearMap.isInvertible_equiv)
  refine ⟨A, hA, hAU.trans inter_subset_right, fun x ↦ (l x).comp ((p x).comp (l x)).inverse,
    fun x hx ↦ ((hl x (hAU hx).1).mono (hAU.trans inter_subset_left)).clm_bundle_comp (hAs x hx),
    fun x hx ↦ ?_⟩
  rw [← ContinuousLinearMap.comp_assoc]
  exact (hAi x hx).self_comp_inverse

/-- **Local left inverses.** Let `i x : E x → W x` be a family of fibre maps that is `C^n` on a
neighbourhood `s` of `x₀`, and let `i x₀` have a continuous linear left inverse. Then on a smaller
neighbourhood of `x₀` the maps `i x` have left inverses that depend `C^n` on `x`. -/
theorem ContMDiffOn.exists_mem_nhds_clm_bundle_leftInverse [CompleteSpace F]
    {i : ∀ x, E x →L[𝕜] W x} {s : Set B} {x₀ : B}
    (hi : ContMDiffOn I (I.prod 𝓘(𝕜, F →L[𝕜] G)) n
      (fun x ↦ TotalSpace.mk' (F →L[𝕜] G) (E := fun x ↦ E x →L[𝕜] W x) x (i x)) s)
    (hs : s ∈ 𝓝 x₀) (h : (i x₀).HasLeftInverse) :
    ∃ t ∈ 𝓝 x₀, t ⊆ s ∧ ∃ r : ∀ x, W x →L[𝕜] E x,
      ContMDiffOn I (I.prod 𝓘(𝕜, G →L[𝕜] F)) n
        (fun x ↦ TotalSpace.mk' (G →L[𝕜] F) (E := fun x ↦ W x →L[𝕜] E x) x (r x)) t ∧
      ∀ x ∈ t, (r x).comp (i x) = ContinuousLinearMap.id 𝕜 (E x) := by
  let l := FiberBundle.extend (G →L[𝕜] F) (E := fun x ↦ W x →L[𝕜] E x) h.leftInverse
  obtain ⟨U, hU, hl⟩ := FiberBundle.exists_contMDiffOn_extend (I := I) (k := n)
    (G →L[𝕜] F) (V := fun x ↦ W x →L[𝕜] E x) h.leftInverse
  have hli : ContMDiffOn I (I.prod 𝓘(𝕜, F →L[𝕜] F)) n
      (fun x ↦ TotalSpace.mk' (F →L[𝕜] F) (E := fun x ↦ E x →L[𝕜] E x) x ((l x).comp (i x)))
      (U ∩ s) :=
    fun x hx ↦ ((hl x hx.1).mono inter_subset_left).clm_bundle_comp
      ((hi x hx.2).mono inter_subset_right)
  have hid : (l x₀).comp (i x₀) = ContinuousLinearEquiv.refl 𝕜 (E x₀) := by
    apply ContinuousLinearMap.ext
    intro v
    simp [l, FiberBundle.extend_apply_self, h.leftInverse_leftInverse v]
  -- Near `x₀` the endomorphism `l x ∘ i x` is invertible, and its inverse corrects `l x`.
  obtain ⟨A, hA, hAU, hAi, hAs⟩ := hli.exists_mem_nhds_clm_bundle_inverse (inter_mem hU hs)
    (hid ▸ ContinuousLinearMap.isInvertible_equiv)
  refine ⟨A, hA, hAU.trans inter_subset_right, fun x ↦ ((l x).comp (i x)).inverse.comp (l x),
    fun x hx ↦ (hAs x hx).clm_bundle_comp ((hl x (hAU hx).1).mono (hAU.trans inter_subset_left)),
    fun x hx ↦ ?_⟩
  rw [ContinuousLinearMap.comp_assoc]
  exact (hAi x hx).inverse_comp_self

end Local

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
  obtain ⟨A, hA, -, s, hs, hps⟩ :=
    hp.contMDiffOn.exists_mem_nhds_clm_bundle_rightInverse univ_mem (h x₀)
  exact ⟨A, hA, s, hs, hps⟩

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
  obtain ⟨A, hA, -, r, hr, hri⟩ :=
    hi.contMDiffOn.exists_mem_nhds_clm_bundle_leftInverse univ_mem (h x₀)
  exact ⟨A, hA, r, hr, hri⟩

namespace TauCeti

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {X : B → Type*} [∀ x, AddCommGroup (X x)] [∀ x, Module ℝ (X x)] [∀ x, TopologicalSpace (X x)]
  [∀ x, IsTopologicalAddGroup (X x)] [∀ x, ContinuousSMul ℝ (X x)]
  [TopologicalSpace (TotalSpace H X)] [FiberBundle H X] [VectorBundle ℝ H X]

variable (I F G H) in
/-- **Short exact sequences of vector bundles.** The fibrewise linear maps `i : E → W` and
`p : W → X` between real vector bundles over a manifold are `C^n` and form a short exact sequence
`0 → E x → W x → X x → 0` in every fibre. -/
structure BundleShortExact (n : WithTop ℕ∞) (i : ∀ x, E x →L[ℝ] W x) (p : ∀ x, W x →L[ℝ] X x) :
    Prop where
  /-- The first map is `C^n`. -/
  contMDiff_left : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] G)) n fun x ↦
    TotalSpace.mk' (F →L[ℝ] G) (E := fun x ↦ E x →L[ℝ] W x) x (i x)
  /-- The second map is `C^n`. -/
  contMDiff_right : ContMDiff I (I.prod 𝓘(ℝ, G →L[ℝ] H)) n fun x ↦
    TotalSpace.mk' (G →L[ℝ] H) (E := fun x ↦ W x →L[ℝ] X x) x (p x)
  /-- The first map is injective in every fibre. -/
  injective : ∀ x, Function.Injective (i x)
  /-- The sequence is exact in every fibre. -/
  exact : ∀ x, Function.Exact (i x) (p x)
  /-- The second map is surjective in every fibre. -/
  surjective : ∀ x, Function.Surjective (p x)

/-- **Smooth splittings of short exact sequences.** A short exact sequence `0 → E → W → X → 0` of
smooth vector bundles of finite rank over a manifold, with smooth maps `i` and `p`, splits
smoothly: there are smooth fibrewise linear maps `r : W → E` and `s : X → W` with `r i = 1`,
`p s = 1` and `i r + s p = 1`. -/
theorem BundleShortExact.exists_splitting [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    [FiniteDimensional ℝ H] [ContMDiffVectorBundle n H X I]
    {i : ∀ x, E x →L[ℝ] W x} {p : ∀ x, W x →L[ℝ] X x} (hS : BundleShortExact I F G H n i p) :
    ∃ (r : ∀ x, W x →L[ℝ] E x) (s : ∀ x, X x →L[ℝ] W x),
      ContMDiff I (I.prod 𝓘(ℝ, G →L[ℝ] F)) n
        (fun x ↦ TotalSpace.mk' (G →L[ℝ] F) (E := fun x ↦ W x →L[ℝ] E x) x (r x)) ∧
      ContMDiff I (I.prod 𝓘(ℝ, H →L[ℝ] G)) n
        (fun x ↦ TotalSpace.mk' (H →L[ℝ] G) (E := fun x ↦ X x →L[ℝ] W x) x (s x)) ∧
      (∀ x, (r x).comp (i x) = ContinuousLinearMap.id ℝ (E x)) ∧
      (∀ x, (p x).comp (s x) = ContinuousLinearMap.id ℝ (X x)) ∧
      ∀ x, (i x).comp (r x) + (s x).comp (p x) = ContinuousLinearMap.id ℝ (W x) := by
  have (x : B) : FiniteDimensional ℝ (W x) := VectorBundle.finiteDimensional ℝ G W x
  have (x : B) : T2Space (W x) := FiberBundle.t2Space G W x
  have (x : B) : FiniteDimensional ℝ (X x) := VectorBundle.finiteDimensional ℝ H X x
  have (x : B) : T2Space (X x) := FiberBundle.t2Space H X x
  obtain ⟨s, hs, hps⟩ := hS.contMDiff_right.exists_contMDiff_clm_bundle_rightInverse fun x ↦
    HasRightInverse.of_surjective_of_finiteDimensional (hS.surjective x)
  obtain ⟨r, hr, hri⟩ := hS.contMDiff_left.exists_contMDiff_clm_bundle_leftInverse fun x ↦
    HasLeftInverse.of_injective_of_finiteDimensional (hS.injective x)
  have hps' (x : B) (v : X x) : p x (s x v) = v := DFunLike.congr_fun (hps x) v
  have hri' (x : B) (v : E x) : r x (i x v) = v := DFunLike.congr_fun (hri x) v
  -- Correct `r` by the projection `1 - s p` onto the kernel of `p`.
  refine ⟨fun x ↦ (r x).comp (ContinuousLinearMap.id ℝ (W x) - (s x).comp (p x)), s, ?_, hs,
    fun x ↦ ContinuousLinearMap.ext fun v ↦ ?_, hps, fun x ↦ ContinuousLinearMap.ext fun w ↦ ?_⟩
  · refine (hr.sub_section (hr.clm_bundle_comp
      (hs.clm_bundle_comp hS.contMDiff_right))).congr fun x ↦ ?_
    simp [ContinuousLinearMap.comp_sub]
  · simp [(hS.exact x).apply_apply_eq_zero, hri']
  · obtain ⟨v, hv⟩ := (hS.exact x (w - s x (p x w))).1 (by rw [map_sub, hps', sub_self])
    have hrv : r x (w - s x (p x w)) = v := by rw [← hv, hri']
    simp only [ContinuousLinearMap.comp_apply, add_apply, sub_apply, ContinuousLinearMap.id_apply,
      hrv, hv, sub_add_cancel]

end TauCeti
