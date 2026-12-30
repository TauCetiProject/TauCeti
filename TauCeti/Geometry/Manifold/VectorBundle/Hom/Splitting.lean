/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import Mathlib.Analysis.Normed.Module.ContinuousInverse
import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Geometry.Manifold.VectorBundle.Hom.LeftInverse

/-!
# Smooth one-sided inverses of vector bundle maps, and splittings of short exact sequences

A smooth bundle map with a continuous linear right inverse in every fibre admits a smooth
family of right inverses. The continuous precursors are
`ContinuousOn.exists_continuousOn_clm_bundle_rightInverse` and
`Continuous.exists_continuous_clm_bundle_rightInverse`.

Local inverses are corrected in the target endomorphism bundle.
`exists_contMDiffSection_forall_mem_convex_of_local` then glues them in the affine space of
right inverses. Such a right inverse identifies a smooth quotient with a smooth complement
of its kernel. Dually, a smooth bundle map with a continuous linear left inverse in every fibre
admits a smooth family of left inverses (`ContMDiff.exists_contMDiff_clm_bundle_leftInverse`), so
that every smooth family of linear maps out of its source factors through it.

A short exact sequence `0 → E → W → X → 0` of smooth vector bundles of finite rank
(`TauCeti.BundleShortExact`) therefore splits smoothly
(`TauCeti.BundleShortExact.exists_splitting`): for a smooth right inverse `s` of the map
`p : W → X`, the projection `1 - s p` onto the kernel of `p` factors through `i : E → W`, and the
factor `W → E` is smooth because `i` reflects smoothness (`ContMDiffAt.of_clm_bundle_comp`).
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
/-- A family of endomorphisms, smooth on a neighbourhood `U` of `x₀` and the identity at `x₀`, is
invertible near `x₀`, and its inverses form a smooth family there. -/
private theorem exists_mem_nhds_subset_forall_isInvertible_contMDiffOn_inverse [CompleteSpace F]
    {Q : ∀ x, E x →L[ℝ] E x} {U : Set B} {x₀ : B} (hU : U ∈ 𝓝 x₀)
    (hQ : ContMDiffOn I (I.prod 𝓘(ℝ, F →L[ℝ] F)) n
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun x ↦ E x →L[ℝ] E x) x (Q x)) U)
    (h₀ : Q x₀ = ContinuousLinearMap.id ℝ (E x₀)) :
    ∃ A ∈ 𝓝 x₀, A ⊆ U ∧ (∀ x ∈ A, (Q x).IsInvertible) ∧
      ContMDiffOn I (I.prod 𝓘(ℝ, F →L[ℝ] F)) n
        (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun x ↦ E x →L[ℝ] E x) x (Q x).inverse) A := by
  have hInv₀ : (Q x₀).IsInvertible := by
    rw [h₀, ← ContinuousLinearEquiv.coe_refl]
    exact ContinuousLinearMap.isInvertible_equiv
  exact ⟨U ∩ {x | (Q x).IsInvertible},
    inter_mem hU ((hQ.continuousOn.continuousAt hU).eventually_clm_bundle_isInvertible hInv₀),
    inter_subset_left, fun _ hx ↦ hx.2,
    fun x hx ↦ ((hQ x hx.1).clm_bundle_inverse hx.2).mono inter_subset_left⟩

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
  obtain ⟨A, hA, hAU, hinv, hAinv⟩ :=
    exists_mem_nhds_subset_forall_isInvertible_contMDiffOn_inverse hU hpr hid
  refine ⟨A, hA, fun x ↦ (r x).comp ((p x).comp (r x)).inverse,
    fun x hx ↦ ((hr x (hAU hx)).mono hAU).clm_bundle_comp (hAinv x hx), fun x hx ↦ ?_⟩
  -- Read membership in the affine fibre as the right-inverse equation.
  change (p x).comp ((r x).comp ((p x).comp (r x)).inverse) = _
  rw [← ContinuousLinearMap.comp_assoc]
  exact (hinv x hx).self_comp_inverse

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
  let P := FiberBundle.extend (G →L[ℝ] F) (E := V) (h x₀).leftInverse
  obtain ⟨U, hU, hP⟩ := FiberBundle.exists_contMDiffOn_extend (I := I) (k := n)
    (G →L[ℝ] F) (V := fun x ↦ W x →L[ℝ] E x) (h x₀).leftInverse
  have hPi : ContMDiffOn I (I.prod 𝓘(ℝ, F →L[ℝ] F)) n
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun x ↦ E x →L[ℝ] E x) x ((P x).comp (i x))) U :=
    fun x hx ↦ (hP x hx).clm_bundle_comp (hi.contMDiffOn x hx)
  have hid : (P x₀).comp (i x₀) = ContinuousLinearMap.id ℝ (E x₀) := by
    apply ContinuousLinearMap.ext
    intro v
    simp [P, FiberBundle.extend_apply_self, (h x₀).leftInverse_leftInverse v]
  obtain ⟨A, hA, hAU, hinv, hAinv⟩ :=
    exists_mem_nhds_subset_forall_isInvertible_contMDiffOn_inverse hU hPi hid
  refine ⟨A, hA, fun x ↦ ((P x).comp (i x)).inverse.comp (P x),
    fun x hx ↦ (hAinv x hx).clm_bundle_comp ((hP x (hAU hx)).mono hAU), fun x hx ↦ ?_⟩
  -- Read membership in the affine fibre as the left-inverse equation.
  change (((P x).comp (i x)).inverse.comp (P x)).comp (i x) = _
  rw [ContinuousLinearMap.comp_assoc]
  exact (hinv x hx).inverse_comp_self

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

omit [ContMDiffVectorBundle n F E I] in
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
  have := FiniteDimensional.completeSpace ℝ F
  have hps' (x : B) (v : X x) : p x (s x v) = v := DFunLike.congr_fun (hps x) v
  have hi (x : B) : (i x).HasLeftInverse :=
    HasLeftInverse.of_injective_of_finiteDimensional (hS.injective x)
  -- The projection `1 - s p` onto the kernel of `p` factors through `i`.
  let r (x : B) : W x →L[ℝ] E x :=
    (hi x).leftInverse.comp (ContinuousLinearMap.id ℝ (W x) - (s x).comp (p x))
  have hir (x : B) (w : W x) : i x (r x w) = w - s x (p x w) := by
    obtain ⟨v, hv⟩ := (hS.exact x (w - s x (p x w))).1 (by rw [map_sub, hps', sub_self])
    simp only [r, ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply, ← hv,
      (hi x).leftInverse_leftInverse v]
  refine ⟨r, s, fun x ↦ ?_, hs, fun x ↦ ContinuousLinearMap.ext fun v ↦ ?_, hps,
    fun x ↦ ContinuousLinearMap.ext fun w ↦ by simp [hir]⟩
  · refine (hS.contMDiff_left x).of_clm_bundle_comp (((contMDiff_id_endomorphism x).sub_section
      ((hs x).clm_bundle_comp (hS.contMDiff_right x))).congr_of_eventuallyEq
        (.of_forall fun y ↦ congrArg (TotalSpace.mk y) (ContinuousLinearMap.ext (hir y)))) (hi x)
  · simp [r, (hS.exact x).apply_apply_eq_zero, (hi x).leftInverse_leftInverse v]

end TauCeti
