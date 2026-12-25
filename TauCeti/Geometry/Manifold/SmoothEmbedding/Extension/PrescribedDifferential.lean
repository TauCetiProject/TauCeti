/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import TauCeti.Geometry.Manifold.MFDeriv.ContinuousLinearMap
import TauCeti.Geometry.Manifold.PartitionOfUnity.MVFDeriv
import TauCeti.Geometry.Manifold.SmoothEmbedding.Extension.Basic

/-!
# Extensions from a closed submanifold with prescribed differential

Let `f : M → N` be a `C^n` embedding with closed image, `n ≠ 0`. A function `G` on `N` with
`G ∘ f = g` satisfies `dG ∘ df = dg`, so along the submanifold only the differential of `G` in the
normal directions is free. This file shows that it can be prescribed: given a `C^n` function
`g : M → F` and a `C^n` family of linear maps `A x : T_{f x} N → F` with `A x ∘ df = dg`, there is a
`C^n` function `G : N → F` with

`G (f x) = g x` and `dG (f x) = A x` for all `x`

(`TauCeti.SmoothEmbedding.exists_contMDiffMap_mvfderiv_eq`). For `g = 0`, `G` vanishes along the
submanifold with prescribed normal differential, so `dG` is injective on the normal spaces there
when `A` is.

**Proof.** Near a point of the submanifold there is a local retraction `r` onto it. Let `ψ` be a
chart of `N` and `Λ` the expression of `A` in it. Then `y ↦ g (r y) + Λ (r y) (ψ y - ψ (f (r y)))`
is a local solution. The local solutions are glued by a partition of unity; as they all have the
value `g x` at `f x`, the derivatives of the partition functions do not contribute to the
differential of the sum there (`SmoothPartitionOfUnity.mvfderiv_finsum_smul_eq`).
-/

public section

noncomputable section

open Set Function Topology Manifold Bundle
open scoped Manifold ContDiff

namespace TauCeti.SmoothEmbedding

variable {E E' F H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]
  [I.Boundaryless] [IsManifold J ∞ N] {n : ℕ∞}

omit [FiniteDimensional ℝ E'] [I.Boundaryless] [IsManifold J ∞ N] in
/-- Let `r` be a retraction with `r (f x) = x`, and `Λ x` a linear map with `Λ x ∘ dψ = A` at `f x`,
where `A ∘ df = dg` at `x`. Then `y ↦ g (r y) + Λ (r y) (ψ y - ψ (f (r y)))` has differential `A` at
`f x`: its second summand contributes `A - A ∘ d(f ∘ r)`, and the first `dg ∘ dr`. -/
private theorem mvfderiv_comp_retraction_add {f : M → N} {r : N → M} {g : M → F}
    {Λ : M → E' →L[ℝ] F} {ψ : N → E'} {x : M} (hrx : r (f x) = x)
    (hr : MDifferentiableAt J I r (f x)) (hf : MDifferentiableAt I J f x)
    (hg : MDifferentiableAt I 𝓘(ℝ, F) g x) (hΛ : MDifferentiableAt I 𝓘(ℝ, E' →L[ℝ] F) Λ x)
    (hψ : MDifferentiableAt J 𝓘(ℝ, E') ψ (f x)) {A : TangentSpace J (f x) →L[ℝ] F}
    (hΛA : ∀ v, Λ x (mvfderiv J ψ (f x) v) = A v)
    (hA : A.comp (mfderiv I J f x) = mvfderiv I g x) :
    mvfderiv J (fun y ↦ g (r y) + Λ (r y) (ψ y - ψ (f (r y)))) (f x) = A := by
  have hgr : MDifferentiableAt J 𝓘(ℝ, F) (fun y ↦ g (r y)) (f x) := hg.comp_of_eq (f x) hr hrx
  have hΛr : MDifferentiableAt J 𝓘(ℝ, E' →L[ℝ] F) (fun y ↦ Λ (r y)) (f x) :=
    hΛ.comp_of_eq (f x) hr hrx
  have hfr : MDifferentiableAt J J (fun y ↦ f (r y)) (f x) := hf.comp_of_eq (f x) hr hrx
  have hψr : MDifferentiableAt J 𝓘(ℝ, E') (fun y ↦ ψ (f (r y))) (f x) :=
    hψ.comp_of_eq (f x) hfr (congrArg f hrx)
  have hud : MDifferentiableAt J 𝓘(ℝ, E') (fun y ↦ ψ y - ψ (f (r y))) (f x) := hψ.sub hψr
  ext v
  -- The chain rule for `g ∘ r` and for `ψ ∘ f ∘ r` at `f x`, a fixed point of `f ∘ r`.
  have hgv : mvfderiv J (fun y ↦ g (r y)) (f x) v =
      A (mfderiv I J f x (mfderiv J I r (f x) v)) :=
    (mvfderiv_comp_apply_of_eq (f x) hg hr hrx v).trans (DFunLike.congr_fun hA _).symm
  have hψv : mvfderiv J (fun y ↦ ψ (f (r y))) (f x) v =
      mvfderiv J ψ (f x) (mfderiv I J f x (mfderiv J I r (f x) v)) :=
    (mvfderiv_comp_apply_of_eq (f x) hψ hfr (congrArg f hrx) v).trans
      (congrArg (mvfderiv J ψ (f x)) (mfderiv_comp_apply_of_eq (f x) hf hr hrx v))
  have hsub := mvfderiv_fun_sub hψ hψr
  rw [mvfderiv_fun_add hgr (hΛr.clm_apply hud), add_apply, mvfderiv_clm_apply hΛr hud, hsub]
  simp only [sub_apply, hrx, sub_self, map_zero, zero_add, map_sub, hΛA, hψv, hgv]
  abel

omit [FiniteDimensional ℝ E'] in
/-- The local extension: with a local retraction `r` onto the image and the chart `ψ` at `f x₀`,
the function `y ↦ g (r y) + Λ (r y) (ψ y - ψ (f (r y)))`, where `Λ` is the coordinate expression of
`A`, takes the value `g x` and has the differential `A x` at every `f x` in a neighbourhood of
`f x₀`. -/
private theorem exists_contMDiffOn_mvfderiv_eq (f : SmoothEmbedding I J n M N) (hn : n ≠ 0)
    {g : M → F} (hg : ContMDiff I 𝓘(ℝ, F) n g) {A : ∀ x, TangentSpace J (f x) →L[ℝ] F}
    (hA : ContMDiff I (J.prod 𝓘(ℝ, E' →L[ℝ] F)) n fun x ↦
      TotalSpace.mk' (E' →L[ℝ] F) (E := fun y : N ↦ TangentSpace J y →L[ℝ] Trivial N F y) (f x)
        (A x))
    (hAf : ∀ x, (A x).comp (mfderiv I J f x) = mvfderiv I g x) (x₀ : M) :
    ∃ W : Set N, IsOpen W ∧ f x₀ ∈ W ∧ ∃ G : N → F, ContMDiffOn J 𝓘(ℝ, F) n G W ∧
      ∀ x, f x ∈ W → G (f x) = g x ∧ mvfderiv J G (f x) = A x := by
  have hn' : (n : ℕ∞ω) ≠ 0 := by exact_mod_cast hn
  have : IsManifold J n N := .of_le (n := ∞) (by exact_mod_cast le_top)
  obtain ⟨V, hV, hxV, r, hr, hrf⟩ :=
    (f.isImmersion.isImmersionAt x₀).exists_contMDiffOn_retraction f.isEmbedding
  -- The chart `ψ` at `f x₀`, its domain `S`, and the coordinate expression `Λ` of `A` in it.
  let ψ : N → E' := extChartAt J (f x₀)
  let S : Set N := (chartAt H' (f x₀)).source
  have hS : IsOpen S := (chartAt H' (f x₀)).open_source
  have hψ : ContMDiffOn J 𝓘(ℝ, E') n ψ S := contMDiffOn_extChartAt
  let e := trivializationAt (E' →L[ℝ] F)
    (fun y : N ↦ TangentSpace J y →L[ℝ] Trivial N F y) (f x₀)
  have heS : e.baseSet = S := by
    simp [e, S, hom_trivializationAt_baseSet, TangentBundle.trivializationAt_baseSet]
  let Λ : M → E' →L[ℝ] F := fun x ↦ (e ⟨f x, A x⟩).2
  have hΛ : ContMDiffOn I 𝓘(ℝ, E' →L[ℝ] F) n Λ (f ⁻¹' S) := fun x hx ↦
    ((e.contMDiffAt_iff (by rwa [e.mem_source, heS])).mp (hA x)).2.contMDiffWithinAt
  have hΛA (x : M) (hx : f x ∈ S) (v : TangentSpace J (f x)) :
      Λ x (mvfderiv J ψ (f x) v) = A x v := by
    have hT : f x ∈ (trivializationAt E' (TangentSpace J) (f x₀)).baseSet := by
      rwa [TangentBundle.trivializationAt_baseSet]
    have hψv : mvfderiv J ψ (f x) v =
        (trivializationAt E' (TangentSpace J) (f x₀)).continuousLinearMapAt ℝ (f x) v := by
      rw [TangentBundle.continuousLinearMapAt_trivializationAt hx]
      -- `mvfderiv` of the model-space-valued chart `ψ` is its `mfderiv` read through the
      -- identification of the tangent spaces of `E'` with `E'`, which is the identity; Mathlib
      -- has no lemma stating this, so it is closed definitionally.
      rfl
    simp only [Λ, e, hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates, hψv,
      ContinuousLinearMap.comp_apply, Trivialization.symmL_continuousLinearMapAt _ hT]
    simp
  let W : Set N := (V ∩ (fun y ↦ f (r y)) ⁻¹' S) ∩ S
  have hfr : ContMDiffOn J J n (fun y ↦ f (r y)) V := f.contMDiff.comp_contMDiffOn hr
  have hW : IsOpen W := (hfr.continuousOn.isOpen_inter_preimage hV hS).inter hS
  have hxS : f x₀ ∈ S := mem_chart_source H' (f x₀)
  refine ⟨W, hW, ⟨⟨hxV, by simpa only [mem_preimage, hrf x₀ hxV] using hxS⟩, hxS⟩,
    fun y ↦ g (r y) + Λ (r y) (ψ y - ψ (f (r y))), ?_, fun x hx ↦ ?_⟩
  · have hWV : W ⊆ V := fun y hy ↦ hy.1.1
    have hWS : W ⊆ (fun y ↦ f (r y)) ⁻¹' S := fun y hy ↦ hy.1.2
    exact (hg.comp_contMDiffOn (hr.mono hWV)).add
      ((hΛ.comp (hr.mono hWV) hWS).clm_apply
        ((hψ.mono inter_subset_right).sub (hψ.comp (hfr.mono hWV) hWS)))
  · have hrx : r (f x) = x := hrf x hx.1.1
    have hΛx : ContMDiffAt I 𝓘(ℝ, E' →L[ℝ] F) n Λ x :=
      hΛ.contMDiffAt ((hS.preimage f.contMDiff.continuous).mem_nhds hx.2)
    refine ⟨by simp only [hrx, sub_self, map_zero, add_zero], ?_⟩
    exact mvfderiv_comp_retraction_add hrx
      ((hr.contMDiffAt (hV.mem_nhds hx.1.1)).mdifferentiableAt hn')
      ((f.contMDiff x).mdifferentiableAt hn') ((hg x).mdifferentiableAt hn')
      (hΛx.mdifferentiableAt hn') ((hψ.contMDiffAt (hS.mem_nhds hx.2)).mdifferentiableAt hn')
      (hΛA x hx.2) (hAf x)

/-- **Extension with prescribed differential.** Let `f : M → N` be a `C^n` embedding with closed
image, `g : M → F` a `C^n` function, and `A x : T_{f x} N → F` a `C^n` family of linear maps along
`f` with `A x ∘ df = dg`. Then there is a `C^n` function `G` on `N` with value `g x` and
differential `A x` at `f x`, for every `x`. -/
theorem exists_contMDiffMap_mvfderiv_eq [T2Space N] [SigmaCompactSpace N]
    (f : SmoothEmbedding I J n M N) (hn : n ≠ 0) (hf : IsClosed (range f))
    {g : M → F} (hg : ContMDiff I 𝓘(ℝ, F) n g) {A : ∀ x, TangentSpace J (f x) →L[ℝ] F}
    (hA : ContMDiff I (J.prod 𝓘(ℝ, E' →L[ℝ] F)) n fun x ↦
      TotalSpace.mk' (E' →L[ℝ] F) (E := fun y : N ↦ TangentSpace J y →L[ℝ] Trivial N F y) (f x)
        (A x))
    (hAf : ∀ x, (A x).comp (mfderiv I J f x) = mvfderiv I g x) :
    ∃ G : C^n⟮J, N; 𝓘(ℝ, F), F⟯, ∀ x, G (f x) = g x ∧ mvfderiv J G (f x) = A x := by
  classical
  -- Near every point there is a local extension; away from the image, take the zero function.
  have hloc (y : N) : ∃ W : Set N, IsOpen W ∧ y ∈ W ∧ ∃ G : N → F, ContMDiffOn J 𝓘(ℝ, F) n G W ∧
      ∀ x, f x ∈ W → G (f x) = g x ∧ mvfderiv J G (f x) = A x := by
    by_cases hy : y ∈ range f
    · obtain ⟨x₀, rfl⟩ := hy
      exact f.exists_contMDiffOn_mvfderiv_eq hn hg hA hAf x₀
    · exact ⟨(range f)ᶜ, hf.isOpen_compl, hy, fun _ ↦ 0, contMDiffOn_const,
        fun x hx ↦ absurd (mem_range_self x) hx⟩
  choose W hWo hW G hG hGf using hloc
  obtain ⟨φ, hφ⟩ := SmoothPartitionOfUnity.exists_isSubordinate J isClosed_univ W hWo
    fun y _ ↦ mem_iUnion_of_mem y (hW y)
  have hs : ContMDiff J 𝓘(ℝ, F) n fun y ↦ ∑ᶠ i, φ i y • G i y := hφ.contMDiff_finsum_smul hWo hG
  refine ⟨⟨_, hs⟩, fun x ↦ ?_⟩
  -- Subtract the constant `g x`, after which all local extensions vanish at `f x`.
  have hc : (fun y ↦ ∑ᶠ i, φ i y • G i y) = fun y ↦ g x + ∑ᶠ i, φ i y • (G i y - g x) := by
    funext y
    have hfin (u : N → F) : (support fun i ↦ φ i y • u i).Finite :=
      (φ.locallyFinite.point_finite y).subset (support_smul_subset_left (fun i ↦ φ i y) u)
    simp only [smul_sub]
    rw [finsum_sub_distrib (hfin fun i ↦ G i y) (hfin fun _ ↦ g x), ← finsum_smul,
      φ.sum_eq_one (mem_univ y), one_smul, add_sub_cancel]
  have hGd (i : N) (hi : f x ∈ W i) : MDifferentiableAt J 𝓘(ℝ, F) (G i) (f x) :=
    ((hG i).contMDiffAt ((hWo i).mem_nhds hi)).mdifferentiableAt (by exact_mod_cast hn)
  have h0 (i : N) (hi : f x ∈ W i) : G i (f x) - g x = 0 := by rw [(hGf i x hi).1, sub_self]
  have hval : (fun y ↦ ∑ᶠ i, φ i y • G i y) (f x) = g x := by
    rw [hc]
    refine add_eq_left.2 (finsum_eq_zero_of_forall_eq_zero fun i ↦ ?_)
    by_cases hi : f x ∈ W i
    · rw [h0 i hi, smul_zero]
    · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hi (hφ i h), zero_smul]
  refine ⟨hval, ?_⟩
  rw [ContMDiffMap.coeFn_mk, hc, mvfderiv_const_add]
  exact SmoothPartitionOfUnity.mvfderiv_finsum_smul_eq hφ (mem_univ (f x))
    (ρ := fun i y ↦ G i y - g x) (fun i hi ↦ (hGd i hi).sub mdifferentiableAt_const) h0
    fun i hi ↦ by rw [mvfderiv_sub_const, (hGf i x hi).2]

end TauCeti.SmoothEmbedding
