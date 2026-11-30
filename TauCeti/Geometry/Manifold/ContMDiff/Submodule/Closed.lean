/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import TauCeti.Analysis.Calculus.FDeriv.Submodule
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft

/-!
# Smoothness of maps into closed subspaces

On an open set, the derivatives of an ambient smooth function with values in a closed
subspace also take values there. Restricting the codomain of its Taylor coefficients
gives a smooth map to the subspace. The same argument works in extended charts of a
boundaryless manifold.
-/

open Filter Function Set Topology
open scoped ContDiff Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {S : Submodule 𝕜 F} {s : Set E}

private theorem taylor_mem_of_closed (hs : IsOpen s) (hS : IsClosed (S : Set F))
    {f : E → S} {p : E → FormalMultilinearSeries 𝕜 E F}
    (hp : HasFTaylorSeriesUpToOn ∞ (fun x ↦ (f x : F)) p s) :
    ∀ (n : ℕ) (x : E), x ∈ s → ∀ m : Fin n → E, p x n m ∈ S := by
  intro n
  induction n with
  | zero =>
    intro x hx m
    rw [Subsingleton.elim m 0, ← ContinuousMultilinearMap.curry0_apply, hp.zero_eq x hx]
    exact (f x).property
  | succ n ih =>
    intro x hx m
    let L := ContinuousMultilinearMap.apply 𝕜 (fun _ : Fin n ↦ E) F (Fin.tail m)
    have hn : (n : ℕ∞ω) < ∞ := WithTop.coe_lt_coe.2 (ENat.natCast_lt_top n)
    have hd := L.hasFDerivAt.comp_hasFDerivWithinAt x (hp.fderivWithin n hn x hx)
    have hm := hd.apply_mem_of_eventually_sub_mem hS
      (by
        filter_upwards [self_mem_nhdsWithin] with y hy
        exact S.sub_mem (ih y hy (Fin.tail m)) (ih x hx (Fin.tail m)))
      (v := m 0) (by rw [tangentConeAt_of_mem_nhds (hs.mem_nhds hx)]; trivial)
    simpa [L, ContinuousMultilinearMap.curryLeft_apply] using hm

private theorem restrict_taylor (hs : IsOpen s) (hS : IsClosed (S : Set F))
    {f : E → S} {p : E → FormalMultilinearSeries 𝕜 E F}
    (hp : HasFTaylorSeriesUpToOn ∞ (fun x ↦ (f x : F)) p s) :
    ∃ q : E → FormalMultilinearSeries 𝕜 E S, HasFTaylorSeriesUpToOn ∞ f q s := by
  classical
  let q (x : E) (n : ℕ) : E [×n]→L[𝕜] S :=
    if hx : x ∈ s then (p x n).codRestrict S (taylor_mem_of_closed hs hS hp n x hx) else 0
  let L (n : ℕ) := ContinuousLinearMap.compContinuousMultilinearMapL 𝕜
    (fun _ : Fin n ↦ E) S F S.subtypeL
  have hL (n : ℕ) : IsEmbedding (L n) :=
    ⟨(ContinuousMultilinearMap.isUniformInducing_postcomp S.subtypeL
      S.subtypeₗᵢ.isometry.isUniformInducing).isInducing,
      fun a b h ↦ ContinuousMultilinearMap.ext fun m ↦ Subtype.ext
        (congrArg (fun c : E [×n]→L[𝕜] F ↦ c m) h)⟩
  have hq (n : ℕ) : EqOn (L n ∘ (q · n)) (p · n) s := by
    intro x hx
    ext m
    simp only [Function.comp_apply, L, q, dite_eq_left hx]
    rfl
  have hcont (n : ℕ) : ContinuousOn (q · n) s :=
    (hL n).isInducing.continuousOn_iff.2 ((hp.cont n (by simp)).congr (hq n))
  refine ⟨q, ⟨?_, ?_, fun n _ ↦ hcont n⟩⟩
  · intro x hx
    apply Subtype.ext
    rw [ContinuousMultilinearMap.curry0_apply]
    exact (congrArg (fun c : E [×0]→L[𝕜] F ↦ c 0) (hq 0 hx)).trans
      ((ContinuousMultilinearMap.curry0_apply _).symm.trans (hp.zero_eq x hx))
  · intro n hn x hx
    have hd : HasFDerivWithinAt (p · n) ((L n).comp (q x (n + 1)).curryLeft) s x := by
      refine (hp.fderivWithin n hn x hx).congr_fderiv ?_
      ext v m
      exact congrArg (fun c : E [×(n + 1)]→L[𝕜] F ↦ c (Fin.cons v m)) (hq (n + 1) hx).symm
    refine HasFDerivWithinAt.of_comp_of_isEmbedding (f := L n) (f' := L n)
      (t := Set.univ) (by rw [nhdsWithin_univ]; exact hcont n x hx)
      (L n).hasFDerivAt.hasFDerivWithinAt (hL n) hd ?_ hx
    exact (eventually_mem_nhdsWithin.mono (fun y hy ↦ hq n hy))

/-- Smoothness on an open set is reflected by inclusion into an ambient normed space
for maps with values in a closed submodule. -/
public theorem ContDiffOn.of_submodule_coe (hs : IsOpen s) (hS : IsClosed (S : Set F))
    {f : E → S} (hf : ContDiffOn 𝕜 ∞ (fun x ↦ (f x : F)) s) :
    ContDiffOn 𝕜 ∞ f s := by
  obtain ⟨_, hq⟩ := restrict_taylor hs hS (hf.ftaylorSeriesWithin hs.uniqueDiffOn)
  exact hq.contDiffOn

/-- A map from a boundaryless manifold to a closed submodule is smooth if its composite with
the inclusion into the ambient normed space is smooth. -/
public theorem ContMDiff.of_submodule_coe
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (hS : IsClosed (S : Set F)) {f : M → S}
    (hf : ContMDiff I 𝓘(𝕜, F) ∞ (fun x ↦ (f x : F))) :
    ContMDiff I 𝓘(𝕜, S) ∞ f := by
  refine contMDiff_iff.2 ⟨IsEmbedding.subtypeVal.isInducing.continuous_iff.2 hf.continuous, ?_⟩
  intro x y
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_source, preimage_univ, inter_univ,
    PartialEquiv.refl_coe, id_comp]
  exact ContDiffOn.of_submodule_coe (isOpen_extChartAt_target x) hS
    ((hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm x)).contDiffOn)
