/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Topology.Connected.PathConnected
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Algebra.Module.LinearMap.DivisionRing
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.LinearAlgebra.Prod
import TauCeti.Topology.Connected.LocallyPathConnected
import TauCeti.Topology.Instances.Real.Interval.Cover
import TauCeti.Topology.OpenPartialHomeomorph.PathConnectedCover

/-!
# Local covers at regular and transverse level curves

The complement of a regular scalar level has a local cover by two disjoint open
path-connected sets. At a transverse crossing there are four such sets. These covers
give finite bounds on the number of complementary connected components.

Adapted from [PoincareConjecture](https://github.com/frenzymath/PoincareConjecture)
(revision `381ba51aca2ed7fbee89c3849cf635e6177b2298`): the regular and transverse
sector constructions of `TransverseLevels`.
-/

public section

open Set Function
open scoped Topology

namespace HasStrictFDerivAt

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- In any prescribed neighborhood of a transverse crossing there is an open neighborhood
whose complement of the two levels is covered by four disjoint open path-connected sets. -/
theorem exists_isOpen_isPathConnected_cover_sdiff_of_transverse_levels
    {f g : E → ℝ} {p v : E} {a b : E →L[ℝ] ℝ}
    (hf : HasStrictFDerivAt f a p) (hg : HasStrictFDerivAt g b p)
    (ha : a ≠ 0) (hav : a v = 0) (hbv : b v ≠ 0)
    {s : Set E} (hs : s ∈ 𝓝 p) :
    ∃ (W : Set E) (U : Bool × Bool → Set E), IsOpen W ∧ p ∈ W ∧ W ⊆ s ∧
      (∀ i, IsOpen (U i) ∧ IsPathConnected (U i)) ∧ Pairwise (Disjoint on U) ∧
      (⋃ i, U i) = W \ ({z | f z = f p} ∪ {z | g z = g p}) := by
  have ha' : a.toLinearMap ≠ 0 := ContinuousLinearMap.coe_injective.ne ha
  have hr : (a.prod b).range = ⊤ :=
    LinearMap.range_eq_top.2 (LinearMap.surjective_prod_iff.2
      ⟨LinearMap.surjective ha', LinearMap.surjective fun h ↦
        hbv (LinearMap.congr_fun h ⟨v, hav⟩)⟩)
  have hfg := hf.prodMk hg
  let F := hfg.implicitToOpenPartialHomeomorph _ _ hr
  have hp : p ∈ F.source := hfg.mem_implicitToOpenPartialHomeomorph_source hr
  have hF (z : E) : (F z).1 = (f z, g z) := hfg.implicitToOpenPartialHomeomorph_fst hr z
  apply F.exists_isOpen_isPathConnected_cover_sdiff hp hs
    (N := F.target) (B := Prod.fst ⁻¹' {z : ℝ × ℝ | z.1 = f p ∨ z.2 = g p})
    (F.open_target.mem_nhds (F.map_source hp))
  · intro z hz
    have h := (hF (F.symm z)).symm.trans (congrArg Prod.fst (F.right_inv hz.2))
    obtain ⟨hfz, hgz⟩ := Prod.mk.inj h
    simp only [mem_union, mem_preimage, mem_ofPred_eq, hfz, hgz]
  · refine fun _ ht ↦
      TauCeti.exists_isOpen_isPathConnected_cover_sdiff_preimage_fst (p := F p) (fun S hS ↦ ?_) ht
    obtain ⟨A, hA, C, hC, hAC⟩ := mem_nhds_prod_iff.mp hS
    obtain ⟨l, r, hlr, hlrA⟩ := mem_nhds_iff_exists_Ioo_subset.mp hA
    obtain ⟨d, u, hdu, hduC⟩ := mem_nhds_iff_exists_Ioo_subset.mp hC
    have hf_eq : (F p).1.1 = f p := congrArg Prod.fst (hF p)
    have hg_eq : (F p).1.2 = g p := congrArg Prod.snd (hF p)
    have hfmem : f p ∈ Ioo l r := hf_eq ▸ hlr
    have hgmem : g p ∈ Ioo d u := hg_eq ▸ hdu
    obtain ⟨P, hP, hdP, hPc⟩ :=
      TauCeti.exists_isOpen_isPathConnected_cover_Ioo_sdiff_singleton hfmem
    obtain ⟨Q, hQ, hdQ, hQc⟩ :=
      TauCeti.exists_isOpen_isPathConnected_cover_Ioo_sdiff_singleton hgmem
    refine ⟨Ioo l r ×ˢ Ioo d u, fun i ↦ P i.1 ×ˢ Q i.2, isOpen_Ioo.prod isOpen_Ioo,
      ⟨hlr, hdu⟩, (Set.prod_mono hlrA hduC).trans hAC,
      fun i ↦ ⟨(hP i.1).1.prod (hQ i.2).1, (hP i.1).2.prod (hQ i.2).2⟩, ?_, ?_⟩
    · intro i j hij
      by_cases h : i.1 = j.1
      · exact (hdQ (fun h' ↦ hij (Prod.ext h h'))).set_prod_right _ _
      · exact (hdP h).set_prod_left _ _
    · rw [iUnion_prod, hPc, hQc]
      ext z
      simp only [mem_prod, mem_sdiff, mem_singleton_iff, mem_ofPred_eq, not_or]
      tauto

/-- In any prescribed neighborhood of a regular level point there is an open neighborhood
whose complement of the level is covered by two disjoint open path-connected sets. -/
theorem exists_isOpen_isPathConnected_cover_sdiff_of_regular_level
    {f : E → ℝ} {p : E} {a : E →L[ℝ] ℝ}
    (hf : HasStrictFDerivAt f a p) (ha : a ≠ 0) {s : Set E} (hs : s ∈ 𝓝 p) :
    ∃ (W : Set E) (U : Bool → Set E), IsOpen W ∧ p ∈ W ∧ W ⊆ s ∧
      (∀ i, IsOpen (U i) ∧ IsPathConnected (U i)) ∧ Pairwise (Disjoint on U) ∧
      (⋃ i, U i) = W \ {z | f z = f p} := by
  have hr : a.range = ⊤ :=
    Module.Dual.range_eq_top_of_ne_zero (ContinuousLinearMap.coe_injective.ne ha)
  let F := hf.implicitToOpenPartialHomeomorph f a hr
  have hp : p ∈ F.source := hf.mem_implicitToOpenPartialHomeomorph_source hr
  have hF (z : E) : (F z).1 = f z := hf.implicitToOpenPartialHomeomorph_fst hr z
  apply F.exists_isOpen_isPathConnected_cover_sdiff hp hs
    (N := F.target) (B := Prod.fst ⁻¹' {f p})
    (F.open_target.mem_nhds (F.map_source hp))
  · intro z hz
    simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff, ← hF, F.right_inv hz.2]
  · refine fun _ ht ↦
      TauCeti.exists_isOpen_isPathConnected_cover_sdiff_preimage_fst (p := F p) (fun S hS ↦ ?_) ht
    obtain ⟨l, r, hlr, hlrS⟩ := mem_nhds_iff_exists_Ioo_subset.mp hS
    have hfmem : f p ∈ Ioo l r := by
      rw [← hF p]
      exact hlr
    obtain ⟨P, hP, hdP, hPc⟩ :=
      TauCeti.exists_isOpen_isPathConnected_cover_Ioo_sdiff_singleton hfmem
    exact ⟨Ioo l r, P, isOpen_Ioo, hlr, hlrS, hP, hdP, hPc⟩

end HasStrictFDerivAt
