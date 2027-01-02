/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import TauCeti.Geometry.Manifold.VectorBundle.Section.Nonvanishing
import TauCeti.Geometry.Manifold.VectorBundle.Section.Nonvanishing.Extension

/-!
# Nowhere vanishing sections of a linear cocycle

A vector bundle whose rank is larger than the dimension of its compact base has a smooth nowhere
vanishing section. This file states the result for a bundle given by transition functions: for a
smooth cocycle `A` of linear maps of `F` on an open cover `U` of a compact manifold of dimension
less than `dim F`, there are smooth nowhere vanishing functions `s i` on the `U i` with
`s j = A i j (s i)` on the overlaps
(`TauCeti.exists_contMDiffOn_forall_ne_zero_of_linearCocycle`).

The manifold may have boundary or corners.

## References

* N. Steenrod, *The Topology of Fibre Bundles*, Princeton University Press, 1951, §3 and §29
  (bundles from coordinate transformations, and the extension of cross-sections by dimension).
-/

public section

open Bundle Module Set
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ι : Type*} {U : ι → Set M} {A : ι → ι → M → F →L[ℝ] F}

/-- **A linear cocycle of large rank has a nowhere vanishing smooth section.** Let `M` be a compact
manifold with an open cover `U`, and let `A i j x` be endomorphisms of a normed space `F` with
`dim M < dim F`, smooth on `U i ∩ U j`, with `A i i x = 1` on `U i` and
`A j k x ∘ A i j x = A i k x` on the triple overlaps. Then there are smooth nowhere vanishing
functions `s i : U i → F` with `s j = A i j (s i)` on the overlaps. They are the coordinates of a
section of the vector bundle glued from `A`. -/
theorem exists_contMDiffOn_forall_ne_zero_of_linearCocycle (hdim : finrank ℝ E < finrank ℝ F)
    (hU : ∀ i, IsOpen (U i)) (hcov : ∀ x, ∃ i, x ∈ U i)
    (hself : ∀ i, ∀ x ∈ U i, ∀ v, A i i x v = v)
    (hcomp : ∀ i j k, ∀ x ∈ U i ∩ U j ∩ U k, ∀ v, A j k x (A i j x v) = A i k x v)
    (hsmooth : ∀ i j, ContMDiffOn I 𝓘(ℝ, F →L[ℝ] F) ∞ (A i j) (U i ∩ U j)) :
    ∃ s : ι → M → F, (∀ i, ContMDiffOn I 𝓘(ℝ, F) ∞ (s i) (U i)) ∧
      (∀ i, ∀ x ∈ U i, s i x ≠ 0) ∧ ∀ i j, ∀ x ∈ U i ∩ U j, s j x = A i j x (s i x) := by
  rcases isEmpty_or_nonempty M with _ | _
  · exact ⟨fun _ _ ↦ 0, fun _ ↦ contMDiffOn_const, fun _ x ↦ isEmptyElim x,
      fun _ _ x ↦ isEmptyElim x⟩
  have : FiniteDimensional ℝ E := .of_locallyCompact_manifold M I
  choose indexAt hindex using hcov
  let Z : VectorBundleCore ℝ M F ι :=
    { baseSet := U
      isOpen_baseSet := hU
      indexAt := indexAt
      mem_baseSet_at := hindex
      coordChange := A
      coordChange_self := hself
      continuousOn_coordChange := fun i j ↦ (hsmooth i j).continuousOn
      coordChange_comp := hcomp }
  have : Z.IsContMDiff I ∞ := ⟨hsmooth⟩
  obtain ⟨t, ht, ht₀⟩ :=
    exists_continuous_section_forall_ne_zero_of_finrank_lt I (V := Z.Fiber) hdim
  obtain ⟨s, hs⟩ := exists_contMDiffSection_forall_ne_zero_of_continuous (I := I)
    (n := (⊤ : ℕ∞)) ht ht₀
  -- The transition maps are injective on `F`.
  have h0 {i x} (hx : x ∈ U i) {v : F} (h : A (indexAt x) i x v = 0) : v = 0 :=
    calc v = A (indexAt x) (indexAt x) x v := (hself _ x (hindex x) _).symm
      _ = A i (indexAt x) x (A (indexAt x) i x v) :=
        (hcomp _ i _ x ⟨⟨hindex x, hx⟩, hindex x⟩ _).symm
      _ = 0 := by rw [h, map_zero]
  refine ⟨fun i x ↦ A (indexAt x) i x (s x), fun i ↦ ?_, fun i x hx h ↦ hs x ?_, fun i j x hx ↦
    (hcomp _ _ _ x ⟨⟨hindex x, hx.1⟩, hx.2⟩ _).symm⟩
  · have : MemTrivializationAtlas (Z.localTriv i) := ⟨mem_range_self i⟩
    have h := ((Z.localTriv i).contMDiffOn_section_baseSet_iff (n := ∞) (IB := I) (s := s)).1
      s.contMDiff.contMDiffOn
    rw [← VectorBundleCore.baseSet_at] at h
    simp only [VectorBundleCore.localTriv_apply] at h
    -- `Z.baseSet`, `Z.indexAt` and `Z.coordChange` are `U`, `indexAt` and `A` by definition of `Z`.
    exact h
  · -- The fibre `Z.Fiber x` is `F` by definition.
    exact h0 hx h

end TauCeti
