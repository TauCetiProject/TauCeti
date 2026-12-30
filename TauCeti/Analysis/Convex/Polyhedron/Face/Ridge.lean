/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import TauCeti.Analysis.Convex.Polyhedron.Facet
import TauCeti.Analysis.Convex.Exposed
import TauCeti.LinearAlgebra.Dimension.CovBy
import TauCeti.LinearAlgebra.Dual.Lemmas

/-!
# Exposed facets at a polyhedral ridge

An exposed facet can separate a nonempty exposed face from any point of the
polyhedron outside that face. Applied to a facet of a facet, this supplies
the second incident facet. No third facet contains the ridge, so a nonempty exposed
face of codimension two lies in exactly two facets
(`IsExposed.ncard_setOf_facet_containing_eq_two`). The arguments use relative dimension and
allow unbounded polyhedra and lineality.

## Attribution

`IsExposed.exists_facet_containing_of_notMem` and `IsExposed.exists_second_facet_at_ridge` are
adapted from the ridge construction in `Mei/Geometry/Convex/Polyhedron/Face/Ridge.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
Original author: Codex. Original copyright: Mei contributors.
-/

public section

open Set Module

/-- Let `U` have codimension two in `W`. Three functionals vanishing on `U` and three vectors of `W`
cannot have the sign pattern in which each functional vanishes on its own vector and is negative on
the other two. -/
private theorem false_of_forall_apply_neg {V : Type*} [AddCommGroup V] [Module ℝ V]
    {U W : Submodule ℝ V} (hUW : U ≤ W) (hd : finrank ℝ U + 2 = finrank ℝ W)
    (l : Fin 3 → Dual ℝ V) (v : Fin 3 → V)
    (hU : ∀ i, U ≤ (l i).ker) (hv : ∀ i, v i ∈ W) (hzero : ∀ i, l i (v i) = 0)
    (hneg : ∀ i j, i ≠ j → l i (v j) < 0) : False := by
  have : FiniteDimensional ℝ W := FiniteDimensional.of_finrank_pos (by omega)
  -- Modulo `U`, the vectors `v 0` and `v 1` span `W`.
  have hU' (i) {u : V} (hu : u ∈ U) : l i u = 0 := LinearMap.mem_ker.mp (hU i hu)
  have hle : ℝ ∙ v 0 ⊔ U ≤ W :=
    sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr (hv 0)) hUW
  have : FiniteDimensional ℝ (ℝ ∙ v 0 ⊔ U : Submodule ℝ V) :=
    Submodule.finiteDimensional_of_le hle
  have hd₀ := (Submodule.covBy_iff_le_and_finrank_eq_add_one.mp
    (Submodule.covBy_span_singleton_sup fun h => (hneg 1 0 (by decide)).ne (hU' 1 h))).2
  have hker : ℝ ∙ v 0 ⊔ U ≤ (l 0).ker :=
    sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr (hzero 0)) (hU 0)
  have hcov : ℝ ∙ v 0 ⊔ U ⋖ W :=
    Submodule.covBy_iff_le_and_finrank_eq_add_one.mpr ⟨hle, by omega⟩
  have hspan : ℝ ∙ v 1 ⊔ (ℝ ∙ v 0 ⊔ U) = W :=
    (hcov.eq_or_eq le_sup_right (sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr (hv 1))
      hle)).resolve_left fun h => (hneg 0 1 (by decide)).ne <| hker <|
        h ▸ Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
  have hmem := hv 2
  simp only [← hspan, Submodule.mem_sup, Submodule.mem_span_singleton] at hmem
  obtain ⟨_, ⟨b, rfl⟩, _, ⟨_, ⟨a, rfl⟩, u, hu, rfl⟩, he⟩ := hmem
  -- The coefficients of `v 2` are positive, which contradicts the signs of the third functional.
  have hval (i) : l i (v 2) = b * l i (v 1) + a * l i (v 0) := by
    simp [← he, hU' i hu]
  have h₀ := hval 0
  have h₁ := hval 1
  have h₂ := hval 2
  rw [hzero, mul_zero, add_zero] at h₀
  rw [hzero, mul_zero, zero_add] at h₁
  rw [hzero] at h₂
  have hb : 0 < b := pos_of_mul_neg_left (h₀ ▸ hneg 0 2 (by decide)) (hneg 0 1 (by decide)).le
  have ha : 0 < a := pos_of_mul_neg_left (h₁ ▸ hneg 1 2 (by decide)) (hneg 1 0 (by decide)).le
  linarith [mul_neg_of_pos_of_neg hb (hneg 2 1 (by decide)),
    mul_neg_of_pos_of_neg ha (hneg 2 0 (by decide))]

namespace IsExposed

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] {P F G Q : Set V}

/-- A nonempty exposed face can be separated from a point of the polyhedron outside it
by an exposed facet containing the face. -/
theorem exists_facet_containing_of_notMem [FiniteDimensional ℝ (vectorSpan ℝ P)]
    (hF : IsExposed ℝ P F) (hP : TauCeti.IsConvexPolyhedron P) (hne : F.Nonempty)
    {y : V} (hy : y ∈ P) (hyF : y ∉ F) :
    ∃ G, IsExposed ℝ P G ∧
      finrank ℝ (vectorSpan ℝ G) + 1 = finrank ℝ (vectorSpan ℝ P) ∧ F ⊆ G ∧ y ∉ G := by
  obtain ⟨ι, _, g, hpres, hfacets⟩ := hP.exists_irredundant_presentation
  obtain ⟨x, hx, hzero⟩ := (hF.convex hP.convex).exists_mem_zero_iff_forall hne
    (fun j => (g j).toAffineMap)
  obtain ⟨j, hjx, hjy⟩ := hF.exists_active_ne_zero_of_notMem g hpres hx hy hyF
  obtain ⟨hG, _, hspan, hnonzero⟩ := hfacets j
  refine ⟨_, hG, ?_, fun z hz => ⟨hF.subset hz, (hzero j).mp hjx z hz⟩, fun hz => hjy hz.2⟩
  rw [hspan, inf_comm]
  exact Module.Dual.finrank_ker_inf_add_one hnonzero

/-- A nonempty facet of an exposed facet of a polyhedron is its intersection with a
different exposed facet of the polyhedron. -/
theorem exists_second_facet_at_ridge [FiniteDimensional ℝ (vectorSpan ℝ P)]
    (hF : IsExposed ℝ P F) (hQ : IsExposed ℝ F Q) (hP : TauCeti.IsConvexPolyhedron P)
    (hne : Q.Nonempty)
    (hfd : finrank ℝ (vectorSpan ℝ F) + 1 = finrank ℝ (vectorSpan ℝ P))
    (hqd : finrank ℝ (vectorSpan ℝ Q) + 1 = finrank ℝ (vectorSpan ℝ F)) :
    ∃ G, IsExposed ℝ P G ∧
      finrank ℝ (vectorSpan ℝ G) + 1 = finrank ℝ (vectorSpan ℝ P) ∧ G ≠ F ∧ F ∩ G = Q := by
  have hproper : Q ≠ F := by rintro rfl; omega
  obtain ⟨y, hy, hyQ⟩ := Set.not_subset.mp (fun h => hproper (hQ.subset.antisymm h))
  obtain ⟨G, hG, hgd, hQG, hyG⟩ :=
    (hF.trans_of_isConvexPolyhedron hQ hP).exists_facet_containing_of_notMem hP hne
      (hF.subset hy) hyQ
  have hGF : G ≠ F := fun he => hyG (he ▸ hy)
  exact ⟨G, hG, hgd, hGF, hF.inter_eq_of_common_facet hG hQ hne hQG hGF.symm
    (by omega) hqd⟩

/-- Three exposed facets of a set which contain a common nonempty exposed subset of codimension two
are not pairwise distinct. The set need not be convex. -/
private theorem not_injective_of_common_ridge {G : Fin 3 → Set V} (hQ : IsExposed ℝ P Q)
    (hne : Q.Nonempty) (hqd : finrank ℝ (vectorSpan ℝ Q) + 2 = finrank ℝ (vectorSpan ℝ P))
    (hG : ∀ i, IsExposed ℝ P (G i))
    (hd : ∀ i, finrank ℝ (vectorSpan ℝ (G i)) + 1 = finrank ℝ (vectorSpan ℝ P))
    (hQG : ∀ i, Q ⊆ G i) : ¬ Function.Injective G := by
  intro hinj
  have : FiniteDimensional ℝ (vectorSpan ℝ P) := FiniteDimensional.of_finrank_pos (by omega)
  obtain ⟨q, hq⟩ := hne
  -- Two of the facets meet only in `Q`, and each has a point `x i` outside `Q`.
  have hinter (i j) (hij : i ≠ j) : G i ∩ G j = Q :=
    (hG i).inter_eq_of_common_facet (hG j) (hQ.mono (hG i).subset (hQG i)) ⟨q, hq⟩ (hQG j)
      (hinj.ne hij) (by have := hd i; have := hd j; omega) (by have := hd i; omega)
  have hout (i) : ∃ x ∈ G i, x ∉ Q := Set.not_subset.mp fun hsub => by
    have := hd i
    rw [← (hQG i).antisymm hsub] at this
    omega
  choose x hx hxQ using hout
  choose l hl using fun i => hG i ⟨q, hQG i hq⟩
  have hl' (i) : G i = (l i).toExposed P := hl i
  refine false_of_forall_apply_neg (vectorSpan_mono ℝ hQ.subset) hqd (fun i => (l i).toLinearMap)
    (fun i => x i - q) (fun i => ?_) (fun i => vsub_mem_vectorSpan ℝ ((hG i).subset (hx i))
      (hQ.subset hq)) (fun i => ?_) fun i j hij => ?_
  · exact (vectorSpan_mono ℝ (hQG i)).trans
      (direction_affineSpan ℝ (G i) ▸ (l i).direction_affineSpan_le_ker_of_eq_toExposed (hl' i))
  · exact LinearMap.mem_ker.mp ((l i).direction_affineSpan_le_ker_of_eq_toExposed (hl' i)
      (direction_affineSpan ℝ (G i) ▸ vsub_mem_vectorSpan ℝ (hx i) (hQG i hq)))
  · have h := (l i).apply_lt_of_notMem_toExposed ((hG j).subset (hx j))
      (fun h => hxQ j (hinter i j hij ▸ ⟨hl' i ▸ h, hx j⟩)) (hl' i ▸ hQG i hq)
    simpa using h

/-- **A ridge lies in exactly two facets.** A nonempty exposed face of codimension two of a convex
polyhedron is contained in exactly two exposed facets of the polyhedron. -/
theorem ncard_setOf_facet_containing_eq_two (hQ : IsExposed ℝ P Q)
    (hP : TauCeti.IsConvexPolyhedron P) (hne : Q.Nonempty)
    (hqd : finrank ℝ (vectorSpan ℝ Q) + 2 = finrank ℝ (vectorSpan ℝ P)) :
    {G | IsExposed ℝ P G ∧ finrank ℝ (vectorSpan ℝ G) + 1 = finrank ℝ (vectorSpan ℝ P) ∧
      Q ⊆ G}.ncard = 2 := by
  have : FiniteDimensional ℝ (vectorSpan ℝ P) := FiniteDimensional.of_finrank_pos (by omega)
  obtain ⟨y, hy, hyQ⟩ : ∃ y ∈ P, y ∉ Q :=
    Set.not_subset.mp fun h => by rw [hQ.subset.antisymm h] at hqd; omega
  obtain ⟨F, hF, hFd, hQF, -⟩ := hQ.exists_facet_containing_of_notMem hP hne hy hyQ
  obtain ⟨G, hG, hGd, hGF, hFG⟩ :=
    hF.exists_second_facet_at_ridge (hQ.mono hF.subset hQF) hP hne hFd (by omega)
  have hQG : Q ⊆ G := hFG ▸ inter_subset_right
  refine ncard_eq_two.mpr ⟨F, G, hGF.symm, Subset.antisymm ?_ ?_⟩
  · rintro H ⟨hH, hHd, hQH⟩
    by_contra h
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at h
    refine hQ.not_injective_of_common_ridge (G := ![F, G, H]) hne hqd ?_ ?_ ?_ ?_
    · exact Fin.forall_fin_succ.mpr ⟨hF, Fin.forall_fin_two.mpr ⟨hG, hH⟩⟩
    · exact Fin.forall_fin_succ.mpr ⟨hFd, Fin.forall_fin_two.mpr ⟨hGd, hHd⟩⟩
    · exact Fin.forall_fin_succ.mpr ⟨hQF, Fin.forall_fin_two.mpr ⟨hQG, hQH⟩⟩
    · simp [Function.Injective, Fin.forall_fin_succ, hGF, hGF.symm, h.1, h.2, Ne.symm h.1,
        Ne.symm h.2]
  · rintro H (rfl | rfl)
    exacts [⟨hF, hFd, hQF⟩, ⟨hG, hGd, hQG⟩]

end IsExposed
