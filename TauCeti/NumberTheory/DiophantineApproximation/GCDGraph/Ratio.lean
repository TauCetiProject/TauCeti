/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DiophantineApproximation.GCDGraph.Quality
public import TauCeti.NumberTheory.DiophantineApproximation.GCDGraph.Restrict

/-!
# Quality of a subgraph that adds one recorded prime

The parent prime set may be infinite. Inserting a prime preserves the old factors and
multiplies their product by the new factor when the parent factors are multipliable.
The quality ratio also holds at zero edge or shore mass, using totalized real division.
-/

public section
namespace TauCeti.GCDGraph

variable {G H : GCDGraph} {p : ℕ}

/-- If the parent local factors are multipliable, a subgraph that records exactly one
additional prime multiplies the factor product by that prime's factor in the subgraph. -/
theorem IsSubgraph.factorProduct_eq_mul_of_insert (hHG : H.IsSubgraph G) (hnew : p ∉ G.P)
    (hP : H.P = insert p G.P)
    (h : Multipliable (fun a : G.P ↦ localFactor a (G.f a) (G.g a))) :
    H.factorProduct = localFactor p (H.f p) (H.g p) * G.factorProduct := by
  let F : ℕ → ℝ := fun a ↦ localFactor a (H.f a) (H.g a)
  have ht : HasProd (F ∘ (↑) : G.P → ℝ) G.factorProduct := by
    rw [factorProduct_def]
    refine h.hasProd.congr_fun fun a ↦ ?_
    exact congrArg₂ (localFactor a.val) (hHG.f_eqOn a.property) (hHG.g_eqOn a.property)
  have hu := (hasProd_singleton p F).mul_disjoint (Set.disjoint_singleton_left.mpr hnew) ht
  have hprod : H.factorProduct = ∏' a : H.P, F a := H.factorProduct_def
  rw [hprod, hP, ← Set.singleton_union]
  exact hu.tprod_eq

/-- Quality ratio for a subgraph that adds exactly one prime. Its edge and shore masses
are those of the actual subgraph, which may occupy only part of a valuation class. -/
theorem IsSubgraph.quality_div_quality_of_insert (hHG : H.IsSubgraph G) (hnew : p ∉ G.P)
    (hP : H.P = insert p G.P) :
    H.quality / G.quality =
      (H.edgeMeasure H.E / G.edgeMeasure G.E)^10 *
      (G.vertexMeasure G.V / H.vertexMeasure H.V)^9 *
      (G.vertexMeasure G.W / H.vertexMeasure H.W)^9 * localFactor p (H.f p) (H.g p) := by
  rw [H.quality_eq, G.quality_eq]
  by_cases he : G.edgeMeasure G.E = 0
  · simp [he]
  have hg := G.isNontrivial_iff_edgeMeasure_pos.mpr
    (lt_of_le_of_ne (G.edgeMeasure_nonneg G.E) (Ne.symm he))
  obtain ⟨hv, hw⟩ := G.vertexMeasure_pos_of_isNontrivial hg
  have hV : G.V.Nonempty := Finset.ne_empty_iff_nonempty.mp fun h ↦ by simp [h] at hv
  have hW : G.W.Nonempty := Finset.ne_empty_iff_nonempty.mp fun h ↦ by simp [h] at hw
  rw [hHG.factorProduct_eq_mul_of_insert hnew hP (G.multipliable_localFactor hV hW),
    ← mul_assoc _ (localFactor p (H.f p) (H.g p)) G.factorProduct,
    mul_div_mul_right _ _ G.factorProduct_pos.ne']
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

variable (G) (hp : Nat.Prime p) (hnew : p ∉ G.P) (k l : ℕ)

/-- When the parent local factors are multipliable, restricting both shores to exact
valuation classes multiplies their product by the new class factor. -/
theorem factorProduct_restrictPow
    (h : Multipliable (fun a : G.P ↦ localFactor a (G.f a) (G.g a))) :
    (G.restrictPow hp hnew k l).factorProduct = localFactor p k l * G.factorProduct := by
  let H := G.restrictPow hp hnew k l
  have hP : H.P = insert p G.P := G.restrictPow_P hp hnew k l
  have hHG : H.IsSubgraph G := G.restrictPow_isSubgraph hp hnew k l
  simpa only [H, restrictPow_f_new, restrictPow_g_new] using
    hHG.factorProduct_eq_mul_of_insert hnew hP h

/-- Koukoulopoulos–Maynard, Lemma 11.1, in the totalized quality-ratio form, including
zero parent edge mass and zero selected vertex masses. -/
theorem quality_restrictPow_div_quality :
    (G.restrictPow hp hnew k l).quality / G.quality =
      ((G.restrictPow hp hnew k l).edgeMeasure (G.restrictPow hp hnew k l).E /
         G.edgeMeasure G.E) ^ 10 *
      (G.vertexMeasure G.V / G.vertexMeasure (G.Vpow p k)) ^ 9 *
      (G.vertexMeasure G.W / G.vertexMeasure (G.Wpow p l)) ^ 9 * localFactor p k l := by
  let H := G.restrictPow hp hnew k l
  have hP : H.P = insert p G.P := G.restrictPow_P hp hnew k l
  have hHG : H.IsSubgraph G := G.restrictPow_isSubgraph hp hnew k l
  have h := hHG.quality_div_quality_of_insert hnew hP
  rw [hHG.vertexMeasure_eq H.V, hHG.vertexMeasure_eq H.W] at h
  simpa only [H, restrictPow_V, restrictPow_W, restrictPow_f_new, restrictPow_g_new] using h

end TauCeti.GCDGraph
