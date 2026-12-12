/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.NumberTheory.DiophantineApproximation.GCDGraph.Quality
public import TauCeti.NumberTheory.DiophantineApproximation.GCDGraph.Restrict
import Mathlib.Tactic.FieldSimp

/-!
# Quality under restriction to two valuation classes

The original prime metadata may be infinite. The restricted graph need not
have an edge, even if both of its vertex classes have positive measure.
-/

public section
namespace DuffinSchaeffer.GCDGraph

variable (G : GCDGraph) {p : ℕ} (hp : Nat.Prime p) (hnew : p ∉ G.P) (k l : ℕ)

/-- Adding a prime multiplies the product by precisely its new local factor. -/
theorem factorProduct_restrictPow (h : G.IsNontrivial) :
    (G.restrictPow hp hnew k l).factorProduct = localFactor p k l * G.factorProduct := by
  let F : ℕ → ℝ := fun a ↦ localFactor a (Function.update G.f p k a) (Function.update G.g p l a)
  have he : (F ∘ (↑) : G.P → ℝ) = fun a : G.P ↦ localFactor a (G.f a) (G.g a) := by
    funext a
    have hne : a.val ≠ p := fun ha ↦ hnew (ha ▸ a.property)
    simp [F, Function.update_of_ne hne]
  have ht : HasProd (F ∘ (↑) : G.P → ℝ) G.factorProduct := by
    rw [he]
    exact (G.quality_product_convergent h).1.hasProd
  have hu := (hasProd_singleton p F).mul_disjoint (Set.disjoint_singleton_left.mpr hnew) ht
  change (∏' a : (insert p G.P : Set ℕ), F a) = _
  rw [← Set.singleton_union]
  refine hu.tprod_eq.trans ?_
  simp [F]

/-- The quality ratio for restriction, including zero restricted edge mass. -/
theorem quality_restrictPow (h : G.IsNontrivial)
    (hv : 0 < G.vertexMeasure (G.Vpow p k)) (hw : 0 < G.vertexMeasure (G.Wpow p l)) :
    (G.restrictPow hp hnew k l).quality / G.quality =
      ((G.restrictPow hp hnew k l).edgeMeasure (G.restrictPow hp hnew k l).E /
         G.edgeMeasure G.E) ^ 10 *
      (G.vertexMeasure G.V / G.vertexMeasure (G.Vpow p k)) ^ 9 *
      (G.vertexMeasure G.W / G.vertexMeasure (G.Wpow p l)) ^ 9 * localFactor p k l := by
  obtain ⟨hV, hW⟩ := G.vertexMeasure_pos_of_isNontrivial h
  have hf := G.factorProduct_pos h
  have he : 0 < G.edgeMeasure G.E := h
  rw [(G.restrictPow hp hnew k l).quality_eq hv hw, G.quality_eq hV hW,
    G.factorProduct_restrictPow hp hnew k l h]
  change _ / (G.vertexMeasure (G.Vpow p k) ^ 9 * G.vertexMeasure (G.Wpow p l) ^ 9) *
    _ / _ = _
  field_simp

end DuffinSchaeffer.GCDGraph
