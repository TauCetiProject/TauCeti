/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.NumberTheory.DiophantineApproximation.GCDGraph.Quality
public import TauCeti.NumberTheory.DiophantineApproximation.GCDGraph.Restrict
import Mathlib.Tactic.Ring

/-!
# Quality under restriction to two valuation classes

The original prime metadata may be infinite. The product identity assumes convergence.
The quality ratio requires no positivity assumption on either graph. The restricted graph need not
have an edge, even if both of its vertex classes have positive measure.
-/

public section
namespace TauCeti.GCDGraph

variable (G : GCDGraph) {p : ℕ} (hp : Nat.Prime p) (hnew : p ∉ G.P) (k l : ℕ)

/-- Adding a prime multiplies the product by precisely its new local factor. -/
theorem factorProduct_restrictPow
    (h : Multipliable (fun a : G.P ↦ localFactor a (G.f a) (G.g a))) :
    (G.restrictPow hp hnew k l).factorProduct = localFactor p k l * G.factorProduct := by
  let H := G.restrictPow hp hnew k l
  let F : ℕ → ℝ := fun a ↦ localFactor a (H.f a) (H.g a)
  have hsub := G.restrictPow_isSubgraph hp hnew k l
  have ht : HasProd (F ∘ (↑) : G.P → ℝ) G.factorProduct := by
    rw [factorProduct_def]
    refine h.hasProd.congr_fun fun a ↦ ?_
    exact congrArg₂ (localFactor a.val) (hsub.f_eqOn a.property)
      (hsub.g_eqOn a.property)
  have hu := (hasProd_singleton p F).mul_disjoint (Set.disjoint_singleton_left.mpr hnew) ht
  have he : F p = localFactor p k l := by
    simp only [F, H, restrictPow_f_new, restrictPow_g_new]
  have hprod : H.factorProduct = ∏' a : H.P, F a := H.factorProduct_def
  rw [hprod, show H.P = insert p G.P from G.restrictPow_P hp hnew k l, ← Set.singleton_union]
  exact hu.tprod_eq.trans (congrArg (· * G.factorProduct) he)

/-- Generalization of Koukoulopoulos–Maynard, Lemma 11.1, to the totalized quality
ratio, including zero parent edge mass and zero selected vertex masses. -/
theorem quality_restrictPow_div_quality :
    (G.restrictPow hp hnew k l).quality / G.quality =
      ((G.restrictPow hp hnew k l).edgeMeasure (G.restrictPow hp hnew k l).E /
         G.edgeMeasure G.E) ^ 10 *
      (G.vertexMeasure G.V / G.vertexMeasure (G.Vpow p k)) ^ 9 *
      (G.vertexMeasure G.W / G.vertexMeasure (G.Wpow p l)) ^ 9 * localFactor p k l := by
  rw [(G.restrictPow hp hnew k l).quality_eq, G.quality_eq]
  by_cases he : G.edgeMeasure G.E = 0
  · simp [he]
  have hg := G.isNontrivial_iff_edgeMeasure_pos.mpr
    (lt_of_le_of_ne (G.edgeMeasure_nonneg G.E) (Ne.symm he))
  obtain ⟨hv, hw⟩ := G.vertexMeasure_pos_of_isNontrivial hg
  have hV : G.V.Nonempty := Finset.ne_empty_iff_nonempty.mp fun h ↦ by simp [h] at hv
  have hW : G.W.Nonempty := Finset.ne_empty_iff_nonempty.mp fun h ↦ by simp [h] at hw
  have ht := (G.multipliable_localFactor_and_factorProduct_pos hV hW).1
  have hm (s : Finset ℕ) : (G.restrictPow hp hnew k l).vertexMeasure s =
      G.vertexMeasure s := by simp only [vertexMeasure_def, restrictPow_μ]
  rw [G.factorProduct_restrictPow hp hnew k l ht, hm, hm, restrictPow_V, restrictPow_W]
  -- Cancel only the parent product. The other inverse identities hold even at zero.
  rw [← mul_assoc _ (localFactor p k l) G.factorProduct,
    mul_div_mul_right _ _ G.factorProduct_pos.ne']
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

end TauCeti.GCDGraph
