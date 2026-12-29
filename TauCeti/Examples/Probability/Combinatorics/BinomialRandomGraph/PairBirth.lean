/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.PairBirth
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Regression examples: births of isolated pairs

* On two vertices the only non-diagonal pair is born isolated after `s` with probability `1 - s`,
  and on three vertices each non-diagonal pair with probability `(1 - s) ^ 3 / 3`.
* On four vertices, let the clocks ring in the order `s(0, 1)`, `s(2, 3)`, `s(0, 2)`, followed by
  the other non-diagonal pairs. The property `SimpleGraph.AtMostOneNontrivialComponent` holds
  after the first ring, fails after the second and holds again after the third, so it is not
  monotone along the process. The failure is the birth of the isolated pair `s(2, 3)`.
-/

public section

open MeasureTheory SimpleGraph TauCeti.RandomGraph unitInterval

namespace TauCeti.Examples.PairBirth

example (s : I) : (clocks (Fin 2)).real {U | PairBirth s s(0, 1) U} = 1 - s := by
  simpa using clocks_real_setOf_pairBirth s (e := s((0 : Fin 2), 1)) (by simp)

example (s : I) : (clocks (Fin 3)).real {U | PairBirth s s(0, 1) U} = (1 - s : ℝ) ^ 3 / 3 := by
  simpa using clocks_real_setOf_pairBirth s (e := s((0 : Fin 3), 1)) (by simp)

section FourVertices

variable {U : Sym2 (Fin 4) → I} (h₁ : U s(0, 1) < U s(2, 3)) (h₂ : U s(2, 3) < U s(0, 2))
  (h₃ : ∀ e, ¬ e.IsDiag → e ≠ s(0, 1) → e ≠ s(2, 3) → e ≠ s(0, 2) → U s(0, 2) < U e)

include h₁ h₂ h₃

example : (atTime U (U s(0, 1))).AtMostOneNontrivialComponent := by
  have hadj {x y : Fin 4} (h : (atTime U (U s(0, 1))).Adj x y) : s(x, y) = s(0, 1) := by
    rw [atTime_adj] at h
    by_contra hne
    have := h₃ s(x, y) (by simpa only [Sym2.mk_isDiag_iff] using h.2) hne
    grind
  have h01 : (atTime U (U s(0, 1))).Reachable 0 1 := Adj.reachable (by simp)
  refine atMostOneNontrivialComponent_iff.2 fun x ⟨x', hx⟩ y ⟨y', hy⟩ ↦ ?_
  have hx := hadj hx
  have hy := hadj hy
  grind [Reachable.refl, Reachable.symm]

example : ¬ (atTime U (U s(2, 3))).AtMostOneNontrivialComponent := by
  have hadj {x y : Fin 4} (h : (atTime U (U s(2, 3))).Adj x y) :
      s(x, y) = s(0, 1) ∨ s(x, y) = s(2, 3) := by
    rw [atTime_adj] at h
    by_contra hne
    have := h₃ s(x, y) (by simpa only [Sym2.mk_isDiag_iff] using h.2)
    grind
  intro h
  have h02 := atMostOneNontrivialComponent_iff.1 h 0 ⟨1, by simp [h₁.le]⟩ 2 ⟨3, by simp⟩
  -- No edge leaves `{0, 1}`.
  simpa using h02.imp_of_adj (p := fun v ↦ v = 0 ∨ v = 1)
    (fun a b hab ha ↦ by have := hadj hab; grind) (.inl rfl)

omit h₃ in
example : (atTime U (U s(0, 2))).AtMostOneNontrivialComponent := by
  have h01 : (atTime U (U s(0, 2))).Adj 0 1 := by simp [(h₁.trans h₂).le]
  have h23 : (atTime U (U s(0, 2))).Adj 2 3 := by simp [h₂.le]
  have h02 : (atTime U (U s(0, 2))).Adj 0 2 := by simp
  have h0 (v : Fin 4) : (atTime U (U s(0, 2))).Reachable 0 v := by
    fin_cases v
    exacts [.rfl, h01.reachable, h02.reachable, h02.reachable.trans h23.reachable]
  exact Preconnected.atMostOneNontrivialComponent fun x y ↦ (h0 x).symm.trans (h0 y)

example : PairBirth (U s(0, 1)) s(2, 3) U := by
  refine pairBirth_mk_iff.2 ⟨h₁, fun z hz₂ hz₃ ↦ ?_⟩
  have h2 := h₃ s(2, z)
  have h3 := h₃ s(3, z)
  grind [Sym2.mk_isDiag_iff]

end FourVertices

end TauCeti.Examples.PairBirth
