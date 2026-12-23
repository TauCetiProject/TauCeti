/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Card
public import TauCeti.LinearAlgebra.End.LocallyNilpotent

/-!
# Filtration-shift nilpotence bounds for families of endomorphisms

Let `F : ℕ → Submodule R M` be a decreasing filtration of an `R`-module `M` with `F N = ⊥`,
and let `f : ι → Module.End R M` be a family of endomorphisms that shifts `F` by one step:
`(F k).map (f i) ≤ F (k + 1)` for all `i` and `k`.

Every composite of length `d` in `f` shifts `F k` into `F (k + d)`, so `F (N - d) ≤ wordKer f d`
and in particular `F 0 ≤ wordKer f N` (`Module.End.le_wordKer_of_filtration`).

More sharply, repeated steps `F k = F (k + 1)` do not increase the nilpotence exponent: if `h` is
the number of strict jumps `k < N` with `F k ≠ F (k + 1)`, then `F 0 ≤ wordKer f h`
(`Module.End.le_wordKer_of_filtration_card_ne`). When `F 0 = ⊤`, this yields `wordKer f h = ⊤`,
the algebraic engine behind the Deligne–Katz nilpotence bound for the Gauss–Manin connection
(Katz, Corollary 7.5), where `h(m)` is the number of nonzero Hodge cohomology pieces.

## Main results

* `Module.End.le_wordKer_of_filtration`: `F (N - d) ≤ wordKer f d` for `d ≤ N`.
* `Module.End.wordKer_eq_top_of_filtration`: `wordKer f N = ⊤` when `F 0 = ⊤` and `F N = ⊥`.
* `Module.End.le_wordKer_of_filtration_card_ne` and
  `Module.End.wordKer_eq_top_of_filtration_card_ne`: the sharp jump-count bound
  `wordKer f #{k < N | F k ≠ F (k + 1)} = ⊤`.

## References

* N. M. Katz, *Nilpotent connections and the monodromy theorem*, Publ. Math. IHÉS **39** (1970),
  Corollary 5.5 and Corollary 7.5.
-/

public section

namespace Module.End

variable {R M ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- If every `f i` shifts `F k` into `F (k + 1)` and `F N = ⊥`, then `F (N - d) ≤ wordKer f d`
for every `d ≤ N`. -/
theorem le_wordKer_of_filtration {f : ι → Module.End R M} {F : ℕ → Submodule R M} {N : ℕ}
    (hN : F N = ⊥) (hshift : ∀ i k, (F k).map (f i) ≤ F (k + 1)) {d : ℕ} (hd : d ≤ N) :
    F (N - d) ≤ wordKer f d := by
  induction d with
  | zero =>
    rw [Nat.sub_zero, hN, wordKer_zero]
  | succ d ih =>
    intro x hx
    rw [mem_wordKer_succ]
    intro i
    have hstep : f i x ∈ F (N - (d + 1) + 1) :=
      hshift i (N - (d + 1)) (Submodule.mem_map_of_mem hx)
    rw [show N - (d + 1) + 1 = N - d by omega] at hstep
    exact ih (Nat.le_of_succ_le hd) hstep

/-- If `F 0 = ⊤`, `F N = ⊥`, and every `f i` shifts `F k` into `F (k + 1)`, then
`wordKer f N = ⊤`. -/
theorem wordKer_eq_top_of_filtration {f : ι → Module.End R M} {F : ℕ → Submodule R M} {N : ℕ}
    (h0 : F 0 = ⊤) (hN : F N = ⊥)
    (hshift : ∀ i k, (F k).map (f i) ≤ F (k + 1)) :
    wordKer f N = ⊤ :=
  top_le_iff.mp <| by
    simpa only [Nat.sub_self, h0] using le_wordKer_of_filtration hN hshift le_rfl

/-- Splitting the count of strict jumps on `range (N + 1)` into `k = 0` and the shifted tail. -/
private theorem card_filter_range_succ_ne (F : ℕ → Submodule R M) (N : ℕ)
    [DecidablePred fun k ↦ F k ≠ F (k + 1)] [DecidablePred fun k ↦ F (k + 1) ≠ F (k + 2)] :
    ((Finset.range (N + 1)).filter fun k ↦ F k ≠ F (k + 1)).card =
      ((Finset.range N).filter fun k ↦ F (k + 1) ≠ F (k + 2)).card +
        if F 0 ≠ F 1 then 1 else 0 := by
  classical
  have hrange : Finset.range (N + 1) =
      insert 0 ((Finset.range N).map ⟨(· + 1), Nat.succ_injective⟩) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk]
    cases k with
    | zero => simp
    | succ k => simp
  rw [hrange, Finset.filter_insert]
  have hbij : (((Finset.range N).map ⟨(· + 1), Nat.succ_injective⟩).filter
      fun k ↦ F k ≠ F (k + 1)).card =
      ((Finset.range N).filter fun k ↦ F (k + 1) ≠ F (k + 2)).card := by
    rw [Finset.filter_map, Finset.card_map]
    congr 1
    ext k
    simp
  split_ifs with h0
  · rw [Finset.card_insert_of_notMem (by simp), hbij]
  · rw [add_zero, hbij]

/-- **Sharp filtration-shift nilpotence bound.** If `F N = ⊥` and every `f i` shifts `F k` into
`F (k + 1)`, then `F 0` is annihilated by all composites of length equal to the number of strict
jumps `k < N` with `F k ≠ F (k + 1)`. -/
theorem le_wordKer_of_filtration_card_ne {f : ι → Module.End R M} {F : ℕ → Submodule R M}
    {N : ℕ} (hN : F N = ⊥) (hshift : ∀ i k, (F k).map (f i) ≤ F (k + 1)) :
    F 0 ≤ wordKer f
      (by classical exact ((Finset.range N).filter fun k ↦ F k ≠ F (k + 1)).card) := by
  classical
  induction N generalizing F with
  | zero =>
    simp [hN, wordKer_zero]
  | succ N ih =>
    have htail := ih (F := fun k ↦ F (k + 1)) hN (fun i k ↦ hshift i (k + 1))
    rw [card_filter_range_succ_ne]
    split_ifs with h0
    · intro x hx
      rw [mem_wordKer_succ]
      intro i
      exact htail (hshift i 0 (Submodule.mem_map_of_mem hx))
    · rw [not_ne_iff] at h0
      rw [add_zero, h0]
      exact htail

/-- **Deligne–Katz jump-count bound.** If `F 0 = ⊤`, `F N = ⊥`, and every `f i` shifts `F k` into
`F (k + 1)`, then `wordKer f h = ⊤` where `h = #{k < N | F k ≠ F (k + 1)}`. -/
theorem wordKer_eq_top_of_filtration_card_ne {f : ι → Module.End R M} {F : ℕ → Submodule R M}
    {N : ℕ} (h0 : F 0 = ⊤) (hN : F N = ⊥)
    (hshift : ∀ i k, (F k).map (f i) ≤ F (k + 1)) :
    wordKer f
      (by classical exact ((Finset.range N).filter fun k ↦ F k ≠ F (k + 1)).card) = ⊤ :=
  top_le_iff.mp (h0 ▸ le_wordKer_of_filtration_card_ne hN hshift)

end Module.End
