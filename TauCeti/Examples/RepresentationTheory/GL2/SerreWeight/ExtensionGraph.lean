/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GL2.SerreWeight.ExtensionGraph
import Mathlib.Tactic.NormNum

/-!
# Examples of extension-graph coordinates

Concrete values for the labels of Serre weights of `GL₂`, mostly at `p = 17`:

* depth: `r = 3` is `3`-deep, and a single entry `r₀ = 2` prevents this;
* `(5, 0)` and `(8, 3)` have the same root coordinate but different classes;
* the neighbours of `(5, 0)` for `f = 1` are the classes of `(-1, -10)` and `(0, -11)`, which label
  `Sym⁹ ⊗ det⁻¹⁰` and `Sym¹¹ ⊗ det⁻¹¹`;
* for `f = 2` the branch of the translation map at `i` is chosen by the parity at `i + 1`;
* `0` is adjacent to `-ηᵢ` and not to `2 ηᵢ`;
* the translation map is not injective for `p = 1`.
-/

public section

namespace TauCeti

open GL2Weight

-- With all `rᵢ = 3`, a weight is `3`-deep for `p = 17`.
example (f : ℕ) : (toClass 17 (fun _ ↦ (3, 0) : GL2Weight f)).IsDeep 3 := by
  refine GL2WeightClass.isDeep_iff.2 fun i ↦ ?_
  simp

-- An entry `r₀ = 2` prevents `3`-depth, whatever the other entries are.
example (f : ℕ) (l : GL2Weight f) (h : l 0 = (2, 0)) : ¬ (toClass 17 l).IsDeep 3 := by
  intro hl
  simpa [h] using GL2WeightClass.isDeep_iff.1 hl 0

-- `(8, 3)` is the twist of `(5, 0)` by `det³`, and has a different class.
example : toClass 17 (fun _ ↦ (8, 3) : GL2Weight 1) ≠ toClass 17 (fun _ ↦ (5, 0)) := by
  intro h
  obtain ⟨c, hc⟩ := toClass_eq_toClass_iff.1 h
  have := congrArg Prod.fst (congrFun hc 0)
  simp only [Pi.add_apply, central_apply, mulSubShift_apply, Prod.fst_add,
    Subsingleton.elim (0 - 1 : ZMod 1) 0] at this
  omega

-- The two neighbours of `(5, 0)` for `f = 1` and `p = 17`.
example : translate 17 (fun _ ↦ (5, 0) : GL2Weight 1) (fun _ ↦ -1) = fun _ ↦ (0, -11) := by
  ext i : 1
  rw [translate_apply_of_odd (by decide)]
  norm_num

example : translate 17 (fun _ ↦ (5, 0) : GL2Weight 1) (fun _ ↦ 1) = fun _ ↦ (-1, -10) := by
  ext i : 1
  rw [translate_apply_of_odd (by decide)]
  norm_num

-- For `f = 2` and `ω = (1, 0)`, the entry at `0` uses the first branch and the entry at `1` the
-- second.
example (l : GL2Weight 2) (ω : ZMod 2 → ℤ) (hl₀ : l 0 = (5, 0)) (hl₁ : l 1 = (6, 0))
    (hω₀ : ω 0 = 1) (hω₁ : ω 1 = 0) :
    l.translate 17 ω 0 = (6, 0) ∧ l.translate 17 ω 1 = (-1, -10) := by
  have h : (1 + 1 : ZMod 2) = 0 := by decide
  constructor
  · rw [translate_apply_of_even (by simp [hω₁]), hl₀, hω₀]
    norm_num
  · rw [translate_apply_of_odd (by simp [h, hω₀]), hl₁, hω₁]
    norm_num

-- `0` is adjacent to `-ηᵢ`, and not to `2 ηᵢ`.
example (f : ℕ) (i : ZMod f) : (extensionGraph f).Adj 0 (-Pi.single i 1) :=
  extensionGraph_adj.2 ⟨i, .inr (by simp)⟩

example (f : ℕ) (i : ZMod f) : ¬ (extensionGraph f).Adj 0 (Pi.single i 2) := by
  rw [extensionGraph_adj_iff_abs]
  rintro ⟨j, hj, -⟩
  rcases eq_or_ne j i with rfl | h <;> simp_all

-- For `p = 1` the translation map is not injective: based at the zero weight, `0` and `-1` have
-- the same image.
example : translate 1 (0 : GL2Weight 1) (fun _ ↦ -1) = translate 1 0 0 := by
  ext i : 1
  rw [translate_apply_of_odd (by decide), translate_zero]
  simp

end TauCeti
