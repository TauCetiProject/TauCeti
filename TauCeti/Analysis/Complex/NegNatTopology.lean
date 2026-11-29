/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Complex.Basic

/-!
# Topology of the complement of the nonpositive integers in `ℂ`

The nonpositive integers `-{0, 1, 2, …}` form a closed countable subset of `ℂ`, so their
complement `{s : ℂ | ∀ n : ℕ, s ≠ -(n : ℂ)}` (the domain of holomorphy of `Complex.Gamma` and
`Complex.digamma`, and of denominator parameters in `₂F₁`) is open and connected in `ℂ`.
In particular, points off `-ℕ` have a neighborhood avoiding `-ℕ`, and points with `0 < Re b` or
`-1 < Re z` and `z ≠ 0` avoid `-ℕ`. Shifting by `1` shows that
`{b : ℂ | ∀ m : ℕ, b ≠ -((m + 1 : ℕ) : ℂ)}` is likewise open.

## Main results

* `Complex.isOpen_ne_neg_natCast`: `{s : ℂ | ∀ n : ℕ, s ≠ -(n : ℂ)}` is open.
* `Complex.isConnected_ne_neg_natCast`: `{s : ℂ | ∀ n : ℕ, s ≠ -(n : ℂ)}` is connected.
* `Complex.eventually_ne_neg_natCast`: points near a point off `-ℕ` avoid `-ℕ`.
* `Complex.isOpen_ne_neg_succ`: `{b : ℂ | ∀ m : ℕ, b ≠ -((m + 1 : ℕ) : ℂ)}` is open.
* `Complex.ne_neg_natCast_of_re_pos`: a complex number with `0 < b.re` avoids `-ℕ`.
* `Complex.ne_neg_succ_of_neg_one_lt_re`: a complex number with `-1 < b.re` avoids `-ℕ_{≥1}`.
* `Complex.ne_neg_natCast_of_neg_one_lt_re_of_ne_zero`: a nonzero complex number with `-1 < z.re`
  avoids `-ℕ`.
* `Complex.forall_ofReal_ne_neg_natCast_iff`: a real number avoids `-ℕ` in `ℂ` iff it avoids `-ℕ`
  in `ℝ`.
-/

public section

namespace Complex

/-- The complement of the nonpositive integers in `ℂ` is open. -/
theorem isOpen_ne_neg_natCast : IsOpen {s : ℂ | ∀ n : ℕ, s ≠ -(n : ℂ)} := by
  have hcl : IsClosed (Set.range fun n : ℕ ↦ -(n : ℂ)) := by
    convert Complex.isClosed_range_natCast.preimage continuous_neg using 1
    ext z
    simp only [Set.mem_range, Set.mem_preimage]
    exact exists_congr fun _ ↦ neg_eq_iff_eq_neg
  convert hcl.isOpen_compl using 1
  ext s
  simp [eq_comm]

/-- The complement of the nonpositive integers in `ℂ` is connected. -/
theorem isConnected_ne_neg_natCast : IsConnected {s : ℂ | ∀ n : ℕ, s ≠ -(n : ℂ)} := by
  have heq : {s : ℂ | ∀ n : ℕ, s ≠ -(n : ℂ)} = (Set.range fun n : ℕ ↦ -(n : ℂ))ᶜ := by
    ext s
    simp [eq_comm]
  rw [heq]
  exact (Set.countable_range _).isConnected_compl_of_one_lt_rank
    (rank_real_complex ▸ Nat.one_lt_ofNat)

/-- The points near a complex number off `−ℕ` are off `−ℕ`. -/
theorem eventually_ne_neg_natCast {s : ℂ} (hs : ∀ m : ℕ, s ≠ -(m : ℂ)) :
    ∀ᶠ w in nhds s, ∀ m : ℕ, w ≠ -(m : ℂ) :=
  Complex.isOpen_ne_neg_natCast.mem_nhds hs

/-- The complement of the negative integers `-1, -2, …` in `ℂ` is open. -/
theorem isOpen_ne_neg_succ : IsOpen {b : ℂ | ∀ m : ℕ, b ≠ -((m + 1 : ℕ) : ℂ)} := by
  convert isOpen_ne_neg_natCast.preimage (by fun_prop : Continuous fun b : ℂ ↦ b + 1) using 1
  ext b
  exact forall_congr' fun m ↦ not_congr
    ⟨fun h ↦ by rw [h]; push_cast; ring, fun h ↦ by push_cast; linear_combination h⟩

/-- A complex number with positive real part is not a nonpositive integer. -/
theorem ne_neg_natCast_of_re_pos {b : ℂ} (hb : 0 < b.re) (n : ℕ) :
    b ≠ -(n : ℂ) := by
  intro h
  have heq := congrArg re h
  simp only [neg_re, natCast_re] at heq
  linarith [n.cast_nonneg (α := ℝ)]

/-- A complex number with `-1 < b.re` is not a negative integer `-1, -2, …`. -/
theorem ne_neg_succ_of_neg_one_lt_re {b : ℂ} (hb : -1 < b.re) (m : ℕ) :
    b ≠ -((m + 1 : ℕ) : ℂ) := by
  intro hm
  have hre := congrArg re hm
  simp only [neg_re, Nat.cast_add, Nat.cast_one, add_re, natCast_re, one_re] at hre
  linarith [m.cast_nonneg (α := ℝ)]

/-- A nonzero complex number with `Re z > -1` is not a nonpositive integer. -/
theorem ne_neg_natCast_of_neg_one_lt_re_of_ne_zero {z : ℂ} (hz₀ : -1 < z.re) (hz : z ≠ 0)
    (n : ℕ) : z ≠ -(n : ℂ) := by
  rcases n with _ | k
  · simpa using hz
  · exact Complex.ne_neg_succ_of_neg_one_lt_re hz₀ k

/-- A real number avoids `-ℕ` in `ℂ` if and only if it avoids `-ℕ` in `ℝ`. -/
theorem forall_ofReal_ne_neg_natCast_iff {x : ℝ} :
    (∀ m : ℕ, (x : ℂ) ≠ -(m : ℂ)) ↔ ∀ m : ℕ, x ≠ -(m : ℝ) :=
  forall_congr' fun _ ↦ by exact_mod_cast Iff.rfl

end Complex
