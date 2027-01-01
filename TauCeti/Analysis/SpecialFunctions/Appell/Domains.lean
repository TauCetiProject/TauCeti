/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic

/-!
# Domains for the Appell and Horn series

The domains of absolute convergence of the Appell series, defined independently of the series
themselves:

* `Complex.appellBidisc`: `max(‖x‖, ‖y‖) < 1`, for Appell's `F₁`, `F₃` and Horn's `G₂`;
* `Complex.appellSimplex`: `‖x‖ + ‖y‖ < 1`, for Appell's `F₂`;
* `Complex.appellF4Domain`: `√‖x‖ + √‖y‖ < 1`, for Appell's `F₄`.

There is also the polydisc `Complex.appellF4Polydisc`: `‖x‖ < 1/5` and `‖y‖ < 1/5`, on which
`(x (1 - y), y (1 - x))` lies in the domain of `F₄` (`Complex.mk_mul_one_sub_mem_appellF4Domain`,
`Complex.sqrt_add_sqrt_lt_one_of_mem_appellF4Polydisc`).

Each domain has a membership criterion and is open. Exchanging the coordinates preserves
the bidisc, the simplex and the polydisc (`Complex.mem_appellBidisc_swap`,
`Complex.mem_appellSimplex_swap`, `Complex.mem_appellF4Polydisc_swap`).
The domains are nested
`appellF4Domain ⊆ appellSimplex ⊆ appellBidisc` (`Complex.appellF4Domain_subset_appellSimplex`,
`Complex.appellSimplex_subset_appellBidisc`).
-/

public section

namespace Complex

/-- `max(‖x‖, ‖y‖) < 1`, the bidisc on which Appell's `F₁`, `F₃` and Horn's `G₂` converge. -/
def appellBidisc : Set (ℂ × ℂ) := {p | ‖p.1‖ < 1 ∧ ‖p.2‖ < 1}

@[simp] theorem mem_appellBidisc {p : ℂ × ℂ} : p ∈ appellBidisc ↔ ‖p.1‖ < 1 ∧ ‖p.2‖ < 1 := (Iff.rfl)

/-- Exchanging the coordinates preserves the Appell bidisc. -/
theorem mem_appellBidisc_swap {x y : ℂ} (h : (x, y) ∈ appellBidisc) :
    (y, x) ∈ appellBidisc :=
  mem_appellBidisc.2 (mem_appellBidisc.1 h).symm

theorem isOpen_appellBidisc : IsOpen appellBidisc :=
  (isOpen_lt continuous_fst.norm continuous_const).inter
    (isOpen_lt continuous_snd.norm continuous_const)

/-- `‖x‖ + ‖y‖ < 1`, the simplex on which Appell's `F₂` converges. -/
def appellSimplex : Set (ℂ × ℂ) := {p | ‖p.1‖ + ‖p.2‖ < 1}

@[simp] theorem mem_appellSimplex {p : ℂ × ℂ} : p ∈ appellSimplex ↔ ‖p.1‖ + ‖p.2‖ < 1 :=
  (Iff.rfl)

/-- Exchanging the coordinates preserves the Appell simplex. -/
theorem mem_appellSimplex_swap {x y : ℂ} (h : (x, y) ∈ appellSimplex) :
    (y, x) ∈ appellSimplex := by
  simpa only [mem_appellSimplex, add_comm] using h

theorem isOpen_appellSimplex : IsOpen appellSimplex :=
  isOpen_lt (continuous_fst.norm.add continuous_snd.norm) continuous_const

/-- `√‖x‖ + √‖y‖ < 1`, the domain on which Appell's `F₄` converges. -/
def appellF4Domain : Set (ℂ × ℂ) := {p | √‖p.1‖ + √‖p.2‖ < 1}

@[simp] theorem mem_appellF4Domain {p : ℂ × ℂ} : p ∈ appellF4Domain ↔ √‖p.1‖ + √‖p.2‖ < 1 :=
  (Iff.rfl)

theorem isOpen_appellF4Domain : IsOpen appellF4Domain :=
  isOpen_lt (continuous_fst.norm.sqrt.add continuous_snd.norm.sqrt) continuous_const

/-- The simplex `‖x‖ + ‖y‖ < 1` lies in the bidisc. -/
theorem appellSimplex_subset_appellBidisc : appellSimplex ⊆ appellBidisc := fun p hp => by
  rw [mem_appellSimplex] at hp
  exact ⟨by linarith [norm_nonneg p.2], by linarith [norm_nonneg p.1]⟩

/-- The domain `√‖x‖ + √‖y‖ < 1` of `F₄` lies in the simplex: `‖x‖ + ‖y‖ ≤ (√‖x‖ + √‖y‖)²`. -/
theorem appellF4Domain_subset_appellSimplex : appellF4Domain ⊆ appellSimplex := fun p hp => by
  rw [mem_appellF4Domain] at hp
  rw [mem_appellSimplex, ← Real.sq_sqrt (norm_nonneg p.1), ← Real.sq_sqrt (norm_nonneg p.2)]
  have h₁ := Real.sqrt_nonneg ‖p.1‖
  have h₂ := Real.sqrt_nonneg ‖p.2‖
  nlinarith

/-! ### The polydisc for the arguments `x (1 - y)`, `y (1 - x)` of `F₄` -/

/-- The polydisc `‖x‖ < 1/5`, `‖y‖ < 1/5`, for expansions of
`F₄(α, β; γ, γ′; x (1 - y), y (1 - x))`. -/
def appellF4Polydisc : Set (ℂ × ℂ) := {p | ‖p.1‖ < 1 / 5 ∧ ‖p.2‖ < 1 / 5}

@[simp] theorem mem_appellF4Polydisc {p : ℂ × ℂ} :
    p ∈ appellF4Polydisc ↔ ‖p.1‖ < 1 / 5 ∧ ‖p.2‖ < 1 / 5 := (Iff.rfl)

/-- Exchanging the coordinates preserves the polydisc. -/
theorem mem_appellF4Polydisc_swap {x y : ℂ} (h : (x, y) ∈ appellF4Polydisc) :
    (y, x) ∈ appellF4Polydisc :=
  mem_appellF4Polydisc.2 (mem_appellF4Polydisc.1 h).symm

theorem isOpen_appellF4Polydisc : IsOpen appellF4Polydisc :=
  (isOpen_lt continuous_fst.norm continuous_const).inter
    (isOpen_lt continuous_snd.norm continuous_const)

/-- On the polydisc `‖x‖, ‖y‖ < 1/5`, `√(‖x‖ (1 + ‖y‖)) + √(‖y‖ (1 + ‖x‖)) < 1`. -/
theorem sqrt_add_sqrt_lt_one_of_mem_appellF4Polydisc {x y : ℂ} (h : (x, y) ∈ appellF4Polydisc) :
    √(‖x‖ * (1 + ‖y‖)) + √(‖y‖ * (1 + ‖x‖)) < 1 := by
  obtain ⟨hx, hy⟩ := mem_appellF4Polydisc.1 h
  have key {s t : ℝ} (hs : 0 ≤ s) (hs' : s < 1 / 5) (ht : t < 1 / 5) : √(s * (1 + t)) < 1 / 2 := by
    rw [Real.sqrt_lt' one_half_pos]
    nlinarith
  linarith [key (norm_nonneg x) hx hy, key (norm_nonneg y) hy hx]

/-- The region of the Burchnall–Chaundy expansion lies in the Appell simplex. -/
theorem mem_appellSimplex_of_sqrt_add_sqrt_lt_one {x y : ℂ}
    (h : √(‖x‖ * (1 + ‖y‖)) + √(‖y‖ * (1 + ‖x‖)) < 1) : (x, y) ∈ appellSimplex := by
  apply appellF4Domain_subset_appellSimplex
  rw [mem_appellF4Domain]
  have key (u v : ℂ) : √‖u‖ ≤ √(‖u‖ * (1 + ‖v‖)) :=
    Real.sqrt_le_sqrt (le_mul_of_one_le_right (norm_nonneg u)
      (le_add_of_nonneg_right (norm_nonneg v)))
  exact (add_le_add (key x y) (key y x)).trans_lt h

/-- If `√(‖x‖ (1 + ‖y‖)) + √(‖y‖ (1 + ‖x‖)) < 1`, then `(x (1 - y), y (1 - x))` lies in the domain
of `F₄`. -/
theorem mk_mul_one_sub_mem_appellF4Domain {x y : ℂ}
    (h : √(‖x‖ * (1 + ‖y‖)) + √(‖y‖ * (1 + ‖x‖)) < 1) :
    (x * (1 - y), y * (1 - x)) ∈ appellF4Domain := by
  have key (z : ℂ) : ‖1 - z‖ ≤ 1 + ‖z‖ := by simpa using norm_sub_le (1 : ℂ) z
  rw [mem_appellF4Domain, norm_mul, norm_mul]
  refine lt_of_le_of_lt ?_ h
  gcongr <;> exact key _

end Complex
