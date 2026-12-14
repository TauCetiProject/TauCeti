/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Bootstrapping estimates along scales of seminormed groups

Let `X` and `Y` be read in families of seminormed groups indexed by an order `r : ℝ`, through maps
`A r : X → Z r` and additive maps `B s : Y → Z' s`, as functions and sections on a manifold are
read in the Sobolev spaces `H^r` of finitely many charts. Let `R : X → Y` gain every order from
one fixed order `s₀`: for every `s` there is a constant `C` with `‖B s (R x)‖ ≤ C ‖A s₀ x‖`.

Suppose `R = L R G + R'`, where `L : Y → Y` loses `d > 0` orders, `G : X → X` gains `d` orders and
`R'` gains every order from every order. Then `L R G` gains every order from `s₀ - d`, hence so
does `R`, and by induction `R` gains every order from every order `s₀ - k d`, so from every order
when the norms `‖A r x‖` increase with `r`
(`TauCeti.forall_exists_norm_le_of_eq_comp_comp_add`). Moreover `R - L R G` gains every order
from `s₀` as soon as `G` is bounded at the order `s₀` (`TauCeti.exists_norm_sub_comp_comp_le`).

These are the norm estimates behind the recognition of operators commuting with an elliptic
operator as classical pseudodifferential operators, on functions
(`TauCeti.sub_mem_smoothingPseudodifferentialOperators_of_comp_comp_eq`) and on sections of
vector bundles (`TauCeti.sub_mem_sectionSmoothingPseudodifferentialOperators_of_comp_comp_eq`).

## Main results

* `TauCeti.exists_norm_sub_comp_comp_le`: if `R` gains every order from `s₀`, so does `R - L R G`.
* `TauCeti.forall_exists_norm_le_of_eq_comp_comp_add`: if `R = L R G + R'` and `R` gains every
  order from `s₀`, then `R` gains every order from every order.
-/

public section

namespace TauCeti

variable {X Y : Type*} [AddGroup Y] {Z Z' : ℝ → Type*} [∀ r, SeminormedAddGroup (Z r)]
  [∀ s, SeminormedAddGroup (Z' s)] {𝓐 𝓑 : ℝ → Type*} [∀ r, FunLike (𝓐 r) X (Z r)]
  [∀ s, FunLike (𝓑 s) Y (Z' s)] [∀ s, AddMonoidHomClass (𝓑 s) Y (Z' s)]
  (A : ∀ r, 𝓐 r) (B : ∀ s, 𝓑 s) {R : X → Y} {L : Y → Y} {G : X → X} {d s₀ : ℝ}

/-- If `R` gains every order from `s₀`, so does `R - L R G`, for `L` losing `d` orders and `G`
bounded at the order `s₀`. -/
theorem exists_norm_sub_comp_comp_le (hL : ∀ s, ∃ C, ∀ y, ‖B s (L y)‖ ≤ C * ‖B (s + d) y‖)
    (hG : ∃ C, ∀ x, ‖A s₀ (G x)‖ ≤ C * ‖A s₀ x‖)
    (h : ∀ s, ∃ C, ∀ x, ‖B s (R x)‖ ≤ C * ‖A s₀ x‖) (s : ℝ) :
    ∃ C, ∀ x, ‖B s (R x - L (R (G x)))‖ ≤ C * ‖A s₀ x‖ := by
  obtain ⟨C₁, hC₁⟩ := h s
  obtain ⟨C₂, hC₂⟩ := hL s
  obtain ⟨C₃, hC₃⟩ := h (s + d)
  obtain ⟨C₄, hC₄⟩ := hG
  refine ⟨|C₁| + |C₂| * (|C₃| * |C₄|), fun x ↦ ?_⟩
  calc ‖B s (R x - L (R (G x)))‖
      ≤ ‖B s (R x)‖ + ‖B s (L (R (G x)))‖ := by
        rw [map_sub]
        exact norm_sub_le _ _
    _ ≤ |C₁| * ‖A s₀ x‖ + |C₂| * (|C₃| * (|C₄| * ‖A s₀ x‖)) := by
        gcongr
        · exact le_mul_of_le_mul_of_nonneg_right (hC₁ x) (le_abs_self _) (norm_nonneg _)
        · refine (le_mul_of_le_mul_of_nonneg_right (hC₂ _) (le_abs_self _) (norm_nonneg _)).trans ?_
          gcongr
          refine (le_mul_of_le_mul_of_nonneg_right (hC₃ _) (le_abs_self _) (norm_nonneg _)).trans ?_
          gcongr
          exact le_mul_of_le_mul_of_nonneg_right (hC₄ x) (le_abs_self _) (norm_nonneg _)
    _ = (|C₁| + |C₂| * (|C₃| * |C₄|)) * ‖A s₀ x‖ := by ring

/-- **Bootstrapping a remainder.** Let `R = L R G + R'`, where `L` loses `d > 0` orders, `G` gains
`d` orders and `R'` gains every order from every order. If `R` gains every order from `s₀` and the
norms `‖A r x‖` increase with `r`, then `R` gains every order from every order: for all `r` and `s`
there is a constant `C` with `‖B s (R x)‖ ≤ C ‖A r x‖`. -/
theorem forall_exists_norm_le_of_eq_comp_comp_add {R' : X → Y}
    (hA : ∀ x, Monotone fun r ↦ ‖A r x‖)
    (hL : ∀ s, ∃ C, ∀ y, ‖B s (L y)‖ ≤ C * ‖B (s + d) y‖)
    (hG : ∀ r, ∃ C, ∀ x, ‖A (r + d) (G x)‖ ≤ C * ‖A r x‖)
    (hR' : ∀ r s, ∃ C, ∀ x, ‖B s (R' x)‖ ≤ C * ‖A r x‖) (hd : 0 < d)
    (hsplit : ∀ x, R x = L (R (G x)) + R' x)
    (h : ∀ s, ∃ C, ∀ x, ‖B s (R x)‖ ≤ C * ‖A s₀ x‖) (r s : ℝ) :
    ∃ C, ∀ x, ‖B s (R x)‖ ≤ C * ‖A r x‖ := by
  -- `R` gains every order from `s₀ - k d` for every `k`.
  have key (k : ℕ) (s : ℝ) : ∃ C, ∀ x, ‖B s (R x)‖ ≤ C * ‖A (s₀ - k * d) x‖ := by
    induction k generalizing s with
    | zero =>
      rw [Nat.cast_zero, zero_mul, sub_zero]
      exact h s
    | succ k ih =>
      obtain ⟨C₁, hC₁⟩ := hL s
      obtain ⟨C₂, hC₂⟩ := ih (s + d)
      obtain ⟨C₃, hC₃⟩ := hG (s₀ - (k + 1 : ℕ) * d)
      obtain ⟨C₄, hC₄⟩ := hR' (s₀ - (k + 1 : ℕ) * d) s
      rw [show s₀ - (k + 1 : ℕ) * d + d = s₀ - k * d by push_cast; ring] at hC₃
      refine ⟨|C₁| * (|C₂| * |C₃|) + |C₄|, fun x ↦ ?_⟩
      calc ‖B s (R x)‖ ≤ ‖B s (L (R (G x)))‖ + ‖B s (R' x)‖ := by
            rw [hsplit x, map_add]
            exact norm_add_le _ _
        _ ≤ |C₁| * (|C₂| * (|C₃| * ‖A (s₀ - (k + 1 : ℕ) * d) x‖)) +
            |C₄| * ‖A (s₀ - (k + 1 : ℕ) * d) x‖ := by
            gcongr
            · refine (le_mul_of_le_mul_of_nonneg_right (hC₁ _) (le_abs_self _)
                  (norm_nonneg _)).trans ?_
              gcongr
              refine (le_mul_of_le_mul_of_nonneg_right (hC₂ _) (le_abs_self _)
                  (norm_nonneg _)).trans ?_
              gcongr
              exact le_mul_of_le_mul_of_nonneg_right (hC₃ x) (le_abs_self _) (norm_nonneg _)
            · exact le_mul_of_le_mul_of_nonneg_right (hC₄ x) (le_abs_self _) (norm_nonneg _)
        _ = (|C₁| * (|C₂| * |C₃|) + |C₄|) * ‖A (s₀ - (k + 1 : ℕ) * d) x‖ := by ring
  -- Take `k` with `s₀ - k d ≤ r`.
  obtain ⟨k, hk⟩ := exists_nat_ge ((s₀ - r) / d)
  rw [div_le_iff₀ hd] at hk
  obtain ⟨C, hC⟩ := key k s
  exact ⟨|C|, fun x ↦ (le_mul_of_le_mul_of_nonneg_right (hC x) (le_abs_self _)
    (norm_nonneg _)).trans (by gcongr; exact hA x (by linarith))⟩

end TauCeti
