/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Basic.Complex.Basic
import TauCeti.Algebra.MvPolynomial.Conjugation
import TauCeti.RingTheory.MvPolynomial.LineRestriction

/-!
# Complexification of real multivariate polynomials

This file collects the basic algebra of the complexification `p.map Complex.ofRealHom` of a real
polynomial `p`. At real points it takes the real values of `p` (`MvPolynomial.eval_map_ofReal`),
also on a real line at a complex parameter with zero imaginary part
(`MvPolynomial.eval_map_ofReal_add_smul_of_im_eq_zero`), and it commutes with complex
conjugation (`MvPolynomial.eval_map_ofReal_conj`). Conversely, a complex polynomial is a
complexification exactly when it takes real values at real points
(`MvPolynomial.exists_map_ofReal_eq_iff`): a complex polynomial is determined by its values on the
real points, which form a box with infinite sides. Complexification preserves the total degree
(`MvPolynomial.totalDegree_map_ofReal`).

For a complex polynomial `P`, the restriction to the complex line through a real point `ξ` in a
real direction `θ` evaluates at `z` to `P(ξ + zθ)` (`MvPolynomial.eval_aeval_ofReal_add_mul_X`).
-/

public section

namespace MvPolynomial

variable {σ : Type*}

/-- Evaluating the complexification of a real polynomial at a real point gives the real value. -/
theorem eval_map_ofReal (p : MvPolynomial σ ℝ) (x : σ → ℝ) :
    eval (fun j ↦ (x j : ℂ)) (p.map Complex.ofRealHom) = (eval x p : ℂ) :=
  (map_eval Complex.ofRealHom x p).symm

/-- Complexification preserves the total degree. -/
@[simp]
theorem totalDegree_map_ofReal (p : MvPolynomial σ ℝ) :
    (p.map Complex.ofRealHom).totalDegree = p.totalDegree := by
  rw [totalDegree, support_map_of_injective p Complex.ofRealHom.injective, totalDegree]

/-- On the real line through `y` in the direction `v`, at a complex parameter `t` with zero
imaginary part, the complexification of a real polynomial takes the real value at `y + t.re • v`. -/
theorem eval_map_ofReal_add_smul_of_im_eq_zero (p : MvPolynomial σ ℝ) (y v : σ → ℝ) {t : ℂ}
    (ht : t.im = 0) :
    eval ((fun j ↦ (y j : ℂ)) + t • fun j ↦ (v j : ℂ)) (p.map Complex.ofRealHom) =
      (eval (y + t.re • v) p : ℂ) := by
  rw [← eval_map_ofReal]
  congr 2
  funext j
  simp [Complex.ext_iff, ht]

/-- Evaluating the restriction of a complex polynomial `P` to the complex line through the real
point `ξ` in the real direction `θ` at `z` is evaluating `P` at `ξ + zθ`. -/
theorem eval_aeval_ofReal_add_mul_X (P : MvPolynomial σ ℂ) (ξ θ : σ → ℝ) (z : ℂ) :
    (aeval (fun i ↦ Polynomial.C (ξ i : ℂ) + Polynomial.C (θ i : ℂ) * Polynomial.X) P).eval z =
      eval (fun i ↦ (ξ i : ℂ) + z * θ i) P := by
  rw [eval_aeval_C_add_C_mul_X]
  refine congrArg (fun x ↦ eval x P) ?_
  funext i
  simp

/-- The complexification of a real polynomial commutes with complex conjugation. -/
theorem eval_map_ofReal_conj (p : MvPolynomial σ ℝ) (v : σ → ℂ) :
    eval (fun j ↦ (starRingEnd ℂ) (v j)) (p.map Complex.ofRealHom) =
      (starRingEnd ℂ) (eval v (p.map Complex.ofRealHom)) := by
  rw [eval_map, eval_map, eval₂_comp_left]
  congr 1
  ext r
  simp

/-- A complex polynomial is the complexification of a real polynomial exactly when it takes real
values at real points. -/
theorem exists_map_ofReal_eq_iff {q : MvPolynomial σ ℂ} :
    (∃ p : MvPolynomial σ ℝ, p.map Complex.ofRealHom = q) ↔
      ∀ x : σ → ℝ, (starRingEnd ℂ) (eval (fun j ↦ (x j : ℂ)) q) = eval (fun j ↦ (x j : ℂ)) q := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨p, rfl⟩ x
    rw [eval_map_ofReal, Complex.conj_ofReal]
  -- `q` and its conjugate agree at the real points, hence everywhere, so the coefficients of `q`
  -- are real.
  have hconj : map (starRingEnd ℂ) q = q := by
    refine funext_set (fun _ ↦ Set.range ((↑) : ℝ → ℂ))
      (fun _ ↦ Set.infinite_range_of_injective Complex.ofReal_injective) fun x hx ↦ ?_
    choose y hy using Set.mem_univ_pi.1 hx
    obtain rfl : x = fun j ↦ (y j : ℂ) := by
      funext j
      exact (hy j).symm
    rw [eval_map, ← h y, eval₂_comp]
    refine congrArg (fun g ↦ eval₂ _ g q) ?_
    funext j
    simp
  obtain ⟨p, hp⟩ := (map_starRingEnd_eq_self_iff q).1 hconj
  exact ⟨p, hp⟩

end MvPolynomial
