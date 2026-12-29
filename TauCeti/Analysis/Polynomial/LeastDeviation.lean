/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.ContinuousMap.Polynomial
import TauCeti.Algebra.Order.Ring.Abs
import TauCeti.Algebra.Polynomial.Degree.OneSubXMul
import TauCeti.Algebra.Polynomial.DivX
import TauCeti.Analysis.Approximation.BestUniformApproximation
import TauCeti.Analysis.Normed.Module.FiniteDimension.InfDist
import TauCeti.RingTheory.Polynomial.DegreeLT
import TauCeti.Topology.ContinuousMap.Compact

/-!
# Polynomials of least deviation from zero, normalized at the origin

Let `K` be a nonempty compact set of real numbers. Among the real polynomials `p` of degree at
most `k` with `p(0) = 1`, some polynomial has the least maximum of `|p|` on `K`. These are the
residual polynomials of Krylov subspace methods: for invertible `A`, a method with iterates in
`x₀ + K_k(A, r₀)` has error `p(A) e₀` for such a `p`. When `A` is positive definite and `K` is its
spectrum, the least maximum bounds the relative error `‖e_k‖_A / ‖e₀‖_A` of the `k`-th conjugate
gradient iterate in the energy norm.

The optimal `p` carries a certificate: at most `k + 1` points of `K` at which `|p|` attains its
maximum `E`, with positive weights `c` for which `∑ c x * p x * (x * q x) = 0` for every `q` of
degree below `k`. So `p` is orthogonal to `x q(x)` for the measure `∑ c x δ_x`, which means that
`p` also has the least mean square for this measure among its competitors.

The polynomials `p` are `1 - x q(x)` with `q` of degree below `k`. Hence this is the best uniform
approximation on `K` of the constant `1` from the space of the functions `x q(x)`, and the
certificate is the characterization of best approximation by extremal points
(`TauCeti.norm_sub_eq_infDist_iff_exists_sum_mul_eq_zero`).

## Main results

* `IsCompact.exists_abs_eval_le_and_sum_mul_eq_zero`: an admissible polynomial with such a
  certificate exists.
* `Polynomial.le_of_sum_mul_eq_zero_of_forall_abs_eval_le`: if `|p| ≥ E` at the points of such a
  certificate, then `E` is a lower bound for the maximum of every competitor, over any linearly
  ordered commutative ring. In particular, the polynomial of the previous result is optimal.

## References

* E. W. Cheney, *Introduction to Approximation Theory*, McGraw–Hill, 1966, Chapter 2, §§1–2.
* A. Greenbaum, *Iterative Methods for Solving Linear Systems*, SIAM, 1997, Chapter 3.
-/

public section

open Finset

namespace Polynomial

/-- Let `K` be a nonempty compact set of reals. Some real polynomial `p` of degree at most `k`
with `p(0) = 1` has `|p| ≤ E` on `K`, with equality at the points of a nonempty set `s ⊆ K` of at
most `k + 1` points that carry positive weights `c` with `∑ x ∈ s, c x * p(x) * (x * q(x)) = 0`
for every `q` of degree less than `k`. By
`Polynomial.le_of_sum_mul_eq_zero_of_forall_abs_eval_le`, `E` is then the least maximum on `K`. -/
theorem _root_.IsCompact.exists_abs_eval_le_and_sum_mul_eq_zero {K : Set ℝ} (hK : IsCompact K)
    (hne : K.Nonempty) (k : ℕ) :
    ∃ (p : ℝ[X]) (E : ℝ) (s : Finset ℝ) (c : ℝ → ℝ), p.natDegree ≤ k ∧ p.eval 0 = 1 ∧
      (∀ x ∈ K, |p.eval x| ≤ E) ∧ ↑s ⊆ K ∧ s.Nonempty ∧ s.card ≤ k + 1 ∧
      (∀ x ∈ s, |p.eval x| = E ∧ 0 < c x) ∧
      ∀ q : ℝ[X], q.degree < k → ∑ x ∈ s, c x * p.eval x * (x * q.eval x) = 0 := by
  classical
  have := isCompact_iff_compactSpace.1 hK
  have := hne.to_subtype
  -- the functions `x q(x)` on `K`, with `q` of degree below `k`
  let φ : ℝ[X] →ₗ[ℝ] C(K, ℝ) :=
    (toContinuousMapOnAlgHom K).toLinearMap ∘ₗ LinearMap.mulLeft ℝ X
  have hφ (q : ℝ[X]) (x : K) : φ q x = x * q.eval (x : ℝ) := by simp [φ]
  let V := (degreeLT ℝ k).map φ
  have hV : Module.finrank ℝ V ≤ k :=
    (Submodule.finrank_map_le _ _).trans_eq (finrank_degreeLT k)
  obtain ⟨_, ⟨q, hq, rfl⟩, hdist⟩ := V.exists_infDist_eq_dist_of_finiteDimensional 1
  obtain ⟨s, c, hs, hcard, hsc, hsum⟩ := (TauCeti.norm_sub_eq_infDist_iff_exists_sum_mul_eq_zero
    (Submodule.mem_map_of_mem hq)).1 ((dist_eq_norm _ _).symm.trans hdist.symm)
  have he (x : K) : (1 - φ q) x = (1 - X * q).eval (x : ℝ) := by simp [hφ]
  have hdeg : (1 - X * q).natDegree ≤ k := natDegree_one_sub_X_mul_le_iff.2 (mem_degreeLT.1 hq)
  refine ⟨1 - X * q, ‖1 - φ q‖, s.map (.subtype _), Function.extend (↑) c 0, hdeg, by simp,
    fun x hx ↦ ?_, by simp, by simpa using hs, ?_, ?_, fun r hr ↦ ?_⟩
  · rw [← he ⟨x, hx⟩]
    exact (1 - φ q).abs_apply_le_norm _
  · rw [card_map]
    exact hcard.trans (Nat.add_le_add_right hV 1)
  · simp only [mem_map, Function.Embedding.subtype_apply, forall_exists_index, and_imp]
    rintro _ x hx rfl
    rw [Subtype.val_injective.extend_apply, ← he x]
    exact hsc x hx
  · rw [sum_map, ← hsum (φ r) (Submodule.mem_map_of_mem (mem_degreeLT.2 hr))]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [Function.Embedding.subtype_apply, Subtype.val_injective.extend_apply, he x, hφ]

/-- **The certificate bounds every competitor from below.** Let `p` have degree at most `k`, and
let `|p| ≥ E` on a nonempty finite set `s` with positive weights `c` such that
`∑ x ∈ s, c x * p(x) * (x * q(x)) = 0` for every `q` of degree less than `k`. Then a polynomial
`r` of degree at most `k` with `r(0) = p(0)` cannot satisfy `|r| ≤ M` on `s` with `M < E`. In
particular, if also `|p| ≤ E` on a set containing `s`, then `p` has the least maximum there. -/
theorem le_of_sum_mul_eq_zero_of_forall_abs_eval_le {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {p r : R[X]} {k : ℕ} {E M : R} {s : Finset R} {c : R → R}
    (hp : p.natDegree ≤ k) (hs : s.Nonempty)
    (hsc : ∀ x ∈ s, E ≤ |p.eval x| ∧ 0 < c x)
    (hsum : ∀ q : R[X], q.degree < k → ∑ x ∈ s, c x * p.eval x * (x * q.eval x) = 0)
    (hr : r.natDegree ≤ k) (hr0 : r.eval 0 = p.eval 0) (hM : ∀ x ∈ s, |r.eval x| ≤ M) :
    E ≤ M := by
  have hrp (x : R) : r.eval x - p.eval x = x * (r - p).divX.eval x := by
    simpa [eval₂_id, coeff_zero_eq_eval_zero, hr0] using
      (mul_eval₂_divX (RingHom.id R) (r - p) x).symm
  have h0 := hsum (r - p).divX
    (degree_divX_lt_of_natDegree_le ((natDegree_sub_le _ _).trans (max_le hr hp)))
  -- if `M < E`, then `p * (p - r) > 0` on `s`, so the sum for `q = (r - p) / x` is negative
  by_contra! hlt
  refine (sum_neg (fun x hx ↦ ?_) hs).ne h0
  obtain ⟨hpx, hcx⟩ := hsc x hx
  rw [← hrp, mul_assoc, ← neg_sub, mul_neg]
  exact mul_neg_of_pos_of_neg hcx (neg_neg_of_pos
    (TauCeti.mul_sub_pos_of_abs_lt ((hM x hx).trans_lt (hlt.trans_le hpx))))

end Polynomial
