/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.RingTheory.Finiteness.Cofinite
import TauCeti.Analysis.Calculus.Deriv.Matrix
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Uniqueness for the Kolmogorov forward and backward equations

For a real square matrix `Q`, the transition matrices `P(t) = exp (t • Q)` of a continuous-time
Markov chain solve the forward equation `P' = P Q` and the backward equation `P' = Q P` with
`P(0) = 1`. This file proves that they are the only solutions on `[0, ∞)`: a matrix function `P`
whose entries have, at every time `t ≥ 0`, derivative within `[0, ∞)` equal to the corresponding
entry of `Q * P t` is `exp (t • Q) * P 0` at every time `t ≥ 0`, and one whose entries have
derivative `P t * Q` is `P 0 * exp (t • Q)`. When `P 0 = 1`, both give `P t = exp (t • Q)`.

No hypothesis on `Q` is needed: the statements hold for every square matrix, not only for
Q-matrices, and the entries may lie in any complete normed `ℝ`-algebra, for instance `ℝ` or
`ℂ`. Time is real. The derivatives are entrywise, so no norm on matrices is chosen. At `t = 0`
the derivative is one-sided. The derivative must be taken within `[0, ∞)`, and not only within
`[t, ∞)`: for `Q = 0`, the function equal to `1` on `[0, 1)` and to `2 • 1` on `[1, ∞)` has right
derivative `0 = P t * Q` at every time, but it is not constant.

## Main statements

* `Matrix.eq_exp_smul_mul_of_hasDerivWithinAt`: uniqueness for the backward equation `P' = Q P`.
* `Matrix.eq_mul_exp_smul_of_hasDerivWithinAt`: uniqueness for the forward equation `P' = P Q`.
* `Matrix.eq_exp_smul_mulVec_of_hasDerivWithinAt`: uniqueness for the system `v' = Q v` of a vector
  function `v`.
* `Submodule.CoFG.exists_forall_apply_eq_of_hasDerivWithinAt`: linear functionals `φ s` with
  `φ' = φ ∘ u` that vanish on a subspace of finite codimension satisfy `φ t m = φ 0 z`, for a vector
  `z` that does not depend on `φ`.

## Implementation notes

For the backward equation, every entry of `exp (s • -Q) * P s` has right derivative `0` within
`[0, ∞)`, so it is constant on `[0, ∞)` (`IsPreconnected.eq_of_hasDerivWithinAt_zero`). For the
forward equation the same argument applies to `P s * exp (s • -Q)`, since `Q` commutes with
`exp (s • -Q)`.

## References

* D. A. Levin and Y. Peres, *Markov Chains and Mixing Times*, second edition, American
  Mathematical Society, 2017, Section 20.1, equation (20.7), for the forward and backward
  equations.
* J. R. Norris, *Markov Chains*, Cambridge University Press, 1997, Chapters 2 and 3, for the
  forward and backward equations.
-/

public section

open NormedSpace Set

namespace Matrix

attribute [local instance] TauCeti.normedAlgebraRatOfReal

variable {S 𝔸 : Type*} [Fintype S] [DecidableEq S]
  [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

/-- **Uniqueness for the Kolmogorov backward equation.** A matrix function whose entries have, at
every time `t ≥ 0`, derivative within `[0, ∞)` equal to the entries of `Q * P t` is
`exp (t • Q) * P 0` at every time `t ≥ 0`. -/
theorem eq_exp_smul_mul_of_hasDerivWithinAt {Q : Matrix S S 𝔸} {P : ℝ → Matrix S S 𝔸}
    (hP : ∀ t, 0 ≤ t → ∀ i j,
      HasDerivWithinAt (fun s => P s i j) ((Q * P t) i j) (Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) : P t = exp (t • Q) * P 0 := by
  -- Every entry of `exp (s • -Q) * P s` has right derivative `0` on `[0, ∞)`.
  have hR (u : ℝ) (hu : 0 ≤ u) (i j : S) :
      HasDerivWithinAt (fun s => (exp (s • -Q) * P s) i j) 0 (Ici 0) u := by
    have key : exp (u • -Q) * -Q * P u + exp (u • -Q) * (Q * P u) = 0 := by
      rw [Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg, neg_add_cancel]
    exact (hasDerivWithinAt_mul_of_entries (fun a b => (hasDerivAt_exp_smul_apply (-Q) a b u)
      |>.hasDerivWithinAt) (hP u hu) i j).congr_deriv (by rw [key, Matrix.zero_apply])
  have h1 : exp (t • -Q) * P t = P 0 := by
    ext i j
    rw [isPreconnected_Ici.eq_of_hasDerivWithinAt_zero (f := fun s => (exp (s • -Q) * P s) i j)
      (fun s hs => hR s (mem_Ici.1 hs) i j) (mem_Ici.2 ht) self_mem_Ici, zero_smul, exp_zero,
      Matrix.one_mul]
  calc P t = exp (t • Q) * (exp (-(t • Q)) * P t) := (exp_mul_exp_neg_mul _ _).symm
    _ = exp (t • Q) * P 0 := by rw [← smul_neg, h1]

/-- **Uniqueness for the Kolmogorov forward equation.** A matrix function whose entries have, at
every time `t ≥ 0`, derivative within `[0, ∞)` equal to the entries of `P t * Q` is
`P 0 * exp (t • Q)` at every time `t ≥ 0`. -/
theorem eq_mul_exp_smul_of_hasDerivWithinAt {Q : Matrix S S 𝔸} {P : ℝ → Matrix S S 𝔸}
    (hP : ∀ t, 0 ≤ t → ∀ i j,
      HasDerivWithinAt (fun s => P s i j) ((P t * Q) i j) (Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) : P t = P 0 * exp (t • Q) := by
  -- Every entry of `P s * exp (s • -Q)` has right derivative `0` on `[0, ∞)`.
  have hR (u : ℝ) (hu : 0 ≤ u) (i j : S) :
      HasDerivWithinAt (fun s => (P s * exp (s • -Q)) i j) 0 (Ici 0) u := by
    have hc : Commute Q (exp (u • -Q)) := ((Commute.refl Q).neg_right.smul_right u).exp_right
    have key : P u * Q * exp (u • -Q) + P u * (exp (u • -Q) * -Q) = 0 := by
      rw [Matrix.mul_neg, Matrix.mul_neg, ← hc.eq, ← Matrix.mul_assoc, add_neg_cancel]
    exact (hasDerivWithinAt_mul_of_entries (hP u hu)
      (fun a b => (hasDerivAt_exp_smul_apply (-Q) a b u).hasDerivWithinAt) i j).congr_deriv
      (by rw [key, Matrix.zero_apply])
  have h1 : P t * exp (t • -Q) = P 0 := by
    ext i j
    rw [isPreconnected_Ici.eq_of_hasDerivWithinAt_zero (f := fun s => (P s * exp (s • -Q)) i j)
      (fun s hs => hR s (mem_Ici.1 hs) i j) (mem_Ici.2 ht) self_mem_Ici, zero_smul, exp_zero,
      Matrix.mul_one]
  calc P t = P t * exp (-(t • Q)) * exp (t • Q) := by
        rw [Matrix.mul_assoc, exp_neg_mul_exp, Matrix.mul_one]
    _ = P 0 * exp (t • Q) := by rw [← smul_neg, h1]

/-- **Uniqueness for a linear system with constant coefficients.** A vector function whose entries
have, at every time `t ≥ 0`, derivative within `[0, ∞)` equal to the entries of `Q *ᵥ v t` is
`exp (t • Q) *ᵥ v 0` at every time `t ≥ 0`. -/
theorem eq_exp_smul_mulVec_of_hasDerivWithinAt {Q : Matrix S S 𝔸} {v : ℝ → S → 𝔸}
    (hv : ∀ t, 0 ≤ t → ∀ i, HasDerivWithinAt (fun s => v s i) ((Q *ᵥ v t) i) (Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) : v t = exp (t • Q) *ᵥ v 0 := by
  -- Every column of the matrix function `P` is `v`.
  have h := eq_exp_smul_mul_of_hasDerivWithinAt (Q := Q) (P := fun s => .of fun i _ => v s i)
    (fun t ht i _ => by simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using hv t ht i) ht
  ext i
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congr($h i i)

end Matrix

/-- **Linear functionals that solve a linear differential equation.** Let `N` be a subspace of
finite codimension in `M` and `u` an endomorphism of `M`. For `t ≥ 0` and `m : M` there is a vector
`z` such that `φ t m = φ 0 z` for all families of linear functionals `φ s` on `M` that vanish on `N`
and have derivative `φ s ∘ u` within `[0, ∞)`, at every time `s ≥ 0`. The same `z` serves for all
`φ`; it plays the role of `exp (t u) m`. The subspace `N` need not be stable under `u`. -/
theorem Submodule.CoFG.exists_forall_apply_eq_of_hasDerivWithinAt {𝕜 M : Type*} [RCLike 𝕜]
    [AddCommGroup M] [Module 𝕜 M] {N : Submodule 𝕜 M} (hN : N.CoFG) (u : Module.End 𝕜 M) {t : ℝ}
    (ht : 0 ≤ t) (m : M) :
    ∃ z : M, ∀ φ : ℝ → M →ₗ[𝕜] 𝕜, (∀ s, 0 ≤ s → ∀ a ∈ N, φ s a = 0) →
      (∀ s, 0 ≤ s → ∀ a, HasDerivWithinAt (fun s ↦ φ s a) (φ s (u a)) (Ici 0) s) →
        φ t m = φ 0 z := by
  -- The vectors `c i` represent a basis of `M ⧸ N`.
  let b := Module.finBasis 𝕜 (M ⧸ N)
  choose c hc using fun i ↦ N.mkQ_surjective (b i)
  let Q : Matrix _ _ 𝕜 := .of fun i ↦ b.repr (N.mkQ (u (c i)))
  refine ⟨∑ i, b.repr (N.mkQ m) i • ∑ k, exp (t • Q) i k • c k, fun φ hφ h ↦ ?_⟩
  have hφc {s : ℝ} (hs : 0 ≤ s) (a : M) : φ s a = ∑ i, b.repr (N.mkQ a) i * φ s (c i) := by
    have ha : a - ∑ i, b.repr (N.mkQ a) i • c i ∈ N := by
      rw [← Submodule.Quotient.mk_eq_zero, ← N.mkQ_apply]
      simp only [map_sub, map_sum, map_smul, hc, b.sum_repr, sub_self]
    simpa [sub_eq_zero] using hφ s hs _ ha
  -- The values at the vectors `c i` solve the linear system with matrix `Q`.
  have hexp := Matrix.eq_exp_smul_mulVec_of_hasDerivWithinAt (Q := Q) (v := fun s i ↦ φ s (c i))
    (fun s hs i ↦ (h s hs (c i)).congr_deriv (hφc hs _)) ht
  rw [hφc ht]
  simp [fun i ↦ congrFun hexp i, Matrix.mulVec, dotProduct]
