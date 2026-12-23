/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.NoncommRing

/-!
# Asymptotic commutation in normed algebras

Let `e i` be a bounded family of elements of a normed ring indexed along a filter, and suppose that
the commutators `e i * x - x * e i` with a fixed element `x` tend to `0`. Then the same holds for
the powers of the `e i`, and in a normed algebra for `p (e i)` for every polynomial `p`.

## Main statements

* `TauCeti.tendsto_pow_commutator`: asymptotic commutation passes to powers.
* `TauCeti.tendsto_aeval_commutator`: asymptotic commutation passes to polynomials.
-/

public section

open Filter Topology Polynomial

namespace TauCeti

variable {ι A : Type*} {l : Filter ι}

/-- If `e i` is bounded and asymptotically commutes with `x`, then so does every power of `e i`. -/
theorem tendsto_pow_commutator [NormedRing A] {e : ι → A} {x : A}
    (he : e =O[l] (1 : ι → ℝ)) (h : Tendsto (fun i => e i * x - x * e i) l (𝓝 0)) (n : ℕ) :
    Tendsto (fun i => e i ^ n * x - x * e i ^ n) l (𝓝 0) := by
  induction n with
  | zero => simpa using tendsto_const_nhds
  | succ n ih =>
    rw [← Asymptotics.isLittleO_one_iff ℝ] at h ih ⊢
    have hn : (fun i => e i ^ n) =O[l] fun _ => (1 : ℝ) := by simpa using he.pow n
    have h1 : (fun i => (e i ^ n * x - x * e i ^ n) * e i) =o[l] fun _ => (1 : ℝ) := by
      simpa using ih.mul_isBigO he
    have h2 : (fun i => e i ^ n * (e i * x - x * e i)) =o[l] fun _ => (1 : ℝ) := by
      simpa using hn.mul_isLittleO h
    refine (h1.add h2).congr_left fun i => ?_
    simp only [pow_succ]
    noncomm_ring

/-- If `e i` is bounded and asymptotically commutes with `x`, then so does `p (e i)` for every
polynomial `p` over the scalar field. -/
theorem tendsto_aeval_commutator {𝕜 : Type*} [NormedField 𝕜] [NormedRing A] [NormedAlgebra 𝕜 A]
    {e : ι → A} {x : A} (he : e =O[l] (1 : ι → ℝ))
    (h : Tendsto (fun i => e i * x - x * e i) l (𝓝 0)) (p : 𝕜[X]) :
    Tendsto (fun i => aeval (e i) p * x - x * aeval (e i) p) l (𝓝 0) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    refine (by simpa using hp.add hq : Tendsto _ l (𝓝 (0 : A))).congr fun i => ?_
    simp only [map_add, add_mul, mul_add]
    abel
  | monomial n a =>
    simpa [aeval_monomial, ← Algebra.smul_def, smul_sub] using
      (tendsto_pow_commutator he h n).const_smul a

end TauCeti
