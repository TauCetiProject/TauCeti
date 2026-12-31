/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.Module.Star
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Topology.Algebra.Star.RealModule

/-!
# Derivatives and the star operation

If `f (conj w) = conj (f w)` for every `w`, then the derivative of `f` commutes with conjugation
too. This is Mathlib's `deriv_conj_conj` for a function with `conj ∘ f ∘ conj = f`.

If a curve `f` in a normed star algebra preserves `a` in the sense that `star (f s) * a * f s = a`
near `t`, its derivative is skew for `a`: `star f' * a * f t + star (f t) * a * f' = 0`. At a
point where `f t = 1` and `star a = a` this says that `a * f'` is skew-adjoint; for matrices it
says that the velocity at the identity of a curve in the unitary group of a Gram matrix lies in
its Lie algebra.

## Main results

* `TauCeti.deriv_conj_of_forall_conj` — `deriv f (conj z) = conj (deriv f z)` when `f` commutes with
  conjugation.
* `HasDerivAt.star_mul_mul_add_star_mul_mul_eq_zero` — the derivative of a curve preserving `a` is
  skew for `a`.
* `TauCeti.isSelfAdjoint_of_hasDerivWithinAt` — the derivative within `s` at `t` of a curve of
  self-adjoint elements is self-adjoint when `s` has unique derivative at `t` and the parameter
  field has trivial star.
* `TauCeti.star_mul_mul_eq_of_hasDerivWithinAt` and
  `TauCeti.mul_star_mul_mul_star_eq_of_hasDerivWithinAt` — if `U' = A * U` with `A` skew-adjoint
  and `P' = A * P - P * A` on a preconnected set `S ⊆ ℝ`, then `star (U s) * P s * U s` is constant
  on `S`, so `(U s * star (U s₀)) * P s₀ * star (U s * star (U s₀)) = P s` whenever
  `U s * star (U s) = 1`.
-/

public section

open scoped ComplexConjugate
open Filter Topology

/-- **Velocities of curves preserving a form are skew.** If `star (f s) * a * f s = a` for `s` near
`t` and `f` has derivative `f'` at `t`, then `star f' * a * f t + star (f t) * a * f' = 0`. -/
theorem HasDerivAt.star_mul_mul_add_star_mul_mul_eq_zero {𝕜 𝔸 : Type*}
    [NontriviallyNormedField 𝕜] [StarRing 𝕜] [TrivialStar 𝕜] [NormedRing 𝔸] [NormedAlgebra 𝕜 𝔸]
    [StarRing 𝔸] [StarModule 𝕜 𝔸] [ContinuousStar 𝔸] {f : 𝕜 → 𝔸} {f' a : 𝔸} {t : 𝕜}
    (hf : HasDerivAt f f' t) (ha : ∀ᶠ s in 𝓝 t, star (f s) * a * f s = a) :
    star f' * a * f t + star (f t) * a * f' = 0 :=
  ((hf.star.mul_const a).mul hf).unique ((hasDerivAt_const t a).congr_of_eventuallyEq ha)

namespace TauCeti

/-- The derivative within `s` at `t` of a curve of self-adjoint elements is self-adjoint,
provided `s` has unique derivative at `t` and the parameter field `𝕜` has trivial star (as for
real parameters). -/
theorem isSelfAdjoint_of_hasDerivWithinAt {𝕜 R : Type*} [NontriviallyNormedField 𝕜]
    [StarRing 𝕜] [TrivialStar 𝕜] [AddCommGroup R] [Module 𝕜 R] [TopologicalSpace R]
    [ContinuousAdd R] [ContinuousSMul 𝕜 R] [T2Space R]
    [StarAddMonoid R] [StarModule 𝕜 R] [ContinuousStar R]
    {H : 𝕜 → R} {H' : R} {s : Set 𝕜} {t : 𝕜}
    (hs : UniqueDiffWithinAt 𝕜 s t) (hH : ∀ τ ∈ s, IsSelfAdjoint (H τ))
    (hHd : HasDerivWithinAt H H' s t) : IsSelfAdjoint H' := by
  have hHt : IsSelfAdjoint (H t) := by
    have hmem : H t ∈ closure {x : R | IsSelfAdjoint x} :=
      hHd.hasFDerivWithinAt.continuousWithinAt.mem_closure hs.mem_closure (fun _ hτ ↦ hH _ hτ)
    rwa [isClosed_setOfPred_isSelfAdjoint.closure_eq] at hmem
  let L : R →L[𝕜] R := (starL' 𝕜 : R ≃L[𝕜] R).toContinuousLinearMap
  have hstar : HasDerivWithinAt (fun τ ↦ star (H τ)) (star H') s t := by
    simpa [L, hasDerivWithinAt_iff_hasFDerivWithinAt, ContinuousLinearMap.comp_toSpanSingleton,
      Function.comp_def] using L.comp_hasFDerivWithinAt hHd.hasFDerivWithinAt
  have hsame : HasDerivWithinAt H (star H') s t :=
    hstar.hasFDerivWithinAt.congr (fun τ hτ ↦ (hH τ hτ).star_eq.symm) hHt.star_eq.symm
  exact hs.eq_deriv s hsame hHd

/-- If `f` commutes with conjugation, then so does its derivative. -/
theorem deriv_conj_of_forall_conj {𝕜 : Type*} [NontriviallyNormedField 𝕜] [StarRing 𝕜]
    [NormedStarGroup 𝕜] {f : 𝕜 → 𝕜} (hf : ∀ w, f (conj w) = conj (f w)) (z : 𝕜) :
    deriv f (conj z) = conj (deriv f z) := by
  have h : conj ∘ f ∘ conj = f := funext fun w => by simp [hf]
  simpa [h] using congrFun (deriv_conj_conj (f := f)) (conj z)

/-- If `U' = A * U` with `A` skew-adjoint and `P' = A * P - P * A` within a preconnected set
`S ⊆ ℝ`, then `s ↦ star (U s) * P s * U s` is constant on `S`. -/
theorem star_mul_mul_eq_of_hasDerivWithinAt {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    [StarRing B] [ContinuousStar B] {U P A : ℝ → B} {S : Set ℝ} (hS : IsPreconnected S)
    (hA : ∀ t ∈ S, star (A t) = -A t)
    (hU : ∀ t ∈ S, HasDerivWithinAt U (A t * U t) S t)
    (hP : ∀ t ∈ S, HasDerivWithinAt P (A t * P t - P t * A t) S t)
    {s₀ s : ℝ} (hs₀ : s₀ ∈ S) (hs : s ∈ S) :
    star (U s) * P s * U s = star (U s₀) * P s₀ * U s₀ := by
  have : StarModule ℝ B := ContinuousStar.starModule_real
  have hFd (t : ℝ) (ht : t ∈ S) :
      HasDerivWithinAt (fun u ↦ star (U u) * P u * U u) 0 S t := by
    have hUstard : HasDerivWithinAt (fun u ↦ star (U u)) (-(star (U t) * A t)) S t := by
      refine (hU t ht).star.congr_deriv ?_
      rw [star_mul, hA t ht, mul_neg]
    exact ((hUstard.mul (hP t ht)).mul (hU t ht)).congr_deriv (by
      simp only [Pi.mul_apply, mul_assoc]
      noncomm_ring)
  exact hS.eq_of_hasDerivWithinAt_zero hFd hs hs₀

/-- **Transport by a skew-adjoint flow.** If `U' = A * U` with `A` skew-adjoint and
`P' = A * P - P * A` within a preconnected set `S ⊆ ℝ`, and `U s` is a coisometry
(`U s * star (U s) = 1`), then
`(U s * star (U s₀)) * P s₀ * star (U s * star (U s₀)) = P s` for all `s₀, s ∈ S`. -/
theorem mul_star_mul_mul_star_eq_of_hasDerivWithinAt {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    [StarRing B] [ContinuousStar B] {U P A : ℝ → B} {S : Set ℝ} (hS : IsPreconnected S)
    (hA : ∀ t ∈ S, star (A t) = -A t)
    (hU : ∀ t ∈ S, HasDerivWithinAt U (A t * U t) S t)
    (hP : ∀ t ∈ S, HasDerivWithinAt P (A t * P t - P t * A t) S t)
    {s₀ s : ℝ} (hs₀ : s₀ ∈ S) (hs : s ∈ S) (hUs : U s * star (U s) = 1) :
    (U s * star (U s₀)) * P s₀ * star (U s * star (U s₀)) = P s := by
  have hconst := star_mul_mul_eq_of_hasDerivWithinAt hS hA hU hP hs₀ hs
  calc (U s * star (U s₀)) * P s₀ * star (U s * star (U s₀))
      = U s * (star (U s₀) * P s₀ * U s₀) * star (U s) := by
          simp only [star_mul, star_star, mul_assoc]
    _ = U s * (star (U s) * P s * U s) * star (U s) := by rw [← hconst]
    _ = (U s * star (U s)) * P s * (U s * star (U s)) := by simp only [mul_assoc]
    _ = P s := by rw [hUs, one_mul, mul_one]

end TauCeti
