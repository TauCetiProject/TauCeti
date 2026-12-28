/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import TauCeti.Dynamics.PeriodicPts.Transcritical.Basic
public import TauCeti.Geometry.Manifold.MFDeriv.FixedPoint
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.Bifurcation.Transcritical
import TauCeti.Analysis.Calculus.ContDiff.Comp
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.ImplicitFunction.FixedPoint
import TauCeti.Dynamics.PeriodicPts.MinimalPeriodCard
import TauCeti.Topology.Homotopy.RealProd
import TauCeti.Topology.MetricSpace.Infsep

/-!
# The transcritical crossing of a fixed point by an orbit, from the derivatives of a family

Let `φ s : E → E` be a one-parameter family of maps of a finite-dimensional real normed space, with
a branch `p s` of fixed points, `φ s (p s) = p s`, both `C²` near `t`, and let `m` be a prime. The
points of period `m` of `φ s` near `p s` are read through the *displacement of the `m`-th iterate*

`g s y = φ_s^m (p s + y) - (p s + y)`,

whose zeros `y` are the points `p s + y` fixed by `φ_s^m`. At a resonance the derivative
`D(g t)_0 = Pᵐ - 1`, `P = D(φ t)_{p t}`, vanishes. Put `A = ∂ₛ D(g s)_0 |_{s = t}`,
`B = D²(g t)_0` and `H w = A w + B (w, w) / 2`. Suppose that

* `1 - P` is invertible, so that `p s` is the only fixed point of `φ s` near `p t`;
* `B (w, w) ≠ 0` for `w ≠ 0`, and `A + B (w, ·)` is invertible at every zero `w` of `H`;
* `H` has exactly `m + 1` zeros, `0` and `m` others.

Then the fixed point undergoes a *transcritical resonance*
(`TauCeti.exists_isTranscritical_iterate`): there is an open neighbourhood `U` of `p t`, inside any
prescribed one, such that for all `s₀ ≠ t` and `s₁ ≠ t` in a common punctured neighbourhood of
`t`, the iterates of the straight homotopy `τ ↦ φ (s₀ + τ (s₁ - s₀))` form a transcritical
resonance of period `m` on `U` (`ContinuousMap.Homotopy.IsTranscritical`). That is, for `s ≠ t`
near `t` the points of `U` fixed by `φ_s^m` are `p s` and the `m` points of one orbit of least
period `m`, all nondegenerate (`1 - D(φ_s^m)` is invertible there), while along the homotopy no
fixed point of the `m`-th iterate leaves a compact subset of `U`. Informally, when
`s₀ < t < s₁`, the orbit shrinks onto `p s` as `s → t` and re-emerges on the other side, crossing
the fixed point: this follows from the bound `C |s - t|` of
`TauCeti.exists_pos_setOf_apply_eq_zero_transcritical`, but the theorems here do not state it.

This is the generic bifurcation of a fixed point of an area-preserving map of the plane whose
return map passes through a primitive cube root of unity (Meyer): in a complex coordinate in which
`P` is multiplication by `e^(2πi/3)`, the quadratic part of `φ_t³ - id` is `c (conj w)²` for
the coefficient `c` of `(conj w)²` in `φ_t`, up to a unit, so `B (w, w) ≠ 0` for `w ≠ 0` when
`c ≠ 0`, and `H w = a i w + c' (conj w)²` has the zero `0` and three nondegenerate zeros when the
rotation number crosses `1 / 3` at nonzero speed `a`. The labels of the orbit tori of the fixed
point and of the orbit are then compared through the fixed-point index by
`TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.Transcritical`.

**The proof.** The zeros of `g s` near `0` are, to first order, `(s - t)` times the zeros of `H`
(`TauCeti.exists_pos_setOf_apply_eq_zero_transcritical`). So for `s ≠ t` near `t` there are
exactly `m + 1` of them, `0` and `m` others, and all of them are within `C |s - t|` of `0`. A
nonzero zero `y` gives a point `q = p s + y` fixed by `φ_s^m` but not by `φ s`, since `1 - P` is
invertible; as `m` is prime, `q` has least period `m`. Its orbit stays near `p t`, so it consists of
`m` points of `U` fixed by `φ_s^m` and different from `p s`: these are all the others. At
`z = p s + y`, `1 - D(φ_s^m)_z = -D(g s)_y`, which is invertible at every zero `y`. The bound
`C |s - t|` keeps all fixed points of the `m`-th iterates along the homotopy in a closed ball inside
`U`, which gives the compactness.

## A common fixed point and an orbit of any least period

A variant fixes the fixed point instead of following a branch, asks no primality of `m`, and reads
the conditions on the derivatives of the `m`-th iterate itself rather than of its displacement.
Let `φ s : E → E` be a continuous one-parameter family of self-maps of a finite-dimensional real
normed space, fixing `x₀` for `s` near `t`, and let `P = D(φ t)_{x₀}` satisfy `Pᵐ = 1` with
`m ≥ 2`. Then `x₀` is a totally degenerate zero of the displacement `x ↦ (φ t)^[m] x - x` of the
`m`-th iterate, whose zeros are the points fixed by `(φ t)^[m]`. Write the derivative of
`(s, x) ↦ D((φ s)^[m])_x` at `(t, x₀)` as `(σ, h) ↦ σ M + Q h`, and suppose that `Q w w ≠ 0` for
`w ≠ 0`, that the zeros of `G w = M w + Q w w / 2` are `0` and the orbit of a point `w₀` of least
period `m` under `P`, and that `M + Q w` is injective at each of them. This is the generic
situation of an area-preserving map of the plane whose fixed point has derivative a rotation by a
third of a turn, with `m = 3` (Meyer). Then
(`TauCeti.eventually_exists_isTranscritical_iterate`), for every small `ρ > 0` and then every
`δ > 0` small enough depending on `ρ`, the homotopy `τ ↦ φ (t - δ + 2 δ τ)` from `φ (t - δ)` to
`φ (t + δ)` has `m`-th iterates that form a transcritical resonance
(`ContinuousMap.Homotopy.IsTranscritical`) on the ball of radius `ρ` about `x₀`: an orbit of
least period `m` passes through the fixed point `x₀` as `s` crosses `t`. The fixed points of
`(φ s)^[m]` in that ball are moreover nondegenerate for `0 < |s - t| ≤ δ`. This is the input that
the invariance of Taubes's count of orbit tori under such a resonance takes as a hypothesis
(`TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.Transcritical`).

**The proof.** The transcritical bifurcation of zeros
(`TauCeti.exists_mem_nhds_setOf_apply_eq_zero_transcritical`), applied to the displacement of the
`m`-th iterate, shows that the points near `x₀` fixed by `(φ s)^[m]`, for `s ≠ t` near `t`, are the
points `x₀ + (s - t) e(w)` for the zeros `w` of `G`, with `e(w)` close to `w`, and that they are
nondegenerate; at `s = t` the only one is `x₀`. To first order at `(t, x₀)` the family is
`x ↦ x₀ + P (x - x₀)`, since it fixes `x₀` for every `s`, so `φ s` maps the point labelled `w` to
a fixed point of `(φ s)^[m]` near `x₀ + (s - t) P w`. The zeros of `G` are uniformly separated, so
that point is the one labelled `P w`. Hence the point labelled `0` is `x₀`, and the points labelled
`P^[i] w₀` form one orbit of `φ s`, of least period `m` like `w₀` under `P`. All these points lie
within `O(|s - t|)` of `x₀`, so the fixed points of the homotopy of iterates form a compact subset
of the ball.

## Main results

* `TauCeti.exists_setOf_iterate_eq_insert_range_transcritical`: for `s ≠ t` near `t`, the points of
  a neighbourhood `U` of `p t` fixed by `φ_s^m` are `p s` and one orbit of least period `m`, all
  nondegenerate, and for all `s` near `t` they lie in a fixed compact subset of `U`.
* `TauCeti.exists_isTranscritical_iterate`: the transcritical resonance of a family of maps at a
  fixed point, from the derivatives of the displacement of the `m`-th iterate, with nondegenerate
  fixed points and orbits at both ends.
* `TauCeti.eventually_exists_isTranscritical_iterate`: the `m`-th iterates of the family form a
  transcritical resonance on every small ball about `x₀`, between parameters `t ∓ δ` for every
  `δ > 0` small enough depending on the radius of the ball.

## References

* K. R. Meyer, *Generic bifurcation of periodic points*, Trans. Amer. Math. Soc. 149 (1970),
  95–107.
* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*,
  J. Differential Geom. 44 (1996), 818–893.
-/

public section

section

open Filter Function Metric Set TopologicalSpace
open scoped Manifold Topology unitInterval

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : ℝ → E → E} {p : ℝ → E}
  {t : ℝ}

/-- The displacement `(s, y) ↦ φ_s^k (p s + y) - (p s + y)` of the `k`-th iterate around a fixed
point of `φ t` is `Cⁿ` at `(t, 0)`. -/
private theorem contDiffAt_iterate_add_sub {n : WithTop ℕ∞}
    (hφ : ContDiffAt ℝ n (uncurry φ) (t, p t)) (hp : ContDiffAt ℝ n p t) (hfix : φ t (p t) = p t)
    (k : ℕ) :
    ContDiffAt ℝ n (fun q : ℝ × E ↦ (φ q.1)^[k] (p q.1 + q.2) - (p q.1 + q.2)) (t, 0) := by
  have hpq : ContDiffAt ℝ n (fun q : ℝ × E ↦ p q.1 + q.2) (t, 0) :=
    (hp.comp _ contDiffAt_fst).add contDiffAt_snd
  -- The iterates are jointly `Cⁿ` at `(t, p t)` (`TauCeti.contDiffAt_uncurry_iterate`).
  have hit : ContDiffAt ℝ n (uncurry fun s ↦ (φ s)^[k]) (t, p t + 0) := by
    rw [add_zero]
    exact contDiffAt_uncurry_iterate fun j _ ↦ by rwa [iterate_fixed hfix]
  exact (hit.comp (t, 0) (contDiffAt_fst.prodMk hpq)).sub hpq

omit [NormedSpace ℝ E] in
/-- **The points of period `m` near a fixed point, through the displacement.** Let
`h y = f^[m] (x₀ + y) - (x₀ + y)`, with `x₀` within `b / 2` of `c`, `b ≤ a / 2` and `a ≤ r / 2`, and
suppose that every zero of `h` in the ball of radius `r` has norm less than `b / 2`. Then the
points of the ball of radius `a` around `c` fixed by `f^[m]` are the translates by `x₀` of those
zeros, and they lie within `b` of `c`. -/
private theorem setOf_iterate_eq_image {f h : E → E} {x₀ c : E} {m : ℕ} {r a b : ℝ}
    (hh : ∀ y, h y = f^[m] (x₀ + y) - (x₀ + y)) (hx₀ : dist x₀ c < b / 2) (hba : b ≤ a / 2)
    (har : a ≤ r / 2) (hprio : ∀ y ∈ closedBall (0 : E) r, h y = 0 → ‖y‖ < b / 2) :
    {z | z ∈ ball c a ∧ f^[m] z = z} = (x₀ + ·) '' {y ∈ closedBall (0 : E) r | h y = 0} ∧
      ∀ z ∈ ball c a, f^[m] z = z → dist z c < b := by
  -- A point of the ball of radius `a` is within `r` of `x₀`.
  have hr (z : E) (hz : z ∈ ball c a) : z - x₀ ∈ closedBall (0 : E) r := by
    rw [mem_closedBall_zero_iff, ← dist_eq_norm]
    linarith [dist_triangle_right z x₀ c, mem_ball.1 hz, dist_nonneg (x := z) (y := c)]
  have hzero (z : E) (hz : f^[m] z = z) : h (z - x₀) = 0 := by
    rw [hh, add_sub_cancel, hz, sub_self]
  have hb (y : E) (hy : y ∈ closedBall (0 : E) r) (hhy : h y = 0) : dist (x₀ + y) c < b := by
    have := hprio y hy hhy
    linarith [dist_triangle (x₀ + y) x₀ c, show dist (x₀ + y) x₀ = ‖y‖ by simp [dist_eq_norm]]
  refine ⟨Set.ext fun z ↦ ⟨fun ⟨hz, hfz⟩ ↦ ⟨z - x₀, ⟨hr z hz, hzero z hfz⟩, by simp⟩, ?_⟩,
    fun z hz hfz ↦ by simpa using hb (z - x₀) (hr z hz) (hzero z hfz)⟩
  rintro ⟨y, ⟨hy, hhy⟩, rfl⟩
  refine ⟨mem_ball.2 ((hb y hy hhy).trans_le (by linarith [dist_nonneg (x := x₀) (y := c)])), ?_⟩
  rw [hh] at hhy
  exact sub_eq_zero.1 hhy

/-- **Nondegeneracy through the displacement.** If `h y = f (x₀ + y) - (x₀ + y)` and `D h_y` is
invertible, then so is `1 - D f_{x₀ + y}`. -/
private theorem isInvertible_id_sub_fderiv_of_eq_sub {f h : E → E} {x₀ y : E}
    (hh : ∀ y, h y = f (x₀ + y) - (x₀ + y)) (hinv : (fderiv ℝ h y).IsInvertible) :
    (ContinuousLinearMap.id ℝ E - fderiv ℝ f (x₀ + y)).IsInvertible := by
  -- Where `f` is not differentiable, `1 - D f = 1`.
  by_cases hf : ¬DifferentiableAt ℝ f (x₀ + y)
  · simp [fderiv_zero_of_not_differentiableAt hf]
  -- Otherwise `D h_y = D f_{x₀ + y} - 1`.
  rw [not_not] at hf
  have hG : HasFDerivAt h (fderiv ℝ f (x₀ + y) - ContinuousLinearMap.id ℝ E) y := by
    rw [show h = _ from funext hh]
    exact ((hf.hasFDerivAt.comp y ((hasFDerivAt_id _).const_add x₀)).sub
      ((hasFDerivAt_id _).const_add x₀)).congr_fderiv (by simp)
  rwa [ContinuousLinearMap.isInvertible_sub_comm, ← hG.fderiv]

omit [NormedSpace ℝ E] in
/-- **One orbit of period `m` near the fixed point.** Suppose that the points of the ball of radius
`a` around `c` fixed by `f^[m]`, for a prime `m`, are the translates by a fixed point `x₀` of `f` of
a set of `m + 1` points, and lie within `b` of `c`, and that `f` maps the points within `b` of `c`
into that ball and fixes none of them but `x₀`. Then those fixed points are `x₀` and one orbit of
least period `m`. -/
private theorem exists_minimalPeriod_eq_and_setOf_eq {f : E → E} {x₀ c : E} {m : ℕ}
    (hm : m.Prime) {a b : ℝ} {Z : Set E} (hx₀ : f x₀ = x₀) (hx₀c : dist x₀ c < a)
    (hSeq : {z | z ∈ ball c a ∧ f^[m] z = z} = (x₀ + ·) '' Z) (hZ : Z.ncard = m + 1)
    (hSb : ∀ z ∈ ball c a, f^[m] z = z → dist z c < b)
    (hmaps : ∀ z, dist z c < b → f z ∈ ball c a) (honly : ∀ z, dist z c < b → f z = z → z = x₀) :
    ∃ q, minimalPeriod f q = m ∧
      {z | z ∈ ball c a ∧ f^[m] z = z} = insert x₀ (range fun i : Fin m ↦ f^[i] q) := by
  refine exists_minimalPeriod_eq_and_eq_insert_range hm (fun z hz ↦ hz.2)
    (fun z hz ↦ ⟨hmaps z (hSb z hz.1 hz.2), ?_⟩) ⟨hx₀c, iterate_fixed hx₀ m⟩ hx₀
    (fun z hz hfz ↦ ?_) ?_
  · rw [← iterate_succ_apply, iterate_succ_apply', hz.2]
  · exact honly z (hSb z hz.1 hz.2) hfz
  · rw [hSeq, ncard_image_of_injective _ (add_right_injective x₀), hZ]

omit [NormedSpace ℝ E] in
/-- **The straight homotopy between two parameters is a transcritical resonance.** If, for every
parameter `s` within `κ` of `t`, the points of `U` fixed by `φ_s^m` lie in a compact `K ⊆ U`, and
at `s₀` and `s₁` they are a fixed point and one orbit of least period `m`, then the `m`-th
iterates of the straight homotopy from `φ s₀` to `φ s₁` form a transcritical resonance on `U`. -/
private theorem exists_homotopy_isTranscritical (hφ : Continuous (uncurry φ)) {m : ℕ}
    (hm : 1 < m) {U : Opens E} {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U) {κ s₀ s₁ : ℝ}
    (hs₀ : |s₀ - t| < κ) (hs₁ : |s₁ - t| < κ)
    (hKfix : ∀ s, |s - t| < κ → ∀ z ∈ U, (φ s)^[m] z = z → z ∈ K) {p₀ p₁ q₀ q₁ : E}
    (hp₀ : φ s₀ p₀ = p₀) (hp₁ : φ s₁ p₁ = p₁) (hq₀ : minimalPeriod (φ s₀) q₀ = m)
    (hq₁ : minimalPeriod (φ s₁) q₁ = m)
    (hS₀ : {z | z ∈ U ∧ (φ s₀)^[m] z = z} = insert p₀ (range fun i : Fin m ↦ (φ s₀)^[i] q₀))
    (hS₁ : {z | z ∈ U ∧ (φ s₁)^[m] z = z} = insert p₁ (range fun i : Fin m ↦ (φ s₁)^[i] q₁)) :
    ∃ φ₀ φ₁ : C(E, E), ⇑φ₀ = φ s₀ ∧ ⇑φ₁ = φ s₁ ∧ ∃ Ψ : φ₀.Homotopy φ₁,
      (∀ τ z, Ψ (τ, z) = φ (s₀ + τ * (s₁ - s₀)) z) ∧
        (Ψ.iterate m).IsTranscritical U p₀ p₁ q₀ q₁ := by
  let φ₀ : C(E, E) := ⟨φ s₀, hφ.comp (continuous_const.prodMk continuous_id)⟩
  let φ₁ : C(E, E) := ⟨φ s₁, hφ.comp (continuous_const.prodMk continuous_id)⟩
  have hφ₀ : ⇑φ₀ = φ s₀ := rfl
  have hφ₁ : ⇑φ₁ = φ s₁ := rfl
  let Ψ : φ₀.Homotopy φ₁ :=
    { toFun := fun q ↦ φ (s₀ + q.1 * (s₁ - s₀)) q.2
      continuous_toFun := hφ.comp (((continuous_const.add
        ((continuous_subtypeVal.comp continuous_fst).mul continuous_const))).prodMk continuous_snd)
      map_zero_left := fun z ↦ by simp only [Set.Icc.coe_zero, zero_mul, add_zero, hφ₀]
      map_one_left := fun z ↦ by simp only [Set.Icc.coe_one, one_mul, add_sub_cancel, hφ₁] }
  have hΨ (τ : I) (z : E) : Ψ (τ, z) = φ (s₀ + τ * (s₁ - s₀)) z := rfl
  -- The parameters of the homotopy stay within `κ` of `t`, so its fixed points in `U` lie in `K`.
  have hKΨ (τ : I) (z : E) (hz : z ∈ U) (hfz : Ψ.iterate m (τ, z) = z) : z ∈ K := by
    have hτ := (convex_ball t κ).add_smul_sub_mem (x := s₀) (y := s₁)
      (mem_ball.2 (by rwa [Real.dist_eq])) (mem_ball.2 (by rwa [Real.dist_eq])) τ.property
    rw [mem_ball, Real.dist_eq, smul_eq_mul] at hτ
    simp only [ContinuousMap.Homotopy.iterate_apply, hΨ] at hfz
    exact hKfix _ hτ z hz hfz
  have hcpt : IsCompact {q : I × U | Ψ.iterate m (q.1, q.2) = q.2} := by
    have h := ((Ψ.iterate m).compContinuousMap U.subtypeVal).isCompact_setOf_apply_eq_of_isCompact
      (F := {q | q.2 ∈ K ∧ Ψ.iterate m q = q.2})
      ((isCompact_univ.prod hK).of_isClosed_subset ((hK.isClosed.preimage continuous_snd).inter
        (isClosed_eq (Ψ.iterate m).continuous continuous_snd)) fun q hq ↦ ⟨mem_univ _, hq.1⟩)
      (fun q hq ↦ hKU hq.1) fun τ z ↦ by
        simp only [ContinuousMap.Homotopy.compContinuousMap_apply, Opens.subtypeVal_apply,
          mem_ofPred_eq]
        exact ⟨fun hfz ↦ ⟨hKΨ τ z z.property hfz, hfz⟩, And.right⟩
    simpa only [ContinuousMap.Homotopy.compContinuousMap_apply, Opens.subtypeVal_apply] using h
  refine ⟨φ₀, φ₁, hφ₀, hφ₁, Ψ, hΨ, ?_⟩
  exact
    { isCompact := hcpt
      one_lt := hm
      apply_left := by rwa [hφ₀]
      apply_right := by rwa [hφ₁]
      minimalPeriod_left := by rwa [hφ₀]
      minimalPeriod_right := by rwa [hφ₁]
      setOf_left := by rwa [hφ₀]
      setOf_right := by rwa [hφ₁] }

/-- **The points of period `m` near a transcritical resonance.** Let `φ s` be a family of maps of a
finite-dimensional real normed space, `C²` near `(t, p t)`, with a `C²` branch `p` of fixed points,
`φ s (p s) = p s` for `s` near `t`, such that `p t` is a nondegenerate fixed point of `φ t`
(`1 - D(φ t)_{p t}` is invertible). Let `m` be a prime
and `g s y = φ_s^m (p s + y) - (p s + y)` the displacement of the `m`-th iterate, with
`D(g t)_0 = 0`. Put `A = ∂ₛ D(g s)_0 |_{s = t}`, `B = D²(g t)_0` and `H w = A w + B (w, w) / 2`,
and suppose that `B (w, w) ≠ 0` for `w ≠ 0`, that `A + B (w, ·)` is invertible at every zero `w`
of `H`, and that `H` has exactly `m + 1` zeros.

Then `p t` has an open neighbourhood `U`, inside any prescribed neighbourhood `V`, and a compact
`K ⊆ U` such that for `s` near `t` the points of `U` fixed by `φ_s^m` lie in `K`, and for `s ≠ t`
near `t` they are nondegenerate fixed points of `φ_s^m` (`1 - D(φ_s^m)` is invertible there),
namely `p s` and the points of one orbit of least period `m`. -/
theorem exists_setOf_iterate_eq_insert_range_transcritical [FiniteDimensional ℝ E] {m : ℕ}
    (hm : m.Prime)
    (hφ₂ : ContDiffAt ℝ 2 (uncurry φ) (t, p t))
    (hp : ContDiffAt ℝ 2 p t) (hfix : ∀ᶠ s in 𝓝 t, φ s (p s) = p s)
    (hP : IsNondegenerateFixedPt 𝓘(ℝ, E) (φ t) (p t)) {g : ℝ → E → E}
    (hg : ∀ s y, g s y = (φ s)^[m] (p s + y) - (p s + y))
    (hD : fderiv ℝ (g t) 0 = 0) (hB : ∀ w ≠ 0, fderiv ℝ (fderiv ℝ (g t)) 0 w w ≠ 0)
    (hH : ∀ w, deriv (fun s ↦ fderiv ℝ (g s) 0) t w +
        (2⁻¹ : ℝ) • fderiv ℝ (fderiv ℝ (g t)) 0 w w = 0 →
      (deriv (fun s ↦ fderiv ℝ (g s) 0) t + fderiv ℝ (fderiv ℝ (g t)) 0 w).IsInvertible)
    (hcard : {w | deriv (fun s ↦ fderiv ℝ (g s) 0) t w +
        (2⁻¹ : ℝ) • fderiv ℝ (fderiv ℝ (g t)) 0 w w = 0}.ncard = m + 1)
    {V : Set E} (hV : V ∈ 𝓝 (p t)) :
    ∃ U : Opens E, (U : Set E) ⊆ V ∧ p t ∈ U ∧ ∃ K, IsCompact K ∧ K ⊆ U ∧ ∀ᶠ s in 𝓝 t,
      φ s (p s) = p s ∧ (∀ z ∈ U, (φ s)^[m] z = z → z ∈ K) ∧
      (s ≠ t → (∀ z ∈ U, (φ s)^[m] z = z →
          (ContinuousLinearMap.id ℝ E - fderiv ℝ (φ s)^[m] z).IsInvertible) ∧
        ∃ q, minimalPeriod (φ s) q = m ∧
          {z | z ∈ U ∧ (φ s)^[m] z = z} = insert (p s) (range fun i : Fin m ↦ (φ s)^[i] q)) := by
  have hpt : φ t (p t) = p t := hfix.self_of_nhds
  -- The zeros of `g s` near `0` (`TauCeti.exists_pos_setOf_apply_eq_zero_transcritical`).
  obtain ⟨r, hr, -, -, C, hprio, hbij⟩ := exists_pos_setOf_apply_eq_zero_transcritical
    (by rw [show uncurry g = _ from funext fun q ↦ hg q.1 q.2]
        exact contDiffAt_iterate_add_sub hφ₂ hp hpt m)
    (hfix.mono fun s hs ↦ by rw [hg, add_zero, iterate_fixed hs, sub_self]) hD hB hH univ_mem
  -- The radius `a ≤ r / 2` of `U`, inside `V`, and a radius `b ≤ a / 2` on which `φ s` maps into
  -- `U` for `s` near `t`.
  obtain ⟨a₀, ha₀, ha₀V⟩ := Metric.mem_nhds_iff.1 hV
  set a := min a₀ (r / 2)
  have ha : 0 < a := lt_min ha₀ (by positivity)
  -- Near `(t, p t)`, `φ s` maps into `U` and fixes only `p s`
  -- (`ContDiffAt.eventually_eq_of_apply_eq_of_continuousAt`).
  obtain ⟨b₀, hb₀, hb₀φ⟩ := Metric.eventually_nhds_iff.1
    ((hφ₂.continuousAt.tendsto.eventually (hpt ▸ ball_mem_nhds (p t) ha)).and
      (hφ₂.eventually_eq_of_apply_eq_of_continuousAt two_ne_zero (by
        rw [← fderiv_slice_right (hφ₂.differentiableAt two_ne_zero)]
        simp only [uncurry_apply_pair]
        exact hP.isInvertible_id_sub_fderiv) hp.continuousAt rfl hfix))
  set b := min b₀ (a / 2)
  have hb : 0 < b := lt_min hb₀ (by positivity)
  have hCt : Tendsto (fun s ↦ C * |s - t|) (𝓝 t) (𝓝 0) := by
    simpa using (show Continuous fun s : ℝ ↦ C * |s - t| by fun_prop).tendsto t
  refine ⟨⟨ball (p t) a, isOpen_ball⟩, (ball_subset_ball (min_le_left _ _)).trans ha₀V,
    mem_ball_self ha, closedBall (p t) b, isCompact_closedBall _ _,
    closedBall_subset_ball (by linarith [min_le_right b₀ (a / 2)]), ?_⟩
  filter_upwards [hfix, hp.continuousAt.tendsto.eventually (ball_mem_nhds (p t) (half_pos hb)),
    hCt.eventually (gt_mem_nhds (half_pos hb)), ball_mem_nhds t hb₀, hprio,
    eventually_nhdsWithin_iff.1 (hbij 1 one_pos)] with s hfs hps hCs hb₀s hpriors hbijs
  -- The points of `U` fixed by `φ_s^m` are `p s` plus the zeros of `g s`, within `b` of `p t`.
  obtain ⟨hSeq, hSb⟩ := setOf_iterate_eq_image (hg s) hps (min_le_right _ _) (min_le_right _ _)
    fun y hy hgy ↦ (hpriors y hy hgy).trans_lt hCs
  refine ⟨hfs, fun z hz hfz ↦ mem_closedBall.2 (hSb z hz hfz).le, fun hst ↦ ?_⟩
  obtain ⟨ψ, hψ, hψp⟩ := hbijs hst
  refine ⟨fun z hz hfz ↦ ?_, ?_⟩
  · -- At `z = p s + y`, `1 - D(φ_s^m)_z = -D(g s)_y`, invertible at the zeros of `g s`.
    obtain ⟨y, hy, rfl⟩ : z ∈ (p s + ·) '' {y ∈ closedBall (0 : E) r | g s y = 0} :=
      hSeq ▸ ⟨hz, hfz⟩
    obtain ⟨w, hw, rfl⟩ := hψ.2.2 hy
    exact isInvertible_id_sub_fderiv_of_eq_sub (hg s) (hψp w hw).2
  -- Within `b` of `p t`, `φ s` maps into `U` and fixes only `p s`.
  have hb₀z (z : E) (hz : dist z (p t) < b) := hb₀φ (show dist (s, z) (t, p t) < b₀ by
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨hb₀s, hz.trans_le (min_le_left _ _)⟩)
  -- For `s ≠ t` they are `p s` and one orbit of least period `m`.
  refine exists_minimalPeriod_eq_and_setOf_eq hm hfs
    (hps.trans (by linarith [min_le_right b₀ (a / 2)])) hSeq (by rw [← hψ.ncard_eq, hcard]) hSb
    (fun z hz ↦ ?_) fun z hz ↦ (hb₀z z hz).2
  rw [mem_ball]
  simpa [hpt] using (hb₀z z hz).1

/-- **The transcritical resonance of a fixed point, from the derivatives of the iterate.** Under
the hypotheses of `TauCeti.exists_setOf_iterate_eq_insert_range_transcritical`, for a family `φ`
continuous in the parameter and the point together, `p t` has an open neighbourhood `U`, inside
any prescribed neighbourhood `V`, such that for all pairs `(s₀, s₁)` with `s₀ ≠ t` and `s₁ ≠ t`
both near `t` (in the product filter `𝓝[≠] t ×ˢ 𝓝[≠] t`, so on a common punctured window) there
are points `q₀` and `q₁` for which the `m`-th iterates of the straight homotopy
`Ψ (τ, z) = φ (s₀ + τ (s₁ - s₀)) z` from `φ s₀` to `φ s₁` form a transcritical resonance on `U`,
from the fixed point `p s₀` and the orbit of `q₀` to the fixed point `p s₁` and the orbit of
`q₁`. These four points are nondegenerate fixed points of the `m`-th iterates: `1 - D(φ_{s₀}^m)` is
invertible at `p s₀` and `q₀`, and `1 - D(φ_{s₁}^m)` at `p s₁` and `q₁`. -/
theorem exists_isTranscritical_iterate [FiniteDimensional ℝ E] {m : ℕ} (hm : m.Prime)
    (hφ : Continuous (uncurry φ))
    (hφ₂ : ContDiffAt ℝ 2 (uncurry φ) (t, p t))
    (hp : ContDiffAt ℝ 2 p t) (hfix : ∀ᶠ s in 𝓝 t, φ s (p s) = p s)
    (hP : IsNondegenerateFixedPt 𝓘(ℝ, E) (φ t) (p t)) {g : ℝ → E → E}
    (hg : ∀ s y, g s y = (φ s)^[m] (p s + y) - (p s + y))
    (hD : fderiv ℝ (g t) 0 = 0) (hB : ∀ w ≠ 0, fderiv ℝ (fderiv ℝ (g t)) 0 w w ≠ 0)
    (hH : ∀ w, deriv (fun s ↦ fderiv ℝ (g s) 0) t w +
        (2⁻¹ : ℝ) • fderiv ℝ (fderiv ℝ (g t)) 0 w w = 0 →
      (deriv (fun s ↦ fderiv ℝ (g s) 0) t + fderiv ℝ (fderiv ℝ (g t)) 0 w).IsInvertible)
    (hcard : {w | deriv (fun s ↦ fderiv ℝ (g s) 0) t w +
        (2⁻¹ : ℝ) • fderiv ℝ (fderiv ℝ (g t)) 0 w w = 0}.ncard = m + 1)
    {V : Set E} (hV : V ∈ 𝓝 (p t)) :
    ∃ U : Opens E, (U : Set E) ⊆ V ∧ p t ∈ U ∧ ∀ᶠ s in 𝓝[≠] t ×ˢ 𝓝[≠] t,
      ∃ φ₀ φ₁ : C(E, E), ⇑φ₀ = φ s.1 ∧ ⇑φ₁ = φ s.2 ∧ ∃ (Ψ : φ₀.Homotopy φ₁) (q₀ q₁ : E),
        (∀ τ z, Ψ (τ, z) = φ (s.1 + τ * (s.2 - s.1)) z) ∧
          (Ψ.iterate m).IsTranscritical U (p s.1) (p s.2) q₀ q₁ ∧
          (ContinuousLinearMap.id ℝ E - fderiv ℝ (φ s.1)^[m] (p s.1)).IsInvertible ∧
          (ContinuousLinearMap.id ℝ E - fderiv ℝ (φ s.2)^[m] (p s.2)).IsInvertible ∧
          (ContinuousLinearMap.id ℝ E - fderiv ℝ (φ s.1)^[m] q₀).IsInvertible ∧
          (ContinuousLinearMap.id ℝ E - fderiv ℝ (φ s.2)^[m] q₁).IsInvertible := by
  obtain ⟨U, hUV, hpU, K, hK, hKU, hev⟩ :=
    exists_setOf_iterate_eq_insert_range_transcritical hm hφ₂ hp hfix hP hg hD hB hH hcard hV
  obtain ⟨κ, hκ, hκP⟩ := Metric.eventually_nhds_iff.1 hev
  have hκP' (s : ℝ) (hs : |s - t| < κ) := hκP (by rwa [Real.dist_eq])
  have hball : ∀ᶠ s in 𝓝[≠] t, |s - t| < κ ∧ s ≠ t :=
    (eventually_nhdsWithin_of_eventually_nhds (Filter.eventually_of_mem (ball_mem_nhds t hκ)
      fun s h ↦ by rwa [mem_ball, Real.dist_eq] at h)).and self_mem_nhdsWithin
  refine ⟨U, hUV, hpU, ?_⟩
  filter_upwards [hball.prod_mk hball] with ⟨s₀, s₁⟩ ⟨⟨hs₀, hs₀t⟩, hs₁, hs₁t⟩
  obtain ⟨hinv₀, q₀, hq₀, hS₀⟩ := (hκP' s₀ hs₀).2.2 hs₀t
  obtain ⟨hinv₁, q₁, hq₁, hS₁⟩ := (hκP' s₁ hs₁).2.2 hs₁t
  obtain ⟨φ₀, φ₁, h₀, h₁, Ψ, hΨ, hΨT⟩ := exists_homotopy_isTranscritical hφ hm.one_lt hK hKU hs₀
    hs₁ (fun s hs ↦ (hκP' s hs).2.1) (hκP' s₀ hs₀).1 (hκP' s₁ hs₁).1 hq₀ hq₁ hS₀ hS₁
  -- The fixed points and the first points of the orbits are points of `U` fixed by the iterates.
  have hp₀ : p s₀ ∈ {z | z ∈ U ∧ (φ s₀)^[m] z = z} := hS₀ ▸ mem_insert _ _
  have hp₁ : p s₁ ∈ {z | z ∈ U ∧ (φ s₁)^[m] z = z} := hS₁ ▸ mem_insert _ _
  have hq₀U : q₀ ∈ {z | z ∈ U ∧ (φ s₀)^[m] z = z} :=
    hS₀ ▸ mem_insert_of_mem _ ⟨⟨0, hm.pos⟩, rfl⟩
  have hq₁U : q₁ ∈ {z | z ∈ U ∧ (φ s₁)^[m] z = z} :=
    hS₁ ▸ mem_insert_of_mem _ ⟨⟨0, hm.pos⟩, rfl⟩
  exact ⟨φ₀, φ₁, h₀, h₁, Ψ, q₀, q₁, hΨ, hΨT, hinv₀ _ hp₀.1 hp₀.2, hinv₁ _ hp₁.1 hp₁.2,
    hinv₀ _ hq₀U.1 hq₀U.2, hinv₁ _ hq₁U.1 hq₁U.2⟩

end TauCeti

end

open Filter Function Metric Set Topology TopologicalSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : ℝ → E → E} {t : ℝ} {x₀ : E}

/-- Near a point `(t, x₀)` fixed by every `φ s`, `s` near `t`, the family is, to first order,
`x ↦ x₀ + P (x - x₀)` with `P = D(φ t)_{x₀}`: the parameter does not enter at first order. -/
private theorem eventually_norm_apply_sub_le (hφd : DifferentiableAt ℝ (uncurry φ) (t, x₀))
    (hfix : ∀ᶠ s in 𝓝 t, φ s x₀ = x₀) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ p : ℝ × E in 𝓝 (t, x₀),
      ‖φ p.1 p.2 - (x₀ + fderiv ℝ (φ t) x₀ (p.2 - x₀))‖ ≤ η * (|p.1 - t| + ‖p.2 - x₀‖) := by
  set L := fderiv ℝ (uncurry φ) (t, x₀)
  have hL := hφd.hasFDerivAt
  have hP : HasFDerivAt (φ t) (L.comp (ContinuousLinearMap.inr ℝ ℝ E)) x₀ :=
    hL.comp x₀ (hasFDerivAt_prodMk_right t x₀)
  -- Along the parameter the family is constant at `x₀`, so `L` vanishes on `ℝ × {0}`.
  have hs : L.comp (ContinuousLinearMap.inl ℝ ℝ E) = 0 :=
    (hL.comp t (hasFDerivAt_prodMk_left t x₀)).unique
      ((hasFDerivAt_const x₀ t).congr_of_eventuallyEq (hfix.mono fun s hs ↦ by simpa using hs))
  have hLp (p : ℝ × E) : L p = fderiv ℝ (φ t) x₀ p.2 := by
    have h1 := congrArg (fun T : ℝ →L[ℝ] E ↦ T p.1) hs
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, zero_apply] at h1
    rw [hP.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      ← sub_eq_zero, ← map_sub, show p - (0, p.2) = (p.1, 0) by ext <;> simp, h1]
  filter_upwards [hL.isLittleO.def hη] with p hp
  rw [hLp] at hp
  simp only [uncurry_apply_pair, Prod.snd_sub] at hp
  have hfx : φ t x₀ = x₀ := hfix.self_of_nhds
  rw [hfx, sub_sub, ← Prod.mk.eta (p := p)] at hp
  refine hp.trans (mul_le_mul_of_nonneg_left ?_ hη.le)
  rw [Prod.norm_def, Real.norm_eq_abs]
  exact max_le_add_of_nonneg (abs_nonneg _) (norm_nonneg _)

variable {s σ ε d κ : ℝ} {m : ℕ} {U Z : Set E} {e : E → E} {P : E →L[ℝ] E}

/-- **The map permutes the rescaled fixed points as `P` permutes their limits.** Let the points
`x₀ + σ e(w)`, `w ∈ Z`, be the points of `U` fixed by `(φ s)^[m]`, with `e(w)` within `ε` of `w`,
for a set `Z` separated by `d` and mapped into itself by `P`. If `φ s` maps each of them into `U`,
to `x₀ + P (σ e(w))` up to `κ |σ|`, and `ε + κ + ‖P‖ ε < d`, then `φ s` maps `x₀ + σ e(w)` to
`x₀ + σ e(P w)`. -/
private theorem apply_add_smul_eq_add_smul_apply (hσ : σ ≠ 0)
    (hbij : BijOn (fun w ↦ x₀ + σ • e w) Z {x | x ∈ U ∧ (φ s)^[m] x = x})
    (he : ∀ w ∈ Z, dist (e w) w ≤ ε) (hsep : ∀ a ∈ Z, ∀ b ∈ Z, dist a b < d → a = b)
    (hPZ : ∀ w ∈ Z, P w ∈ Z)
    (hφ : ∀ w ∈ Z, ‖φ s (x₀ + σ • e w) - (x₀ + P (σ • e w))‖ ≤ κ * |σ|)
    (hU : ∀ w ∈ Z, φ s (x₀ + σ • e w) ∈ U) (hd : ε + κ + ‖P‖ * ε < d) {w : E} (hw : w ∈ Z) :
    φ s (x₀ + σ • e w) = x₀ + σ • e (P w) := by
  have hy : φ s (x₀ + σ • e w) ∈ {x | x ∈ U ∧ (φ s)^[m] x = x} :=
    ⟨hU w hw, by rw [← iterate_succ_apply, iterate_succ_apply', (hbij.mapsTo hw).2]⟩
  obtain ⟨w', hw', hw'eq⟩ := hbij.surjOn hy
  simp only at hw'eq
  suffices w' = P w by rw [← hw'eq, this]
  refine hsep w' hw' (P w) (hPZ w hw) ?_
  -- `σ e(w') = σ P e(w)` up to `κ |σ|`.
  have h1 : ‖e w' - P (e w)‖ ≤ κ := by
    have h := hφ w hw
    rw [← hw'eq, map_smul, add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs,
      mul_comm] at h
    exact le_of_mul_le_mul_right h (abs_pos.2 hσ)
  have h2 : dist (P (e w)) (P w) ≤ ‖P‖ * ε := by
    rw [dist_eq_norm, ← map_sub]
    exact (P.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((dist_eq_norm (e w) w).symm.trans_le (he w hw)) (norm_nonneg _))
  calc dist w' (P w) ≤ dist w' (e w') + dist (e w') (P (e w)) + dist (P (e w)) (P w) :=
        dist_triangle4 _ _ _ _
    _ ≤ ε + κ + ‖P‖ * ε := by
        rw [dist_comm w', dist_eq_norm (e w') (P (e w))]
        gcongr
        exact he w' hw'
    _ < d := hd

/-- If `φ s` is `x ↦ x₀ + P (x - x₀)` up to `κ |σ|` at `x₀ + σ v` with `‖v‖ ≤ R`, then it maps
`x₀ + σ v` into the ball of radius `ρ` about `x₀` as soon as `|σ| (‖P‖ R + κ) < ρ`. -/
private theorem apply_add_smul_mem_ball {R ρ : ℝ} {v : E} (hv : ‖v‖ ≤ R)
    (hφ : ‖φ s (x₀ + σ • v) - (x₀ + P (σ • v))‖ ≤ κ * |σ|) (hσρ : |σ| * (‖P‖ * R + κ) < ρ) :
    φ s (x₀ + σ • v) ∈ ball x₀ ρ := by
  rw [mem_ball, dist_eq_norm]
  have hP : ‖P (σ • v)‖ ≤ ‖P‖ * (|σ| * R) := by
    refine (P.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hv (abs_nonneg σ)
  calc ‖φ s (x₀ + σ • v) - x₀‖
      ≤ ‖φ s (x₀ + σ • v) - (x₀ + P (σ • v))‖ + ‖P (σ • v)‖ :=
        (norm_sub_le_norm_sub_add_norm_sub _ (x₀ + P (σ • v)) _).trans_eq
          (by rw [add_sub_cancel_left])
    _ < ρ := by nlinarith

/-- The set `Z = {0} ∪ {P^[i] w₀ | i < m}`, for a point `w₀` of least period `m > 0` under `P`,
contains every iterate `P^[i] w₀` and is mapped into itself by `P`. -/
private theorem iterate_mem_and_apply_mem {w₀ : E}
    (hZ : Z = insert 0 (range fun i : Fin m ↦ P^[i] w₀)) (hw₀ : minimalPeriod P w₀ = m)
    (hm : 0 < m) : (∀ i, P^[i] w₀ ∈ Z) ∧ ∀ w ∈ Z, P w ∈ Z := by
  have hper : IsPeriodicPt P m w₀ := hw₀ ▸ isPeriodicPt_minimalPeriod P w₀
  have hiterZ (i : ℕ) : P^[i] w₀ ∈ Z := by
    rw [hZ, ← hper.iterate_mod_apply]
    exact mem_insert_of_mem _ ⟨⟨i % m, Nat.mod_lt _ hm⟩, rfl⟩
  refine ⟨hiterZ, fun w hw ↦ ?_⟩
  rw [hZ] at hw
  rcases hw with rfl | ⟨i, rfl⟩
  · simp [hZ]
  · simpa only [← iterate_succ_apply'] using hiterZ (i + 1)

/-- **The fixed points of the `m`-th iterate at one parameter.** Let the points `x₀ + σ e(w)`,
`w ∈ Z`, be the points of `U₀` fixed by `(φ s)^[m]`, with `e(w)` within `ε` of `w`, where `Z`
consists of `0` and of the orbit `P^[i] w₀`, `i < m`, of a point of least period `m` under `P`, is
separated by `d` and bounded by `R₀`. If `φ s` is `x ↦ x₀ + P (x - x₀)` up to `κ |σ|` on the ball
of radius `|σ| (R₀ + ε)` about `x₀`, which lies in `U₀` with room to spare, and
`ε + κ + ‖P‖ ε < d`, then the points of a ball `B` about `x₀` fixed by `(φ s)^[m]` are `x₀` and
the orbit of `q = x₀ + σ e(w₀)`, which has least period `m`, and all lie within `|σ| (R₀ + ε)` of
`x₀`. -/
private theorem setOf_eq_insert_range {R₀ ρ : ℝ} {w₀ : E} {U₀ : Set E}
    (hσ : σ ≠ 0) (hbij : BijOn (fun w ↦ x₀ + σ • e w) Z {x | x ∈ U₀ ∧ (φ s)^[m] x = x})
    (he : ∀ w ∈ Z, dist (e w) w ≤ ε) (hsep : ∀ a ∈ Z, ∀ b ∈ Z, dist a b < d → a = b)
    (hd : ε + κ + ‖P‖ * ε < d) (hZ : Z = insert 0 (range fun i : Fin m ↦ P^[i] w₀))
    (hw₀ : minimalPeriod P w₀ = m) (hm : 0 < m) (hR₀ : ∀ w ∈ Z, ‖w‖ ≤ R₀)
    (hρ : ball x₀ ρ ⊆ U₀) (hσρ : |σ| * ((‖P‖ + 1) * (R₀ + ε) + κ) < ρ)
    (hφ : ∀ v, ‖v‖ ≤ R₀ + ε → ‖φ s (x₀ + σ • v) - (x₀ + P (σ • v))‖ ≤ κ * |σ|)
    (hx₀ : (φ s)^[m] x₀ = x₀) :
    {x | x ∈ ball x₀ ρ ∧ (φ s)^[m] x = x} =
        insert x₀ (range fun i : Fin m ↦ (φ s)^[i] (x₀ + σ • e w₀)) ∧
      minimalPeriod (φ s) (x₀ + σ • e w₀) = m ∧
      ∀ x, x ∈ ball x₀ ρ → (φ s)^[m] x = x → ‖x - x₀‖ ≤ |σ| * (R₀ + ε) := by
  have hσ' := abs_pos.2 hσ
  have h0Z : (0 : E) ∈ Z := hZ ▸ mem_insert _ _
  have hw₀Z : w₀ ∈ Z := hZ ▸ mem_insert_of_mem _ ⟨⟨0, hm⟩, rfl⟩
  have hε : 0 ≤ ε := dist_nonneg.trans (he 0 h0Z)
  have hR : 0 ≤ R₀ + ε := add_nonneg ((norm_nonneg _).trans (hR₀ 0 h0Z)) hε
  have hκ : 0 ≤ κ := by
    have h := (norm_nonneg _).trans (hφ 0 (by simpa using hR))
    nlinarith
  have hρ0 : 0 < ρ :=
    lt_of_le_of_lt (mul_nonneg hσ'.le (by nlinarith [norm_nonneg P])) hσρ
  have hew (w) (hw : w ∈ Z) : ‖e w‖ ≤ R₀ + ε := by
    calc ‖e w‖ = ‖w + (e w - w)‖ := by rw [add_sub_cancel]
      _ ≤ ‖w‖ + ‖e w - w‖ := norm_add_le _ _
      _ ≤ R₀ + ε := add_le_add (hR₀ w hw) (by rw [← dist_eq_norm]; exact he w hw)
  have hxw (w) (hw : w ∈ Z) : ‖x₀ + σ • e w - x₀‖ ≤ |σ| * (R₀ + ε) := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hew w hw) hσ'.le
  have hball (w) (hw : w ∈ Z) : x₀ + σ • e w ∈ ball x₀ ρ := by
    rw [mem_ball, dist_eq_norm]
    refine (hxw w hw).trans_lt (lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ hσ'.le) hσρ)
    nlinarith [norm_nonneg P]
  have hbij' : BijOn (fun w ↦ x₀ + σ • e w) Z {x | x ∈ ball x₀ ρ ∧ (φ s)^[m] x = x} :=
    ⟨fun w hw ↦ ⟨hball w hw, (hbij.mapsTo hw).2⟩, hbij.injOn,
      fun x hx ↦ hbij.surjOn ⟨hρ hx.1, hx.2⟩⟩
  obtain ⟨hiterZ, hPZ⟩ := iterate_mem_and_apply_mem hZ hw₀ hm
  have hstep (w) (hw : w ∈ Z) : φ s (x₀ + σ • e w) = x₀ + σ • e (P w) :=
    apply_add_smul_eq_add_smul_apply hσ hbij' he hsep hPZ (fun w hw ↦ hφ _ (hew w hw))
      (fun w hw ↦ apply_add_smul_mem_ball (hew w hw) (hφ _ (hew w hw)) (by nlinarith)) hd hw
  have hiter (i : ℕ) : (φ s)^[i] (x₀ + σ • e w₀) = x₀ + σ • e (P^[i] w₀) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [iterate_succ_apply', ih, hstep _ (hiterZ i), ← iterate_succ_apply' P]
  -- The point of `Z` sent to the trivial fixed point `x₀` is `0`.
  have hx₀' : x₀ + σ • e 0 = x₀ := by
    obtain ⟨w, hw, hwx⟩ := hbij'.surjOn ⟨mem_ball_self hρ0, hx₀⟩
    simp only [add_eq_left, smul_eq_zero, hσ, false_or] at hwx
    have h := he w hw
    rw [hwx, dist_comm, dist_zero_right] at h
    have hw0 : w = 0 := hsep w hw 0 h0Z (by rw [dist_zero_right]; nlinarith [norm_nonneg P])
    rw [← hw0, hwx, smul_zero, add_zero]
  refine ⟨?_, ?_, fun x hx hfx ↦ ?_⟩
  · rw [← hbij'.image_eq, hZ, image_insert_eq, ← range_comp]
    simp only [comp_def, hx₀', hiter]
  · rw [minimalPeriod_eq_minimalPeriod_iff.2 fun n ↦ ?_, hw₀]
    simp only [IsPeriodicPt, IsFixedPt, hiter]
    exact hbij'.injOn.eq_iff (hiterZ n) hw₀Z
  · obtain ⟨w, hw, rfl⟩ := hbij'.surjOn ⟨hx, hfx⟩
    exact hxw w hw

variable {M : E →L[ℝ] E} {Q : E →L[ℝ] E →L[ℝ] E}

/-- The transcritical bifurcation of zeros
(`TauCeti.exists_mem_nhds_setOf_apply_eq_zero_transcritical`) read on the fixed points of the
`m`-th iterates `(φ s)^[m]`, the zeros of `x ↦ (φ s)^[m] x - x`, which are nondegenerate. -/
private theorem exists_mem_nhds_setOf_iterate_eq_transcritical [FiniteDimensional ℝ E]
    (hφd : DifferentiableAt ℝ (uncurry φ) (t, x₀)) (hfix : ∀ᶠ s in 𝓝 t, φ s x₀ = x₀)
    (hdiff : ∀ᶠ p in 𝓝 (t, x₀), DifferentiableAt ℝ (φ p.1)^[m] p.2)
    (hA : HasFDerivAt (fun p : ℝ × E ↦ fderiv ℝ (φ p.1)^[m] p.2)
      ((ContinuousLinearMap.fst ℝ ℝ E).smulRight M + Q.comp (ContinuousLinearMap.snd ℝ ℝ E))
      (t, x₀))
    (hPm : fderiv ℝ (φ t) x₀ ^ m = 1) (hQ : ∀ w ≠ 0, Q w w ≠ 0)
    (hnd : ∀ w, M w + (2⁻¹ : ℝ) • Q w w = 0 → Injective (M + Q w)) :
    ∃ U ∈ 𝓝 x₀, {x | x ∈ U ∧ (φ t)^[m] x = x} = {x₀} ∧ ∀ ε > 0, ∀ᶠ s in 𝓝[≠] t,
      ∃ e : E → E, BijOn (fun w ↦ x₀ + (s - t) • e w) {w | M w + (2⁻¹ : ℝ) • Q w w = 0}
        {x | x ∈ U ∧ (φ s)^[m] x = x} ∧ ∀ w, M w + (2⁻¹ : ℝ) • Q w w = 0 →
          dist (e w) w ≤ ε ∧ DifferentiableAt ℝ (φ s)^[m] (x₀ + (s - t) • e w) ∧
            (1 - fderiv ℝ (φ s)^[m] (x₀ + (s - t) • e w)).det ≠ 0 := by
  set f : ℝ → E → E := fun s x ↦ (φ s)^[m] x - x
  have hfd : ∀ᶠ p in 𝓝 (t, x₀), DifferentiableAt ℝ (f p.1) p.2 :=
    hdiff.mono fun p hp ↦ hp.sub differentiableAt_id
  have hfA : HasFDerivAt (fun p : ℝ × E ↦ fderiv ℝ (f p.1) p.2)
      ((ContinuousLinearMap.fst ℝ ℝ E).smulRight M + Q.comp (ContinuousLinearMap.snd ℝ ℝ E))
      (t, x₀) := by
    refine (hA.sub_const (ContinuousLinearMap.id ℝ E)).congr_of_eventuallyEq ?_
    filter_upwards [hdiff] with p hp
    exact (hp.hasFDerivAt.sub (hasFDerivAt_id p.2)).fderiv
  have hf0 : ∀ᶠ s in 𝓝 t, f s x₀ = 0 := hfix.mono fun s hs ↦ by simp [f, iterate_fixed hs]
  have hP : HasFDerivAt (φ t) (fderiv ℝ (φ t) x₀) x₀ :=
    (hφd.comp x₀ (differentiableAt_const t |>.prodMk differentiableAt_id)).hasFDerivAt
  have hfD : fderiv ℝ (f t) x₀ = 0 := by
    have h : HasFDerivAt (f t) (fderiv ℝ (φ t) x₀ ^ m - ContinuousLinearMap.id ℝ E) x₀ :=
      (hP.iterate hfix.self_of_nhds m).sub (hasFDerivAt_id x₀)
    rw [h.fderiv, hPm]
    exact sub_self _
  have hset (s : ℝ) (U : Set E) : {x | x ∈ U ∧ f s x = 0} = {x | x ∈ U ∧ (φ s)^[m] x = x} := by
    simp only [f, sub_eq_zero]
  obtain ⟨U, hU, hUt, hU'⟩ :=
    exists_mem_nhds_setOf_apply_eq_zero_transcritical hfd hfA hf0 hfD hQ hnd
  refine ⟨U, hU, hset t U ▸ hUt, fun ε hε ↦ ?_⟩
  filter_upwards [hU' ε hε, self_mem_nhdsWithin] with s ⟨e, he, hew⟩ hst
  refine ⟨e, hset s U ▸ he, fun w hw ↦ ⟨(hew w hw).1, ?_⟩⟩
  obtain ⟨-, hd, hsign⟩ := hew w hw
  -- `D(f s) = D((φ s)^[m]) - 1`, whose determinant has a nonzero sign.
  have hdiff' : DifferentiableAt ℝ (φ s)^[m] (x₀ + (s - t) • e w) := by
    simpa [f] using hd.add differentiableAt_id
  refine ⟨hdiff', ?_⟩
  have hfd' : fderiv ℝ (f s) (x₀ + (s - t) • e w) =
      -(1 - fderiv ℝ (φ s)^[m] (x₀ + (s - t) • e w)) := by
    have h : HasFDerivAt (f s) (fderiv ℝ (φ s)^[m] (x₀ + (s - t) • e w) -
        ContinuousLinearMap.id ℝ E) (x₀ + (s - t) • e w) :=
      hdiff'.hasFDerivAt.sub (hasFDerivAt_id _)
    rw [h.fderiv, neg_sub, ContinuousLinearMap.one_def]
  have hinj (T : E →L[ℝ] E) : T.det ≠ 0 ↔ Injective T := by
    rw [ContinuousLinearMap.det, Ne, LinearMap.det_eq_zero_iff_ker_ne_bot, not_not,
      LinearMap.ker_eq_bot, ContinuousLinearMap.coe_coe]
  have hσ : SignType.sign ((s - t) ^ Module.finrank ℝ E) ≠ 0 := by
    exact sign_ne_zero.2 (pow_ne_zero _ (sub_ne_zero.2 hst))
  have hMQ : SignType.sign (M + Q w).det ≠ 0 := by
    simpa [sign_eq_zero_iff] using (hinj _).2 (hnd w hw)
  have hf' : (fderiv ℝ (f s) (x₀ + (s - t) • e w)).det ≠ 0 := by
    rw [← sign_ne_zero, hsign]
    exact mul_ne_zero hσ hMQ
  rw [hfd', hinj] at hf'
  refine (hinj _).2 fun a b hab ↦ hf' ?_
  simp only [neg_apply, hab]

/-- **The fixed points at one parameter, from the rescaled zeros.** Given, at a parameter `s ≠ t`,
the points `x₀ + (s - t) e(w)`, `w ∈ Z`, of `U₀` fixed by `(φ s)^[m]`, with `e(w)` within `ε` of
`w` and nondegenerate, and the first-order expansion of the family on the ball of radius `r₁` about
`(t, x₀)`, the points of the ball of radius `ρ` about `x₀` fixed by `(φ s)^[m]` are `x₀` and one
orbit of least period `m`, all within `|s - t| (R₀ + ε)` of `x₀` and nondegenerate, once
`|s - t| C < min r₁ ρ` for the constant `C` below. -/
private theorem exists_setOf_eq_insert_range {R₀ ρ r₁ : ℝ} {w₀ : E}
    {U₀ : Set E} (hst : s ≠ t)
    (hbij : ∃ e : E → E, BijOn (fun w ↦ x₀ + (s - t) • e w) Z {x | x ∈ U₀ ∧ (φ s)^[m] x = x} ∧
      ∀ w ∈ Z, dist (e w) w ≤ ε ∧ DifferentiableAt ℝ (φ s)^[m] (x₀ + (s - t) • e w) ∧
        (1 - fderiv ℝ (φ s)^[m] (x₀ + (s - t) • e w)).det ≠ 0)
    (hφr : ∀ y ∈ ball (t, x₀) r₁, ‖φ y.1 y.2 - (x₀ + P (y.2 - x₀))‖ ≤
      κ / (1 + R₀ + ε) * (|y.1 - t| + ‖y.2 - x₀‖))
    (hsep : ∀ a ∈ Z, ∀ b ∈ Z, dist a b < d → a = b) (hd : ε + κ + ‖P‖ * ε < d)
    (hZ : Z = insert 0 (range fun i : Fin m ↦ P^[i] w₀)) (hw₀ : minimalPeriod P w₀ = m)
    (hm : 0 < m) (hR₀ : ∀ w ∈ Z, ‖w‖ ≤ R₀) (hR₀ε : 0 ≤ R₀ + ε) (hκ : 0 < κ)
    (hρU : ball x₀ ρ ⊆ U₀) (hσ : |s - t| * ((‖P‖ + 1) * (R₀ + ε + 1) + κ + 1) < min r₁ ρ)
    (hx₀ : (φ s)^[m] x₀ = x₀) : ∃ q,
      {x | x ∈ ball x₀ ρ ∧ (φ s)^[m] x = x} = insert x₀ (range fun i : Fin m ↦ (φ s)^[i] q) ∧
      minimalPeriod (φ s) q = m ∧
      ∀ x, x ∈ ball x₀ ρ → (φ s)^[m] x = x → ‖x - x₀‖ ≤ |s - t| * (R₀ + ε) ∧
        DifferentiableAt ℝ (φ s)^[m] x ∧ (1 - fderiv ℝ (φ s)^[m] x).det ≠ 0 := by
  obtain ⟨e, he, hew⟩ := hbij
  rw [lt_min_iff] at hσ
  have hσ0 := abs_nonneg (s - t)
  have hP := norm_nonneg P
  have hσP : |s - t| * ((‖P‖ + 1) * (R₀ + ε)) ≤ |s - t| * ((‖P‖ + 1) * (R₀ + ε + 1)) :=
    mul_le_mul_of_nonneg_left (by nlinarith) hσ0
  have hσC : |s - t| * (R₀ + ε + 1) ≤ |s - t| * ((‖P‖ + 1) * (R₀ + ε + 1) + κ + 1) :=
    mul_le_mul_of_nonneg_left (by nlinarith) hσ0
  have hφs (v : E) (hv : ‖v‖ ≤ R₀ + ε) :
      ‖φ s (x₀ + (s - t) • v) - (x₀ + P ((s - t) • v))‖ ≤ κ * |s - t| := by
    have hσv := mul_le_mul_of_nonneg_left hv hσ0
    have h := hφr (s, x₀ + (s - t) • v) (by
      rw [mem_ball, Prod.dist_eq, Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_eq_abs]
      exact max_lt (by nlinarith) (by nlinarith))
    simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at h
    refine h.trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left hv (mul_nonneg hκ.le hσ0)]
  obtain ⟨hset, hper, hbd⟩ := setOf_eq_insert_range (sub_ne_zero.2 hst) he
    (fun w hw ↦ (hew w hw).1) hsep hd hZ hw₀ hm hR₀ hρU (by nlinarith) hφs hx₀
  refine ⟨_, hset, hper, fun x hx hfx ↦ ⟨hbd x hx hfx, ?_⟩⟩
  obtain ⟨w, hw, rfl⟩ := he.surjOn ⟨hρU hx, hfx⟩
  exact (hew w hw).2

/-- **Assembling the transcritical resonance.** For a continuous family `φ`, if the points of the
ball `B` of radius `ρ` about `x₀` fixed by `(φ s)^[m]` lie within `r < ρ` of `x₀` for
`|s - t| ≤ δ`, and at `s = t ∓ δ` they are `x₀`, fixed by `φ s`, and one orbit of least period
`m ≥ 2`, then the `m`-th iterates of the homotopy `τ ↦ φ (t - δ + 2 δ τ)` form a transcritical
resonance on `B`. -/
private theorem exists_isTranscritical_of_forall_norm_le [FiniteDimensional ℝ E]
    (hφ : Continuous (uncurry φ))
    {δ ρ r : ℝ} (hδ : 0 < δ) (hm : 1 < m) (hrρ : r < ρ)
    (hfix₀ : φ (t - δ) x₀ = x₀) (hfix₁ : φ (t + δ) x₀ = x₀)
    (hbd : ∀ s, |s - t| ≤ δ → ∀ x ∈ ball x₀ ρ, (φ s)^[m] x = x → ‖x - x₀‖ ≤ r)
    (hend : ∀ s, |s - t| = δ → ∃ q, {x | x ∈ ball x₀ ρ ∧ (φ s)^[m] x = x} =
      insert x₀ (range fun i : Fin m ↦ (φ s)^[i] q) ∧ minimalPeriod (φ s) q = m) :
    ∃ (Ψ : (⟨φ (t - δ), hφ.uncurry_left _⟩ : C(E, E)).Homotopy ⟨φ (t + δ), hφ.uncurry_left _⟩)
      (q₀ q₁ : E), (∀ p, Ψ p = φ (t - δ + 2 * δ * p.1) p.2) ∧
      (Ψ.iterate m).IsTranscritical ⟨ball x₀ ρ, isOpen_ball⟩ x₀ x₀ q₀ q₁ := by
  let Ψ : (⟨φ (t - δ), hφ.uncurry_left _⟩ : C(E, E)).Homotopy ⟨φ (t + δ), hφ.uncurry_left _⟩ :=
    homotopyOfRealProd (F := fun p : ℝ × E ↦ φ (t - δ + 2 * δ * p.1) p.2)
      (hφ.comp (f := fun p : ℝ × E ↦ (t - δ + 2 * δ * p.1, p.2)) (by fun_prop))
      (fun z ↦ by simp) (fun z ↦ by simp only [mul_one, ContinuousMap.coe_mk]; congr 1; ring)
  have hΨ (τ : unitInterval) : |t - δ + 2 * δ * τ - t| ≤ δ := by
    rw [abs_le]
    constructor <;> nlinarith [unitInterval.nonneg τ, unitInterval.le_one τ]
  have hΨp (p : unitInterval × E) : Ψ p = φ (t - δ + 2 * δ * p.1) p.2 :=
    homotopyOfRealProd_apply ..
  have hΨm (p : unitInterval × E) : Ψ.iterate m p = (φ (t - δ + 2 * δ * p.1))^[m] p.2 := by
    simp only [ContinuousMap.Homotopy.iterate_apply, hΨp]
  obtain ⟨q₀, hq₀, hq₀'⟩ := hend (t - δ) (by simp [abs_of_pos hδ])
  obtain ⟨q₁, hq₁, hq₁'⟩ := hend (t + δ) (by simp [abs_of_pos hδ])
  refine ⟨Ψ, q₀, q₁, hΨp, ⟨?_, hm, hfix₀, hfix₁, hq₀', hq₁', hq₀, hq₁⟩⟩
  -- The fixed points of the homotopy of iterates lie in a compact set inside the ball.
  refine ContinuousMap.Homotopy.isCompact_setOf_apply_eq_of_isCompact
    ((Ψ.iterate m).compContinuousMap (⟨ball x₀ ρ, isOpen_ball⟩ : Opens E).subtypeVal)
    (F := {p : unitInterval × E | p.2 ∈ closedBall x₀ r ∧ Ψ.iterate m p = p.2})
    ((isCompact_univ.prod (isCompact_closedBall x₀ _)).of_isClosed_subset
      ((isClosed_closedBall.preimage continuous_snd).inter
        (isClosed_eq (Ψ.iterate m).continuous continuous_snd)) fun p hp ↦ ⟨trivial, hp.1⟩)
    (fun p hp ↦ closedBall_subset_ball hrρ hp.1) fun τ z ↦ ?_
  simp only [ContinuousMap.Homotopy.compContinuousMap_apply, Opens.subtypeVal_apply,
    mem_ofPred_eq, mem_closedBall, dist_eq_norm, hΨm]
  exact ⟨fun h ↦ ⟨hbd _ (hΨ τ) z z.property h, h⟩, And.right⟩

/-- **A periodic orbit crossing a fixed point, from the derivatives of the family.** Let `φ s` be
a continuous family of self-maps of a finite-dimensional real normed space, differentiable at
`(t, x₀)` as a function of `(s, x)`, fixing `x₀` for `s` near `t`, and let `P = D(φ t)_{x₀}`
satisfy `Pᵐ = 1` with `m ≥ 2`. Suppose that the `m`-th iterates are differentiable near `(t, x₀)`
and that their derivative `(s, x) ↦ D((φ s)^[m])_x` has derivative `(σ, h) ↦ σ M + Q h` at
`(t, x₀)`, where `Q w w ≠ 0` for `w ≠ 0`, that the zeros of `G w = M w + Q w w / 2` are `0` and
the `P`-orbit of a point `w₀` of least period `m` under `P`, and that `M + Q w` is injective at
each of them. Then, for every small `ρ > 0` and then every `δ > 0` small enough depending on
`ρ`, the homotopy `τ ↦ φ (t - δ + 2 δ τ)` from `φ (t - δ)` to `φ (t + δ)` has `m`-th iterates
that form a transcritical resonance (`ContinuousMap.Homotopy.IsTranscritical`) on the ball of
radius `ρ` about `x₀`, from `x₀` and an orbit of least period `m` to `x₀` and another such orbit;
and the fixed points of `(φ s)^[m]` in that ball are nondegenerate for `0 < |s - t| ≤ δ`:
`(φ s)^[m]` is differentiable at each of them, with `det (1 - D((φ s)^[m])) ≠ 0` there. -/
theorem eventually_exists_isTranscritical_iterate [FiniteDimensional ℝ E] {w₀ : E}
    (hφ : Continuous (uncurry φ)) (hφd : DifferentiableAt ℝ (uncurry φ) (t, x₀))
    (hfix : ∀ᶠ s in 𝓝 t, φ s x₀ = x₀)
    (hdiff : ∀ᶠ p in 𝓝 (t, x₀), DifferentiableAt ℝ (φ p.1)^[m] p.2)
    (hA : HasFDerivAt (fun p : ℝ × E ↦ fderiv ℝ (φ p.1)^[m] p.2)
      ((ContinuousLinearMap.fst ℝ ℝ E).smulRight M + Q.comp (ContinuousLinearMap.snd ℝ ℝ E))
      (t, x₀))
    (hPm : fderiv ℝ (φ t) x₀ ^ m = 1) (hm : 1 < m) (hQ : ∀ w ≠ 0, Q w w ≠ 0)
    (hZ : {w | M w + (2⁻¹ : ℝ) • Q w w = 0} =
      insert 0 (range fun i : Fin m ↦ (fderiv ℝ (φ t) x₀)^[i] w₀))
    (hw₀ : minimalPeriod (fderiv ℝ (φ t) x₀) w₀ = m)
    (hnd : ∀ w, M w + (2⁻¹ : ℝ) • Q w w = 0 → Injective (M + Q w)) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ (Ψ : (⟨φ (t - δ), hφ.uncurry_left _⟩ :
        C(E, E)).Homotopy ⟨φ (t + δ), hφ.uncurry_left _⟩) (q₀ q₁ : E),
      (∀ p, Ψ p = φ (t - δ + 2 * δ * p.1) p.2) ∧
      (Ψ.iterate m).IsTranscritical ⟨ball x₀ ρ, isOpen_ball⟩ x₀ x₀ q₀ q₁ ∧
      ∀ s, |s - t| ≤ δ → s ≠ t → ∀ x ∈ ball x₀ ρ, (φ s)^[m] x = x →
        DifferentiableAt ℝ (φ s)^[m] x ∧ (1 - fderiv ℝ (φ s)^[m] x).det ≠ 0 := by
  set P := fderiv ℝ (φ t) x₀
  set Z := {w | M w + (2⁻¹ : ℝ) • Q w w = 0}
  obtain ⟨U₀, hU₀, hU₀t, hbij⟩ :=
    exists_mem_nhds_setOf_iterate_eq_transcritical hφd hfix hdiff hA hPm hQ hnd
  -- A bound `R₀` and a separation `d` of the finite set `Z`, and the tolerances `ε` and `κ`.
  have hZfin : Z.Finite := hZ ▸ (finite_range _).insert 0
  obtain ⟨R₀, hR₀⟩ : ∃ R₀, ∀ w ∈ Z, ‖w‖ ≤ R₀ :=
    (hZfin.image norm).bddAbove.imp fun _ hR w hw ↦ hR (mem_image_of_mem _ hw)
  obtain ⟨d, hd, hsep⟩ := hZfin.exists_pos_forall_eq_of_dist_lt (injOn_id Z)
  obtain ⟨ε, hε, κ, hκ0, hεd⟩ : ∃ ε > 0, ∃ κ > 0, ε + κ + ‖P‖ * ε < d := by
    refine ⟨d / (4 * (‖P‖ + 1)), by positivity, d / 4, by positivity, ?_⟩
    have : (‖P‖ + 1) * (d / (4 * (‖P‖ + 1))) = d / 4 := by field_simp
    linarith
  have hR₀ε : 0 ≤ R₀ + ε := add_nonneg ((norm_nonneg _).trans (hR₀ 0 (hZ ▸ mem_insert _ _))) hε.le
  obtain ⟨r₁, hr₁, hφr⟩ := Metric.eventually_nhds_iff_ball.1
    (eventually_norm_apply_sub_le hφd hfix (η := κ / (1 + R₀ + ε)) (div_pos hκ0 (by linarith)))
  obtain ⟨r₂, hr₂, hfixr⟩ := Metric.eventually_nhds_iff.1 hfix
  obtain ⟨r₃, hr₃, hbijr⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 (hbij ε hε))
  obtain ⟨ρ₀, hρ₀, hρ₀U⟩ := Metric.mem_nhds_iff.1 hU₀
  filter_upwards [Ioo_mem_nhdsGT hρ₀] with ρ ⟨hρ, hρρ₀⟩
  have hρU : ball x₀ ρ ⊆ U₀ := (ball_subset_ball hρρ₀.le).trans hρ₀U
  set C := (‖P‖ + 1) * (R₀ + ε + 1) + κ + 1
  have hCR : R₀ + ε + 1 ≤ C := by nlinarith [norm_nonneg P]
  have hC : 1 ≤ C := by linarith
  filter_upwards [Ioo_mem_nhdsGT (show 0 < min (min r₁ r₂) (min r₃ ρ) / C by positivity)]
    with δ ⟨hδ, hδC⟩
  rw [lt_div_iff₀ (by linarith), lt_min_iff, lt_min_iff, lt_min_iff] at hδC
  obtain ⟨⟨hδr₁, hδr₂⟩, hδr₃, hδρ⟩ := hδC
  have hδ1 : δ ≤ δ * C := le_mul_of_one_le_right hδ.le hC
  have key (s : ℝ) (hs : |s - t| ≤ δ) (hst : s ≠ t) := by
    have hsC : |s - t| * C ≤ δ * C := mul_le_mul_of_nonneg_right hs (by linarith)
    exact exists_setOf_eq_insert_range hst (hbijr (by rw [Real.dist_eq]; linarith) hst) hφr hsep
      hεd hZ hw₀ (by omega) hR₀ hR₀ε hκ0 hρU (lt_min (by linarith) (by linarith))
      (iterate_fixed (hfixr (by rw [Real.dist_eq]; linarith)) m)
  -- Every fixed point of `(φ s)^[m]` in the ball lies within `δ (R₀ + ε)` of `x₀`.
  have hbd (s : ℝ) (hs : |s - t| ≤ δ) (x : E) (hx : x ∈ ball x₀ ρ) (hfx : (φ s)^[m] x = x) :
      ‖x - x₀‖ ≤ δ * (R₀ + ε) := by
    rcases eq_or_ne s t with rfl | hst
    · rw [mem_singleton_iff.1 (hU₀t ▸ ⟨hρU hx, hfx⟩ : x ∈ ({x₀} : Set E)), sub_self, norm_zero]
      positivity
    · obtain ⟨q, -, -, h⟩ := key s hs hst
      exact (h x hx hfx).1.trans (mul_le_mul_of_nonneg_right hs hR₀ε)
  have hδR : δ * (R₀ + ε) ≤ δ * C := mul_le_mul_of_nonneg_left (by linarith) hδ.le
  obtain ⟨Ψ, q₀, q₁, hΨ, hΨt⟩ := exists_isTranscritical_of_forall_norm_le hφ hδ hm (by linarith)
    (hfixr (by rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ]; linarith))
    (hfixr (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ]; linarith))
    hbd fun s hs ↦ (key s hs.le (by rintro rfl; rw [sub_self, abs_zero] at hs; exact hδ.ne hs)).imp
      fun _ h ↦ ⟨h.1, h.2.1⟩
  exact ⟨Ψ, q₀, q₁, hΨ, hΨt, fun s hs hst x hx hfx ↦ ((key s hs hst).choose_spec.2.2 x hx hfx).2⟩

end TauCeti
