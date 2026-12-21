/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import TauCeti.Dynamics.PeriodicPts.Transcritical.Basic
public import TauCeti.Geometry.Manifold.MFDeriv.FixedPoint
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Data.Nat.Prime.Basic
import TauCeti.Analysis.Calculus.Bifurcation.Transcritical
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.ImplicitFunction.FixedPoint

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
prescribed one, such that for all `s₀ ≠ t` and `s₁ ≠ t` near `t`, the iterates of the straight
homotopy `τ ↦ φ (s₀ + τ (s₁ - s₀))` form a transcritical resonance of period `m` on `U`
(`ContinuousMap.Homotopy.IsTranscritical`). That is, for `s ≠ t` near `t` the points of `U` fixed by
`φ_s^m` are `p s` and the `m` points of one orbit of least period `m`, while along the homotopy no
fixed point of the `m`-th iterate leaves a compact subset of `U`. When `s₀ < t < s₁`, the orbit
shrinks onto `p s` as `s → t` and re-emerges on the other side: it crosses the fixed point.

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
`m` points of `U` fixed by `φ_s^m` and different from `p s`: these are all the others. The bound
`C |s - t|` keeps all fixed points of the `m`-th iterates along the homotopy in a closed ball inside
`U`, which gives the compactness.

## Main results

* `TauCeti.exists_isTranscritical_iterate`: the transcritical resonance of a family of maps at a
  fixed point, from the derivatives of the displacement of the `m`-th iterate.

## References

* K. R. Meyer, *Generic bifurcation of periodic points*, Trans. Amer. Math. Soc. 149 (1970),
  95–107.
* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*,
  J. Differential Geom. 44 (1996), 818–893.
-/

public section

open Filter Function Metric Set TopologicalSpace
open scoped Manifold Topology unitInterval

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : ℝ → E → E} {p : ℝ → E}
  {t : ℝ}

/-- The iterates of a family around a fixed point of `φ t` are `Cⁿ` jointly in the parameter and
the point, near that fixed point. -/
private theorem contDiffAt_iterate_add {n : WithTop ℕ∞} (hφ : ContDiffAt ℝ n (uncurry φ) (t, p t))
    (hp : ContDiffAt ℝ n p t) (hfix : φ t (p t) = p t) (k : ℕ) :
    ContDiffAt ℝ n (fun q : ℝ × E ↦ (φ q.1)^[k] (p q.1 + q.2)) (t, 0) ∧
      (φ t)^[k] (p t + 0) = p t := by
  induction k with
  | zero => exact ⟨(hp.comp _ contDiffAt_fst).add contDiffAt_snd, by
      rw [iterate_zero_apply, add_zero]⟩
  | succ k ih =>
    refine ⟨?_, by rw [iterate_succ_apply', ih.2, hfix]⟩
    have heq : (fun q : ℝ × E ↦ (φ q.1)^[k + 1] (p q.1 + q.2)) =
        fun q ↦ uncurry φ (q.1, (φ q.1)^[k] (p q.1 + q.2)) :=
      funext fun q ↦ iterate_succ_apply' _ _ _
    have hφ' : ContDiffAt ℝ n (uncurry φ) (t, (φ t)^[k] (p t + 0)) := by rw [ih.2]; exact hφ
    rw [heq]
    exact hφ'.comp (t, 0) (contDiffAt_fst.prodMk ih.1)

/-- **Near a nondegenerate fixed point, the branch is the only fixed point.** If `φ` is `C¹` at
`(t, p t)`, `p` is a branch of fixed points continuous at `t`, and `p t` is a nondegenerate fixed
point of `φ t`, then for `(s, z)` near `(t, p t)` the point `z` is fixed by `φ s` only for
`z = p s`. -/
private theorem eventually_eq_of_apply_eq [FiniteDimensional ℝ E]
    (hφ : ContDiffAt ℝ 1 (uncurry φ) (t, p t))
    (hp : ContinuousAt p t) (hfix : ∀ᶠ s in 𝓝 t, φ s (p s) = p s)
    (hP : IsNondegenerateFixedPt 𝓘(ℝ, E) (φ t) (p t)) :
    ∀ᶠ q : ℝ × E in 𝓝 (t, p t), φ q.1 q.2 = q.2 → q.2 = p q.1 := by
  -- The fixed points near `(t, p t)` are the graph of a continuation `ψ`, which is `p` near `t`.
  obtain ⟨ψ, -, -, hψ⟩ := hφ.exists_contDiffAt_and_eventually_apply_eq_iff one_ne_zero
    hP.isFixedPt (by
      rw [← fderiv_slice_right (hφ.differentiableAt one_ne_zero)]
      exact hP.isInvertible_id_sub_fderiv)
  have hψp : ∀ᶠ s in 𝓝 t, ψ s = p s := by
    have hpath : Tendsto (fun s ↦ (s, p s)) (𝓝 t) (𝓝 (t, p t)) :=
      (continuousAt_id.prodMk hp).tendsto
    filter_upwards [hpath.eventually hψ, hfix] with s h hs
    exact h.1 hs
  filter_upwards [hψ, (continuousAt_fst (p := (t, p t))).tendsto.eventually hψp] with q h hq hfq
  rw [← hq]
  exact (h.1 hfq).symm

/-- **An orbit of prime period from a count of periodic points.** Let `S` be a set of `m + 1`
points fixed by `f^[m]`, for a prime `m`, which `f` maps into itself and in which `x₀` is the only
point fixed by `f`. Then the points of `S` other than `x₀` form one orbit of least period `m`. -/
private theorem exists_minimalPeriod_eq_and_eq_insert_range {α : Type*} {f : α → α} {x₀ : α}
    {m : ℕ} (hm : m.Prime) {S : Set α} (hS : ∀ z ∈ S, f^[m] z = z) (hSf : ∀ z ∈ S, f z ∈ S)
    (hx₀ : x₀ ∈ S) (hfx₀ : f x₀ = x₀) (hfix : ∀ z ∈ S, f z = z → z = x₀)
    (hcard : S.ncard = m + 1) :
    ∃ q, minimalPeriod f q = m ∧ S = insert x₀ (range fun i : Fin m ↦ f^[i] q) := by
  have hfin : S.Finite := finite_of_ncard_pos (by omega)
  have hcard' : (S \ {x₀}).ncard = m := by
    have := ncard_sdiff_singleton_add_one hx₀ hfin
    omega
  obtain ⟨q, hqS, hqx₀⟩ :=
    nonempty_of_ncard_ne_zero (s := S \ {x₀}) (by rw [hcard']; exact hm.ne_zero)
  have hqx₀' : q ≠ x₀ := hqx₀
  -- `q` is not fixed by `f`, so its least period is the prime `m`.
  have hper : minimalPeriod f q = m := by
    rcases hm.eq_one_or_self_of_dvd _ (IsPeriodicPt.minimalPeriod_dvd (hS q hqS)) with h | h
    · exact absurd (hfix q hqS (minimalPeriod_eq_one_iff_isFixedPt.1 h)) hqx₀'
    · exact h
  -- Its orbit consists of `m` distinct points of `S` other than `x₀`, hence is all of them.
  have horbS (i : ℕ) : f^[i] q ∈ S := by
    induction i with
    | zero => exact hqS
    | succ i ih => rw [iterate_succ_apply']; exact hSf _ ih
  have hsub : (range fun i : Fin m ↦ f^[i] q) ⊆ S \ {x₀} := by
    rintro _ ⟨i, rfl⟩
    refine ⟨horbS i, fun h ↦ hqx₀' ?_⟩
    -- If `f^[i] q = x₀`, then `q = f^[m - i] (f^[i] q) = x₀`.
    have h' : f^[i] q = x₀ := h
    rw [← hS q hqS, ← Nat.sub_add_cancel i.isLt.le, iterate_add_apply, h', iterate_fixed hfx₀]
  have hinj : Injective fun i : Fin m ↦ f^[i] q := fun i j h ↦ Fin.ext <|
    iterate_injOn_Iio_minimalPeriod (by simp [hper]) (by simp [hper]) h
  have heq := eq_of_subset_of_ncard_le hsub
    (by rw [hcard', ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin])
    hfin.sdiff
  refine ⟨q, hper, ?_⟩
  rw [heq, insert_sdiff_singleton, insert_eq_of_mem hx₀]

/-- The displacement `(s, y) ↦ φ_s^k (p s + y) - (p s + y)` of the `k`-th iterate around a fixed
point of `φ t` is `Cⁿ` at `(t, 0)`. -/
private theorem contDiffAt_iterate_add_sub {n : WithTop ℕ∞}
    (hφ : ContDiffAt ℝ n (uncurry φ) (t, p t)) (hp : ContDiffAt ℝ n p t) (hfix : φ t (p t) = p t)
    (k : ℕ) :
    ContDiffAt ℝ n (fun q : ℝ × E ↦ (φ q.1)^[k] (p q.1 + q.2) - (p q.1 + q.2)) (t, 0) :=
  (contDiffAt_iterate_add hφ hp hfix k).1.sub ((hp.comp _ contDiffAt_fst).add contDiffAt_snd)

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

omit [NormedSpace ℝ E] in
/-- If the fixed points in `U` of the stages of a homotopy all lie in a compact subset of `U`, the
fixed points of the homotopy in `[0, 1] × U` form a compact set. -/
private theorem isCompact_setOf_apply_eq {F : I × E → E} (hF : Continuous F) {U : Opens E}
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U) (hfix : ∀ τ, ∀ z ∈ U, F (τ, z) = z → z ∈ K) :
    IsCompact {q : I × U | F (q.1, q.2) = q.2} := by
  set T : Set (I × E) := {q | q.2 ∈ K ∧ F q = q.2}
  have hT : IsCompact T := (isCompact_univ.prod hK).of_isClosed_subset
    ((hK.isClosed.preimage continuous_snd).inter (isClosed_eq hF continuous_snd))
    fun q hq ↦ ⟨mem_univ _, hq.1⟩
  have hind : Topology.IsInducing fun q : I × U ↦ (q.1, (q.2 : E)) :=
    Topology.IsInducing.id.prodMap Topology.IsInducing.subtypeVal
  have heq : {q : I × U | F (q.1, q.2) = q.2} = (fun q : I × U ↦ (q.1, (q.2 : E))) ⁻¹' T := by
    ext q
    exact ⟨fun h ↦ ⟨hfix q.1 q.2 q.2.property h, h⟩, fun h ↦ h.2⟩
  rw [heq]
  exact hind.isCompact_preimage' hT fun q hq ↦ ⟨(q.1, ⟨q.2, hKU hq.1⟩), rfl⟩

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
  let Ψ : φ₀.Homotopy φ₁ :=
    { toFun := fun q ↦ φ (s₀ + q.1 * (s₁ - s₀)) q.2
      continuous_toFun := hφ.comp (((continuous_const.add
        ((continuous_subtypeVal.comp continuous_fst).mul continuous_const))).prodMk continuous_snd)
      map_zero_left := fun z ↦ by simp only [Set.Icc.coe_zero, zero_mul, add_zero]; rfl
      map_one_left := fun z ↦ by simp only [Set.Icc.coe_one, one_mul, add_sub_cancel]; rfl }
  refine ⟨φ₀, φ₁, rfl, rfl, Ψ, fun τ z ↦ rfl, ?_, hm, hp₀, hp₁, hq₀, hq₁, hS₀, hS₁⟩
  -- The parameters of the homotopy stay within `κ` of `t`, so its fixed points in `U` lie in `K`.
  refine isCompact_setOf_apply_eq (Ψ.iterate m).continuous hK hKU fun τ z hz hfz ↦ ?_
  have hτ := (convex_ball t κ).add_smul_sub_mem (x := s₀) (y := s₁)
    (mem_ball.2 (by rwa [Real.dist_eq])) (mem_ball.2 (by rwa [Real.dist_eq])) τ.property
  rw [mem_ball, Real.dist_eq, smul_eq_mul] at hτ
  rw [ContinuousMap.Homotopy.iterate_apply] at hfz
  exact hKfix _ hτ z hz hfz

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
near `t` they are `p s` and the points of one orbit of least period `m`. -/
theorem exists_setOf_iterate_eq_insert_range [FiniteDimensional ℝ E] {m : ℕ} (hm : m.Prime)
    (hφ₂ : ContDiffAt ℝ 2 (uncurry φ) (t, p t))
    (hp : ContDiffAt ℝ 2 p t) (hfix : ∀ᶠ s in 𝓝 t, φ s (p s) = p s)
    (hP : IsNondegenerateFixedPt 𝓘(ℝ, E) (φ t) (p t)) {g : ℝ → E → E}
    (hg : ∀ s y, g s y = (φ s)^[m] (p s + y) - (p s + y))
    (hD : fderiv ℝ (g t) 0 = 0) (hB : ∀ w ≠ 0, fderiv ℝ (fderiv ℝ (g t)) 0 w w ≠ 0)
    (hH : ∀ w, deriv (fun s ↦ fderiv ℝ (g s) 0) t w +
        (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ (g t)) 0 w w = 0 →
      (deriv (fun s ↦ fderiv ℝ (g s) 0) t + fderiv ℝ (fderiv ℝ (g t)) 0 w).IsInvertible)
    (hcard : {w | deriv (fun s ↦ fderiv ℝ (g s) 0) t w +
        (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ (g t)) 0 w w = 0}.ncard = m + 1)
    {V : Set E} (hV : V ∈ 𝓝 (p t)) :
    ∃ U : Opens E, (U : Set E) ⊆ V ∧ p t ∈ U ∧ ∃ K, IsCompact K ∧ K ⊆ U ∧ ∀ᶠ s in 𝓝 t,
      φ s (p s) = p s ∧ (∀ z ∈ U, (φ s)^[m] z = z → z ∈ K) ∧
      (s ≠ t → ∃ q, minimalPeriod (φ s) q = m ∧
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
  -- Near `(t, p t)`, `φ s` maps into `U` and fixes only `p s` (`eventually_eq_of_apply_eq`).
  obtain ⟨b₀, hb₀, hb₀φ⟩ := Metric.eventually_nhds_iff.1
    ((hφ₂.continuousAt.tendsto.eventually (hpt ▸ ball_mem_nhds (p t) ha)).and
      (eventually_eq_of_apply_eq (hφ₂.of_le one_le_two) hp.continuousAt hfix hP))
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
  -- For `s ≠ t` they are `p s` and one orbit of least period `m`.
  obtain ⟨ψ, hψ, -⟩ := hbijs hst
  -- Within `b` of `p t`, `φ s` maps into `U` and fixes only `p s`.
  have hb₀z (z : E) (hz : dist z (p t) < b) := hb₀φ (show dist (s, z) (t, p t) < b₀ by
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨hb₀s, hz.trans_le (min_le_left _ _)⟩)
  refine exists_minimalPeriod_eq_and_setOf_eq hm hfs
    (hps.trans (by linarith [min_le_right b₀ (a / 2)])) hSeq (by rw [← hψ.ncard_eq, hcard]) hSb
    (fun z hz ↦ ?_) fun z hz ↦ (hb₀z z hz).2
  rw [mem_ball]
  simpa [hpt] using (hb₀z z hz).1

/-- **The transcritical resonance of a fixed point, from the derivatives of the iterate.** Under
the hypotheses of `TauCeti.exists_setOf_iterate_eq_insert_range`, for a family `φ` continuous in
the parameter and the point together, `p t` has an open neighbourhood `U`, inside any prescribed
neighbourhood `V`, such that for all `s₀ ≠ t` and `s₁ ≠ t` near `t` there are points `q₀` and `q₁`
for which the `m`-th iterates of the straight homotopy `Ψ (τ, z) = φ (s₀ + τ (s₁ - s₀)) z` from
`φ s₀` to `φ s₁` form a transcritical resonance on `U`, from the fixed point `p s₀` and the orbit of
`q₀` to the fixed point `p s₁` and the orbit of `q₁`. -/
theorem exists_isTranscritical_iterate [FiniteDimensional ℝ E] {m : ℕ} (hm : m.Prime)
    (hφ : Continuous (uncurry φ))
    (hφ₂ : ContDiffAt ℝ 2 (uncurry φ) (t, p t))
    (hp : ContDiffAt ℝ 2 p t) (hfix : ∀ᶠ s in 𝓝 t, φ s (p s) = p s)
    (hP : IsNondegenerateFixedPt 𝓘(ℝ, E) (φ t) (p t)) {g : ℝ → E → E}
    (hg : ∀ s y, g s y = (φ s)^[m] (p s + y) - (p s + y))
    (hD : fderiv ℝ (g t) 0 = 0) (hB : ∀ w ≠ 0, fderiv ℝ (fderiv ℝ (g t)) 0 w w ≠ 0)
    (hH : ∀ w, deriv (fun s ↦ fderiv ℝ (g s) 0) t w +
        (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ (g t)) 0 w w = 0 →
      (deriv (fun s ↦ fderiv ℝ (g s) 0) t + fderiv ℝ (fderiv ℝ (g t)) 0 w).IsInvertible)
    (hcard : {w | deriv (fun s ↦ fderiv ℝ (g s) 0) t w +
        (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ (g t)) 0 w w = 0}.ncard = m + 1)
    {V : Set E} (hV : V ∈ 𝓝 (p t)) :
    ∃ U : Opens E, (U : Set E) ⊆ V ∧ p t ∈ U ∧ ∀ᶠ s₀ in 𝓝[≠] t, ∀ᶠ s₁ in 𝓝[≠] t,
      ∃ φ₀ φ₁ : C(E, E), ⇑φ₀ = φ s₀ ∧ ⇑φ₁ = φ s₁ ∧ ∃ (Ψ : φ₀.Homotopy φ₁) (q₀ q₁ : E),
        (∀ τ z, Ψ (τ, z) = φ (s₀ + τ * (s₁ - s₀)) z) ∧
          (Ψ.iterate m).IsTranscritical U (p s₀) (p s₁) q₀ q₁ := by
  obtain ⟨U, hUV, hpU, K, hK, hKU, hev⟩ :=
    exists_setOf_iterate_eq_insert_range hm hφ₂ hp hfix hP hg hD hB hH hcard hV
  obtain ⟨κ, hκ, hκP⟩ := Metric.eventually_nhds_iff.1 hev
  have hκP' (s : ℝ) (hs : |s - t| < κ) := hκP (by rwa [Real.dist_eq])
  have hball : ∀ᶠ s in 𝓝[≠] t, |s - t| < κ ∧ s ≠ t :=
    (eventually_nhdsWithin_of_eventually_nhds (Filter.eventually_of_mem (ball_mem_nhds t hκ)
      fun s h ↦ by rwa [mem_ball, Real.dist_eq] at h)).and self_mem_nhdsWithin
  refine ⟨U, hUV, hpU, ?_⟩
  filter_upwards [hball] with s₀ ⟨hs₀, hs₀t⟩
  filter_upwards [hball] with s₁ ⟨hs₁, hs₁t⟩
  obtain ⟨q₀, hq₀, hS₀⟩ := (hκP' s₀ hs₀).2.2 hs₀t
  obtain ⟨q₁, hq₁, hS₁⟩ := (hκP' s₁ hs₁).2.2 hs₁t
  obtain ⟨φ₀, φ₁, h₀, h₁, Ψ, hΨ, hΨT⟩ := exists_homotopy_isTranscritical hφ hm.one_lt hK hKU hs₀
    hs₁ (fun s hs ↦ (hκP' s hs).2.1) (hκP' s₀ hs₀).1 (hκP' s₁ hs₁).1 hq₀ hq₁ hS₀ hS₁
  exact ⟨φ₀, φ₁, h₀, h₁, Ψ, q₀, q₁, hΨ, hΨT⟩

end TauCeti
