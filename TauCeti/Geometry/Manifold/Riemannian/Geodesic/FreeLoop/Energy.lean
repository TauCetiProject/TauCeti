/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Segment.Basic
public import TauCeti.Topology.MetricSpace.DiscreteEnergy.Cyclic

import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Segment.Differential

/-!
# Smoothness and critical points of the cyclic discrete energy

Let `M` be a Riemannian manifold whose distance is the Riemannian distance, and let `r > 0` be a
radius such that the tangent ball of radius `r` at every point is a normal domain; on a compact
manifold such a radius exists
(`IsCompact.exists_pos_contMDiffAt_riemannianExp_smul_riemannianLog`). A closed broken geodesic
with `n + 1` breaks is recorded by its vertices `q : Fin (n + 1) → M`, read cyclically, and the
time steps `τ` of its edges; its energy is the cyclic discrete energy
`E(q) = ½ ∑ᵢ dist(q i, q (i - 1))² / τ i` (`TauCeti.cyclicDiscreteEnergy`). This file treats `E` as
a function on the product manifold `Mⁿ⁺¹`, modelled on `ModelWithCorners.pi`, and shows that it is
smooth on its energy carriers: the closed-loop analogue of the smoothness of the energy on
Milnor's finite-dimensional approximations of the path space (Milnor, *Morse Theory*, §16).

The squared distance `(x, y) ↦ dist x y ²` is smooth in both of its end points where they are
closer than `r` (`TauCeti.Manifold.contMDiffAt_dist_sq`), so the squared distance between two
vertices of a tuple is smooth in the tuple (`TauCeti.Manifold.contMDiffAt_dist_sq_apply`). Hence
`E` is smooth on the open set of tuples whose consecutive vertices are closer than `r`
(`TauCeti.Manifold.contMDiffOn_cyclicDiscreteEnergy`). For positive steps with `2 c τᵢ ≤ r²` the
energy carrier `{E < c}` lies in this set, since every squared edge is at most `2 E τᵢ`, so `E` is
smooth on the whole carrier (`TauCeti.Manifold.contMDiffOn_cyclicDiscreteEnergy_strictSublevel`).

Its differential is computed edge by edge from that of the squared distance
(`TauCeti.Manifold.mvfderiv_dist_sq_apply_apply`): moving the vertex `q i` changes the two edges
meeting there, and the differential sends a family `w` of tangent vectors at the vertices to
`-∑ᵢ ⟪τᵢ⁻¹ • log_(q i) (q (i - 1)) + τᵢ₊₁⁻¹ • log_(q i) (q (i + 1)), w i⟫`
(`TauCeti.Manifold.mvfderiv_cyclicDiscreteEnergy_apply`). So `q` is a critical point exactly when
these balance at every vertex (`TauCeti.Manifold.mvfderiv_cyclicDiscreteEnergy_eq_zero_iff`). Since
`-log_(q i) (q (i - 1))` is the velocity with which the segment from `q (i - 1)` arrives at `q i`
(`TauCeti.Manifold.riemannianLog_eq_neg_mfderiv_riemannianExp_riemannianLog`), for positive steps
the balance says that the closed broken geodesic through `q`, each segment run over its step,
leaves every vertex with the velocity it arrived with
(`TauCeti.Manifold.mvfderiv_cyclicDiscreteEnergy_eq_zero_iff_mfderiv_riemannianExp`): the critical
points are the closed broken geodesics without corners, the closed-loop form of Milnor's
Theorem 16.2. For positive steps a critical point also runs at constant speed, every edge length
being a fixed multiple of its step
(`TauCeti.Manifold.exists_dist_eq_mul_of_mvfderiv_cyclicDiscreteEnergy_eq_zero`).

## Main results

* `TauCeti.Manifold.contMDiffOn_cyclicDiscreteEnergy`: the energy is smooth where consecutive
  vertices are closer than `r`.
* `TauCeti.Manifold.contMDiffOn_cyclicDiscreteEnergy_strictSublevel`: the energy is smooth on the
  energy carrier `{E < c}` when `2 c τᵢ ≤ r²`.
* `TauCeti.Manifold.mvfderiv_cyclicDiscreteEnergy_apply`: the differential of the energy.
* `TauCeti.Manifold.mvfderiv_cyclicDiscreteEnergy_eq_zero_iff`: the critical points are the tuples
  whose logarithms balance at every vertex.
* `TauCeti.Manifold.mvfderiv_cyclicDiscreteEnergy_eq_zero_iff_mfderiv_riemannianExp`: the critical
  points are the closed broken geodesics whose arrival and departure velocities agree at every
  vertex.
* `TauCeti.Manifold.exists_dist_eq_mul_of_mvfderiv_cyclicDiscreteEnergy_eq_zero`: for positive
  steps a critical point runs at constant speed.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  §16.
* M. Abouzaid, *Symplectic cohomology and Viterbo's theorem*, in *Free loop spaces in geometry and
  topology*, IRMA Lect. Math. Theor. Phys. 24, Eur. Math. Soc., 2015, §11.2.
-/

public section

open Bundle Manifold Metric Set
open scoped ContDiff Manifold

namespace TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] {n : ℕ} {r : ℝ}

/-- **The cyclic discrete energy is smooth** at every tuple whose consecutive vertices are closer
than a radius `r` whose tangent balls are normal domains. -/
theorem contMDiffAt_cyclicDiscreteEnergy (hr : ∀ x : M, IsNormalDomain I M x (ball 0 r))
    (τ : Fin (n + 1) → ℝ) {q : Fin (n + 1) → M} (hq : ∀ i, dist (q i) (q (i - 1)) < r) :
    ContMDiffAt (ModelWithCorners.pi fun _ : Fin (n + 1) ↦ I) 𝓘(ℝ) ∞
      (cyclicDiscreteEnergy τ) q := by
  rw [show cyclicDiscreteEnergy (X := M) τ = fun q ↦ (1 / 2) * ∑ i, dist (q i) (q (i - 1)) ^ 2 / τ i
    from funext (cyclicDiscreteEnergy_def τ)]
  exact contMDiffAt_const.mul
    (ContMDiffAt.sum (t := Finset.univ) fun i _ ↦
      (contMDiffAt_dist_sq_apply hr (hq i)).div_const (τ i))

/-- **The cyclic discrete energy is smooth** on the open set of tuples whose consecutive vertices
are closer than a radius `r` whose tangent balls are normal domains. -/
theorem contMDiffOn_cyclicDiscreteEnergy (hr : ∀ x : M, IsNormalDomain I M x (ball 0 r))
    (τ : Fin (n + 1) → ℝ) :
    ContMDiffOn (ModelWithCorners.pi fun _ : Fin (n + 1) ↦ I) 𝓘(ℝ) ∞
      (cyclicDiscreteEnergy τ) {q : Fin (n + 1) → M | ∀ i, dist (q i) (q (i - 1)) < r} :=
  fun _ hq ↦ (contMDiffAt_cyclicDiscreteEnergy hr τ hq).contMDiffWithinAt

/-- **The cyclic discrete energy is smooth on its energy carriers.** For positive steps `τ` and a
cut-off `c` with `2 c τᵢ ≤ r²` for every edge, every tuple of energy less than `c` has its
consecutive vertices closer than `r`, so the energy is smooth on the energy carrier `{E < c}`. -/
theorem contMDiffOn_cyclicDiscreteEnergy_strictSublevel
    (hr : ∀ x : M, IsNormalDomain I M x (ball 0 r)) {τ : Fin (n + 1) → ℝ} (hτ : ∀ i, 0 < τ i)
    {c : ℝ} (hc : ∀ i, 2 * c * τ i ≤ r ^ 2) :
    ContMDiffOn (ModelWithCorners.pi fun _ : Fin (n + 1) ↦ I) 𝓘(ℝ) ∞
      (cyclicDiscreteEnergy (X := M) τ) (cyclicDiscreteEnergyStrictSublevel τ c) := by
  refine (contMDiffOn_cyclicDiscreteEnergy hr τ).mono fun q hq i ↦ ?_
  have hr0 : 0 < r := by simpa using (hr (q i)).zero_mem
  have hsq : dist (q i) (q (i - 1)) ^ 2 < r ^ 2 :=
    (dist_sq_le_cyclicDiscreteEnergy_mul_step (fun j ↦ (hτ j).le) (hτ i) q).trans_lt
      ((mul_lt_mul_of_pos_right (by linarith [mem_cyclicDiscreteEnergyStrictSublevel.1 hq])
        (hτ i)).trans_le (hc i))
  exact (pow_lt_pow_iff_left₀ dist_nonneg hr0.le two_ne_zero).1 hsq

/-- **The differential of the cyclic discrete energy.** Let the tangent balls of radius `r` be
normal domains and let consecutive vertices of `q` be closer than `r`. Moving the vertex `q i`
changes the two edges that meet there, so the differential of the energy sends a family `w` of
tangent vectors `w i` at the vertices, that is a tangent vector of `Mⁿ⁺¹` at `q`, to

`-∑ᵢ ⟪τᵢ⁻¹ • log_(q i) (q (i - 1)) + τᵢ₊₁⁻¹ • log_(q i) (q (i + 1)), w i⟫`. -/
theorem mvfderiv_cyclicDiscreteEnergy_apply (hr : ∀ x : M, IsNormalDomain I M x (ball 0 r))
    (τ : Fin (n + 1) → ℝ) {q : Fin (n + 1) → M} (hq : ∀ i, dist (q i) (q (i - 1)) < r)
    (w : ∀ i, TangentSpace I (q i)) :
    mvfderiv (ModelWithCorners.pi fun _ : Fin (n + 1) ↦ I) (cyclicDiscreteEnergy τ) q w =
      -∑ i, inner ℝ ((τ i)⁻¹ • riemannianLog I M (q i) (ball 0 r) (q (i - 1)) +
        (τ (i + 1))⁻¹ • riemannianLog I M (q i) (ball 0 r) (q (i + 1)))
        (w i) := by
  -- The energy is a fixed linear combination `L` of the squared edge lengths `D`.
  let D : (Fin (n + 1) → M) → Fin (n + 1) → ℝ := fun q i ↦ dist (q i) (q (i - 1)) ^ 2
  let L : (Fin (n + 1) → ℝ) →L[ℝ] ℝ := ∑ i, ((1 / 2 : ℝ) * (τ i)⁻¹) • ContinuousLinearMap.proj i
  have hE : cyclicDiscreteEnergy (X := M) τ = L ∘ D := by
    funext q
    simp only [cyclicDiscreteEnergy_def, Function.comp_apply, L, D,
      FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hD : MDifferentiableAt (ModelWithCorners.pi fun _ : Fin (n + 1) ↦ I)
      𝓘(ℝ, Fin (n + 1) → ℝ) D q :=
    mdifferentiableAt_pi_space.2 fun i ↦
      (contMDiffAt_dist_sq_apply hr (hq i)).mdifferentiableAt (by simp)
  have hDi (i : Fin (n + 1)) :
      mvfderiv (ModelWithCorners.pi fun _ : Fin (n + 1) ↦ I) D q w i =
        -2 * inner ℝ (riemannianLog I M (q i) (ball 0 r) (q (i - 1))) (w i) -
          2 * inner ℝ (riemannianLog I M (q (i - 1)) (ball 0 r) (q i)) (w (i - 1)) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) i).mvfderiv_comp_apply
      hD w).symm.trans (mvfderiv_dist_sq_apply_apply hr (hq i) w)
  -- Reindexing by `i ↦ i + 1` reads the edge entering `q (i + 1)` at its starting vertex `q i`.
  have hshift : ∑ i, (τ i)⁻¹ * inner ℝ (riemannianLog I M (q (i - 1)) (ball 0 r) (q i))
        (w (i - 1)) =
      ∑ i, (τ (i + 1))⁻¹ * inner ℝ (riemannianLog I M (q i) (ball 0 r) (q (i + 1)))
        (w i) := by
    rw [← Equiv.sum_comp (Equiv.addRight (1 : Fin (n + 1)))]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Equiv.coe_addRight, add_sub_cancel_right]
  rw [hE]
  refine (L.mvfderiv_comp_apply hD w).trans ?_
  simp only [L, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, hDi, inner_add_left, real_inner_smul_left]
  rw [Finset.sum_add_distrib, ← hshift, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- **The critical points of the cyclic discrete energy.** Let the tangent balls of radius `r` be
normal domains and let consecutive vertices of `q` be closer than `r`. Then `q` is a critical
point of the energy exactly when at every vertex the two logarithms balance:

`τᵢ₊₁⁻¹ • log_(q i) (q (i + 1)) = -(τᵢ⁻¹ • log_(q i) (q (i - 1)))`.

The left side is the velocity with which the geodesic segment of duration `τᵢ₊₁` leaves `q i`
towards `q (i + 1)`; for the velocity with which the previous segment arrives at `q i`, see
`TauCeti.Manifold.mvfderiv_cyclicDiscreteEnergy_eq_zero_iff_mfderiv_riemannianExp`. -/
theorem mvfderiv_cyclicDiscreteEnergy_eq_zero_iff (hr : ∀ x : M, IsNormalDomain I M x (ball 0 r))
    (τ : Fin (n + 1) → ℝ) {q : Fin (n + 1) → M} (hq : ∀ i, dist (q i) (q (i - 1)) < r) :
    mvfderiv (ModelWithCorners.pi fun _ : Fin (n + 1) ↦ I) (cyclicDiscreteEnergy τ) q = 0 ↔
      ∀ i, (τ (i + 1))⁻¹ • riemannianLog I M (q i) (ball 0 r) (q (i + 1)) =
        -((τ i)⁻¹ • riemannianLog I M (q i) (ball 0 r) (q (i - 1))) := by
  refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
  · -- Test the differential against the balance vector `a` placed at the vertex `i` alone.
    set a : TangentSpace I (q i) := (τ i)⁻¹ • riemannianLog I M (q i) (ball 0 r) (q (i - 1)) +
      (τ (i + 1))⁻¹ • riemannianLog I M (q i) (ball 0 r) (q (i + 1)) with ha
    have hw := (mvfderiv_cyclicDiscreteEnergy_apply hr τ hq (Pi.single i a)).symm.trans
      (by rw [h])
    rw [Fintype.sum_eq_single i fun j hj ↦ by
      rw [Pi.single_eq_of_ne hj]; exact inner_zero_right _, Pi.single_eq_same] at hw
    have ha0 : a = 0 := (inner_self_eq_zero (𝕜 := ℝ)).1 (neg_eq_zero.1 hw)
    exact eq_neg_iff_add_eq_zero.2 ((add_comm _ _).trans (ha ▸ ha0))
  · -- State the vanishing for families of tangent vectors, the form the formula is stated in.
    have hzero (w : ∀ i, TangentSpace I (q i)) :
        mvfderiv (ModelWithCorners.pi fun _ : Fin (n + 1) ↦ I) (cyclicDiscreteEnergy τ) q w =
          0 := by
      rw [mvfderiv_cyclicDiscreteEnergy_apply hr τ hq w]
      simp only [h, add_neg_cancel, inner_zero_left, Finset.sum_const_zero, neg_zero]
    ext w
    exact hzero w

/-- **The critical points of the cyclic discrete energy are the closed broken geodesics without
corners.** Let the tangent balls of radius `r` be normal domains and let consecutive vertices of
`q` be closer than `r`. The geodesic segment `s ↦ exp_(q (i - 1)) (s • v)`, with
`v = log_(q (i - 1)) (q i)`, run over the duration `τᵢ`, arrives at `q i` with velocity
`τᵢ⁻¹ • d(exp_(q (i - 1)))_v v`, and the next segment leaves `q i` with velocity
`τᵢ₊₁⁻¹ • log_(q i) (q (i + 1))`. The tuple `q` is a critical point of the energy exactly when
these two velocities agree at every vertex. -/
theorem mvfderiv_cyclicDiscreteEnergy_eq_zero_iff_mfderiv_riemannianExp
    (hr : ∀ x : M, IsNormalDomain I M x (ball 0 r)) (τ : Fin (n + 1) → ℝ) {q : Fin (n + 1) → M}
    (hq : ∀ i, dist (q i) (q (i - 1)) < r) :
    mvfderiv (ModelWithCorners.pi fun _ : Fin (n + 1) ↦ I) (cyclicDiscreteEnergy τ) q = 0 ↔
      ∀ i, (τ (i + 1))⁻¹ • riemannianLog I M (q i) (ball 0 r) (q (i + 1)) =
        (τ i)⁻¹ • mfderiv 𝓘(ℝ, TangentSpace I (q (i - 1))) I (riemannianExp I M (q (i - 1)))
          (riemannianLog I M (q (i - 1)) (ball 0 r) (q i))
          (riemannianLog I M (q (i - 1)) (ball 0 r) (q i)) := by
  rw [mvfderiv_cyclicDiscreteEnergy_eq_zero_iff hr τ hq]
  refine forall_congr' fun i ↦ ?_
  rw [riemannianLog_eq_neg_mfderiv_riemannianExp_riemannianLog (x := q (i - 1)) (y := q i)
    (hr _) (hr _) (by rw [dist_comm]; exact hq i)]
  -- The arrival velocity lives in the tangent space at `exp (log (q i))`, which is the tangent
  -- space at `q i` only up to definitional unfolding, so `smul_neg` is applied by unification.
  exact Iff.of_eq (congrArg _ ((congrArg Neg.neg (smul_neg _ _)).trans (neg_neg _)))

/-- **Critical points of the cyclic discrete energy run at constant speed.** Let the tangent balls
of radius `r` be normal domains, let the steps be positive and let consecutive vertices of `q` be
closer than `r`. If `q` is a critical point of the energy, every edge is traversed at the same
speed `c`: `dist (q i) (q (i - 1)) = c * τᵢ` for every `i`. -/
theorem exists_dist_eq_mul_of_mvfderiv_cyclicDiscreteEnergy_eq_zero
    (hr : ∀ x : M, IsNormalDomain I M x (ball 0 r)) {τ : Fin (n + 1) → ℝ} (hτ : ∀ i, 0 < τ i)
    {q : Fin (n + 1) → M} (hq : ∀ i, dist (q i) (q (i - 1)) < r)
    (h : mvfderiv (ModelWithCorners.pi fun _ : Fin (n + 1) ↦ I) (cyclicDiscreteEnergy τ) q = 0) :
    ∃ c, ∀ i, dist (q i) (q (i - 1)) = c * τ i := by
  -- The speed `s i` of the edge entering `q i` equals that of the edge leaving it.
  set s : Fin (n + 1) → ℝ := fun i ↦ (τ i)⁻¹ * dist (q i) (q (i - 1))
  have hstep (i : Fin (n + 1)) : s (i + 1) = s i := by
    have hi := congrArg norm ((mvfderiv_cyclicDiscreteEnergy_eq_zero_iff hr τ hq).1 h i)
    have hnext : q (i + 1) ∈ ball (q i) r := by
      simpa [mem_ball, dist_comm, add_sub_cancel_right] using hq (i + 1)
    rw [norm_neg, norm_smul, norm_smul, Real.norm_of_nonneg (inv_pos.2 (hτ _)).le,
      Real.norm_of_nonneg (inv_pos.2 (hτ _)).le,
      ← (hr (q i)).dist_eq_norm_riemannianLog_of_mem_ball subset_rfl hnext,
      ← (hr (q i)).dist_eq_norm_riemannianLog_of_mem_ball subset_rfl
        (mem_ball'.2 (hq i))] at hi
    simpa only [s, add_sub_cancel_right, dist_comm (q (i + 1))] using hi
  have hconst (i : Fin (n + 1)) : s i = s 0 :=
    Fin.induction rfl (fun j ih ↦ by rw [← Fin.coeSucc_eq_succ, hstep, ih]) i
  refine ⟨s 0, fun i ↦ ?_⟩
  rw [← hconst i]
  simp only [s]
  rw [inv_mul_eq_div, div_mul_cancel₀ _ (hτ i).ne']

end TauCeti.Manifold
