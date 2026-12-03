/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Segment.Basic
public import TauCeti.Topology.MetricSpace.DiscreteEnergy.Cyclic

/-!
# Smoothness of the cyclic discrete energy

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

## Main results

* `TauCeti.Manifold.contMDiffAt_dist_sq_apply`: the squared distance between two vertices of a
  tuple is smooth in the tuple where they are closer than `r`.
* `TauCeti.Manifold.contMDiffOn_cyclicDiscreteEnergy`: the energy is smooth where consecutive
  vertices are closer than `r`.
* `TauCeti.Manifold.contMDiffOn_cyclicDiscreteEnergy_strictSublevel`: the energy is smooth on the
  energy carrier `{E < c}` when `2 c τᵢ ≤ r²`.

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

/-- The squared distance between two vertices `q i` and `q j` of a tuple is smooth in the tuple,
where they are closer than a radius whose tangent balls are normal domains. -/
theorem contMDiffAt_dist_sq_apply {ι : Type*} [Fintype ι]
    (hr : ∀ x : M, IsNormalDomain I M x (ball 0 r)) {q : ι → M} {i j : ι}
    (hq : dist (q i) (q j) < r) :
    ContMDiffAt (ModelWithCorners.pi fun _ : ι ↦ I) 𝓘(ℝ) ∞
      (fun q : ι → M ↦ dist (q i) (q j) ^ 2) q :=
  (contMDiffAt_dist_sq isOpen_univ (fun x _ ↦ hr x) (mem_univ _) hq).comp
    (f := fun q : ι → M ↦ (q i, q j)) q (contMDiff_apply.prodMk contMDiff_apply).contMDiffAt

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

end TauCeti.Manifold
