/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance
public import TauCeti.Topology.MetricSpace.DiscreteEnergy.Cyclic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Pi
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Segment.Basic

/-!
# The first variation of the cyclic discrete energy

Let `M` be a Riemannian manifold whose distance is the Riemannian distance, and let `r > 0` be a
radius such that the tangent ball of radius `r` at every point is a normal domain; on a compact
manifold such a radius exists
(`IsCompact.exists_pos_contMDiffAt_riemannianExp_smul_riemannianLog`). A closed broken geodesic
with `n + 1` breaks is recorded by its vertices `q : Fin (n + 1) → M`, read cyclically, and the
time steps `τ` of its edges; its energy is the cyclic discrete energy
`E(q) = ½ ∑ᵢ dist(q i, q (i - 1))² / τ i` (`TauCeti.cyclicDiscreteEnergy`). This file treats `E` as
a function on the product manifold `Mⁿ⁺¹`, modelled on `ModelWithCorners.pi`, and computes its
first variation: the finite-dimensional, closed-loop analogue of the first variation formula for
the energy of paths (Milnor, *Morse Theory*, Theorem 12.2 and §16).

* **Smoothness.** On the open set of tuples whose consecutive vertices are closer than `r`, the
  squared distance of each edge is smooth in both of its end points
  (`TauCeti.Manifold.contMDiffAt_toReal_edist_sq`), and so `E` is smooth there
  (`TauCeti.Manifold.contMDiffOn_cyclicDiscreteEnergy`). For positive steps with
  `2 c τᵢ ≤ r²` the energy carrier `{E < c}` lies in this set, since every squared edge is at most
  `2 E τᵢ`, so `E` is smooth on the whole carrier
  (`TauCeti.Manifold.contMDiffOn_cyclicDiscreteEnergy_strictSublevel`).
* **The first variation formula.** The derivative of `x ↦ dist(p, x)²` at `x` is
  `-2 ⟪log_x p, ·⟫` (`TauCeti.Manifold.IsNormalDomain.mvfderiv_dist_sq_apply`). Summing over the
  two edges at each vertex gives
  `dE_q(v) = -∑ᵢ ⟪τᵢ⁻¹ log_{qᵢ} qᵢ₋₁ + τᵢ₊₁⁻¹ log_{qᵢ} qᵢ₊₁, vᵢ⟫`
  (`TauCeti.Manifold.mvfderiv_cyclicDiscreteEnergy_apply`). Along the edge `i + 1`, the geodesic
  segment `t ↦ exp_{qᵢ}((t / τᵢ₊₁) log_{qᵢ} qᵢ₊₁)` leaves `qᵢ` with velocity
  `τᵢ₊₁⁻¹ log_{qᵢ} qᵢ₊₁`, and along the edge `i` the segment from `qᵢ₋₁` arrives at `qᵢ` with
  velocity `-τᵢ⁻¹ log_{qᵢ} qᵢ₋₁`
  (`TauCeti.Manifold.IsNormalDomain.riemannianLog_eq_neg_mfderiv_riemannianExp_radial`). So the
  vector paired with `vᵢ` is the jump of the velocity of the closed broken geodesic at its vertex
  `qᵢ`, as in Milnor's formula.
* **Critical points.** Hence `q` is a critical point of `E` exactly when these jumps all vanish
  (`TauCeti.Manifold.mvfderiv_cyclicDiscreteEnergy_eq_zero_iff`): the broken geodesic has no
  corners. Constant tuples are critical points
  (`TauCeti.Manifold.mvfderiv_cyclicDiscreteEnergy_const`).

No positivity of the steps is needed for the formula: a step `τᵢ = 0` contributes nothing to `E`
and nothing to its derivative, through `0⁻¹ = 0`.

## Main results

* `TauCeti.Manifold.contMDiffOn_cyclicDiscreteEnergy`: the energy is smooth where consecutive
  vertices are closer than `r`.
* `TauCeti.Manifold.contMDiffOn_cyclicDiscreteEnergy_strictSublevel`: the energy is smooth on the
  energy carrier `{E < c}` when `2 c τᵢ ≤ r²`.
* `TauCeti.Manifold.mvfderiv_cyclicDiscreteEnergy_apply`: the first variation formula.
* `TauCeti.Manifold.mvfderiv_cyclicDiscreteEnergy_eq_zero_iff`: the critical points are the
  tuples at which the velocity jumps vanish.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  Theorem 12.2 and §16.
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

/-! ### Smoothness -/

/-- The squared distance `(x, y) ↦ dist x y ²` is smooth at every pair of points closer than a
radius whose tangent balls are normal domains. -/
private theorem contMDiffAt_dist_sq_prod (hr : ∀ x : M, IsNormalDomain I M x (ball 0 r))
    {x y : M} (hxy : dist x y < r) :
    ContMDiffAt (I.prod I) 𝓘(ℝ) ∞ (fun z : M × M ↦ dist z.1 z.2 ^ 2) (x, y) := by
  have h := contMDiffAt_toReal_edist_sq (W := univ) isOpen_univ (fun q _ ↦ hr q) (mem_univ x)
    (edist_lt_ofReal.2 hxy)
  simpa only [dist_edist] using h

/-- The squared distance between two vertices `q i` and `q j` of a tuple is smooth in the tuple,
where they are closer than a radius whose tangent balls are normal domains. -/
private theorem contMDiffAt_dist_sq_apply (hr : ∀ x : M, IsNormalDomain I M x (ball 0 r))
    {q : Fin (n + 1) → M} {i j : Fin (n + 1)} (hq : dist (q i) (q j) < r) :
    ContMDiffAt (ModelWithCorners.pi fun _ : Fin (n + 1) ↦ I) 𝓘(ℝ) ∞
      (fun q : Fin (n + 1) → M ↦ dist (q i) (q j) ^ 2) q :=
  (contMDiffAt_dist_sq_prod hr hq).comp (f := fun q : Fin (n + 1) → M ↦ (q i, q j)) q
    (contMDiff_apply.prodMk contMDiff_apply).contMDiffAt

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

/-! ### The first variation formula -/

/-- The derivative of the squared distance between two vertices `q i` and `q j` of a tuple is
`-2 ⟪log_{q i} (q j), vᵢ⟫ - 2 ⟪log_{q j} (q i), vⱼ⟫`. -/
private theorem mvfderiv_dist_sq_apply_apply (hr : ∀ x : M, IsNormalDomain I M x (ball 0 r))
    {q : Fin (n + 1) → M} {i j : Fin (n + 1)} (hq : dist (q i) (q j) < r)
    (v : TangentSpace (ModelWithCorners.pi fun _ : Fin (n + 1) ↦ I) q) :
    mvfderiv (ModelWithCorners.pi fun _ : Fin (n + 1) ↦ I)
        (fun q : Fin (n + 1) → M ↦ dist (q i) (q j) ^ 2) q v =
      -2 * inner ℝ (riemannianLog I M (q i) (ball 0 r) (q j)) (v i) +
        -2 * inner ℝ (riemannianLog I M (q j) (ball 0 r) (q i)) (v j) := by
  have hg := (contMDiffAt_dist_sq_prod hr hq).mdifferentiableAt (by simp)
  have hP : MDifferentiableAt (ModelWithCorners.pi fun _ : Fin (n + 1) ↦ I) (I.prod I)
      (fun q : Fin (n + 1) → M ↦ (q i, q j)) q :=
    mdifferentiableAt_apply.prodMk mdifferentiableAt_apply
  have hpair : mfderiv (ModelWithCorners.pi fun _ : Fin (n + 1) ↦ I) (I.prod I)
      (fun q : Fin (n + 1) → M ↦ (q i, q j)) q v = (v i, v j) := by
    rw [MDifferentiableAt.mfderiv_prod mdifferentiableAt_apply mdifferentiableAt_apply]
    simp only [mfderiv_apply]
    -- The product of the two coordinate projections sends `v` to its pair of coordinates, by
    -- definition; `v` is a tangent vector of the product, not syntactically a function, so the
    -- `simp` lemmas for `ContinuousLinearMap.prod` and `proj` do not see `v i`.
    rfl
  rw [show (fun q : Fin (n + 1) → M ↦ dist (q i) (q j) ^ 2) =
      (fun z : M × M ↦ dist z.1 z.2 ^ 2) ∘ fun q ↦ (q i, q j) from rfl,
    mvfderiv_comp_apply q hg hP, hpair]
  refine (hg.mvfderiv_prod_eq_add_apply _).trans ?_
  -- The first partial derivative is that of the distance to `q j`, read with the arguments swapped.
  have h1 := (hr (q j)).mvfderiv_dist_sq_apply subset_rfl (hr (q i)) subset_rfl
    (by rwa [dist_comm]) (v i)
  have h2 := (hr (q i)).mvfderiv_dist_sq_apply subset_rfl (hr (q j)) subset_rfl hq (v j)
  rw [show (fun y : M ↦ dist y (q j) ^ 2) = fun y ↦ dist (q j) y ^ 2 from
    funext fun y ↦ by rw [dist_comm]]
  exact congrArg₂ (· + ·) h1 h2

/-- **The first variation formula for the cyclic discrete energy.** At a tuple `q` whose
consecutive vertices are closer than a radius `r` whose tangent balls are normal domains, the
derivative of the energy along `v` is

`dE_q(v) = -∑ᵢ ⟪τᵢ⁻¹ log_{qᵢ} qᵢ₋₁ + τᵢ₊₁⁻¹ log_{qᵢ} qᵢ₊₁, vᵢ⟫`.

The vector paired with `vᵢ` is the jump at `qᵢ` of the velocity of the closed broken geodesic that
runs along the edge `i` during the step `τᵢ`. -/
theorem mvfderiv_cyclicDiscreteEnergy_apply (hr : ∀ x : M, IsNormalDomain I M x (ball 0 r))
    (τ : Fin (n + 1) → ℝ) {q : Fin (n + 1) → M} (hq : ∀ i, dist (q i) (q (i - 1)) < r)
    (v : TangentSpace (ModelWithCorners.pi fun _ : Fin (n + 1) ↦ I) q) :
    mvfderiv (ModelWithCorners.pi fun _ : Fin (n + 1) ↦ I) (cyclicDiscreteEnergy τ) q v =
      -∑ i, inner ℝ ((τ i)⁻¹ • riemannianLog I M (q i) (ball 0 r) (q (i - 1)) +
        (τ (i + 1))⁻¹ • riemannianLog I M (q i) (ball 0 r) (q (i + 1))) (v i) := by
  have hE : cyclicDiscreteEnergy (X := M) τ = fun q ↦
      ∑ i, ((2 * τ i)⁻¹ • fun q : Fin (n + 1) → M ↦ dist (q i) (q (i - 1)) ^ 2) q := by
    ext q
    rw [cyclicDiscreteEnergy_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul, mul_inv, div_eq_mul_inv]
    ring
  have hd : ∀ i, MDifferentiableAt (ModelWithCorners.pi fun _ : Fin (n + 1) ↦ I) 𝓘(ℝ)
      (fun q : Fin (n + 1) → M ↦ dist (q i) (q (i - 1)) ^ 2) q := fun i ↦
    (contMDiffAt_dist_sq_apply hr (hq i)).mdifferentiableAt (by simp)
  rw [hE, mvfderiv_fun_sum fun i _ ↦ (hd i).const_smul _, sum_apply]
  simp only [mvfderiv_const_smul_field, smul_apply, mvfderiv_dist_sq_apply_apply hr (hq _),
    smul_eq_mul]
  -- Read `v` as the family of its tangent vectors at the vertices, each in its own fibre.
  obtain ⟨w, rfl⟩ : ∃ w : ∀ i, TangentSpace I (q i), w = v := ⟨v, rfl⟩
  simp only [inner_add_left, real_inner_smul_left, Finset.sum_add_distrib]
  -- Reindex the edges by their initial vertex, so that each term pairs a vector with `wᵢ`.
  have hshift :
      ∑ i, (τ (i + 1))⁻¹ * inner ℝ (riemannianLog I M (q i) (ball 0 r) (q (i + 1))) (w i) =
        ∑ i, (τ i)⁻¹ * inner ℝ (riemannianLog I M (q (i - 1)) (ball 0 r) (q i)) (w (i - 1)) :=
    Fintype.sum_equiv (Equiv.addRight 1) _ _ fun i ↦ by
      rw [Equiv.coe_addRight, add_sub_cancel_right]
  rw [hshift, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- **The critical points of the cyclic discrete energy.** At a tuple `q` whose consecutive vertices
are closer than a radius `r` whose tangent balls are normal domains, the derivative of the energy
vanishes exactly when, at every vertex, the velocity `τᵢ₊₁⁻¹ log_{qᵢ} qᵢ₊₁` with which the closed
broken geodesic leaves `qᵢ` equals the velocity `-τᵢ⁻¹ log_{qᵢ} qᵢ₋₁` with which it arrives. -/
theorem mvfderiv_cyclicDiscreteEnergy_eq_zero_iff (hr : ∀ x : M, IsNormalDomain I M x (ball 0 r))
    (τ : Fin (n + 1) → ℝ) {q : Fin (n + 1) → M} (hq : ∀ i, dist (q i) (q (i - 1)) < r) :
    mvfderiv (ModelWithCorners.pi fun _ : Fin (n + 1) ↦ I) (cyclicDiscreteEnergy τ) q = 0 ↔
      ∀ i, (τ i)⁻¹ • riemannianLog I M (q i) (ball 0 r) (q (i - 1)) +
        (τ (i + 1))⁻¹ • riemannianLog I M (q i) (ball 0 r) (q (i + 1)) = 0 := by
  refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
  · -- Test the vanishing derivative against the velocity jump at `qᵢ`, placed in the slot `i`.
    set w : TangentSpace I (q i) := (τ i)⁻¹ • riemannianLog I M (q i) (ball 0 r) (q (i - 1)) +
      (τ (i + 1))⁻¹ • riemannianLog I M (q i) (ball 0 r) (q (i + 1))
    have h0 : mvfderiv (ModelWithCorners.pi fun _ : Fin (n + 1) ↦ I) (cyclicDiscreteEnergy τ) q
        (Pi.single (M := fun j ↦ TangentSpace I (q j)) i w) = 0 := by
      rw [h]
      -- `zero_apply` does not fire on `Pi.single i w`, a family of vectors in the fibres rather
      -- than syntactically a tangent vector of the product; the zero map evaluates to `0` by
      -- definition.
      rfl
    have hv := (mvfderiv_cyclicDiscreteEnergy_apply hr τ hq _).symm.trans h0
    rw [Fintype.sum_eq_single i fun j hj ↦ by rw [Pi.single_eq_of_ne hj, inner_zero_right],
      Pi.single_eq_same, neg_eq_zero] at hv
    exact inner_self_eq_zero.1 hv
  · ext v
    rw [mvfderiv_cyclicDiscreteEnergy_apply hr τ hq v]
    simp only [h, zero_apply, neg_eq_zero]
    exact Finset.sum_eq_zero fun i _ ↦ inner_zero_left _

/-- **Constant tuples are critical points of the cyclic discrete energy**: the closed broken
geodesic through a constant tuple is the constant loop, which has no corners. -/
theorem mvfderiv_cyclicDiscreteEnergy_const (hr : ∀ x : M, IsNormalDomain I M x (ball 0 r))
    (τ : Fin (n + 1) → ℝ) (x : M) :
    mvfderiv (ModelWithCorners.pi fun _ : Fin (n + 1) ↦ I) (cyclicDiscreteEnergy τ)
      (fun _ ↦ x) = 0 := by
  have hr0 : 0 < r := by simpa using (hr x).zero_mem
  refine (mvfderiv_cyclicDiscreteEnergy_eq_zero_iff hr τ fun _ ↦ by simpa using hr0).2
    fun _ ↦ ?_
  simp [(hr x).riemannianLog_self]

end TauCeti.Manifold
