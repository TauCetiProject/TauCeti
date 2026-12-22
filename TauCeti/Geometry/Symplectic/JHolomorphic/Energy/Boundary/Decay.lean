/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Energy.Isoperimetric
import TauCeti.Geometry.Symplectic.JHolomorphic.Energy.Radial
import TauCeti.Topology.MetricSpace.Annulus

/-!
# Power decay of energy at a boundary puncture

Let `x₀` be a point of the real axis and let `u` solve `∂ₜu = J(u) ∂ₛu` on the punctured closed
half-disc `{0 ≤ im z} ∩ B_R(x₀) \ {x₀}`, with derivatives taken within the closed upper
half-plane, mapping the real axis into a subspace `L` on which a constant symplectic form `ω`
vanishes. Suppose that `ω` uniformly tames `J` along `u`, with constant `c`, that `‖J(u)‖ ≤ M`,
and that `u` has finite energy: `‖∂ₛu‖²` is integrable on the half-disc. The norm is that of a
fixed inner product compatible with `ω`. The bounds below hold for every `c` and carry information
when `c > 0`. Write

`E(r) = ∫_{{0 ≤ im z} ∩ B_r(x₀)} ‖∂ₛu‖²`

for the energy of the half-disc of radius `r`. No extension of `u` over the puncture is assumed.

* **Boundary control.** The energy of a punctured half-disc is controlled by the density of its
  outer half-circle alone: `2 c E(r) ≤ (1 + M)² r (r ∫₀^π ‖∂ₛu(x₀ + r e^{iθ})‖² dθ)`
  (`TauCeti.SymplecticForm.two_mul_mul_integral_norm_fderivWithin_one_sq_inter_ball_le`). The
  same bound with an inner half-circle of radius `a` in addition holds on every half-annulus
  (`TauCeti.SymplecticForm.two_mul_mul_integral_norm_fderivWithin_one_sq_upperHalfAnnulus_le`),
  by Stokes' theorem with the primitive `½ ω(x, ·)` of `ω`, which vanishes along `L`, and the
  isoperimetric inequality for arcs with endpoints in `L`. The inner term disappears in the limit:
  the energies of small half-discs tend to zero, and since `E` is finite, its radial derivative
  `E'(a) = a ∫₀^π ‖∂ₛu(x₀ + a e^{iθ})‖² dθ`
  (`TauCeti.hasDerivAt_integral_norm_fderivWithin_one_sq_inter_ball`) has `a E'(a)` arbitrarily
  small at arbitrarily small radii (`TauCeti.exists_mem_Ioo_mul_lt_of_hasDerivAt`).
* **The Euler inequality.** Hence `2 c E(r) ≤ (1 + M)² r E'(r)`
  (`TauCeti.SymplecticForm.mul_integral_norm_fderivWithin_one_sq_inter_ball_le_mul_deriv`).
* **Power decay.** So `E(r) / r^(2μ)` is nondecreasing, with `μ = c / (1 + M)²`, and
  `E(r) ≤ E(b) (r / b)^(2μ)` for `0 < r ≤ b < R`
  (`TauCeti.SymplecticForm.integral_norm_fderivWithin_one_sq_inter_ball_le_rpow`).

These are the boundary counterparts of
`TauCeti.SymplecticForm.integral_norm_fderiv_one_sq_punctured_disc_le`,
`TauCeti.SymplecticForm.mul_integral_norm_fderiv_one_sq_ball_le_mul_deriv` and
`TauCeti.SymplecticForm.integral_norm_fderiv_one_sq_ball_le_rpow` at an interior puncture. They
are the energy-decay step in the removal of boundary punctures of finite-energy holomorphic curves
with Lagrangian boundary conditions, in the flat model of a constant taming form and a linear
boundary subspace. The resulting pointwise decay of the derivative is
`TauCeti.SymplecticForm.exists_pos_norm_fderivWithin_le_rpow`, and the continuous extension over
the puncture is `TauCeti.SymplecticForm.exists_continuousOn_update_inter_of_finite_energy`. The
smooth extension, when `J` also maps `Lᗮ` into `L` along `L`, is
`TauCeti.SymplecticForm.exists_contDiffOn_update_inter_of_finite_energy`; the reduction of curved
boundary conditions to this model is a further step.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed.,
  Section 4.5 (removal of singularities, including boundary punctures with totally real boundary
  conditions).
-/

public section

open Complex MeasureTheory Metric Set Filter
open scoped Real RealInnerProductSpace Topology

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {ω : SymplecticForm V} {J₀ : AlmostComplexStructure V}
  {u : ℂ → V} {J : V → V →L[ℝ] V} {L : Submodule ℝ V} {x₀ : ℂ} {R c M : ℝ}

/-- **Boundary control of the energy of a punctured half-disc.** Let `u` solve
`∂ₜu = J(u) ∂ₛu` on the punctured closed half-disc `{0 ≤ im z} ∩ B_R(x₀) \ {x₀}` about a point
`x₀` of the real axis, with derivatives taken within the closed upper half-plane, and map the real
axis into a subspace `L` on which `ω` vanishes. If `u` is uniformly tamed by `ω` with constant `c`,
satisfies `‖J(u)‖ ≤ M` and has finite energy, then for `0 < r < R` twice the taming constant times
the energy of the half-disc of radius `r` is at most `(1 + M)²` times the boundary density
`r (r ∫₀^π ‖∂ₛu(x₀ + r e^{iθ})‖² dθ)` of its half-circle. The inner product is the fixed
compatible metric of `(ω, J₀)`, and the value of `u` at the puncture is unrestricted. -/
theorem two_mul_mul_integral_norm_fderivWithin_one_sq_inter_ball_le
    (hg : ∀ v w, ω v (J₀ w) = ⟪v, w⟫) (hx₀ : x₀.im = 0)
    (hu : ContDiffOn ℝ 2 u ({z | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀})))
    (hCR : ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀}),
      fderivWithin ℝ u {z | 0 ≤ z.im} z I = J (u z) (fderivWithin ℝ u {z | 0 ≤ z.im} z 1))
    (htame : ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀}), ∀ v : V,
      c * ‖v‖ ^ 2 ≤ ω v (J (u z) v))
    (hJ : ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀}), ‖J (u z)‖ ≤ M)
    (hLω : ∀ v ∈ L, ∀ w ∈ L, ω v w = 0)
    (huL : ∀ z ∈ ball x₀ R \ {x₀}, z.im = 0 → u z ∈ L)
    (henergy : IntegrableOn (fun z ↦ ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ^ 2)
      ({z | 0 ≤ z.im} ∩ ball x₀ R))
    {r : ℝ} (hr : r ∈ Ioo 0 R) :
    2 * c * (∫ z in {z : ℂ | 0 ≤ z.im} ∩ ball x₀ r, ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ^ 2) ≤
      (1 + M) ^ 2 * (r * (r * ∫ θ in 0..π,
        ‖fderivWithin ℝ u {z | 0 ≤ z.im} (circleMap x₀ r θ) 1‖ ^ 2)) := by
  refine mul_integral_norm_fderivWithin_one_sq_inter_ball_le_of_upperHalfAnnulus hx₀
    (hu.of_le one_le_two) henergy (sq_nonneg _) hr fun a ha ↦ ?_
  -- Bound the energy of the half-annulus between `a` and `r` by its two boundary densities.
  have hSsub : {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - x₀‖ ∧ ‖z - x₀‖ ≤ r} ⊆
      {z | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀}) := fun _ hz ↦
    ⟨hz.1, setOf_le_norm_sub_le_subset_ball_sdiff_singleton ha.1 hr.2 hz.2⟩
  exact ω.two_mul_mul_integral_norm_fderivWithin_one_sq_upperHalfAnnulus_le hg
    ha.1.le ha.2.le hx₀ (isOpen_ball.sdiff isClosed_singleton) (fun z hz ↦ (hSsub hz).2) hu
    (fun z hz ↦ hCR z (hSsub hz)) (fun z hz ↦ htame z (hSsub hz)) (fun z hz ↦ hJ z (hSsub hz))
    hLω huL

/-- **The Euler inequality for the energy at a boundary puncture.** Under the hypotheses of
`TauCeti.SymplecticForm.two_mul_mul_integral_norm_fderivWithin_one_sq_inter_ball_le`, the energy
`E(r)` of the half-disc of radius `r` about the puncture satisfies `2 c E(r) ≤ (1 + M)² r E'(r)`
for `0 < r < R`. -/
theorem mul_integral_norm_fderivWithin_one_sq_inter_ball_le_mul_deriv
    (hg : ∀ v w, ω v (J₀ w) = ⟪v, w⟫) (hx₀ : x₀.im = 0)
    (hu : ContDiffOn ℝ 2 u ({z | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀})))
    (hCR : ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀}),
      fderivWithin ℝ u {z | 0 ≤ z.im} z I = J (u z) (fderivWithin ℝ u {z | 0 ≤ z.im} z 1))
    (htame : ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀}), ∀ v : V,
      c * ‖v‖ ^ 2 ≤ ω v (J (u z) v))
    (hJ : ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀}), ‖J (u z)‖ ≤ M)
    (hLω : ∀ v ∈ L, ∀ w ∈ L, ω v w = 0)
    (huL : ∀ z ∈ ball x₀ R \ {x₀}, z.im = 0 → u z ∈ L)
    (henergy : IntegrableOn (fun z ↦ ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ^ 2)
      ({z | 0 ≤ z.im} ∩ ball x₀ R))
    {r : ℝ} (hr : r ∈ Ioo 0 R) :
    2 * c * (∫ z in {z : ℂ | 0 ≤ z.im} ∩ ball x₀ r, ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ^ 2) ≤
      (1 + M) ^ 2 * r * deriv (fun t ↦ ∫ z in {z : ℂ | 0 ≤ z.im} ∩ ball x₀ t,
        ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ^ 2) r := by
  rw [(hasDerivAt_integral_norm_fderivWithin_one_sq_inter_ball hx₀ (hu.of_le one_le_two)
    henergy hr).deriv]
  exact (ω.two_mul_mul_integral_norm_fderivWithin_one_sq_inter_ball_le hg hx₀ hu hCR htame hJ
    hLω huL henergy hr).trans_eq (mul_assoc _ _ _).symm

/-- **Power decay of the energy at a boundary puncture.** Under the hypotheses of
`TauCeti.SymplecticForm.two_mul_mul_integral_norm_fderivWithin_one_sq_inter_ball_le`, the energy
`E(r)` of the half-disc of radius `r` about the puncture satisfies
`E(r) ≤ E(b) (r / b)^(2c / (1 + M)²)` for `0 < r ≤ b < R`. -/
theorem integral_norm_fderivWithin_one_sq_inter_ball_le_rpow
    (hg : ∀ v w, ω v (J₀ w) = ⟪v, w⟫) (hx₀ : x₀.im = 0)
    (hu : ContDiffOn ℝ 2 u ({z | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀})))
    (hCR : ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀}),
      fderivWithin ℝ u {z | 0 ≤ z.im} z I = J (u z) (fderivWithin ℝ u {z | 0 ≤ z.im} z 1))
    (htame : ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀}), ∀ v : V,
      c * ‖v‖ ^ 2 ≤ ω v (J (u z) v))
    (hJ : ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀}), ‖J (u z)‖ ≤ M)
    (hLω : ∀ v ∈ L, ∀ w ∈ L, ω v w = 0)
    (huL : ∀ z ∈ ball x₀ R \ {x₀}, z.im = 0 → u z ∈ L)
    (henergy : IntegrableOn (fun z ↦ ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ^ 2)
      ({z | 0 ≤ z.im} ∩ ball x₀ R))
    {r b : ℝ} (hr : 0 < r) (hrb : r ≤ b) (hb : b < R) :
    (∫ z in {z : ℂ | 0 ≤ z.im} ∩ ball x₀ r, ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ^ 2) ≤
      (∫ z in {z : ℂ | 0 ≤ z.im} ∩ ball x₀ b, ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ^ 2) *
        (r / b) ^ (2 * c / (1 + M) ^ 2) := by
  exact integral_norm_fderivWithin_one_sq_inter_ball_le_rpow_of_mul_le_mul_deriv hx₀
    (hu.of_le one_le_two) henergy (sq_nonneg (1 + M)) (fun t ht ↦
      ω.mul_integral_norm_fderivWithin_one_sq_inter_ball_le_mul_deriv hg hx₀ hu hCR htame hJ hLω
        huL henergy ht) hr hrb hb

end TauCeti.SymplecticForm
