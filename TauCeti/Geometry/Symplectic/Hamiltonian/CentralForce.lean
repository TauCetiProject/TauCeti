/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Standard
public import TauCeti.Analysis.InnerProductSpace.NormPow
public import TauCeti.Analysis.InnerProductSpace.Gram.Pair
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import TauCeti.Analysis.Calculus.FDeriv.ConstantDirection
import TauCeti.Analysis.Calculus.MeanValue

/-!
# Central forces and the Kepler problem

Let `V` be a finite-dimensional real inner product space, with phase space `V × V` of positions
`q` and momenta `p` and standard symplectic form `ω₀ = Σ dqᵢ ∧ dpᵢ`. A particle of mass `m` in a
central potential `U` has Hamiltonian `H(q, p) = ‖p‖² / (2m) + U(‖q‖)`
(`TauCeti.centralForceHamiltonian`). Away from the collision set `q = 0`, Hamilton's equations
read `q' = p / m`, `p' = -(U'(‖q‖) / ‖q‖) q`.

The angular momentum in the plane of `u, w ∈ V` is `L(q, p) = ⟪q, u⟫⟪p, w⟫ - ⟪q, w⟫⟪p, u⟫`
(`TauCeti.angularMomentum`); for `V = ℝ²` and the standard basis it is `q₁p₂ - q₂p₁`. Its
Hamiltonian vector field is `(R q, R p)` for the infinitesimal rotation
`R z = ⟪z, u⟫ w - ⟪z, w⟫ u`, acting on positions and momenta alike: `L` is the Hamiltonian
generating the rotations in that plane. It Poisson-commutes with every central-force Hamiltonian.

For the Kepler potential `U(r) = -κ / r`, the **Runge–Lenz vector**
`A(q, p) = ‖p‖² q - ⟪q, p⟫ p - (m κ / ‖q‖) q` (`TauCeti.rungeLenz`) is an additional conserved
quantity: every component of `A` Poisson-commutes with `H`. Its length is determined by the
energy and the angular momentum, `‖A‖² = (m κ)² + 2 m H (‖q‖² ‖p‖² - ⟪q, p⟫²)`, where
`‖q‖² ‖p‖² - ⟪q, p⟫²` is the squared length of the angular momentum bivector `q ∧ p`. In the
plane this is `L²`, and the components of `A` in an orthonormal basis are
`(p₂ L - m κ q₁ / ‖q‖, -p₁ L - m κ q₂ / ‖q‖)`.

The radial component `⟪A, q⟫ = ℓ² - m κ ‖q‖`, with `ℓ² = ‖q‖² ‖p‖² - ⟪q, p⟫²`, gives the orbit
equation: if `φ` is the angle between `A` and `q`, then `‖q‖ (m κ + ‖A‖ cos φ) = ℓ²`. For an
attractive potential and `ℓ ≠ 0` this is the conic `‖q‖ = ℓ² / (m κ (1 + e cos φ))` with
eccentricity `e = ‖A‖ / (m κ) = √(1 + 2 H ℓ² / (m κ²))`. The same identity bounds the distance from
the origin between `ℓ² / (m κ + ‖A‖)` and, when `‖A‖ < m κ`, `ℓ² / (m κ - ‖A‖)`; for `ℓ ≠ 0` the
inequality `‖A‖ < m κ` holds exactly when `H < 0`. On the collision set `ℓ = 0`,
`A = -(m κ / ‖q‖) q`.

The conservation laws for the angular momentum, its square, and its action on the Runge–Lenz
vector hold at every point of phase space. The bracket with the angular momentum vanishes because
the Hamiltonian is even along the rotation direction, so its derivative there is zero; at a point
`(q, p)` the differential of `ℓ²` is twice that of the angular momentum in the plane of `q` and
`p`, so its bracket vanishes too; and at `q = 0` the Runge–Lenz vector vanishes along the whole
line through `(q, p)` in the rotation direction. The other statements about Hamiltonian vector
fields and Poisson brackets are pointwise on the punctured phase space `q ≠ 0`, the cotangent
bundle of the punctured configuration space; the Poisson bracket at a point only depends on germs
there.

## Main declarations

* `TauCeti.centralForceHamiltonian_smul`: isometries fixing the origin, such as rotations,
  preserve every central-force Hamiltonian.
* `TauCeti.centralForceHamiltonian_linearIsometryEquiv`,
  `TauCeti.stdSymplecticForm_hamiltonianVectorField_centralForceHamiltonian_linearIsometryEquiv`:
  applying a linear isometry to positions and momenta alike preserves every central-force
  Hamiltonian and commutes with its Hamiltonian vector field.
* `TauCeti.stdSymplecticForm_hamiltonianVectorField_centralForceHamiltonian`: Hamilton's
  equations for a central force.
* `TauCeti.fderiv_angularMomentum_apply`: the Leibniz rule `dL(δq, δp) = L(δq, p) + L(q, δp)`.
* `TauCeti.stdSymplecticForm_hamiltonianVectorField_angularMomentum`: angular momentum generates
  rotations.
* `TauCeti.stdSymplecticForm_poissonBracket_centralForceHamiltonian_angularMomentum`,
  `TauCeti.stdSymplecticForm_poissonBracket_angularMomentum_centralForceHamiltonian`:
  conservation of angular momentum, `{H, L} = 0 = {L, H}`.
* `TauCeti.stdSymplecticForm_poissonBracket_sq_sub_inner_sq_centralForceHamiltonian`:
  conservation of the squared angular momentum in every dimension, `{ℓ², H} = 0`.
* `TauCeti.sq_sub_inner_sq_eq_of_hasDerivAt`: `ℓ²` is constant along integral curves of `H`.
* `TauCeti.centralForceHamiltonian_eq_of_hasDerivAt`: `H` is constant along integral curves of `H`
  avoiding the collision set.
* `TauCeti.hasDerivAt_reverse_hamiltonianVectorField_centralForceHamiltonian`: time reversal,
  `s ↦ (q(-s), -p(-s))` is again a motion.
* `TauCeti.stdSymplecticForm_poissonBracket_inner_rungeLenz`: conservation of the Runge–Lenz
  vector, `{⟪A, e⟫, H} = 0`.
* `TauCeti.norm_rungeLenz_eq_of_hasDerivAt_kepler`: `‖A‖` is constant along Kepler motions
  avoiding the collision set.
* `TauCeti.sq_sub_inner_sq_div_le_norm_fst_of_hasDerivAt_kepler`: the perihelion bound
  `ℓ² / (m κ + ‖A‖) ≤ ‖q‖` along a Kepler motion.
* `TauCeti.norm_rungeLenz_sq`: `‖A‖² = (m κ)² + 2 m H (‖q‖² ‖p‖² - ⟪q, p⟫²)`.
* `TauCeti.norm_rungeLenz_sq_of_orthonormalBasis`: in the plane, `‖A‖² = (m κ)² + 2 m H L²`.
* `TauCeti.rungeLenz_ne_zero_iff_lt_centralForceHamiltonian`: in the plane, for `m > 0` and
  `L ≠ 0`, `A ≠ 0` exactly when `H > -m κ² / (2 L²)`.
* `TauCeti.norm_fst_mul_add_norm_rungeLenz_mul_cos_angle`: the orbit equation
  `‖q‖ (m κ + ‖A‖ cos φ) = ℓ²`.
* `TauCeti.norm_rungeLenz_eq_abs_mul_sqrt`: `‖A‖ = |m κ| √(1 + 2 H ℓ² / (m κ²))`.
* `TauCeti.norm_fst_eq_div_one_add_sqrt_mul_cos_angle`: Kepler orbits are conics,
  `‖q‖ = ℓ² / (m κ (1 + e cos φ))`.
* `TauCeti.norm_rungeLenz_lt_iff_centralForceHamiltonian_neg`: `‖A‖ < m κ` exactly when the energy
  is negative; for `κ > 0` this says that the eccentricity is less than one.

## References

* V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd ed., Graduate Texts in
  Mathematics 60, Springer, 1989, Sections 8 and 15.
* H. Goldstein, C. Poole, J. Safko, *Classical Mechanics*, 3rd ed., Addison-Wesley, 2002,
  Section 3.9.
-/

public section

namespace TauCeti

open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V]

/-- The Hamiltonian `‖p‖² / (2m) + U(‖q‖)` of a particle of mass `m` moving in the central
potential `U` on the phase space `V × V` of positions `q` and momenta `p`. -/
noncomputable def centralForceHamiltonian (m : ℝ) (U : ℝ → ℝ) (x : V × V) : ℝ :=
  ‖x.2‖ ^ 2 / (2 * m) + U ‖x.1‖

@[simp]
theorem centralForceHamiltonian_apply (m : ℝ) (U : ℝ → ℝ) (q p : V) :
    centralForceHamiltonian m U (q, p) = ‖p‖ ^ 2 / (2 * m) + U ‖q‖ :=
  (rfl)

/-- A central-force Hamiltonian is continuous at every point `(q, p)` such that the potential `U`
is continuous at `‖q‖`. -/
theorem continuousAt_centralForceHamiltonian {m : ℝ} {U : ℝ → ℝ} {x : V × V}
    (hU : ContinuousAt U ‖x.1‖) : ContinuousAt (centralForceHamiltonian m U) x :=
  ((continuous_snd.norm.pow 2).continuousAt.div_const _).add
    (hU.comp (f := fun y : V × V ↦ ‖y.1‖) continuous_fst.norm.continuousAt)

/-- Acting on positions and momenta alike by an isometry of `V` fixing the origin, such as a
rotation, preserves every central-force Hamiltonian `‖p‖² / (2m) + U(‖q‖)`. -/
@[simp]
theorem centralForceHamiltonian_smul {M : Type*} [SMulZeroClass M V] [IsIsometricSMul M V]
    (m : ℝ) (U : ℝ → ℝ) (g : M) (x : V × V) :
    centralForceHamiltonian m U (g • x) = centralForceHamiltonian m U x := by
  obtain ⟨q, p⟩ := x
  simp only [Prod.smul_mk, centralForceHamiltonian_apply,
    (isometry_smul V g).norm_map_of_map_zero (smul_zero g)]

/-- The derivative of the Kepler potential `-κ / r` at a nonzero radius is `κ / r²`. -/
theorem hasDerivAt_kepler_potential (κ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun r ↦ -κ / r) (κ / r ^ 2) r := by
  simpa [div_eq_mul_inv] using (hasDerivAt_inv hr).const_mul (-κ)

/-- The Kepler potential `-κ / r` is differentiable at every nonzero radius. -/
theorem differentiableAt_kepler_potential (κ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    DifferentiableAt ℝ (fun r ↦ -κ / r) r :=
  (hasDerivAt_kepler_potential κ hr).differentiableAt

open Topology in
/-- Near a nonzero radius `r`, the Kepler potential `-κ / r` is differentiable. -/
theorem eventually_differentiableAt_kepler_potential (κ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    ∀ᶠ s in 𝓝 r, DifferentiableAt ℝ (fun r ↦ -κ / r) s :=
  (eventually_ne_nhds hr).mono fun _ hs ↦ differentiableAt_kepler_potential κ hs

open Topology in
/-- The second derivative of the Kepler potential `-κ / r` at a nonzero radius is `-2κ / r³`. -/
theorem hasDerivAt_deriv_kepler_potential (κ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (deriv fun r ↦ -κ / r) (-2 * κ / r ^ 3) r := by
  -- Near `r`, the derivative is the closed formula `κ / r²` of `hasDerivAt_kepler_potential`.
  have hfun : (fun s ↦ κ * (s ^ 2)⁻¹) =ᶠ[𝓝 r] deriv fun r ↦ -κ / r := by
    filter_upwards [eventually_ne_nhds hr] with s hs
    rw [(hasDerivAt_kepler_potential κ hs).deriv, div_eq_mul_inv]
  refine ((((hasDerivAt_pow 2 r).inv (pow_ne_zero 2 hr)).const_mul κ).congr_of_eventuallyEq
    hfun.symm).congr_deriv ?_
  field_simp
  ring

open scoped ContDiff in
/-- The Kepler potential `-κ / r` is smooth on the positive half-line. -/
theorem contDiffOn_kepler_potential (κ : ℝ) : ContDiffOn ℝ ∞ (fun r : ℝ ↦ -κ / r) (Set.Ioi 0) :=
  contDiffOn_const.div contDiffOn_id fun _ hr ↦ (Set.mem_Ioi.1 hr).ne'

variable [InnerProductSpace ℝ V]

/-- Applying a linear isometry to positions and momenta alike preserves every central-force
Hamiltonian. -/
theorem centralForceHamiltonian_linearIsometryEquiv (m : ℝ) (U : ℝ → ℝ) (φ : V ≃ₗᵢ[ℝ] V)
    (x : V × V) :
    centralForceHamiltonian m U (φ x.1, φ x.2) = centralForceHamiltonian m U x := by
  obtain ⟨q, p⟩ := x
  simp [centralForceHamiltonian_apply]

/-- The angular momentum `⟪q, u⟫⟪p, w⟫ - ⟪q, w⟫⟪p, u⟫` in the plane of `u` and `w`, the pairing
of the bivector `q ∧ p` with `u ∧ w`. For `V = ℝ²` and the standard basis it is `q₁p₂ - q₂p₁`. -/
noncomputable def angularMomentum (u w : V) (x : V × V) : ℝ :=
  ⟪x.1, u⟫_ℝ * ⟪x.2, w⟫_ℝ - ⟪x.1, w⟫_ℝ * ⟪x.2, u⟫_ℝ

@[simp]
theorem angularMomentum_apply (u w q p : V) :
    angularMomentum u w (q, p) = ⟪q, u⟫_ℝ * ⟪p, w⟫_ℝ - ⟪q, w⟫_ℝ * ⟪p, u⟫_ℝ :=
  (rfl)

/-- The Runge–Lenz vector `‖p‖² q - ⟪q, p⟫ p - (m κ / ‖q‖) q` of the Kepler problem with mass `m`
and potential `-κ / ‖q‖`. In an orthonormal basis of a plane its components are
`(p₂ L - m κ q₁ / ‖q‖, -p₁ L - m κ q₂ / ‖q‖)`, where `L = q₁p₂ - q₂p₁` is the angular momentum. -/
noncomputable def rungeLenz (m κ : ℝ) (x : V × V) : V :=
  ‖x.2‖ ^ 2 • x.1 - ⟪x.1, x.2⟫_ℝ • x.2 - (m * κ / ‖x.1‖) • x.1

@[simp]
theorem rungeLenz_apply (m κ : ℝ) (q p : V) :
    rungeLenz m κ (q, p) = ‖p‖ ^ 2 • q - ⟪q, p⟫_ℝ • p - (m * κ / ‖q‖) • q :=
  (rfl)

/-- The partial gradients of the angular momentum are `∇_q L = ⟪p, w⟫ u - ⟪p, u⟫ w` and
`∇_p L = ⟪q, u⟫ w - ⟪q, w⟫ u`. -/
theorem hasFDerivAt_angularMomentum (u w : V) (x : V × V) :
    HasFDerivAt (angularMomentum u w)
      ((innerSL ℝ (⟪x.2, w⟫_ℝ • u - ⟪x.2, u⟫_ℝ • w)).coprod
        (innerSL ℝ (⟪x.1, u⟫_ℝ • w - ⟪x.1, w⟫_ℝ • u))) x := by
  have hq (a : V) : HasFDerivAt (fun y : V × V ↦ ⟪y.1, a⟫_ℝ)
      ((innerSL ℝ a).comp (ContinuousLinearMap.fst ℝ V V)) x :=
    ((innerSL ℝ a).comp (ContinuousLinearMap.fst ℝ V V)).hasFDerivAt.congr_of_eventuallyEq
      (.of_forall fun y ↦ by simp [real_inner_comm])
  have hp (a : V) : HasFDerivAt (fun y : V × V ↦ ⟪y.2, a⟫_ℝ)
      ((innerSL ℝ a).comp (ContinuousLinearMap.snd ℝ V V)) x :=
    ((innerSL ℝ a).comp (ContinuousLinearMap.snd ℝ V V)).hasFDerivAt.congr_of_eventuallyEq
      (.of_forall fun y ↦ by simp [real_inner_comm])
  refine (((hq u).mul (hp w)).sub ((hq w).mul (hp u))).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  simp [real_inner_comm]
  ring

/-- **Leibniz rule for the angular momentum.** Since `L` is bilinear in the position and the
momentum, its differential at `(q, p)` sends `(δq, δp)` to `L(δq, p) + L(q, δp)`. -/
theorem fderiv_angularMomentum_apply (u w : V) (x v : V × V) :
    fderiv ℝ (angularMomentum u w) x v =
      angularMomentum u w (v.1, x.2) + angularMomentum u w (x.1, v.2) := by
  rw [(hasFDerivAt_angularMomentum u w x).fderiv]
  simp [real_inner_comm]
  ring

/-- The angular momentum is smooth, since it is bilinear in the position and the momentum. -/
theorem contDiff_angularMomentum (u w : V) {n : WithTop ℕ∞} :
    ContDiff ℝ n (angularMomentum u w) := by
  have h : angularMomentum u w =
      fun y : V × V ↦ ⟪y.1, u⟫_ℝ * ⟪y.2, w⟫_ℝ - ⟪y.1, w⟫_ℝ * ⟪y.2, u⟫_ℝ :=
    funext fun y ↦ angularMomentum_apply u w y.1 y.2
  rw [h]
  exact ((contDiff_fst.inner ℝ contDiff_const).mul (contDiff_snd.inner ℝ contDiff_const)).sub
    ((contDiff_fst.inner ℝ contDiff_const).mul (contDiff_snd.inner ℝ contDiff_const))

/-- Away from the collision set, the partial gradients of a central-force Hamiltonian are
`∇_q H = (U'(‖q‖) / ‖q‖) q` and `∇_p H = p / m`. -/
theorem hasFDerivAt_centralForceHamiltonian {m : ℝ} {U : ℝ → ℝ} {U' : ℝ} {x : V × V}
    (hU : HasDerivAt U U' ‖x.1‖) (hq : x.1 ≠ 0) :
    HasFDerivAt (centralForceHamiltonian m U)
      ((innerSL ℝ ((U' / ‖x.1‖) • x.1)).coprod (innerSL ℝ (m⁻¹ • x.2))) x := by
  have hp := ((hasFDerivAt_snd (p := x)).norm_sq).mul_const (2 * m)⁻¹
  have hn := hU.comp_hasFDerivAt x ((hasFDerivAt_norm_of_ne hq).comp x hasFDerivAt_fst)
  refine ((hp.add hn).congr_of_eventuallyEq (.of_forall fun y ↦ ?_)).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  · simp [centralForceHamiltonian, div_eq_mul_inv]
  · simp [div_eq_mul_inv]
    ring

/-- The Runge–Lenz vector is smooth away from collisions, for arbitrary mass and coupling. -/
theorem contDiffAt_rungeLenz (m κ : ℝ) {n : WithTop ℕ∞} {x : V × V} (hq : x.1 ≠ 0) :
    ContDiffAt ℝ n (rungeLenz m κ) x := by
  have hdef : rungeLenz m κ = fun y : V × V ↦
      ‖y.2‖ ^ 2 • y.1 - ⟪y.1, y.2⟫_ℝ • y.2 - (m * κ / ‖y.1‖) • y.1 :=
    funext fun y ↦ rungeLenz_apply m κ y.1 y.2
  rw [hdef]
  exact (((contDiff_norm_sq ℝ).comp contDiff_snd).contDiffAt.smul contDiffAt_fst).sub
    ((contDiffAt_fst.inner ℝ contDiffAt_snd).smul contDiffAt_snd) |>.sub
      ((contDiffAt_const.div ((contDiffAt_norm ℝ hq).comp x contDiffAt_fst)
        (norm_ne_zero_iff.2 hq)).smul contDiffAt_fst)

/-- Away from the collision set, a central-force Hamiltonian is `C^n` at `(q, p)` when the
potential `U` is `C^n` at `‖q‖`. -/
theorem contDiffAt_centralForceHamiltonian {m : ℝ} {U : ℝ → ℝ} {n : WithTop ℕ∞} {x : V × V}
    (hU : ContDiffAt ℝ n U ‖x.1‖) (hq : x.1 ≠ 0) :
    ContDiffAt ℝ n (centralForceHamiltonian m U) x :=
  ((contDiff_norm_sq ℝ).comp contDiff_snd).contDiffAt.div_const _ |>.add
    (hU.comp (f := fun y : V × V ↦ ‖y.1‖) x ((contDiffAt_norm ℝ hq).comp x contDiffAt_fst))

/-- Away from the collision set, the partial gradients of the component `⟪A, e⟫` of the
Runge–Lenz vector are
`∇_q = ‖p‖² e - ⟪p, e⟫ p - (m κ / ‖q‖) e + (m κ ⟪q, e⟫ / ‖q‖³) q` and
`∇_p = 2 ⟪q, e⟫ p - ⟪p, e⟫ q - ⟪q, p⟫ e`. -/
theorem hasFDerivAt_inner_rungeLenz (m κ : ℝ) (e : V) {x : V × V} (hq : x.1 ≠ 0) :
    HasFDerivAt (fun y ↦ ⟪rungeLenz m κ y, e⟫_ℝ)
      ((innerSL ℝ (‖x.2‖ ^ 2 • e - ⟪x.2, e⟫_ℝ • x.2 - (m * κ / ‖x.1‖) • e +
          (m * κ * ⟪x.1, e⟫_ℝ / ‖x.1‖ ^ 3) • x.1)).coprod
        (innerSL ℝ ((2 * ⟪x.1, e⟫_ℝ) • x.2 - ⟪x.2, e⟫_ℝ • x.1 - ⟪x.1, x.2⟫_ℝ • e))) x := by
  have h1 := (hasFDerivAt_fst (p := x)).inner ℝ (hasFDerivAt_const e x)
  have h2 := (hasFDerivAt_snd (p := x)).inner ℝ (hasFDerivAt_const e x)
  have h12 := (hasFDerivAt_fst (p := x)).inner ℝ (hasFDerivAt_snd (p := x))
  have hn := (hasDerivAt_inv (norm_ne_zero_iff.2 hq)).comp_hasFDerivAt x
    ((hasFDerivAt_norm_of_ne hq).comp x hasFDerivAt_fst)
  have h := (((hasFDerivAt_snd (p := x)).norm_sq.mul h1).sub (h12.mul h2)).sub
    ((hn.mul h1).const_mul (m * κ))
  refine (h.congr_of_eventuallyEq (.of_forall fun y ↦ ?_)).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  · simp [rungeLenz, inner_sub_left, real_inner_smul_left, div_eq_mul_inv]
    ring
  · have hr : ‖x.1‖ ≠ 0 := norm_ne_zero_iff.2 hq
    simp [real_inner_comm]
    field_simp
    ring

/-- **The length of the Runge–Lenz vector.** Away from the collision set,
`‖A‖² = (m κ)² + 2 m H (‖q‖² ‖p‖² - ⟪q, p⟫²)` for the Kepler Hamiltonian
`H = ‖p‖² / (2m) - κ / ‖q‖`, where `‖q‖² ‖p‖² - ⟪q, p⟫²` is the squared length of the angular
momentum bivector `q ∧ p`. -/
theorem norm_rungeLenz_sq {m : ℝ} (hm : m ≠ 0) (κ : ℝ) {x : V × V} (hq : x.1 ≠ 0) :
    ‖rungeLenz m κ x‖ ^ 2 = (m * κ) ^ 2 + 2 * m * centralForceHamiltonian m (fun r ↦ -κ / r) x *
      (‖x.1‖ ^ 2 * ‖x.2‖ ^ 2 - ⟪x.1, x.2⟫_ℝ ^ 2) := by
  have hr : ‖x.1‖ ≠ 0 := norm_ne_zero_iff.2 hq
  rw [← real_inner_self_eq_norm_sq]
  simp only [rungeLenz, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right]
  rw [real_inner_self_eq_norm_sq x.1, real_inner_self_eq_norm_sq x.2, real_inner_comm x.2 x.1,
    centralForceHamiltonian]
  field_simp
  ring

section Plane

variable (b : OrthonormalBasis (Fin 2) ℝ V)

/-- In the plane, the squared angular momentum is the squared length
`‖q‖² ‖p‖² - ⟪q, p⟫²` of the bivector `q ∧ p`. -/
theorem sq_angularMomentum (x : V × V) :
    angularMomentum (b 0) (b 1) x ^ 2 = ‖x.1‖ ^ 2 * ‖x.2‖ ^ 2 - ⟪x.1, x.2⟫_ℝ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner x.1,
    ← b.sum_inner_mul_inner x.2, ← b.sum_inner_mul_inner x.1 x.2]
  simp only [angularMomentum, Fin.sum_univ_two, real_inner_comm x.1, real_inner_comm x.2]
  ring

/-- In the plane, the length of the Runge–Lenz vector is `‖A‖² = (m κ)² + 2 m H L²`. -/
theorem norm_rungeLenz_sq_of_orthonormalBasis {m : ℝ} (hm : m ≠ 0) (κ : ℝ) {x : V × V}
    (hq : x.1 ≠ 0) :
    ‖rungeLenz m κ x‖ ^ 2 = (m * κ) ^ 2 + 2 * m * centralForceHamiltonian m (fun r ↦ -κ / r) x *
      angularMomentum (b 0) (b 1) x ^ 2 := by
  rw [norm_rungeLenz_sq hm κ hq, sq_angularMomentum]

/-- **Where the Runge–Lenz vector vanishes.** Off the collision set, for `m > 0` and nonzero
angular momentum `L`, the Runge–Lenz vector is nonzero exactly when the energy exceeds
`-m κ² / (2 L²)`. For `κ > 0` this threshold is the energy of the circular orbit with angular
momentum `L`. -/
theorem rungeLenz_ne_zero_iff_lt_centralForceHamiltonian {m κ : ℝ} (hm : 0 < m) {x : V × V}
    (hq : x.1 ≠ 0) (hL : angularMomentum (b 0) (b 1) x ≠ 0) :
    rungeLenz m κ x ≠ 0 ↔ -(m * κ ^ 2) / (2 * angularMomentum (b 0) (b 1) x ^ 2) <
      centralForceHamiltonian m (fun r ↦ -κ / r) x := by
  have hn := norm_rungeLenz_sq_of_orthonormalBasis b hm.ne' κ hq
  set H := centralForceHamiltonian m (fun r ↦ -κ / r) x
  set L := angularMomentum (b 0) (b 1) x
  -- Both sides say that `‖A‖² = m (m κ² + 2 H L²)` is positive.
  have hprod : ‖rungeLenz m κ x‖ ^ 2 = m * (m * κ ^ 2 + H * (2 * L ^ 2)) := by
    rw [hn]
    ring
  rw [div_lt_iff₀ (by positivity), ← norm_ne_zero_iff, ← sq_pos_iff, hprod,
    mul_pos_iff_of_pos_left hm]
  constructor <;> intro h <;> linarith

/-- The first planar component of the Runge–Lenz vector is `p₂ L - m κ q₁ / ‖q‖`. -/
theorem inner_rungeLenz_orthonormalBasis_zero (m κ : ℝ) (x : V × V) :
    ⟪rungeLenz m κ x, b 0⟫_ℝ =
      ⟪x.2, b 1⟫_ℝ * angularMomentum (b 0) (b 1) x - m * κ * ⟪x.1, b 0⟫_ℝ / ‖x.1‖ := by
  simp only [rungeLenz, angularMomentum, inner_sub_left, real_inner_smul_left]
  rw [← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner x.2 x.2,
    ← b.sum_inner_mul_inner x.1 x.2]
  simp only [Fin.sum_univ_two, real_inner_comm x.2]
  ring

/-- The second planar component of the Runge–Lenz vector is `-p₁ L - m κ q₂ / ‖q‖`. -/
theorem inner_rungeLenz_orthonormalBasis_one (m κ : ℝ) (x : V × V) :
    ⟪rungeLenz m κ x, b 1⟫_ℝ =
      -⟪x.2, b 0⟫_ℝ * angularMomentum (b 0) (b 1) x - m * κ * ⟪x.1, b 1⟫_ℝ / ‖x.1‖ := by
  simp only [rungeLenz, angularMomentum, inner_sub_left, real_inner_smul_left]
  rw [← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner x.2 x.2,
    ← b.sum_inner_mul_inner x.1 x.2]
  simp only [Fin.sum_univ_two, real_inner_comm x.2]
  ring

end Plane

section KeplerOrbit

open InnerProductGeometry

/-- The momentum pairing of the Runge–Lenz vector is
`⟨A, p⟩ = -(m κ / ‖q‖) ⟨q, p⟩`. -/
theorem inner_rungeLenz_snd (m κ : ℝ) (x : V × V) :
    ⟪rungeLenz m κ x, x.2⟫_ℝ = -(m * κ / ‖x.1‖) * ⟪x.1, x.2⟫_ℝ := by
  obtain ⟨q, p⟩ := x
  have hcancel : ‖p‖ ^ 2 * ⟪q, p⟫_ℝ - ⟪q, p⟫_ℝ * ‖p‖ ^ 2 = 0 :=
    sub_eq_zero.2 (mul_comm _ _)
  simp only [rungeLenz_apply, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, hcancel, zero_sub, neg_mul]

/-- The radial component of the Runge–Lenz vector:
`⟪A, q⟫ = ‖q‖² ‖p‖² - ⟪q, p⟫² - m κ ‖q‖`. This holds everywhere, including on the collision set
`q = 0`, where both sides vanish. -/
theorem inner_rungeLenz_fst (m κ : ℝ) (x : V × V) :
    ⟪rungeLenz m κ x, x.1⟫_ℝ =
      ‖x.1‖ ^ 2 * ‖x.2‖ ^ 2 - ⟪x.1, x.2⟫_ℝ ^ 2 - m * κ * ‖x.1‖ := by
  rcases eq_or_ne x.1 0 with hq | hq
  · simp [rungeLenz, hq]
  · have _ : ‖x.1‖ ≠ 0 := norm_ne_zero_iff.2 hq
    simp only [rungeLenz, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      real_inner_comm x.2 x.1]
    field_simp

/-- **The Kepler orbit equation.** With `φ` the angle between the Runge–Lenz vector `A` and the
position `q`, `‖q‖ (m κ + ‖A‖ cos φ) = ‖q‖² ‖p‖² - ⟪q, p⟫²`. Since `A` and the angular momentum
are conserved, this is the equation of a conic with a focus at the origin and axis along `A`.
When `A = 0` it reads `m κ ‖q‖ = ℓ²`. -/
theorem norm_fst_mul_add_norm_rungeLenz_mul_cos_angle (m κ : ℝ) (x : V × V) :
    ‖x.1‖ * (m * κ + ‖rungeLenz m κ x‖ * Real.cos (angle (rungeLenz m κ x) x.1)) =
      ‖x.1‖ ^ 2 * ‖x.2‖ ^ 2 - ⟪x.1, x.2⟫_ℝ ^ 2 := by
  linear_combination (cos_angle_mul_norm_mul_norm (rungeLenz m κ x) x.1).trans
    (inner_rungeLenz_fst m κ x)

/-- **The eccentricity of a Kepler orbit.** Away from the collision set, the length of the
Runge–Lenz vector is `|m κ| e` for the eccentricity `e = √(1 + 2 H ℓ² / (m κ²))`, where
`ℓ² = ‖q‖² ‖p‖² - ⟪q, p⟫²` is the squared angular momentum and `H` the Kepler Hamiltonian. -/
theorem norm_rungeLenz_eq_abs_mul_sqrt {m κ : ℝ} (hm : m ≠ 0) (hκ : κ ≠ 0) {x : V × V}
    (hq : x.1 ≠ 0) :
    ‖rungeLenz m κ x‖ = |m * κ| * √(1 + 2 * centralForceHamiltonian m (fun r ↦ -κ / r) x *
      (‖x.1‖ ^ 2 * ‖x.2‖ ^ 2 - ⟪x.1, x.2⟫_ℝ ^ 2) / (m * κ ^ 2)) := by
  have h : (m * κ) ^ 2 * (1 + 2 * centralForceHamiltonian m (fun r ↦ -κ / r) x *
      (‖x.1‖ ^ 2 * ‖x.2‖ ^ 2 - ⟪x.1, x.2⟫_ℝ ^ 2) / (m * κ ^ 2)) = ‖rungeLenz m κ x‖ ^ 2 := by
    rw [norm_rungeLenz_sq hm κ hq]
    field_simp
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg _), h, Real.sqrt_sq (norm_nonneg _)]

/-- **Kepler orbits are conics.** For an attractive potential (`m, κ > 0`) and nonzero angular
momentum, `‖q‖ = ℓ² / (m κ (1 + e cos φ))`, where `ℓ² = ‖q‖² ‖p‖² - ⟪q, p⟫²`,
`e = √(1 + 2 H ℓ² / (m κ²))` is the eccentricity and `φ` is the angle between the position and
the Runge–Lenz vector. The hypothesis `ℓ² ≠ 0` excludes the collision set `q = 0`. -/
theorem norm_fst_eq_div_one_add_sqrt_mul_cos_angle {m κ : ℝ} (hm : 0 < m) (hκ : 0 < κ)
    {x : V × V} (hℓ : ‖x.1‖ ^ 2 * ‖x.2‖ ^ 2 - ⟪x.1, x.2⟫_ℝ ^ 2 ≠ 0) :
    ‖x.1‖ = (‖x.1‖ ^ 2 * ‖x.2‖ ^ 2 - ⟪x.1, x.2⟫_ℝ ^ 2) /
      (m * κ * (1 + √(1 + 2 * centralForceHamiltonian m (fun r ↦ -κ / r) x *
        (‖x.1‖ ^ 2 * ‖x.2‖ ^ 2 - ⟪x.1, x.2⟫_ℝ ^ 2) / (m * κ ^ 2)) *
          Real.cos (angle (rungeLenz m κ x) x.1))) := by
  have hq : x.1 ≠ 0 := by
    rintro hq
    simp [hq] at hℓ
  have h := norm_fst_mul_add_norm_rungeLenz_mul_cos_angle m κ x
  rw [norm_rungeLenz_eq_abs_mul_sqrt hm.ne' hκ.ne' hq, abs_of_pos (mul_pos hm hκ)] at h
  rw [eq_div_iff fun h0 ↦ hℓ (by rw [← h]; linear_combination ‖x.1‖ * h0)]
  linear_combination h

/-- **The collision set.** When the angular momentum vanishes, that is `⟪q, p⟫² = ‖q‖² ‖p‖²`,
the Runge–Lenz vector reduces to its radial term `-(m κ / ‖q‖) q`. -/
theorem rungeLenz_eq_neg_smul_of_inner_sq_eq (m κ : ℝ) {x : V × V}
    (hℓ : ⟪x.1, x.2⟫_ℝ ^ 2 = ‖x.1‖ ^ 2 * ‖x.2‖ ^ 2) :
    rungeLenz m κ x = -((m * κ / ‖x.1‖) • x.1) := by
  have h : ‖‖x.2‖ ^ 2 • x.1 - ⟪x.1, x.2⟫_ℝ • x.2‖ ^ 2 =
      ‖x.2‖ ^ 2 * (‖x.1‖ ^ 2 * ‖x.2‖ ^ 2 - ⟪x.1, x.2⟫_ℝ ^ 2) := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_self_eq_norm_sq x.1, real_inner_self_eq_norm_sq x.2, real_inner_comm x.2 x.1]
    ring
  rw [hℓ, sub_self, mul_zero, sq_eq_zero_iff, norm_eq_zero] at h
  rw [rungeLenz, h, zero_sub]

/-- **The squared angular momentum is nonnegative.** `0 ≤ ‖q‖² ‖p‖² - ⟪q, p⟫²`, by the
Cauchy–Schwarz inequality. -/
theorem sq_sub_inner_sq_nonneg (x : V × V) : 0 ≤ ‖x.1‖ ^ 2 * ‖x.2‖ ^ 2 - ⟪x.1, x.2⟫_ℝ ^ 2 := by
  have := real_inner_mul_inner_self_le x.1 x.2
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at this
  linear_combination this

/-- **Perihelion bound.** `‖q‖² ‖p‖² - ⟪q, p⟫² ≤ ‖q‖ (m κ + ‖A‖)`. Hence at a point with
nonzero angular momentum `ℓ`, the distance `‖q‖` is at least `ℓ² / (m κ + ‖A‖) > 0`; as `ℓ` and
`A` are conserved, such orbits stay away from the collision set. -/
theorem sq_sub_inner_sq_le_norm_fst_mul_add_norm_rungeLenz (m κ : ℝ) (x : V × V) :
    ‖x.1‖ ^ 2 * ‖x.2‖ ^ 2 - ⟪x.1, x.2⟫_ℝ ^ 2 ≤ ‖x.1‖ * (m * κ + ‖rungeLenz m κ x‖) := by
  have h := (abs_le.1 (abs_real_inner_le_norm (rungeLenz m κ x) x.1)).2
  rw [inner_rungeLenz_fst] at h
  linear_combination h

/-- **Aphelion bound.** `‖q‖ (m κ - ‖A‖) ≤ ‖q‖² ‖p‖² - ⟪q, p⟫²`. When `‖A‖ < m κ`, an orbit
stays at distance at most `ℓ² / (m κ - ‖A‖)` from the origin. -/
theorem norm_fst_mul_sub_norm_rungeLenz_le_sq_sub_inner_sq (m κ : ℝ) (x : V × V) :
    ‖x.1‖ * (m * κ - ‖rungeLenz m κ x‖) ≤ ‖x.1‖ ^ 2 * ‖x.2‖ ^ 2 - ⟪x.1, x.2⟫_ℝ ^ 2 := by
  have h := (abs_le.1 (abs_real_inner_le_norm (rungeLenz m κ x) x.1)).1
  rw [inner_rungeLenz_fst] at h
  linear_combination h

/-- **Bound states are ellipses.** For nonzero angular momentum, `‖A‖ < m κ` exactly when the
energy is negative. For an attractive coupling `κ > 0` the inequality says that the eccentricity
`‖A‖ / (m κ)` is less than one; for a repulsive or vanishing coupling `κ ≤ 0` both sides are
false. -/
theorem norm_rungeLenz_lt_iff_centralForceHamiltonian_neg {m κ : ℝ} (hm : 0 < m)
    {x : V × V} (hℓ : ‖x.1‖ ^ 2 * ‖x.2‖ ^ 2 - ⟪x.1, x.2⟫_ℝ ^ 2 ≠ 0) :
    ‖rungeLenz m κ x‖ < m * κ ↔ centralForceHamiltonian m (fun r ↦ -κ / r) x < 0 := by
  have hq : x.1 ≠ 0 := by
    rintro hq
    simp [hq] at hℓ
  have hpos : 0 < ‖x.1‖ ^ 2 * ‖x.2‖ ^ 2 - ⟪x.1, x.2⟫_ℝ ^ 2 :=
    (sq_sub_inner_sq_nonneg x).lt_of_ne hℓ.symm
  rcases le_or_gt κ 0 with hκ | hκ
  · have hH : 0 ≤ centralForceHamiltonian m (fun r ↦ -κ / r) x :=
      add_nonneg (by positivity) (div_nonneg (neg_nonneg.2 hκ) (norm_nonneg _))
    exact iff_of_false (not_lt.2 ((mul_nonpos_of_nonneg_of_nonpos hm.le hκ).trans (norm_nonneg _)))
      (not_lt.2 hH)
  rw [← sq_lt_sq₀ (norm_nonneg _) (mul_pos hm hκ).le, norm_rungeLenz_sq hm.ne' κ hq]
  constructor <;> intro h <;> nlinarith [mul_pos hm hpos]

omit [InnerProductSpace ℝ V] in
/-- **Negative-energy orbits are bounded.** If the Kepler energy `H` is negative, then
`‖q‖ ≤ κ / (-H)`. This includes the collision orbits with zero angular momentum. -/
theorem norm_fst_le_div_neg_centralForceHamiltonian {m κ : ℝ} (hm : 0 ≤ m) {x : V × V}
    (hH : centralForceHamiltonian m (fun r ↦ -κ / r) x < 0) :
    ‖x.1‖ ≤ κ / -centralForceHamiltonian m (fun r ↦ -κ / r) x := by
  have hp : 0 ≤ ‖x.2‖ ^ 2 / (2 * m) := by positivity
  have hr : 0 < ‖x.1‖ := by
    refine (norm_nonneg _).lt_of_ne fun h ↦ ?_
    rw [centralForceHamiltonian, ← h, div_zero, add_zero] at hH
    linarith
  rw [le_div_iff₀ (neg_pos.2 hH), centralForceHamiltonian]
  rw [centralForceHamiltonian] at hH
  have hk : -κ / ‖x.1‖ * ‖x.1‖ = -κ := div_mul_cancel₀ _ hr.ne'
  nlinarith

end KeplerOrbit

variable [FiniteDimensional ℝ V]

/-- **Hamilton's equations for a central force.** Away from the collision set, the Hamiltonian
vector field of `‖p‖² / (2m) + U(‖q‖)` is `(p / m, -(U'(‖q‖) / ‖q‖) q)`. -/
theorem stdSymplecticForm_hamiltonianVectorField_centralForceHamiltonian {m : ℝ} {U : ℝ → ℝ}
    {U' : ℝ} {x : V × V} (hU : HasDerivAt U U' ‖x.1‖) (hq : x.1 ≠ 0) :
    (stdSymplecticForm (V := V)).hamiltonianVectorField (centralForceHamiltonian m U) x =
      (m⁻¹ • x.2, -((U' / ‖x.1‖) • x.1)) :=
  stdSymplecticForm_hamiltonianVectorField (hasFDerivAt_centralForceHamiltonian hU hq)

/-- **Central forces are equivariant under linear isometries.** Off the collision set, applying a
linear isometry `φ` to positions and momenta alike commutes with the Hamiltonian vector field of a
central-force Hamiltonian: `X_H(φ q, φ p) = (φ X_H(q, p).1, φ X_H(q, p).2)`. -/
theorem stdSymplecticForm_hamiltonianVectorField_centralForceHamiltonian_linearIsometryEquiv
    {m : ℝ} {U : ℝ → ℝ} {U' : ℝ} (φ : V ≃ₗᵢ[ℝ] V) {x : V × V}
    (hU : HasDerivAt U U' ‖x.1‖) (hq : x.1 ≠ 0) :
    (stdSymplecticForm (V := V)).hamiltonianVectorField (centralForceHamiltonian m U)
        (φ x.1, φ x.2) =
      (φ ((stdSymplecticForm (V := V)).hamiltonianVectorField (centralForceHamiltonian m U) x).1,
        φ ((stdSymplecticForm (V := V)).hamiltonianVectorField
          (centralForceHamiltonian m U) x).2) := by
  have hU' : HasDerivAt U U' ‖φ x.1‖ := by rwa [φ.norm_map]
  have hq' : φ x.1 ≠ 0 := by simpa using hq
  rw [stdSymplecticForm_hamiltonianVectorField_centralForceHamiltonian (x := (φ x.1, φ x.2))
    hU' hq', stdSymplecticForm_hamiltonianVectorField_centralForceHamiltonian hU hq]
  simp [map_smul]

/-- **Angular momentum generates rotations.** The Hamiltonian vector field of the angular momentum
in the plane of `u` and `w` is `(R q, R p)` for the infinitesimal rotation
`R z = ⟪z, u⟫ w - ⟪z, w⟫ u`. -/
theorem stdSymplecticForm_hamiltonianVectorField_angularMomentum (u w : V) (x : V × V) :
    (stdSymplecticForm (V := V)).hamiltonianVectorField (angularMomentum u w) x =
      (⟪x.1, u⟫_ℝ • w - ⟪x.1, w⟫_ℝ • u, ⟪x.2, u⟫_ℝ • w - ⟪x.2, w⟫_ℝ • u) := by
  rw [stdSymplecticForm_hamiltonianVectorField (hasFDerivAt_angularMomentum u w x), neg_sub]

/-- **Conservation of angular momentum.** Every component of the angular momentum Poisson-commutes
with a central-force Hamiltonian. -/
theorem stdSymplecticForm_poissonBracket_centralForceHamiltonian_angularMomentum {m : ℝ}
    {U : ℝ → ℝ} {x : V × V} (u w : V) :
    (stdSymplecticForm (V := V)).poissonBracket (centralForceHamiltonian m U)
      (angularMomentum u w) x = 0 := by
  rw [SymplecticForm.poissonBracket_eq_fderiv,
    stdSymplecticForm_hamiltonianVectorField_angularMomentum]
  -- The Hamiltonian is even along the rotation direction, so its derivative there vanishes.
  refine fderiv_apply_eq_zero_of_apply_add_smul_neg _ fun t ↦ ?_
  have hrot (z : V) :
      ‖z + t • (⟪z, u⟫_ℝ • w - ⟪z, w⟫_ℝ • u)‖ = ‖z + (-t) • (⟪z, u⟫_ℝ • w - ⟪z, w⟫_ℝ • u)‖ := by
    have hz : ⟪z, ⟪z, u⟫_ℝ • w - ⟪z, w⟫_ℝ • u⟫_ℝ = 0 := by
      simp only [inner_sub_right, real_inner_smul_right]
      ring
    rw [neg_smul, ← sub_eq_add_neg,
      norm_sub_eq_norm_add (𝕜 := ℝ) (by rw [real_inner_smul_left, real_inner_comm, hz, mul_zero])]
  simp only [centralForceHamiltonian, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
  rw [hrot x.1, hrot x.2]

/-- **Conservation of angular momentum**, with the bracket in the other order: every component
of the angular momentum Poisson-commutes with a central-force Hamiltonian, `{L, H} = 0`. -/
theorem stdSymplecticForm_poissonBracket_angularMomentum_centralForceHamiltonian {m : ℝ}
    {U : ℝ → ℝ} {x : V × V} (u w : V) :
    (stdSymplecticForm (V := V)).poissonBracket (angularMomentum u w)
      (centralForceHamiltonian m U) x = 0 := by
  rw [← SymplecticForm.neg_poissonBracket,
    stdSymplecticForm_poissonBracket_centralForceHamiltonian_angularMomentum, neg_zero]

/-- **Conservation of the squared angular momentum.** The squared
length `ℓ² = ‖q‖² ‖p‖² - ⟪q, p⟫²` of the angular momentum bivector Poisson-commutes with every
central-force Hamiltonian, in every dimension and at every point of phase space. -/
theorem stdSymplecticForm_poissonBracket_sq_sub_inner_sq_centralForceHamiltonian {m : ℝ}
    {U : ℝ → ℝ} {x : V × V} :
    (stdSymplecticForm (V := V)).poissonBracket
      (fun y : V × V ↦ ‖y.1‖ ^ 2 * ‖y.2‖ ^ 2 - ⟪y.1, y.2⟫_ℝ ^ 2)
      (centralForceHamiltonian m U) x = 0 := by
  -- At `x`, the differential of `ℓ²` is twice that of the angular momentum in the plane of `x.1`
  -- and `x.2`, so the bracket is `-2` times a bracket of the angular momentum with the Hamiltonian.
  have hX : (stdSymplecticForm (V := V)).hamiltonianVectorField
      (fun y : V × V ↦ ‖y.1‖ ^ 2 * ‖y.2‖ ^ 2 - ⟪y.1, y.2⟫_ℝ ^ 2) x =
        (2 : ℝ) •
          (stdSymplecticForm (V := V)).hamiltonianVectorField (angularMomentum x.1 x.2) x := by
    rw [stdSymplecticForm_hamiltonianVectorField (hasStrictFDerivAt_sq_sub_inner_sq x).hasFDerivAt,
      stdSymplecticForm_hamiltonianVectorField_angularMomentum, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, real_inner_comm x.2 x.1, Prod.smul_mk, Prod.mk.injEq]
    constructor <;> module
  rw [SymplecticForm.poissonBracket_eq_neg_fderiv, hX, map_smul,
    ← SymplecticForm.poissonBracket_eq_fderiv,
    stdSymplecticForm_poissonBracket_centralForceHamiltonian_angularMomentum, smul_zero, neg_zero]

/-- **Conservation of the squared angular momentum along the motion.** Let `γ` be an integral
curve of the Hamiltonian vector field of a central-force Hamiltonian on a preconnected set `s`
of times. Then the squared angular momentum `ℓ² = ‖q‖² ‖p‖² - ⟪q, p⟫²` of `γ` takes the same
value at all times `t₀, t ∈ s`. -/
theorem sq_sub_inner_sq_eq_of_hasDerivAt {m : ℝ} {U : ℝ → ℝ} {γ : ℝ → V × V} {s : Set ℝ}
    (hs : IsPreconnected s)
    (hγ : ∀ t ∈ s, HasDerivAt γ
      ((stdSymplecticForm (V := V)).hamiltonianVectorField (centralForceHamiltonian m U) (γ t)) t)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    ‖(γ t).1‖ ^ 2 * ‖(γ t).2‖ ^ 2 - ⟪(γ t).1, (γ t).2⟫_ℝ ^ 2 =
      ‖(γ t₀).1‖ ^ 2 * ‖(γ t₀).2‖ ^ 2 - ⟪(γ t₀).1, (γ t₀).2⟫_ℝ ^ 2 :=
  -- `ℓ²` Poisson-commutes with `H`, so it is a first integral of the motion.
  stdSymplecticForm.apply_eq_of_hasDerivWithinAt_of_poissonBracket_eq_zero
    (F := fun y : V × V ↦ ‖y.1‖ ^ 2 * ‖y.2‖ ^ 2 - ⟪y.1, y.2⟫_ℝ ^ 2) hs
    (fun u hu ↦ (hγ u hu).hasDerivWithinAt)
    (fun u _ ↦ (hasStrictFDerivAt_sq_sub_inner_sq (γ u)).hasFDerivAt.differentiableAt)
    (fun _ _ ↦ stdSymplecticForm_poissonBracket_sq_sub_inner_sq_centralForceHamiltonian) ht₀ ht

/-- **Conservation of energy along the motion.** Let `γ` be an integral curve of the Hamiltonian
vector field of a central-force Hamiltonian `H` on a preconnected set `s` of times, avoiding the
collision set, with `U` differentiable along it. Then `H` takes the same value at all times
`t₀, t ∈ s`. -/
theorem centralForceHamiltonian_eq_of_hasDerivAt {m : ℝ} {U : ℝ → ℝ} {γ : ℝ → V × V}
    {s : Set ℝ} (hs : IsPreconnected s)
    (hγ : ∀ t ∈ s, HasDerivAt γ
      ((stdSymplecticForm (V := V)).hamiltonianVectorField (centralForceHamiltonian m U) (γ t)) t)
    (hq : ∀ t ∈ s, (γ t).1 ≠ 0) (hU : ∀ t ∈ s, DifferentiableAt ℝ U ‖(γ t).1‖) {t₀ t : ℝ}
    (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    centralForceHamiltonian m U (γ t) = centralForceHamiltonian m U (γ t₀) :=
  stdSymplecticForm.apply_eq_of_hasDerivWithinAt_hamiltonianVectorField hs
    (fun u hu ↦ (hγ u hu).hasDerivWithinAt)
    (fun u hu ↦
      (hasFDerivAt_centralForceHamiltonian (hU u hu).hasDerivAt (hq u hu)).differentiableAt)
    ht₀ ht

/-- **Time reversal of central-force motion.** If `γ = (q, p)` solves Hamilton's equations for
`H(q, p) = ‖p‖² / (2m) + U(‖q‖)` at time `-t`, off the collision set and with `U` differentiable
at `‖q‖`, then the reversed motion `s ↦ (q(-s), -p(-s))` solves them at time `t`. -/
theorem hasDerivAt_reverse_hamiltonianVectorField_centralForceHamiltonian {m : ℝ} {U : ℝ → ℝ}
    {γ : ℝ → V × V} {t : ℝ}
    (hγ : HasDerivAt γ ((stdSymplecticForm (V := V)).hamiltonianVectorField
      (centralForceHamiltonian m U) (γ (-t))) (-t))
    (hq : (γ (-t)).1 ≠ 0) (hU : DifferentiableAt ℝ U ‖(γ (-t)).1‖) :
    HasDerivAt (fun s ↦ ((γ (-s)).1, -(γ (-s)).2))
      ((stdSymplecticForm (V := V)).hamiltonianVectorField (centralForceHamiltonian m U)
        ((γ (-t)).1, -(γ (-t)).2)) t := by
  rw [stdSymplecticForm_hamiltonianVectorField_centralForceHamiltonian hU.hasDerivAt hq] at hγ
  rw [stdSymplecticForm_hamiltonianVectorField_centralForceHamiltonian
    (x := ((γ (-t)).1, -(γ (-t)).2)) hU.hasDerivAt hq]
  have h := ((ContinuousLinearMap.id ℝ V).prodMap (-ContinuousLinearMap.id ℝ V)).hasFDerivAt
    |>.comp_hasDerivAt t (hγ.scomp t (hasDerivAt_neg t))
  exact h.congr_deriv (by ext <;> simp)

/-- Angular momentum rotates the Runge–Lenz vector. In any dimension, for the plane
specified by `u, w`, the bracket is the component of the infinitesimal rotation of `A`.
The vectors `u, w` need not be orthonormal. -/
theorem stdSymplecticForm_poissonBracket_inner_rungeLenz_angularMomentum
    (m κ : ℝ) (u w e : V) {x : V × V} :
    (stdSymplecticForm (V := V)).poissonBracket (fun y ↦ ⟪rungeLenz m κ y, e⟫_ℝ)
      (angularMomentum u w) x =
        ⟪rungeLenz m κ x, u⟫_ℝ * ⟪w, e⟫_ℝ -
          ⟪rungeLenz m κ x, w⟫_ℝ * ⟪u, e⟫_ℝ := by
  by_cases hq : x.1 = 0
  · -- On the collision set the Runge–Lenz vector vanishes along the rotation direction.
    rw [show rungeLenz m κ x = 0 by simp [rungeLenz, hq], SymplecticForm.poissonBracket_eq_fderiv,
      stdSymplecticForm_hamiltonianVectorField_angularMomentum]
    simp only [inner_zero_left, zero_mul, sub_self]
    exact fderiv_apply_eq_zero_of_apply_add_smul_neg _ fun t ↦ by simp [rungeLenz, hq]
  -- The terms differentiating the invariant scalars `‖p‖²`, `⟨q,p⟩`, and `‖q‖` cancel.
  have halg (P qp qe pe qu pu qw pw ue we c d : ℝ) :
      P * (qu * we) - pe * (qu * pw) - c * (qu * we) + d * (qu * qw) -
          (P * (qw * ue) - pe * (qw * pu) - c * (qw * ue) + d * (qw * qu)) -
        (2 * qe * (pw * pu) - pe * (pw * qu) - qp * (pw * ue) -
          (2 * qe * (pu * pw) - pe * (pu * qw) - qp * (pu * we))) =
      (P * qu - qp * pu - c * qu) * we - (P * qw - qp * pw - c * qw) * ue := by ring
  rw [stdSymplecticForm_poissonBracket (hasFDerivAt_inner_rungeLenz m κ e hq)
    (hasFDerivAt_angularMomentum u w x)]
  obtain ⟨q, p⟩ := x
  simpa only [rungeLenz_apply, inner_sub_left, inner_sub_right, inner_add_left,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm] using
    halg (‖p‖ ^ 2) ⟪q, p⟫_ℝ ⟪q, e⟫_ℝ ⟪p, e⟫_ℝ ⟪q, u⟫_ℝ ⟪p, u⟫_ℝ
      ⟪q, w⟫_ℝ ⟪p, w⟫_ℝ ⟪u, e⟫_ℝ ⟪w, e⟫_ℝ (m * κ / ‖q‖)
      (m * κ * ⟪q, e⟫_ℝ / ‖q‖ ^ 3)

/-- **Conservation of the Runge–Lenz vector.** Away from the collision set, every component of the
Runge–Lenz vector Poisson-commutes with the Kepler Hamiltonian `‖p‖² / (2m) - κ / ‖q‖`. -/
theorem stdSymplecticForm_poissonBracket_inner_rungeLenz {m : ℝ} (hm : m ≠ 0) (κ : ℝ) (e : V)
    {x : V × V} (hq : x.1 ≠ 0) :
    (stdSymplecticForm (V := V)).poissonBracket (fun y ↦ ⟪rungeLenz m κ y, e⟫_ℝ)
      (centralForceHamiltonian m fun r ↦ -κ / r) x = 0 := by
  have hr : ‖x.1‖ ≠ 0 := norm_ne_zero_iff.2 hq
  have hU := hasDerivAt_kepler_potential κ hr
  rw [stdSymplecticForm_poissonBracket (hasFDerivAt_inner_rungeLenz m κ e hq)
    (hasFDerivAt_centralForceHamiltonian hU hq)]
  simp [inner_sub_left, inner_add_left, real_inner_smul_right, real_inner_comm]
  field_simp
  ring

/-- **Conservation of the length of the Runge–Lenz vector.** For `m ≠ 0`, the length `‖A‖` of
the Runge–Lenz vector is constant along an integral curve of the Kepler Hamiltonian vector field
on a preconnected set of times avoiding the collision set. -/
theorem norm_rungeLenz_eq_of_hasDerivAt_kepler {m : ℝ} (hm : m ≠ 0) {κ : ℝ} {s : Set ℝ}
    (hs : IsPreconnected s) {γ : ℝ → V × V}
    (hγ : ∀ t ∈ s, HasDerivAt γ ((stdSymplecticForm (V := V)).hamiltonianVectorField
      (centralForceHamiltonian m (fun r ↦ -κ / r)) (γ t)) t)
    (hq : ∀ t ∈ s, (γ t).1 ≠ 0) {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    ‖rungeLenz m κ (γ t)‖ = ‖rungeLenz m κ (γ t₀)‖ := by
  -- `‖A‖² = (m κ)² + 2 m H ℓ²`, and both `H` and `ℓ²` are conserved.
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_rungeLenz_sq hm κ (hq t ht),
    norm_rungeLenz_sq hm κ (hq t₀ ht₀),
    centralForceHamiltonian_eq_of_hasDerivAt hs hγ hq (fun u hu ↦
      (hasDerivAt_kepler_potential κ (norm_ne_zero_iff.2 (hq u hu))).differentiableAt) ht₀ ht,
    sq_sub_inner_sq_eq_of_hasDerivAt hs hγ ht₀ ht]

/-- **The perihelion bound along a Kepler motion.** Along an integral curve of the Kepler
Hamiltonian vector field on a preconnected set `s` of times avoiding the collision set, the
distance to the centre at every time `t ∈ s` is at least `ℓ² / (m κ + ‖A‖)`, computed from the
squared angular momentum `ℓ²` and the Runge–Lenz vector `A` at any time `τ ∈ s`. -/
theorem sq_sub_inner_sq_div_le_norm_fst_of_hasDerivAt_kepler {m κ : ℝ} {s : Set ℝ}
    (hs : IsPreconnected s) {γ : ℝ → V × V}
    (hγ : ∀ t ∈ s, HasDerivAt γ ((stdSymplecticForm (V := V)).hamiltonianVectorField
      (centralForceHamiltonian m (fun r ↦ -κ / r)) (γ t)) t)
    (hq : ∀ t ∈ s, (γ t).1 ≠ 0) {τ t : ℝ} (hτ : τ ∈ s) (ht : t ∈ s) :
    (‖(γ τ).1‖ ^ 2 * ‖(γ τ).2‖ ^ 2 - ⟪(γ τ).1, (γ τ).2⟫_ℝ ^ 2) /
        (m * κ + ‖rungeLenz m κ (γ τ)‖) ≤ ‖(γ t).1‖ := by
  have h : ‖(γ τ).1‖ ^ 2 * ‖(γ τ).2‖ ^ 2 - ⟪(γ τ).1, (γ τ).2⟫_ℝ ^ 2 ≤
      ‖(γ t).1‖ * (m * κ + ‖rungeLenz m κ (γ τ)‖) := by
    rcases eq_or_ne m 0 with rfl | hm
    · -- With zero mass the position does not move, so the static bound at `τ` applies.
      have hderiv (u : ℝ) (hu : u ∈ s) : HasDerivWithinAt (Prod.fst ∘ γ) 0 s u := by
        have h := hasFDerivAt_fst.comp_hasDerivAt u (hγ u hu)
        rw [stdSymplecticForm_hamiltonianVectorField_centralForceHamiltonian
          (hasDerivAt_kepler_potential κ (norm_ne_zero_iff.2 (hq u hu))) (hq u hu)] at h
        simpa using h.hasDerivWithinAt
      rw [show (γ t).1 = (γ τ).1 from hs.eq_of_hasDerivWithinAt_zero hderiv ht hτ]
      exact sq_sub_inner_sq_le_norm_fst_mul_add_norm_rungeLenz 0 κ (γ τ)
    · rw [← sq_sub_inner_sq_eq_of_hasDerivAt hs hγ hτ ht,
        ← norm_rungeLenz_eq_of_hasDerivAt_kepler hm hs hγ hq hτ ht]
      exact sq_sub_inner_sq_le_norm_fst_mul_add_norm_rungeLenz m κ (γ t)
  rcases le_or_gt (m * κ + ‖rungeLenz m κ (γ τ)‖) 0 with hD | hD
  · exact (div_nonpos_of_nonneg_of_nonpos (sq_sub_inner_sq_nonneg (γ τ)) hD).trans
      (norm_nonneg _)
  · rwa [div_le_iff₀ hD]

end TauCeti
