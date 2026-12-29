/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.CentralForce
public import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Algebra.BigOperators.Finset.Pairs
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.Calculus.MeanValue

/-!
# The Newtonian `n`-body problem and its first integrals

Bodies indexed by `Fin n`, with real masses `m : Fin n → ℝ`, move in a real inner product space
`E` under Newton's inverse-square attraction with gravitational constant `1`. Body `j` at
position `xⱼ` has acceleration `Σᵢ mᵢ (xᵢ - xⱼ) / ‖xᵢ - xⱼ‖³`
(`TauCeti.NBody.newtonAccel`); the term `i = j` vanishes because its vector is `0`. The force
function is `U = Σ_{i<j} mᵢ mⱼ / ‖xᵢ - xⱼ‖` (`TauCeti.NBody.forceFunction`), so the potential
energy is `-U`, and the energy is `T - U` with `T = ½ Σ mⱼ ‖vⱼ‖²`.

A solution on a set of times `s` (`TauCeti.NBody.IsSolutionOn`) is a pair of curves of positions
and velocities, with derivatives taken within `s`, whose positions are pairwise distinct at every
time of `s`. The three classical first integrals are constant along a solution on an interval:
the total momentum `Σ mⱼ vⱼ` (and the first moment `Σ mⱼ xⱼ` moves on a line at that velocity),
the energy, and the angular momentum, the antisymmetric bilinear form
`(a, b) ↦ Σ mⱼ (⟪xⱼ, a⟫⟪vⱼ, b⟫ - ⟪xⱼ, b⟫⟪vⱼ, a⟫)`, the mass-weighted sum over the bodies of the
one-particle angular momentum `TauCeti.angularMomentum`. The masses are arbitrary reals: the
proofs use only that the pairwise forces are equal and opposite.

The interval hypothesis cannot be dropped: at an isolated point of `s` every vector is a
derivative within `s`, so on `s = {0, 1}` any two collision-free states form a solution.

## Main declarations

* `TauCeti.NBody.newtonAccel`, `TauCeti.NBody.forceFunction`, `TauCeti.NBody.kineticEnergy`,
  `TauCeti.NBody.energy`, `TauCeti.NBody.totalMomentum`, `TauCeti.NBody.angularMomentum`,
  `TauCeti.NBody.inertia`: the acceleration and the classical quantities.
* `TauCeti.NBody.mul_div_norm_sub_le_forceFunction`: with nonnegative masses the force function
  bounds the term of each pair; `TauCeti.NBody.tendsto_forceFunction_atTop`: it then tends to `∞`
  when two bodies of positive mass approach each other without meeting.
* `TauCeti.NBody.tendsto_zero_of_inertia_tendsto_zero`: with nonnegative masses, as the moment of
  inertia tends to `0`, every body of positive mass tends to the origin.
* `TauCeti.NBody.IsSolutionOn`: solutions of Newton's equations on a set of times;
  `TauCeti.NBody.isSolutionOn_fin_one`: a single body moves freely.
* `TauCeti.NBody.sum_smul_newtonAccel`: the forces sum to zero, `Σ mⱼ aⱼ = 0` with
  `aⱼ = newtonAccel m x j`.
* `TauCeti.NBody.sum_mul_inner_newtonAccel`: Euler's identity `Σ mⱼ ⟪xⱼ, aⱼ⟫ = -U` for the
  force function, homogeneous of degree `-1`.
* `TauCeti.NBody.sum_mul_inner_sub_newtonAccel`: the same identity about an arbitrary origin.
* `TauCeti.NBody.angularMomentum_newtonAccel`: the total torque vanishes.
* `TauCeti.NBody.hasDerivWithinAt_forceFunction`: along a collision-free curve,
  `dU/dt = Σ mⱼ ⟪x'ⱼ, newtonAccel m x j⟫`.
* `TauCeti.NBody.hasDerivWithinAt_inertia`: along a curve, `dI/dt = 2 Σ mⱼ ⟪xⱼ, x'ⱼ⟫`.
* `TauCeti.NBody.totalMomentum_eq`, `TauCeti.NBody.energy_eq`,
  `TauCeti.NBody.angularMomentum_eq`: conservation of momentum (with the uniform motion of the
  first moment `Σ mⱼ xⱼ`), of energy and of angular momentum.

## References

* R. Moeckel, *Lectures on central configurations*, lecture notes, Centre de Recerca
  Matemàtica, Barcelona, 2014, eqs. (1), (2), (7) and §§1–2.
* R. Montgomery, *The three-body problem and the shape sphere*, arXiv:1402.0841, Proposition 1.
-/

public section

noncomputable section

namespace TauCeti.NBody

open Finset
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] {n : ℕ}

/-! ### The classical quantities -/

/-- The force function `U = Σ_{i<j} mᵢ mⱼ / ‖xᵢ - xⱼ‖`, the negative of the potential
energy. -/
def forceFunction (m : Fin n → ℝ) (x : Fin n → E) : ℝ :=
  ∑ i, ∑ j ∈ Ioi i, m i * m j / ‖x i - x j‖

/-- The kinetic energy `T = ½ Σ mⱼ ‖vⱼ‖²`. -/
def kineticEnergy (m : Fin n → ℝ) (v : Fin n → E) : ℝ :=
  (∑ j, m j * ‖v j‖ ^ 2) / 2

/-- The energy `T - U`, kinetic energy plus potential energy. -/
def energy (m : Fin n → ℝ) (x v : Fin n → E) : ℝ :=
  kineticEnergy m v - forceFunction m x

theorem forceFunction_def (m : Fin n → ℝ) (x : Fin n → E) :
    forceFunction m x = ∑ i, ∑ j ∈ Ioi i, m i * m j / ‖x i - x j‖ :=
  (rfl)

theorem kineticEnergy_def (m : Fin n → ℝ) (v : Fin n → E) :
    kineticEnergy m v = (∑ j, m j * ‖v j‖ ^ 2) / 2 :=
  (rfl)

theorem energy_def (m : Fin n → ℝ) (x v : Fin n → E) :
    energy m x v = kineticEnergy m v - forceFunction m x :=
  (rfl)

/-- The moment of inertia `I = Σ mⱼ ‖xⱼ‖²` about the origin, with no factor `½`. -/
def inertia (m : Fin n → ℝ) (x : Fin n → E) : ℝ :=
  ∑ j, m j * ‖x j‖ ^ 2

theorem inertia_def (m : Fin n → ℝ) (x : Fin n → E) :
    inertia m x = ∑ j, m j * ‖x j‖ ^ 2 :=
  (rfl)

/-- With nonnegative masses the moment of inertia is nonnegative. -/
theorem inertia_nonneg {m : Fin n → ℝ} (hm : ∀ j, 0 ≤ m j) (x : Fin n → E) :
    0 ≤ inertia m x :=
  sum_nonneg fun j _ ↦ mul_nonneg (hm j) (sq_nonneg _)

/-- With nonnegative masses the moment of inertia is at least the contribution `mⱼ ‖xⱼ‖²` of each
body. -/
theorem mul_norm_sq_le_inertia {m : Fin n → ℝ} (hm : ∀ k, 0 ≤ m k) (x : Fin n → E) (j : Fin n) :
    m j * ‖x j‖ ^ 2 ≤ inertia m x :=
  single_le_sum (f := fun k ↦ m k * ‖x k‖ ^ 2) (fun k _ ↦ mul_nonneg (hm k) (sq_nonneg _))
    (Finset.mem_univ j)

/-- With nonnegative masses the moment of inertia is positive as soon as a body of positive mass is
away from the origin. -/
theorem inertia_pos {m : Fin n → ℝ} (hm : ∀ k, 0 ≤ m k) {j : Fin n} (hj : 0 < m j) {x : Fin n → E}
    (hx : x j ≠ 0) : 0 < inertia m x :=
  (mul_pos hj (pow_pos (norm_pos_iff.2 hx) 2)).trans_le (mul_norm_sq_le_inertia hm x j)

open Filter Topology in
/-- As the moment of inertia of a system with nonnegative masses tends to `0`, every body of
positive mass tends to the origin. -/
theorem tendsto_zero_of_inertia_tendsto_zero {α : Type*} {l : Filter α} {m : Fin n → ℝ}
    (hm : ∀ k, 0 ≤ m k) {x : α → Fin n → E} (hI : Tendsto (fun a ↦ inertia m (x a)) l (𝓝 0))
    {j : Fin n} (hj : 0 < m j) : Tendsto (fun a ↦ x a j) l (𝓝 0) := by
  have hsq : Tendsto (fun a ↦ ‖x a j‖ ^ 2) l (𝓝 0) :=
    squeeze_zero (fun _ ↦ sq_nonneg _)
      (fun a ↦ (le_div_iff₀' hj).2 (mul_norm_sq_le_inertia hm (x a) j))
      (by simpa using hI.div_const (m j))
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa using hsq.sqrt

/-- The force function as half the sum over all ordered pairs: the diagonal terms vanish, since
`‖xᵢ - xᵢ‖ = 0` and division by `0` gives `0`. -/
theorem forceFunction_eq_sum_sum (m : Fin n → ℝ) (x : Fin n → E) :
    forceFunction m x = (∑ i, ∑ j, m i * m j / ‖x i - x j‖) / 2 := by
  have hsum : ∑ i, ∑ j, m i * m j / ‖x i - x j‖ =
      ∑ i, ∑ j ∈ univ.erase i, m i * m j / ‖x i - x j‖ :=
    sum_congr rfl fun i _ ↦ (sum_erase _ (by simp)).symm
  rw [hsum, sum_sum_erase_univ_eq_two_nsmul_sum_sum_Ioi _ fun i j ↦ by
    rw [norm_sub_rev, mul_comm], forceFunction, two_nsmul]
  ring

/-- With nonnegative masses, the force function is at least the term `mᵢ mⱼ / ‖xᵢ - xⱼ‖` of any
one pair. For `i = j` the term is `0` because division by `0` gives `0`. -/
theorem mul_div_norm_sub_le_forceFunction {m : Fin n → ℝ} (hm : ∀ k, 0 ≤ m k) (x : Fin n → E)
    (i j : Fin n) : m i * m j / ‖x i - x j‖ ≤ forceFunction m x := by
  have hterm (a b : Fin n) : 0 ≤ m a * m b / ‖x a - x b‖ :=
    div_nonneg (mul_nonneg (hm a) (hm b)) (norm_nonneg _)
  rcases eq_or_ne i j with rfl | hij
  · rw [sub_self, norm_zero, div_zero, forceFunction_def]
    exact sum_nonneg fun a _ ↦ sum_nonneg fun b _ ↦ hterm a b
  rw [forceFunction_eq_sum_sum, le_div_iff₀ two_pos]
  calc m i * m j / ‖x i - x j‖ * 2
      = m i * m j / ‖x i - x j‖ + m j * m i / ‖x j - x i‖ := by
        rw [norm_sub_rev, mul_comm (m j)]
        ring
    _ ≤ ∑ b, m i * m b / ‖x i - x b‖ + ∑ b, m j * m b / ‖x j - x b‖ :=
        add_le_add (single_le_sum (f := fun b ↦ m i * m b / ‖x i - x b‖)
          (fun b _ ↦ hterm i b) (mem_univ j))
          (single_le_sum (f := fun b ↦ m j * m b / ‖x j - x b‖) (fun b _ ↦ hterm j b)
            (mem_univ i))
    _ ≤ ∑ a, ∑ b, m a * m b / ‖x a - x b‖ :=
        add_le_sum (f := fun a ↦ ∑ b, m a * m b / ‖x a - x b‖)
          (fun a _ ↦ sum_nonneg fun b _ ↦ hterm a b) (mem_univ i) (mem_univ j) hij

open Filter Topology in
/-- With nonnegative masses, the force function tends to `∞` when two bodies of positive mass
approach each other without meeting. -/
theorem tendsto_forceFunction_atTop {α : Type*} {l : Filter α} {m : Fin n → ℝ}
    (hm : ∀ k, 0 ≤ m k) {i j : Fin n} (hi : 0 < m i) (hj : 0 < m j) {x : α → Fin n → E}
    (hne : ∀ᶠ a in l, x a i ≠ x a j) (hx : Tendsto (fun a ↦ x a i - x a j) l (𝓝 0)) :
    Tendsto (fun a ↦ forceFunction m (x a)) l atTop := by
  have hr : Tendsto (fun a ↦ ‖x a i - x a j‖) l (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa using hx.norm,
      hne.mono fun a ha ↦ norm_pos_iff.2 (sub_ne_zero.2 ha)⟩
  refine tendsto_atTop_mono (fun a ↦ mul_div_norm_sub_le_forceFunction hm (x a) i j) ?_
  simp only [div_eq_mul_inv]
  exact hr.inv_tendsto_nhdsGT_zero.const_mul_atTop (mul_pos hi hj)

variable [InnerProductSpace ℝ E]

/-- The Newtonian acceleration `Σᵢ mᵢ (xᵢ - xⱼ) / ‖xᵢ - xⱼ‖³` of body `j`, with gravitational
constant `1`. The term `i = j` is `0` because its vector is `0`. -/
def newtonAccel (m : Fin n → ℝ) (x : Fin n → E) (j : Fin n) : E :=
  ∑ i, (m i / ‖x i - x j‖ ^ 3) • (x i - x j)

/-- The total momentum `Σ mⱼ vⱼ`. -/
def totalMomentum (m : Fin n → ℝ) (v : Fin n → E) : E :=
  ∑ j, m j • v j

/-- The angular momentum about the origin, as the antisymmetric bilinear form
`(a, b) ↦ Σ mⱼ (⟪xⱼ, a⟫ ⟪vⱼ, b⟫ - ⟪xⱼ, b⟫ ⟪vⱼ, a⟫)`: the mass-weighted sum over the bodies of
the one-particle angular momentum `TauCeti.angularMomentum` in the plane of `a` and `b`. On an
orthonormal basis its values are the entries of the antisymmetric angular-momentum matrix. -/
def angularMomentum (m : Fin n → ℝ) (x v : Fin n → E) (a b : E) : ℝ :=
  ∑ j, m j * TauCeti.angularMomentum a b (x j, v j)

theorem newtonAccel_def (m : Fin n → ℝ) (x : Fin n → E) (j : Fin n) :
    newtonAccel m x j = ∑ i, (m i / ‖x i - x j‖ ^ 3) • (x i - x j) :=
  (rfl)

theorem totalMomentum_def (m : Fin n → ℝ) (v : Fin n → E) :
    totalMomentum m v = ∑ j, m j • v j :=
  (rfl)

theorem angularMomentum_apply (m : Fin n → ℝ) (x v : Fin n → E) (a b : E) :
    angularMomentum m x v a b =
      ∑ j, m j * (⟪x j, a⟫ * ⟪v j, b⟫ - ⟪x j, b⟫ * ⟪v j, a⟫) := by
  simp only [angularMomentum, TauCeti.angularMomentum_apply]

/-! ### Identities for the forces -/

/-- Pairing the accelerations against a family of linear maps `L j`, the sum over the bodies is
half a sum over ordered pairs, each pair contributing the difference of `L j` and `L i` on
`xᵢ - xⱼ`: the pairwise forces are equal and opposite. -/
private theorem two_smul_sum_smul_newtonAccel {F : Type*} [AddCommGroup F] [Module ℝ F]
    (L : Fin n → E →ₗ[ℝ] F) (m : Fin n → ℝ) (x : Fin n → E) :
    (2 : ℝ) • ∑ j, m j • L j (newtonAccel m x j) =
      ∑ i, ∑ j, (m i * m j / ‖x i - x j‖ ^ 3) • (L j (x i - x j) - L i (x i - x j)) := by
  have h₁ : ∑ j, m j • L j (newtonAccel m x j) =
      ∑ i, ∑ j, (m i * m j / ‖x i - x j‖ ^ 3) • L j (x i - x j) := by
    simp only [newtonAccel, map_sum, map_smul, smul_sum, smul_smul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
    rw [mul_div_assoc', mul_comm (m j)]
  have h₂ : ∑ i, ∑ j, (m i * m j / ‖x i - x j‖ ^ 3) • L j (x i - x j) =
      -∑ i, ∑ j, (m i * m j / ‖x i - x j‖ ^ 3) • L i (x i - x j) := by
    rw [sum_comm, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [norm_sub_rev (x j) (x i), mul_comm (m j), ← neg_sub (x i) (x j), map_neg, smul_neg]
  rw [two_smul, h₁]
  simp only [smul_sub, sum_sub_distrib]
  rw [h₂, sub_eq_add_neg]

/-- Pairing the accelerations against an arbitrary family `y` of vectors, the sum over the
bodies is minus half a sum over ordered pairs of `⟪xᵢ - xⱼ, yᵢ - yⱼ⟫` terms. -/
private theorem two_mul_sum_mul_inner_newtonAccel (m : Fin n → ℝ) (x y : Fin n → E) :
    2 * ∑ j, m j * ⟪y j, newtonAccel m x j⟫ =
      -∑ i, ∑ j, m i * m j / ‖x i - x j‖ ^ 3 * ⟪x i - x j, y i - y j⟫ := by
  have h := two_smul_sum_smul_newtonAccel (fun j ↦ innerₛₗ ℝ (y j)) m x
  simp only [innerₛₗ_apply_apply, smul_eq_mul, ← inner_sub_left] at h
  rw [h]
  simp only [← sum_neg_distrib]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  rw [← neg_sub (y i) (y j), inner_neg_left, real_inner_comm]
  ring

/-- The forces cancel in pairs: `Σ mⱼ aⱼ = 0` with `aⱼ = newtonAccel m x j`, for all real masses
and every configuration. -/
@[simp]
theorem sum_smul_newtonAccel (m : Fin n → ℝ) (x : Fin n → E) :
    ∑ j, m j • newtonAccel m x j = 0 := by
  have h := two_smul_sum_smul_newtonAccel (fun _ ↦ LinearMap.id) m x
  simpa using h

/-- **Euler's identity** for the force function, homogeneous of degree `-1`:
`Σ mⱼ ⟪xⱼ, aⱼ⟫ = -U` with `aⱼ = newtonAccel m x j`, for all real masses and every configuration,
about every origin. -/
theorem sum_mul_inner_newtonAccel (m : Fin n → ℝ) (x : Fin n → E) :
    ∑ j, m j * ⟪x j, newtonAccel m x j⟫ = -forceFunction m x := by
  have h := two_mul_sum_mul_inner_newtonAccel m x x
  rw [forceFunction_eq_sum_sum]
  have h' : ∑ i, ∑ j, m i * m j / ‖x i - x j‖ ^ 3 * ⟪x i - x j, x i - x j⟫ =
      ∑ i, ∑ j, m i * m j / ‖x i - x j‖ := by
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_self_eq_norm_sq]
    rcases eq_or_ne ‖x i - x j‖ 0 with hr | hr
    · simp [hr]
    · field_simp
  linarith

/-- **Euler's identity** about an arbitrary origin `c`: `Σ mⱼ ⟪xⱼ - c, aⱼ⟫ = -U` with
`aⱼ = newtonAccel m x j`, since the forces sum to zero. -/
theorem sum_mul_inner_sub_newtonAccel (m : Fin n → ℝ) (x : Fin n → E) (c : E) :
    ∑ j, m j * ⟪x j - c, newtonAccel m x j⟫ = -forceFunction m x := by
  have hc : ∑ j, m j * ⟪c, newtonAccel m x j⟫ = ⟪c, ∑ j, m j • newtonAccel m x j⟫ := by
    simp only [inner_sum, real_inner_smul_right]
  rw [sum_smul_newtonAccel, inner_zero_right] at hc
  simp only [inner_sub_left, mul_sub, sum_sub_distrib, sum_mul_inner_newtonAccel, hc, sub_zero]

/-- The total torque vanishes: the angular momentum of the positions paired with the
accelerations is `0`, for all real masses and every configuration. -/
@[simp]
theorem angularMomentum_newtonAccel (m : Fin n → ℝ) (x : Fin n → E) (a b : E) :
    angularMomentum m x (newtonAccel m x) a b = 0 := by
  have h := two_smul_sum_smul_newtonAccel
    (fun j ↦ ⟪x j, a⟫ • innerₛₗ ℝ b - ⟪x j, b⟫ • innerₛₗ ℝ a) m x
  rw [sum_eq_zero fun i _ ↦ sum_eq_zero fun j _ ↦ ?_, smul_eq_zero] at h
  · rw [angularMomentum_apply, ← h.resolve_left two_ne_zero]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, innerₛₗ_apply_apply, smul_eq_mul,
      real_inner_comm a, real_inner_comm b]
  · simp only [LinearMap.sub_apply, LinearMap.smul_apply, innerₛₗ_apply_apply, smul_eq_mul,
      inner_sub_right, real_inner_comm a, real_inner_comm b]
    ring

/-! ### Solutions -/

/-- `(x, v)` is a solution of Newton's equations on the set of times `s`: at every `t ∈ s` the
positions `x t` are pairwise distinct (no collision), `x` has derivative `v t` and `v` has
derivative `newtonAccel m (x t)`, derivatives taken within `s`. Values outside `s` play no
role. -/
structure IsSolutionOn (m : Fin n → ℝ) (x v : ℝ → Fin n → E) (s : Set ℝ) : Prop where
  /-- No two bodies are at the same point at any time of `s`. -/
  injective : ∀ t ∈ s, Function.Injective (x t)
  /-- The velocities are the derivatives of the positions within `s`. -/
  hasDerivWithinAt_pos : ∀ t ∈ s, HasDerivWithinAt x (v t) s t
  /-- The derivatives of the velocities within `s` are the Newtonian accelerations. -/
  hasDerivWithinAt_vel : ∀ t ∈ s, HasDerivWithinAt v (newtonAccel m (x t)) s t

namespace IsSolutionOn

variable {m : Fin n → ℝ} {x v : ℝ → Fin n → E} {s s' : Set ℝ}

/-- A solution on `s` is a solution on every subset of `s`. -/
theorem mono (h : IsSolutionOn m x v s) (hs : s' ⊆ s) : IsSolutionOn m x v s' where
  injective t ht := h.injective t (hs ht)
  hasDerivWithinAt_pos t ht := (h.hasDerivWithinAt_pos t (hs ht)).mono hs
  hasDerivWithinAt_vel t ht := (h.hasDerivWithinAt_vel t (hs ht)).mono hs

end IsSolutionOn

/-- A single body moves freely: `t ↦ x₀ + t v₀` with constant velocity `v₀` is a solution on
every set of times, since a lone body feels no force. -/
theorem isSolutionOn_fin_one (m : Fin 1 → ℝ) (x₀ v₀ : E) (s : Set ℝ) :
    IsSolutionOn m (fun t _ ↦ x₀ + t • v₀) (fun _ _ ↦ v₀) s where
  injective _ _ := Function.injective_of_subsingleton _
  hasDerivWithinAt_pos t _ := hasDerivWithinAt_pi.2 fun _ ↦ by
    simpa using ((hasDerivAt_id t).smul_const v₀).const_add x₀ |>.hasDerivWithinAt
  hasDerivWithinAt_vel t _ := by
    convert hasDerivWithinAt_const t s (fun _ : Fin 1 ↦ v₀)
    ext j
    simp [newtonAccel_def, Subsingleton.elim (0 : Fin 1) j]

/-! ### Derivatives along a motion -/

/-- Along a curve whose positions are pairwise distinct at `t`, the force function has derivative
`Σ mⱼ ⟪x'ⱼ, newtonAccel m x j⟫`, with `x'` the velocity: the force on body `j` is the gradient
of `U` in `xⱼ`. -/
theorem hasDerivWithinAt_forceFunction (m : Fin n → ℝ) {x : ℝ → Fin n → E} {x' : Fin n → E}
    {s : Set ℝ} {t : ℝ} (hx : HasDerivWithinAt x x' s t) (hinj : Function.Injective (x t)) :
    HasDerivWithinAt (fun τ ↦ forceFunction m (x τ))
      (∑ j, m j * ⟪x' j, newtonAccel m (x t) j⟫) s t := by
  have hx' := hasDerivWithinAt_pi.1 hx
  -- The derivative of each term `mᵢ mⱼ / ‖xᵢ - xⱼ‖` of the full double sum.
  have hterm (i j : Fin n) : HasDerivWithinAt (fun τ ↦ m i * m j / ‖x τ i - x τ j‖)
      (-(m i * m j / ‖x t i - x t j‖ ^ 3 * ⟪x t i - x t j, x' i - x' j⟫)) s t := by
    rcases eq_or_ne i j with rfl | hij
    · simpa using hasDerivWithinAt_const t s (0 : ℝ)
    have h0 : x t i - x t j ≠ 0 := sub_ne_zero.2 (hinj.ne hij)
    have hr : ‖x t i - x t j‖ ≠ 0 := norm_ne_zero_iff.2 h0
    have hinv := (((hx' i).fun_sub (hx' j)).norm h0).inv hr
    convert hinv.const_mul (m i * m j) using 1
    · ext τ
      simp [div_eq_mul_inv]
    · field_simp
  have hU := (HasDerivWithinAt.fun_sum (u := univ) fun i _ ↦
    HasDerivWithinAt.fun_sum (u := univ) fun j _ ↦ hterm i j).div_const 2
  simp only [← forceFunction_eq_sum_sum] at hU
  convert hU using 1
  have h := two_mul_sum_mul_inner_newtonAccel m (x t) x'
  simp only [sum_neg_distrib]
  linarith

/-- Along a curve with velocity `v` whose velocity has derivative `v'`, the kinetic energy has
derivative `Σ mⱼ ⟪vⱼ, v'ⱼ⟫`. -/
theorem hasDerivWithinAt_kineticEnergy (m : Fin n → ℝ) {v : ℝ → Fin n → E} {v' : Fin n → E}
    {s : Set ℝ} {t : ℝ} (hv : HasDerivWithinAt v v' s t) :
    HasDerivWithinAt (fun τ ↦ kineticEnergy m (v τ)) (∑ j, m j * ⟪v t j, v' j⟫) s t := by
  have hv' := hasDerivWithinAt_pi.1 hv
  have h := (HasDerivWithinAt.fun_sum (u := univ) fun j _ ↦
    ((hv' j).norm_sq).const_mul (m j)).div_const 2
  simp only [kineticEnergy_def]
  convert h using 1
  rw [sum_div]
  exact sum_congr rfl fun j _ ↦ by ring

/-- Along a curve with velocity `x'`, the moment of inertia has derivative
`2 Σ mⱼ ⟪xⱼ, x'ⱼ⟫`. -/
theorem hasDerivWithinAt_inertia (m : Fin n → ℝ) {x : ℝ → Fin n → E} {x' : Fin n → E}
    {s : Set ℝ} {t : ℝ} (hx : HasDerivWithinAt x x' s t) :
    HasDerivWithinAt (fun τ ↦ inertia m (x τ)) (2 * ∑ j, m j * ⟪x t j, x' j⟫) s t := by
  convert (hasDerivWithinAt_kineticEnergy m hx).const_mul 2 using 1
  ext τ
  rw [inertia_def, kineticEnergy_def, mul_div_cancel₀ _ two_ne_zero]

/-! ### Conservation laws -/

variable {m : Fin n → ℝ} {x v : ℝ → Fin n → E} {s : Set ℝ}

/-- **Conservation of momentum.** On an interval, the total momentum of a solution is constant,
and the first moment `Σ mⱼ xⱼ` moves on a line at that velocity, so, when the total mass is
nonzero, the centre of mass moves uniformly. -/
theorem totalMomentum_eq (h : IsSolutionOn m x v s) (hs : s.OrdConnected) {t₀ t : ℝ}
    (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    totalMomentum m (v t) = totalMomentum m (v t₀) ∧
      ∑ j, m j • x t j = ∑ j, m j • x t₀ j + (t - t₀) • totalMomentum m (v t₀) := by
  have hP : ∀ τ ∈ s, HasDerivWithinAt (fun σ ↦ totalMomentum m (v σ)) 0 s τ := fun τ hτ ↦ by
    have hv := hasDerivWithinAt_pi.1 (h.hasDerivWithinAt_vel τ hτ)
    simpa [totalMomentum_def, sum_smul_newtonAccel] using
      HasDerivWithinAt.fun_sum (u := univ) fun j (_ : j ∈ univ) ↦ (hv j).fun_const_smul (m j)
  have hPeq : ∀ τ ∈ s, totalMomentum m (v τ) = totalMomentum m (v t₀) := fun τ hτ ↦
    hs.isPreconnected.eq_of_hasDerivWithinAt_zero hP hτ ht₀
  refine ⟨hPeq t ht, ?_⟩
  have hX : ∀ τ ∈ s, HasDerivWithinAt
      (fun σ ↦ ∑ j, m j • x σ j - (σ - t₀) • totalMomentum m (v t₀)) 0 s τ := fun τ hτ ↦ by
    have hx := hasDerivWithinAt_pi.1 (h.hasDerivWithinAt_pos τ hτ)
    have h₁ := HasDerivWithinAt.fun_sum (u := univ) fun j (_ : j ∈ univ) ↦
      (hx j).fun_const_smul (m j)
    have h₂ := (((hasDerivAt_id' τ).hasDerivWithinAt (s := s)).sub_const t₀).smul_const
      (totalMomentum m (v t₀))
    convert h₁.fun_sub h₂ using 1
    rw [one_smul, ← hPeq τ hτ, totalMomentum_def, sub_self]
  have := hs.isPreconnected.eq_of_hasDerivWithinAt_zero hX ht ht₀
  simp only [sub_self, zero_smul, sub_zero] at this
  rw [← this, sub_add_cancel]

/-- **Conservation of energy.** On an interval, the energy `T - U` of a solution is constant. -/
theorem energy_eq (h : IsSolutionOn m x v s) (hs : s.OrdConnected) {t₀ t : ℝ} (ht₀ : t₀ ∈ s)
    (ht : t ∈ s) : energy m (x t) (v t) = energy m (x t₀) (v t₀) := by
  refine hs.isPreconnected.eq_of_hasDerivWithinAt_zero (f := fun τ ↦ energy m (x τ) (v τ))
    (fun τ hτ ↦ ?_) ht ht₀
  have hT := hasDerivWithinAt_kineticEnergy m (h.hasDerivWithinAt_vel τ hτ)
  have hU := hasDerivWithinAt_forceFunction m (h.hasDerivWithinAt_pos τ hτ) (h.injective τ hτ)
  simpa [energy_def] using hT.fun_sub hU

/-- **Conservation of angular momentum.** On an interval, the angular momentum of a solution is
constant, as a bilinear form. -/
theorem angularMomentum_eq (h : IsSolutionOn m x v s) (hs : s.OrdConnected) {t₀ t : ℝ}
    (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    angularMomentum m (x t) (v t) = angularMomentum m (x t₀) (v t₀) := by
  ext a b
  refine hs.isPreconnected.eq_of_hasDerivWithinAt_zero
    (f := fun τ ↦ angularMomentum m (x τ) (v τ) a b) (fun τ hτ ↦ ?_) ht ht₀
  have hx := hasDerivWithinAt_pi.1 (h.hasDerivWithinAt_pos τ hτ)
  have hv := hasDerivWithinAt_pi.1 (h.hasDerivWithinAt_vel τ hτ)
  have hL := HasDerivWithinAt.fun_sum (u := univ) fun j (_ : j ∈ univ) ↦
    ((hasFDerivAt_angularMomentum a b (x τ j, v τ j)).comp_hasDerivWithinAt τ
      ((hx j).prodMk (hv j))).const_mul (m j)
  convert hL using 1
  · ext σ
    simp only [angularMomentum, Function.comp_apply]
  · rw [← angularMomentum_newtonAccel m (x τ) a b, angularMomentum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [← (hasFDerivAt_angularMomentum a b _).fderiv, fderiv_angularMomentum_apply,
      TauCeti.angularMomentum_apply (q := v τ j), mul_comm ⟪v τ j, a⟫, sub_self, zero_add]

end TauCeti.NBody
