/-
Copyright (c) 2026 Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jon Crall, Claude Fable 5, OpenAI GPT-5.6 Thinking, Claude Opus 5, OpenAI GPT-6
-/
module

public import TauCeti.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.InnerProductSpace.QuadraticForm.Bounds
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Algebra.QuadraticDiscriminant
import TauCeti.Algebra.Star.SelfAdjoint
import TauCeti.Analysis.InnerProductSpace.QuadraticForm.OpNorm
import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Coercive bounded operators

A uniformly coercive real part of the quadratic form makes a bounded operator
on a real or complex Hilbert space invertible. Self-adjointness is not needed.
The inverse follows from Mathlib’s operator invertibility criterion for a
uniform lower bound on the norm of the quadratic form. The inverse is coercive
again, with constant `c / (‖N‖ + 1)²`
(`ContinuousLinearMap.mul_norm_sq_le_re_inner_inverse_apply`), and the solution of `N u = f` has
`‖u‖ ≤ ‖f‖ / c` (`ContinuousLinearMap.norm_ringInverse_apply_le_of_coercive`). The coercive
operators form an open set (`ContinuousLinearMap.isOpen_setOf_coercive`).
On a complete subspace `K`, Lax–Milgram gives for every `v` some `x ∈ K` with `N x - v ∈ Kᗮ`
(`ContinuousLinearMap.exists_mem_sub_mem_orthogonal_of_coercive`), with `c ‖x‖ ≤ ‖v‖`
(`ContinuousLinearMap.mul_norm_le_norm_of_coercive_of_sub_mem_orthogonal`, and
`ContinuousLinearMap.norm_le_of_coercive_of_sub_mem_orthogonal` for data `v = L w`), depending
continuously on `v` (`ContinuousLinearMap.tendsto_of_coercive_of_sub_mem_orthogonal`). This is used
for the weight independence of the compactness property of Hilbert complexes.
For complex operators the same argument applied to a scalar shift bounds the
real part of every spectral value below by the coercivity constant.
For a positive invertible operator, the product of its quadratic form and its inverse
quadratic form at a vector is at least the fourth power of its norm
(`ContinuousLinearMap.norm_pow_four_le_re_inner_mul_re_inner_ringInverse`).

These facts supply the invertibility and spectral half-plane steps in
Lyapunov arguments comparing positive spectral subspaces.

More generally, an upper numerical-range bound `RCLike.re ⟪A x, x⟫ ≤ a * ‖x‖²` gives
`(RCLike.re z - a) * ‖x‖² ≤ RCLike.re ⟪(z • 1 - A) x, x⟫` at each such `x`
(`ContinuousLinearMap.re_sub_mul_norm_sq_le_re_inner_smul_one_sub_apply`) and the norm lower bound
`(RCLike.re z - a) * ‖x‖ ≤ ‖(z • 1 - A) x‖`
(`ContinuousLinearMap.re_sub_mul_norm_le_norm_smul_one_sub_apply`, via the vector-level helper
`TauCeti.mul_norm_le_norm_of_mul_norm_sq_le_re_inner`). Hence `z • 1 - A` is a unit for
`a < RCLike.re z` (`ContinuousLinearMap.isUnit_smul_one_sub_of_re_inner_le`) with resolvent norm
at most `(RCLike.re z - a)⁻¹`
(`ContinuousLinearMap.norm_ringInverse_smul_one_sub_le_of_re_inner_le`, from the general bound
`ContinuousLinearMap.norm_ringInverse_le_of_coercive`), and the spectrum lies in the closed
half-plane `{z | RCLike.re z ≤ a}` (`ContinuousLinearMap.spectrum_subset_re_le_of_re_inner_le`,
with the dual right half-plane bound `{z | a ≤ RCLike.re z}` in
`ContinuousLinearMap.spectrum_subset_le_re_of_le_re_inner`). Specializing to `a = 0` (operators
with nonpositive numerical range, `RCLike.re ⟪A x, x⟫ ≤ 0`) yields
`ContinuousLinearMap.re_mul_norm_sq_le_re_inner_smul_one_sub_apply_of_re_inner_nonpos`,
`ContinuousLinearMap.re_mul_norm_le_norm_smul_one_sub_apply_of_re_inner_nonpos`,
`ContinuousLinearMap.isUnit_smul_one_sub_of_re_inner_nonpos_of_re_pos`,
`ContinuousLinearMap.norm_ringInverse_smul_one_sub_le_of_re_inner_nonpos_of_re_pos`, and
`ContinuousLinearMap.isUnit_one_sub_of_re_inner_nonpos` for `1 - A`, supplying the invertibility
inputs to the Cayley transform.

For an operator `T` on a real Hilbert space, quadratic-form bounds confine the real spectrum:
`a ‖v‖² ≤ ⟪T v, v⟫` gives `spectrum ℝ T ⊆ [a, ∞)`
(`ContinuousLinearMap.spectrum_subset_Ici_of_forall_mul_norm_sq_le_inner`) and
`⟪T v, v⟫ ≤ b ‖v‖²` gives `spectrum ℝ T ⊆ (-∞, b]`
(`ContinuousLinearMap.spectrum_subset_Iic_of_forall_inner_le_mul_norm_sq`).

For an operator on a real inner product space, the form `⟪S (A v), v⟫` of `S` against `A` is
bounded by `‖S‖ ‖A‖ ‖v‖²` (`ContinuousLinearMap.abs_inner_apply_apply_le`), a consequence of the
general bound `ContinuousLinearMap.abs_re_inner_map_self_le_opNorm`. Two consequences
bound the change of this form under a perturbation of `A`
(`ContinuousLinearMap.inner_apply_apply_sub_le`) and bound below the form
`⟪S (A v), v⟫ - ½ ⟪D v, v⟫` that appears when integrating against a family of quadratic forms
(`ContinuousLinearMap.neg_mul_norm_sq_le_inner_sub`).

In a real inner product space we also record the quadratic perturbation estimates for a coercive
symmetric operator `A`: the increment of `F - ⟪·, y + A z⟫` is that of a quadratic centred at
`x + z` up to the second-order error of `F`
(`LinearMap.IsSymmetric.increment_sub_quadratic_eq`), and a coercive quadratic of this form
dominates its perturbation on a sphere (`LinearMap.lt_on_sphere_of_abs_increment_le`).

The quadratic form of an operator `B` differs from `‖v‖²` by at most `‖B - 1‖ ‖v‖²`
(`ContinuousLinearMap.abs_inner_apply_sub_norm_sq_le`). For `‖T‖ ≤ 1 / 2` the operator `1 + T`,
invertible by the Neumann series (`Units.oneSub`), has inverse with quadratic form at least
`2 / 25 ‖v‖²` (`ContinuousLinearMap.mul_norm_sq_le_inner_inverse_one_add_of_norm_le`). So for
finitely many bounded fields `Hᵢ` of self-adjoint operators, the inverses `(1 + ∑ cᵢ Hᵢ x)⁻¹` are
uniformly coercive metrics for all small `c`
(`TauCeti.eventually_forall_isInvertible_one_add_sum_smul`).
A real coercive quadratic form also loses at most the size of a perturbation of the operator
(`sub_norm_mul_norm_sq_le_inner`) and stays nonnegative under a small perturbation and scalar
shift (`inner_add_smul_id_nonneg_of_norm_sub_le`), which gives the convexity
of perturbed barrier functions, for instance in the Monge–Ampère viscosity argument.
Conjugating a coercive operator `A₀` by a map `M` with a right inverse `N` keeps it coercive, with
constant `c / (‖N‖ + 1)²` (`ContinuousLinearMap.mul_norm_sq_le_inner_comp_comp_adjoint`); this is
how the ellipticity of a non-divergence-form operator survives a change of variables.
If a continuous linear equivalence `P` of a real inner product space satisfies
`p ‖v‖² ≤ ⟪P v, v⟫`, then its inverse satisfies `p ‖P⁻¹ g‖² ≤ ⟪g, P⁻¹ g⟫`
(`ContinuousLinearEquiv.mul_norm_symm_apply_sq_le_inner`), so `‖P⁻¹ g‖² ≤ ⟪g, P⁻¹ g⟫ / p` for
`0 < p` (`ContinuousLinearEquiv.norm_symm_apply_sq_le_inner_div`); this bounds the step of
preconditioned gradient descent.

## Provenance

Adapted from `ForTauCeti/Analysis/InnerProductSpace/CoerciveUnit.lean`
(Jon Crall and Claude Fable 5) and
`DavisKahan/InfiniteDimensional/TanTwoTheta/QuarterAcuteFormGap.lean`
(Jon Crall, OpenAI GPT-5.6 Thinking, Claude Opus 5), in the
[Kitware DKPS formalization](https://github.com/AIQ-Kitware/aiq-dkps-formalization),
Apache-2.0, copyright 2026 Kitware, Inc. The invertibility proof here applies
Mathlib's `ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map` directly.
-/

public section

open scoped InnerProductSpace

namespace TauCeti

/-- A pointwise inner-product lower bound `c * ‖x‖ ^ 2 ≤ RCLike.re ⟪y, x⟫_𝕜` yields the norm
lower bound `c * ‖x‖ ≤ ‖y‖`. -/
theorem mul_norm_le_norm_of_mul_norm_sq_le_re_inner {𝕜 E : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E] {c : ℝ} {x y : E}
    (h : c * ‖x‖ ^ 2 ≤ RCLike.re ⟪y, x⟫_𝕜) : c * ‖x‖ ≤ ‖y‖ := by
  rcases eq_or_ne ‖x‖ 0 with hx | hx
  · simp [hx]
  · have hxpos : 0 < ‖x‖ := (norm_nonneg x).lt_of_ne' hx
    have h' := h.trans ((RCLike.re_le_norm _).trans (norm_inner_le_norm y x))
    exact (mul_le_mul_iff_left₀ hxpos).mp (by nlinarith [h'])

end TauCeti

namespace ContinuousLinearMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- A quadratic-form lower bound yields the corresponding norm lower bound. -/
theorem mul_norm_le_norm_apply_of_coercive (N : E →L[𝕜] E) {c : ℝ}
    (hcoer : ∀ z, c * ‖z‖ ^ 2 ≤ RCLike.re ⟪N z, z⟫_𝕜) (z : E) :
    c * ‖z‖ ≤ ‖N z‖ :=
  TauCeti.mul_norm_le_norm_of_mul_norm_sq_le_re_inner (hcoer z)

/-- The identity is coercive with constant `1`: `1 ‖v‖² ≤ re ⟪1 v, v⟫`. This is the hypothesis
on a weight `G` of an equivalent inner product `⟪G ·, ·⟫` in the case `G = 1`. -/
theorem one_mul_norm_sq_le_re_inner_one_apply (v : E) :
    1 * ‖v‖ ^ 2 ≤ RCLike.re ⟪(1 : E →L[𝕜] E) v, v⟫_𝕜 := by
  rw [one_mul, one_apply_eq_self, inner_self_eq_norm_sq]

/-- A bounded operator with a uniformly coercive real quadratic form is a unit. -/
theorem isUnit_of_coercive [CompleteSpace E] (N : E →L[𝕜] E) {c : ℝ}
    (hc : 0 < c) (hcoer : ∀ z, c * ‖z‖ ^ 2 ≤ RCLike.re ⟪N z, z⟫_𝕜) : IsUnit N := by
  apply isUnit_of_forall_le_norm_inner_map N (c := ⟨c, hc.le⟩) hc
  intro x
  exact (mul_comm _ _).le.trans ((hcoer x).trans (RCLike.re_le_norm _))

/-- A bounded operator with a uniformly coercive real quadratic form is invertible. -/
theorem isInvertible_of_coercive [CompleteSpace E] (N : E →L[𝕜] E) {c : ℝ}
    (hc : 0 < c) (hcoer : ∀ z, c * ‖z‖ ^ 2 ≤ RCLike.re ⟪N z, z⟫_𝕜) : N.IsInvertible :=
  isInvertible_iff_isUnit.2 (isUnit_of_coercive N hc hcoer)

/-- An operator `N` with a uniformly coercive real quadratic form, with constant `c > 0`, satisfies
`‖Ring.inverse N‖ ≤ c⁻¹`. No completeness is needed: if `N` is not a unit, `Ring.inverse N = 0`. -/
theorem norm_ringInverse_le_of_coercive (N : E →L[𝕜] E) {c : ℝ}
    (hc : 0 < c) (hcoer : ∀ z, c * ‖z‖ ^ 2 ≤ RCLike.re ⟪N z, z⟫_𝕜) :
    ‖Ring.inverse N‖ ≤ c⁻¹ :=
  norm_ringInverse_le_of_forall_norm_le (inv_nonneg.mpr hc.le) fun x ↦
    (le_inv_mul_iff₀ hc).mpr (N.mul_norm_le_norm_apply_of_coercive hcoer x)

/-- An operator `N` with a uniformly coercive real quadratic form, with constant `c > 0`, satisfies
`‖Ring.inverse N f‖ ≤ ‖f‖ / c` for every `f`. No completeness is needed: if `N` is not a unit,
`Ring.inverse N = 0`. -/
theorem norm_ringInverse_apply_le_of_coercive (N : E →L[𝕜] E) {c : ℝ}
    (hc : 0 < c) (hcoer : ∀ z, c * ‖z‖ ^ 2 ≤ RCLike.re ⟪N z, z⟫_𝕜) (f : E) :
    ‖Ring.inverse N f‖ ≤ ‖f‖ / c := by
  rw [div_eq_inv_mul]
  exact ((Ring.inverse N).le_opNorm f).trans
    (mul_le_mul_of_nonneg_right (N.norm_ringInverse_le_of_coercive hc hcoer) (norm_nonneg f))

/-- If `RCLike.re ⟪A x, x⟫_𝕜 ≤ a * ‖x‖ ^ 2` at the vector `x`, then for every `z : 𝕜`,
`(RCLike.re z - a) * ‖x‖ ^ 2 ≤ RCLike.re ⟪(z • 1 - A) x, x⟫_𝕜`. -/
theorem re_sub_mul_norm_sq_le_re_inner_smul_one_sub_apply (A : E →L[𝕜] E) {a : ℝ} {x : E}
    (hA : RCLike.re ⟪A x, x⟫_𝕜 ≤ a * ‖x‖ ^ 2) (z : 𝕜) :
    (RCLike.re z - a) * ‖x‖ ^ 2 ≤ RCLike.re ⟪(z • (1 : E →L[𝕜] E) - A) x, x⟫_𝕜 := by
  simp only [sub_apply, smul_apply, one_apply_eq_self, inner_sub_left, inner_smul_left, map_sub,
    inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.re_mul_ofReal, RCLike.conj_re]
  linarith

/-- If `RCLike.re ⟪A x, x⟫_𝕜 ≤ a * ‖x‖ ^ 2` at the vector `x`, then for every `z : 𝕜`,
`(RCLike.re z - a) * ‖x‖ ≤ ‖(z • 1 - A) x‖`. -/
theorem re_sub_mul_norm_le_norm_smul_one_sub_apply (A : E →L[𝕜] E) {a : ℝ} {x : E}
    (hA : RCLike.re ⟪A x, x⟫_𝕜 ≤ a * ‖x‖ ^ 2) (z : 𝕜) :
    (RCLike.re z - a) * ‖x‖ ≤ ‖(z • (1 : E →L[𝕜] E) - A) x‖ :=
  TauCeti.mul_norm_le_norm_of_mul_norm_sq_le_re_inner
    (A.re_sub_mul_norm_sq_le_re_inner_smul_one_sub_apply hA z)

/-- If `RCLike.re ⟪A x, x⟫_𝕜 ≤ a * ‖x‖ ^ 2` for all `x` on a Hilbert space, then `z • 1 - A` is
a unit for every `z : 𝕜` with `a < RCLike.re z`. -/
theorem isUnit_smul_one_sub_of_re_inner_le [CompleteSpace E] (A : E →L[𝕜] E) {a : ℝ}
    (hA : ∀ x : E, RCLike.re ⟪A x, x⟫_𝕜 ≤ a * ‖x‖ ^ 2) {z : 𝕜} (hz : a < RCLike.re z) :
    IsUnit (z • (1 : E →L[𝕜] E) - A) :=
  isUnit_of_coercive _ (sub_pos.mpr hz) fun x ↦
    A.re_sub_mul_norm_sq_le_re_inner_smul_one_sub_apply (hA x) z

/-- Resolvent bound `‖Ring.inverse (z • 1 - A)‖ ≤ (RCLike.re z - a)⁻¹` for an operator `A` with
`RCLike.re ⟪A x, x⟫_𝕜 ≤ a * ‖x‖ ^ 2` for all `x` and `a < RCLike.re z`. No completeness is
needed: if `z • 1 - A` is not a unit, `Ring.inverse (z • 1 - A) = 0`. -/
theorem norm_ringInverse_smul_one_sub_le_of_re_inner_le (A : E →L[𝕜] E) {a : ℝ}
    (hA : ∀ x : E, RCLike.re ⟪A x, x⟫_𝕜 ≤ a * ‖x‖ ^ 2) {z : 𝕜} (hz : a < RCLike.re z) :
    ‖Ring.inverse (z • (1 : E →L[𝕜] E) - A)‖ ≤ (RCLike.re z - a)⁻¹ :=
  norm_ringInverse_le_of_coercive _ (sub_pos.mpr hz) fun x ↦
    A.re_sub_mul_norm_sq_le_re_inner_smul_one_sub_apply (hA x) z

/-- If `RCLike.re ⟪A x, x⟫_𝕜 ≤ a * ‖x‖ ^ 2` for all `x` on a Hilbert space, then the spectrum of
`A` lies in the closed half-plane `{z : 𝕜 | RCLike.re z ≤ a}`. -/
theorem spectrum_subset_re_le_of_re_inner_le [CompleteSpace E] (A : E →L[𝕜] E) {a : ℝ}
    (hA : ∀ x : E, RCLike.re ⟪A x, x⟫_𝕜 ≤ a * ‖x‖ ^ 2) :
    spectrum 𝕜 A ⊆ {z : 𝕜 | RCLike.re z ≤ a} := by
  intro z hz
  by_contra hlt
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hz
  exact hz (A.isUnit_smul_one_sub_of_re_inner_le hA (not_le.mp hlt))

/-- If `a * ‖x‖ ^ 2 ≤ RCLike.re ⟪A x, x⟫_𝕜` for all `x` on a Hilbert space, then the spectrum of
`A` lies in the closed half-plane `{z : 𝕜 | a ≤ RCLike.re z}`. -/
theorem spectrum_subset_le_re_of_le_re_inner [CompleteSpace E] (A : E →L[𝕜] E) {a : ℝ}
    (hA : ∀ x : E, a * ‖x‖ ^ 2 ≤ RCLike.re ⟪A x, x⟫_𝕜) :
    spectrum 𝕜 A ⊆ {z : 𝕜 | a ≤ RCLike.re z} := by
  intro z hz
  have hneg : ∀ x, RCLike.re ⟪(-A) x, x⟫_𝕜 ≤ (-a) * ‖x‖ ^ 2 := fun x ↦ by
    simpa only [neg_apply, inner_neg_left, map_neg, neg_mul] using neg_le_neg (hA x)
  have hmem : -z ∈ spectrum 𝕜 (-A) := by
    rw [← spectrum.neg_eq]
    exact Set.neg_mem_neg.mpr hz
  have hle := (-A).spectrum_subset_re_le_of_re_inner_le hneg hmem
  simpa only [Set.mem_ofPred_eq, map_neg, neg_le_neg_iff] using hle

/-- If `RCLike.re ⟪A x, x⟫_𝕜 ≤ 0` at the vector `x`, then for every `z : 𝕜`,
`RCLike.re z * ‖x‖ ^ 2 ≤ RCLike.re ⟪(z • 1 - A) x, x⟫_𝕜`. -/
theorem re_mul_norm_sq_le_re_inner_smul_one_sub_apply_of_re_inner_nonpos (A : E →L[𝕜] E) {x : E}
    (hA : RCLike.re ⟪A x, x⟫_𝕜 ≤ 0) (z : 𝕜) :
    RCLike.re z * ‖x‖ ^ 2 ≤ RCLike.re ⟪(z • (1 : E →L[𝕜] E) - A) x, x⟫_𝕜 := by
  simpa only [sub_zero] using
    A.re_sub_mul_norm_sq_le_re_inner_smul_one_sub_apply (a := 0)
      (by simpa only [zero_mul] using hA) z

/-- If `RCLike.re ⟪A x, x⟫_𝕜 ≤ 0` at the vector `x`, then for every `z : 𝕜`,
`RCLike.re z * ‖x‖ ≤ ‖(z • 1 - A) x‖`. -/
theorem re_mul_norm_le_norm_smul_one_sub_apply_of_re_inner_nonpos (A : E →L[𝕜] E) {x : E}
    (hA : RCLike.re ⟪A x, x⟫_𝕜 ≤ 0) (z : 𝕜) :
    RCLike.re z * ‖x‖ ≤ ‖(z • (1 : E →L[𝕜] E) - A) x‖ :=
  TauCeti.mul_norm_le_norm_of_mul_norm_sq_le_re_inner
    (A.re_mul_norm_sq_le_re_inner_smul_one_sub_apply_of_re_inner_nonpos hA z)

/-- If `A` has nonpositive numerical range on a Hilbert space, then `z • 1 - A` is a unit
for every `z : 𝕜` with `0 < RCLike.re z`. -/
theorem isUnit_smul_one_sub_of_re_inner_nonpos_of_re_pos [CompleteSpace E] (A : E →L[𝕜] E)
    (hA : ∀ x : E, RCLike.re ⟪A x, x⟫_𝕜 ≤ 0) {z : 𝕜} (hz : 0 < RCLike.re z) :
    IsUnit (z • (1 : E →L[𝕜] E) - A) :=
  A.isUnit_smul_one_sub_of_re_inner_le (a := 0)
    (fun x ↦ by simpa only [zero_mul] using hA x) hz

/-- Resolvent bound `‖Ring.inverse (z • 1 - A)‖ ≤ (RCLike.re z)⁻¹` for an operator `A` with
nonpositive numerical range and `0 < RCLike.re z`. No completeness is needed: if `z • 1 - A` is
not a unit, `Ring.inverse (z • 1 - A) = 0`. -/
theorem norm_ringInverse_smul_one_sub_le_of_re_inner_nonpos_of_re_pos (A : E →L[𝕜] E)
    (hA : ∀ x : E, RCLike.re ⟪A x, x⟫_𝕜 ≤ 0) {z : 𝕜} (hz : 0 < RCLike.re z) :
    ‖Ring.inverse (z • (1 : E →L[𝕜] E) - A)‖ ≤ (RCLike.re z)⁻¹ := by
  simpa only [sub_zero] using
    A.norm_ringInverse_smul_one_sub_le_of_re_inner_le (a := 0)
      (fun x ↦ by simpa only [zero_mul] using hA x) hz

/-- If `A` has nonpositive numerical range on a Hilbert space, then `1 - A` is a unit. -/
theorem isUnit_one_sub_of_re_inner_nonpos [CompleteSpace E] (A : E →L[𝕜] E)
    (hA : ∀ x : E, RCLike.re ⟪A x, x⟫_𝕜 ≤ 0) :
    IsUnit ((1 : E →L[𝕜] E) - A) := by
  simpa only [one_smul] using
    A.isUnit_smul_one_sub_of_re_inner_nonpos_of_re_pos hA (z := 1) (by simp)

/-- **Lax–Milgram on a complete subspace.** If `c ‖z‖² ≤ re ⟪N z, z⟫` with `c > 0` and `K` is a
complete subspace, then every `v` has some `x ∈ K` with `N x - v` orthogonal to `K`. For `K = ⊤`
this solves `N x = v`. When `E` is complete, so that `N` is invertible, `x` is the component in `K`
of the decomposition `E = K ⊕ N⁻¹ Kᗮ` of `N⁻¹ v`, which is orthogonal for the weighted inner
product `⟪N ·, ·⟫` when `N` is self-adjoint. -/
theorem exists_mem_sub_mem_orthogonal_of_coercive (N : E →L[𝕜] E) (K : Submodule 𝕜 E)
    [CompleteSpace K] {c : ℝ} (hc : 0 < c) (hcoer : ∀ z, c * ‖z‖ ^ 2 ≤ RCLike.re ⟪N z, z⟫_𝕜)
    (v : E) : ∃ x ∈ K, N x - v ∈ Kᗮ := by
  let T : K →L[𝕜] K := K.orthogonalProjectionOnto ∘L N ∘L K.subtypeL
  have hT : ∀ z : K, c * ‖z‖ ^ 2 ≤ RCLike.re ⟪T z, z⟫_𝕜 := fun z ↦ by
    simpa [T] using hcoer z
  refine ⟨Ring.inverse T (K.orthogonalProjectionOnto v), Submodule.coe_mem _, ?_⟩
  rw [← Submodule.orthogonalProjectionOnto_eq_zero_iff, map_sub, sub_eq_zero]
  exact apply_ringInverse_apply (T.isUnit_of_coercive hc hT) _

/-- **The bound of Lax–Milgram on a subspace.** If `c ‖z‖² ≤ re ⟪N z, z⟫`, `x ∈ K` and `N x - v`
is orthogonal to `K`, then `c ‖x‖ ≤ ‖v‖`. Applied to differences of solutions, this makes the
solution of `exists_mem_sub_mem_orthogonal_of_coercive` unique and Lipschitz in `v`. -/
theorem mul_norm_le_norm_of_coercive_of_sub_mem_orthogonal (N : E →L[𝕜] E) {K : Submodule 𝕜 E}
    {c : ℝ} (hcoer : ∀ z, c * ‖z‖ ^ 2 ≤ RCLike.re ⟪N z, z⟫_𝕜) {x v : E} (hx : x ∈ K)
    (hxv : N x - v ∈ Kᗮ) : c * ‖x‖ ≤ ‖v‖ := by
  have h := K.inner_left_of_mem_orthogonal hx hxv
  rw [inner_sub_left, sub_eq_zero] at h
  exact TauCeti.mul_norm_le_norm_of_mul_norm_sq_le_re_inner (h ▸ hcoer x)

/-- **The bound of Lax–Milgram on a subspace, for data in the range of an operator.** If
`c ‖z‖² ≤ re ⟪N z, z⟫` with `c > 0`, `x ∈ K` and `N x - L w` is orthogonal to `K`, then
`‖x‖ ≤ ‖L‖ ‖w‖ / c`. -/
theorem norm_le_of_coercive_of_sub_mem_orthogonal (N : E →L[𝕜] E) {K : Submodule 𝕜 E} {c : ℝ}
    (hc : 0 < c) (hcoer : ∀ z, c * ‖z‖ ^ 2 ≤ RCLike.re ⟪N z, z⟫_𝕜) {F : Type*}
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] {L : F →L[𝕜] E} {x : E} {w : F} (hx : x ∈ K)
    (hxw : N x - L w ∈ Kᗮ) : ‖x‖ ≤ ‖L‖ * ‖w‖ / c := by
  rw [le_div_iff₀ hc, mul_comm]
  exact (N.mul_norm_le_norm_of_coercive_of_sub_mem_orthogonal hcoer hx hxw).trans (L.le_opNorm w)

open Filter Topology in
/-- **Continuity of Lax–Milgram on a subspace.** Let `c ‖z‖² ≤ re ⟪N z, z⟫` with `c > 0`. If
`x i ∈ K` and `N (x i) - v i` is orthogonal to `K`, and `x₀ ∈ K` solves the same problem for `v₀`,
then `x` tends to `x₀` along any filter along which `v` tends to `v₀`. -/
theorem tendsto_of_coercive_of_sub_mem_orthogonal (N : E →L[𝕜] E) {K : Submodule 𝕜 E} {c : ℝ}
    (hc : 0 < c) (hcoer : ∀ z, c * ‖z‖ ^ 2 ≤ RCLike.re ⟪N z, z⟫_𝕜) {ι : Type*} {l : Filter ι}
    {x v : ι → E} {x₀ v₀ : E} (hx : ∀ i, x i ∈ K) (hxv : ∀ i, N (x i) - v i ∈ Kᗮ) (hx₀ : x₀ ∈ K)
    (hxv₀ : N x₀ - v₀ ∈ Kᗮ) (hv : Tendsto v l (𝓝 v₀)) : Tendsto x l (𝓝 x₀) := by
  have hbound : ∀ i, ‖x i - x₀‖ ≤ ‖v i - v₀‖ / c := fun i ↦ by
    rw [le_div_iff₀ hc, mul_comm]
    refine N.mul_norm_le_norm_of_coercive_of_sub_mem_orthogonal hcoer (K.sub_mem (hx i) hx₀) ?_
    rw [map_sub, sub_sub_sub_comm]
    exact Kᗮ.sub_mem (hxv i) hxv₀
  have hlim : Tendsto (fun i ↦ ‖v i - v₀‖ / c) l (𝓝 0) := by
    simpa using (hv.sub_const v₀).norm.div_const c
  exact tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _) hbound hlim)

/-- The operators with a uniformly coercive real quadratic form, `c ‖z‖² ≤ re ⟪N z, z⟫` for
some `c > 0`, form an open set. -/
theorem isOpen_setOf_coercive :
    IsOpen {N : E →L[𝕜] E | ∃ c > 0, ∀ z, c * ‖z‖ ^ 2 ≤ RCLike.re ⟪N z, z⟫_𝕜} := by
  refine Metric.isOpen_iff.2 fun N ⟨c, hc, hN⟩ => ⟨c, hc, fun M hM => ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hM
  refine ⟨c - ‖M - N‖, sub_pos.2 hM, fun z => ?_⟩
  have hsplit : RCLike.re ⟪M z, z⟫_𝕜 = RCLike.re ⟪N z, z⟫_𝕜 + RCLike.re ⟪(M - N) z, z⟫_𝕜 := by
    rw [sub_apply, inner_sub_left, map_sub, add_sub_cancel]
  have hpert := neg_le_of_abs_le ((M - N).abs_re_inner_map_self_le_opNorm z)
  nlinarith [hN z]

/-- **The inverse of a coercive operator is coercive.** If `c ‖z‖² ≤ re ⟪N z, z⟫` with `c > 0`,
then `N` is invertible and `c / (‖N‖ + 1)² ‖w‖² ≤ re ⟪N⁻¹ w, w⟫`: writing `w = N u`, the form
`re ⟪N⁻¹ w, w⟫ = re ⟪N u, u⟫` is at least `c ‖u‖²`, and `‖w‖ ≤ (‖N‖ + 1) ‖u‖`. No self-adjointness
is needed. -/
theorem mul_norm_sq_le_re_inner_inverse_apply [CompleteSpace E] (N : E →L[𝕜] E) {c : ℝ}
    (hc : 0 < c) (hcoer : ∀ z, c * ‖z‖ ^ 2 ≤ RCLike.re ⟪N z, z⟫_𝕜) (w : E) :
    c / (‖N‖ + 1) ^ 2 * ‖w‖ ^ 2 ≤ RCLike.re ⟪N.inverse w, w⟫_𝕜 := by
  obtain ⟨e, rfl⟩ := isInvertible_of_coercive N hc hcoer
  set u := e.symm w
  have hw : w = e u := (e.apply_symm_apply w).symm
  have hu : ‖w‖ ≤ (‖(e : E →L[𝕜] E)‖ + 1) * ‖u‖ := by
    rw [hw]
    exact ((e : E →L[𝕜] E).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg u))
  have hre : RCLike.re ⟪(e : E →L[𝕜] E).inverse w, w⟫_𝕜 = RCLike.re ⟪(e : E →L[𝕜] E) u, u⟫_𝕜 := by
    rw [inverse_equiv, ← inner_conj_symm, RCLike.conj_re, hw]
    simp [u]
  rw [hre, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  calc c * ‖w‖ ^ 2 ≤ c * ((‖(e : E →L[𝕜] E)‖ + 1) * ‖u‖) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hu 2) hc.le
    _ = c * ‖u‖ ^ 2 * (‖(e : E →L[𝕜] E)‖ + 1) ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hcoer u) (by positivity)

/-- The product of the quadratic forms of a positive invertible operator and its inverse
at a vector is at least the fourth power of the norm of that vector. -/
theorem norm_pow_four_le_re_inner_mul_re_inner_ringInverse (B : E →L[𝕜] E)
    (hB : B.IsPositive) (hunit : IsUnit B) (u : E) :
    ‖u‖ ^ 4 ≤ RCLike.re ⟪B u, u⟫_𝕜 * RCLike.re ⟪Ring.inverse B u, u⟫_𝕜 := by
  let x := Ring.inverse B u
  have hx : B x = u := apply_ringInverse_apply hunit u
  have hcross : ⟪B u, x⟫_𝕜 = ⟪u, u⟫_𝕜 := by rw [hB.inner_left_eq_inner_right, hx]
  -- Nonnegativity along the line through the inverse image gives a quadratic
  -- with nonpositive discriminant.
  have hd : discrim (RCLike.re ⟪x, u⟫_𝕜) (-2 * ‖u‖ ^ 2) (RCLike.re ⟪B u, u⟫_𝕜) ≤ 0 := by
    refine discrim_le_zero fun t => ?_
    have h := hB.re_inner_nonneg_left ((t : 𝕜) • x - u)
    simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, hx, hcross,
      inner_smul_real_left, inner_smul_real_right, RCLike.smul_re,
      inner_self_eq_norm_sq, inner_re_symm u x] at h
    nlinarith only [h]
  unfold discrim at hd
  nlinarith only [hd]

/-- Conjugating a Lyapunov identity by an inverse self-adjoint square root gives the
Hermitian part of the similar operator. -/
theorem conj_add_star_of_lyapunov [CompleteSpace E]
    (B C W R Rinv : E →L[𝕜] E)
    (hR : IsSelfAdjoint R) (hRR : R * R = C) (hRRinv : R * Rinv = 1)
    (hlyap : C * W + star W * C = B + B) :
    R * W * Rinv + star (R * W * Rinv) =
      Rinv * B * Rinv + Rinv * B * Rinv := by
  have hRinv := hR.of_mul_eq_one hRRinv
  have hRinvR : Rinv * R = 1 := by
    simpa only [star_mul, hR.star_eq, hRinv.star_eq, star_one] using congrArg star hRRinv
  have hleft : Rinv * C = R := by rw [← hRR, ← mul_assoc, hRinvR, one_mul]
  have hright : C * Rinv = R := by rw [← hRR, mul_assoc, hRRinv, mul_one]
  have hconj : Rinv * (C * W + star W * C) * Rinv =
      R * W * Rinv + Rinv * star W * R := by
    calc
      _ = (Rinv * C) * W * Rinv + Rinv * star W * (C * Rinv) := by noncomm_ring
      _ = _ := by rw [hleft, hright]
  rw [hlyap, mul_add, add_mul] at hconj
  simpa only [star_mul, hR.star_eq, hRinv.star_eq, mul_assoc] using hconj.symm

/-- If `C = R²`, `Rinv` is a right inverse of the self-adjoint `R`, and
`C W + W† C = 2 B`, a quadratic-form lower bound `δ` for `B` gives the lower bound
`δ / (1 + ‖R‖²)` for `R W Rinv`. No positivity of `R` or nontriviality of the space
is required, and `δ = 0` is allowed. -/
theorem coercive_conj_of_lyapunov [CompleteSpace E]
    (B C W R Rinv : E →L[𝕜] E)
    (hR : IsSelfAdjoint R)
    (hRR : R * R = C) (hRRinv : R * Rinv = 1)
    (hlyap : C * W + star W * C = B + B)
    {δ : ℝ} (hδ : 0 ≤ δ) (hBcoer : B.LowerFormBoundOn ⊤ δ) :
    ∀ x, δ / (1 + ‖R‖ ^ 2) * ‖x‖ ^ 2 ≤
      RCLike.re ⟪(R * W * Rinv) x, x⟫_𝕜 := by
  intro x
  have hRinv := hR.of_mul_eq_one hRRinv
  let y := Rinv x
  have hxy : R y = x := by
    simpa only [y, mul_apply_eq_comp, one_apply_eq_self] using DFunLike.congr_fun hRRinv x
  -- Transfer the quadratic form using the conjugated Lyapunov identity.
  have hreal : RCLike.re ⟪(R * W * Rinv) x, x⟫_𝕜 = RCLike.re ⟪B y, y⟫_𝕜 := by
    have hsum := congrArg (fun T : E →L[𝕜] E => RCLike.re ⟪T x, x⟫_𝕜)
      (conj_add_star_of_lyapunov B C W R Rinv hR hRR hRRinv hlyap)
    simp only [add_apply, inner_add_left, map_add, re_inner_star_apply_self,
      mul_apply_eq_comp] at hsum
    have hRinvAdj : Rinv.adjoint = Rinv := by
      rw [← star_eq_adjoint]; exact hRinv.star_eq
    have hinner : RCLike.re ⟪Rinv (B y), x⟫_𝕜 = RCLike.re ⟪B y, y⟫_𝕜 := by
      rw [← hRinvAdj, adjoint_inner_left]
    rw [hinner] at hsum
    simp only [mul_apply_eq_comp]
    linarith
  -- The inverse change of variables costs at most the square of the operator norm.
  have hnorm : ‖x‖ ≤ ‖R‖ * ‖y‖ := by rw [← hxy]; exact R.le_opNorm y
  have hsq : ‖x‖ ^ 2 ≤ ‖R‖ ^ 2 * ‖y‖ ^ 2 := by
    nlinarith [hnorm, norm_nonneg x, norm_nonneg R, norm_nonneg y]
  have hden : 0 < 1 + ‖R‖ ^ 2 := by positivity
  have hcoef : δ / (1 + ‖R‖ ^ 2) * ‖R‖ ^ 2 ≤ δ := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hden).2
    nlinarith [hδ]
  rw [hreal]
  calc
    δ / (1 + ‖R‖ ^ 2) * ‖x‖ ^ 2 ≤
        δ / (1 + ‖R‖ ^ 2) * (‖R‖ ^ 2 * ‖y‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hsq (div_nonneg hδ hden.le)
    _ = (δ / (1 + ‖R‖ ^ 2) * ‖R‖ ^ 2) * ‖y‖ ^ 2 := by ring
    _ ≤ δ * ‖y‖ ^ 2 := mul_le_mul_of_nonneg_right hcoef (sq_nonneg ‖y‖)
    _ ≤ RCLike.re ⟪B y, y⟫_𝕜 := (lowerFormBoundOn_iff B ⊤ δ).mp hBcoer y Submodule.mem_top

section Real

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The quadratic form of `S` against `A` is bounded by `‖S‖ ‖A‖ ‖v‖²`. -/
theorem abs_inner_apply_apply_le (S A : F →L[ℝ] F) (v : F) :
    |⟪S (A v), v⟫_ℝ| ≤ ‖S‖ * ‖A‖ * ‖v‖ ^ 2 :=
  (show |⟪S (A v), v⟫_ℝ| ≤ ‖S.comp A‖ * ‖v‖ ^ 2 by
    simpa only [RCLike.re_to_real, comp_apply] using
      (S.comp A).abs_re_inner_map_self_le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (S.opNorm_comp_le A) (sq_nonneg _))

/-- The quadratic form of `S` against `B` differs from that against `A` by at most
`‖S‖ ‖B - A‖ ‖v‖²`. -/
theorem inner_apply_apply_sub_le (S A B : F →L[ℝ] F) (v : F) :
    ⟪S (A v), v⟫_ℝ - ⟪S (B v), v⟫_ℝ ≤ ‖S‖ * ‖B - A‖ * ‖v‖ ^ 2 := by
  have h : ⟪S (A v), v⟫_ℝ - ⟪S (B v), v⟫_ℝ = -⟪S ((B - A) v), v⟫_ℝ := by
    simp only [sub_apply, map_sub, inner_sub_left]
    ring
  rw [h, neg_le]
  exact neg_le_of_abs_le (S.abs_inner_apply_apply_le (B - A) v)

/-- The quadratic form `⟪S (A v), v⟫ - ½ ⟪D v, v⟫` is at least `-(‖S‖ ‖A‖ + ‖D‖ / 2) ‖v‖²`. -/
theorem neg_mul_norm_sq_le_inner_sub (S A D : F →L[ℝ] F) (v : F) :
    -((‖S‖ * ‖A‖ + ‖D‖ / 2) * ‖v‖ ^ 2) ≤ ⟪S (A v), v⟫_ℝ - ⟪D v, v⟫_ℝ / 2 := by
  have h₁ := neg_le_of_abs_le (S.abs_inner_apply_apply_le A v)
  have h₂ := le_of_abs_le (D.abs_re_inner_map_self_le_opNorm v)
  rw [RCLike.re_to_real] at h₂
  linarith

/-- A lower bound `a ‖v‖² ≤ ⟪T v, v⟫` for the quadratic form of an operator `T` on a real Hilbert
space confines the spectrum of `T` to `[a, ∞)`. Self-adjointness is not needed. -/
theorem spectrum_subset_Ici_of_forall_mul_norm_sq_le_inner [CompleteSpace F] (T : F →L[ℝ] F)
    {a : ℝ} (h : ∀ v, a * ‖v‖ ^ 2 ≤ ⟪T v, v⟫_ℝ) : spectrum ℝ T ⊆ Set.Ici a := by
  intro c hc
  have hle := T.spectrum_subset_le_re_of_le_re_inner
    (fun v ↦ by simpa only [RCLike.re_to_real] using h v) hc
  simpa only [Set.mem_Ici, Set.mem_ofPred_eq, RCLike.re_to_real] using hle

/-- An upper bound `⟪T v, v⟫ ≤ b ‖v‖²` for the quadratic form of an operator `T` on a real Hilbert
space confines the spectrum of `T` to `(-∞, b]`. Self-adjointness is not needed. -/
theorem spectrum_subset_Iic_of_forall_inner_le_mul_norm_sq [CompleteSpace F] (T : F →L[ℝ] F)
    {b : ℝ} (h : ∀ v, ⟪T v, v⟫_ℝ ≤ b * ‖v‖ ^ 2) : spectrum ℝ T ⊆ Set.Iic b := by
  intro c hc
  have hle := T.spectrum_subset_re_le_of_re_inner_le
    (fun v ↦ by simpa only [RCLike.re_to_real] using h v) hc
  simpa only [Set.mem_Iic, Set.mem_ofPred_eq, RCLike.re_to_real] using hle

end Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- A uniform lower bound for the real quadratic form bounds real parts of spectral values below. -/
theorem le_re_of_mem_spectrum_of_coercive (N : E →L[ℂ] E) {c : ℝ}
    (hcoer : ∀ x, c * ‖x‖ ^ 2 ≤ (⟪N x, x⟫_ℂ).re)
    {z : ℂ} (hz : z ∈ spectrum ℂ N) : c ≤ z.re := by
  have hle := N.spectrum_subset_le_re_of_le_re_inner
    (fun x ↦ by simpa only [RCLike.re_to_complex] using hcoer x) hz
  simpa only [Set.mem_ofPred_eq, RCLike.re_to_complex] using hle

/-- A positive invertible Lyapunov weight transports a coercive form bound to a spectral
half-plane bound, with the square-root similarity made explicit in the constant. -/
theorem le_re_of_mem_spectrum_of_positive_lyapunov
    (B C W : E →L[ℂ] E) (hC : IsStrictlyPositive C)
    (hlyap : C * W + star W * C = B + B) {δ : ℝ} (hδ : 0 ≤ δ)
    (hB : B.LowerFormBoundOn ⊤ δ)
    {z : ℂ} (hz : z ∈ spectrum ℂ W) :
    δ / (1 + ‖C ^ (1 / 2 : ℝ)‖ ^ 2) ≤ z.re := by
  let R := C ^ (1 / 2 : ℝ)
  let Rinv := C ^ (-(1 / 2 : ℝ))
  have hRinvR : Rinv * R = 1 := CFC.rpow_neg_mul_rpow (1 / 2 : ℝ) hC
  have hRRinv : R * Rinv = 1 := CFC.rpow_mul_rpow_neg (1 / 2 : ℝ) hC
  have hRR : R * R = C := by
    simpa only [CFC.sqrt_eq_rpow, R] using CFC.sqrt_mul_sqrt_self C hC.nonneg
  -- The inverse-equivalence constructor uses composition; translate at this boundary only.
  let e := ContinuousLinearEquiv.ofContinuousLinearMap R Rinv
    (by simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.one_def] using hRRinv)
    (by simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.one_def] using hRinvR)
  have he : e.conjContinuousAlgEquiv.toAlgEquiv W = R * W * Rinv := by
    ext x
    simp only [ContinuousAlgEquiv.coe_toAlgEquiv,
      ContinuousLinearEquiv.conjContinuousAlgEquiv_apply_apply,
      ContinuousLinearEquiv.coe_ofContinuousLinearMap,
      ContinuousLinearEquiv.symm_ofContinuousLinearMap,
      mul_apply_eq_comp, e]
  have hz' : z ∈ spectrum ℂ (e.conjContinuousAlgEquiv.toAlgEquiv W) := by
    rwa [AlgEquiv.spectrum_eq]
  rw [he] at hz'
  exact le_re_of_mem_spectrum_of_coercive _
    (coercive_conj_of_lyapunov B C W R Rinv
      (CFC.rpow_nonneg (a := C) (y := (1 / 2 : ℝ))).isSelfAdjoint
      hRR hRRinv hlyap hδ hB) hz'

section Real

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- **A coercive quadratic form loses at most the size of the perturbation.** If
`κ ‖v‖² ≤ ⟪A v, v⟫`, then `(κ - ‖D - A‖) ‖v‖² ≤ ⟪D v, v⟫`. -/
theorem sub_norm_mul_norm_sq_le_inner {A : F →L[ℝ] F} {κ : ℝ}
    (hA : ∀ v, κ * ‖v‖ ^ 2 ≤ inner ℝ (A v) v) (D : F →L[ℝ] F) (v : F) :
    (κ - ‖D - A‖) * ‖v‖ ^ 2 ≤ inner ℝ (D v) v := by
  have h₁ : -(‖D - A‖ * ‖v‖ ^ 2) ≤ inner ℝ ((D - A) v) v := by
    simpa only [RCLike.re_to_real] using
      neg_le_of_abs_le ((D - A).abs_re_inner_map_self_le_opNorm v)
  have h₂ : inner ℝ (D v) v = inner ℝ (A v) v + inner ℝ ((D - A) v) v := by
    rw [← inner_add_left]; simp
  nlinarith [hA v]

/-- The quadratic form of an operator `B` differs from `‖v‖²` by at most `‖B - 1‖ ‖v‖²`. -/
theorem abs_inner_apply_sub_norm_sq_le (B : F →L[ℝ] F) (v : F) :
    |⟪B v, v⟫_ℝ - ‖v‖ ^ 2| ≤ ‖B - 1‖ * ‖v‖ ^ 2 := by
  have h : ⟪B v, v⟫_ℝ - ‖v‖ ^ 2 = ⟪(B - 1) v, v⟫_ℝ := by
    rw [sub_apply, one_apply_eq_self, inner_sub_left, real_inner_self_eq_norm_sq]
  simpa only [h, RCLike.re_to_real] using (B - 1).abs_re_inner_map_self_le_opNorm v

/-- **The quadratic form stays nonnegative under small perturbations.** If `κ ‖v‖² ≤ ⟪A v, v⟫`
and `‖D - A‖ ≤ κ + t`, then `0 ≤ ⟪(D + t • id) v, v⟫`. -/
theorem inner_add_smul_id_nonneg_of_norm_sub_le {A D : F →L[ℝ] F} {κ t : ℝ}
    (hA : ∀ v, κ * ‖v‖ ^ 2 ≤ inner ℝ (A v) v) (hD : ‖D - A‖ ≤ κ + t) (v : F) :
    0 ≤ inner ℝ ((D + t • ContinuousLinearMap.id ℝ F) v) v := by
  have h₂ : inner ℝ ((D + t • ContinuousLinearMap.id ℝ F) v) v =
      inner ℝ (D v) v + t * ‖v‖ ^ 2 := by
    simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.id_apply,
      inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  rw [h₂]
  nlinarith [sub_norm_mul_norm_sq_le_inner hA D v, mul_nonneg (sub_nonneg.2 hD) (sq_nonneg ‖v‖)]

/-- **Conjugating a coercive operator by a map with a right inverse.** If `M ∘ N = id` and
`λ ‖ξ‖² ≤ ⟪A₀ ξ, ξ⟫` with `λ ≥ 0`, then `λ / (‖N‖ + 1)² ‖ξ‖² ≤ ⟪M A₀ M† ξ, ξ⟫`. With `M = DΨ(Φ x)`
and `N = DΦ(x)` for mutually inverse changes of variables `Φ` and `Ψ`, this is the ellipticity of
the principal coefficients `DΨ ∘ A ∘ DΨ†` of a non-divergence-form equation pulled back along
`Φ`. -/
theorem mul_norm_sq_le_inner_comp_comp_adjoint [CompleteSpace F] {M N : F →L[ℝ] F}
    (hMN : M ∘L N = ContinuousLinearMap.id ℝ F) {A₀ : F →L[ℝ] F} {lam : ℝ} (hlam : 0 ≤ lam)
    (hA₀ : ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A₀ ξ, ξ⟫_ℝ) (ξ : F) :
    lam / (‖N‖ + 1) ^ 2 * ‖ξ‖ ^ 2 ≤ ⟪(M ∘L A₀ ∘L M.adjoint) ξ, ξ⟫_ℝ := by
  -- `ξ = N† (M† ξ)`, so `‖ξ‖ ≤ (‖N‖ + 1) ‖M† ξ‖`.
  have hξ : N.adjoint (M.adjoint ξ) = ξ := by
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_comp, hMN,
      ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply]
  have hnorm : ‖ξ‖ ≤ (‖N‖ + 1) * ‖M.adjoint ξ‖ :=
    calc ‖ξ‖ = ‖N.adjoint (M.adjoint ξ)‖ := by rw [hξ]
      _ ≤ ‖N.adjoint‖ * ‖M.adjoint ξ‖ := N.adjoint.le_opNorm _
      _ ≤ (‖N‖ + 1) * ‖M.adjoint ξ‖ := by
        rw [LinearIsometryEquiv.norm_map]
        gcongr
        linarith
  have hinner : ⟪(M ∘L A₀ ∘L M.adjoint) ξ, ξ⟫_ℝ = ⟪A₀ (M.adjoint ξ), M.adjoint ξ⟫_ℝ := by
    rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.comp_apply]
  rw [hinner]
  refine le_trans ?_ (hA₀ _)
  have hsq : ‖ξ‖ ^ 2 ≤ (‖N‖ + 1) ^ 2 * ‖M.adjoint ξ‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg ξ) hnorm 2
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

/-- **Small perturbations of the identity have coercive inverses.** If `‖T‖ ≤ 1 / 2`, then the
quadratic form of `(1 + T)⁻¹` is at least `2 / 25 ‖v‖²`. No self-adjointness is needed. -/
theorem mul_norm_sq_le_inner_inverse_one_add_of_norm_le [CompleteSpace F] {T : F →L[ℝ] F}
    (hT : ‖T‖ ≤ 1 / 2) (v : F) :
    2 / 25 * ‖v‖ ^ 2 ≤ ⟪(1 + T).inverse v, v⟫_ℝ := by
  -- The quadratic form of `1 + T` is at least `(1 - ‖T‖) ‖v‖² ≥ ‖v‖² / 2`, and `‖1 + T‖ ≤ 3 / 2`.
  have hcoer (v : F) : 1 / 2 * ‖v‖ ^ 2 ≤ RCLike.re ⟪(1 + T) v, v⟫_ℝ := by
    have h := sub_norm_mul_norm_sq_le_inner (A := 1) (κ := 1) (fun v ↦ by simp) (1 + T) v
    rw [add_sub_cancel_left] at h
    simp only [RCLike.re_to_real]
    nlinarith [sq_nonneg ‖v‖]
  have h1 : ‖(1 : F →L[ℝ] F)‖ ≤ 1 := norm_id_le
  have hN : ‖1 + T‖ ≤ 3 / 2 := (norm_add_le _ _).trans (by linarith)
  have h := (1 + T).mul_norm_sq_le_re_inner_inverse_apply (by norm_num) hcoer v
  simp only [RCLike.re_to_real] at h
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg ‖v‖)) h
  calc (2 / 25 : ℝ) = 1 / 2 / (3 / 2 + 1) ^ 2 := by norm_num
    _ ≤ 1 / 2 / (‖1 + T‖ + 1) ^ 2 := by gcongr

end Real

end ContinuousLinearMap

namespace LinearMap

section Real

open Metric Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The increment of `g = F - ⟪·, p⟫` for `p = y + A z` from `x` to `x'` is
`⟪A (x' - x - z), x' - x - z⟫ / 2 - ⟪A z, z⟫ / 2`, up to the error of the second-order expansion
of `F` at `x` with gradient `y` and Hessian `A`: for symmetric `A`, the difference of the two
is exactly that error, where `F x' = a` and `F x = b`. -/
theorem IsSymmetric.increment_sub_quadratic_eq {A : E →ₗ[ℝ] E} (hA : A.IsSymmetric)
    {x x' y z : E} {a b : ℝ} :
    (a - ⟪x', y + A z⟫_ℝ) - (b - ⟪x, y + A z⟫_ℝ) -
      (⟪A (x' - x - z), x' - x - z⟫_ℝ / 2 - ⟪A z, z⟫_ℝ / 2) =
      a - b - ⟪y, x' - x⟫_ℝ - ⟪A (x' - x), x' - x⟫_ℝ / 2 := by
  have hsym : ⟪A z, x' - x⟫_ℝ = ⟪A (x' - x), z⟫_ℝ := by
    exact (hA z (x' - x)).trans (real_inner_comm _ _)
  have hexp : ⟪A (x' - x - z), x' - x - z⟫_ℝ =
      ⟪A (x' - x), x' - x⟫_ℝ - 2 * ⟪A (x' - x), z⟫_ℝ + ⟪A z, z⟫_ℝ := by
    generalize x' - x = h at hsym ⊢
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hsym]
    ring
  have hpx : ⟪x', y + A z⟫_ℝ - ⟪x, y + A z⟫_ℝ = ⟪y, x' - x⟫_ℝ + ⟪A (x' - x), z⟫_ℝ := by
    rw [← inner_sub_left, inner_add_right, ← hsym, real_inner_comm y, real_inner_comm (A z)]
  linarith

/-- If `g` has, on `closedBall x r`, the increment from `x` of a quadratic centred at `x + z`, up
to `δ ‖x' - x‖ ^ 2` with `δ` small relative to the coercivity constant `c` of `A` and `‖z‖ ≤ s * r`
for `s < 1`, then `g` on the sphere exceeds `g (x + z)`. -/
theorem lt_on_sphere_of_abs_increment_le {A : E →ₗ[ℝ] E} {g : E → ℝ} {x z : E}
    {r s c δ : ℝ} (hc : 0 < c) (hcA : ∀ w, c * ‖w‖ ^ 2 ≤ ⟪A w, w⟫_ℝ) (hs : s < 1) (hr : 0 < r)
    (hδ : δ ≤ c * (1 - s) ^ 2 / 8) (hz : ‖z‖ ≤ s * r)
    (hincr : ∀ x' ∈ closedBall x r, |g x' - g x - (⟪A (x' - x - z), x' - x - z⟫_ℝ / 2 -
      ⟪A z, z⟫_ℝ / 2)| ≤ δ * ‖x' - x‖ ^ 2) :
    ∀ x' ∈ sphere x r, g (x + z) < g x' := by
  have hη : 0 < 1 - s := sub_pos.2 hs
  have hsr : s * r ≤ r := by nlinarith [norm_nonneg z]
  intro x' hx'
  have hnorm : ‖x' - x‖ = r := by
    rw [← dist_eq_norm]
    exact mem_sphere.1 hx'
  replace hx' := sphere_subset_closedBall hx'
  have hzr : x + z ∈ closedBall x r := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    exact hz.trans hsr
  have h₁ := hincr _ hzr
  have h₂ := hincr x' hx'
  have hδ0 : 0 ≤ δ := by
    have := (abs_nonneg _).trans h₂
    rw [hnorm] at this
    exact nonneg_of_mul_nonneg_left this (pow_pos hr 2)
  rw [add_sub_cancel_left, sub_self, map_zero, inner_zero_left, zero_div, zero_sub] at h₁
  have hηr : (1 - s) * r ≤ ‖x' - x - z‖ := by
    have := norm_sub_norm_le (x' - x) z
    rw [hnorm] at this
    linarith
  have hq := hcA (x' - x - z)
  have hq' : c * ((1 - s) * r) ^ 2 ≤ c * ‖x' - x - z‖ ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_pos hη hr).le hηr 2) hc.le
  have hzr' : ‖z‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hz.trans hsr) 2
  have hδz : δ * ‖z‖ ^ 2 ≤ δ * r ^ 2 := mul_le_mul_of_nonneg_left hzr' hδ0
  have hδr : δ * r ^ 2 ≤ c * ((1 - s) * r) ^ 2 / 8 := by
    have := mul_le_mul_of_nonneg_right hδ (sq_nonneg r)
    linarith [this, show c * (1 - s) ^ 2 / 8 * r ^ 2 = c * ((1 - s) * r) ^ 2 / 8 by ring]
  have hpos : 0 < c * ((1 - s) * r) ^ 2 := by positivity
  rw [abs_le] at h₁ h₂
  rw [hnorm] at h₂
  linarith [h₁.2, h₂.1]

end Real

end LinearMap

namespace ContinuousLinearEquiv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- If `p * ‖v‖ ^ 2 ≤ ⟪P v, v⟫` for every `v`, then `p * ‖P.symm g‖ ^ 2 ≤ ⟪g, P.symm g⟫`. -/
theorem mul_norm_symm_apply_sq_le_inner (P : E ≃L[ℝ] E) {p : ℝ}
    (hP : ∀ v, p * ‖v‖ ^ 2 ≤ ⟪P v, v⟫_ℝ) (g : E) : p * ‖P.symm g‖ ^ 2 ≤ ⟪g, P.symm g⟫_ℝ := by
  simpa using hP (P.symm g)

/-- If `p * ‖v‖ ^ 2 ≤ ⟪P v, v⟫` for every `v`, with `0 < p`, then
`‖P.symm g‖ ^ 2 ≤ ⟪g, P.symm g⟫ / p`. -/
theorem norm_symm_apply_sq_le_inner_div (P : E ≃L[ℝ] E) {p : ℝ} (hp : 0 < p)
    (hP : ∀ v, p * ‖v‖ ^ 2 ≤ ⟪P v, v⟫_ℝ) (g : E) : ‖P.symm g‖ ^ 2 ≤ ⟪g, P.symm g⟫_ℝ / p := by
  rw [le_div_iff₀' hp]
  exact P.mul_norm_symm_apply_sq_le_inner hP g

end ContinuousLinearEquiv

namespace TauCeti

open Filter Topology

/-- **Small symmetric perturbations of the identity have uniformly coercive inverses.** Let `Hᵢ`
be finitely many bounded fields of self-adjoint operators on a real Hilbert space. For every
parameter `c` near `0` and every point `x`, the operator `1 + ∑ cᵢ Hᵢ x` is invertible, and its
inverse is self-adjoint with quadratic form at least `2 / 25 ‖v‖²`: the field
`x ↦ (1 + ∑ cᵢ Hᵢ x)⁻¹` is a uniformly coercive metric. -/
theorem eventually_forall_isInvertible_one_add_sum_smul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {ι : Type*} [Fintype ι]
    {H : ι → E → E →L[ℝ] E} (hH : ∀ i x, IsSelfAdjoint (H i x))
    (hb : ∀ i, ∃ C, ∀ x, ‖H i x‖ ≤ C) :
    ∀ᶠ c in 𝓝 (0 : ι → ℝ), ∀ x, (1 + ∑ i, c i • H i x).IsInvertible ∧
      IsSelfAdjoint (1 + ∑ i, c i • H i x).inverse ∧
      ∀ v, 2 / 25 * ‖v‖ ^ 2 ≤ ⟪(1 + ∑ i, c i • H i x).inverse v, v⟫_ℝ := by
  choose C hC using hb
  -- For small `c`, every perturbation `∑ cᵢ Hᵢ x` has norm at most `1 / 2`.
  have hc : ∀ᶠ c in 𝓝 (0 : ι → ℝ), ‖c‖ * ∑ i, |C i| < 1 / 2 := by
    have h : Tendsto (fun c : ι → ℝ ↦ ‖c‖ * ∑ i, |C i|) (𝓝 0) (𝓝 0) :=
      (continuous_norm.mul continuous_const).tendsto' 0 0 (by simp)
    exact h.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [hc] with c hc x
  rw [Finset.mul_sum] at hc
  have hT : ‖∑ i, c i • H i x‖ ≤ 1 / 2 := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans hc.le)
    rw [norm_smul]
    exact mul_le_mul (norm_le_pi_norm c i) ((hC i x).trans (le_abs_self _)) (norm_nonneg _)
      (norm_nonneg _)
  have hsa : IsSelfAdjoint (1 + ∑ i, c i • H i x) :=
    (IsSelfAdjoint.one _).add (isSelfAdjoint_sum _ fun i _ ↦ (IsSelfAdjoint.all _).smul (hH i x))
  -- `1 + T` is invertible by the Neumann series, and its inverse is self-adjoint and coercive.
  have hinv : IsUnit (1 - -∑ i, c i • H i x) :=
    (Units.oneSub _ (by rw [norm_neg]; linarith)).isUnit
  rw [sub_neg_eq_add] at hinv
  refine ⟨ContinuousLinearMap.isInvertible_iff_isUnit.2 hinv, ?_,
    ContinuousLinearMap.mul_norm_sq_le_inner_inverse_one_add_of_norm_le hT⟩
  rw [← ContinuousLinearMap.ringInverse_eq_inverse]
  exact hsa.ringInverse

end TauCeti
