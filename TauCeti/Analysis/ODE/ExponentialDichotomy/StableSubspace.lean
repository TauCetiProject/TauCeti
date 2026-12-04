/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import TauCeti.Analysis.InnerProductSpace.LyapunovForm.Inertia
public import TauCeti.Analysis.ODE.ExponentialDichotomy.Hyperbolic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import TauCeti.Algebra.Polynomial.Roots
import TauCeti.Analysis.ODE.ExponentialDichotomy
import TauCeti.LinearAlgebra.Charpoly.CoprimeFactor
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Charpoly

/-!
# The stable and unstable subspaces of a hyperbolic operator

Let `A` be an operator on a finite-dimensional real normed space `E` whose characteristic
polynomial has no complex root on the imaginary axis. Its stable subspace
`ContinuousLinearMap.stableSubspace`, of the vectors `v` with `exp (t • A) v → 0` as `t → ∞`, and
its unstable subspace `ContinuousLinearMap.unstableSubspace`, with `exp (t • A) v → 0` as
`t → -∞`, are defined by the flow. This file identifies them with the spectral subspaces of `A`:
the stable subspace is the sum of the generalized eigenspaces of the eigenvalues with negative real
part, and the unstable subspace that of the eigenvalues with positive real part. Concretely, if an
annihilating polynomial of `A` factors as `pₛ * pᵤ` with coprime factors whose complex roots lie in
the open left and in the open right half-plane, then

`Eˢ(A) = ker pₛ(A)`, `Eᵘ(A) = ker pᵤ(A)`,

and `E` is their direct sum. Applied to the characteristic polynomial, the kernel of `pₛ(A)` has
dimension `deg pₛ`, so

`dim Eˢ(A) = #{eigenvalues of A with negative real part}`,
`dim Eᵘ(A) = #{eigenvalues of A with positive real part}`,

the eigenvalues being the complex roots of the characteristic polynomial, counted with
multiplicity.

The identification is the exponential dichotomy of
`ContinuousLinearMap.exists_projection_exponential_bounds_of_aeval_mul_eq_zero`, whose projection
has range `ker pₛ(A)` and complementary range `ker pᵤ(A)`. The range of a dichotomy projection is
the stable subspace and that of its complement the unstable subspace
(`ContinuousLinearMap.range_eq_stableSubspace_of_exponential_bounds`). The dimension count is
`LinearMap.finrank_ker_aeval_of_charpoly_eq_mul`.

## The inertia theorem of Ostrowski and Schneider

On a finite-dimensional real inner product space, let `S` be a symmetric Lyapunov form of `A`:
`c ‖v‖² ≤ ⟪S (A v), v⟫` with `c > 0`. Then `A` has no purely imaginary eigenvalue, and the number
of negative eigenvalues of `S` is the dimension of the stable subspace of `A`
(`ContinuousLinearMap.finrank_stableSubspace_eq_finrank_pointSpectralSubspace_Iio`). With the count
above this is the inertia theorem: `S` has as many negative eigenvalues as `A` has eigenvalues of
negative real part, and as many positive eigenvalues as `A` has eigenvalues of positive real part,
counted with multiplicity
(`ContinuousLinearMap.finrank_pointSpectralSubspace_Iio_eq_card_filter_aroots`).

## Main results

In the namespace `ContinuousLinearMap`:

* `stableSubspace_eq_ker_aeval`, `unstableSubspace_eq_ker_aeval`: `Eˢ(A) = ker pₛ(A)` and
  `Eᵘ(A) = ker pᵤ(A)` for a stable–unstable factorization `pₛ * pᵤ` of an annihilating polynomial.
* `isCompl_stableSubspace_unstableSubspace_of_aeval_eq_zero`: a hyperbolic operator splits `E`
  into its stable and unstable subspaces.
* `finrank_stableSubspace_eq_card_filter_aroots`, `finrank_unstableSubspace_eq_card_filter_aroots`:
  their dimensions count the eigenvalues of negative and of positive real part.
* `HasLyapunovForm.isCompl_stableSubspace_unstableSubspace`: an operator with a Lyapunov form
  splits `E` into its stable and unstable subspaces.
* `HasLyapunovForm.finrank_stableSubspace_eq_card_filter_aroots`,
  `HasLyapunovForm.finrank_unstableSubspace_eq_card_filter_aroots`: the same counts for an operator
  with a Lyapunov form.
* `finrank_pointSpectralSubspace_Iio_eq_card_filter_aroots`,
  `finrank_pointSpectralSubspace_Ioi_eq_card_filter_aroots`: the inertia theorem of Ostrowski and
  Schneider.

## References

* M. W. Hirsch, S. Smale and R. L. Devaney, *Differential Equations, Dynamical Systems, and an
  Introduction to Chaos*, 3rd ed., Academic Press, 2013, Chapter 4 (hyperbolic linear systems).
* A. Ostrowski and H. Schneider, *Some theorems on the inertia of general matrices*, J. Math. Anal.
  Appl. **4** (1962), 72–84.
-/

public section

open Polynomial Module Set
open scoped InnerProductSpace

namespace ContinuousLinearMap

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {A : E →L[ℝ] E} {ps pu : ℝ[X]}

/-- **The stable subspace is a spectral subspace.** If `(pₛ * pᵤ)(A) = 0` for coprime real
polynomials `pₛ`, `pᵤ` whose complex roots lie in the open left and in the open right half-plane,
then the vectors `v` with `exp (t • A) v → 0` as `t → ∞` are those killed by `pₛ(A)`. -/
theorem stableSubspace_eq_ker_aeval (hp : aeval A (ps * pu) = 0) (hcop : IsCoprime ps pu)
    (hps : ∀ z : ℂ, aeval z ps = 0 → z.re < 0) (hpu : ∀ z : ℂ, aeval z pu = 0 → 0 < z.re) :
    A.stableSubspace = LinearMap.ker (aeval (A : E →ₗ[ℝ] E) ps) := by
  obtain ⟨P, hP, hAP, hran, -, K, α, -, hα, hs, hu⟩ :=
    A.exists_projection_exponential_bounds_of_aeval_mul_eq_zero hp hcop hps hpu
  rw [← hran]
  exact (range_eq_stableSubspace_of_exponential_bounds (K := K) (NNReal.coe_pos.2 hα) hP hAP hs
    hu).symm

/-- **The unstable subspace is a spectral subspace.** If `(pₛ * pᵤ)(A) = 0` for coprime real
polynomials `pₛ`, `pᵤ` whose complex roots lie in the open left and in the open right half-plane,
then the vectors `v` with `exp (t • A) v → 0` as `t → -∞` are those killed by `pᵤ(A)`. -/
theorem unstableSubspace_eq_ker_aeval (hp : aeval A (ps * pu) = 0) (hcop : IsCoprime ps pu)
    (hps : ∀ z : ℂ, aeval z ps = 0 → z.re < 0) (hpu : ∀ z : ℂ, aeval z pu = 0 → 0 < z.re) :
    A.unstableSubspace = LinearMap.ker (aeval (A : E →ₗ[ℝ] E) pu) := by
  obtain ⟨P, hP, hAP, -, hran, K, α, -, hα, hs, hu⟩ :=
    A.exists_projection_exponential_bounds_of_aeval_mul_eq_zero hp hcop hps hpu
  rw [← hran]
  exact (range_id_sub_eq_unstableSubspace_of_exponential_bounds (K := K) (NNReal.coe_pos.2 hα) hP
    hAP hs hu).symm

/-- **A hyperbolic operator splits the space into its stable and unstable subspaces.** If `A` is
annihilated by a real polynomial without complex roots on the imaginary axis, then every vector is
uniquely the sum of a vector `v` with `exp (t • A) v → 0` as `t → ∞` and one with
`exp (t • A) v → 0` as `t → -∞`. -/
theorem isCompl_stableSubspace_unstableSubspace_of_aeval_eq_zero {p : ℝ[X]} (hp : aeval A p = 0)
    (hroots : ∀ z : ℂ, aeval z p = 0 → z.re ≠ 0) :
    IsCompl A.stableSubspace A.unstableSubspace := by
  obtain ⟨ps, pu, hcop, rfl, hps, hpu⟩ := p.exists_isCoprime_mul_eq_of_re_ne_zero hroots
  rw [stableSubspace_eq_ker_aeval hp hcop hps hpu, unstableSubspace_eq_ker_aeval hp hcop hps hpu]
  exact Module.End.isCompl_ker_aeval_of_isCoprime hcop
    (by rw [← toLinearMap_aeval, hp, toLinearMap_zero])

/-- **The dimension of the stable subspace counts the eigenvalues of negative real part.** If no
complex root of the characteristic polynomial of `A` lies on the imaginary axis, then the stable
subspace of `A`, of the `v` with `exp (t • A) v → 0` as `t → ∞`, has dimension the number of
complex roots of the characteristic polynomial with negative real part, counted with
multiplicity. -/
theorem finrank_stableSubspace_eq_card_filter_aroots
    (hA : ∀ z : ℂ, aeval z (A : E →ₗ[ℝ] E).charpoly = 0 → z.re ≠ 0) :
    finrank ℝ A.stableSubspace =
      Multiset.card (((A : E →ₗ[ℝ] E).charpoly.aroots ℂ).filter fun z ↦ z.re < 0) := by
  obtain ⟨ps, pu, hcop, hmul, hps, hpu⟩ :=
    (A : E →ₗ[ℝ] E).charpoly.exists_isCoprime_mul_eq_of_re_ne_zero hA
  rw [stableSubspace_eq_ker_aeval (hmul ▸ A.aeval_self_charpoly) hcop hps hpu,
    LinearMap.finrank_ker_aeval_of_charpoly_eq_mul hmul.symm hcop, ← hmul,
    filter_aroots_mul_eq_aroots_left (hmul ▸ (LinearMap.charpoly_monic _).ne_zero)
      (fun z hz ↦ hps z (mem_aroots.1 hz).2) fun z hz ↦ (hpu z (mem_aroots.1 hz).2).not_gt,
    IsAlgClosed.card_aroots_eq_natDegree]

/-- **The dimension of the unstable subspace counts the eigenvalues of positive real part.** If
no complex root of the characteristic polynomial of `A` lies on the imaginary axis, then the
unstable subspace of `A`, of the `v` with `exp (t • A) v → 0` as `t → -∞`, has dimension the
number of complex roots of the characteristic polynomial with positive real part, counted with
multiplicity. -/
theorem finrank_unstableSubspace_eq_card_filter_aroots
    (hA : ∀ z : ℂ, aeval z (A : E →ₗ[ℝ] E).charpoly = 0 → z.re ≠ 0) :
    finrank ℝ A.unstableSubspace =
      Multiset.card (((A : E →ₗ[ℝ] E).charpoly.aroots ℂ).filter fun z ↦ 0 < z.re) := by
  obtain ⟨ps, pu, hcop, hmul, hps, hpu⟩ :=
    (A : E →ₗ[ℝ] E).charpoly.exists_isCoprime_mul_eq_of_re_ne_zero hA
  rw [unstableSubspace_eq_ker_aeval (hmul ▸ A.aeval_self_charpoly) hcop hps hpu,
    LinearMap.finrank_ker_aeval_of_charpoly_eq_mul (hmul.symm.trans (mul_comm ps pu)) hcop.symm,
    ← hmul, mul_comm ps pu,
    filter_aroots_mul_eq_aroots_left
      (by rw [mul_comm, hmul]; exact (LinearMap.charpoly_monic _).ne_zero)
      (fun z hz ↦ hpu z (mem_aroots.1 hz).2) fun z hz ↦ (hps z (mem_aroots.1 hz).2).not_gt,
    IsAlgClosed.card_aroots_eq_natDegree]

end Normed

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A S : E →L[ℝ] E} {c : ℝ}

/-- **An operator with a Lyapunov form splits the space into its stable and unstable
subspaces.** In finite dimensions, if `A` has a Lyapunov form, then every vector is uniquely the
sum of a vector `v` with `exp (t • A) v → 0` as `t → ∞` and one with `exp (t • A) v → 0` as
`t → -∞`. -/
theorem HasLyapunovForm.isCompl_stableSubspace_unstableSubspace (h : A.HasLyapunovForm) :
    IsCompl A.stableSubspace A.unstableSubspace :=
  isCompl_stableSubspace_unstableSubspace_of_aeval_eq_zero A.aeval_self_charpoly fun _ ↦
    h.re_ne_zero_of_aeval_charpoly_eq_zero

/-- If `A` has a Lyapunov form, the dimension of its stable subspace is the number of eigenvalues
of `A` with negative real part, counted with multiplicity. -/
theorem HasLyapunovForm.finrank_stableSubspace_eq_card_filter_aroots (h : A.HasLyapunovForm) :
    finrank ℝ A.stableSubspace =
      Multiset.card (((A : E →ₗ[ℝ] E).charpoly.aroots ℂ).filter fun z ↦ z.re < 0) :=
  ContinuousLinearMap.finrank_stableSubspace_eq_card_filter_aroots fun _ ↦
    h.re_ne_zero_of_aeval_charpoly_eq_zero

/-- If `A` has a Lyapunov form, the dimension of its unstable subspace is the number of
eigenvalues of `A` with positive real part, counted with multiplicity. -/
theorem HasLyapunovForm.finrank_unstableSubspace_eq_card_filter_aroots (h : A.HasLyapunovForm) :
    finrank ℝ A.unstableSubspace =
      Multiset.card (((A : E →ₗ[ℝ] E).charpoly.aroots ℂ).filter fun z ↦ 0 < z.re) :=
  ContinuousLinearMap.finrank_unstableSubspace_eq_card_filter_aroots fun _ ↦
    h.re_ne_zero_of_aeval_charpoly_eq_zero

/-- **The inertia theorem of Ostrowski and Schneider, negative part.** If `S` is symmetric and
`c ‖v‖² ≤ ⟪S (A v), v⟫` with `c > 0`, then `S` has as many negative eigenvalues as `A` has
eigenvalues of negative real part, both counted with multiplicity. -/
theorem finrank_pointSpectralSubspace_Iio_eq_card_filter_aroots
    (hS : (S : E →ₗ[ℝ] E).IsSymmetric) (hc : 0 < c) (hcS : ∀ v, c * ‖v‖ ^ 2 ≤ ⟪S (A v), v⟫_ℝ) :
    finrank ℝ (Module.End.pointSpectralSubspace (S : E →ₗ[ℝ] E) (Iio 0)) =
      Multiset.card (((A : E →ₗ[ℝ] E).charpoly.aroots ℂ).filter fun z ↦ z.re < 0) := by
  rw [← finrank_stableSubspace_eq_finrank_pointSpectralSubspace_Iio hS hc hcS]
  exact (hasLyapunovForm_iff.2 ⟨S, hS, c, hc, hcS⟩).finrank_stableSubspace_eq_card_filter_aroots

/-- **The inertia theorem of Ostrowski and Schneider, positive part.** If `S` is symmetric and
`c ‖v‖² ≤ ⟪S (A v), v⟫` with `c > 0`, then `S` has as many positive eigenvalues as `A` has
eigenvalues of positive real part, both counted with multiplicity. -/
theorem finrank_pointSpectralSubspace_Ioi_eq_card_filter_aroots
    (hS : (S : E →ₗ[ℝ] E).IsSymmetric) (hc : 0 < c) (hcS : ∀ v, c * ‖v‖ ^ 2 ≤ ⟪S (A v), v⟫_ℝ) :
    finrank ℝ (Module.End.pointSpectralSubspace (S : E →ₗ[ℝ] E) (Ioi 0)) =
      Multiset.card (((A : E →ₗ[ℝ] E).charpoly.aroots ℂ).filter fun z ↦ 0 < z.re) := by
  rw [← finrank_unstableSubspace_eq_finrank_pointSpectralSubspace_Ioi hS hc hcS]
  exact (hasLyapunovForm_iff.2 ⟨S, hS, c, hc, hcS⟩).finrank_unstableSubspace_eq_card_filter_aroots

end InnerProduct

end ContinuousLinearMap
