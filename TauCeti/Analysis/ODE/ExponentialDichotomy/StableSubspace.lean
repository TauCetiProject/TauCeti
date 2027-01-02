/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import TauCeti.Analysis.InnerProductSpace.PointSpectrum
public import TauCeti.Analysis.ODE.ExponentialDichotomy.Hyperbolic
public import TauCeti.Analysis.ODE.Linear
public import TauCeti.LinearAlgebra.QuadraticForm.Signature
import Mathlib.FieldTheory.IsAlgClosed.Basic
import TauCeti.Algebra.Polynomial.Roots
import TauCeti.Analysis.InnerProductSpace.Symmetric.Signature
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
annihilating polynomial of `A` factors as `pₛ * pᵤ` with factors whose complex roots lie in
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

Let `B` be a symmetric bilinear form on `E` with `B (A v) v > 0` for `v ≠ 0`. Then `A` has no purely
imaginary eigenvalue, and `B` is negative definite on the stable subspace and positive definite on
the unstable one. As these are complementary, their dimensions are the negative and the positive
index of `B` (`ContinuousLinearMap.sigNeg_toQuadraticMap_eq_finrank_stableSubspace`).

On a finite-dimensional real inner product space, let `S` be a symmetric Lyapunov form of `A`:
`c ‖v‖² ≤ ⟪S (A v), v⟫` with `c > 0`. For `B v w = ⟪S v, w⟫` this says that the number of negative
eigenvalues of `S` is the dimension of the stable subspace of `A`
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
* `exists_mem_Ioo_isCompl_stableSubspace_unstableSubspace_sub_smul_id`: every operator becomes
  hyperbolic after an arbitrarily small shift.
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
* `sigNeg_toQuadraticMap_eq_finrank_stableSubspace`,
  `sigPos_toQuadraticMap_eq_finrank_unstableSubspace`: the negative and the positive index of a
  symmetric bilinear form `B` with `B (A v) v > 0` for `v ≠ 0` are the dimensions of the stable and
  of the unstable subspace of `A`.
* `finrank_stableSubspace_eq_finrank_pointSpectralSubspace_Iio`,
  `finrank_unstableSubspace_eq_finrank_pointSpectralSubspace_Ioi`: for a symmetric Lyapunov form
  `S`, these dimensions are the numbers of negative and of positive eigenvalues of `S`.

## References

* M. W. Hirsch, S. Smale and R. L. Devaney, *Differential Equations, Dynamical Systems, and an
  Introduction to Chaos*, 3rd ed., Academic Press, 2013, Chapter 4 (hyperbolic linear systems).
* A. Ostrowski and H. Schneider, *Some theorems on the inertia of general matrices*, J. Math. Anal.
  Appl. **4** (1962), 72–84.
-/

public section

open Filter Polynomial Module Set
open scoped InnerProductSpace Topology

namespace ContinuousLinearMap

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {A : E →L[ℝ] E} {ps pu : ℝ[X]}

/-- **The stable subspace is a spectral subspace.** If `(pₛ * pᵤ)(A) = 0` for real
polynomials `pₛ`, `pᵤ` whose complex roots lie in the open left and in the open right half-plane,
then the vectors `v` with `exp (t • A) v → 0` as `t → ∞` are those killed by `pₛ(A)`. -/
theorem stableSubspace_eq_ker_aeval (hp : aeval A (ps * pu) = 0)
    (hps : ∀ z : ℂ, aeval z ps = 0 → z.re < 0) (hpu : ∀ z : ℂ, aeval z pu = 0 → 0 < z.re) :
    A.stableSubspace = LinearMap.ker (aeval (A : E →ₗ[ℝ] E) ps) := by
  obtain ⟨P, hP, hAP, hran, -, K, α, -, hα, hs, hu⟩ :=
    A.exists_projection_exponential_bounds_of_aeval_mul_eq_zero hp hps hpu
  rw [← hran]
  exact (range_eq_stableSubspace_of_exponential_bounds (K := K) (NNReal.coe_pos.2 hα) hP hAP hs
    hu).symm

/-- **The unstable subspace is a spectral subspace.** If `(pₛ * pᵤ)(A) = 0` for real
polynomials `pₛ`, `pᵤ` whose complex roots lie in the open left and in the open right half-plane,
then the vectors `v` with `exp (t • A) v → 0` as `t → -∞` are those killed by `pᵤ(A)`. -/
theorem unstableSubspace_eq_ker_aeval (hp : aeval A (ps * pu) = 0)
    (hps : ∀ z : ℂ, aeval z ps = 0 → z.re < 0) (hpu : ∀ z : ℂ, aeval z pu = 0 → 0 < z.re) :
    A.unstableSubspace = LinearMap.ker (aeval (A : E →ₗ[ℝ] E) pu) := by
  obtain ⟨P, hP, hAP, -, hran, K, α, -, hα, hs, hu⟩ :=
    A.exists_projection_exponential_bounds_of_aeval_mul_eq_zero hp hps hpu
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
  rw [stableSubspace_eq_ker_aeval hp hps hpu, unstableSubspace_eq_ker_aeval hp hps hpu]
  exact Module.End.isCompl_ker_aeval_of_isCoprime hcop
    (by rw [← toLinearMap_aeval, hp, toLinearMap_zero])

/-- **Every operator becomes hyperbolic after an arbitrarily small shift.** Every nonempty open
interval contains a `δ` such that the space is the direct sum of the stable and the unstable
subspace of `A - δ`. -/
theorem exists_mem_Ioo_isCompl_stableSubspace_unstableSubspace_sub_smul_id (A : E →L[ℝ] E) {a b : ℝ}
    (hab : a < b) : ∃ δ ∈ Ioo a b, IsCompl (A - δ • ContinuousLinearMap.id ℝ E).stableSubspace
      (A - δ • ContinuousLinearMap.id ℝ E).unstableSubspace := by
  set q := (A : E →ₗ[ℝ] E).charpoly
  have hq : q ≠ 0 := (LinearMap.charpoly_monic _).ne_zero
  -- Any `δ` which is not the real part of an eigenvalue will do.
  obtain ⟨δ, hδ, hδq⟩ := (Ioo_infinite hab).exists_notMem_finite
    ((q.rootSet_finite ℂ).image Complex.re)
  refine ⟨δ, hδ, isCompl_stableSubspace_unstableSubspace_of_aeval_eq_zero
    (p := q.comp (X + C δ)) ?_ fun z hz hre ↦ hδq ⟨z + δ, ?_, by simp [hre]⟩⟩
  · rw [aeval_comp]
    convert A.aeval_self_charpoly using 2
    simp [Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.one_def]
  · rw [aeval_comp] at hz
    exact (mem_rootSet_of_ne hq).2 (by simpa using hz)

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
  rw [stableSubspace_eq_ker_aeval (hmul ▸ A.aeval_self_charpoly) hps hpu,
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
  rw [unstableSubspace_eq_ker_aeval (hmul ▸ A.aeval_self_charpoly) hps hpu,
    LinearMap.finrank_ker_aeval_of_charpoly_eq_mul (hmul.symm.trans (mul_comm ps pu)) hcop.symm,
    ← hmul, mul_comm ps pu,
    filter_aroots_mul_eq_aroots_left
      (by rw [mul_comm, hmul]; exact (LinearMap.charpoly_monic _).ne_zero)
      (fun z hz ↦ hpu z (mem_aroots.1 hz).2) fun z hz ↦ (hps z (mem_aroots.1 hz).2).not_gt,
    IsAlgClosed.card_aroots_eq_natDegree]

end Normed

section BilinearLyapunov

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {A : E →L[ℝ] E} {B : E →L[ℝ] E →L[ℝ] ℝ}

/-- **The inertia theorem for a bilinear Lyapunov form, negative part.** Let `A` be an operator on a
finite-dimensional real normed space and `B` a symmetric bilinear form with `B (A v) v > 0` for
`v ≠ 0`. The negative index of `B` is the dimension of the stable subspace of `A`. -/
theorem sigNeg_toQuadraticMap_eq_finrank_stableSubspace (hB : ∀ v w, B v w = B w v)
    (hAB : ∀ v, v ≠ 0 → 0 < B (A v) v) :
    sigNeg B.toBilinForm.toQuadraticMap = finrank ℝ A.stableSubspace := by
  refine QuadraticForm.sigNeg_eq_finrank_of_codisjoint_of_negDef _
    (isCompl_stableSubspace_unstableSubspace_of_aeval_eq_zero
      (ContinuousLinearMap.aeval_self_charpoly A) fun z ↦
      Module.End.re_ne_zero_of_aeval_charpoly_eq_zero fun _ _ _ ↦
        eq_zero_of_apply_eq_neg_smul_of_apply_eq_smul_of_forall_pos hB hAB).codisjoint
    (fun v hv ↦ ?_) fun v hv ↦ ?_
  · simpa using apply_self_neg_of_mem_stableSubspace hB hAB v.property (by simpa using hv)
  · rcases eq_or_ne v 0 with rfl | hv0
    · simp
    · simpa using (apply_self_pos_of_mem_unstableSubspace hB hAB hv hv0).le

/-- **The inertia theorem for a bilinear Lyapunov form, positive part.** Let `A` be an operator on a
finite-dimensional real normed space and `B` a symmetric bilinear form with `B (A v) v > 0` for
`v ≠ 0`. The positive index of `B` is the dimension of the unstable subspace of `A`. -/
theorem sigPos_toQuadraticMap_eq_finrank_unstableSubspace (hB : ∀ v w, B v w = B w v)
    (hAB : ∀ v, v ≠ 0 → 0 < B (A v) v) :
    sigPos B.toBilinForm.toQuadraticMap = finrank ℝ A.unstableSubspace := by
  have hneg : (-B).toBilinForm.toQuadraticMap = -B.toBilinForm.toQuadraticMap := by
    ext v
    simp
  rw [← stableSubspace_neg, ← sigNeg_toQuadraticMap_eq_finrank_stableSubspace (B := -B)
    (by simpa using hB) (by simpa using hAB), hneg, sigNeg_neg]

end BilinearLyapunov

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

/-- **The inertia theorem for the stable subspace.** If `S` is symmetric and
`c ‖v‖² ≤ ⟪S (A v), v⟫` with `c > 0`, then the dimension of the stable subspace of `A`, on which
`exp (t • A) v → 0` as `t → ∞`, is the number of negative eigenvalues of `S` counted with
multiplicity. -/
theorem finrank_stableSubspace_eq_finrank_pointSpectralSubspace_Iio
    (hS : (S : E →ₗ[ℝ] E).IsSymmetric) (hc : 0 < c) (hcS : ∀ v, c * ‖v‖ ^ 2 ≤ ⟪S (A v), v⟫_ℝ) :
    finrank ℝ A.stableSubspace =
      finrank ℝ (Module.End.pointSpectralSubspace (S : E →ₗ[ℝ] E) (Iio 0)) := by
  obtain ⟨hB, hAB⟩ := innerSL_comp_apply_swap_and_forall_pos hS hc hcS
  rw [← sigNeg_toQuadraticMap_eq_finrank_stableSubspace hB hAB, hS.sigNeg_toBilinForm_innerSL_comp]

/-- **The inertia theorem for the unstable subspace.** If `S` is symmetric and
`c ‖v‖² ≤ ⟪S (A v), v⟫` with `c > 0`, then the dimension of the unstable subspace of `A`, on which
`exp (t • A) v → 0` as `t → -∞`, is the number of positive eigenvalues of `S` counted with
multiplicity. -/
theorem finrank_unstableSubspace_eq_finrank_pointSpectralSubspace_Ioi
    (hS : (S : E →ₗ[ℝ] E).IsSymmetric) (hc : 0 < c) (hcS : ∀ v, c * ‖v‖ ^ 2 ≤ ⟪S (A v), v⟫_ℝ) :
    finrank ℝ A.unstableSubspace =
      finrank ℝ (Module.End.pointSpectralSubspace (S : E →ₗ[ℝ] E) (Ioi 0)) := by
  obtain ⟨hB, hAB⟩ := innerSL_comp_apply_swap_and_forall_pos hS hc hcS
  rw [← sigPos_toQuadraticMap_eq_finrank_unstableSubspace hB hAB,
    hS.sigPos_toBilinForm_innerSL_comp]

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
