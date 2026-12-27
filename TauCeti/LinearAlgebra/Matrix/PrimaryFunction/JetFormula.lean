/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.PrimaryFunction.Basic
public import TauCeti.LinearAlgebra.Matrix.PrimaryFunction.ScalarOn
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import TauCeti.Algebra.Polynomial.HasseDeriv
import TauCeti.LinearAlgebra.Eigenspace.Aeval
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Eigenspace.Minpoly

/-!
# The jet formula for the primary matrix function

Let `A` be a square matrix over a field `K` of characteristic zero whose generalized eigenspaces
span `K^n`, as they do when `K` is algebraically closed, and let `P_μ = A.scalarOn (Pi.single μ 1)`
be the projection onto the generalized eigenspace of `μ` along the others. The *jet formula*
expresses the primary function of a jet through these projections:

  `f(A) = ∑_μ ∑_{j < r_μ} f⁽ʲ⁾(μ) / j! • (A - μ)^j P_μ`,

where `μ` runs over the eigenvalues of `A` and `r_μ` is the index of `μ`
(`TauCeti.jordanIndex`). It is the Taylor expansion of `f` at each eigenvalue, applied on the
corresponding generalized eigenspace and truncated where `A - μ` becomes nilpotent there. In
contrast to the definition of `TauCeti.primaryFunction` through a Hermite interpolant, it gives
`f(A)` in closed form, linearly in the jet, once the projections and the nilpotent parts
`(A - μ) P_μ` are known.

On the generalized eigenspace of `μ`, `(A - μ)^{r_μ}` vanishes
(`TauCeti.sub_smul_one_pow_jordanIndex_mulVec_eq_zero`), so the value of a polynomial `p` at `A`
on a generalized eigenvector is its Taylor polynomial at `μ` of degree below `r_μ`
(`TauCeti.aeval_mulVec_eq_sum_of_mem_maxGenEigenspace`, the matrix case of
`Module.End.aeval_apply_eq_sum_of_mem_genEigenspace`). For a Hermite interpolant the Taylor
coefficients are the normalized jet `jet μ j / j!`, which gives the action of the primary function
on generalized eigenvectors (`TauCeti.primaryFunction_mulVec_of_mem_maxGenEigenspace`) and then the
jet formula. The first two statements hold over any field; the two about the primary function need
characteristic zero, where every jet has a Hermite interpolant and the factorials are invertible.

## Main results

* `TauCeti.sub_smul_one_pow_jordanIndex_mulVec_eq_zero`: `(A - μ)^{r_μ}` kills the generalized
  eigenspace of `μ`.
* `TauCeti.aeval_mulVec_eq_sum_of_mem_maxGenEigenspace`: a polynomial at `A` acts on a generalized
  eigenvector for `μ` through its Hasse derivatives at `μ` of orders below `r_μ`.
* `TauCeti.primaryFunction_mulVec_of_mem_maxGenEigenspace`: the primary function acts on a
  generalized eigenvector for `μ` through the jet at `μ`, in characteristic zero.
* `TauCeti.primaryFunction_eq_sum_smul_mul_scalarOn`: the jet formula, in characteristic zero.

## References

* N. J. Higham, *Functions of Matrices: Theory and Computation*, SIAM, 2008, Chapter 1.
-/

public section

open Matrix Module.End Polynomial
open scoped Nat

namespace TauCeti

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

/-- On the generalized eigenspace of `A` for `μ`, the matrix `A - μ` is nilpotent of order at most
the index of `μ`: `(A - μ)^{r_μ}` kills every generalized eigenvector for `μ`. For `μ` not an
eigenvalue the index is `0` and the generalized eigenspace is `0`. -/
theorem sub_smul_one_pow_jordanIndex_mulVec_eq_zero {A : Matrix n n K} {μ : K} {v : n → K}
    (hv : v ∈ maxGenEigenspace A.mulVecLin μ) : (A - μ • 1) ^ jordanIndex A μ *ᵥ v = 0 := by
  rw [maxGenEigenspace_eq_genEigenspace_rootMultiplicity (.of_finite K _), minpoly_mulVecLin,
    ← jordanIndex_def, mem_genEigenspace_nat, LinearMap.mem_ker] at hv
  have hsub : (A - μ • 1).mulVecLin = A.mulVecLin - μ • 1 :=
    LinearMap.ext fun w ↦ by simp
  rw [← mulVecLin_apply, mulVecLin_pow, hsub, hv]

/-- **Polynomials on a generalized eigenspace.** On a generalized eigenvector `v` of `A` for `μ`,
the value of a polynomial `p` at `A` is given by the Taylor expansion of `p` at `μ`, truncated
below the index `r_μ`: `p(A) v = ∑_{j < r_μ} (D_j p)(μ) • (A - μ)^j v`, with `D_j` the `j`-th Hasse
derivative. -/
theorem aeval_mulVec_eq_sum_of_mem_maxGenEigenspace (p : K[X]) {A : Matrix n n K} {μ : K}
    {v : n → K} (hv : v ∈ maxGenEigenspace A.mulVecLin μ) :
    aeval A p *ᵥ v = ∑ j ∈ Finset.range (jordanIndex A μ),
      (hasseDeriv j p).eval μ • ((A - μ • 1) ^ j *ᵥ v) := by
  rw [maxGenEigenspace_eq_genEigenspace_rootMultiplicity (.of_finite K _), minpoly_mulVecLin,
    ← jordanIndex_def] at hv
  have h := aeval_apply_eq_sum_of_mem_genEigenspace p hv
  have hA : A.mulVecLin = toLinAlgEquiv' A :=
    LinearMap.ext fun w ↦ by rw [mulVecLin_apply, toLinAlgEquiv'_apply]
  rw [hA, aeval_algHom_apply] at h
  have hsub (j : ℕ) : (toLinAlgEquiv' A - μ • 1) ^ j = toLinAlgEquiv' ((A - μ • 1) ^ j) := by
    rw [map_pow, map_sub, map_smul, map_one]
  simpa only [hsub, toLinAlgEquiv'_apply] using h

/-- **The primary function on a generalized eigenspace.** Over a field of characteristic zero, on a
generalized eigenvector `v` of `A` for `μ`, the primary function of a jet acts through the jet at
`μ` below the index:
`f(A) v = ∑_{j < r_μ} f⁽ʲ⁾(μ) / j! • (A - μ)^j v`. -/
theorem primaryFunction_mulVec_of_mem_maxGenEigenspace [CharZero K] (jet : K → ℕ → K)
    {A : Matrix n n K} {μ : K} {v : n → K} (hv : v ∈ maxGenEigenspace A.mulVecLin μ) :
    primaryFunction A jet *ᵥ v = ∑ j ∈ Finset.range (jordanIndex A μ),
      (jet μ j / j !) • ((A - μ • 1) ^ j *ᵥ v) := by
  obtain ⟨r, hr, h⟩ := exists_isHermiteInterpolant_and_primaryFunction_eq_aeval A jet
  rw [h, aeval_mulVec_eq_sum_of_mem_maxGenEigenspace _ hv]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj : j < jordanIndex A μ := Finset.mem_range.1 hj
  rw [← hr.eval_iterate_derivative ((jordanIndex_pos_iff A μ).1 (j.zero_le.trans_lt hj)) hj,
    eval_iterate_derivative_eq_factorial_mul,
    mul_div_cancel_left₀ _ (by exact_mod_cast j.factorial_ne_zero)]

/-- **The jet formula.** Over a field of characteristic zero, if the generalized eigenspaces of `A`
span, as they do when the field is algebraically closed, the primary function of a jet is
`f(A) = ∑_μ ∑_{j < r_μ} f⁽ʲ⁾(μ) / j! • (A - μ)^j P_μ`, where `P_μ = A.scalarOn (Pi.single μ 1)`
is the projection onto the generalized eigenspace of `μ` along the others and `r_μ` is the index
of `μ`. The eigenvalues may be enumerated by any finite set `s` containing the spectrum, since the
index vanishes off the spectrum. -/
theorem primaryFunction_eq_sum_smul_mul_scalarOn [CharZero K] [DecidableEq K] {A : Matrix n n K}
    (hA : ⨆ μ, maxGenEigenspace A.mulVecLin μ = ⊤) (jet : K → ℕ → K) {s : Finset K}
    (hs : spectrum K A ⊆ s) :
    primaryFunction A jet = ∑ μ ∈ s, ∑ j ∈ Finset.range (jordanIndex A μ),
      (jet μ j / j !) • ((A - μ • 1) ^ j * A.scalarOn (Pi.single μ 1)) := by
  refine eq_of_mulVec_comp_eq_of_iSup_maxGenEigenspace_eq_top hA fun ν v hv ↦ ?_
  simp only [Algebra.algebraMap_self, RingHom.coe_id, Function.id_comp]
  rw [primaryFunction_mulVec_of_mem_maxGenEigenspace jet hv, sum_mulVec]
  -- Only the projection `P_ν` is nonzero on `v`, where it is the identity.
  have hterm (μ : K) : (∑ j ∈ Finset.range (jordanIndex A μ),
      (jet μ j / j !) • ((A - μ • 1) ^ j * A.scalarOn (Pi.single μ 1))) *ᵥ v =
      if μ = ν then ∑ j ∈ Finset.range (jordanIndex A ν),
        (jet ν j / j !) • ((A - ν • 1) ^ j *ᵥ v) else 0 := by
    have hP := scalarOn_mulVec_of_mem_maxGenEigenspace hA (Pi.single μ (1 : K)) hv
    simp only [Algebra.algebraMap_self, RingHom.coe_id, Function.id_comp] at hP
    split_ifs with hμ
    · subst hμ
      simp [sum_mulVec, smul_mulVec, ← mulVec_mulVec, hP]
    · simp [sum_mulVec, smul_mulVec, ← mulVec_mulVec, hP, Pi.single_eq_of_ne (Ne.symm hμ)]
  rw [Finset.sum_congr rfl fun μ _ ↦ hterm μ, Finset.sum_ite_eq']
  split_ifs with hν
  · rfl
  · -- Off the spectrum the index is `0`, so the sum is empty.
    rw [(jordanIndex_eq_zero_iff A ν).2 fun h ↦ hν (hs h), Finset.sum_range_zero]

end TauCeti
