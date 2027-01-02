/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import TauCeti.Analysis.Normed.Lp.PiLp.Basic

/-!
# The Bauer–Fike theorem

Let `A` be an operator on a normed space `E` that is diagonalized by a continuous linear
equivalence `V : ℓ^p(ι) ≃L E` from the finite `ℓ^p` space, `1 ≤ p ≤ ∞`: `V` sends the `i`-th
coordinate vector to an eigenvector of `A` with eigenvalue `lam i`. The Bauer–Fike theorem
(`ContinuousLinearMap.exists_norm_sub_le_cond_mul_norm_of_mem_spectrum`) says that for every
operator `Δ` each point `μ` of the spectrum of `A + Δ` lies within `‖V‖ ‖V⁻¹‖ ‖Δ‖` of some
`lam i`. The factor `‖V‖ ‖V⁻¹‖` is the condition number of the eigenvector coordinates; the norm
on `E` may differ from the `ℓ^p` norm, so it is a mixed condition number.

Its residual form (`ContinuousLinearMap.exists_norm_sub_mul_norm_le_cond_mul_norm_apply_sub_smul`)
says that, for nonempty `ι`, for every vector `u` and scalar `μ` some `lam i` satisfies
`‖lam i - μ‖ ‖u‖ ≤ ‖V‖ ‖V⁻¹‖ ‖A u - μ u‖`: for `u ≠ 0`, some `lam i` lies within
`‖V‖ ‖V⁻¹‖ ‖A u - μ u‖ / ‖u‖` of `μ`, so `μ` is near an eigenvalue of `A` when the relative
residual `‖A u - μ u‖ / ‖u‖` is small compared with `(‖V‖ ‖V⁻¹‖)⁻¹`.
Both follow from one observation. In the coordinates `c = V⁻¹ u`, the vector `V⁻¹ (A u - μ u)`
has coordinates `(lam i - μ) c i`, so its `ℓ^p` norm is at least `minᵢ ‖lam i - μ‖ ‖c‖`. The
only property of the `ℓ^p` norm used is its monotonicity in the moduli of the coordinates.

## References

* F. L. Bauer and C. T. Fike, *Norms and exclusion theorems*, Numer. Math. 2 (1960), 137–141.
* Y. Saad, *Numerical Methods for Large Eigenvalue Problems*, 2nd edition, SIAM (2011),
  Theorem 3.6 (the residual form for the Euclidean norm and `p = 2`).
-/

public section

open scoped ENNReal

namespace ContinuousLinearMap

variable {𝕜 ι E : Type*} [NontriviallyNormedField 𝕜] [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Bauer–Fike theorem, residual form.** If `ι` is nonempty and `V : ℓ^p(ι) ≃L E` sends the
`i`-th coordinate vector to an eigenvector of `A` with eigenvalue `lam i`, then for every vector
`u` and scalar `μ` some `lam i` satisfies `‖lam i - μ‖ ‖u‖ ≤ ‖V‖ ‖V⁻¹‖ ‖A u - μ u‖`. For a unit
vector `u` this bounds the distance from `μ` to the nearest `lam i` by the condition number of `V`
times the residual `‖A u - μ u‖`. -/
theorem exists_norm_sub_mul_norm_le_cond_mul_norm_apply_sub_smul [Nonempty ι] (A : E →L[𝕜] E)
    (V : PiLp p (fun _ : ι ↦ 𝕜) ≃L[𝕜] E) {lam : ι → 𝕜}
    (hV : ∀ i, A (V (PiLp.single p i 1)) = lam i • V (PiLp.single p i 1)) (μ : 𝕜) (u : E) :
    ∃ i, ‖lam i - μ‖ * ‖u‖ ≤ ‖(V : PiLp p (fun _ : ι ↦ 𝕜) →L[𝕜] E)‖ *
      ‖(V.symm : E →L[𝕜] PiLp p (fun _ : ι ↦ 𝕜))‖ * ‖A u - μ • u‖ := by
  obtain ⟨i, hi⟩ := Finite.exists_min fun i ↦ ‖lam i - μ‖
  refine ⟨i, ?_⟩
  set V' := (V : PiLp p (fun _ : ι ↦ 𝕜) →L[𝕜] E)
  obtain ⟨c, rfl⟩ : ∃ c, V c = u := ⟨V.symm u, V.apply_symm_apply u⟩
  -- In the coordinates `c` of `V c`, the residual of `μ` has coordinates `(lam j - μ) c j`.
  have hres : V.symm (A (V c) - μ • V c) = WithLp.toLp p fun j ↦ (lam j - μ) * c j := by
    have hc : ∑ j, c j • PiLp.single p j (1 : 𝕜) = c := by
      ext j
      simp [Pi.single_apply]
    conv_lhs => rw [← hc]
    ext j
    simp [hV, Pi.single_apply, sub_mul, mul_comm]
  -- The `ℓ^p` norm is monotone in the moduli of the coordinates, and `‖lam i - μ‖` is least.
  have hlow : ‖lam i - μ‖ * ‖c‖ ≤ ‖V.symm (A (V c) - μ • V c)‖ := by
    rw [← norm_smul, hres]
    refine PiLp.norm_mono fun j ↦ ?_
    simpa [norm_mul] using mul_le_mul_of_nonneg_right (hi j) (norm_nonneg (c j))
  calc ‖lam i - μ‖ * ‖V c‖
      ≤ ‖lam i - μ‖ * (‖V'‖ * ‖c‖) := by gcongr; exact V'.le_opNorm c
    _ = ‖V'‖ * (‖lam i - μ‖ * ‖c‖) := by ring
    _ ≤ ‖V'‖ * (‖(V.symm : E →L[𝕜] PiLp p (fun _ : ι ↦ 𝕜))‖ * ‖A (V c) - μ • V c‖) :=
        mul_le_mul_of_nonneg_left
          (hlow.trans ((V.symm : E →L[𝕜] PiLp p (fun _ : ι ↦ 𝕜)).le_opNorm _)) (norm_nonneg _)
    _ = _ := by ring

/-- **Bauer–Fike theorem.** If `V : ℓ^p(ι) ≃L E` sends the `i`-th coordinate vector to an
eigenvector of `A` with eigenvalue `lam i`, then for every operator `Δ`, every point `μ` of the
spectrum of `A + Δ` lies within `‖V‖ ‖V⁻¹‖ ‖Δ‖` of some `lam i`. -/
theorem exists_norm_sub_le_cond_mul_norm_of_mem_spectrum [CompleteSpace 𝕜] (A : E →L[𝕜] E)
    (V : PiLp p (fun _ : ι ↦ 𝕜) ≃L[𝕜] E) {lam : ι → 𝕜}
    (hV : ∀ i, A (V (PiLp.single p i 1)) = lam i • V (PiLp.single p i 1)) (Δ : E →L[𝕜] E)
    {μ : 𝕜} (hμ : μ ∈ spectrum 𝕜 (A + Δ)) :
    ∃ i, ‖lam i - μ‖ ≤ ‖(V : PiLp p (fun _ : ι ↦ 𝕜) →L[𝕜] E)‖ *
      ‖(V.symm : E →L[𝕜] PiLp p (fun _ : ι ↦ 𝕜))‖ * ‖Δ‖ := by
  -- `E` is finite-dimensional, so `μ` is an eigenvalue of `A + Δ`.
  have := V.toLinearEquiv.finiteDimensional
  have := FiniteDimensional.completeSpace 𝕜 E
  rw [spectrum_eq, ← Module.End.hasEigenvalue_iff_mem_spectrum] at hμ
  obtain ⟨u, hu⟩ := hμ.exists_hasEigenvector
  have hu0 : 0 < ‖u‖ := norm_pos_iff.2 hu.2
  have : Nonempty ι := by
    by_contra hι
    rw [not_nonempty_iff] at hι
    exact hu.2 <| V.symm.injective <| by ext i; exact isEmptyElim i
  -- An eigenvector `u` of `A + Δ` has residual `A u - μ u = -Δ u` for `A`.
  have hres : A u - μ • u = -Δ u := by
    rw [← hu.apply_eq_smul]
    simp
  obtain ⟨i, hi⟩ := A.exists_norm_sub_mul_norm_le_cond_mul_norm_apply_sub_smul V hV μ u
  refine ⟨i, le_of_mul_le_mul_right ?_ hu0⟩
  rw [hres, norm_neg] at hi
  refine hi.trans ?_
  rw [mul_assoc _ ‖Δ‖]
  gcongr
  exact Δ.le_opNorm u

end ContinuousLinearMap
