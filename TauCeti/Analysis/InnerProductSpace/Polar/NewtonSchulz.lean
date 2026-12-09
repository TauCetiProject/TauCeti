/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.FunctionalCalculusComparison
public import TauCeti.Analysis.InnerProductSpace.Polar.Finite
public import TauCeti.Analysis.InnerProductSpace.Polar.Frobenius
public import TauCeti.Analysis.InnerProductSpace.Polar.FunctionOfModulus
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.Basic
public import TauCeti.Analysis.SpecialFunctions.NewtonSchulz

/-!
# Odd polynomial iterations of Newton–Schulz type on linear maps

For real coefficients `c₀, …, cₙ₋₁`, the **odd polynomial step** replaces a linear map
`X : E → F` between finite-dimensional inner product spaces by

`oddStep c X = ∑ⱼ cⱼ X (X† X)ʲ = ∑ⱼ cⱼ (X X†)ʲ X`.

The cubic and quintic Newton–Schulz iterations for the polar factor are the coefficients
`cubicCoeffs` and `quinticCoeffs`, and the step of the Muon optimizer is `muonCoeffs`; Muon
applies it to the Frobenius normalization `‖A‖_F⁻¹ A` of a gradient `A`, which gives
`muonDirection`.

The step acts on the singular values alone. Write `X = U |X|` for the polar decomposition, with
`U` the canonical polar factor and `|X| = √(X† X)` the modulus, and `p = oddScalar c` for the odd
scalar polynomial `t ↦ ∑ⱼ cⱼ t^(2j+1)`. Then

`oddStep c X = U p(|X|)`, and more generally `(oddStep c)^[k] X = U p^[k](|X|)`,

where `p^[k](|X|)` is the functional calculus of the symmetric operator `|X|`. The key point is
that for every real function `f` with `f 0 = 0`, the map `Y = U f(|X|)` satisfies
`Y† Y = f(|X|)²`, because `U† U` is the projection onto `(ker X)ᗮ`, which contains the range of
`f(|X|)` (`LinearMap.adjoint_comp_self_polarFactor_comp_cfc` in
`TauCeti.Analysis.InnerProductSpace.Polar.Finite`). Hence `Y (Y† Y)ʲ = U f(|X|)^(2j+1)`, and
summing gives `oddStep c Y = U (p ∘ f)(|X|)`. Consequently the modulus of the `k`-th iterate
is `|p^[k]|(|X|)`, and when `p^[k]` is positive at every nonzero singular value of `X`, the
iterate has the same polar factor as `X`. The spectral form is stated both with the finite
symmetric calculus `LinearMap.IsSymmetric.cfc` and with Mathlib's continuous functional
calculus `cfc` of the bounded operator `|X|`.

So the convergence of an odd polynomial iteration to the polar factor is a question about the
orbits of `p` on the singular values, which `TauCeti.Analysis.SpecialFunctions.NewtonSchulz`
studies. Concretely, the deviation of the `k`-th iterate from `U` is `U (p^[k] - 1)(|X|)`, so
with `σ₀, …, σ_{r-1}` the nonzero singular values of `X`, its operator-norm error is
`maxᵢ<r |p^[k](σᵢ) - 1|`, its squared Frobenius error is `∑ᵢ<r (p^[k](σᵢ) - 1)²`, and its real
trace pairing with `X` is `∑ᵢ<r σᵢ p^[k](σᵢ)`. Hence the iterates converge to `U` as soon as the
scalar orbits of the nonzero singular values converge to `1`. Started at the Frobenius
normalization `‖A‖_F⁻¹ A`, whose nonzero singular values lie in `(0, 1]`, the cubic and quintic
Newton–Schulz iterations therefore converge to the polar factor of `A`.

## Main definitions

* `TauCeti.oddStep c X`: the odd polynomial step `∑ⱼ cⱼ X (X† X)ʲ`.
* `TauCeti.muonDirection k A`: `k` steps of Muon's quintic from `‖A‖_F⁻¹ A`.

## Main statements

* `TauCeti.oddStep_eq_sum_pow_comp`: `oddStep c X = ∑ⱼ cⱼ (X X†)ʲ X`.
* `TauCeti.oddStep_fin_three`: the three-term form `a X + b X X† X + c X (X† X)²`.
* `TauCeti.oddStep_polarFactor_comp_cfc`: `oddStep c (U f(|X|)) = U (p ∘ f)(|X|)`.
* `TauCeti.oddStep_iterate_eq_polarFactor_comp_cfc`,
  `TauCeti.toContinuousLinearMap_oddStep_iterate`: the spectral form `U p^[k](|X|)` of the
  iterates, with the finite and with the continuous functional calculus.
* `TauCeti.operatorAbs_oddStep_iterate`, `TauCeti.polarFactor_oddStep_iterate`: the modulus of
  the iterates, and the invariance of the polar factor.
* `TauCeti.opNorm_oddStep_iterate_sub_polarFactor`,
  `TauCeti.sq_frobenius_oddStep_iterate_sub_polarFactor`: the operator-norm and Frobenius
  errors of the iterates.
* `TauCeti.traceInner_oddStep_iterate`: the alignment `⟪(oddStep c)^[k] X, X⟫` of the iterates.
* `TauCeti.tendsto_oddStep_iterate`: convergence of the iterates to the polar factor when the
  scalar orbits of the nonzero singular values converge to `1`.
* `TauCeti.tendsto_oddStep_cubicCoeffs_iterate`, `TauCeti.tendsto_oddStep_quinticCoeffs_iterate`:
  convergence of the cubic and quintic Newton–Schulz iterations from any start whose singular
  values are below `√3`, respectively at most `1`.
* `TauCeti.tendsto_oddStep_cubicCoeffs_iterate_frobenius_inv_smul`,
  `TauCeti.tendsto_oddStep_quinticCoeffs_iterate_frobenius_inv_smul`: convergence of the cubic
  and quintic Newton–Schulz iterations from the Frobenius normalization.

## References

* J. Bernstein and L. Newhouse, *Old optimizer, new norm: an anthology*, 2024,
  arXiv:2409.20325, Appendix A, for the spectral form of the cubic iteration on invertible
  matrices.
* K. Jordan et al., *Muon: an optimizer for hidden layers in neural networks*, 2024,
  <https://kellerjordan.github.io/posts/muon/>, section *Proving that NS iteration
  orthogonalizes the update*, for the form `a X + b (X X†) X + c (X X†)² X` of the step.
* A prior formalization of the spectral form for invertible square real matrices, in singular
  value decomposition coordinates, is in lean4-mlir (https://github.com/brettkoonce/lean4-mlir,
  `LeanMlir/Proofs/Foundation/Muon/SpectralForm.lean`, BSD-3 licensed).
-/

public section

noncomputable section

open LinearMap Module.End

namespace TauCeti

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-! ### The odd polynomial step -/

/-- The **odd polynomial step** `X ↦ ∑ⱼ cⱼ X (X† X)ʲ` with real coefficients `c₀, …, cₙ₋₁`.
It is `U (oddScalar c)(|X|)` with `U` the polar factor of `X`
(`TauCeti.oddStep_eq_polarFactor_comp_cfc`); the polar factor is kept when `oddScalar c` is
positive at the nonzero singular values of `X` (`TauCeti.polarFactor_oddStep_iterate`). -/
def oddStep {n : ℕ} (c : Fin n → ℝ) (X : E →ₗ[𝕜] F) : E →ₗ[𝕜] F :=
  ∑ j, (c j : 𝕜) • (X ∘ₗ (X.adjoint ∘ₗ X) ^ (j : ℕ))

/-- The defining formula of `oddStep`. -/
theorem oddStep_def {n : ℕ} (c : Fin n → ℝ) (X : E →ₗ[𝕜] F) :
    oddStep c X = ∑ j, (c j : 𝕜) • (X ∘ₗ (X.adjoint ∘ₗ X) ^ (j : ℕ)) :=
  (rfl)

/-- The odd polynomial step fixes the zero map. -/
@[simp]
theorem oddStep_zero {n : ℕ} (c : Fin n → ℝ) : oddStep c (0 : E →ₗ[𝕜] F) = 0 := by
  simp [oddStep_def]

/-- The odd polynomial step is an odd function of the map. -/
@[simp]
theorem oddStep_neg {n : ℕ} (c : Fin n → ℝ) (X : E →ₗ[𝕜] F) :
    oddStep c (-X) = -oddStep c X := by
  simp [oddStep_def, ← Finset.sum_neg_distrib]

/-- The odd polynomial step in the form `∑ⱼ cⱼ (X X†)ʲ X`, with the powers of the target Gram
operator `X X†` on the left. -/
theorem oddStep_eq_sum_pow_comp {n : ℕ} (c : Fin n → ℝ) (X : E →ₗ[𝕜] F) :
    oddStep c X = ∑ j, (c j : 𝕜) • (((X ∘ₗ X.adjoint) ^ (j : ℕ)) ∘ₗ X) := by
  have h (k : ℕ) : X ∘ₗ ((X.adjoint ∘ₗ X) ^ k) = ((X ∘ₗ X.adjoint) ^ k) ∘ₗ X := by
    induction k with
    | zero => simp [one_eq_id]
    | succ k ih => simp only [pow_succ', mul_eq_comp, comp_assoc, ih]
  simp only [oddStep_def, h]

/-- The three-term form `a X + b X X† X + c X (X† X) (X† X)` of an odd polynomial step with three
coefficients, such as the quintic Newton–Schulz step and Muon's step. -/
theorem oddStep_fin_three (c : Fin 3 → ℝ) (X : E →ₗ[𝕜] F) :
    oddStep c X = (c 0 : 𝕜) • X + (c 1 : 𝕜) • (X ∘ₗ X.adjoint ∘ₗ X) +
      (c 2 : 𝕜) • (X ∘ₗ (X.adjoint ∘ₗ X) ∘ₗ (X.adjoint ∘ₗ X)) := by
  simp [oddStep_def, Fin.sum_univ_three, pow_two, mul_eq_comp, one_eq_id, add_assoc]

/-! ### The spectral form of the odd polynomial step -/

/-- **The odd polynomial step on functions of the modulus.** If `f 0 = 0`, then one odd
polynomial step takes `U f(|X|)` to `U (p ∘ f)(|X|)`, where `U` is the polar factor of `X` and
`p = oddScalar c`. -/
theorem oddStep_polarFactor_comp_cfc {n : ℕ} (c : Fin n → ℝ) (X : E →ₗ[𝕜] F) {f : ℝ → ℝ}
    (hf : f 0 = 0) :
    oddStep c (X.polarFactor ∘ₗ X.isSymmetric_operatorAbs.cfc f) =
      X.polarFactor ∘ₗ X.isSymmetric_operatorAbs.cfc (oddScalar c ∘ f) := by
  have hterm (j : ℕ) : (X.polarFactor ∘ₗ X.isSymmetric_operatorAbs.cfc f) ∘ₗ
      ((X.polarFactor ∘ₗ X.isSymmetric_operatorAbs.cfc f).adjoint ∘ₗ
        (X.polarFactor ∘ₗ X.isSymmetric_operatorAbs.cfc f)) ^ j =
      X.polarFactor ∘ₗ X.isSymmetric_operatorAbs.cfc (f ^ (2 * j + 1)) := by
    -- `Y† Y = f²(|X|)`, so `Y (Y† Y)ʲ = U f(|X|) (f²)ʲ(|X|) = U f^(2j+1)(|X|)`.
    rw [X.adjoint_comp_self_polarFactor_comp_cfc hf, ← IsSymmetric.cfc_pow, comp_assoc,
      ← mul_eq_comp, ← IsSymmetric.cfc_mul, ← pow_mul, ← pow_succ']
  have hsum : ∑ j : Fin n, (c j : 𝕜) • X.isSymmetric_operatorAbs.cfc (f ^ (2 * (j : ℕ) + 1)) =
      X.isSymmetric_operatorAbs.cfc (oddScalar c ∘ f) := by
    refine (X.isSymmetric_operatorAbs.eq_cfc_iff _).mpr fun μ x hx ↦ ?_
    simp [IsSymmetric.cfc_apply_of_apply_eq_smul _ _ hx, oddScalar_def, smul_smul,
      Finset.sum_smul]
  simp only [oddStep_def, hterm, ← hsum]
  ext x
  simp [map_sum]

/-- **Spectral form of the odd polynomial step:** `oddStep c X = U p(|X|)`, where `U` is the
polar factor of `X` and `p = oddScalar c`. -/
theorem oddStep_eq_polarFactor_comp_cfc {n : ℕ} (c : Fin n → ℝ) (X : E →ₗ[𝕜] F) :
    oddStep c X = X.polarFactor ∘ₗ X.isSymmetric_operatorAbs.cfc (oddScalar c) := by
  simpa using oddStep_polarFactor_comp_cfc c X (f := id) rfl

/-- **Spectral form of the odd polynomial iteration:** `(oddStep c)^[k] X = U p^[k](|X|)`, where
`U` is the polar factor of `X` and `p = oddScalar c`. The iterates keep `U` as a left factor and
apply the scalar iterate `p^[k]` to the modulus. -/
theorem oddStep_iterate_eq_polarFactor_comp_cfc {n : ℕ} (c : Fin n → ℝ) (k : ℕ)
    (X : E →ₗ[𝕜] F) :
    (oddStep c)^[k] X = X.polarFactor ∘ₗ X.isSymmetric_operatorAbs.cfc (oddScalar c)^[k] := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih,
      oddStep_polarFactor_comp_cfc c X (Function.iterate_fixed (oddScalar_zero c) k),
      Function.iterate_succ']

/-- **Spectral form of the odd polynomial iteration**, with Mathlib's continuous functional
calculus of the modulus: `(oddStep c)^[k] X = U ∘L cfc p^[k] |X|` as bounded operators. -/
theorem toContinuousLinearMap_oddStep_iterate [CompleteSpace E] [Algebra ℝ (E →L[𝕜] E)]
    [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)] {n : ℕ} (c : Fin n → ℝ) (k : ℕ) (X : E →ₗ[𝕜] F) :
    LinearMap.toContinuousLinearMap ((oddStep c)^[k] X) =
      LinearMap.toContinuousLinearMap X.polarFactor ∘L
        cfc (oddScalar c)^[k] (LinearMap.toContinuousLinearMap X.operatorAbs) := by
  rw [oddStep_iterate_eq_polarFactor_comp_cfc,
    ← X.isSymmetric_operatorAbs.toContinuousLinearMap_cfc]
  ext
  simp

/-- The modulus of the `k`-th odd polynomial iterate is `|p^[k]|(|X|)`, for `p = oddScalar c`. -/
theorem operatorAbs_oddStep_iterate {n : ℕ} (c : Fin n → ℝ) (k : ℕ) (X : E →ₗ[𝕜] F) :
    ((oddStep c)^[k] X).operatorAbs =
      X.isSymmetric_operatorAbs.cfc (fun t ↦ |(oddScalar c)^[k] t|) := by
  rw [oddStep_iterate_eq_polarFactor_comp_cfc]
  exact X.operatorAbs_polarFactor_comp_cfc (Function.iterate_fixed (oddScalar_zero c) k)

/-- If the scalar iterate `p^[k]` is positive at every nonzero singular value of `X`, for
`p = oddScalar c`, then the `k`-th odd polynomial iterate of `X` has the same polar factor
as `X`. -/
theorem polarFactor_oddStep_iterate {n : ℕ} (c : Fin n → ℝ) (k : ℕ) (X : E →ₗ[𝕜] F)
    (h : ∀ i, X.singularValues i ≠ 0 → 0 < (oddScalar c)^[k] (X.singularValues i)) :
    ((oddStep c)^[k] X).polarFactor = X.polarFactor := by
  rw [oddStep_iterate_eq_polarFactor_comp_cfc]
  refine X.polarFactor_polarFactor_comp_cfc (Function.iterate_fixed (oddScalar_zero c) k)
    fun μ hμ hμ0 ↦ ?_
  obtain ⟨i, rfl⟩ := X.exists_singularValues_eq_of_hasEigenvalue_operatorAbs hμ
  exact h i hμ0

/-! ### Error and alignment identities -/

/-- The deviation of the `k`-th odd polynomial iterate from the polar factor is
`U (p^[k] - 1)(|X|)`, for `p = oddScalar c`. -/
theorem oddStep_iterate_sub_polarFactor {n : ℕ} (c : Fin n → ℝ) (k : ℕ) (X : E →ₗ[𝕜] F) :
    (oddStep c)^[k] X - X.polarFactor =
      X.polarFactor ∘ₗ X.isSymmetric_operatorAbs.cfc (fun t ↦ (oddScalar c)^[k] t - 1) := by
  have h : X.isSymmetric_operatorAbs.cfc (fun t ↦ (oddScalar c)^[k] t - 1) =
      X.isSymmetric_operatorAbs.cfc (oddScalar c)^[k] - 1 := by
    refine ((X.isSymmetric_operatorAbs.eq_cfc_iff _).mpr fun μ x hx ↦ ?_).symm
    simp [IsSymmetric.cfc_apply_of_apply_eq_smul _ _ hx, sub_smul]
  rw [oddStep_iterate_eq_polarFactor_comp_cfc, h, comp_sub, one_eq_id, comp_id]

/-- **Operator-norm error of the odd polynomial iteration.** The distance of the `k`-th iterate
from the polar factor `U` of `X` is the largest value of `|p^[k](σᵢ) - 1|` over the nonzero
singular values `σ₀, …, σ_{r-1}` of `X`, for `p = oddScalar c`. -/
theorem opNorm_oddStep_iterate_sub_polarFactor {n : ℕ} (c : Fin n → ℝ) (k : ℕ)
    (X : E →ₗ[𝕜] F) :
    UnitarilyInvariantSeminorm.opNorm 𝕜 E F ((oddStep c)^[k] X - X.polarFactor) =
      ⨆ i : Fin (Module.finrank 𝕜 (range X)), |(oddScalar c)^[k] (X.singularValues i) - 1| := by
  rw [oddStep_iterate_sub_polarFactor, opNorm_polarFactor_comp_cfc]

/-- **Frobenius error of the odd polynomial iteration.** The squared Frobenius distance of the
`k`-th iterate from the polar factor `U` of `X` is `∑ᵢ<r (p^[k](σᵢ) - 1)²`, the sum over the
nonzero singular values of `X`, for `p = oddScalar c`. -/
theorem sq_frobenius_oddStep_iterate_sub_polarFactor {n : ℕ} (c : Fin n → ℝ) (k : ℕ)
    (X : E →ₗ[𝕜] F) :
    UnitarilyInvariantSeminorm.frobenius 𝕜 E F ((oddStep c)^[k] X - X.polarFactor) ^ 2 =
      ∑ i ∈ Finset.range (Module.finrank 𝕜 (range X)),
        ((oddScalar c)^[k] (X.singularValues i) - 1) ^ 2 := by
  rw [oddStep_iterate_sub_polarFactor, sq_frobenius_polarFactor_comp_cfc]

/-- The operator norm of the `k`-th odd polynomial iterate is the largest value of
`|p^[k](σᵢ)|` over the nonzero singular values of `X`, for `p = oddScalar c`. -/
theorem opNorm_oddStep_iterate {n : ℕ} (c : Fin n → ℝ) (k : ℕ) (X : E →ₗ[𝕜] F) :
    UnitarilyInvariantSeminorm.opNorm 𝕜 E F ((oddStep c)^[k] X) =
      ⨆ i : Fin (Module.finrank 𝕜 (range X)), |(oddScalar c)^[k] (X.singularValues i)| := by
  rw [oddStep_iterate_eq_polarFactor_comp_cfc, opNorm_polarFactor_comp_cfc]

/-- **Alignment of the odd polynomial iteration.** The real trace pairing of the `k`-th iterate
with `X` is `⟪(oddStep c)^[k] X, X⟫ = ∑ᵢ<r σᵢ p^[k](σᵢ)`, the sum over the nonzero singular
values of `X`, for `p = oddScalar c`. -/
theorem traceInner_oddStep_iterate {n : ℕ} (c : Fin n → ℝ) (k : ℕ) (X : E →ₗ[𝕜] F) :
    traceInner ((oddStep c)^[k] X) X =
      ∑ i ∈ Finset.range (Module.finrank 𝕜 (range X)),
        X.singularValues i * (oddScalar c)^[k] (X.singularValues i) := by
  rw [oddStep_iterate_eq_polarFactor_comp_cfc, traceInner_polarFactor_comp_cfc]

/-! ### Convergence to the polar factor -/

open Filter Topology in
/-- **Convergence of the odd polynomial iteration.** If the scalar orbit `p^[k](σ)` converges to
`1` at every nonzero singular value `σ` of `X`, for `p = oddScalar c`, then the iterates
`(oddStep c)^[k] X` converge to the polar factor of `X`. -/
theorem tendsto_oddStep_iterate {n : ℕ} (c : Fin n → ℝ) (X : E →ₗ[𝕜] F)
    (h : ∀ i, X.singularValues i ≠ 0 →
      Tendsto (fun k ↦ (oddScalar c)^[k] (X.singularValues i)) atTop (𝓝 1)) :
    Tendsto (fun k ↦ toContinuousLinearMap ((oddStep c)^[k] X)) atTop
      (𝓝 (toContinuousLinearMap X.polarFactor)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  -- The operator-norm error is bounded by the sum of the scalar errors, which tends to `0`.
  have hsum : Tendsto (fun k ↦ ∑ i ∈ Finset.range (Module.finrank 𝕜 (range X)),
      |(oddScalar c)^[k] (X.singularValues i) - 1|) atTop (𝓝 0) := by
    have := tendsto_finsetSum (Finset.range (Module.finrank 𝕜 (range X))) fun i hi ↦
      ((h i ((X.singularValues_pos_iff_lt_finrank_range).2
        (Finset.mem_range.1 hi)).ne').sub_const 1).abs
    simpa using this
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hsum
  rw [← map_sub, ← UnitarilyInvariantSeminorm.opNorm_apply, oddStep_iterate_sub_polarFactor,
    opNorm_polarFactor_comp_cfc_le_iff _ _
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
  exact fun i hi ↦ Finset.single_le_sum (f := fun j ↦ |(oddScalar c)^[k] (X.singularValues j) - 1|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.2
      ((X.singularValues_pos_iff_lt_finrank_range).1 ((X.singularValues_pos_iff_ne_zero i).2 hi)))

open Filter Topology in
/-- **Convergence of the cubic Newton–Schulz iteration.** If every singular value of `X` is below
`√3`, the cubic Newton–Schulz iterates `(oddStep cubicCoeffs)^[k] X` converge to the polar
factor of `X`. -/
theorem tendsto_oddStep_cubicCoeffs_iterate (X : E →ₗ[𝕜] F)
    (h : ∀ i, X.singularValues i < √3) :
    Tendsto (fun k ↦ toContinuousLinearMap ((oddStep cubicCoeffs)^[k] X)) atTop
      (𝓝 (toContinuousLinearMap X.polarFactor)) :=
  tendsto_oddStep_iterate _ _ fun i hi ↦ tendsto_cubic_iterate
    ⟨(X.singularValues_pos_iff_ne_zero i).2 hi, h i⟩

open Filter Topology in
/-- **Convergence of the quintic Newton–Schulz iteration.** If every singular value of `X` is at
most `1`, the quintic Newton–Schulz iterates `(oddStep quinticCoeffs)^[k] X` converge to the
polar factor of `X`. -/
theorem tendsto_oddStep_quinticCoeffs_iterate (X : E →ₗ[𝕜] F)
    (h : ∀ i, X.singularValues i ≤ 1) :
    Tendsto (fun k ↦ toContinuousLinearMap ((oddStep quinticCoeffs)^[k] X)) atTop
      (𝓝 (toContinuousLinearMap X.polarFactor)) :=
  tendsto_oddStep_iterate _ _ fun i hi ↦ tendsto_quintic_iterate
    ⟨(X.singularValues_pos_iff_ne_zero i).2 hi, h i⟩

open Filter Topology in
/-- **Convergence of the cubic Newton–Schulz iteration from the Frobenius normalization.**
Started at `‖A‖_F⁻¹ A`, whose nonzero singular values lie in `(0, 1]`, the cubic Newton–Schulz
iterates converge to the polar factor of `A`. -/
theorem tendsto_oddStep_cubicCoeffs_iterate_frobenius_inv_smul (A : E →ₗ[𝕜] F) :
    Tendsto (fun k ↦ toContinuousLinearMap ((oddStep cubicCoeffs)^[k]
        ((((UnitarilyInvariantSeminorm.frobenius 𝕜 E F A)⁻¹ : ℝ) : 𝕜) • A))) atTop
      (𝓝 (toContinuousLinearMap A.polarFactor)) := by
  rw [← A.polarFactor_frobenius_inv_smul]
  exact tendsto_oddStep_cubicCoeffs_iterate _ fun i ↦
    (singularValues_frobenius_inv_smul_le_one A i).trans_lt
      (Real.lt_sqrt zero_le_one |>.2 (by norm_num))

open Filter Topology in
/-- **Convergence of the quintic Newton–Schulz iteration from the Frobenius normalization.**
Started at `‖A‖_F⁻¹ A`, whose nonzero singular values lie in `(0, 1]`, the quintic
Newton–Schulz iterates converge to the polar factor of `A`. -/
theorem tendsto_oddStep_quinticCoeffs_iterate_frobenius_inv_smul (A : E →ₗ[𝕜] F) :
    Tendsto (fun k ↦ toContinuousLinearMap ((oddStep quinticCoeffs)^[k]
        ((((UnitarilyInvariantSeminorm.frobenius 𝕜 E F A)⁻¹ : ℝ) : 𝕜) • A))) atTop
      (𝓝 (toContinuousLinearMap A.polarFactor)) := by
  rw [← A.polarFactor_frobenius_inv_smul]
  exact tendsto_oddStep_quinticCoeffs_iterate _ (singularValues_frobenius_inv_smul_le_one A)

/-! ### The Muon direction -/

/-- The **Muon direction** with `k` steps: `k` steps of Muon's quintic `oddStep muonCoeffs` from
the Frobenius normalization `‖A‖_F⁻¹ A` of `A`. It is `0` at `A = 0`. -/
def muonDirection (k : ℕ) (A : E →ₗ[𝕜] F) : E →ₗ[𝕜] F :=
  (oddStep muonCoeffs)^[k] ((((UnitarilyInvariantSeminorm.frobenius 𝕜 E F A)⁻¹ : ℝ) : 𝕜) • A)

/-- The defining formula of `muonDirection`. -/
theorem muonDirection_def (k : ℕ) (A : E →ₗ[𝕜] F) :
    muonDirection k A =
      (oddStep muonCoeffs)^[k]
        ((((UnitarilyInvariantSeminorm.frobenius 𝕜 E F A)⁻¹ : ℝ) : 𝕜) • A) :=
  (rfl)

/-- The Muon direction of the zero map is zero. -/
@[simp]
theorem muonDirection_zero (k : ℕ) : muonDirection k (0 : E →ₗ[𝕜] F) = 0 := by
  rw [muonDirection_def, smul_zero, Function.iterate_fixed (oddStep_zero muonCoeffs)]

/-- The Muon direction is invariant under positive rescaling of the map. -/
theorem muonDirection_ofReal_smul (k : ℕ) {t : ℝ} (ht : 0 < t) (A : E →ₗ[𝕜] F) :
    muonDirection k ((t : 𝕜) • A) = muonDirection k A := by
  simp only [muonDirection_def, map_smul_eq_mul, RCLike.norm_ofReal, abs_of_pos ht, smul_smul]
  congr 2
  push_cast
  rw [mul_inv, mul_right_comm, inv_mul_cancel₀ (by exact_mod_cast ht.ne'), one_mul]

end TauCeti
