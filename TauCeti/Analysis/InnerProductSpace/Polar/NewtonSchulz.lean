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
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Nuclear.Basic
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
is `|p^[k]|(|X|)`, its singular values are the values `|p^[k](σᵢ)|` sorted in decreasing order,
and when `p^[k]` is positive at every nonzero singular value of `X`, the iterate has the same
polar factor as `X`. The spectral form is stated both with the finite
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
Newton–Schulz iterations therefore converge to the polar factor of `A`, and so they do when
started at the operator-norm normalization `‖A‖⁻¹ A`. As directions for steepest descent under
the operator norm the iterates `D_k` from the Frobenius normalization are contractions with
`⟪A, D_k⟫ ≤ ‖A‖₁`, where `‖A‖₁` is the nuclear seminorm, and `⟪A, D_k⟫ → ‖A‖₁`, the value at
the polar factor. Muon's quintic does not converge to `1`, but it keeps `(0, 5/4]`, so every Muon
direction of `A` has the polar factor of `A` and operator norm at most `5/4`. If every nonzero
singular value of `A` is at least `‖A‖_F / 270`, five steps take the nonzero singular values of
`‖A‖_F⁻¹ A` into the band `[17/25, 5/4]`; so the five-step Muon direction is within `8/25` of the
polar factor in operator norm and captures at least `17/25` of the nuclear seminorm.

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
* `TauCeti.ker_oddStep_iterate`, `TauCeti.not_injective_oddStep_iterate`: the iterates keep the
  kernel when `p^[k]` does not vanish at the nonzero singular values, and lose injectivity when
  `p^[k]` vanishes at a singular value.
* `TauCeti.singularValues_oddStep_iterate`: the singular values of the `k`-th iterate are the
  values `|p^[k](σᵢ)|`, sorted in decreasing order.
* `TauCeti.opNorm_oddStep_iterate_sub_polarFactor`,
  `TauCeti.sq_frobenius_oddStep_iterate_sub_polarFactor`: the operator-norm and Frobenius
  errors of the iterates.
* `TauCeti.traceInner_oddStep_iterate`: the alignment `⟪(oddStep c)^[k] X, X⟫` of the iterates.
* `LinearMap.polarFactor_oddStep_cubicCoeffs_iterate`,
  `TauCeti.opNorm_oddStep_cubicCoeffs_iterate_le_one`: the cubic Newton–Schulz iterates keep the
  polar factor if every singular value is below `√3`, and are contractions after the first step
  if the operator norm is at most `2`.
* `LinearMap.ker_oddStep_cubicCoeffs_iterate`,
  `LinearMap.not_injective_oddStep_cubicCoeffs_iterate_of_singularValues_eq_sqrt_three`: the
  cubic Newton–Schulz iterates keep the kernel if every singular value is below `√3`. The bound
  is sharp, because a singular value `√3` makes every iterate after the first step lose
  injectivity.
* `TauCeti.tendsto_oddStep_iterate`: convergence of the iterates to the polar factor when the
  scalar orbits of the nonzero singular values converge to `1`.
* `LinearMap.tendsto_oddStep_cubicCoeffs_iterate`,
  `LinearMap.tendsto_oddStep_quinticCoeffs_iterate`: convergence of the cubic and quintic
  Newton–Schulz iterations from any start whose singular values are below `√3`, respectively at
  most `1`.
* `TauCeti.tendsto_oddStep_iterate_frobenius_inv_smul`,
  `LinearMap.tendsto_oddStep_cubicCoeffs_iterate_frobenius_inv_smul`,
  `LinearMap.tendsto_oddStep_quinticCoeffs_iterate_frobenius_inv_smul`: convergence of odd
  polynomial iterations, and of the cubic and quintic Newton–Schulz iterations, from the
  Frobenius normalization.
* `TauCeti.tendsto_oddStep_iterate_opNorm_inv_smul`,
  `LinearMap.tendsto_oddStep_cubicCoeffs_iterate_opNorm_inv_smul`,
  `LinearMap.tendsto_oddStep_quinticCoeffs_iterate_opNorm_inv_smul`: the same convergence from the
  operator-norm normalization `‖A‖⁻¹ A`.
* `TauCeti.tendsto_oddStep_iterate_ofReal_inv_smul`: both normalizations are instances of
  convergence from `r⁻¹ A` for any upper bound `r` of the singular values of `A`.
* `TauCeti.opNorm_oddStep_iterate_frobenius_inv_smul_le`,
  `TauCeti.traceInner_oddStep_iterate_frobenius_inv_smul_le_nuclear`: if `p` preserves `[0, b]`
  with `b ≥ 1`, the iterates `D` from the Frobenius normalization of `A` satisfy `‖D‖ ≤ b`; for
  `b = 1` also `⟪A, D⟫ ≤ ‖A‖₁`.
* `LinearMap.tendsto_traceInner_oddStep_cubicCoeffs_iterate_frobenius_inv_smul`,
  `TauCeti.tendsto_opNorm_oddStep_cubicCoeffs_iterate_frobenius_inv_smul` and their quintic
  versions: the cubic and quintic Newton–Schulz directions `D_k` satisfy `⟪A, D_k⟫ → ‖A‖₁` and,
  for `A ≠ 0`, `‖D_k‖ → 1`.
* `TauCeti.opNorm_muonDirection_le`, `TauCeti.polarFactor_muonDirection`: every Muon direction
  of `A` has operator norm at most `5/4` and the polar factor `U` of `A`.
* `TauCeti.opNorm_muonDirection_five_sub_polarFactor_le`,
  `TauCeti.mul_nuclear_le_traceInner_muonDirection_five`: if every nonzero singular value of `A`
  is at least `‖A‖_F / 270`, the five-step Muon direction `D` satisfies `‖D - U‖ ≤ 8/25` and
  `(17/25) ‖A‖₁ ≤ ⟪A, D⟫`.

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

/-- **The singular values of the odd polynomial iterates.** The singular values of the `k`-th
iterate of `X` are the values `|p^[k](σⱼ)|` for `j < dim E`, sorted in decreasing order by
`Tuple.sortDesc`, for `p = oddScalar c`. Since `p` is odd, the indices `j ≥ rank X`, where
`σⱼ = 0`, contribute zeros. -/
theorem singularValues_oddStep_iterate {n : ℕ} (c : Fin n → ℝ) (k : ℕ) (X : E →ₗ[𝕜] F)
    (i : Fin (Module.finrank 𝕜 E)) :
    ((oddStep c)^[k] X).singularValues i =
      |(oddScalar c)^[k] (X.singularValues (Tuple.sortDesc
        (fun j : Fin (Module.finrank 𝕜 E) ↦ |(oddScalar c)^[k] (X.singularValues j)|) i))| := by
  rw [oddStep_iterate_eq_polarFactor_comp_cfc]
  exact X.singularValues_polarFactor_comp_cfc _ (Function.iterate_fixed (oddScalar_zero c) k) i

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

/-- If the scalar iterate `p^[k]` does not vanish at any nonzero singular value of `X`, for
`p = oddScalar c`, then the `k`-th odd polynomial iterate of `X` has the same kernel as `X`. -/
theorem ker_oddStep_iterate {n : ℕ} (c : Fin n → ℝ) (k : ℕ) (X : E →ₗ[𝕜] F)
    (h : ∀ i, X.singularValues i ≠ 0 → (oddScalar c)^[k] (X.singularValues i) ≠ 0) :
    ker ((oddStep c)^[k] X) = ker X := by
  rw [oddStep_iterate_eq_polarFactor_comp_cfc]
  refine X.ker_polarFactor_comp_cfc fun μ hμ hμ0 ↦ ?_
  obtain ⟨i, rfl⟩ := X.exists_singularValues_eq_of_hasEigenvalue_operatorAbs hμ
  exact h i hμ0

/-- If the scalar iterate `p^[k]` vanishes at a singular value `σᵢ` of `X` with `i < dim E`, for
`p = oddScalar c`, then the `k`-th odd polynomial iterate of `X` is not injective: it kills the
right singular vector `vᵢ`. -/
theorem not_injective_oddStep_iterate {n : ℕ} (c : Fin n → ℝ) (k : ℕ) (X : E →ₗ[𝕜] F)
    {i : Fin (Module.finrank 𝕜 E)} (h : (oddScalar c)^[k] (X.singularValues i) = 0) :
    ¬ Function.Injective ((oddStep c)^[k] X) := fun hinj ↦
  X.rightSingularBasis.orthonormal.ne_zero i <| hinj <| by
    rw [map_zero, oddStep_iterate_eq_polarFactor_comp_cfc,
      polarFactor_comp_cfc_rightSingularBasis, h, RCLike.ofReal_zero, zero_smul]

/-! ### Error and alignment identities -/

/-- The deviation of the `k`-th odd polynomial iterate from the polar factor is
`U (p^[k] - 1)(|X|)`, for `p = oddScalar c`. -/
theorem oddStep_iterate_sub_polarFactor {n : ℕ} (c : Fin n → ℝ) (k : ℕ) (X : E →ₗ[𝕜] F) :
    (oddStep c)^[k] X - X.polarFactor =
      X.polarFactor ∘ₗ X.isSymmetric_operatorAbs.cfc (fun t ↦ (oddScalar c)^[k] t - 1) := by
  rw [oddStep_iterate_eq_polarFactor_comp_cfc, polarFactor_comp_cfc_sub_polarFactor]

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

/-! ### Iterates of the cubic Newton–Schulz step -/

/-- **The cubic Newton–Schulz iterates keep the polar factor.** If every singular value of `X`
is below `√3`, every iterate `(oddStep cubicCoeffs)^[k] X` has the same polar factor as `X`. -/
theorem _root_.LinearMap.polarFactor_oddStep_cubicCoeffs_iterate (X : E →ₗ[𝕜] F)
    (h : ∀ i, X.singularValues i < √3) (k : ℕ) :
    ((oddStep cubicCoeffs)^[k] X).polarFactor = X.polarFactor :=
  polarFactor_oddStep_iterate _ _ _ fun i hi ↦
    cubic_iterate_pos ⟨(X.singularValues_pos_iff_ne_zero i).2 hi, h i⟩ k

/-- If every singular value of `X` is below `√3`, every cubic Newton–Schulz iterate
`(oddStep cubicCoeffs)^[k] X` has the same kernel as `X`. -/
theorem _root_.LinearMap.ker_oddStep_cubicCoeffs_iterate (X : E →ₗ[𝕜] F)
    (h : ∀ i, X.singularValues i < √3) (k : ℕ) :
    ker ((oddStep cubicCoeffs)^[k] X) = ker X :=
  ker_oddStep_iterate _ k X fun i hi ↦
    (cubic_iterate_pos ⟨(X.singularValues_pos_iff_ne_zero i).2 hi, h i⟩ k).ne'

/-- If `X` has the singular value `√3`, no cubic Newton–Schulz iterate `(oddStep cubicCoeffs)^[k] X`
with `k ≥ 1` is injective: it kills the corresponding right singular vectors, because the cubic
map sends `√3` to its fixed point `0`. So the bound `√3` of
`LinearMap.ker_oddStep_cubicCoeffs_iterate` is sharp. -/
theorem _root_.LinearMap.not_injective_oddStep_cubicCoeffs_iterate_of_singularValues_eq_sqrt_three
    (X : E →ₗ[𝕜] F) {i : ℕ} (hi : X.singularValues i = √3) {k : ℕ} (hk : k ≠ 0) :
    ¬ Function.Injective ((oddStep cubicCoeffs)^[k] X) := by
  have hlt : i < Module.finrank 𝕜 E := by
    by_contra h
    rw [X.singularValues_of_finrank_le (not_lt.1 h)] at hi
    exact (Real.sqrt_pos.2 three_pos).ne hi
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  exact not_injective_oddStep_iterate cubicCoeffs _ X (i := ⟨i, hlt⟩)
    (hi ▸ cubic_iterate_succ_sqrt_three j)

/-- **The cubic Newton–Schulz iterates are contractions.** If `X` has operator norm at most `2`,
then for `k ≥ 1` the iterate `(oddStep cubicCoeffs)^[k] X` has operator norm at most `1`. -/
theorem opNorm_oddStep_cubicCoeffs_iterate_le_one {X : E →ₗ[𝕜] F}
    (hX : UnitarilyInvariantSeminorm.opNorm 𝕜 E F X ≤ 2) {k : ℕ} (hk : k ≠ 0) :
    UnitarilyInvariantSeminorm.opNorm 𝕜 E F ((oddStep cubicCoeffs)^[k] X) ≤ 1 := by
  rw [opNorm_oddStep_iterate]
  exact Real.iSup_le (fun i ↦ abs_cubic_iterate_le_one
    ⟨by linarith [X.singularValues_nonneg i], (X.singularValues_le_opNorm i).trans hX⟩ hk)
    zero_le_one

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
      ((h i (X.singularValues_ne_zero_iff_lt_finrank_range.2
        (Finset.mem_range.1 hi))).sub_const 1).abs
    simpa using this
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hsum
  rw [← map_sub, ← UnitarilyInvariantSeminorm.opNorm_apply, oddStep_iterate_sub_polarFactor,
    opNorm_polarFactor_comp_cfc_le_iff _ _
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
  exact fun i hi ↦ Finset.single_le_sum (f := fun j ↦ |(oddScalar c)^[k] (X.singularValues j) - 1|)
    (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_range.2 (X.singularValues_ne_zero_iff_lt_finrank_range.1 hi))

open Filter Topology in
/-- **Convergence of the cubic Newton–Schulz iteration.** If every singular value of `X` is below
`√3`, the cubic Newton–Schulz iterates `(oddStep cubicCoeffs)^[k] X` converge to the polar
factor of `X`. -/
theorem _root_.LinearMap.tendsto_oddStep_cubicCoeffs_iterate (X : E →ₗ[𝕜] F)
    (h : ∀ i, X.singularValues i < √3) :
    Tendsto (fun k ↦ toContinuousLinearMap ((oddStep cubicCoeffs)^[k] X)) atTop
      (𝓝 (toContinuousLinearMap X.polarFactor)) :=
  tendsto_oddStep_iterate _ _ fun i hi ↦ tendsto_cubic_iterate
    ⟨(X.singularValues_pos_iff_ne_zero i).2 hi, h i⟩

open Filter Topology in
/-- **Convergence of the quintic Newton–Schulz iteration.** If every singular value of `X` is at
most `1`, the quintic Newton–Schulz iterates `(oddStep quinticCoeffs)^[k] X` converge to the
polar factor of `X`. -/
theorem _root_.LinearMap.tendsto_oddStep_quinticCoeffs_iterate (X : E →ₗ[𝕜] F)
    (h : ∀ i, X.singularValues i ≤ 1) :
    Tendsto (fun k ↦ toContinuousLinearMap ((oddStep quinticCoeffs)^[k] X)) atTop
      (𝓝 (toContinuousLinearMap X.polarFactor)) :=
  tendsto_oddStep_iterate _ _ fun i hi ↦ tendsto_quintic_iterate
    ⟨(X.singularValues_pos_iff_ne_zero i).2 hi, h i⟩

open Filter Topology in
/-- **Convergence of an odd polynomial iteration from a normalization `r⁻¹ A`.** If every scalar
orbit of `p = oddScalar c` starting in `(0, 1]` converges to `1` and every singular value of `A`
is at most `r`, then the iterates started at `r⁻¹ A`, whose nonzero singular values lie in
`(0, 1]`, converge to the polar factor of `A`. -/
theorem tendsto_oddStep_iterate_ofReal_inv_smul {n : ℕ} {c : Fin n → ℝ}
    (hc : ∀ s ∈ Set.Ioc 0 1, Tendsto (fun k ↦ (oddScalar c)^[k] s) atTop (𝓝 1)) {r : ℝ}
    {A : E →ₗ[𝕜] F} (hr : ∀ i, A.singularValues i ≤ r) :
    Tendsto (fun k ↦ toContinuousLinearMap ((oddStep c)^[k] (((r⁻¹ : ℝ) : 𝕜) • A))) atTop
      (𝓝 (toContinuousLinearMap A.polarFactor)) := by
  rw [← polarFactor_ofReal_inv_smul hr]
  exact tendsto_oddStep_iterate _ _ fun i hi ↦
    hc _ ⟨(singularValues_pos_iff_ne_zero _ i).2 hi, singularValues_ofReal_inv_smul_le_one hr i⟩

open Filter Topology in
/-- **Convergence of an odd polynomial iteration from the Frobenius normalization.** If every
scalar orbit of `p = oddScalar c` starting in `(0, 1]` converges to `1`, then the iterates
started at `‖A‖_F⁻¹ A`, whose nonzero singular values lie in `(0, 1]`, converge to the polar
factor of `A`. -/
theorem tendsto_oddStep_iterate_frobenius_inv_smul {n : ℕ} {c : Fin n → ℝ}
    (hc : ∀ s ∈ Set.Ioc 0 1, Tendsto (fun k ↦ (oddScalar c)^[k] s) atTop (𝓝 1))
    (A : E →ₗ[𝕜] F) :
    Tendsto (fun k ↦ toContinuousLinearMap ((oddStep c)^[k]
        ((((UnitarilyInvariantSeminorm.frobenius 𝕜 E F A)⁻¹ : ℝ) : 𝕜) • A))) atTop
      (𝓝 (toContinuousLinearMap A.polarFactor)) :=
  tendsto_oddStep_iterate_ofReal_inv_smul hc A.singularValues_le_frobenius

open Filter Topology in
/-- **Convergence of the cubic Newton–Schulz iteration from the Frobenius normalization.**
Started at `‖A‖_F⁻¹ A`, whose nonzero singular values lie in `(0, 1]`, the cubic Newton–Schulz
iterates converge to the polar factor of `A`. -/
theorem _root_.LinearMap.tendsto_oddStep_cubicCoeffs_iterate_frobenius_inv_smul
    (A : E →ₗ[𝕜] F) :
    Tendsto (fun k ↦ toContinuousLinearMap ((oddStep cubicCoeffs)^[k]
        ((((UnitarilyInvariantSeminorm.frobenius 𝕜 E F A)⁻¹ : ℝ) : 𝕜) • A))) atTop
      (𝓝 (toContinuousLinearMap A.polarFactor)) :=
  tendsto_oddStep_iterate_frobenius_inv_smul (fun _ ↦ tendsto_cubic_iterate_of_mem_Ioc) A

open Filter Topology in
/-- **Convergence of the quintic Newton–Schulz iteration from the Frobenius normalization.**
Started at `‖A‖_F⁻¹ A`, whose nonzero singular values lie in `(0, 1]`, the quintic
Newton–Schulz iterates converge to the polar factor of `A`. -/
theorem _root_.LinearMap.tendsto_oddStep_quinticCoeffs_iterate_frobenius_inv_smul
    (A : E →ₗ[𝕜] F) :
    Tendsto (fun k ↦ toContinuousLinearMap ((oddStep quinticCoeffs)^[k]
        ((((UnitarilyInvariantSeminorm.frobenius 𝕜 E F A)⁻¹ : ℝ) : 𝕜) • A))) atTop
      (𝓝 (toContinuousLinearMap A.polarFactor)) :=
  tendsto_oddStep_iterate_frobenius_inv_smul (fun _ ↦ tendsto_quintic_iterate) A

open Filter Topology in
/-- **Convergence of an odd polynomial iteration from the operator-norm normalization.** If every
scalar orbit of `p = oddScalar c` starting in `(0, 1]` converges to `1`, then the iterates
started at `‖A‖⁻¹ A`, whose nonzero singular values lie in `(0, 1]`, converge to the polar
factor of `A`. -/
theorem tendsto_oddStep_iterate_opNorm_inv_smul {n : ℕ} {c : Fin n → ℝ}
    (hc : ∀ s ∈ Set.Ioc 0 1, Tendsto (fun k ↦ (oddScalar c)^[k] s) atTop (𝓝 1))
    (A : E →ₗ[𝕜] F) :
    Tendsto (fun k ↦ toContinuousLinearMap ((oddStep c)^[k]
        ((((UnitarilyInvariantSeminorm.opNorm 𝕜 E F A)⁻¹ : ℝ) : 𝕜) • A))) atTop
      (𝓝 (toContinuousLinearMap A.polarFactor)) :=
  tendsto_oddStep_iterate_ofReal_inv_smul hc A.singularValues_le_opNorm

open Filter Topology in
/-- **Convergence of the cubic Newton–Schulz iteration from the operator-norm normalization.**
Started at `‖A‖⁻¹ A`, whose nonzero singular values lie in `(0, 1]`, the cubic Newton–Schulz
iterates converge to the polar factor of `A`. -/
theorem _root_.LinearMap.tendsto_oddStep_cubicCoeffs_iterate_opNorm_inv_smul (A : E →ₗ[𝕜] F) :
    Tendsto (fun k ↦ toContinuousLinearMap ((oddStep cubicCoeffs)^[k]
        ((((UnitarilyInvariantSeminorm.opNorm 𝕜 E F A)⁻¹ : ℝ) : 𝕜) • A))) atTop
      (𝓝 (toContinuousLinearMap A.polarFactor)) :=
  tendsto_oddStep_iterate_opNorm_inv_smul (fun _ ↦ tendsto_cubic_iterate_of_mem_Ioc) A

open Filter Topology in
/-- **Convergence of the quintic Newton–Schulz iteration from the operator-norm normalization.**
Started at `‖A‖⁻¹ A`, whose nonzero singular values lie in `(0, 1]`, the quintic Newton–Schulz
iterates converge to the polar factor of `A`. -/
theorem _root_.LinearMap.tendsto_oddStep_quinticCoeffs_iterate_opNorm_inv_smul (A : E →ₗ[𝕜] F) :
    Tendsto (fun k ↦ toContinuousLinearMap ((oddStep quinticCoeffs)^[k]
        ((((UnitarilyInvariantSeminorm.opNorm 𝕜 E F A)⁻¹ : ℝ) : 𝕜) • A))) atTop
      (𝓝 (toContinuousLinearMap A.polarFactor)) :=
  tendsto_oddStep_iterate_opNorm_inv_smul (fun _ ↦ tendsto_quintic_iterate) A

/-! ### Newton–Schulz directions from the Frobenius normalization -/

/-- If `p = oddScalar c` maps `[0, b]` into itself for some `b ≥ 1`, then every iterate started at
the Frobenius normalization `‖A‖_F⁻¹ A` has operator norm at most `b`. For `b = 1` this applies to
the cubic and quintic Newton–Schulz maps (`TauCeti.mapsTo_oddScalar_cubicCoeffs_Icc`,
`TauCeti.mapsTo_oddScalar_quinticCoeffs_Icc`), whose iterates are contractions, and for
`b = 5/4` to Muon's quintic (`TauCeti.mapsTo_oddScalar_muonCoeffs_Icc_zero`). -/
theorem opNorm_oddStep_iterate_frobenius_inv_smul_le {n : ℕ} {c : Fin n → ℝ} {b : ℝ} (hb : 1 ≤ b)
    (hc : Set.MapsTo (oddScalar c) (Set.Icc 0 b) (Set.Icc 0 b)) (k : ℕ) (A : E →ₗ[𝕜] F) :
    UnitarilyInvariantSeminorm.opNorm 𝕜 E F ((oddStep c)^[k]
      ((((UnitarilyInvariantSeminorm.frobenius 𝕜 E F A)⁻¹ : ℝ) : 𝕜) • A)) ≤ b := by
  rw [oddStep_iterate_eq_polarFactor_comp_cfc,
    opNorm_polarFactor_comp_cfc_le_iff _ _ (zero_le_one.trans hb)]
  intro i _
  have h := hc.iterate k
    ⟨singularValues_nonneg _ i, (singularValues_frobenius_inv_smul_le_one A i).trans hb⟩
  exact abs_le.2 ⟨by linarith [h.1], h.2⟩

/-- If `p = oddScalar c` maps `[0, 1]` into itself, then every iterate `D` started at the
Frobenius normalization `‖A‖_F⁻¹ A` satisfies `⟪A, D⟫ ≤ ‖A‖₁`: it captures at most the nuclear
seminorm of `A`, which the polar factor attains. -/
theorem traceInner_oddStep_iterate_frobenius_inv_smul_le_nuclear {n : ℕ} {c : Fin n → ℝ}
    (hc : Set.MapsTo (oddScalar c) (Set.Icc 0 1) (Set.Icc 0 1)) (k : ℕ) (A : E →ₗ[𝕜] F) :
    traceInner A ((oddStep c)^[k]
      ((((UnitarilyInvariantSeminorm.frobenius 𝕜 E F A)⁻¹ : ℝ) : 𝕜) • A)) ≤
      UnitarilyInvariantSeminorm.nuclear 𝕜 E F A := by
  rw [traceInner_comm]
  refine (le_abs_self _).trans ((abs_traceInner_le_opNorm_mul_nuclear _ _).trans ?_)
  exact mul_le_of_le_one_left (apply_nonneg _ _)
    (opNorm_oddStep_iterate_frobenius_inv_smul_le le_rfl hc k A)

open Filter Topology in
/-- If every scalar orbit of `p = oddScalar c` starting in `(0, 1]` converges to `1`, then the
iterates `D_k` started at the Frobenius normalization `‖A‖_F⁻¹ A` asymptotically capture the
whole nuclear seminorm: `⟪A, D_k⟫ → ‖A‖₁`. -/
theorem tendsto_traceInner_oddStep_iterate_frobenius_inv_smul {n : ℕ} {c : Fin n → ℝ}
    (hc : ∀ s ∈ Set.Ioc 0 1, Tendsto (fun k ↦ (oddScalar c)^[k] s) atTop (𝓝 1))
    (A : E →ₗ[𝕜] F) :
    Tendsto (fun k ↦ traceInner A ((oddStep c)^[k]
        ((((UnitarilyInvariantSeminorm.frobenius 𝕜 E F A)⁻¹ : ℝ) : 𝕜) • A))) atTop
      (𝓝 (UnitarilyInvariantSeminorm.nuclear 𝕜 E F A)) := by
  -- `|⟪A, D⟫ - ‖A‖₁| = |⟪D - U, A⟫| ≤ ‖D - U‖ ‖A‖₁` by trace duality.
  have hbound (D : E →ₗ[𝕜] F) :
      ‖traceInner A D - UnitarilyInvariantSeminorm.nuclear 𝕜 E F A‖ ≤
        ‖toContinuousLinearMap D - toContinuousLinearMap A.polarFactor‖ *
          UnitarilyInvariantSeminorm.nuclear 𝕜 E F A := by
    calc ‖traceInner A D - UnitarilyInvariantSeminorm.nuclear 𝕜 E F A‖
        = |traceInner (D - A.polarFactor) A| := by
          rw [← A.traceInner_polarFactor, ← traceInner_sub_right, traceInner_comm,
            Real.norm_eq_abs]
      _ ≤ _ := abs_traceInner_le_opNorm_mul_nuclear _ A
      _ = _ := by rw [UnitarilyInvariantSeminorm.opNorm_apply, map_sub]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun _ ↦ hbound _) ?_
  simpa only [zero_mul] using (tendsto_iff_norm_sub_tendsto_zero.1
    (tendsto_oddStep_iterate_frobenius_inv_smul hc A)).mul_const
      (UnitarilyInvariantSeminorm.nuclear 𝕜 E F A)

open Filter Topology in
/-- If every scalar orbit of `p = oddScalar c` starting in `(0, 1]` converges to `1`, then the
operator norms of the iterates started at the Frobenius normalization `‖A‖_F⁻¹ A` of a nonzero
map `A` converge to `1`, the operator norm of its polar factor. -/
theorem tendsto_opNorm_oddStep_iterate_frobenius_inv_smul {n : ℕ} {c : Fin n → ℝ}
    (hc : ∀ s ∈ Set.Ioc 0 1, Tendsto (fun k ↦ (oddScalar c)^[k] s) atTop (𝓝 1))
    {A : E →ₗ[𝕜] F} (hA : A ≠ 0) :
    Tendsto (fun k ↦ UnitarilyInvariantSeminorm.opNorm 𝕜 E F ((oddStep c)^[k]
        ((((UnitarilyInvariantSeminorm.frobenius 𝕜 E F A)⁻¹ : ℝ) : 𝕜) • A))) atTop (𝓝 1) := by
  rw [← opNorm_polarFactor_of_ne_zero hA]
  simpa only [UnitarilyInvariantSeminorm.opNorm_apply] using
    (tendsto_oddStep_iterate_frobenius_inv_smul hc A).norm

open Filter Topology in
/-- The cubic Newton–Schulz directions `D_k`, started at `‖A‖_F⁻¹ A`, satisfy
`⟪A, D_k⟫ → ‖A‖₁`. -/
theorem _root_.LinearMap.tendsto_traceInner_oddStep_cubicCoeffs_iterate_frobenius_inv_smul
    (A : E →ₗ[𝕜] F) :
    Tendsto (fun k ↦ traceInner A ((oddStep cubicCoeffs)^[k]
        ((((UnitarilyInvariantSeminorm.frobenius 𝕜 E F A)⁻¹ : ℝ) : 𝕜) • A))) atTop
      (𝓝 (UnitarilyInvariantSeminorm.nuclear 𝕜 E F A)) :=
  tendsto_traceInner_oddStep_iterate_frobenius_inv_smul (fun _ ↦ tendsto_cubic_iterate_of_mem_Ioc) A

open Filter Topology in
/-- The quintic Newton–Schulz directions `D_k`, started at `‖A‖_F⁻¹ A`, satisfy
`⟪A, D_k⟫ → ‖A‖₁`. -/
theorem _root_.LinearMap.tendsto_traceInner_oddStep_quinticCoeffs_iterate_frobenius_inv_smul
    (A : E →ₗ[𝕜] F) :
    Tendsto (fun k ↦ traceInner A ((oddStep quinticCoeffs)^[k]
        ((((UnitarilyInvariantSeminorm.frobenius 𝕜 E F A)⁻¹ : ℝ) : 𝕜) • A))) atTop
      (𝓝 (UnitarilyInvariantSeminorm.nuclear 𝕜 E F A)) :=
  tendsto_traceInner_oddStep_iterate_frobenius_inv_smul (fun _ ↦ tendsto_quintic_iterate) A

open Filter Topology in
/-- The operator norms of the cubic Newton–Schulz directions, started at `‖A‖_F⁻¹ A` for a
nonzero map `A`, converge to `1`. -/
theorem tendsto_opNorm_oddStep_cubicCoeffs_iterate_frobenius_inv_smul {A : E →ₗ[𝕜] F}
    (hA : A ≠ 0) :
    Tendsto (fun k ↦ UnitarilyInvariantSeminorm.opNorm 𝕜 E F ((oddStep cubicCoeffs)^[k]
        ((((UnitarilyInvariantSeminorm.frobenius 𝕜 E F A)⁻¹ : ℝ) : 𝕜) • A))) atTop (𝓝 1) :=
  tendsto_opNorm_oddStep_iterate_frobenius_inv_smul (fun _ ↦ tendsto_cubic_iterate_of_mem_Ioc) hA

open Filter Topology in
/-- The operator norms of the quintic Newton–Schulz directions, started at `‖A‖_F⁻¹ A` for a
nonzero map `A`, converge to `1`. -/
theorem tendsto_opNorm_oddStep_quinticCoeffs_iterate_frobenius_inv_smul {A : E →ₗ[𝕜] F}
    (hA : A ≠ 0) :
    Tendsto (fun k ↦ UnitarilyInvariantSeminorm.opNorm 𝕜 E F ((oddStep quinticCoeffs)^[k]
        ((((UnitarilyInvariantSeminorm.frobenius 𝕜 E F A)⁻¹ : ℝ) : 𝕜) • A))) atTop (𝓝 1) :=
  tendsto_opNorm_oddStep_iterate_frobenius_inv_smul (fun _ ↦ tendsto_quintic_iterate) hA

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

/-- Every Muon direction has operator norm at most `5/4`: Muon's quintic keeps `[0, 5/4]`. -/
theorem opNorm_muonDirection_le (k : ℕ) (A : E →ₗ[𝕜] F) :
    UnitarilyInvariantSeminorm.opNorm 𝕜 E F (muonDirection k A) ≤ 5 / 4 :=
  opNorm_oddStep_iterate_frobenius_inv_smul_le (by norm_num)
    mapsTo_oddScalar_muonCoeffs_Icc_zero k A

/-- Every Muon direction of `A` has the polar factor of `A`: Muon's quintic keeps `(0, 5/4]`, so
its iterates stay positive at the nonzero singular values of `‖A‖_F⁻¹ A`. -/
@[simp]
theorem polarFactor_muonDirection (k : ℕ) (A : E →ₗ[𝕜] F) :
    (muonDirection k A).polarFactor = A.polarFactor := by
  rw [muonDirection_def, polarFactor_oddStep_iterate _ _ _ fun i hi ↦
      (mapsTo_oddScalar_muonCoeffs_Ioc.iterate k ⟨(singularValues_pos_iff_ne_zero _ i).2 hi,
        (singularValues_frobenius_inv_smul_le_one A i).trans (by norm_num)⟩).1,
    A.polarFactor_frobenius_inv_smul]

/-! ### The five-step Muon direction -/

/-- If every nonzero singular value of `A` is at least `‖A‖_F / 270`, then five steps of Muon's
quintic take every nonzero singular value of `‖A‖_F⁻¹ A` into the Muon band `[17/25, 5/4]`. -/
private theorem muon_iterate_five_singularValues_frobenius_inv_smul_mem_Icc {A : E →ₗ[𝕜] F}
    (hA : ∀ i, A.singularValues i ≠ 0 →
      UnitarilyInvariantSeminorm.frobenius 𝕜 E F A / 270 ≤ A.singularValues i)
    {i : ℕ} (hi : ((((UnitarilyInvariantSeminorm.frobenius 𝕜 E F A)⁻¹ : ℝ) : 𝕜) •
      A).singularValues i ≠ 0) :
    (oddScalar muonCoeffs)^[5] (((((UnitarilyInvariantSeminorm.frobenius 𝕜 E F A)⁻¹ : ℝ) : 𝕜) •
      A).singularValues i) ∈ Set.Icc (17 / 25) (5 / 4) := by
  refine muon_iterate_five_mem_Icc ⟨?_, (singularValues_frobenius_inv_smul_le_one A i).trans
    (by norm_num)⟩
  rw [singularValues_frobenius_inv_smul] at hi ⊢
  obtain ⟨hσ, hF⟩ := div_ne_zero_iff.1 hi
  rw [le_div_iff₀ ((apply_nonneg _ A).lt_of_ne' hF)]
  linarith [hA i hσ]

/-- If every nonzero singular value of `A` is at least `‖A‖_F / 270`, the five-step Muon direction
is within `8/25` of the polar factor of `A` in operator norm. -/
theorem opNorm_muonDirection_five_sub_polarFactor_le {A : E →ₗ[𝕜] F}
    (hA : ∀ i, A.singularValues i ≠ 0 →
      UnitarilyInvariantSeminorm.frobenius 𝕜 E F A / 270 ≤ A.singularValues i) :
    UnitarilyInvariantSeminorm.opNorm 𝕜 E F (muonDirection 5 A - A.polarFactor) ≤ 8 / 25 := by
  rw [muonDirection_def, ← A.polarFactor_frobenius_inv_smul, oddStep_iterate_sub_polarFactor,
    opNorm_polarFactor_comp_cfc_le_iff _ _ (by norm_num)]
  intro i hi
  have h := muon_iterate_five_singularValues_frobenius_inv_smul_mem_Icc hA hi
  exact abs_le.2 ⟨by linarith [h.1], by linarith [h.2]⟩

/-- If every nonzero singular value of `A` is at least `‖A‖_F / 270`, the five-step Muon direction
`D` captures at least `17/25` of the nuclear seminorm: `(17/25) ‖A‖₁ ≤ ⟪A, D⟫`. -/
theorem mul_nuclear_le_traceInner_muonDirection_five {A : E →ₗ[𝕜] F}
    (hA : ∀ i, A.singularValues i ≠ 0 →
      UnitarilyInvariantSeminorm.frobenius 𝕜 E F A / 270 ≤ A.singularValues i) :
    17 / 25 * UnitarilyInvariantSeminorm.nuclear 𝕜 E F A ≤ traceInner A (muonDirection 5 A) := by
  rcases eq_or_ne A 0 with rfl | hA₀
  · simp
  set r := UnitarilyInvariantSeminorm.frobenius 𝕜 E F A
  set X := ((r⁻¹ : ℝ) : 𝕜) • A
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 (A.singularValues_eq_zero_iff.not.2 hA₀)
  have hr : 0 < r :=
    ((A.singularValues_nonneg i).lt_of_ne' hi).trans_le (A.singularValues_le_frobenius i)
  -- The alignment bound for `X = r⁻¹ A`, which scales by `r⁻¹` on both sides.
  have key := X.mul_nuclear_le_traceInner_polarFactor_comp_cfc ((oddScalar muonCoeffs)^[5])
    fun i hi ↦ (muon_iterate_five_singularValues_frobenius_inv_smul_mem_Icc hA hi).1
  rw [← oddStep_iterate_eq_polarFactor_comp_cfc, ← muonDirection_def] at key
  simp only [X, map_smul_eq_mul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hr),
    traceInner_comm (muonDirection 5 A), traceInner_smul_left] at key
  exact le_of_mul_le_mul_left (by linarith) (inv_pos.2 hr)

end TauCeti
