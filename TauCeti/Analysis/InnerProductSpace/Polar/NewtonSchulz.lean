/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.FunctionalCalculusComparison
public import TauCeti.Analysis.InnerProductSpace.Polar.Finite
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
`f(|X|)`. Hence `Y (Y† Y)ʲ = U f(|X|)^(2j+1)`, and summing gives `oddStep c Y = U (p ∘ f)(|X|)`.
Consequently the modulus of the `k`-th iterate is `|p^[k]|(|X|)`, and when `p^[k]` is positive at
every nonzero singular value of `X`, the iterate has the same polar factor as `X`. The spectral
form is stated both with the finite symmetric calculus `LinearMap.IsSymmetric.cfc` and with
Mathlib's continuous functional calculus `cfc` of the bounded operator `|X|`.

So the convergence of an odd polynomial iteration to the polar factor is a question about the
orbits of `p` on the singular values, which `TauCeti.Analysis.SpecialFunctions.NewtonSchulz`
studies.

## Main definitions

* `TauCeti.oddStep c X`: the odd polynomial step `∑ⱼ cⱼ X (X† X)ʲ`.
* `TauCeti.muonDirection k A`: `k` steps of Muon's quintic from `‖A‖_F⁻¹ A`.

## Main statements

* `TauCeti.oddStep_eq_sum_pow_comp`: `oddStep c X = ∑ⱼ cⱼ (X X†)ʲ X`.
* `TauCeti.oddStep_fin_three`: the three-term form `a X + b X X† X + c X (X† X)²`.
* `LinearMap.adjoint_comp_self_polarFactor_comp_cfc`: `(U f(|X|))† (U f(|X|)) = f²(|X|)` when
  `f 0 = 0`.
* `LinearMap.operatorAbs_polarFactor_comp_cfc`, `LinearMap.polarFactor_polarFactor_comp_cfc`:
  the modulus `|f|(|X|)` of `U f(|X|)`, and its polar factor `U` when `f` is positive at the
  nonzero eigenvalues of `|X|`.
* `TauCeti.oddStep_polarFactor_comp_cfc`: `oddStep c (U f(|X|)) = U (p ∘ f)(|X|)`.
* `TauCeti.oddStep_iterate_eq_polarFactor_comp_cfc`,
  `TauCeti.toContinuousLinearMap_oddStep_iterate`: the spectral form `U p^[k](|X|)` of the
  iterates, with the finite and with the continuous functional calculus.
* `TauCeti.operatorAbs_oddStep_iterate`, `TauCeti.polarFactor_oddStep_iterate`: the modulus of
  the iterates, and the invariance of the polar factor.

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
It acts on the modulus of `X` through the odd polynomial `oddScalar c` and keeps the polar
factor: `oddStep c X = U (oddScalar c)(|X|)` (`TauCeti.oddStep_eq_polarFactor_comp_cfc`). -/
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

end TauCeti

/-! ### The polar factor and functions of the modulus -/

namespace LinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  (X : E →ₗ[𝕜] F) {f : ℝ → ℝ}

/-- The projection `U† U` onto `(ker X)ᗮ` fixes every function `f(|X|)` of the modulus with
`f 0 = 0`, whose range lies in `(ker X)ᗮ`. -/
theorem adjoint_polarFactor_comp_polarFactor_comp_cfc (hf : f 0 = 0) :
    X.polarFactor.adjoint ∘ₗ X.polarFactor ∘ₗ X.isSymmetric_operatorAbs.cfc f =
      X.isSymmetric_operatorAbs.cfc f := by
  rw [X.isSymmetric_operatorAbs.cfc_eq_comp_cfc_div hf, ← comp_assoc _ X.operatorAbs X.polarFactor,
    polarFactor_comp_operatorAbs, ← comp_assoc, adjoint_polarFactor_comp]

/-- The source Gram operator of `U f(|X|)` is `f²(|X|)` when `f 0 = 0`. -/
theorem adjoint_comp_self_polarFactor_comp_cfc (hf : f 0 = 0) :
    (X.polarFactor ∘ₗ X.isSymmetric_operatorAbs.cfc f).adjoint ∘ₗ
        (X.polarFactor ∘ₗ X.isSymmetric_operatorAbs.cfc f) =
      X.isSymmetric_operatorAbs.cfc (f ^ 2) := by
  rw [adjoint_comp, (X.isSymmetric_operatorAbs.isSymmetric_cfc f).adjoint_eq, comp_assoc,
    X.adjoint_polarFactor_comp_polarFactor_comp_cfc hf, ← mul_eq_comp, ← IsSymmetric.cfc_mul,
    sq]

/-- The modulus of `U f(|X|)` is `|f|(|X|)` when `f 0 = 0`. -/
theorem operatorAbs_polarFactor_comp_cfc (hf : f 0 = 0) :
    (X.polarFactor ∘ₗ X.isSymmetric_operatorAbs.cfc f).operatorAbs =
      X.isSymmetric_operatorAbs.cfc (fun t ↦ |f t|) := by
  refine (IsPositive.eq_operatorAbs
    (X.isSymmetric_operatorAbs.isPositive_cfc_iff.mpr fun _ _ ↦ abs_nonneg _) ?_).symm
  rw [X.adjoint_comp_self_polarFactor_comp_cfc hf, ← mul_eq_comp, ← IsSymmetric.cfc_mul]
  congr 1
  funext t
  simp [sq]

/-- If `f 0 = 0` and `f` is positive at every nonzero eigenvalue of `|X|`, then `U f(|X|)` has
the same canonical polar factor `U` as `X`. -/
theorem polarFactor_polarFactor_comp_cfc (hf : f 0 = 0)
    (hpos : ∀ μ : ℝ, HasEigenvalue X.operatorAbs (μ : 𝕜) → μ ≠ 0 → 0 < f μ) :
    (X.polarFactor ∘ₗ X.isSymmetric_operatorAbs.cfc f).polarFactor = X.polarFactor := by
  have habs : X.isSymmetric_operatorAbs.cfc (fun t ↦ |f t|) =
      X.isSymmetric_operatorAbs.cfc f := by
    refine X.isSymmetric_operatorAbs.cfc_congr fun μ hμ ↦ ?_
    rcases eq_or_ne μ 0 with rfl | hμ0
    · simp [hf]
    · exact abs_of_pos (hpos μ hμ hμ0)
  -- `|X| = g(|X|) f(|X|)` for `g t = t / f t`, so `f(|X|) x = 0` forces `X x = 0`.
  have hmod : X.isSymmetric_operatorAbs.cfc (fun t ↦ t / f t) ∘ₗ
      X.isSymmetric_operatorAbs.cfc f = X.operatorAbs := by
    rw [← mul_eq_comp, ← IsSymmetric.cfc_mul]
    refine (X.isSymmetric_operatorAbs.cfc_congr fun μ hμ ↦ ?_).trans
      X.isSymmetric_operatorAbs.cfc_id'
    rcases eq_or_ne μ 0 with rfl | hμ0
    · simp
    · exact div_mul_cancel₀ μ (hpos μ hμ hμ0).ne'
  refine (eq_polarFactor _ ?_ fun x hx ↦ ?_).symm
  · rw [X.operatorAbs_polarFactor_comp_cfc hf, habs]
  · have hfx : X.isSymmetric_operatorAbs.cfc f x = 0 := by
      have h := congr($(X.adjoint_polarFactor_comp_polarFactor_comp_cfc hf) x)
      rw [mem_ker, comp_apply] at hx
      rw [comp_apply, comp_apply] at h
      rw [← h, hx, map_zero]
    refine X.polarFactor_apply_of_mem_ker ?_
    rw [← ker_operatorAbs, mem_ker, ← hmod, comp_apply, hfx, map_zero]

end LinearMap

namespace TauCeti

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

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
  obtain ⟨i, hi⟩ := X.isSymmetric_operatorAbs.exists_eigenvalues_eq rfl hμ
  have hσ : X.isSymmetric_operatorAbs.eigenvalues rfl i = X.singularValues i := by
    simpa using X.isPositive_operatorAbs.eigenvalues_eq_singularValues rfl i
  have hμσ : μ = X.singularValues i := by
    rw [← hσ]
    exact_mod_cast hi.symm
  rw [hμσ] at hμ0 ⊢
  exact h i hμ0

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
