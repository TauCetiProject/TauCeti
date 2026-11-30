/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ContDiff.Bounds
public import TauCeti.Analysis.Matrix.Exponential.Log
public import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Bounded derivatives of the square root of a matrix-valued function

Let `A : X → Matrix (Fin N) (Fin N) ℝ` be a family of symmetric matrices with
`c (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (A x *ᵥ ξ)` for some `0 < c`, whose entries are `C^m` with bounded derivatives
of order `≤ m`. Then the entries of `x ↦ CFC.sqrt (A x)` and of `x ↦ (CFC.sqrt (A x))⁻¹` have
bounded derivatives of order `≤ m` (`Matrix.exists_bound_iteratedFDeriv_sqrt_comp`). Matrices are
differentiated and bounded entrywise, as functions into `Fin N → Fin N → ℝ` through
`Matrix.of.symm`.

The positive definite matrices are not open in the space of all matrices, so the square root is
read through the symmetric part, `p ↦ CFC.sqrt ((of p + (of p)ᵀ) / 2)`, which is smooth on the
open set of `p` with positive quadratic form (`Matrix.contDiffOn_sqrt`). The values of `A` lie in
a compact subset of this open set, on which the derivatives of the square root are bounded, and
the chain rule bound `norm_iteratedFDeriv_comp_le'` gives the result
(`exists_bound_iteratedFDeriv_comp_of_isCompact`).

## Main results

* `exists_bound_iteratedFDeriv_comp_of_isCompact`: if `f` is `C^m` with bounded derivatives of
  orders `1, …, m` and takes values in a compact subset of an open set on which `g` is `C^m`, then
  `g ∘ f` has bounded derivatives of order `≤ m`.
* `Matrix.contDiffOn_sqrt_symmPart`, `Matrix.contDiffOn_inv_sqrt_symmPart`: the square root of
  the symmetric part and its inverse are smooth, entrywise, on the matrices with positive
  quadratic form.
* `Matrix.exists_bound_iteratedFDeriv_sqrt_comp`: bounded derivatives of the square root and the
  inverse square root of a uniformly positive definite family with bounded derivatives.

The roadmap statement also assumes an upper bound `ξ ⬝ᵥ (A x *ᵥ ξ) ≤ Λ (ξ ⬝ᵥ ξ)`; it is not needed,
since the bound on the derivative of order zero already bounds the values of `A`.

## References

* TauCetiRoadmap, `SymmetricHyperbolicSystems`, §7.1.
-/

public section

noncomputable section

open Set
open scoped Matrix ContDiff Nat

section Comp

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- If `f` is `C^m` with derivatives of orders `1, …, m` bounded by `C`, and its values lie in a
compact subset `K` of an open set `U` on which `g` is `C^m`, then the derivatives of `g ∘ f` of
order `≤ m` are bounded. -/
theorem exists_bound_iteratedFDeriv_comp_of_isCompact {g : F → G} {f : E → F} {m : ℕ}
    {U K : Set F} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) (hg : ContDiffOn 𝕜 m g U)
    (hf : ContDiff 𝕜 m f) (hfK : ∀ x, f x ∈ K) {C : ℝ}
    (hC : ∀ i, 1 ≤ i → i ≤ m → ∀ x, ‖iteratedFDeriv 𝕜 i f x‖ ≤ C) :
    ∃ C', ∀ i ≤ m, ∀ x, ‖iteratedFDeriv 𝕜 i (g ∘ f) x‖ ≤ C' := by
  obtain ⟨B, hB⟩ := hg.exists_bound_iteratedFDerivWithin hU.uniqueDiffOn hK hKU
  have hD : 1 ≤ max 1 C := le_max_left _ _
  refine ⟨m ! * |B| * max 1 C ^ m, fun n hn x ↦ ?_⟩
  calc ‖iteratedFDeriv 𝕜 n (g ∘ f) x‖ ≤ n ! * |B| * max 1 C ^ n := by
        refine norm_iteratedFDeriv_comp_le' (by rintro _ ⟨y, rfl⟩; exact hKU (hfK y))
          hU.uniqueDiffOn hg hf (by exact_mod_cast hn) x (fun i hi ↦ ?_) fun i hi1 hi ↦ ?_
        · exact (hB i (hi.trans hn) (f x) (hfK x)).trans (le_abs_self B)
        · exact (hC i hi1 (hi.trans hn) x).trans
            ((le_max_right 1 C).trans (le_self_pow₀ hD (by omega)))
    _ ≤ m ! * |B| * max 1 C ^ m := by
        gcongr

end Comp

namespace Matrix

variable {N : ℕ}

section Smooth

open scoped Matrix.Norms.L2Operator MatrixOrder

/-- The symmetric part `(of p + (of p)ᵀ) / 2` of an array of entries, as a continuous linear map
into the matrices with the operator norm. -/
private def symmPartCLM (N : ℕ) : (Fin N → Fin N → ℝ) →L[ℝ] Matrix (Fin N) (Fin N) ℝ :=
  LinearMap.toContinuousLinearMap ((1 / 2 : ℝ) •
    ((transposeLinearEquiv (Fin N) (Fin N) ℝ ℝ).toLinearMap + LinearMap.id) ∘ₗ
      (ofLinearEquiv ℝ (m := Fin N) (n := Fin N) (α := ℝ)).toLinearMap)

private theorem symmPartCLM_apply (p : Fin N → Fin N → ℝ) :
    symmPartCLM N p = (1 / 2 : ℝ) • (of p + (of p)ᵀ) := by
  simp [symmPartCLM, add_comm]

/-- `Matrix.of.symm` as a continuous linear map out of the matrices with the operator norm. -/
private def ofSymmCLM (N : ℕ) : Matrix (Fin N) (Fin N) ℝ →L[ℝ] (Fin N → Fin N → ℝ) :=
  LinearMap.toContinuousLinearMap (ofLinearEquiv ℝ).symm.toLinearMap

private theorem ofSymmCLM_apply (P : Matrix (Fin N) (Fin N) ℝ) : ofSymmCLM N P = of.symm P :=
  rfl

/-- The arrays of entries whose matrix has a positive quadratic form on nonzero vectors. -/
def posQuadForm (N : ℕ) : Set (Fin N → Fin N → ℝ) :=
  {p | ∀ ξ : Fin N → ℝ, ξ ≠ 0 → 0 < ξ ⬝ᵥ (of p *ᵥ ξ)}

/-- Positivity of the quadratic form is an open condition on the entries. -/
theorem isOpen_posQuadForm : IsOpen (posQuadForm N) := by
  have h := (TauCeti.isOpen_setOfPred_re_dotProduct_pos (ι := Fin N) (𝕜 := ℝ)).preimage
    (show Continuous (of : (Fin N → Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ) from continuous_id)
  simp only [star_trivial, RCLike.re_to_real] at h
  exact h

/-- The quadratic form of the symmetric part is that of the matrix. -/
theorem dotProduct_symmPart_mulVec (P : Matrix (Fin N) (Fin N) ℝ) (ξ : Fin N → ℝ) :
    ξ ⬝ᵥ (((1 / 2 : ℝ) • (P + Pᵀ)) *ᵥ ξ) = ξ ⬝ᵥ (P *ᵥ ξ) := by
  rw [smul_mulVec, add_mulVec, dotProduct_smul, dotProduct_add, dotProduct_mulVec ξ Pᵀ,
    vecMul_transpose, dotProduct_comm (P *ᵥ ξ), smul_eq_mul]
  ring

/-- The symmetric part of a matrix with positive quadratic form is positive definite. -/
theorem posDef_symmPart_of_mem_posQuadForm {p : Fin N → Fin N → ℝ} (hp : p ∈ posQuadForm N) :
    ((1 / 2 : ℝ) • (of p + (of p)ᵀ)).PosDef := by
  refine posDef_iff_dotProduct_mulVec.2 ⟨?_, fun ξ hξ ↦ ?_⟩
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_smul, transpose_add,
      transpose_transpose, add_comm]
  · rw [star_trivial, dotProduct_symmPart_mulVec]
    exact hp ξ hξ

/-- The square root of the symmetric part is smooth, entrywise, on the arrays with positive
quadratic form. -/
theorem contDiffOn_sqrt_symmPart {k : ℕ∞ω} :
    ContDiffOn ℝ k (fun p : Fin N → Fin N → ℝ ↦
      of.symm (CFC.sqrt ((1 / 2 : ℝ) • (of p + (of p)ᵀ)))) (posQuadForm N) := by
  have h := (ofSymmCLM N).contDiff.comp_contDiffOn
    ((Matrix.contDiffOn_sqrt (n := Fin N) (𝕜 := ℝ) (k := k)).comp
      (symmPartCLM N).contDiff.contDiffOn fun p hp ↦ by
        rw [mem_ofPred_eq, symmPartCLM_apply]; exact posDef_symmPart_of_mem_posQuadForm hp)
  refine h.congr fun p _ ↦ ?_
  simp only [Function.comp_apply, ofSymmCLM_apply, symmPartCLM_apply]

/-- The inverse of the square root of the symmetric part is smooth, entrywise, on the arrays with
positive quadratic form. -/
theorem contDiffOn_inv_sqrt_symmPart {k : ℕ∞ω} :
    ContDiffOn ℝ k (fun p : Fin N → Fin N → ℝ ↦
      of.symm (CFC.sqrt ((1 / 2 : ℝ) • (of p + (of p)ᵀ)))⁻¹) (posQuadForm N) := by
  have hsqrt := (Matrix.contDiffOn_sqrt (n := Fin N) (𝕜 := ℝ) (k := k)).comp
    (symmPartCLM N).contDiff.contDiffOn fun p hp ↦ by
      rw [mem_ofPred_eq, symmPartCLM_apply]; exact posDef_symmPart_of_mem_posQuadForm hp
  intro p hp
  have hunit : IsUnit (CFC.sqrt (symmPartCLM N p)) :=
    symmPartCLM_apply p ▸
      (posDef_symmPart_of_mem_posQuadForm hp).isStrictlyPositive.isUnit_cfcSqrt _
  have hinv := (contDiffAt_ringInverse ℝ (n := k) hunit.unit).comp_contDiffWithinAt p (hsqrt p hp)
  have h := (ofSymmCLM N).contDiff.contDiffAt.comp_contDiffWithinAt p hinv
  refine h.congr (fun q _ ↦ ?_) ?_ <;>
    simp only [Function.comp_apply, ofSymmCLM_apply, symmPartCLM_apply,
      nonsing_inv_eq_ringInverse]

end Smooth

section Bound

open scoped MatrixOrder

/-- The arrays of symmetric matrices with `c (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (of p *ᵥ ξ)` and entries bounded by
`C` form a compact set. -/
private theorem isCompact_setOf_isSymm_le_dotProduct (c C : ℝ) :
    IsCompact ({p : Fin N → Fin N → ℝ | (of p).IsSymm ∧
      ∀ ξ : Fin N → ℝ, c * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (of p *ᵥ ξ)} ∩ Metric.closedBall 0 C) := by
  have hof : Continuous (of : (Fin N → Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ) := continuous_id
  refine (isCompact_closedBall 0 C).inter_left ?_
  rw [ofPred_and, ofPred_forall]
  refine IsClosed.inter (isClosed_eq hof.matrix_transpose hof) ?_
  exact isClosed_iInter fun ξ ↦ isClosed_le continuous_const
      (continuous_const.dotProduct (hof.matrix_mulVec continuous_const))

/-- **Derivative bounds for the square root.** Let `A x` be symmetric with
`c (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (A x *ᵥ ξ)`, `0 < c`, and let the entries of `A` be `C^m` with derivatives of
order `≤ m` bounded by `C`. Then the derivatives of order `≤ m` of the entries of
`x ↦ CFC.sqrt (A x)` and of `x ↦ (CFC.sqrt (A x))⁻¹` are bounded. -/
theorem exists_bound_iteratedFDeriv_sqrt_comp {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {A : X → Matrix (Fin N) (Fin N) ℝ} {m : ℕ}
    (hA : ContDiff ℝ m fun x ↦ of.symm (A x)) (hsymm : ∀ x, (A x).IsSymm) {c C : ℝ} (hc : 0 < c)
    (hpos : ∀ x (ξ : Fin N → ℝ), c * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (A x *ᵥ ξ))
    (hC : ∀ i ≤ m, ∀ x, ‖iteratedFDeriv ℝ i (fun y ↦ of.symm (A y)) x‖ ≤ C) :
    ∃ C' : ℝ, ∀ i ≤ m, ∀ x,
      ‖iteratedFDeriv ℝ i (fun y ↦ of.symm (CFC.sqrt (A y))) x‖ ≤ C' ∧
      ‖iteratedFDeriv ℝ i (fun y ↦ of.symm (CFC.sqrt (A y))⁻¹) x‖ ≤ C' := by
  set K := {p : Fin N → Fin N → ℝ | (of p).IsSymm ∧
      ∀ ξ : Fin N → ℝ, c * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (of p *ᵥ ξ)} ∩ Metric.closedBall 0 C
  have hK : IsCompact K := isCompact_setOf_isSymm_le_dotProduct c C
  have hKU : K ⊆ posQuadForm N := fun p hp ξ hξ ↦
    (mul_pos hc (by simpa using dotProduct_star_self_pos_iff.2 hξ)).trans_le (hp.1.2 ξ)
  have hfK : ∀ x, of.symm (A x) ∈ K := fun x ↦ ⟨⟨hsymm x, hpos x⟩, by
    simpa [norm_iteratedFDeriv_zero] using hC 0 (Nat.zero_le _) x⟩
  have hC' : ∀ i, 1 ≤ i → i ≤ m → ∀ x, ‖iteratedFDeriv ℝ i (fun y ↦ of.symm (A y)) x‖ ≤ C :=
    fun i _ hi ↦ hC i hi
  have hsymmPart : ∀ x, (1 / 2 : ℝ) • (A x + (A x)ᵀ) = A x := fun x ↦ by
    rw [(hsymm x).eq, ← two_smul ℝ (A x), smul_smul]
    norm_num
  obtain ⟨C₁, h₁⟩ := exists_bound_iteratedFDeriv_comp_of_isCompact isOpen_posQuadForm hK hKU
    contDiffOn_sqrt_symmPart hA hfK hC'
  obtain ⟨C₂, h₂⟩ := exists_bound_iteratedFDeriv_comp_of_isCompact isOpen_posQuadForm hK hKU
    contDiffOn_inv_sqrt_symmPart hA hfK hC'
  have e₁ : (fun y ↦ of.symm (CFC.sqrt (A y))) =
      (fun p ↦ of.symm (CFC.sqrt ((1 / 2 : ℝ) • (of p + (of p)ᵀ)))) ∘ fun y ↦ of.symm (A y) := by
    funext y
    simp only [Function.comp_apply, Equiv.apply_symm_apply, hsymmPart]
  have e₂ : (fun y ↦ of.symm (CFC.sqrt (A y))⁻¹) =
      (fun p ↦ of.symm (CFC.sqrt ((1 / 2 : ℝ) • (of p + (of p)ᵀ)))⁻¹) ∘
        fun y ↦ of.symm (A y) := by
    funext y
    simp only [Function.comp_apply, Equiv.apply_symm_apply, hsymmPart]
  refine ⟨max C₁ C₂, fun i hi x ↦ ⟨?_, ?_⟩⟩
  · rw [e₁]
    exact (h₁ i hi x).trans (le_max_left _ _)
  · rw [e₂]
    exact (h₂ i hi x).trans (le_max_right _ _)

end Bound

end Matrix
