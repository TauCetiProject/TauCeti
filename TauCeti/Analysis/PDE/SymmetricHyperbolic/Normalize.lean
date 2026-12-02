/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Basic
public import TauCeti.Analysis.Matrix.Sqrt.IteratedFDeriv
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Matrix.ContDiff
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Normalization of the time coefficient

For a linear system `S` with positive definite time coefficient `A⁰`, let
`P = (A⁰)^{-1/2} = (CFC.sqrt A⁰)⁻¹` (`LinearSystem.invSqrtA0`). The normalized system
`S.normalize` has the coefficients

    A⁰' = 1,   Aʲ' = P Aʲ P,   B' = P (A⁰ ∂ₜP + Σⱼ Aʲ ∂ⱼP + B P).

It is the change of unknown `u = P v` of `LinearSystem.apply_mulVec` followed by multiplication by
`P`, using that `P A⁰ P = 1` where `A⁰` is positive definite
(`LinearSystem.invSqrtA0_mul_A0_mul_invSqrtA0`).

## Main results

* `LinearSystem.IsSymmetricHyperbolic.normalize`: if `S` is symmetric hyperbolic, `S.normalize`
  is symmetric hyperbolic with constant `1`.
* `LinearSystem.isPropagationSpeed_normalize_iff`: if `A⁰` is positive definite, `c` is a speed
  for `S` if and only if it is a speed for `S.normalize`.
* `LinearSystem.normalize_apply`: `S.normalize.apply v = P (S.apply (P v))`.
* `LinearSystem.isClassicalSolution_normalize_iff`: for `A⁰` positive definite and of class `C¹`,
  `v = (A⁰)^{1/2} u` is a classical solution of `S.normalize` with source `P F` on `[0, T]` if and
  only if `u` is a classical solution of `S` with source `F`.
-/

public section

open Function Matrix Set
open scoped ContDiff MatrixOrder

namespace TauCeti.SymmetricHyperbolic

variable {n N : ℕ}

/-! ### The normalized system -/

/-- The inverse square root `P = (A⁰)^{-1/2}` of the time coefficient. -/
noncomputable def LinearSystem.invSqrtA0 (S : LinearSystem n N) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin N) (Fin N) ℝ :=
  (CFC.sqrt (S.A0 t x))⁻¹

/-- The defining formula of the inverse square root of the time coefficient. -/
theorem LinearSystem.invSqrtA0_def (S : LinearSystem n N) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : S.invSqrtA0 t x = (CFC.sqrt (S.A0 t x))⁻¹ := by
  rw [LinearSystem.invSqrtA0]

/-- The inverse square root of the time coefficient is Hermitian. -/
theorem LinearSystem.isHermitian_invSqrtA0 (S : LinearSystem n N) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : (S.invSqrtA0 t x).IsHermitian :=
  isHermitian_inv_sqrt _

/-- The inverse square root of the time coefficient is symmetric. -/
theorem LinearSystem.isSymm_invSqrtA0 (S : LinearSystem n N) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : (S.invSqrtA0 t x).IsSymm :=
  isHermitian_iff_isSymm.mp (S.isHermitian_invSqrtA0 t x)

/-- The normalized system, with time coefficient `1`, spatial coefficients `P Aʲ P` and
zeroth-order coefficient `P (A⁰ ∂ₜP + Σⱼ Aʲ ∂ⱼP + B P)`, where `P = (A⁰)^{-1/2}`. -/
noncomputable def LinearSystem.normalize (S : LinearSystem n N) : LinearSystem n N where
  A0 _ _ := 1
  A j t x := S.invSqrtA0 t x * S.A j t x * S.invSqrtA0 t x
  B t x := S.invSqrtA0 t x * (S.A0 t x * matDt S.invSqrtA0 t x +
    ∑ j, S.A j t x * matDx S.invSqrtA0 j t x + S.B t x * S.invSqrtA0 t x)

/-- The time coefficient of the normalized system is `1`. -/
@[simp] theorem LinearSystem.normalize_A0 (S : LinearSystem n N) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : S.normalize.A0 t x = 1 := by
  rw [LinearSystem.normalize]

/-- The spatial coefficients of the normalized system are `P Aʲ P`. -/
@[simp] theorem LinearSystem.normalize_A (S : LinearSystem n N) (j : Fin n) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    S.normalize.A j t x = S.invSqrtA0 t x * S.A j t x * S.invSqrtA0 t x := by
  rw [LinearSystem.normalize]

/-- The zeroth-order coefficient of the normalized system is
`P (A⁰ ∂ₜP + Σⱼ Aʲ ∂ⱼP + B P)`. -/
@[simp] theorem LinearSystem.normalize_B (S : LinearSystem n N) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    S.normalize.B t x = S.invSqrtA0 t x * (S.A0 t x * matDt S.invSqrtA0 t x +
      ∑ j, S.A j t x * matDx S.invSqrtA0 j t x + S.B t x * S.invSqrtA0 t x) := by
  rw [LinearSystem.normalize]

/-- If `A⁰` is positive definite at `(t, x)`, then `P A⁰ P = 1` there. -/
theorem LinearSystem.invSqrtA0_mul_A0_mul_invSqrtA0 (S : LinearSystem n N) {t : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (h : (S.A0 t x).PosDef) :
    S.invSqrtA0 t x * S.A0 t x * S.invSqrtA0 t x = 1 := by
  rw [LinearSystem.invSqrtA0_def]
  simpa only [(isHermitian_inv_sqrt _).eq] using h.conjTranspose_inv_sqrt_mul_mul_inv_sqrt

/-- If `A⁰` is positive definite at `(t, x)`, then `P ((A⁰)^{1/2} w) = w` there. -/
theorem LinearSystem.invSqrtA0_mulVec_cfcSqrt_mulVec (S : LinearSystem n N) {t : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (h : (S.A0 t x).PosDef) (w : Fin N → ℝ) :
    S.invSqrtA0 t x *ᵥ (CFC.sqrt (S.A0 t x) *ᵥ w) = w := by
  rw [LinearSystem.invSqrtA0_def, mulVec_mulVec, nonsing_inv_mul _ h.isUnit_det_sqrt,
    one_mulVec]

/-- If `A⁰` is positive definite at `(t, x)`, then `(A⁰)^{1/2} (P w) = w` there. -/
theorem LinearSystem.cfcSqrt_mulVec_invSqrtA0_mulVec (S : LinearSystem n N) {t : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (h : (S.A0 t x).PosDef) (w : Fin N → ℝ) :
    CFC.sqrt (S.A0 t x) *ᵥ (S.invSqrtA0 t x *ᵥ w) = w := by
  rw [LinearSystem.invSqrtA0_def, mulVec_mulVec, mul_nonsing_inv _ h.isUnit_det_sqrt,
    one_mulVec]

/-- **The normalized expression.** If `A⁰` is positive definite at `(t, x)`, the entries of `P`
are differentiable in time and space there and `v` has the partial derivatives there, then
`S.normalize.apply v = P (S.apply (P v))`. -/
theorem LinearSystem.normalize_apply (S : LinearSystem n N)
    {v : ℝ → EuclideanSpace ℝ (Fin n) → Fin N → ℝ} {t : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (h : (S.A0 t x).PosDef)
    (hPt : ∀ a b, DifferentiableAt ℝ (fun s ↦ S.invSqrtA0 s x a b) t)
    (hPx : ∀ a b, DifferentiableAt ℝ (fun y ↦ S.invSqrtA0 t y a b) x)
    (hvt : DifferentiableAt ℝ (fun s ↦ v s x) t) (hvx : DifferentiableAt ℝ (v t) x) :
    S.normalize.apply v t x =
      S.invSqrtA0 t x *ᵥ S.apply (fun s y ↦ S.invSqrtA0 s y *ᵥ v s y) t x := by
  rw [S.apply_mulVec _ v t x hPt hPx hvt hvx, LinearSystem.apply_def, LinearSystem.normalize_A0,
    LinearSystem.normalize_B]
  simp only [LinearSystem.normalize_A, mulVec_add, mulVec_sum, mulVec_mulVec, ← Matrix.mul_assoc,
    S.invSqrtA0_mul_A0_mul_invSqrtA0 h]

namespace LinearSystem.IsSymmetricHyperbolic

variable {S : LinearSystem n N} {lowerBound : ℝ}

/-- **The normalized system is symmetric hyperbolic with constant `1`.** -/
theorem normalize (hS : S.IsSymmetricHyperbolic lowerBound) :
    S.normalize.IsSymmetricHyperbolic 1 := by
  obtain ⟨-, hco⟩ := (S.isSymmetricHyperbolic_iff lowerBound).mp hS
  refine (S.normalize.isSymmetricHyperbolic_iff 1).mpr
    ⟨one_pos, fun t x ↦ ⟨by simp [isSymm_one], fun j ↦ ?_, fun ξ ↦ by simp⟩⟩
  rw [LinearSystem.normalize_A, IsSymm, transpose_mul, transpose_mul,
    (S.isSymm_invSqrtA0 t x).eq, ((hco t x).2.1 j).eq, Matrix.mul_assoc]

end LinearSystem.IsSymmetricHyperbolic

/-- **Speeds are unchanged by normalization**: if `A⁰` is positive definite everywhere, `c` is a
speed for `S` if and only if it is a speed for `S.normalize`. -/
theorem LinearSystem.isPropagationSpeed_normalize_iff (S : LinearSystem n N)
    (hpos : ∀ t x, (S.A0 t x).PosDef) (c : ℝ) :
    S.normalize.IsPropagationSpeed c ↔ S.IsPropagationSpeed c := by
  -- the quadratic forms of `P M P` at `ξ` and of `M` at `P ξ` agree
  have hform (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) (M : Matrix (Fin N) (Fin N) ℝ)
      (ξ : Fin N → ℝ) : ξ ⬝ᵥ ((S.invSqrtA0 t x * M * S.invSqrtA0 t x) *ᵥ ξ) =
        (S.invSqrtA0 t x *ᵥ ξ) ⬝ᵥ (M *ᵥ (S.invSqrtA0 t x *ᵥ ξ)) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
      (S.isSymm_invSqrtA0 t x).eq]
  have hsum (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) (direction : EuclideanSpace ℝ (Fin n)) :
      ∑ j : Fin n, direction j • S.normalize.A j t x =
        S.invSqrtA0 t x * (∑ j : Fin n, direction j • S.A j t x) * S.invSqrtA0 t x := by
    simp only [LinearSystem.normalize_A, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
      smul_mul_assoc]
  have hA0form (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) (ξ : Fin N → ℝ) :
      ξ ⬝ᵥ ξ = (S.invSqrtA0 t x *ᵥ ξ) ⬝ᵥ (S.A0 t x *ᵥ (S.invSqrtA0 t x *ᵥ ξ)) := by
    rw [← hform, S.invSqrtA0_mul_A0_mul_invSqrtA0 (hpos t x), one_mulVec]
  simp only [LinearSystem.isPropagationSpeed_iff, LinearSystem.normalize_A0, one_mulVec, hsum,
    hform]
  refine and_congr_right fun _ ↦ forall₂_congr fun t x ↦ forall₂_congr fun direction _ ↦ ?_
  constructor
  · intro h η
    have := h (CFC.sqrt (S.A0 t x) *ᵥ η)
    rwa [S.invSqrtA0_mulVec_cfcSqrt_mulVec (hpos t x), hA0form t x,
      S.invSqrtA0_mulVec_cfcSqrt_mulVec (hpos t x)] at this
  · intro h ξ
    rw [hA0form t x ξ]
    exact h _

/-! ### Regularity and classical solutions -/

/-- If `A⁰` is positive definite everywhere and `C^k`, so is its square root, entrywise. -/
theorem LinearSystem.contDiff_cfcSqrt_A0 (S : LinearSystem n N)
    (hpos : ∀ t x, (S.A0 t x).PosDef) {k : ℕ∞ω}
    (hA0 : ContDiff ℝ k fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (S.A0 p.1 p.2)) :
    ContDiff ℝ k fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (CFC.sqrt (S.A0 p.1 p.2)) := by
  convert contDiffOn_sqrt_coefficientSymmetricPart.comp_contDiff hA0
    fun p ↦ (hpos p.1 p.2).mem_strictlyAccretiveEntries using 1
  funext p
  simp only [Function.comp_apply, Equiv.apply_symm_apply,
    PDE.coefficientSymmetricPart_eq_self_of_isSymm (hpos p.1 p.2).isHermitian.isSymm]

/-- If `A⁰` is positive definite everywhere and `C^k`, so is `P = (A⁰)^{-1/2}`, entrywise. -/
theorem LinearSystem.contDiff_invSqrtA0 (S : LinearSystem n N)
    (hpos : ∀ t x, (S.A0 t x).PosDef) {k : ℕ∞ω}
    (hA0 : ContDiff ℝ k fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (S.A0 p.1 p.2)) :
    ContDiff ℝ k fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (S.invSqrtA0 p.1 p.2) := by
  convert contDiffOn_inv_sqrt_coefficientSymmetricPart.comp_contDiff hA0
    fun p ↦ (hpos p.1 p.2).mem_strictlyAccretiveEntries using 1
  funext p
  simp only [Function.comp_apply, Equiv.apply_symm_apply, LinearSystem.invSqrtA0_def,
    PDE.coefficientSymmetricPart_eq_self_of_isSymm (hpos p.1 p.2).isHermitian.isSymm]

/-- If `A⁰` is positive definite everywhere and `C^k`, so is each entry of its square root. -/
theorem LinearSystem.contDiff_cfcSqrt_A0_apply (S : LinearSystem n N)
    (hpos : ∀ t x, (S.A0 t x).PosDef) {k : ℕ∞ω}
    (hA0 : ContDiff ℝ k fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (S.A0 p.1 p.2))
    (a b : Fin N) :
    ContDiff ℝ k fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ CFC.sqrt (S.A0 p.1 p.2) a b := by
  simpa only [of_symm_apply] using
    contDiff_pi.1 (contDiff_pi.1 (S.contDiff_cfcSqrt_A0 hpos hA0) a) b

/-- If `A⁰` is positive definite everywhere and `C^k`, so is each entry of `P = (A⁰)^{-1/2}`. -/
theorem LinearSystem.contDiff_invSqrtA0_apply (S : LinearSystem n N)
    (hpos : ∀ t x, (S.A0 t x).PosDef) {k : ℕ∞ω}
    (hA0 : ContDiff ℝ k fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (S.A0 p.1 p.2))
    (a b : Fin N) :
    ContDiff ℝ k fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ S.invSqrtA0 p.1 p.2 a b := by
  simpa only [of_symm_apply] using
    contDiff_pi.1 (contDiff_pi.1 (S.contDiff_invSqrtA0 hpos hA0) a) b

/-- If `A⁰` is positive definite everywhere and `C^k` with `k ≠ 0`, the entries of
`P = (A⁰)^{-1/2}` are differentiable in time. -/
theorem LinearSystem.differentiableAt_invSqrtA0_time (S : LinearSystem n N)
    (hpos : ∀ t x, (S.A0 t x).PosDef) {k : ℕ∞ω}
    (hA0 : ContDiff ℝ k fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (S.A0 p.1 p.2))
    (hk : k ≠ 0) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) (a b : Fin N) :
    DifferentiableAt ℝ (fun s ↦ S.invSqrtA0 s x a b) t := by
  have hg : DifferentiableAt ℝ (fun s : ℝ ↦ (s, x)) t := by fun_prop
  exact ((S.contDiff_invSqrtA0_apply hpos hA0 a b).differentiable hk (t, x)).comp t hg

/-- If `A⁰` is positive definite everywhere and `C^k` with `k ≠ 0`, the entries of
`P = (A⁰)^{-1/2}` are differentiable in space. -/
theorem LinearSystem.differentiableAt_invSqrtA0_space (S : LinearSystem n N)
    (hpos : ∀ t x, (S.A0 t x).PosDef) {k : ℕ∞ω}
    (hA0 : ContDiff ℝ k fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (S.A0 p.1 p.2))
    (hk : k ≠ 0) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) (a b : Fin N) :
    DifferentiableAt ℝ (fun y ↦ S.invSqrtA0 t y a b) x := by
  have hg : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ (t, y)) x := by fun_prop
  exact ((S.contDiff_invSqrtA0_apply hpos hA0 a b).differentiable hk (t, x)).comp x hg

/-- **Classical solutions of the normalized system.** Let `A⁰` be positive definite everywhere
and of class `C¹`. Then `v = (A⁰)^{1/2} u` is a classical solution of `S.normalize` with source
`P F` on `[0, T]`, where `P = (A⁰)^{-1/2}`, if and only if `u` is a classical solution of `S` with
source `F`. -/
theorem LinearSystem.isClassicalSolution_normalize_iff (S : LinearSystem n N)
    (hpos : ∀ t x, (S.A0 t x).PosDef)
    (hA0 : ContDiff ℝ 1 fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (S.A0 p.1 p.2))
    {F u : ℝ → EuclideanSpace ℝ (Fin n) → (Fin N → ℝ)} {T : ℝ} :
    S.normalize.IsClassicalSolution (fun t x ↦ S.invSqrtA0 t x *ᵥ F t x) T
        (fun t x ↦ CFC.sqrt (S.A0 t x) *ᵥ u t x) ↔
      S.IsClassicalSolution F T u := by
  set v : ℝ → EuclideanSpace ℝ (Fin n) → (Fin N → ℝ) :=
    fun t x ↦ CFC.sqrt (S.A0 t x) *ᵥ u t x with hv_def
  have huv : (fun s y ↦ S.invSqrtA0 s y *ᵥ v s y) = u :=
    funext fun s ↦ funext fun y ↦ S.invSqrtA0_mulVec_cfcSqrt_mulVec (hpos s y) (u s y)
  have hreg : ContDiffOn ℝ 1 (uncurry u) (Icc 0 T ×ˢ univ) ↔
      ContDiffOn ℝ 1 (uncurry v) (Icc 0 T ×ˢ univ) := by
    refine ⟨fun hu ↦ ?_, fun hv ↦ ?_⟩
    · rw [uncurry_def] at hu
      rw [hv_def, uncurry_def]
      exact (contDiffOn_pi.2 fun a ↦ contDiffOn_pi.2 fun b ↦
        (S.contDiff_cfcSqrt_A0_apply hpos hA0 a b).contDiffOn).matrix_mulVec hu
    · rw [uncurry_def] at hv
      rw [← huv, uncurry_def]
      exact (contDiffOn_pi.2 fun a ↦ contDiffOn_pi.2 fun b ↦
        (S.contDiff_invSqrtA0_apply hpos hA0 a b).contDiffOn).matrix_mulVec hv
  have heq (hv : ContDiffOn ℝ 1 (uncurry v) (Icc 0 T ×ˢ univ)) {t : ℝ} (ht : t ∈ Ioo 0 T)
      (x : EuclideanSpace ℝ (Fin n)) :
      S.normalize.apply v t x = S.invSqrtA0 t x *ᵥ S.apply u t x := by
    have hd : DifferentiableAt ℝ (uncurry v) (t, x) :=
      (hv.contDiffAt (prod_mem_nhds (Icc_mem_nhds ht.1 ht.2) Filter.univ_mem)).differentiableAt
        one_ne_zero
    rw [S.normalize_apply (hpos t x)
      (S.differentiableAt_invSqrtA0_time hpos hA0 one_ne_zero t x)
      (S.differentiableAt_invSqrtA0_space hpos hA0 one_ne_zero t x)
      (by simpa using (TauCeti.hasDerivAt_slice_left hd).differentiableAt)
      (by simpa using hd.hasFDerivAt_slice_snd.differentiableAt), huv]
  rw [LinearSystem.isClassicalSolution_iff, LinearSystem.isClassicalSolution_iff]
  constructor
  · rintro ⟨hv, hF⟩
    refine ⟨hreg.2 hv, fun t ht x ↦ ?_⟩
    have h := congrArg (CFC.sqrt (S.A0 t x) *ᵥ ·) ((heq hv ht x).symm.trans (hF t ht x))
    simpa only [S.cfcSqrt_mulVec_invSqrtA0_mulVec (hpos t x)] using h
  · rintro ⟨hu, hF⟩
    have hv := hreg.1 hu
    exact ⟨hv, fun t ht x ↦ by rw [heq hv ht x, hF t ht x]⟩

end TauCeti.SymmetricHyperbolic
