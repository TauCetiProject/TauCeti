/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.Filter.Extr
import TauCeti.Analysis.Convex.ConicDuality
import TauCeti.Analysis.Matrix.PosSemidef.Cone
import TauCeti.Analysis.Matrix.SelfAdjoint

/-!
# Duality for semidefinite programs

Let `𝕜 = ℝ` or `𝕜 = ℂ`, let `C` and `A k`, for `k` in a finite type `κ`, be square matrices over
`𝕜`, and let `b : κ → ℝ`. The *semidefinite program* with these data and its *dual program* are

* `⨅ Re tr (C * X)` over the positive semidefinite `X` with `Re tr (A k * X) = b k` for all `k`;
* `⨆ b ⬝ᵥ y` over the `y : κ → ℝ` for which the *slack matrix* `C - ∑ k, y k • A k` is positive
  semidefinite.

Both values are taken in `EReal`, so that an infeasible primal program has the value `⊤` and an
infeasible dual program has the value `⊥`.

For feasible `X` and `y`, the difference of the two objectives is the trace pairing of the slack
matrix with `X`. It is therefore nonnegative, and it vanishes exactly when the product of the slack
matrix with `X` is zero (*complementary slackness*). These two facts hold for arbitrary `C` and
`A k`.

Strong duality needs Hermitian data. If `C` and all `A k` are Hermitian and one of the two programs
has a positive definite feasible point (*Slater's condition*), which for the dual program means a
`y` with positive definite slack matrix, then the two values agree and the other program attains its
value whenever it is feasible. If the `A k` are Hermitian, then a positive definite slack matrix
forces `C` to be Hermitian, so the theorems with a Slater condition on the dual program assume only
that the `A k` are. Unlike for linear programs, feasibility alone is not enough.

## Main results

* `Matrix.dotProduct_le_re_trace_mul_of_posSemidef`: weak duality.
* `Matrix.re_trace_mul_eq_dotProduct_iff`: complementary slackness.
* `Matrix.isMinOn_and_isMaxOn_of_slack_mul_eq_zero`: a feasible pair satisfying complementary
  slackness is a pair of optimal points.
* `Matrix.semidefiniteProgramming_duality_of_posDef`: strong duality with dual attainment, if `C`
  and all `A k` are Hermitian and the primal program has a positive definite feasible point.
* `Matrix.semidefiniteProgramming_duality_of_posDef_slack`: strong duality with primal attainment,
  if all `A k` are Hermitian and the dual program has a feasible point with positive definite slack
  matrix.
* `Matrix.semidefiniteProgramming_duality`: if all `A k` are Hermitian and both programs have such
  points, then both have optimal points, and these satisfy complementary slackness.

## References

* S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004, §5.9.
* J. M. Borwein and A. S. Lewis, *Convex Analysis and Nonlinear Optimization*, 2nd ed., CMS Books
  in Mathematics, Springer, 2006, §5.3.
-/

public section

open scoped ComplexOrder

namespace Matrix

variable {ι κ 𝕜 : Type*} [Fintype ι] [Fintype κ] [RCLike 𝕜]
  {A : κ → Matrix ι ι 𝕜} {C X : Matrix ι ι 𝕜} {b y : κ → ℝ}

/-! ### Weak duality and complementary slackness -/

/-- If `Re tr (A k * X) = b k` for all `k`, then the difference `Re tr (C * X) - b ⬝ᵥ y` of the
primal and the dual objective is the trace pairing of the slack matrix `C - ∑ k, y k • A k`
with `X`. -/
theorem re_trace_mul_sub_dotProduct_eq (hX : ∀ k, RCLike.re (A k * X).trace = b k) :
    RCLike.re (C * X).trace - b ⬝ᵥ y = RCLike.re ((C - ∑ k, y k • A k) * X).trace := by
  simp [sub_mul, Finset.sum_mul, trace_sub, trace_sum, trace_smul, RCLike.smul_re, hX, dotProduct,
    mul_comm]

/-- **Weak duality for semidefinite programs.** If `X` is feasible for the primal program and `y`
for the dual program, then `b ⬝ᵥ y ≤ Re tr (C * X)`. -/
theorem dotProduct_le_re_trace_mul_of_posSemidef (hX : X.PosSemidef)
    (hXb : ∀ k, RCLike.re (A k * X).trace = b k) (hy : (C - ∑ k, y k • A k).PosSemidef) :
    b ⬝ᵥ y ≤ RCLike.re (C * X).trace := by
  rw [← sub_nonneg, re_trace_mul_sub_dotProduct_eq hXb]
  exact (hy.isHermitian.posSemidef_iff_forall_re_trace_mul_nonneg.1 hy) X hX

/-- **Complementary slackness for semidefinite programs.** If `X` is feasible for the primal program
and `y` for the dual program, then the two objectives are equal if and only if the product of the
slack matrix `C - ∑ k, y k • A k` with `X` is zero. -/
theorem re_trace_mul_eq_dotProduct_iff (hX : X.PosSemidef)
    (hXb : ∀ k, RCLike.re (A k * X).trace = b k) (hy : (C - ∑ k, y k • A k).PosSemidef) :
    RCLike.re (C * X).trace = b ⬝ᵥ y ↔ (C - ∑ k, y k • A k) * X = 0 := by
  rw [← sub_eq_zero, re_trace_mul_sub_dotProduct_eq hXb, hy.re_trace_mul_eq_zero_iff hX]

/-- **Optimality from complementary slackness.** If `X` is feasible for the primal program, `y` is
feasible for the dual program, and the product of the slack matrix `C - ∑ k, y k • A k` with `X` is
zero, then `X` and `y` are optimal. -/
theorem isMinOn_and_isMaxOn_of_slack_mul_eq_zero (hX : X.PosSemidef)
    (hXb : ∀ k, RCLike.re (A k * X).trace = b k) (hy : (C - ∑ k, y k • A k).PosSemidef)
    (h : (C - ∑ k, y k • A k) * X = 0) :
    IsMinOn (fun X' ↦ RCLike.re (C * X').trace)
        {X' | X'.PosSemidef ∧ ∀ k, RCLike.re (A k * X').trace = b k} X ∧
      IsMaxOn (fun y' ↦ b ⬝ᵥ y') {y' : κ → ℝ | (C - ∑ k, y' k • A k).PosSemidef} y := by
  have heq := (re_trace_mul_eq_dotProduct_iff hX hXb hy).2 h
  refine ⟨isMinOn_iff.2 fun X' hX' ↦ ?_, isMaxOn_iff.2 fun y' hy' ↦ ?_⟩
  · exact heq.trans_le (dotProduct_le_re_trace_mul_of_posSemidef hX'.1 hX'.2 hy)
  · exact (dotProduct_le_re_trace_mul_of_posSemidef hX hXb hy').trans_eq heq

/-! ### Strong duality -/

omit [Fintype ι] in
private lemma isHermitian_of_posDef_slack (hA : ∀ k, (A k).IsHermitian)
    (hy : (C - ∑ k, y k • A k).PosDef) : C.IsHermitian := by
  have hsum : (∑ k, y k • A k).IsHermitian :=
    (isSelfAdjoint_sum _ fun k _ ↦
      (IsSelfAdjoint.all (y k)).smul (hA k).isSelfAdjoint).isHermitian
  simpa using hy.isHermitian.add hsum

section Conic

open scoped RealInnerProductSpace Matrix.Norms.Frobenius

/-- The real inner product space of Hermitian matrices. -/
local notation "Herm" => selfAdjoint.submodule ℝ (Matrix ι ι 𝕜)

variable (ι 𝕜) in
/-- The set of positive semidefinite matrices in the space of Hermitian matrices. By self-duality it
underlies the proper cone `ProperCone.innerDual (psd ι 𝕜)`. -/
private abbrev psd : Set Herm := {B | (B : Matrix ι ι 𝕜).PosSemidef}

private lemma mem_innerDual_innerDual_psd {X : Herm} :
    X ∈ ProperCone.innerDual (ProperCone.innerDual (psd ι 𝕜) : Set Herm) ↔
      (X : Matrix ι ι 𝕜).PosSemidef := by
  rw [coe_innerDual_setOf_posSemidef, mem_innerDual_setOf_posSemidef]

private lemma mem_interior_innerDual_psd {X : Herm} :
    X ∈ interior (ProperCone.innerDual (psd ι 𝕜) : Set Herm) ↔ (X : Matrix ι ι 𝕜).PosDef := by
  rw [coe_innerDual_setOf_posSemidef, interior_setOf_posSemidef, Set.mem_ofPred_eq]

private lemma mem_interior_innerDual_innerDual_psd {X : Herm} :
    X ∈ interior (ProperCone.innerDual (ProperCone.innerDual (psd ι 𝕜) : Set Herm) : Set Herm) ↔
      (X : Matrix ι ι 𝕜).PosDef := by
  rw [coe_innerDual_setOf_posSemidef, mem_interior_innerDual_psd]

private lemma inner_eq_re_trace_mul (A X : Herm) :
    ⟪A, X⟫ = RCLike.re ((A : Matrix ι ι 𝕜) * (X : Matrix ι ι 𝕜)).trace := by
  rw [selfAdjoint.inner_eq_rclike_re_trace_mul, trace_mul_comm]

omit [Fintype ι] in
private lemma coe_slack (A : κ → Herm) (C : Herm) (y : κ → ℝ) :
    ((C - ∑ k, y k • A k : Herm) : Matrix ι ι 𝕜) =
      (C : Matrix ι ι 𝕜) - ∑ k, y k • (A k : Matrix ι ι 𝕜) := by
  simp

omit [Fintype κ] in
/-- The value of the semidefinite program as the value of a conic program. -/
private lemma iInf_innerDual_psd (A : κ → Herm) (C : Herm) (b : κ → ℝ) :
    (⨅ X ∈ {X : Herm | (∀ k, ⟪A k, X⟫ = b k) ∧ X ∈ ProperCone.innerDual (psd ι 𝕜)},
        (⟪C, X⟫ : EReal)) =
      ⨅ X ∈ {X : Matrix ι ι 𝕜 | X.PosSemidef ∧
        ∀ k, RCLike.re ((A k : Matrix ι ι 𝕜) * X).trace = b k},
        (RCLike.re ((C : Matrix ι ι 𝕜) * X).trace : EReal) := by
  simp only [inner_eq_re_trace_mul, mem_innerDual_setOf_posSemidef]
  exact le_antisymm
    (le_iInf₂ fun X hX ↦ iInf₂_le (⟨X, hX.1.isHermitian.isSelfAdjoint⟩ : Herm) ⟨hX.2, hX.1⟩)
    (le_iInf₂ fun X hX ↦ iInf₂_le (X : Matrix ι ι 𝕜) ⟨hX.2, hX.1⟩)

/-- **Strong duality for semidefinite programs, with a strictly feasible primal point.** Let `C` and
all `A k` be Hermitian. If some positive definite `X` satisfies `Re tr (A k * X) = b k` for all `k`,
then the infimum of `Re tr (C * X)` over the positive semidefinite `X` satisfying these constraints
equals the supremum of `b ⬝ᵥ y` over the `y` with `C - ∑ k, y k • A k` positive semidefinite, and
this supremum is attained unless it is `⊥`, that is, unless there is no such `y`. -/
theorem semidefiniteProgramming_duality_of_posDef (hA : ∀ k, (A k).IsHermitian)
    (hC : C.IsHermitian)
    (hslater : ∃ X : Matrix ι ι 𝕜, X.PosDef ∧ ∀ k, RCLike.re (A k * X).trace = b k) :
    (⨅ X ∈ {X : Matrix ι ι 𝕜 | X.PosSemidef ∧ ∀ k, RCLike.re (A k * X).trace = b k},
        (RCLike.re (C * X).trace : EReal)) =
        (⨆ y ∈ {y : κ → ℝ | (C - ∑ k, y k • A k).PosSemidef}, ((b ⬝ᵥ y : ℝ) : EReal)) ∧
      ((⨅ X ∈ {X : Matrix ι ι 𝕜 | X.PosSemidef ∧ ∀ k, RCLike.re (A k * X).trace = b k},
          (RCLike.re (C * X).trace : EReal)) ≠ ⊥ →
        ∃ y : κ → ℝ, (C - ∑ k, y k • A k).PosSemidef ∧ ((b ⬝ᵥ y : ℝ) : EReal) =
          ⨅ X ∈ {X : Matrix ι ι 𝕜 | X.PosSemidef ∧ ∀ k, RCLike.re (A k * X).trace = b k},
            (RCLike.re (C * X).trace : EReal)) := by
  obtain ⟨X₀, hX₀, hX₀b⟩ := hslater
  let A' (k : κ) : Herm := ⟨A k, (hA k).isSelfAdjoint⟩
  let C' : Herm := ⟨C, hC.isSelfAdjoint⟩
  have hint : (⟨X₀, hX₀.isHermitian.isSelfAdjoint⟩ : Herm) ∈
      interior ((ProperCone.innerDual (psd ι 𝕜)).toPointedCone : Set Herm) := by
    rwa [ClosedSubmodule.coe_toSubmodule, mem_interior_innerDual_psd]
  have h := TauCeti.conic_duality_forall_inner_eq_of_mem_intrinsicInterior
    (ProperCone.innerDual (psd ι 𝕜)).toPointedCone A' b C'
    ⟨⟨X₀, hX₀.isHermitian.isSelfAdjoint⟩, interior_subset_intrinsicInterior hint,
      fun k ↦ (inner_eq_re_trace_mul _ _).trans (hX₀b k)⟩
  have hslack (y : κ → ℝ) : C' - ∑ k, y k • A' k ∈
      ProperCone.innerDual ((ProperCone.innerDual (psd ι 𝕜)).toPointedCone : Set Herm) ↔
        (C - ∑ k, y k • A k).PosSemidef := by
    rw [ClosedSubmodule.coe_toSubmodule, mem_innerDual_innerDual_psd, coe_slack]
  simpa only [ProperCone.mem_toPointedCone, iInf_innerDual_psd, hslack] using h

/-- **Strong duality for semidefinite programs, with a strictly feasible dual point.** Let all
`A k` be Hermitian. If some `y` has `C - ∑ k, y k • A k` positive definite, then the infimum of
`Re tr (C * X)` over the positive semidefinite `X` with `Re tr (A k * X) = b k` for all `k` equals
the supremum of `b ⬝ᵥ y` over the `y` with `C - ∑ k, y k • A k` positive semidefinite, and this
infimum is attained unless it is `⊤`, that is, unless there is no such `X`. -/
theorem semidefiniteProgramming_duality_of_posDef_slack (hA : ∀ k, (A k).IsHermitian)
    (hslater : ∃ y : κ → ℝ, (C - ∑ k, y k • A k).PosDef) :
    (⨅ X ∈ {X : Matrix ι ι 𝕜 | X.PosSemidef ∧ ∀ k, RCLike.re (A k * X).trace = b k},
        (RCLike.re (C * X).trace : EReal)) =
        (⨆ y ∈ {y : κ → ℝ | (C - ∑ k, y k • A k).PosSemidef}, ((b ⬝ᵥ y : ℝ) : EReal)) ∧
      ((⨆ y ∈ {y : κ → ℝ | (C - ∑ k, y k • A k).PosSemidef}, ((b ⬝ᵥ y : ℝ) : EReal)) ≠ ⊤ →
        ∃ X : Matrix ι ι 𝕜, X.PosSemidef ∧ (∀ k, RCLike.re (A k * X).trace = b k) ∧
          (RCLike.re (C * X).trace : EReal) =
            ⨅ X ∈ {X : Matrix ι ι 𝕜 | X.PosSemidef ∧ ∀ k, RCLike.re (A k * X).trace = b k},
              (RCLike.re (C * X).trace : EReal)) := by
  obtain ⟨y₀, hy₀⟩ := hslater
  have hC : C.IsHermitian := isHermitian_of_posDef_slack hA hy₀
  let A' (k : κ) : Herm := ⟨A k, (hA k).isSelfAdjoint⟩
  let C' : Herm := ⟨C, hC.isSelfAdjoint⟩
  have h := TauCeti.conic_duality_forall_inner_eq_of_mem_interior_innerDual
    (ProperCone.innerDual (psd ι 𝕜)) A' b C'
    ⟨y₀, mem_interior_innerDual_innerDual_psd.2 ((coe_slack A' C' y₀).symm ▸ hy₀)⟩
  have hslack (y : κ → ℝ) : C' - ∑ k, y k • A' k ∈
      ProperCone.innerDual (ProperCone.innerDual (psd ι 𝕜) : Set Herm) ↔
        (C - ∑ k, y k • A k).PosSemidef :=
    mem_innerDual_innerDual_psd.trans (by rw [coe_slack])
  simp only [iInf_innerDual_psd, hslack] at h
  refine ⟨h.1, fun htop ↦ ?_⟩
  obtain ⟨X, hX, hXb, hXv⟩ := h.2 htop
  exact ⟨X, mem_innerDual_setOf_posSemidef.1 hX,
    fun k ↦ (inner_eq_re_trace_mul (A' k) X).symm.trans (hXb k),
    (congrArg Real.toEReal (inner_eq_re_trace_mul C' X)).symm.trans hXv⟩

end Conic

/-- **Strong duality for semidefinite programs, with strictly feasible primal and dual points.** Let
all `A k` be Hermitian. If some positive definite `X` satisfies `Re tr (A k * X) = b k` for all `k`,
and some `y` has `C - ∑ k, y k • A k` positive definite, then both programs have optimal points `X`
and `y`, with equal objectives and `(C - ∑ k, y k • A k) * X = 0`. -/
theorem semidefiniteProgramming_duality (hA : ∀ k, (A k).IsHermitian)
    (hprimal : ∃ X : Matrix ι ι 𝕜, X.PosDef ∧ ∀ k, RCLike.re (A k * X).trace = b k)
    (hdual : ∃ y : κ → ℝ, (C - ∑ k, y k • A k).PosDef) :
    ∃ (X : Matrix ι ι 𝕜) (y : κ → ℝ), X.PosSemidef ∧ (∀ k, RCLike.re (A k * X).trace = b k) ∧
      (C - ∑ k, y k • A k).PosSemidef ∧ RCLike.re (C * X).trace = b ⬝ᵥ y ∧
      (C - ∑ k, y k • A k) * X = 0 ∧
      IsMinOn (fun X' ↦ RCLike.re (C * X').trace)
        {X' | X'.PosSemidef ∧ ∀ k, RCLike.re (A k * X').trace = b k} X ∧
      IsMaxOn (fun y' ↦ b ⬝ᵥ y') {y' : κ → ℝ | (C - ∑ k, y' k • A k).PosSemidef} y := by
  obtain ⟨X₀, hX₀, hX₀b⟩ := hprimal
  obtain ⟨y₀, hy₀⟩ := hdual
  have hC : C.IsHermitian := isHermitian_of_posDef_slack hA hy₀
  obtain ⟨hval, hdualattain⟩ := semidefiniteProgramming_duality_of_posDef hA hC ⟨X₀, hX₀, hX₀b⟩
  -- The common value lies between the objectives at `y₀` and at `X₀`, hence is finite.
  obtain ⟨y, hy, hyv⟩ := hdualattain <| ne_bot_of_le_ne_bot (EReal.coe_ne_bot (b ⬝ᵥ y₀)) <|
    (le_iSup₂_of_le y₀ hy₀.posSemidef le_rfl).trans hval.ge
  obtain ⟨X, hX, hXb, hXv⟩ := (semidefiniteProgramming_duality_of_posDef_slack hA ⟨y₀, hy₀⟩).2 <|
    ne_top_of_le_ne_top (EReal.coe_ne_top (RCLike.re (C * X₀).trace)) <|
      hval.ge.trans (iInf₂_le X₀ ⟨hX₀.posSemidef, hX₀b⟩)
  have heq : RCLike.re (C * X).trace = b ⬝ᵥ y := EReal.coe_injective (hXv.trans hyv.symm)
  have hslack := (re_trace_mul_eq_dotProduct_iff hX hXb hy).1 heq
  exact ⟨X, y, hX, hXb, hy, heq, hslack, isMinOn_and_isMaxOn_of_slack_mul_eq_zero hX hXb hy hslack⟩

end Matrix
