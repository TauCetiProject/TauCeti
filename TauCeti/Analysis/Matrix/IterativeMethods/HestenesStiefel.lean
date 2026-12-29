/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IterativeMethods.ConjugateGradient
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse

/-!
# The Hestenes–Stiefel recurrence

The conjugate gradient iterates of `Matrix.IsCGIterate` are defined by a minimisation over the
affine Krylov spaces `x₀ + K_k(A, r₀)`, `r₀ = b − A x₀`. This file treats the recurrence of
Hestenes and Stiefel that computes them with one multiplication by `A` per step. Its state is a
triple `(x, r, p)`, the current iterate, its residual and the search direction, started at
`(x₀, r₀, r₀)`, and one step is

* `γ = (r* r) / (p* A p)`, the step size,
* `x' = x + γ p` and `r' = r − γ A p`,
* `p' = r' + ((r'* r') / (r* r)) p`.

For positive definite `A` the recurrence and the minimisation agree at every step
(`Matrix.isCGIterate_iff_eq_fst_hsIterate`). With the convention `0⁻¹ = 0` this needs no stopping
rule: once the residual vanishes, the direction and the step size vanish too, and the state no
longer changes.

The proof is an induction on `k` whose hypothesis is that `x_k` is the `k`-th iterate, that `p_k`
is `A`-orthogonal to `K_k` and satisfies `p_k* r_k = r_k* r_k`, that `K_(k+1)` is spanned by `K_k`
and `p_k`, and that `p_k` vanishes if `r_k` does. No dimension count is needed, so the steps before
and after the solution is reached are treated alike.

## Main definitions

* `Matrix.hsStepSize A s`: the step size `γ` at the state `s = (x, r, p)`.
* `Matrix.hsStep A s`: the state after one step from `s`.
* `Matrix.hsIterate A b x₀ k`: the state after `k` steps from `(x₀, b − A x₀, b − A x₀)`.

## Main results

* `Matrix.residual_hsIterate`: the second component of the state is the residual of the first, for
  every matrix `A`.
* `Matrix.isCGIterate_fst_hsIterate`, `Matrix.isCGIterate_iff_eq_fst_hsIterate`: for positive
  definite `A`, the first component of `hsIterate A b x₀ k` is the `k`-th conjugate gradient
  iterate.
* `Matrix.krylov_succ_eq_sup_span_direction_hsIterate`,
  `Matrix.star_direction_dotProduct_mulVec_direction_hsIterate_eq_zero`: each direction `p_k`
  extends `K_k(A, r₀)` to `K_(k+1)(A, r₀)`, and the directions are mutually `A`-conjugate.
* `Matrix.krylov_eq_span_residual`: the residuals of the first `k` conjugate gradient iterates span
  `K_k(A, r₀)`.
* `Matrix.energyNorm_fst_hsIterate_sq_sub_sq`: the `k`-th step lowers the squared energy norm of the
  error by `γ_k r_k* r_k`.
* `Matrix.hsStepSize_hsIterate_pos_iff`: the step size is a positive real number exactly as long as
  the solution has not been reached.
* `Matrix.hsIterate_eq_of_finrank_le`: from the grade of `r₀` on, the state is `(A⁻¹ b, 0, 0)`.

## References

* M. R. Hestenes, E. Stiefel, *Methods of conjugate gradients for solving linear systems*,
  J. Res. Nat. Bur. Standards 49 (1952), 409–436: the recurrence, and Theorem 6:1 and (6:1),
  p. 416 (the decrease of the energy norm).
* G. Meurant, Z. Strakoš, *The Lanczos and conjugate gradient algorithms in finite precision
  arithmetic*, Acta Numerica 15 (2006), 471–542, (3.6), p. 491.
-/

public section

open Submodule RCLike
open scoped ComplexOrder

namespace Matrix

variable {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜]

/-! ### The recurrence -/

/-- The step size `γ = (r* r) (p* A p)⁻¹` of the Hestenes–Stiefel recurrence at the state
`(x, r, p)`, with `0⁻¹ = 0`. -/
def hsStepSize (A : Matrix ι ι 𝕜) (s : (ι → 𝕜) × (ι → 𝕜) × (ι → 𝕜)) : 𝕜 :=
  (star s.2.1 ⬝ᵥ s.2.1) * (star s.2.2 ⬝ᵥ (A *ᵥ s.2.2))⁻¹

/-- One step of the Hestenes–Stiefel recurrence on the state `(x, r, p)` of iterate, residual and
direction: `x' = x + γ p`, `r' = r − γ A p` and `p' = r' + (r'* r') (r* r)⁻¹ p`, where `γ` is the
step size `Matrix.hsStepSize A (x, r, p)`. -/
def hsStep (A : Matrix ι ι 𝕜) (s : (ι → 𝕜) × (ι → 𝕜) × (ι → 𝕜)) :
    (ι → 𝕜) × (ι → 𝕜) × (ι → 𝕜) :=
  let r' := s.2.1 - hsStepSize A s • (A *ᵥ s.2.2)
  (s.1 + hsStepSize A s • s.2.2, r',
    r' + ((star r' ⬝ᵥ r') * (star s.2.1 ⬝ᵥ s.2.1)⁻¹) • s.2.2)

/-- The state of the Hestenes–Stiefel recurrence for `A x = b` after `k` steps from the state
`(x₀, b − A x₀, b − A x₀)`. -/
def hsIterate (A : Matrix ι ι 𝕜) (b x₀ : ι → 𝕜) (k : ℕ) : (ι → 𝕜) × (ι → 𝕜) × (ι → 𝕜) :=
  (hsStep A)^[k] (x₀, b - A *ᵥ x₀, b - A *ᵥ x₀)

section Recurrence

variable (A : Matrix ι ι 𝕜) (b x₀ : ι → 𝕜) (k : ℕ) (s : (ι → 𝕜) × (ι → 𝕜) × (ι → 𝕜))

/-- The defining formula of `Matrix.hsStepSize`. -/
theorem hsStepSize_def :
    hsStepSize A s = (star s.2.1 ⬝ᵥ s.2.1) * (star s.2.2 ⬝ᵥ (A *ᵥ s.2.2))⁻¹ :=
  (rfl)

/-- The iterate after one step is `x + γ p`. -/
theorem fst_hsStep : (hsStep A s).1 = s.1 + hsStepSize A s • s.2.2 :=
  (rfl)

/-- The residual after one step is `r − γ A p`. -/
theorem residual_hsStep : (hsStep A s).2.1 = s.2.1 - hsStepSize A s • (A *ᵥ s.2.2) :=
  (rfl)

/-- The direction after one step is `r' + (r'* r') (r* r)⁻¹ p`, where `r'` is the new residual. -/
theorem direction_hsStep : (hsStep A s).2.2 = (hsStep A s).2.1 +
    ((star (hsStep A s).2.1 ⬝ᵥ (hsStep A s).2.1) * (star s.2.1 ⬝ᵥ s.2.1)⁻¹) • s.2.2 :=
  (rfl)

/-- A state with residual and direction zero does not change. -/
@[simp]
theorem hsStep_mk_zero_zero (x : ι → 𝕜) : hsStep A (x, 0, 0) = (x, 0, 0) := by
  simp [hsStep]

/-- The recurrence starts at `(x₀, b − A x₀, b − A x₀)`. -/
@[simp]
theorem hsIterate_zero : hsIterate A b x₀ 0 = (x₀, b - A *ᵥ x₀, b - A *ᵥ x₀) :=
  (rfl)

/-- The state after `k + 1` steps is one step from the state after `k` steps. -/
theorem hsIterate_succ : hsIterate A b x₀ (k + 1) = hsStep A (hsIterate A b x₀ k) :=
  Function.iterate_succ_apply' _ _ _

/-- The second component of the state is the residual `b − A x` of the first component `x`. This
holds for every matrix `A`. -/
theorem residual_hsIterate :
    (hsIterate A b x₀ k).2.1 = b - A *ᵥ (hsIterate A b x₀ k).1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [hsIterate_succ, residual_hsStep, fst_hsStep, ih, mulVec_add, mulVec_smul, sub_sub]

end Recurrence

/-! ### Agreement with the conjugate gradient iterates -/

variable {A : Matrix ι ι 𝕜}

/-- If `p* r = r* r`, the step size `γ` at `(x, r, p)` satisfies `γ (p* A p) = r* r`, also when
`p = 0`. -/
private theorem hsStepSize_mul_eq (hA : A.PosDef) {s : (ι → 𝕜) × (ι → 𝕜) × (ι → 𝕜)}
    (hs : star s.2.2 ⬝ᵥ s.2.1 = star s.2.1 ⬝ᵥ s.2.1) :
    hsStepSize A s * (star s.2.2 ⬝ᵥ (A *ᵥ s.2.2)) = star s.2.1 ⬝ᵥ s.2.1 := by
  by_cases hp : s.2.2 = 0
  · rw [← hs, hp]
    simp
  · rw [hsStepSize_def]
    exact inv_mul_cancel_right₀ (hA.dotProduct_mulVec_pos hp).ne' _

/-- For positive semidefinite `A`, the step size is a nonnegative real number at every state. -/
theorem PosSemidef.hsStepSize_nonneg (hA : A.PosSemidef) (s : (ι → 𝕜) × (ι → 𝕜) × (ι → 𝕜)) :
    0 ≤ hsStepSize A s := by
  rw [hsStepSize_def]
  exact mul_nonneg (dotProduct_star_self_nonneg _) (inv_nonneg.2 (hA.dotProduct_mulVec_nonneg _))

variable [DecidableEq ι] {b x₀ x : ι → 𝕜} {k : ℕ}

/-- The induction hypothesis on the state `s = (x, r, p)` after `k` steps. -/
private structure IsHSState (A : Matrix ι ι 𝕜) (b x₀ : ι → 𝕜) (k : ℕ)
    (s : (ι → 𝕜) × (ι → 𝕜) × (ι → 𝕜)) : Prop where
  isCGIterate : IsCGIterate A b x₀ k s.1
  residual_eq : s.2.1 = b - A *ᵥ s.1
  star_dotProduct_mulVec_eq_zero :
    ∀ v ∈ krylov A (b - A *ᵥ x₀) k, star v ⬝ᵥ (A *ᵥ s.2.2) = 0
  star_dotProduct_eq : star s.2.2 ⬝ᵥ s.2.1 = star s.2.1 ⬝ᵥ s.2.1
  krylov_succ_eq : krylov A (b - A *ᵥ x₀) (k + 1) = krylov A (b - A *ᵥ x₀) k ⊔ 𝕜 ∙ s.2.2
  eq_zero : s.2.1 = 0 → s.2.2 = 0

namespace IsHSState

variable {s : (ι → 𝕜) × (ι → 𝕜) × (ι → 𝕜)}

private theorem direction_mem (hs : IsHSState A b x₀ k s) :
    s.2.2 ∈ krylov A (b - A *ᵥ x₀) (k + 1) :=
  hs.krylov_succ_eq ▸ mem_sup_right (mem_span_singleton_self _)

private theorem residual_mem (hs : IsHSState A b x₀ k s) :
    s.2.1 ∈ krylov A (b - A *ᵥ x₀) (k + 1) :=
  hs.residual_eq ▸ hs.isCGIterate.residual_mem_krylov

private theorem hsStepSize_ne_zero (hA : A.PosDef) (hs : IsHSState A b x₀ k s)
    (hr : s.2.1 ≠ 0) : hsStepSize A s ≠ 0 := fun h ↦ hr <| by
  rw [← dotProduct_star_self_eq_zero, ← hsStepSize_mul_eq hA hs.star_dotProduct_eq, h, zero_mul]

/-- The new residual is orthogonal to `K_(k+1)`. -/
private theorem star_dotProduct_residual_hsStep_eq_zero (hA : A.PosDef) (hs : IsHSState A b x₀ k s)
    {v : ι → 𝕜} (hv : v ∈ krylov A (b - A *ᵥ x₀) (k + 1)) :
    star v ⬝ᵥ (hsStep A s).2.1 = 0 := by
  rw [hs.krylov_succ_eq] at hv
  refine star_dotProduct_eq_zero_of_mem_sup_span (fun u hu ↦ ?_)
    (Set.forall_mem_singleton.2 ?_) hv
  · rw [residual_hsStep, dotProduct_sub, dotProduct_smul, hs.star_dotProduct_mulVec_eq_zero u hu,
      hs.residual_eq, hs.isCGIterate.star_dotProduct_residual_eq_zero hA hu, smul_zero, sub_zero]
  · rw [residual_hsStep, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      hsStepSize_mul_eq hA hs.star_dotProduct_eq, hs.star_dotProduct_eq, sub_self]

/-- The new direction is `A`-orthogonal to the old one. -/
private theorem star_direction_dotProduct_mulVec_direction_hsStep (hA : A.PosDef)
    (hs : IsHSState A b x₀ k s) :
    star s.2.2 ⬝ᵥ (A *ᵥ (hsStep A s).2.2) = 0 := by
  by_cases hr : s.2.1 = 0
  · simp [hs.eq_zero hr]
  have hrr : star s.2.1 ⬝ᵥ s.2.1 ≠ 0 := dotProduct_star_self_eq_zero.not.2 hr
  refine (mul_eq_zero_iff_left (hs.hsStepSize_ne_zero hA hr)).1 ?_
  -- `γ` is real and `r* r' = 0`, so `r'* r' = (r − γ A p)* r' = −γ p* A r'`
  have hγ : star (hsStepSize A s) = hsStepSize A s :=
    (hA.posSemidef.hsStepSize_nonneg s).isSelfAdjoint
  have hr' : star (hsStep A s).2.1 ⬝ᵥ (hsStep A s).2.1 =
      -(hsStepSize A s * (star s.2.2 ⬝ᵥ (A *ᵥ (hsStep A s).2.1))) := by
    nth_rw 1 [residual_hsStep]
    rw [star_sub, sub_dotProduct, hs.star_dotProduct_residual_hsStep_eq_zero hA hs.residual_mem,
      zero_sub, star_smul, smul_dotProduct, hγ, star_mulVec, hA.isHermitian.eq,
      ← dotProduct_mulVec, smul_eq_mul]
  rw [direction_hsStep, mulVec_add, dotProduct_add, mulVec_smul, dotProduct_smul, smul_eq_mul,
    mul_add, mul_left_comm, hsStepSize_mul_eq hA hs.star_dotProduct_eq, inv_mul_cancel_right₀ hrr,
    hr', add_neg_cancel]

/-- `K_(k+2)` is spanned by `K_(k+1)` and the new direction. -/
private theorem krylov_succ_succ_eq (hA : A.PosDef) (hs : IsHSState A b x₀ k s) :
    krylov A (b - A *ᵥ x₀) (k + 1 + 1) =
      krylov A (b - A *ᵥ x₀) (k + 1) ⊔ 𝕜 ∙ (hsStep A s).2.2 := by
  have hmono := krylov_mono A (b - A *ᵥ x₀) (k + 1).le_succ
  have hp := hs.direction_mem
  have hr := hs.residual_mem
  refine le_antisymm ?_ (sup_le hmono ((span_singleton_le_iff_mem _ _).2 ?_))
  · by_cases hr0 : s.2.1 = 0
    · -- the direction is zero too, so the Krylov spaces have stopped growing at `k`
      have h : krylov A (b - A *ᵥ x₀) (k + 1) = krylov A (b - A *ᵥ x₀) k := by
        simpa [hs.eq_zero hr0] using hs.krylov_succ_eq
      rw [krylov_eq_of_krylov_succ_eq h (k.le_add_right 2), ← h]
      exact le_sup_left
    · -- `A p` is a combination of `r`, `p` and the new direction
      have hAp : A *ᵥ s.2.2 ∈ krylov A (b - A *ᵥ x₀) (k + 1) ⊔ 𝕜 ∙ (hsStep A s).2.2 := by
        rw [← Submodule.smul_mem_iff _ (hs.hsStepSize_ne_zero hA hr0)]
        have h : hsStepSize A s • (A *ᵥ s.2.2) =
            s.2.1 + ((star (hsStep A s).2.1 ⬝ᵥ (hsStep A s).2.1) *
              (star s.2.1 ⬝ᵥ s.2.1)⁻¹) • s.2.2 - (hsStep A s).2.2 := by
          rw [direction_hsStep, residual_hsStep]
          abel
        rw [h]
        exact sub_mem (mem_sup_left (add_mem hr (Submodule.smul_mem _ _ hp)))
          (mem_sup_right (mem_span_singleton_self _))
      rw [krylov_succ A _ (k + 1)]
      refine sup_le le_sup_left ((span_singleton_le_iff_mem _ _).2 ?_)
      have hk : A ^ k *ᵥ (b - A *ᵥ x₀) ∈ krylov A (b - A *ᵥ x₀) k ⊔ 𝕜 ∙ s.2.2 :=
        hs.krylov_succ_eq ▸ pow_mulVec_mem_krylov k.lt_succ_self
      obtain ⟨u, hu, _, hc, huc⟩ := mem_sup.1 hk
      obtain ⟨c, rfl⟩ := mem_span_singleton.1 hc
      rw [pow_succ', ← mulVec_mulVec, ← huc, mulVec_add, mulVec_smul]
      exact add_mem (mem_sup_left (mulVec_mem_krylov_succ hu)) (Submodule.smul_mem _ _ hAp)
  · rw [direction_hsStep, residual_hsStep]
    exact add_mem (sub_mem (hmono hr) (Submodule.smul_mem _ _ (mulVec_mem_krylov_succ hp)))
      (Submodule.smul_mem _ _ (hmono hp))

/-- The induction step. -/
private theorem succ (hA : A.PosDef) (hs : IsHSState A b x₀ k s) :
    IsHSState A b x₀ (k + 1) (hsStep A s) := by
  have hres : (hsStep A s).2.1 = b - A *ᵥ (hsStep A s).1 := by
    rw [residual_hsStep, fst_hsStep, hs.residual_eq, mulVec_add, mulVec_smul, sub_sub]
  refine ⟨(isCGIterate_iff hA).2 ⟨?_, fun v hv ↦ ?_⟩, hres, fun v hv ↦ ?_, ?_,
    hs.krylov_succ_succ_eq hA, fun h ↦ ?_⟩
  · rw [fst_hsStep, add_sub_right_comm]
    exact add_mem (krylov_mono _ _ k.le_succ hs.isCGIterate.sub_mem_krylov)
      (Submodule.smul_mem _ _ hs.direction_mem)
  · rw [← hres]
    exact hs.star_dotProduct_residual_hsStep_eq_zero hA hv
  · rw [hs.krylov_succ_eq] at hv
    refine star_dotProduct_eq_zero_of_mem_sup_span (fun u hu ↦ ?_)
      (Set.forall_mem_singleton.2 (hs.star_direction_dotProduct_mulVec_direction_hsStep hA)) hv
    -- `u* A r' = (A u)* r' = 0`, as `A u` lies in `K_(k+1)`
    have h : star u ⬝ᵥ (A *ᵥ (hsStep A s).2.1) = 0 := by
      have h := hs.star_dotProduct_residual_hsStep_eq_zero hA (mulVec_mem_krylov_succ hu)
      rwa [star_mulVec, hA.isHermitian.eq, ← dotProduct_mulVec] at h
    rw [direction_hsStep, mulVec_add, dotProduct_add, h, mulVec_smul, dotProduct_smul,
      hs.star_dotProduct_mulVec_eq_zero u hu, smul_zero, add_zero]
  · nth_rw 1 [direction_hsStep]
    rw [star_add, add_dotProduct, star_smul, smul_dotProduct,
      hs.star_dotProduct_residual_hsStep_eq_zero hA hs.direction_mem, smul_zero, add_zero]
  · rw [direction_hsStep, h]
    simp

end IsHSState

/-- The induction hypothesis holds at every step. -/
private theorem isHSState_hsIterate (hA : A.PosDef) (b x₀ : ι → 𝕜) (k : ℕ) :
    IsHSState A b x₀ k (hsIterate A b x₀ k) := by
  induction k with
  | zero =>
    rw [hsIterate_zero]
    exact ⟨isCGIterate_zero_iff.2 rfl, rfl, by simp, rfl, by simp, id⟩
  | succ k ih => exact hsIterate_succ A b x₀ k ▸ ih.succ hA

/-- **The Hestenes–Stiefel recurrence computes the conjugate gradient iterates.** For positive
definite `A` and every `k`, the first component of the `k`-th state is the `k`-th conjugate
gradient iterate, also for `k` beyond the step at which the solution is reached. -/
theorem isCGIterate_fst_hsIterate (hA : A.PosDef) (b x₀ : ι → 𝕜) (k : ℕ) :
    IsCGIterate A b x₀ k (hsIterate A b x₀ k).1 :=
  (isHSState_hsIterate hA b x₀ k).isCGIterate

/-- For positive definite `A`, `x` is the `k`-th conjugate gradient iterate if and only if it is
the first component of the `k`-th state of the Hestenes–Stiefel recurrence. -/
theorem isCGIterate_iff_eq_fst_hsIterate (hA : A.PosDef) :
    IsCGIterate A b x₀ k x ↔ x = (hsIterate A b x₀ k).1 :=
  ⟨fun hx ↦ hx.unique hA (isCGIterate_fst_hsIterate hA b x₀ k),
    fun hx ↦ hx ▸ isCGIterate_fst_hsIterate hA b x₀ k⟩

/-! ### The search directions -/

/-- For positive definite `A`, the Krylov space `K_(k+1)(A, r₀)` is spanned by `K_k(A, r₀)` and the
direction `p_k`. -/
theorem krylov_succ_eq_sup_span_direction_hsIterate (hA : A.PosDef) (b x₀ : ι → 𝕜) (k : ℕ) :
    krylov A (b - A *ᵥ x₀) (k + 1) =
      krylov A (b - A *ᵥ x₀) k ⊔ 𝕜 ∙ (hsIterate A b x₀ k).2.2 :=
  (isHSState_hsIterate hA b x₀ k).krylov_succ_eq

/-- The direction `p_k` differs from the residual `r_k` by an element of `K_k(A, r₀)`. -/
private theorem direction_sub_residual_hsIterate_mem_krylov (hA : A.PosDef) (b x₀ : ι → 𝕜) (k : ℕ) :
    (hsIterate A b x₀ k).2.2 - (hsIterate A b x₀ k).2.1 ∈ krylov A (b - A *ᵥ x₀) k := by
  cases k with
  | zero => simp
  | succ k =>
    rw [hsIterate_succ, direction_hsStep, add_sub_cancel_left]
    exact smul_mem _ _ (isHSState_hsIterate hA b x₀ k).direction_mem

/-- **The residuals span the Krylov spaces.** For positive definite `A`, the Krylov space
`K_k(A, b − A x₀)` is spanned by the residuals `b − A x i` of the first `k` conjugate gradient
iterates. By `Matrix.star_residual_dotProduct_residual_eq_zero` they are mutually orthogonal. -/
theorem krylov_eq_span_residual (hA : A.PosDef) {x : ℕ → ι → 𝕜}
    (hx : ∀ i, IsCGIterate A b x₀ i (x i)) (k : ℕ) :
    krylov A (b - A *ᵥ x₀) k = span 𝕜 ((fun i ↦ b - A *ᵥ x i) '' Set.Iio k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hr : (hsIterate A b x₀ k).2.1 = b - A *ᵥ x k := by
      rw [residual_hsIterate, (isCGIterate_iff_eq_fst_hsIterate hA).1 (hx k)]
    have hp := direction_sub_residual_hsIterate_mem_krylov hA b x₀ k
    rw [hr] at hp
    rw [krylov_succ_eq_sup_span_direction_hsIterate hA, ← Order.succ_eq_add_one,
      Order.Iio_succ_eq_insert, Set.image_insert_eq, span_insert, ← ih, sup_comm]
    refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right) <;>
      rw [span_singleton_le_iff_mem]
    · rw [← sub_add_cancel (hsIterate A b x₀ k).2.2 (b - A *ᵥ x k)]
      exact add_mem (mem_sup_right hp) (mem_sup_left (mem_span_singleton_self _))
    · rw [← sub_sub_cancel (hsIterate A b x₀ k).2.2 (b - A *ᵥ x k)]
      exact sub_mem (mem_sup_left (mem_span_singleton_self _)) (mem_sup_right hp)

/-- For positive definite `A`, the direction `p_k` is `A`-orthogonal to `K_k(A, r₀)`. -/
theorem star_dotProduct_mulVec_direction_hsIterate_eq_zero (hA : A.PosDef) {v : ι → 𝕜}
    (hv : v ∈ krylov A (b - A *ᵥ x₀) k) :
    star v ⬝ᵥ (A *ᵥ (hsIterate A b x₀ k).2.2) = 0 :=
  (isHSState_hsIterate hA b x₀ k).star_dotProduct_mulVec_eq_zero v hv

omit [DecidableEq ι] in
/-- **Conjugacy of the directions.** For positive definite `A`, distinct directions `p_i` and `p_j`
of the Hestenes–Stiefel recurrence are `A`-conjugate. -/
theorem star_direction_dotProduct_mulVec_direction_hsIterate_eq_zero (hA : A.PosDef) (b x₀ : ι → 𝕜)
    {i j : ℕ} (hij : i ≠ j) :
    star (hsIterate A b x₀ i).2.2 ⬝ᵥ (A *ᵥ (hsIterate A b x₀ j).2.2) = 0 := by
  classical
  have key {i j : ℕ} (hij : i < j) :
      star (hsIterate A b x₀ i).2.2 ⬝ᵥ (A *ᵥ (hsIterate A b x₀ j).2.2) = 0 :=
    star_dotProduct_mulVec_direction_hsIterate_eq_zero hA
      (krylov_mono _ _ hij (isHSState_hsIterate hA b x₀ i).direction_mem)
  rcases hij.lt_or_gt with h | h
  · exact key h
  · rw [← hA.isHermitian.star_dotProduct_mulVec_comm, key h, star_zero]

omit [DecidableEq ι] in
/-- For positive definite `A`, the direction and the residual of each state satisfy
`p_k* r_k = r_k* r_k`. So the step size is also `(p_k* r_k) (p_k* A p_k)⁻¹`, the exact line search
along `p_k`. -/
theorem star_direction_dotProduct_residual_hsIterate (hA : A.PosDef) (b x₀ : ι → 𝕜) (k : ℕ) :
    star (hsIterate A b x₀ k).2.2 ⬝ᵥ (hsIterate A b x₀ k).2.1 =
      star (hsIterate A b x₀ k).2.1 ⬝ᵥ (hsIterate A b x₀ k).2.1 := by
  classical
  exact (isHSState_hsIterate hA b x₀ k).star_dotProduct_eq

/-! ### The energy norm of the error -/

/-- **Decrease of the error** (Hestenes–Stiefel, Theorem 6:1). For positive definite `A`, the
`k`-th step of the recurrence lowers the squared energy norm of the error by `γ_k r_k* r_k`. -/
theorem energyNorm_fst_hsIterate_sq_sub_sq (hA : A.PosDef) (b x₀ : ι → 𝕜) (k : ℕ) :
    energyNorm A ((hsIterate A b x₀ k).1 - A⁻¹ *ᵥ b) ^ 2 -
        energyNorm A ((hsIterate A b x₀ (k + 1)).1 - A⁻¹ *ᵥ b) ^ 2 =
      re (hsStepSize A (hsIterate A b x₀ k) *
        (star (hsIterate A b x₀ k).2.1 ⬝ᵥ (hsIterate A b x₀ k).2.1)) := by
  have hs := isHSState_hsIterate hA b x₀ k
  set s := hsIterate A b x₀ k
  have hγ : star (hsStepSize A s) = hsStepSize A s :=
    (hA.posSemidef.hsStepSize_nonneg s).isSelfAdjoint
  have hstep : s.1 - (hsStep A s).1 = -(hsStepSize A s • s.2.2) := by
    rw [fst_hsStep, sub_add_cancel_left]
  have hs' := hs.succ hA
  -- the step is `A`-orthogonal to the new error, as `A (x' − A⁻¹ b) = −r'`
  have horth : star (s.1 - (hsStep A s).1) ⬝ᵥ (A *ᵥ ((hsStep A s).1 - A⁻¹ *ᵥ b)) = 0 := by
    rw [mulVec_sub_nonsing_inv_mulVec hA.isUnit, ← hs'.residual_eq, hstep, dotProduct_neg,
      star_neg, neg_dotProduct, star_smul, smul_dotProduct,
      hs.star_dotProduct_residual_hsStep_eq_zero hA hs.direction_mem, smul_zero, neg_zero, neg_zero]
  rw [hsIterate_succ, hA.posSemidef.energyNorm_sub_sq_of_star_dotProduct_mulVec_eq_zero horth,
    add_sub_cancel_left, hstep, energyNorm_neg, hA.posSemidef.energyNorm_sq, mulVec_smul,
    star_smul, smul_dotProduct, dotProduct_smul, hγ, smul_eq_mul, smul_eq_mul,
    hsStepSize_mul_eq hA hs.star_dotProduct_eq]

/-! ### Termination -/

/-- For invertible `A`, the residual of a state vanishes if and only if its iterate is the solution
`A⁻¹ b`. -/
theorem residual_hsIterate_eq_zero_iff (hA : IsUnit A) :
    (hsIterate A b x₀ k).2.1 = 0 ↔ (hsIterate A b x₀ k).1 = A⁻¹ *ᵥ b := by
  rw [residual_hsIterate, ← neg_eq_zero, ← mulVec_sub_nonsing_inv_mulVec hA,
    ← sub_eq_zero (b := A⁻¹ *ᵥ b)]
  exact (mulVec_injective_iff_isUnit.2 hA).eq_iff' (mulVec_zero A)

/-- For positive definite `A`, the direction of a state vanishes if and only if its iterate is the
solution `A⁻¹ b`. -/
theorem direction_hsIterate_eq_zero_iff (hA : A.PosDef) :
    (hsIterate A b x₀ k).2.2 = 0 ↔ (hsIterate A b x₀ k).1 = A⁻¹ *ᵥ b := by
  rw [← residual_hsIterate_eq_zero_iff hA.isUnit]
  refine ⟨fun h ↦ ?_, (isHSState_hsIterate hA b x₀ k).eq_zero⟩
  rw [← dotProduct_star_self_eq_zero, ← star_direction_dotProduct_residual_hsIterate hA, h,
    star_zero, zero_dotProduct]

/-- For positive definite `A`, the step size of the recurrence is a positive real number if and
only if the solution `A⁻¹ b` has not been reached. -/
theorem hsStepSize_hsIterate_pos_iff (hA : A.PosDef) :
    0 < hsStepSize A (hsIterate A b x₀ k) ↔ (hsIterate A b x₀ k).1 ≠ A⁻¹ *ᵥ b := by
  rw [ne_eq, ← residual_hsIterate_eq_zero_iff hA.isUnit]
  refine ⟨fun h hr ↦ h.ne' (by simp [hsStepSize_def, hr]), fun hr ↦ ?_⟩
  exact (hA.posSemidef.hsStepSize_nonneg _).lt_of_ne'
    ((isHSState_hsIterate hA b x₀ k).hsStepSize_ne_zero hA hr)

/-- For positive definite `A`, once `k` reaches the grade of the initial residual `r₀ = b − A x₀`,
the dimension of `K_n(A, r₀)` for `n` the size of `A`, the state of the recurrence is
`(A⁻¹ b, 0, 0)`. -/
theorem hsIterate_eq_of_finrank_le (hA : A.PosDef)
    (hk : Module.finrank 𝕜 (krylov A (b - A *ᵥ x₀) (Fintype.card ι)) ≤ k) :
    hsIterate A b x₀ k = (A⁻¹ *ᵥ b, 0, 0) := by
  have h := (isCGIterate_fst_hsIterate hA b x₀ k).eq_of_finrank_le hA hk
  exact Prod.ext h (Prod.ext ((residual_hsIterate_eq_zero_iff hA.isUnit).2 h)
    ((direction_hsIterate_eq_zero_iff hA).2 h))

end Matrix
