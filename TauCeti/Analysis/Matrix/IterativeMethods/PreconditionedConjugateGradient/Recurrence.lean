/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IterativeMethods.HestenesStiefel
public import TauCeti.Analysis.Matrix.IterativeMethods.PreconditionedConjugateGradient
import Mathlib.Analysis.Matrix.Order
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse

/-!
# The preconditioned conjugate gradient recurrence

The preconditioned conjugate gradient iterates of `Matrix.IsPCGIterate` are defined by a
minimisation over the affine Krylov spaces `x₀ + K_k(M⁻¹ A, M⁻¹ r₀)`, `r₀ = b − A x₀`. This file
treats the recurrence that computes them with one multiplication by `A` and one solve with the
preconditioner `M` per step. Its state is a triple `(x, r, p)`, the current iterate, its residual
and the search direction, started at `(x₀, r₀, M⁻¹ r₀)`, and one step is

* `α = (r* M⁻¹ r) / (p* A p)`, the step size,
* `x' = x + α p` and `r' = r − α A p`,
* `p' = M⁻¹ r' + ((r'* M⁻¹ r') / (r* M⁻¹ r)) p`.

With `M = 1` this is the Hestenes–Stiefel recurrence `Matrix.hsStep` (`Matrix.pcgStep_one`). If
`M = C Cᴴ`, the change of variables `(x, r, p) ↦ (Cᴴ x, C⁻¹ r, Cᴴ p)` carries each step to a
Hestenes–Stiefel step for the transformed matrix `C⁻¹ A C⁻ᴴ` (`Matrix.pcgStep_eq_hsStep`), and so
the whole recurrence to the Hestenes–Stiefel recurrence for `(C⁻¹ A C⁻ᴴ) u = C⁻¹ b` from `Cᴴ x₀`
(`Matrix.pcgIterate_eq_hsIterate`). This holds for all `A` and `C`: with the convention `0⁻¹ = 0`
the zero denominators on both sides agree, so no stopping rule is needed, and for singular `C`
both sides stand still.

For positive definite `A` and `M`, factoring `M = C Cᴴ` combines this with the agreement of the
Hestenes–Stiefel recurrence and the conjugate gradient iterates
(`Matrix.isCGIterate_fst_hsIterate`) and with the transformation of preconditioned iterates
(`Matrix.isPCGIterate_iff_isCGIterate`): the recurrence computes the preconditioned iterates
(`Matrix.pcgIterate_spec`).

## Main definitions

* `Matrix.pcgStepSize A M s`: the step size `α` at the state `s = (x, r, p)`.
* `Matrix.pcgStep A M s`: the state after one step from `s`.
* `Matrix.pcgIterate A M b x₀ k`: the state after `k` steps from `(x₀, b − A x₀, M⁻¹ (b − A x₀))`.

## Main results

* `Matrix.residual_pcgIterate`: the second component of the state is the residual of the first, for
  all matrices `A` and `M`.
* `Matrix.pcgStep_one`, `Matrix.pcgIterate_one`: with `M = 1` the recurrence is the
  Hestenes–Stiefel recurrence.
* `Matrix.pcgStep_eq_hsStep`, `Matrix.pcgIterate_eq_hsIterate`: if `M = C Cᴴ`, the change of
  variables `(x, r, p) ↦ (Cᴴ x, C⁻¹ r, Cᴴ p)` carries the recurrence to the
  Hestenes–Stiefel recurrence for `(C⁻¹ A C⁻ᴴ) u = C⁻¹ b` from `Cᴴ x₀`.
* `Matrix.pcgIterate_spec`, `Matrix.isPCGIterate_iff_eq_fst_pcgIterate`: for positive definite `A`
  and `M`, the first component of `pcgIterate A M b x₀ k` is the `k`-th preconditioned conjugate
  gradient iterate.

## References

* Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd ed., SIAM, 2003, §9.2.1,
  Algorithms 9.1–9.2, pp. 276–278.
* W. Hackbusch, *Iterative Solution of Large Sparse Systems of Equations*, second edition,
  Applied Mathematical Sciences 95, Springer, 2016, (10.23), p. 242.
-/

public section

open scoped ComplexOrder

namespace Matrix

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]

/-! ### The recurrence -/

/-- The step size `α = (r* M⁻¹ r) (p* A p)⁻¹` of the preconditioned conjugate gradient recurrence
at the state `(x, r, p)`, with `0⁻¹ = 0`. -/
noncomputable def pcgStepSize (A M : Matrix ι ι 𝕜) (s : (ι → 𝕜) × (ι → 𝕜) × (ι → 𝕜)) : 𝕜 :=
  (star s.2.1 ⬝ᵥ (M⁻¹ *ᵥ s.2.1)) * (star s.2.2 ⬝ᵥ (A *ᵥ s.2.2))⁻¹

/-- One step of the preconditioned conjugate gradient recurrence on the state `(x, r, p)` of
iterate, residual and direction: `x' = x + α p`, `r' = r − α A p` and
`p' = M⁻¹ r' + (r'* M⁻¹ r') (r* M⁻¹ r)⁻¹ p`, where `α` is the step size
`Matrix.pcgStepSize A M (x, r, p)`. -/
noncomputable def pcgStep (A M : Matrix ι ι 𝕜) (s : (ι → 𝕜) × (ι → 𝕜) × (ι → 𝕜)) :
    (ι → 𝕜) × (ι → 𝕜) × (ι → 𝕜) :=
  let r' := s.2.1 - pcgStepSize A M s • (A *ᵥ s.2.2)
  (s.1 + pcgStepSize A M s • s.2.2, r',
    M⁻¹ *ᵥ r' + ((star r' ⬝ᵥ (M⁻¹ *ᵥ r')) * (star s.2.1 ⬝ᵥ (M⁻¹ *ᵥ s.2.1))⁻¹) • s.2.2)

/-- The state of the preconditioned conjugate gradient recurrence for `A x = b` with
preconditioner `M` after `k` steps from the state `(x₀, b − A x₀, M⁻¹ (b − A x₀))`. -/
noncomputable def pcgIterate (A M : Matrix ι ι 𝕜) (b x₀ : ι → 𝕜) (k : ℕ) :
    (ι → 𝕜) × (ι → 𝕜) × (ι → 𝕜) :=
  (pcgStep A M)^[k] (x₀, b - A *ᵥ x₀, M⁻¹ *ᵥ (b - A *ᵥ x₀))

section Recurrence

variable (A M : Matrix ι ι 𝕜) (b x₀ : ι → 𝕜) (k : ℕ) (s : (ι → 𝕜) × (ι → 𝕜) × (ι → 𝕜))

/-- The defining formula of `Matrix.pcgStepSize`. -/
theorem pcgStepSize_def :
    pcgStepSize A M s = (star s.2.1 ⬝ᵥ (M⁻¹ *ᵥ s.2.1)) * (star s.2.2 ⬝ᵥ (A *ᵥ s.2.2))⁻¹ :=
  (rfl)

/-- The iterate after one step is `x + α p`. -/
theorem fst_pcgStep : (pcgStep A M s).1 = s.1 + pcgStepSize A M s • s.2.2 :=
  (rfl)

/-- The residual after one step is `r − α A p`. -/
theorem residual_pcgStep : (pcgStep A M s).2.1 = s.2.1 - pcgStepSize A M s • (A *ᵥ s.2.2) :=
  (rfl)

/-- The direction after one step is `M⁻¹ r' + (r'* M⁻¹ r') (r* M⁻¹ r)⁻¹ p`, where `r'` is the new
residual. -/
theorem direction_pcgStep : (pcgStep A M s).2.2 = M⁻¹ *ᵥ (pcgStep A M s).2.1 +
    ((star (pcgStep A M s).2.1 ⬝ᵥ (M⁻¹ *ᵥ (pcgStep A M s).2.1)) *
      (star s.2.1 ⬝ᵥ (M⁻¹ *ᵥ s.2.1))⁻¹) • s.2.2 :=
  (rfl)

/-- A state with residual and direction zero does not change. -/
@[simp]
theorem pcgStep_mk_zero_zero (x : ι → 𝕜) : pcgStep A M (x, 0, 0) = (x, 0, 0) := by
  simp [pcgStep]

/-- The recurrence starts at `(x₀, b − A x₀, M⁻¹ (b − A x₀))`. -/
@[simp]
theorem pcgIterate_zero :
    pcgIterate A M b x₀ 0 = (x₀, b - A *ᵥ x₀, M⁻¹ *ᵥ (b - A *ᵥ x₀)) :=
  (rfl)

/-- The state after `k + 1` steps is one step from the state after `k` steps. -/
theorem pcgIterate_succ : pcgIterate A M b x₀ (k + 1) = pcgStep A M (pcgIterate A M b x₀ k) :=
  Function.iterate_succ_apply' _ _ _

/-- The second component of the state is the residual `b − A x` of the first component `x`. This
holds for all matrices `A` and `M`. -/
theorem residual_pcgIterate :
    (pcgIterate A M b x₀ k).2.1 = b - A *ᵥ (pcgIterate A M b x₀ k).1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pcgIterate_succ, residual_pcgStep, fst_pcgStep, ih, mulVec_add, mulVec_smul, sub_sub]

/-- With the identity as preconditioner, the step size is the Hestenes–Stiefel step size. -/
@[simp]
theorem pcgStepSize_one : pcgStepSize A 1 = hsStepSize A := by
  funext s
  rw [pcgStepSize_def, hsStepSize_def, inv_one, one_mulVec]

/-- With the identity as preconditioner, the step is the Hestenes–Stiefel step. -/
@[simp]
theorem pcgStep_one : pcgStep A 1 = hsStep A := by
  funext s
  have hr : (pcgStep A 1 s).2.1 = (hsStep A s).2.1 := by
    rw [residual_pcgStep, residual_hsStep, pcgStepSize_one]
  refine Prod.ext ?_ (Prod.ext hr ?_)
  · rw [fst_pcgStep, fst_hsStep, pcgStepSize_one]
  · rw [direction_pcgStep, direction_hsStep, hr]
    simp only [inv_one, one_mulVec]

/-- With the identity as preconditioner, the recurrence is the Hestenes–Stiefel recurrence. -/
@[simp]
theorem pcgIterate_one : pcgIterate A 1 b x₀ = hsIterate A b x₀ := by
  funext k
  induction k with
  | zero => rw [pcgIterate_zero, hsIterate_zero, inv_one, one_mulVec]
  | succ k ih => rw [pcgIterate_succ, hsIterate_succ, ih, pcgStep_one]

end Recurrence

/-! ### The change of variables -/

section ChangeOfVariables

variable {A M C : Matrix ι ι 𝕜}

/-- The form `u* (C Cᴴ)⁻¹ v` is the standard inner product of `C⁻¹ u` and `C⁻¹ v`. This holds for
every `C`, with `C⁻¹ = 0` when `C` is singular. -/
private theorem star_dotProduct_inv_mul_conjTranspose_mulVec (C : Matrix ι ι 𝕜) (u v : ι → 𝕜) :
    star u ⬝ᵥ ((C * Cᴴ)⁻¹ *ᵥ v) = star (C⁻¹ *ᵥ u) ⬝ᵥ (C⁻¹ *ᵥ v) := by
  rw [mul_inv_rev, ← conjTranspose_nonsing_inv, ← mulVec_mulVec, star_mulVec_dotProduct]

/-- The change of variables carries the preconditioned direction `(C Cᴴ)⁻¹ r` to `C⁻¹ r`. For
singular `C` both sides are zero. -/
private theorem conjTranspose_mulVec_inv_mul_conjTranspose_mulVec (C : Matrix ι ι 𝕜) (v : ι → 𝕜) :
    Cᴴ *ᵥ ((C * Cᴴ)⁻¹ *ᵥ v) = C⁻¹ *ᵥ v := by
  by_cases hC : IsUnit C.det
  · rw [mul_inv_rev, ← mulVec_mulVec,
      mulVec_nonsing_inv_mulVec (by rwa [det_conjTranspose, isUnit_star])]
  · simp [mul_inv_rev, nonsing_inv_apply_not_isUnit C hC]

/-- The transformed matrix `C⁻¹ A C⁻ᴴ` acts on `Cᴴ v` as `C⁻¹ A` acts on `v`. For singular `C`
both sides are zero. -/
private theorem mulVec_conjTranspose_mulVec (A C : Matrix ι ι 𝕜) (v : ι → 𝕜) :
    (C⁻¹ * A * (C⁻¹)ᴴ) *ᵥ (Cᴴ *ᵥ v) = C⁻¹ *ᵥ (A *ᵥ v) := by
  by_cases hC : IsUnit C.det
  · rw [conjTranspose_nonsing_inv, ← mulVec_mulVec,
      nonsing_inv_mulVec_mulVec (by rwa [det_conjTranspose, isUnit_star]), mulVec_mulVec]
  · simp [nonsing_inv_apply_not_isUnit C hC]

/-- If `M = C Cᴴ`, the step size of the preconditioned recurrence at `(x, r, p)` is the
Hestenes–Stiefel step size for `C⁻¹ A C⁻ᴴ` at `(Cᴴ x, C⁻¹ r, Cᴴ p)`. For singular `C` both are
zero. -/
theorem pcgStepSize_eq_hsStepSize (hMC : M = C * Cᴴ) (s : (ι → 𝕜) × (ι → 𝕜) × (ι → 𝕜)) :
    pcgStepSize A M s =
      hsStepSize (C⁻¹ * A * (C⁻¹)ᴴ) (Cᴴ *ᵥ s.1, C⁻¹ *ᵥ s.2.1, Cᴴ *ᵥ s.2.2) := by
  subst hMC
  rw [pcgStepSize_def, hsStepSize_def, star_dotProduct_inv_mul_conjTranspose_mulVec,
    mulVec_conjTranspose_mulVec]
  by_cases hC : IsUnit C.det
  · rw [star_mulVec_dotProduct Cᴴ, conjTranspose_conjTranspose, mulVec_nonsing_inv_mulVec hC]
  · simp [nonsing_inv_apply_not_isUnit C hC]

/-- **One step is a transformed Hestenes–Stiefel step.** If `M = C Cᴴ`, the change of variables
`(x, r, p) ↦ (Cᴴ x, C⁻¹ r, Cᴴ p)` carries one step of the preconditioned recurrence for `A` and `M`
to one step of the Hestenes–Stiefel recurrence for `C⁻¹ A C⁻ᴴ`. This holds for every `C`, with
`C⁻¹ = 0` when `C` is singular. -/
theorem pcgStep_eq_hsStep (hMC : M = C * Cᴴ)
    (s : (ι → 𝕜) × (ι → 𝕜) × (ι → 𝕜)) :
    (Cᴴ *ᵥ (pcgStep A M s).1, C⁻¹ *ᵥ (pcgStep A M s).2.1, Cᴴ *ᵥ (pcgStep A M s).2.2) =
      hsStep (C⁻¹ * A * (C⁻¹)ᴴ) (Cᴴ *ᵥ s.1, C⁻¹ *ᵥ s.2.1, Cᴴ *ᵥ s.2.2) := by
  have hα := pcgStepSize_eq_hsStepSize (A := A) hMC s
  subst hMC
  have hr : C⁻¹ *ᵥ (pcgStep A (C * Cᴴ) s).2.1 =
      (hsStep (C⁻¹ * A * (C⁻¹)ᴴ) (Cᴴ *ᵥ s.1, C⁻¹ *ᵥ s.2.1, Cᴴ *ᵥ s.2.2)).2.1 := by
    rw [residual_pcgStep, residual_hsStep, hα, mulVec_sub, mulVec_smul,
      mulVec_conjTranspose_mulVec]
  refine Prod.ext ?_ (Prod.ext hr ?_)
  · rw [fst_pcgStep, fst_hsStep, hα, mulVec_add, mulVec_smul]
  · rw [direction_pcgStep, direction_hsStep, ← hr, mulVec_add, mulVec_smul,
      conjTranspose_mulVec_inv_mul_conjTranspose_mulVec,
      star_dotProduct_inv_mul_conjTranspose_mulVec, star_dotProduct_inv_mul_conjTranspose_mulVec]

/-- **The recurrence is transformed Hestenes–Stiefel.** If `M = C Cᴴ`, the change of variables
`(x, r, p) ↦ (Cᴴ x, C⁻¹ r, Cᴴ p)` carries the `k`-th state of the preconditioned recurrence for
`A x = b` from `x₀` to the `k`-th state of the Hestenes–Stiefel recurrence for
`(C⁻¹ A C⁻ᴴ) u = C⁻¹ b` from `Cᴴ x₀`. This holds for all `A` and `C`; for singular `C` the
preconditioned recurrence stays at `(x₀, b − A x₀, 0)`. -/
theorem pcgIterate_eq_hsIterate (hMC : M = C * Cᴴ) (b x₀ : ι → 𝕜) (k : ℕ) :
    (Cᴴ *ᵥ (pcgIterate A M b x₀ k).1, C⁻¹ *ᵥ (pcgIterate A M b x₀ k).2.1,
        Cᴴ *ᵥ (pcgIterate A M b x₀ k).2.2) =
      hsIterate (C⁻¹ * A * (C⁻¹)ᴴ) (C⁻¹ *ᵥ b) (Cᴴ *ᵥ x₀) k := by
  induction k with
  | zero =>
    subst hMC
    rw [pcgIterate_zero, hsIterate_zero, conjTranspose_mulVec_inv_mul_conjTranspose_mulVec,
      mulVec_conjTranspose_mulVec, ← mulVec_sub]
  | succ k ih => rw [pcgIterate_succ, hsIterate_succ, pcgStep_eq_hsStep hMC, ih]

end ChangeOfVariables

/-! ### Agreement with the preconditioned iterates -/

variable {A M : Matrix ι ι 𝕜} {b x₀ x : ι → 𝕜} {k : ℕ}

open scoped Matrix.Norms.L2Operator MatrixOrder in
/-- **The recurrence computes the preconditioned iterates.** For positive definite `A` and `M` and
every `k`, the first component of the `k`-th state of the preconditioned conjugate gradient
recurrence is the `k`-th preconditioned conjugate gradient iterate, and the second component is
its residual. -/
theorem pcgIterate_spec (hA : A.PosDef) (hM : M.PosDef) (b x₀ : ι → 𝕜) (k : ℕ) :
    IsPCGIterate A M b x₀ k (pcgIterate A M b x₀ k).1 ∧
      (pcgIterate A M b x₀ k).2.1 = b - A *ᵥ (pcgIterate A M b x₀ k).1 := by
  refine ⟨?_, residual_pcgIterate A M b x₀ k⟩
  obtain ⟨C, hC, hMC⟩ :=
    CStarAlgebra.isStrictlyPositive_iff_eq_mul_star_self.1 hM.isStrictlyPositive
  rw [star_eq_conjTranspose] at hMC
  have hB : (C⁻¹ * A * (C⁻¹)ᴴ).PosDef :=
    hA.mul_mul_conjTranspose_same (vecMul_injective_of_isUnit (isUnit_nonsing_inv_iff.2 hC))
  have h : Cᴴ *ᵥ (pcgIterate A M b x₀ k).1 =
      (hsIterate (C⁻¹ * A * (C⁻¹)ᴴ) (C⁻¹ *ᵥ b) (Cᴴ *ᵥ x₀) k).1 :=
    congrArg Prod.fst (pcgIterate_eq_hsIterate hMC b x₀ k)
  rw [isPCGIterate_iff_isCGIterate hC hMC, h]
  exact isCGIterate_fst_hsIterate hB _ _ k

/-- For positive definite `A` and `M`, `x` is the `k`-th preconditioned conjugate gradient iterate
if and only if it is the first component of the `k`-th state of the preconditioned recurrence. -/
theorem isPCGIterate_iff_eq_fst_pcgIterate (hA : A.PosDef) (hM : M.PosDef) :
    IsPCGIterate A M b x₀ k x ↔ x = (pcgIterate A M b x₀ k).1 :=
  ⟨fun hx ↦ hx.unique hA (pcgIterate_spec hA hM b x₀ k).1,
    fun hx ↦ hx ▸ (pcgIterate_spec hA hM b x₀ k).1⟩

end Matrix
