/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import TauCeti.Analysis.InnerProductSpace.Jacobi.Operator
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjointMaximal
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SubmoduleAdjoint
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SymmetricSpectrum

/-!
# Deficiency subspaces of the minimal Jacobi operator

Let `a b : ℕ → ℝ` be the entries of a Jacobi matrix with no vanishing off-diagonal entry, and let
`T_min ⊆ T_max` be the minimal and maximal Jacobi operators on `ℓ²(ℕ, ℂ)`. The recurrence
`τ u = z u` determines a sequence from its first entry, so the eigenvectors of `T_max` for `z` are
the multiples of `p_z = (pₙ(z))ₙ` that are square summable. As `T_max` is the adjoint of `T_min`,
these are the deficiency subspaces `N_z(T_min) = ker (T_max - z)`. So the deficiency subspace at
`z` is the line spanned by `p_z` when `p_z ∈ ℓ²` and is zero otherwise, and since `p_{conj z}` is
the complex conjugate of `p_z` the deficiency indices of `T_min` are `(0, 0)` or `(1, 1)`.

The closure of `T_min` is the adjoint of `T_max`, a closed symmetric operator with adjoint `T_max`
and with the same deficiency subspaces as `T_min`. Von Neumann's criterion then shows that `T_min`
is essentially self-adjoint, that is, its closure is self-adjoint, exactly when `p_z ∉ ℓ²`, for any
one nonreal `z` and then for all of them.

The results on eigenvectors, deficiency subspaces and essential self-adjointness assume only that
no off-diagonal entry `aₙ` vanishes, rather than `aₙ > 0`. Some such assumption is needed: if
`aₘ = 0`, then `p_z` vanishes beyond `m + 1`, so it is square summable for every `z`, while the
recurrence no longer determines a solution from its first entry. For instance, if every `aₙ`
vanishes, then `p_z = e₀` lies in `ℓ²`, but the minimal operator is the diagonal operator with
entries `bₙ`, whose closure is self-adjoint.

## Main statements

* `TauCeti.JacobiMatrix.exists_jacobiMax_apply_eq_smul_iff`: `u ∈ ℓ²` is an eigenvector of `T_max`
  for `z` (or zero) exactly when `u = u₀ p_z`; `TauCeti.JacobiMatrix.eq_smul_firstKindSeq` is the
  forward direction.
* `TauCeti.JacobiMatrix.mem_deficiencySubspace_jacobiMin_iff`: `u ∈ N_z(T_min)` exactly when
  `u = u₀ p_z`.
* `TauCeti.JacobiMatrix.deficiencySubspace_jacobiMin_eq_span` and
  `TauCeti.JacobiMatrix.deficiencySubspace_jacobiMin_eq_bot_iff`: `N_z(T_min)` is spanned by `p_z`
  when `p_z ∈ ℓ²`, and is zero exactly when `p_z ∉ ℓ²`.
* `TauCeti.JacobiMatrix.finrank_deficiencySubspace_jacobiMin` and
  `TauCeti.JacobiMatrix.finrank_deficiencySubspace_jacobiMin_conj`: `N_z(T_min)` has dimension one
  or zero according as `p_z ∈ ℓ²` or not, and `N_z(T_min)`, `N_{conj z}(T_min)` have the same
  dimension.
* `TauCeti.JacobiMatrix.isClosable_jacobiMin`, `TauCeti.JacobiMatrix.closure_jacobiMin` and
  `TauCeti.JacobiMatrix.adjoint_closure_jacobiMin`: `T_min` is closable, its closure is `T_max†`,
  and the adjoint of its closure is `T_max`.
* `TauCeti.JacobiMatrix.isSelfAdjoint_closure_jacobiMin_iff`: `T_min` is essentially self-adjoint
  exactly when `p_z ∉ ℓ²` for every nonreal `z`;
  `TauCeti.JacobiMatrix.isSelfAdjoint_closure_jacobiMin_iff_of_im_ne_zero` tests this at one
  nonreal `z`.

## References

* K. Schmüdgen, *The Moment Problem*, Graduate Texts in Mathematics 277, Springer, Cham, 2017,
  Proposition 6.6 and Corollary 6.7, p. 124.
* K. Schmüdgen, *Unbounded Self-adjoint Operators on Hilbert Space*, Graduate Texts in
  Mathematics 265, Springer, Dordrecht, 2012, Corollary 16.9, p. 371.
-/

public section

noncomputable section

open Module
open scoped InnerProductSpace lp ComplexConjugate ENNReal

namespace TauCeti.JacobiMatrix

/-! ### Eigensolutions of the maximal operator -/

/-- A vector `u ∈ ℓ²` lies in the maximal domain with `T_max u = z u` exactly when `u = u₀ p_z`,
provided no off-diagonal entry vanishes. -/
theorem exists_jacobiMax_apply_eq_smul_iff {a : ℕ → ℝ} (ha : ∀ n, a n ≠ 0) (b : ℕ → ℝ) (z : ℂ)
    (u : ℓ²(ℕ, ℂ)) :
    (∃ hu : u ∈ (jacobiMax a b).domain, jacobiMax a b ⟨u, hu⟩ = z • u) ↔
      ⇑u = u 0 • firstKindSeq a b z := by
  rw [← jacobiExpr_eq_smul_iff ha]
  refine ⟨fun ⟨hu, h⟩ ↦ ?_, fun h ↦ ⟨?_, lp.ext ?_⟩⟩
  · rw [← FunLike.coe_smul, ← h, coe_jacobiMax_apply]
  · rw [jacobiMax_domain, mem_jacobiMaxDomain, h]
    exact (lp.memℓp u).const_smul z
  · rw [coe_jacobiMax_apply, h, FunLike.coe_smul]

/-- **Eigensolutions of the maximal operator.** If `T_max u = z u`, then `u = u₀ p_z`, provided no
off-diagonal entry vanishes (Schmüdgen 2017, Proposition 6.6). -/
theorem eq_smul_firstKindSeq {a : ℕ → ℝ} (ha : ∀ n, a n ≠ 0) (b : ℕ → ℝ) (z : ℂ)
    (u : (jacobiMax a b).domain) (hu : jacobiMax a b u = z • (u : ℓ²(ℕ, ℂ))) :
    ⇑(u : ℓ²(ℕ, ℂ)) = (u : ℓ²(ℕ, ℂ)) 0 • firstKindSeq a b z :=
  (exists_jacobiMax_apply_eq_smul_iff ha b z u).1 ⟨u.property, hu⟩

/-! ### The deficiency subspaces -/

/-- A vector `u ∈ ℓ²` lies in the deficiency subspace `N_z(T_min) = ker (T_max - z)` exactly when
`u = u₀ p_z`, provided no off-diagonal entry vanishes. -/
theorem mem_deficiencySubspace_jacobiMin_iff {a : ℕ → ℝ} (ha : ∀ n, a n ≠ 0) (b : ℕ → ℝ) (z : ℂ)
    {u : ℓ²(ℕ, ℂ)} :
    u ∈ (jacobiMin a b).deficiencySubspace z ↔ ⇑u = u 0 • firstKindSeq a b z := by
  rw [LinearPMap.mem_deficiencySubspace_iff_adjoint (dense_jacobiMin_domain a b),
    ← exists_jacobiMax_apply_eq_smul_iff ha b z u, adjoint_jacobiMin]

-- The vector `p_z ∈ ℓ²` is nonzero, since `p₀(z) = 1`.
private theorem mk_firstKindSeq_ne_zero (a b : ℕ → ℝ) {z : ℂ}
    (h : Memℓp (firstKindSeq a b z) 2) : (⟨firstKindSeq a b z, h⟩ : ℓ²(ℕ, ℂ)) ≠ 0 := fun h₀ ↦ by
  simpa using congrArg (fun v : ℓ²(ℕ, ℂ) ↦ v 0) h₀

/-- If `p_z ∈ ℓ²`, the deficiency subspace `N_z(T_min)` is the line spanned by `p_z`, provided no
off-diagonal entry vanishes. -/
theorem deficiencySubspace_jacobiMin_eq_span {a : ℕ → ℝ} (ha : ∀ n, a n ≠ 0) (b : ℕ → ℝ) {z : ℂ}
    (h : Memℓp (firstKindSeq a b z) 2) :
    (jacobiMin a b).deficiencySubspace z = ℂ ∙ (⟨firstKindSeq a b z, h⟩ : ℓ²(ℕ, ℂ)) := by
  ext u
  rw [mem_deficiencySubspace_jacobiMin_iff ha, Submodule.mem_span_singleton]
  refine ⟨fun hu ↦ ⟨u 0, lp.ext (funext fun n ↦ ?_)⟩, ?_⟩
  · simp [congrFun hu n]
  · rintro ⟨c, rfl⟩
    ext n
    simp

/-- The deficiency subspace `N_z(T_min)` is zero exactly when `p_z ∉ ℓ²`, provided no off-diagonal
entry vanishes. -/
theorem deficiencySubspace_jacobiMin_eq_bot_iff {a : ℕ → ℝ} (ha : ∀ n, a n ≠ 0) (b : ℕ → ℝ)
    (z : ℂ) : (jacobiMin a b).deficiencySubspace z = ⊥ ↔ ¬ Memℓp (firstKindSeq a b z) 2 := by
  refine ⟨fun h hp ↦ ?_, fun h ↦ (Submodule.eq_bot_iff _).2 fun u hu ↦ ?_⟩
  · rw [deficiencySubspace_jacobiMin_eq_span ha b hp, Submodule.span_singleton_eq_bot] at h
    exact mk_firstKindSeq_ne_zero a b hp h
  · rw [mem_deficiencySubspace_jacobiMin_iff ha] at hu
    by_cases h₀ : u 0 = 0
    · exact lp.ext (by rw [hu, h₀, zero_smul, FunLike.coe_zero])
    · refine absurd ?_ h
      have hp : firstKindSeq a b z = (u 0)⁻¹ • ⇑u := by
        funext n
        rw [Pi.smul_apply, congrFun hu n, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
          inv_mul_cancel_left₀ h₀]
      rw [hp]
      exact (lp.memℓp u).const_smul _

open Classical in
/-- The deficiency subspace `N_z(T_min)` has dimension one if `p_z ∈ ℓ²` and zero otherwise,
provided no off-diagonal entry vanishes. -/
theorem finrank_deficiencySubspace_jacobiMin {a : ℕ → ℝ} (ha : ∀ n, a n ≠ 0) (b : ℕ → ℝ)
    (z : ℂ) :
    finrank ℂ ((jacobiMin a b).deficiencySubspace z) =
      if Memℓp (firstKindSeq a b z) 2 then 1 else 0 := by
  split_ifs with h
  · rw [deficiencySubspace_jacobiMin_eq_span ha b h,
      finrank_span_singleton (mk_firstKindSeq_ne_zero a b h)]
  · rw [(deficiencySubspace_jacobiMin_eq_bot_iff ha b z).2 h, finrank_bot]

/-- Since `pₙ` has real coefficients, `p_{conj z}` is the complex conjugate of `p_z`, and one lies
in `ℓᵖ` exactly when the other does. -/
theorem memℓp_firstKindSeq_conj_iff (a b : ℕ → ℝ) (z : ℂ) {p : ℝ≥0∞} :
    Memℓp (firstKindSeq a b (conj z)) p ↔ Memℓp (firstKindSeq a b z) p := by
  have h : firstKindSeq a b (conj z) = star (firstKindSeq a b z) := by
    ext n
    rw [firstKindSeq_conj, Pi.star_apply, starRingEnd_apply]
  rw [h, Memℓp.star_iff]

open Classical in
/-- **Deficiency indices.** The deficiency subspaces `N_z(T_min)` and `N_{conj z}(T_min)` have the
same dimension, provided no off-diagonal entry vanishes. With
`TauCeti.JacobiMatrix.finrank_deficiencySubspace_jacobiMin`, the deficiency indices of the minimal
operator are `(0, 0)` or `(1, 1)` (Schmüdgen 2017, Corollary 6.7). -/
theorem finrank_deficiencySubspace_jacobiMin_conj {a : ℕ → ℝ} (ha : ∀ n, a n ≠ 0) (b : ℕ → ℝ)
    (z : ℂ) :
    finrank ℂ ((jacobiMin a b).deficiencySubspace (conj z)) =
      finrank ℂ ((jacobiMin a b).deficiencySubspace z) := by
  rw [finrank_deficiencySubspace_jacobiMin ha, finrank_deficiencySubspace_jacobiMin ha]
  exact if_congr (memℓp_firstKindSeq_conj_iff a b z) rfl rfl

/-! ### The closure of the minimal operator -/

/-- The minimal operator is closable. -/
theorem isClosable_jacobiMin (a b : ℕ → ℝ) : (jacobiMin a b).IsClosable :=
  LinearPMap.isClosable_of_dense_adjoint_domain (dense_jacobiMin_domain a b) <| by
    rw [adjoint_jacobiMin]
    exact (dense_jacobiMin_domain a b).mono (jacobiMin_le_jacobiMax a b).1

/-- The closure of the minimal operator is the adjoint of the maximal operator. -/
theorem closure_jacobiMin (a b : ℕ → ℝ) : (jacobiMin a b).closure = (jacobiMax a b).adjoint := by
  rw [← LinearPMap.adjoint_adjoint_eq_closure (isClosable_jacobiMin a b)
    (dense_jacobiMin_domain a b), adjoint_jacobiMin]

/-- The adjoint of the closure of the minimal operator is the maximal operator. -/
@[simp]
theorem adjoint_closure_jacobiMin (a b : ℕ → ℝ) :
    (jacobiMin a b).closure.adjoint = jacobiMax a b := by
  rw [LinearPMap.adjoint_closure (dense_jacobiMin_domain a b), adjoint_jacobiMin]

/-! ### Essential self-adjointness -/

/-- **Essential self-adjointness at one point.** For nonreal `z`, the minimal operator is
essentially self-adjoint exactly when `p_z ∉ ℓ²`, provided no off-diagonal entry vanishes
(Schmüdgen 2017, Corollary 6.7). -/
theorem isSelfAdjoint_closure_jacobiMin_iff_of_im_ne_zero {a : ℕ → ℝ} (ha : ∀ n, a n ≠ 0)
    (b : ℕ → ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    IsSelfAdjoint (jacobiMin a b).closure ↔ ¬ Memℓp (firstKindSeq a b z) 2 := by
  have hS := (jacobiMin_isFormalAdjoint a b).closure (dense_jacobiMin_domain a b)
  have hcl := (isClosable_jacobiMin a b).closure_isClosed
  -- The closure has the deficiency subspaces of the minimal operator.
  have hN (w : ℂ) :
      (jacobiMin a b).closure.deficiencySubspace w = ⊥ ↔ ¬ Memℓp (firstKindSeq a b w) 2 := by
    rw [LinearPMap.deficiencySubspace_closure (dense_jacobiMin_domain a b),
      deficiencySubspace_jacobiMin_eq_bot_iff ha]
  -- Von Neumann's criterion at the pair `z`, `conj z`, one in each open half-plane.
  rcases hz.lt_or_gt with hz | hz
  · rw [hS.isSelfAdjoint_iff_deficiencySubspace_eq_bot_and_deficiencySubspace_eq_bot hcl
      (z := conj z) (w := z) (by simpa using hz) (by simpa using hz), hN, hN,
      memℓp_firstKindSeq_conj_iff, and_self]
  · rw [hS.isSelfAdjoint_iff_deficiencySubspace_eq_bot_and_deficiencySubspace_eq_bot hcl
      (z := z) (w := conj z) (by simpa using hz) (by simpa using hz), hN, hN,
      memℓp_firstKindSeq_conj_iff, and_self]

/-- **Essential self-adjointness.** The minimal operator is essentially self-adjoint exactly when
`p_z ∉ ℓ²` for every nonreal `z`, provided no off-diagonal entry vanishes (Schmüdgen 2017,
Corollary 6.7). -/
theorem isSelfAdjoint_closure_jacobiMin_iff {a : ℕ → ℝ} (ha : ∀ n, a n ≠ 0) (b : ℕ → ℝ) :
    IsSelfAdjoint (jacobiMin a b).closure ↔
      ∀ z : ℂ, z.im ≠ 0 → ¬ Memℓp (firstKindSeq a b z) 2 :=
  ⟨fun h _ hz ↦ (isSelfAdjoint_closure_jacobiMin_iff_of_im_ne_zero ha b hz).1 h,
    fun h ↦ (isSelfAdjoint_closure_jacobiMin_iff_of_im_ne_zero ha b (z := Complex.I)
      (by simp)).2 (h _ (by simp))⟩

end TauCeti.JacobiMatrix
