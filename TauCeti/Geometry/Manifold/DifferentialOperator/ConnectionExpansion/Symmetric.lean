/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialOperator.ConnectionExpansion.Coefficient
public import TauCeti.Geometry.Manifold.DifferentialOperator.ConnectionExpansion.Uniqueness

/-!
# The symmetric coefficients of the expansion `∑ A_j ∘ ∇ʲ`

Let `V` and `W` be smooth real vector bundles over a boundaryless finite-dimensional manifold `M`,
with `V` of finite rank, a smooth connection `∇` on `V` and a smooth connection `∇ᵀ` on the tangent
bundle. Every differential operator `P : Γ(V) → Γ(W)` of order at most `m` has an expansion

`(P σ)(x) = ∑_{j ≤ m} A_{j,x}((∇ʲσ)(x))`

with smooth coefficients `A_{j,x} : Mult^j(T_xM, V_x) → W_x`
(`CovariantDerivative.expansionCoefficient`,
`CovariantDerivative.apply_eq_sum_expansionCoefficient`), and two expansions whose coefficients
are symmetric, that is, invariant under permuting the arguments of a tensor, agree
(`CovariantDerivative.forall_sum_iteratedCovariantDerivative_eq_iff`). This file joins the two:
the coefficients `A_j` constructed for `P` are symmetric
(`CovariantDerivative.expansionCoefficient_domDomCongr`), so each only sees the symmetrization of
`∇ʲσ`, a section of `Sym^j(T*M) ⊗ V`, and they are the only symmetric coefficients giving `P`
(`CovariantDerivative.forall_apply_eq_sum_iff`). Thus every differential operator of order at most
`m` is `∑_{j ≤ m} A_j ∘ ∇ʲ` for unique symmetric smooth bundle maps `A_j`.

The symmetry is inherited from the leading coefficient
(`TauCeti.sectionLeadingCoefficient_domDomCongr`): each `A_j` is the leading coefficient of an
operator of order at most `j`, namely `P` minus the terms of degree above `j`.

Uniqueness makes the coefficients canonical. They are linear in the operator
(`CovariantDerivative.expansionCoefficient_add`, `CovariantDerivative.expansionCoefficient_smul`),
and do not depend on the order bound used to compute them: an operator of order at most `m`, seen
as one of order at most `m' ≥ m`, has the same coefficients, those of degree above `m` vanishing
(`CovariantDerivative.expansionCoefficient_of_le`).

## Main results

* `CovariantDerivative.expansionCoefficient_domDomCongr`: the coefficients are symmetric.
* `CovariantDerivative.forall_apply_eq_sum_iff`: symmetric coefficients `A_j` give the operator `P`
  exactly when they are its expansion coefficients in every degree `j ≤ m`.
* `CovariantDerivative.eq_expansionCoefficient_of_forall_apply_eq_sum`: the same, for families
  vanishing above degree `m`, as an equality of families.
* `CovariantDerivative.expansionCoefficient_of_le`: independence of the order bound.
* `CovariantDerivative.expansionCoefficient_add`, `CovariantDerivative.expansionCoefficient_smul`:
  linearity in the operator.

## References

* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer,
  1993, §§12, 19 (jets and linear differential operators between vector bundles).
-/

public section

noncomputable section

open Bundle TauCeti
open scoped ContDiff Manifold

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {W : M → Type*} [TopologicalSpace (TotalSpace F' W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle F' W] [VectorBundle ℝ F' W]
  (cov : CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞]
  (covT : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative covT ∞]
  {m : ℕ}

/-- **The coefficients of the expansion are symmetric**: permuting the arguments of a tensor `a`
does not change the value of `A_{j,x}` on it. So `A_{j,x}` only depends on the symmetrization of
`a`, and factors through the symmetric tensors `Sym^j(T_xM) ⊗ V_x`. -/
theorem expansionCoefficient_domDomCongr
    (P : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m) (j : ℕ) (x : M)
    (τ : Equiv.Perm (Fin j))
    (a : ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ TangentSpace I x) (V x)) :
    cov.expansionCoefficient covT P j x (a.domDomCongr τ) =
      cov.expansionCoefficient covT P j x a := by
  -- Each coefficient is the leading coefficient of `P` or of a lower-order remainder, or zero.
  induction m with
  | zero =>
    rcases eq_or_ne j 0 with rfl | hj
    · simpa using sectionLeadingCoefficient_domDomCongr _ P τ a
    · simp [expansionCoefficient_eq_zero_of_lt cov covT P (Nat.pos_of_ne_zero hj)]
  | succ m ih =>
    rcases eq_or_ne j (m + 1) with rfl | hj
    · simpa using sectionLeadingCoefficient_domDomCongr _ P τ a
    · simpa [expansionCoefficient_of_ne cov covT P hj] using ih (cov.lowerOrderRemainder covT P)

/-- **Characterization of the expansion coefficients.** Let `A_{j,x} : Mult^j(T_xM, V_x) → W_x`
be linear maps, invariant under permuting the arguments of a tensor for `j ≤ m`. Then an operator
`P` of order at most `m` satisfies `(P σ)(x) = ∑_{j ≤ m} A_{j,x}((∇ʲσ)(x))` for all smooth sections
`σ` and points `x` exactly when `A_j` is its expansion coefficient
`CovariantDerivative.expansionCoefficient` in every degree `j ≤ m`. -/
theorem forall_apply_eq_sum_iff
    (P : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m)
    {A : ∀ (j : ℕ) (x : M),
      ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ TangentSpace I x) (V x) →ₗ[ℝ] W x}
    (hA : ∀ j ≤ m, ∀ (x : M) (τ : Equiv.Perm (Fin j))
      (a : ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ TangentSpace I x) (V x)),
      A j x (a.domDomCongr τ) = A j x a) :
    (∀ (σ : Cₛ^∞⟮I; F, V⟯) (x : M), (P : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F', W⟯) σ x =
        ∑ j ∈ Finset.range (m + 1), A j x (iteratedCovariantDerivative covT cov j σ x)) ↔
      ∀ j ≤ m, A j = cov.expansionCoefficient covT P j := by
  refine Iff.trans ?_ (forall_sum_iteratedCovariantDerivative_eq_iff covT cov hA
    fun j _ ↦ cov.expansionCoefficient_domDomCongr covT P j)
  simp only [apply_eq_sum_expansionCoefficient cov covT P, eq_comm]

/-- **Uniqueness of the expansion coefficients**, as families. If symmetric linear maps
`A_{j,x} : Mult^j(T_xM, V_x) → W_x`, vanishing in degrees `j > m`, satisfy
`(P σ)(x) = ∑_{j ≤ m} A_{j,x}((∇ʲσ)(x))` for an operator `P` of order at most `m`, then they are
the expansion coefficients of `P`. -/
theorem eq_expansionCoefficient_of_forall_apply_eq_sum
    (P : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m)
    {A : ∀ (j : ℕ) (x : M),
      ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ TangentSpace I x) (V x) →ₗ[ℝ] W x}
    (hA : ∀ j ≤ m, ∀ (x : M) (τ : Equiv.Perm (Fin j))
      (a : ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ TangentSpace I x) (V x)),
      A j x (a.domDomCongr τ) = A j x a)
    (hA₀ : ∀ j, m < j → A j = 0)
    (h : ∀ (σ : Cₛ^∞⟮I; F, V⟯) (x : M), (P : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F', W⟯) σ x =
      ∑ j ∈ Finset.range (m + 1), A j x (iteratedCovariantDerivative covT cov j σ x)) :
    A = cov.expansionCoefficient covT P := by
  funext j
  rcases le_or_gt j m with hj | hj
  · exact (cov.forall_apply_eq_sum_iff covT P hA).1 h j hj
  · rw [hA₀ j hj, expansionCoefficient_eq_zero_of_lt cov covT P hj]

/-- **The coefficients do not depend on the order bound.** An operator `P` of order at most `m`,
seen as an operator of order at most `m' ≥ m`, has the same expansion coefficients; in particular
those of degree `j` with `m < j ≤ m'` vanish. -/
theorem expansionCoefficient_of_le {m' : ℕ} (hm : m ≤ m')
    (P : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m) :
    cov.expansionCoefficient covT
        (⟨P, differentialOperators_mono hm P.property⟩ :
          differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m') =
      cov.expansionCoefficient covT P := by
  refine (cov.eq_expansionCoefficient_of_forall_apply_eq_sum covT _
    (fun j _ ↦ cov.expansionCoefficient_domDomCongr covT P j)
    (fun j hj ↦ expansionCoefficient_eq_zero_of_lt cov covT P (by omega)) fun σ x ↦ ?_).symm
  -- The terms of degree above `m` vanish, so the two sums agree.
  rw [apply_eq_sum_expansionCoefficient cov covT P σ x]
  refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun j _ hj ↦ ?_
  simp [expansionCoefficient_eq_zero_of_lt cov covT P (by simpa using hj)]

/-! ### Linearity in the operator -/

/-- The expansion coefficients of the zero operator vanish. -/
@[simp]
theorem expansionCoefficient_zero :
    cov.expansionCoefficient covT
      (0 : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m) = 0 :=
  (cov.eq_expansionCoefficient_of_forall_apply_eq_sum covT _ (fun _ _ _ _ _ ↦ by simp)
    (fun _ _ ↦ by simp) fun σ x ↦ by simp).symm

/-- The expansion coefficients are additive in the operator. -/
@[simp]
theorem expansionCoefficient_add
    (P₁ P₂ : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m) :
    cov.expansionCoefficient covT (P₁ + P₂) =
      cov.expansionCoefficient covT P₁ + cov.expansionCoefficient covT P₂ := by
  refine (cov.eq_expansionCoefficient_of_forall_apply_eq_sum covT _
    (fun j _ x τ a ↦ ?_) (fun j hj ↦ ?_) fun σ x ↦ ?_).symm
  · simp [expansionCoefficient_domDomCongr]
  · simp [expansionCoefficient_eq_zero_of_lt cov covT _ hj]
  · simp [apply_eq_sum_expansionCoefficient cov covT P₁ σ x,
      apply_eq_sum_expansionCoefficient cov covT P₂ σ x, Finset.sum_add_distrib]

/-- The expansion coefficients commute with scalar multiplication of the operator. -/
@[simp]
theorem expansionCoefficient_smul (c : ℝ)
    (P : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m) :
    cov.expansionCoefficient covT (c • P) = c • cov.expansionCoefficient covT P := by
  refine (cov.eq_expansionCoefficient_of_forall_apply_eq_sum covT _
    (fun j _ x τ a ↦ ?_) (fun j hj ↦ ?_) fun σ x ↦ ?_).symm
  · simp [expansionCoefficient_domDomCongr]
  · simp [expansionCoefficient_eq_zero_of_lt cov covT _ hj]
  · simp [apply_eq_sum_expansionCoefficient cov covT P σ x, Finset.smul_sum]

/-- The expansion coefficients of `-P` are minus those of `P`. -/
@[simp]
theorem expansionCoefficient_neg
    (P : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m) :
    cov.expansionCoefficient covT (-P) = -cov.expansionCoefficient covT P := by
  rw [← neg_one_smul ℝ P, expansionCoefficient_smul, neg_one_smul]

/-- The expansion coefficients of `P₁ - P₂` are the differences of those of `P₁` and `P₂`. -/
@[simp]
theorem expansionCoefficient_sub
    (P₁ P₂ : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m) :
    cov.expansionCoefficient covT (P₁ - P₂) =
      cov.expansionCoefficient covT P₁ - cov.expansionCoefficient covT P₂ := by
  rw [sub_eq_add_neg, expansionCoefficient_add, expansionCoefficient_neg, ← sub_eq_add_neg]

end CovariantDerivative
