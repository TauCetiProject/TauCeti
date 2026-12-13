/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialOperator.ConnectionExpansion.HigherOrder
public import TauCeti.Geometry.Manifold.DifferentialOperator.PrincipalSymbol.LeadingCoefficient

/-!
# Uniqueness of the symmetric coefficients in `∑ A_j ∘ ∇ʲ`

Let `V` and `W` be smooth real vector bundles over a finite-dimensional manifold `M`, with `V` of
finite rank, a smooth connection `∇` on `V` and a smooth connection `∇ᵀ` on the tangent bundle,
and let `∇ʲσ` be the `j`-th covariant derivative of a section `σ` of `V`, a section of the bundle
`Mult^j(TM, V)` (`CovariantDerivative.iteratedCovariantDerivative`). Consider expansions

`(P σ)(x) = ∑_{j ≤ m} A_{j,x}((∇ʲσ)(x))`

of an operator `P : Γ(V) → Γ(W)` with fibrewise linear coefficients
`A_{j,x} : Mult^j(T_xM, V_x) → W_x`; such an operator has order at most `m`
(`CovariantDerivative.mem_differentialOperators_of_forall_apply_eq_sum`). This file proves that
the coefficients are unique once each `A_{j,x}` is required to be **symmetric**, that is,
invariant under permuting the arguments of a tensor, so that it factors through the symmetric
tensors `Sym^j(T_xM) ⊗ V_x`:

* the top coefficient `A_{m,x}` is the leading coefficient `TauCeti.sectionLeadingCoefficient` of
  `P`, which is defined from the commutator symbol of `P` alone; in particular it does not depend
  on the connections used to write the expansion;
* if two families of symmetric coefficients give the same operator at an interior point `x`, then
  they agree at `x` in every degree `j ≤ m`. Here `W` may be any family of real vector spaces.

The second statement follows from the first by downward induction on the degree. Composing the
difference of the two families with a linear functional on `W_x` gives an expansion of the zero
operator into the trivial line bundle, whose leading coefficient vanishes; so its top coefficient
vanishes and the expansion has one degree less.

The symmetry cannot be dropped in general. It is automatic in degrees `0` and `1`, but not in
degree `2`: for the trivial connections on the trivial bundle over `ℝ²`, the second covariant
derivative is the symmetric second derivative, so the coefficient `T ↦ T(e₁, e₂) - T(e₂, e₁)` in
degree `2` gives the zero operator.

## Main results

* `CovariantDerivative.eq_sectionLeadingCoefficient_of_forall_apply_eq_sum`: a symmetric top
  coefficient is the leading coefficient.
* `CovariantDerivative.forall_sum_apply_iteratedCovariantDerivative_eq_iff`: two families of
  symmetric coefficients give the same operator at an interior point iff they agree there in
  every degree `j ≤ m`.
* `CovariantDerivative.forall_sum_iteratedCovariantDerivative_eq_iff`: the same on a boundaryless
  manifold, for the operators on all of `M`.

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
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  (covT : CovariantDerivative I E (TangentSpace I : M → Type _))
  (cov : CovariantDerivative I F V)
  [ContMDiffCovariantDerivative covT ∞] [ContMDiffCovariantDerivative cov ∞]
  {x : M}

/-- **A symmetric top coefficient is the leading coefficient.** If an operator `P` of order at
most `m` satisfies `(P σ)(x) = ∑_{j ≤ m} A_{j,x}((∇ʲσ)(x))` for all smooth sections `σ` at an
interior point `x`, and `A_{m,x}` is invariant under permuting the arguments of a tensor, then
`A_{m,x}` is the leading coefficient of `P` at `x`. In particular it is the same for all
connections `∇` on `V` and `∇ᵀ` on `TM`. -/
theorem eq_sectionLeadingCoefficient_of_forall_apply_eq_sum
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {W : M → Type*} [TopologicalSpace (TotalSpace F' W)]
    [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
    [FiberBundle F' W] [VectorBundle ℝ F' W] {m : ℕ}
    (P : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m)
    (A : ∀ (j : ℕ) (x : M),
      ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ TangentSpace I x) (V x) →ₗ[ℝ] W x)
    (h : ∀ σ, (P : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F', W⟯) σ x =
      ∑ j ∈ Finset.range (m + 1), A j x (iteratedCovariantDerivative covT cov j σ x))
    (hx : I.IsInteriorPoint x)
    (hA : ∀ (τ : Equiv.Perm (Fin m))
      (a : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ TangentSpace I x) (V x)),
      A m x (a.domDomCongr τ) = A m x a) :
    A m x = sectionLeadingCoefficient I hx P := by
  refine (eq_sectionLeadingCoefficient_iff hx P _).2 fun ξ v ↦ ?_
  rw [sectionCommutatorSymbol_eq_factorial_smul_of_forall_apply_eq_sum covT cov P A h hx hA,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]

/-- The top degree of the uniqueness statement for real-valued coefficients: if
`∑_{j ≤ m} a_j((∇ʲσ)(x)) = 0` for all smooth sections `σ` at an interior point `x`, with
`a_m : Mult^m(T_xM, V_x) → ℝ` symmetric, then `a_m = 0`. This is the leading coefficient of the
zero operator into the trivial line bundle. -/
private theorem eq_zero_of_forall_sum_apply_iteratedCovariantDerivative_eq_zero_top
    (hx : I.IsInteriorPoint x) {m : ℕ}
    (a : ∀ j : ℕ, ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ TangentSpace I x) (V x) →ₗ[ℝ] ℝ)
    (ha : ∀ (τ : Equiv.Perm (Fin m))
      (b : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ TangentSpace I x) (V x)),
      a m (b.domDomCongr τ) = a m b)
    (h : ∀ σ : Cₛ^∞⟮I; F, V⟯,
      ∑ j ∈ Finset.range (m + 1), a j (iteratedCovariantDerivative covT cov j σ x) = 0) :
    a m = 0 := by
  classical
  -- Extend the coefficients at `x` by zero to families into the trivial line bundle.
  let A : ∀ (j : ℕ) (y : M),
      ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ TangentSpace I y) (V y) →ₗ[ℝ]
        Bundle.Trivial M ℝ y := fun j ↦ Function.update 0 x (a j)
  have hAx (j : ℕ) : A j x = a j := Function.update_self ..
  have hA := eq_sectionLeadingCoefficient_of_forall_apply_eq_sum covT cov
    (0 : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯
      Cₛ^∞⟮I; ℝ, Bundle.Trivial M ℝ⟯ m) A (fun σ ↦ by simpa [hAx] using (h σ).symm) hx
    (by simpa only [hAx] using ha)
  rwa [sectionLeadingCoefficient_zero, hAx] at hA

/-- The uniqueness statement for real-valued coefficients, by downward induction on the degree. -/
private theorem eq_zero_of_forall_sum_apply_iteratedCovariantDerivative_eq_zero
    (hx : I.IsInteriorPoint x) {m : ℕ}
    (a : ∀ j : ℕ, ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ TangentSpace I x) (V x) →ₗ[ℝ] ℝ)
    (ha : ∀ j ≤ m, ∀ (τ : Equiv.Perm (Fin j))
      (b : ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ TangentSpace I x) (V x)),
      a j (b.domDomCongr τ) = a j b)
    (h : ∀ σ : Cₛ^∞⟮I; F, V⟯,
      ∑ j ∈ Finset.range (m + 1), a j (iteratedCovariantDerivative covT cov j σ x) = 0)
    {j : ℕ} (hj : j ≤ m) :
    a j = 0 := by
  induction m generalizing j with
  | zero =>
    rw [Nat.le_zero.1 hj]
    exact eq_zero_of_forall_sum_apply_iteratedCovariantDerivative_eq_zero_top covT cov hx a
      (ha 0 le_rfl) h
  | succ m ih =>
    have hm := eq_zero_of_forall_sum_apply_iteratedCovariantDerivative_eq_zero_top covT cov hx a
      (ha (m + 1) le_rfl) h
    rcases hj.lt_or_eq with hj | rfl
    · refine ih (fun k hk ↦ ha k (by omega)) (fun σ ↦ ?_) (Nat.lt_succ_iff.1 hj)
      simpa [Finset.sum_range_succ (n := m + 1), hm] using h σ
    · exact hm

/-- **Uniqueness of the symmetric coefficients of `∑_{j ≤ m} A_j ∘ ∇ʲ`.** Let `A_{j,x}` and
`B_{j,x}` be linear maps `Mult^j(T_xM, V_x) → W_x` at an interior point `x`, invariant under
permuting the arguments of a tensor for `j ≤ m`. Then
`∑_{j ≤ m} A_{j,x}((∇ʲσ)(x)) = ∑_{j ≤ m} B_{j,x}((∇ʲσ)(x))` for all smooth sections `σ` if and
only if `A_{j,x} = B_{j,x}` for all `j ≤ m`. -/
theorem forall_sum_apply_iteratedCovariantDerivative_eq_iff
    {W : M → Type*} [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)]
    (hx : I.IsInteriorPoint x) {m : ℕ}
    {A B : ∀ (j : ℕ) (x : M),
      ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ TangentSpace I x) (V x) →ₗ[ℝ] W x}
    (hA : ∀ j ≤ m, ∀ (τ : Equiv.Perm (Fin j))
      (a : ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ TangentSpace I x) (V x)),
      A j x (a.domDomCongr τ) = A j x a)
    (hB : ∀ j ≤ m, ∀ (τ : Equiv.Perm (Fin j))
      (a : ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ TangentSpace I x) (V x)),
      B j x (a.domDomCongr τ) = B j x a) :
    (∀ σ : Cₛ^∞⟮I; F, V⟯,
      ∑ j ∈ Finset.range (m + 1), A j x (iteratedCovariantDerivative covT cov j σ x) =
        ∑ j ∈ Finset.range (m + 1), B j x (iteratedCovariantDerivative covT cov j σ x)) ↔
      ∀ j ≤ m, A j x = B j x := by
  refine ⟨fun h j hj ↦ ?_, fun h σ ↦ Finset.sum_congr rfl fun j hj ↦ by
    rw [h j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))]⟩
  -- Test the difference `A_{j,x} - B_{j,x}` against every linear functional on `W_x`.
  refine LinearMap.ext fun b ↦ sub_eq_zero.1 <|
    (Module.forall_dual_apply_eq_zero_iff ℝ _).1 fun φ ↦ ?_
  have := eq_zero_of_forall_sum_apply_iteratedCovariantDerivative_eq_zero covT cov hx
    (fun k ↦ φ ∘ₗ (A k x - B k x)) (fun k hk τ a ↦ by simp [hA k hk, hB k hk])
    (fun σ ↦ by simp [Finset.sum_sub_distrib, ← map_sum, h σ]) hj
  simpa using LinearMap.congr_fun this b

/-- **Uniqueness of the symmetric coefficients of `∑_{j ≤ m} A_j ∘ ∇ʲ` on a boundaryless
manifold.** If the linear maps `A_{j,x}, B_{j,x} : Mult^j(T_xM, V_x) → W_x` are invariant under
permuting the arguments of a tensor for `j ≤ m`, then
`∑_{j ≤ m} A_j(∇ʲσ) = ∑_{j ≤ m} B_j(∇ʲσ)` for all smooth sections `σ` if and only if `A_j = B_j`
for all `j ≤ m`. -/
theorem forall_sum_iteratedCovariantDerivative_eq_iff [BoundarylessManifold I M]
    {W : M → Type*} [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] {m : ℕ}
    {A B : ∀ (j : ℕ) (x : M),
      ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ TangentSpace I x) (V x) →ₗ[ℝ] W x}
    (hA : ∀ j ≤ m, ∀ (x : M) (τ : Equiv.Perm (Fin j))
      (a : ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ TangentSpace I x) (V x)),
      A j x (a.domDomCongr τ) = A j x a)
    (hB : ∀ j ≤ m, ∀ (x : M) (τ : Equiv.Perm (Fin j))
      (a : ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ TangentSpace I x) (V x)),
      B j x (a.domDomCongr τ) = B j x a) :
    (∀ (σ : Cₛ^∞⟮I; F, V⟯) (x : M),
      ∑ j ∈ Finset.range (m + 1), A j x (iteratedCovariantDerivative covT cov j σ x) =
        ∑ j ∈ Finset.range (m + 1), B j x (iteratedCovariantDerivative covT cov j σ x)) ↔
      ∀ j ≤ m, A j = B j := by
  have key (x : M) := forall_sum_apply_iteratedCovariantDerivative_eq_iff covT cov
    BoundarylessManifold.isInteriorPoint (fun k hk ↦ hA k hk x) (fun k hk ↦ hB k hk x)
  exact ⟨fun h j hj ↦ funext fun x ↦ (key x).1 (h · x) j hj,
    fun h σ x ↦ (key x).2 (fun j hj ↦ congrFun (h j hj) x) σ⟩

end CovariantDerivative
