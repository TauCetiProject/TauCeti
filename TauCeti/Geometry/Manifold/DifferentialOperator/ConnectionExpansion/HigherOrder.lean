/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.IteratedCovariantDerivative

/-!
# Operators of the form `∑ A_j ∘ ∇ʲ`

Let `V` and `W` be smooth real vector bundles over a finite-dimensional manifold `M`, with a
smooth connection `∇` on `V` and a smooth connection `∇ᵀ` on the tangent bundle, and let `∇ʲσ`
be the `j`-th covariant derivative of a section `σ` of `V`, a section of the bundle
`Mult^j(TM, V)` of `V`-valued covariant tensors of rank `j`
(`CovariantDerivative.iteratedCovariantDerivative`). This file proves that every operator of the
form

`(Q σ)(x) = ∑_{j ≤ m} A_{j,x}((∇ʲσ)(x))`,

for any fibrewise linear maps `A_{j,x} : Mult^j(T_xM, V_x) → W_x`, is a differential operator of
order at most `m` in Grothendieck's sense (`TauCeti.differentialOperators`), and computes its
symbols from the top coefficient `A_m` alone:

* its commutator symbol is `[⋯[Q, ξ₁], …, ξₘ] v = A_m(∑_τ ξ_{τ 1} ⊗ ⋯ ⊗ ξ_{τ m} ⊗ v)`, which is
  `m! A_m(ξ₁ ⊗ ⋯ ⊗ ξₘ ⊗ v)` when `A_m` is symmetric;
* its principal symbol is `σ(Q)(ξ) v = A_m(ξ ⊗ ⋯ ⊗ ξ ⊗ v)`.

So the values of the top coefficient on the tensors `ξ ⊗ ⋯ ⊗ ξ ⊗ v` are those of the principal
symbol, whichever connections are used to write the operator. Both symbol formulas only need the
expansion at the point where the symbols are taken.

This is the converse half of the expansion of a differential operator of order `m` through
connections, `P σ = ∑_{j ≤ m} A_j(∇ʲσ)`; the cases `m = 1` and `m = 2` are
`CovariantDerivative.mem_differentialOperators_one_of_forall_apply_eq_add` and
`CovariantDerivative.mem_differentialOperators_two_of_forall_apply_eq_add_add`.

The coefficients need not be smooth, so the summands `σ ↦ A_j(∇ʲσ)` are in general not operators
on smooth sections, and the order of `Q` cannot be read off from those of the summands. Instead,
the commutator of `Q` with multiplication by a function `f` is again of this form, with each `∇ʲ`
replaced by its commutator with `f`; iterating, the `n`-fold commutators of `Q` are the
`A_j`-images of those of the `∇ʲ`, and those vanish for `n > j`.

## Main results

* `CovariantDerivative.mem_differentialOperators_of_forall_apply_eq_sum`: an operator of the form
  `∑_{j ≤ m} A_j ∘ ∇ʲ` has order at most `m`.
* `CovariantDerivative.sectionCommutatorSymbol_eq_of_forall_apply_eq_sum`,
  `CovariantDerivative.sectionCommutatorSymbol_eq_factorial_smul_of_forall_apply_eq_sum`: its
  commutator symbol, in general and for a symmetric top coefficient.
* `CovariantDerivative.sectionPrincipalSymbol_eq_of_forall_apply_eq_sum`: its principal symbol.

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
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {W : M → Type*} [TopologicalSpace (TotalSpace F' W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle F' W] [VectorBundle ℝ F' W]
  (covT : CovariantDerivative I E (TangentSpace I : M → Type _))
  (cov : CovariantDerivative I F V)
  [ContMDiffCovariantDerivative covT ∞] [ContMDiffCovariantDerivative cov ∞]

omit [FiniteDimensional ℝ E] [T2Space M] [ContMDiffVectorBundle ∞ F V I]
  [ContMDiffCovariantDerivative covT ∞] [ContMDiffCovariantDerivative cov ∞] in
/-- Iterated commutators with multiplication by functions pass through fibrewise linear maps: if
`(Q σ)(x) = ∑_{j ∈ s} A_{j,x}((D_j σ)(x))` for all smooth sections `σ` at a point `x`, then the
same holds at `x` for the iterated commutators of `Q` and of the `D_j` with the same functions. -/
private theorem list_prod_smulCommutator_apply_of_forall_apply_eq_sum {s : Finset ℕ}
    {Q : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F', W⟯}
    (D : ∀ j : ℕ, Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E) F,
      fun x ↦ ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ TangentSpace I x) (V x)⟯)
    (A : ∀ (j : ℕ) (x : M),
      ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ TangentSpace I x) (V x) →ₗ[ℝ] W x)
    {x : M} (h : ∀ σ, Q σ x = ∑ j ∈ s, A j x (D j σ x)) {n : ℕ} (f : Fin n → C^∞⟮I, M; ℝ⟯)
    (σ : Cₛ^∞⟮I; F, V⟯) :
    (List.ofFn fun i ↦ smulCommutator ℝ (f i)).prod Q σ x =
      ∑ j ∈ s, A j x ((List.ofFn fun i ↦ smulCommutator ℝ (f i)).prod (D j) σ x) := by
  induction n generalizing Q D with
  | zero => simp [h]
  | succ n ih =>
    simp only [List.ofFn_succ, List.prod_cons, (commute_smulCommutator_list_prod _ _).eq,
      mul_apply_eq_comp]
    refine ih _ (fun σ ↦ ?_) _
    simp only [smulCommutator_apply_apply, ContMDiffSection.coe_sub, Pi.sub_apply,
      ContMDiffSection.smul_apply, h, Finset.smul_sum, ← Finset.sum_sub_distrib, map_sub,
      map_smul]

/-- **Operators of the form `∑_{j ≤ m} A_j ∘ ∇ʲ` have order at most `m`.** If
`(Q σ)(x) = ∑_{j ≤ m} A_{j,x}((∇ʲσ)(x))` for all smooth sections `σ`, for any fibrewise linear maps
`A_{j,x} : Mult^j(T_xM, V_x) → W_x`, then `Q` is a differential operator of order at most `m`. -/
theorem mem_differentialOperators_of_forall_apply_eq_sum {m : ℕ}
    {Q : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F', W⟯}
    (A : ∀ (j : ℕ) (x : M),
      ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ TangentSpace I x) (V x) →ₗ[ℝ] W x)
    (h : ∀ σ x, Q σ x =
      ∑ j ∈ Finset.range (m + 1), A j x (iteratedCovariantDerivative covT cov j σ x)) :
    Q ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m := by
  refine mem_differentialOperators_iff_forall_list_prod.2 fun f ↦
    LinearMap.ext fun σ ↦ ContMDiffSection.ext fun x ↦ ?_
  have hD : ∀ σ, Q σ x = ∑ j ∈ Finset.range (m + 1),
      A j x (iteratedCovariantDerivativeLinearMap covT cov j σ x) := by simpa using (h · x)
  rw [list_prod_smulCommutator_apply_of_forall_apply_eq_sum _ A hD]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  -- `∇ʲ` has order at most `j ≤ m`, so its `(m + 1)`-fold commutators vanish.
  rw [mem_differentialOperators_iff_forall_list_prod.1 (differentialOperators_mono
    (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
    (iteratedCovariantDerivativeLinearMap_mem_differentialOperators covT cov j)) f]
  simp

variable [FiniteDimensional ℝ F] {x : M}

/-- **The commutator symbol of `∑_{j ≤ m} A_j ∘ ∇ʲ`.** If an operator `P` of order at most `m`
satisfies `(P σ)(x) = ∑_{j ≤ m} A_{j,x}((∇ʲσ)(x))` for all smooth sections `σ` at an interior
point `x`, then its commutator symbol at `x` is
`[⋯[P, ξ₁], …, ξₘ] v = A_{m,x}(∑_τ ξ_{τ 1} ⊗ ⋯ ⊗ ξ_{τ m} ⊗ v)`, the top coefficient applied to the
commutator symbol of `∇ᵐ`. -/
theorem sectionCommutatorSymbol_eq_of_forall_apply_eq_sum {m : ℕ}
    (P : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m)
    (A : ∀ (j : ℕ) (x : M),
      ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ TangentSpace I x) (V x) →ₗ[ℝ] W x)
    (h : ∀ σ, (P : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F', W⟯) σ x =
      ∑ j ∈ Finset.range (m + 1), A j x (iteratedCovariantDerivative covT cov j σ x))
    (hx : I.IsInteriorPoint x) (ξ : Fin m → TangentSpace I x →L[ℝ] ℝ) (v : V x) :
    sectionCommutatorSymbol I hx P ξ v = A m x (∑ τ : Equiv.Perm (Fin m),
      (ContinuousMultilinearMap.mkPiRing ℝ (Fin m) v).compContinuousLinearMap (ξ ∘ τ)) := by
  have hD : ∀ σ, (P : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F', W⟯) σ x = ∑ j ∈ Finset.range (m + 1),
      A j x (iteratedCovariantDerivativeLinearMap covT cov j σ x) := by simpa using h
  obtain ⟨f, σ, -, rfl, rfl⟩ := exists_mvfderiv_eq_and_apply_eq (F := F) x ξ v
  rw [← sectionCommutatorSymbol_iteratedCovariantDerivativeLinearMap covT cov hx,
    sectionCommutatorSymbol_mvfderiv, sectionCommutatorSymbol_mvfderiv,
    commutatorSymbol_apply_apply, commutatorSymbol_apply_apply,
    list_prod_smulCommutator_apply_of_forall_apply_eq_sum _ A hD,
    Finset.sum_range_succ, add_eq_right]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  -- For `j < m`, `∇ʲ` has order at most `m - 1`, so its `m`-fold commutators vanish.
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt (Finset.mem_range.1 hj)
  rw [mem_differentialOperators_iff_forall_list_prod.1 (differentialOperators_mono
    (Nat.le_add_right j k)
    (iteratedCovariantDerivativeLinearMap_mem_differentialOperators covT cov j)) f]
  simp

/-- **The commutator symbol of `∑_{j ≤ m} A_j ∘ ∇ʲ` with a symmetric top coefficient.** If an
operator `P` of order at most `m` satisfies `(P σ)(x) = ∑_{j ≤ m} A_{j,x}((∇ʲσ)(x))` for all
smooth sections `σ` at an interior point `x`, and `A_{m,x}` is invariant under permuting the
arguments of a tensor, then
`[⋯[P, ξ₁], …, ξₘ] v = m! A_{m,x}(ξ₁ ⊗ ⋯ ⊗ ξₘ ⊗ v)`. -/
theorem sectionCommutatorSymbol_eq_factorial_smul_of_forall_apply_eq_sum {m : ℕ}
    (P : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m)
    (A : ∀ (j : ℕ) (x : M),
      ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ TangentSpace I x) (V x) →ₗ[ℝ] W x)
    (h : ∀ σ, (P : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F', W⟯) σ x =
      ∑ j ∈ Finset.range (m + 1), A j x (iteratedCovariantDerivative covT cov j σ x))
    (hx : I.IsInteriorPoint x)
    (hA : ∀ (τ : Equiv.Perm (Fin m))
      (a : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ TangentSpace I x) (V x)),
      A m x (a.domDomCongr τ) = A m x a)
    (ξ : Fin m → TangentSpace I x →L[ℝ] ℝ) (v : V x) :
    sectionCommutatorSymbol I hx P ξ v = m.factorial •
      A m x ((ContinuousMultilinearMap.mkPiRing ℝ (Fin m) v).compContinuousLinearMap ξ) := by
  rw [sectionCommutatorSymbol_eq_of_forall_apply_eq_sum covT cov P A h, map_sum]
  -- Each summand is the tensor `ξ₁ ⊗ ⋯ ⊗ ξₘ ⊗ v` with its arguments permuted.
  have hτ (τ : Equiv.Perm (Fin m)) :
      A m x ((ContinuousMultilinearMap.mkPiRing ℝ (Fin m) v).compContinuousLinearMap (ξ ∘ τ)) =
        A m x ((ContinuousMultilinearMap.mkPiRing ℝ (Fin m) v).compContinuousLinearMap ξ) := by
    rw [← hA τ]
    congr 1
    ext u
    simp only [ContinuousMultilinearMap.domDomCongr_apply,
      ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousMultilinearMap.mkPiRing_apply, Function.comp_apply]
    exact congrArg (· • v) (Equiv.prod_comp τ fun i ↦ ξ i (u i))
  simp [hτ, Fintype.card_perm]

/-- **The principal symbol of `∑_{j ≤ m} A_j ∘ ∇ʲ`.** If an operator `P` of order at most `m`
satisfies `(P σ)(x) = ∑_{j ≤ m} A_{j,x}((∇ʲσ)(x))` for all smooth sections `σ` at an interior
point `x`, then its principal symbol at `x` is
`σ(P)(ξ) v = A_{m,x}(ξ ⊗ ⋯ ⊗ ξ ⊗ v)`, the top coefficient applied to the multilinear map
`(u₁, …, uₘ) ↦ ξ(u₁) ⋯ ξ(uₘ) v`. -/
theorem sectionPrincipalSymbol_eq_of_forall_apply_eq_sum {m : ℕ}
    (P : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m)
    (A : ∀ (j : ℕ) (x : M),
      ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ TangentSpace I x) (V x) →ₗ[ℝ] W x)
    (h : ∀ σ, (P : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F', W⟯) σ x =
      ∑ j ∈ Finset.range (m + 1), A j x (iteratedCovariantDerivative covT cov j σ x))
    (hx : I.IsInteriorPoint x) (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x) :
    sectionPrincipalSymbol I hx P ξ v =
      A m x ((ContinuousMultilinearMap.mkPiRing ℝ (Fin m) v).compContinuousLinearMap
        fun _ ↦ ξ) := by
  rw [← sectionPrincipalSymbol_iteratedCovariantDerivativeLinearMap covT cov hx,
    sectionPrincipalSymbol_def, sectionPrincipalSymbol_def, LinearMap.smul_apply,
    LinearMap.smul_apply, map_smul,
    sectionCommutatorSymbol_eq_of_forall_apply_eq_sum covT cov P A h,
    sectionCommutatorSymbol_iteratedCovariantDerivativeLinearMap]

end CovariantDerivative
