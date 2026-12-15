/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialOperator.ConnectionExpansion.Symmetric
public import TauCeti.Topology.Algebra.Module.Multilinear.Symmetrize
import TauCeti.Geometry.Manifold.VectorBundle.ContinuousMultilinearMap.Symmetric

/-!
# The expansion `∑ A_j ∘ Sym^j ∇ʲ` in the symmetrized covariant derivatives

Let `V` and `W` be smooth real vector bundles over a finite-dimensional manifold `M`, with a
smooth connection `∇` on `V` and a smooth connection `∇ᵀ` on the tangent bundle, for instance the
Levi-Civita connection of a Riemannian metric. The `j`-th covariant derivative `∇ʲσ` of a section
`σ` of `V` (`CovariantDerivative.iteratedCovariantDerivative`) is a section of the bundle
`Mult^j(TM, V)` of `V`-valued covariant tensors of rank `j`. In general it is not symmetric:
already for `j = 2` its antisymmetric part involves the curvature of `∇` and the torsion of `∇ᵀ`.
Its **symmetrization**

`(Sym^j ∇ʲσ)(x)(u₁, …, u_j) = (1 / j!) ∑_τ (∇ʲσ)(x)(u_{τ 1}, …, u_{τ j})`

(`CovariantDerivative.symmetrizedIteratedCovariantDerivative`) is a smooth section of
`Mult^j(TM, V)` (`CovariantDerivative.contMDiff_symmetrizedIteratedCovariantDerivative`) with
values in the symmetric tensors `Sym^j(T*M) ⊗ V`
(`CovariantDerivative.symmetrizedIteratedCovariantDerivative_mem_symmetric`). In degrees `0` and
`1` it is `∇ʲσ` itself, and in every degree it agrees with `∇ʲσ` on the diagonal,
`(Sym^j ∇ʲσ)(u, …, u) = (∇ʲσ)(u, …, u)`.

This file writes the expansion of a differential operator `P : Γ(V) → Γ(W)` of order at most `m`
in Grothendieck's sense (`TauCeti.differentialOperators`) through these symmetrized derivatives:

`(P σ)(x) = ∑_{j ≤ m} A_{j,x}((Sym^j ∇ʲσ)(x))`

with the expansion coefficients `A_j` of `CovariantDerivative.expansionCoefficient`
(`CovariantDerivative.apply_eq_sum_expansionCoefficient_symmetrizedIteratedCovariantDerivative`).
In this form the coefficients are unique as maps on the symmetric tensors, with no symmetry
assumption on the coefficients: for arbitrary linear maps `B_{j,x} : Mult^j(T_xM, V_x) → W_x`,
`(P σ)(x) = ∑_{j ≤ m} B_{j,x}((Sym^j ∇ʲσ)(x))` for all `σ` and `x` exactly when every `B_j` with
`j ≤ m` agrees with `A_j` on the symmetric tensors
(`CovariantDerivative.forall_apply_eq_sum_symmetrizedIteratedCovariantDerivative_iff`).
In the expansion `∑ B_j ∘ ∇ʲ` through the unsymmetrized derivatives, uniqueness needs the
coefficients themselves to be symmetric
(`CovariantDerivative.forall_sum_iteratedCovariantDerivative_eq_iff`).
Conversely, every operator of the form `∑_{j ≤ m} B_j ∘ Sym^j ∇ʲ` has order at most `m`
(`CovariantDerivative.mem_differentialOperators_of_forall_apply_eq_sum_symmetrized`), and its
principal symbol is `σ(P)(ξ) v = B_{m,x}(ξ ⊗ ⋯ ⊗ ξ ⊗ v)`
(`CovariantDerivative.sectionPrincipalSymbol_eq_of_forall_apply_eq_sum_symmetrized`): the top
coefficient on the symmetric tensors `ξ ⊗ ⋯ ⊗ ξ ⊗ v` is the principal symbol, whichever
connections are used.

All of this follows from the expansion through `∇ʲ` because the coefficients there are invariant
under permuting the arguments of a tensor
(`CovariantDerivative.expansionCoefficient_domDomCongr`), so that they take the same value on a
tensor and on its symmetrization
(`ContinuousMultilinearMap.map_symmetrize_of_forall_domDomCongr`), while `B ∘ Sym` is invariant
under permuting the arguments for every `B` (`ContinuousMultilinearMap.symmetrize_domDomCongr`).

## Main definitions

* `CovariantDerivative.symmetrizedIteratedCovariantDerivative covT cov j σ`: the symmetrized
  covariant derivative `Sym^j ∇ʲσ`.

## Main results

* `CovariantDerivative.contMDiff_symmetrizedIteratedCovariantDerivative`: `Sym^j ∇ʲσ` is a
  smooth section of `Mult^j(TM, V)`.
* `CovariantDerivative.symmetrizedIteratedCovariantDerivative_mem_symmetric`: its values are
  symmetric tensors.
* `CovariantDerivative.apply_eq_sum_expansionCoefficient_symmetrizedIteratedCovariantDerivative`:
  the expansion `(P σ)(x) = ∑_{j ≤ m} A_{j,x}((Sym^j ∇ʲσ)(x))`.
* `CovariantDerivative.forall_sum_apply_symmetrizedIteratedCovariantDerivative_eq_iff`,
  `CovariantDerivative.forall_apply_eq_sum_symmetrizedIteratedCovariantDerivative_iff`:
  uniqueness of the coefficients on the symmetric tensors.
* `CovariantDerivative.mem_differentialOperators_of_forall_apply_eq_sum_symmetrized`,
  `CovariantDerivative.sectionPrincipalSymbol_eq_of_forall_apply_eq_sum_symmetrized`: an operator
  `∑_{j ≤ m} B_j ∘ Sym^j ∇ʲ` has order at most `m` and principal symbol `B_m(ξ ⊗ ⋯ ⊗ ξ ⊗ ·)`.

## References

* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer,
  1993, §§12, 19 (jets and linear differential operators between vector bundles).
-/

public section

noncomputable section

open Bundle TauCeti ContinuousMultilinearMap
open scoped ContDiff Manifold

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {W : M → Type*} [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)]
  (covT : CovariantDerivative I E (TangentSpace I : M → Type _))
  (cov : CovariantDerivative I F V)

/-! ### The symmetrized covariant derivatives -/

/-- The **symmetrized covariant derivative** `Sym^j ∇ʲσ` of a section `σ` of `V`: at each point,
the symmetrization `(1 / j!) ∑_τ (∇ʲσ)(x)(u_{τ 1}, …, u_{τ j})` of the `j`-th covariant derivative
`∇ʲσ` for the connections `∇` on `V` and `∇ᵀ` on `TM`. Its values are symmetric tensors, in
`Sym^j(T*M) ⊗ V`. -/
def symmetrizedIteratedCovariantDerivative (j : ℕ) (σ : Π x : M, V x) (x : M) :
    ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ TangentSpace I x) (V x) :=
  symmetrize ℝ (Fin j) (TangentSpace I x) (V x) (iteratedCovariantDerivative covT cov j σ x)

theorem symmetrizedIteratedCovariantDerivative_def (j : ℕ) (σ : Π x : M, V x) (x : M) :
    symmetrizedIteratedCovariantDerivative covT cov j σ x =
      symmetrize ℝ (Fin j) (TangentSpace I x) (V x)
        (iteratedCovariantDerivative covT cov j σ x) :=
  (rfl)

/-- The symmetrized covariant derivative is symmetric: its values are symmetric tensors. -/
@[simp]
theorem symmetrizedIteratedCovariantDerivative_mem_symmetric (j : ℕ) (σ : Π x : M, V x) (x : M) :
    symmetrizedIteratedCovariantDerivative covT cov j σ x ∈
      symmetric ℝ (TangentSpace I x) (V x) (Fin j) := by
  rw [symmetrizedIteratedCovariantDerivative_def]
  exact symmetrize_mem_symmetric _

/-- In degree `0` there is nothing to symmetrize: `Sym⁰ ∇⁰σ = ∇⁰σ`, the value of `σ`. -/
@[simp]
theorem symmetrizedIteratedCovariantDerivative_zero (σ : Π x : M, V x) :
    symmetrizedIteratedCovariantDerivative covT cov 0 σ =
      iteratedCovariantDerivative covT cov 0 σ :=
  funext fun _ ↦ by
    rw [symmetrizedIteratedCovariantDerivative_def, symmetrize_eq_self_of_subsingleton]

/-- In degree `1` there is nothing to symmetrize: `Sym¹ ∇σ = ∇σ`. -/
@[simp]
theorem symmetrizedIteratedCovariantDerivative_one (σ : Π x : M, V x) :
    symmetrizedIteratedCovariantDerivative covT cov 1 σ =
      iteratedCovariantDerivative covT cov 1 σ :=
  funext fun _ ↦ by
    rw [symmetrizedIteratedCovariantDerivative_def, symmetrize_eq_self_of_subsingleton]

/-- On the diagonal the symmetrized covariant derivative agrees with the covariant derivative:
`(Sym^j ∇ʲσ)(x)(u, …, u) = (∇ʲσ)(x)(u, …, u)`. -/
@[simp]
theorem symmetrizedIteratedCovariantDerivative_apply_const (j : ℕ) (σ : Π x : M, V x) (x : M)
    (u : TangentSpace I x) :
    symmetrizedIteratedCovariantDerivative covT cov j σ x (fun _ ↦ u) =
      iteratedCovariantDerivative covT cov j σ x (fun _ ↦ u) := by
  rw [symmetrizedIteratedCovariantDerivative_def, symmetrize_apply_const]

/-- A sum `∑_{j ≤ m} B_{j,x}((Sym^j ∇ʲσ)(x))` is the sum `∑_{j ≤ m} (B_{j,x} ∘ Sym)((∇ʲσ)(x))` of
the coefficients `B_j ∘ Sym` applied to the unsymmetrized covariant derivatives. -/
private theorem sum_symmetrizedIteratedCovariantDerivative_eq {m : ℕ}
    (B : ∀ (j : ℕ) (x : M),
      ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ TangentSpace I x) (V x) →ₗ[ℝ] W x)
    (σ : Π x : M, V x) (x : M) :
    ∑ j ∈ Finset.range (m + 1), B j x (symmetrizedIteratedCovariantDerivative covT cov j σ x) =
      ∑ j ∈ Finset.range (m + 1),
        (B j x ∘ₗ (symmetrize ℝ (Fin j) (TangentSpace I x) (V x)).toLinearMap)
          (iteratedCovariantDerivative covT cov j σ x) := by
  simp only [symmetrizedIteratedCovariantDerivative_def, LinearMap.comp_apply,
    ContinuousLinearMap.coe_coe]

variable [T2Space M] [ContMDiffVectorBundle ∞ F V I] [ContMDiffCovariantDerivative covT ∞]
  [ContMDiffCovariantDerivative cov ∞]

/-- **The symmetrized covariant derivative is smooth**: `Sym^j ∇ʲσ` is a smooth section of the
bundle `Mult^j(TM, V)`, for a smooth section `σ` of `V`. -/
theorem contMDiff_symmetrizedIteratedCovariantDerivative (j : ℕ) (σ : Cₛ^∞⟮I; F, V⟯) :
    ContMDiff I (I.prod 𝓘(ℝ, ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E) F)) ∞
      (fun x ↦ TotalSpace.mk' (ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E) F)
        (E := fun y ↦ ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ TangentSpace I y) (V y)) x
        (symmetrizedIteratedCovariantDerivative covT cov j σ x)) := by
  simp_rw [symmetrizedIteratedCovariantDerivative_def]
  exact contMDiff_totalSpace_symmetrize.comp
    (contMDiff_iteratedCovariantDerivative covT cov (by simpa using σ.contMDiff) j)

/-! ### Uniqueness on the symmetric tensors -/

/-- **Uniqueness of the coefficients of `∑_{j ≤ m} B_j ∘ Sym^j ∇ʲ` on the symmetric tensors.** Let
`B_{j,x}` and `B'_{j,x}` be any linear maps `Mult^j(T_xM, V_x) → W_x` at an interior point `x`.
Then `∑_{j ≤ m} B_{j,x}((Sym^j ∇ʲσ)(x)) = ∑_{j ≤ m} B'_{j,x}((Sym^j ∇ʲσ)(x))` for all smooth
sections `σ` if and only if `B_{j,x}` and `B'_{j,x}` agree on the symmetric tensors for all
`j ≤ m`. No symmetry of the coefficients is assumed. -/
theorem forall_sum_apply_symmetrizedIteratedCovariantDerivative_eq_iff [FiniteDimensional ℝ F]
    {x : M} (hx : I.IsInteriorPoint x) {m : ℕ}
    {B B' : ∀ (j : ℕ) (x : M),
      ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ TangentSpace I x) (V x) →ₗ[ℝ] W x} :
    (∀ σ : Cₛ^∞⟮I; F, V⟯,
      ∑ j ∈ Finset.range (m + 1), B j x (symmetrizedIteratedCovariantDerivative covT cov j σ x) =
        ∑ j ∈ Finset.range (m + 1),
          B' j x (symmetrizedIteratedCovariantDerivative covT cov j σ x)) ↔
      ∀ j ≤ m, ∀ a ∈ symmetric ℝ (TangentSpace I x) (V x) (Fin j), B j x a = B' j x a := by
  simp_rw [sum_symmetrizedIteratedCovariantDerivative_eq,
    ← comp_symmetrize_eq_comp_symmetrize_iff (L := B _ x) (L' := B' _ x)]
  -- The coefficients `B_j ∘ Sym` are invariant under permuting the arguments of a tensor.
  exact forall_sum_apply_iteratedCovariantDerivative_eq_iff covT cov
    (A := fun j y ↦ B j y ∘ₗ (symmetrize ℝ (Fin j) (TangentSpace I y) (V y)).toLinearMap)
    (B := fun j y ↦ B' j y ∘ₗ (symmetrize ℝ (Fin j) (TangentSpace I y) (V y)).toLinearMap)
    hx (fun _ _ _ _ ↦ by simp) fun _ _ _ _ ↦ by simp

/-! ### Operators of the form `∑ B_j ∘ Sym^j ∇ʲ` -/

variable {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  [TopologicalSpace (TotalSpace F' W)] [∀ x, TopologicalSpace (W x)] [FiberBundle F' W]
  [VectorBundle ℝ F' W]

/-- **Operators of the form `∑_{j ≤ m} B_j ∘ Sym^j ∇ʲ` have order at most `m`.** If
`(Q σ)(x) = ∑_{j ≤ m} B_{j,x}((Sym^j ∇ʲσ)(x))` for all smooth sections `σ`, for any fibrewise
linear maps `B_{j,x} : Mult^j(T_xM, V_x) → W_x`, then `Q` is a differential operator of order at
most `m`. -/
theorem mem_differentialOperators_of_forall_apply_eq_sum_symmetrized {m : ℕ}
    {Q : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F', W⟯}
    (B : ∀ (j : ℕ) (x : M),
      ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ TangentSpace I x) (V x) →ₗ[ℝ] W x)
    (h : ∀ σ x, Q σ x = ∑ j ∈ Finset.range (m + 1),
      B j x (symmetrizedIteratedCovariantDerivative covT cov j σ x)) :
    Q ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m :=
  mem_differentialOperators_of_forall_apply_eq_sum covT cov _ fun σ x ↦ by
    rw [h, sum_symmetrizedIteratedCovariantDerivative_eq]

/-- **The principal symbol of `∑_{j ≤ m} B_j ∘ Sym^j ∇ʲ`.** If an operator `P` of order at most
`m` satisfies `(P σ)(x) = ∑_{j ≤ m} B_{j,x}((Sym^j ∇ʲσ)(x))` for all smooth sections `σ` at an
interior point `x`, then its principal symbol at `x` is `σ(P)(ξ) v = B_{m,x}(ξ ⊗ ⋯ ⊗ ξ ⊗ v)`, the
top coefficient applied to the symmetric tensor `(u₁, …, uₘ) ↦ ξ(u₁) ⋯ ξ(uₘ) v`. -/
theorem sectionPrincipalSymbol_eq_of_forall_apply_eq_sum_symmetrized [FiniteDimensional ℝ F]
    {m : ℕ} {x : M} (P : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m)
    (B : ∀ (j : ℕ) (x : M),
      ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ TangentSpace I x) (V x) →ₗ[ℝ] W x)
    (h : ∀ σ, (P : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F', W⟯) σ x = ∑ j ∈ Finset.range (m + 1),
      B j x (symmetrizedIteratedCovariantDerivative covT cov j σ x))
    (hx : I.IsInteriorPoint x) (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x) :
    sectionPrincipalSymbol I hx P ξ v =
      B m x ((ContinuousMultilinearMap.mkPiRing ℝ (Fin m) v).compContinuousLinearMap
        fun _ ↦ ξ) := by
  rw [sectionPrincipalSymbol_eq_of_forall_apply_eq_sum covT cov P _
    (fun σ ↦ by rw [h, sum_symmetrizedIteratedCovariantDerivative_eq]) hx ξ v,
    LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
    symmetrize_eq_self_iff.2 (mkPiRing_compContinuousLinearMap_const_mem_symmetric ξ v)]

/-! ### The expansion of a differential operator -/

variable [FiniteDimensional ℝ F] [BoundarylessManifold I M]

/-- **The expansion of a differential operator in the symmetrized covariant derivatives.** For an
operator `P` of order at most `m` and smooth connections `∇` on `V` and `∇ᵀ` on the tangent
bundle, `(P σ)(x) = ∑_{j ≤ m} A_{j,x}((Sym^j ∇ʲσ)(x))`, where `A_j` are the expansion
coefficients of `P` (`CovariantDerivative.expansionCoefficient`), smooth bundle maps whose top
member `A_m` is the leading coefficient of `P`. -/
theorem apply_eq_sum_expansionCoefficient_symmetrizedIteratedCovariantDerivative {m : ℕ}
    (P : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m)
    (σ : Cₛ^∞⟮I; F, V⟯) (x : M) :
    (P : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F', W⟯) σ x = ∑ j ∈ Finset.range (m + 1),
      cov.expansionCoefficient covT P j x
        (symmetrizedIteratedCovariantDerivative covT cov j σ x) := by
  rw [apply_eq_sum_expansionCoefficient cov covT P σ x]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  -- The coefficients are invariant under permuting arguments, so they only see `Sym`.
  rw [symmetrizedIteratedCovariantDerivative_def,
    map_symmetrize_of_forall_domDomCongr _ (cov.expansionCoefficient_domDomCongr covT P j x)]

/-- **Characterization of the coefficients of `∑_{j ≤ m} B_j ∘ Sym^j ∇ʲ`.** For an operator `P` of
order at most `m` and any linear maps `B_{j,x} : Mult^j(T_xM, V_x) → W_x`,
`(P σ)(x) = ∑_{j ≤ m} B_{j,x}((Sym^j ∇ʲσ)(x))` for all smooth sections `σ` and points `x` exactly
when, for every `j ≤ m`, `B_j` agrees on the symmetric tensors `Sym^j(T*M) ⊗ V` with the expansion
coefficient `A_j` of `P` (`CovariantDerivative.expansionCoefficient`). -/
theorem forall_apply_eq_sum_symmetrizedIteratedCovariantDerivative_iff {m : ℕ}
    (P : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m)
    {B : ∀ (j : ℕ) (x : M),
      ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ TangentSpace I x) (V x) →ₗ[ℝ] W x} :
    (∀ (σ : Cₛ^∞⟮I; F, V⟯) (x : M), (P : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F', W⟯) σ x =
        ∑ j ∈ Finset.range (m + 1),
          B j x (symmetrizedIteratedCovariantDerivative covT cov j σ x)) ↔
      ∀ j ≤ m, ∀ (x : M), ∀ a ∈ symmetric ℝ (TangentSpace I x) (V x) (Fin j),
        B j x a = cov.expansionCoefficient covT P j x a := by
  simp_rw [apply_eq_sum_expansionCoefficient_symmetrizedIteratedCovariantDerivative covT cov P,
    eq_comm (a := ∑ j ∈ Finset.range (m + 1), cov.expansionCoefficient covT P j _ _)]
  refine ⟨fun h j hj x ↦ ?_, fun h σ x ↦ ?_⟩
  · exact (forall_sum_apply_symmetrizedIteratedCovariantDerivative_eq_iff covT cov
      BoundarylessManifold.isInteriorPoint).1 (h · x) j hj
  · exact (forall_sum_apply_symmetrizedIteratedCovariantDerivative_eq_iff covT cov
      BoundarylessManifold.isInteriorPoint).2 (fun j hj ↦ h j hj x) σ


end CovariantDerivative
