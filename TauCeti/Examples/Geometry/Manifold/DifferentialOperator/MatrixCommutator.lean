/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.Geometry.Manifold.DifferentialOperator.PrincipalSymbol.BundleMap
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.DifferentialOperator
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Trivial
import TauCeti.Geometry.Manifold.VectorBundle.Trivial

/-!
# Commutators of matrix-valued operators need not lose an order

For operators `P` and `Q` on the smooth sections of a vector bundle, of orders at most `m` and `k`,
the commutator `⁅P, Q⁆` has order at most `m + k`, and on a boundaryless manifold it has order at
most `m + k - 1` exactly when the principal symbols of `P` and `Q` commute at every covector
(`TauCeti.lie_mem_differentialOperators_iff_forall_commute`). For operators on functions the
symbols are scalars and always commute; on a bundle of rank at least two they are matrices. This
file checks on the trivial bundle `M × ℝ^ι` that the one-order drop genuinely needs the
commutation.

Let `X` be a smooth vector field and `∇_X` the derivative of sections of `M × ℝ^ι` along `X` for
the flat connection `d` (`CovariantDerivative.trivial`). A constant matrix `A` acts on the
sections by an operator of order `0` (`matrixAction A`), and `A ∇_X` (`matrixDeriv A X`) is an
operator of order `1` with principal symbol `ξ ↦ ξ(X) A` (`sectionPrincipalSymbol_matrixDeriv`).
For a second constant matrix `B`:

* the commutator is `⁅A ∇_X, B⁆ = ⁅A, B⁆ ∇_X`, since `d` commutes with constant matrices
  (`lie_matrixDeriv_matrixAction`);
* on a boundaryless manifold it has order `0` exactly when `X = 0` or `A` and `B` commute
  (`lie_matrixDeriv_matrixAction_mem_differentialOperators_zero_iff`); the direction that needs
  the symbol calculus is `commute_of_lie_matrixDeriv_matrixAction_mem_differentialOperators_zero`,
  which applies at any interior point where `X` does not vanish;
* by contrast `∇_X` itself, whose symbol `ξ(X) Id` is scalar, commutes with every constant matrix
  `B`, so on any manifold their commutator has order `0`
  (`lie_alongVectorField_matrixAction_mem_differentialOperators_zero`).

**The check.** The `2 × 2` matrix units `e₁₂` and `e₂₁` have commutator
`⁅e₁₂, e₂₁⁆ = diag(1, -1)` (`lie_e₁₂_e₂₁`), so they do not commute. Hence on a boundaryless
manifold, for every nonzero `X` the commutator `⁅e₁₂ ∇_X, e₂₁⁆ = diag(1, -1) ∇_X` of operators of
orders `1` and `0` keeps the order `1` and does not have order `0`
(`lie_matrixDeriv_e₁₂_matrixAction_e₂₁_notMem_differentialOperators_zero`): commuting leading
symbols are necessary for the one-order drop.

## References

* A. Grothendieck, *Éléments de géométrie algébrique IV*, Quatrième partie, §16.8.
* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer,
  1993, §19 (linear differential operators between vector bundles).
-/

public section

noncomputable section

open Bundle
open scoped ContDiff Manifold Matrix

namespace TauCeti.MatrixCommutatorExample

variable {ι : Type*} [Fintype ι]

/-! ### The matrix units `e₁₂` and `e₂₁` -/

/-- The `2 × 2` matrix unit `e₁₂`. -/
abbrev e₁₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.single 0 1 1

/-- The `2 × 2` matrix unit `e₂₁`. -/
abbrev e₂₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.single 1 0 1

/-- The commutator of the matrix units: `⁅e₁₂, e₂₁⁆ = e₁₂ e₂₁ - e₂₁ e₁₂ = diag(1, -1)`. -/
theorem lie_e₁₂_e₂₁ : ⁅e₁₂, e₂₁⁆ = Matrix.diagonal ![1, -1] := by
  rw [Ring.lie_def]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The matrix units `e₁₂` and `e₂₁` do not commute. -/
theorem not_commute_e₁₂_e₂₁ : ¬Commute e₁₂ e₂₁ := fun h ↦ by
  have h₀ := congrFun (congrFun lie_e₁₂_e₂₁ 0) 0
  rw [commute_iff_lie_eq.1 h] at h₀
  simp at h₀

/-! ### Constant matrices acting on sections -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

variable (I M) in
/-- A constant matrix `A` acting on the smooth sections of the trivial bundle `M × ℝ^ι`, an
operator linear over the smooth functions, that is, of order `0`. -/
def matrixAction (A : Matrix ι ι ℝ) :
    Cₛ^∞⟮I; ι → ℝ, Bundle.Trivial M (ι → ℝ)⟯ →ₗ[C^∞⟮I, M; ℝ⟯]
      Cₛ^∞⟮I; ι → ℝ, Bundle.Trivial M (ι → ℝ)⟯ :=
  ContMDiffSection.mapFunctionLinearMap (fun _ ↦ Matrix.mulVecLin A)
    (Bundle.Trivial.contMDiff_totalSpace_map (LinearMap.toContinuousLinearMap A.mulVecLin))

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] in
@[simp]
theorem matrixAction_apply (A : Matrix ι ι ℝ) (s : Cₛ^∞⟮I; ι → ℝ, Bundle.Trivial M (ι → ℝ)⟯)
    (x : M) : matrixAction I M A s x = A *ᵥ s x :=
  ContMDiffSection.mapFunctionLinearMap_apply _ _ s x

/-- The fibre map of `matrixAction A`, its principal symbol as an operator of order `0`, is `A`
at every point. -/
@[simp]
theorem smoothSectionFiberMap_matrixAction (A : Matrix ι ι ℝ) (x : M) :
    smoothSectionFiberMap x (matrixAction I M A) = Matrix.mulVecLin A :=
  smoothSectionFiberMap_mapFunctionLinearMap x _ _

variable (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)

/-- The first-order operator `A ∇_X` on the smooth sections of `M × ℝ^ι`: the derivative along the
vector field `X` for the flat connection `d`, followed by the constant matrix `A`. -/
def matrixDeriv (A : Matrix ι ι ℝ) :
    Cₛ^∞⟮I; ι → ℝ, Bundle.Trivial M (ι → ℝ)⟯ →ₗ[ℝ] Cₛ^∞⟮I; ι → ℝ, Bundle.Trivial M (ι → ℝ)⟯ :=
  (matrixAction I M A).restrictScalars ℝ ∘ₗ
    (CovariantDerivative.trivial (I := I) (M := M) (ι → ℝ)).alongVectorField X

omit [FiniteDimensional ℝ E] [T2Space M] in
@[simp]
theorem matrixDeriv_apply (A : Matrix ι ι ℝ) (s : Cₛ^∞⟮I; ι → ℝ, Bundle.Trivial M (ι → ℝ)⟯)
    (x : M) : matrixDeriv X A s x = A *ᵥ mvfderiv I s x (X x) := by
  rw [matrixDeriv, LinearMap.comp_apply, LinearMap.restrictScalars_apply, matrixAction_apply,
    CovariantDerivative.alongVectorField_apply, CovariantDerivative.trivial_apply]

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- The zero matrix gives the zero operator: `0 ∇_X = 0`. -/
@[simp]
theorem matrixDeriv_zero : matrixDeriv X (0 : Matrix ι ι ℝ) = 0 :=
  LinearMap.ext fun s ↦ ContMDiffSection.ext fun x ↦ by
    rw [matrixDeriv_apply, LinearMap.zero_apply, ContMDiffSection.coe_zero, Pi.zero_apply]
    exact Matrix.zero_mulVec _

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- The identity matrix gives the derivative along `X`: `1 ∇_X = ∇_X`. -/
theorem matrixDeriv_one [DecidableEq ι] :
    matrixDeriv X (1 : Matrix ι ι ℝ) =
      (CovariantDerivative.trivial (I := I) (M := M) (ι → ℝ)).alongVectorField X :=
  LinearMap.ext fun s ↦ ContMDiffSection.ext fun x ↦ by
    rw [matrixDeriv_apply, Matrix.one_mulVec, CovariantDerivative.alongVectorField_apply,
      CovariantDerivative.trivial_apply]

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- `A ∇_X` has order at most one. -/
theorem matrixDeriv_mem_differentialOperators_one (A : Matrix ι ι ℝ) :
    matrixDeriv X A ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯
      Cₛ^∞⟮I; ι → ℝ, Bundle.Trivial M (ι → ℝ)⟯ Cₛ^∞⟮I; ι → ℝ, Bundle.Trivial M (ι → ℝ)⟯ 1 :=
  comp_mem_differentialOperators
    (matrixAction I M A).restrictScalars_mem_differentialOperators_zero
    ((CovariantDerivative.trivial (ι → ℝ)).alongVectorField_mem_differentialOperators_one X)

/-- **The principal symbol of `A ∇_X`** is `ξ ↦ ξ(X) A`. -/
theorem sectionPrincipalSymbol_matrixDeriv (A : Matrix ι ι ℝ) {x : M} (hx : I.IsInteriorPoint x)
    (ξ : TangentSpace I x →L[ℝ] ℝ) :
    sectionPrincipalSymbol I hx ⟨matrixDeriv X A, matrixDeriv_mem_differentialOperators_one X A⟩
      ξ = ξ (X x) • Matrix.mulVecLin A := by
  rw [sectionPrincipalSymbol_of_eq_comp_comp hx (L := LinearMap.id) (R := matrixAction I M A)
    (P := ⟨_, (CovariantDerivative.trivial (ι → ℝ)).alongVectorField_mem_differentialOperators_one
      X⟩) fun _ ↦ rfl]
  rw [smoothSectionFiberMap_id, smoothSectionFiberMap_matrixAction, LinearMap.comp_id,
    CovariantDerivative.sectionPrincipalSymbol_alongVectorField, LinearMap.comp_smul,
    LinearMap.comp_id]

/-! ### The commutator `⁅A ∇_X, B⁆` -/

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- **The commutator `⁅A ∇_X, B⁆ = ⁅A, B⁆ ∇_X`.** The flat connection commutes with constant
matrices, so only the commutator of the matrices remains. -/
theorem lie_matrixDeriv_matrixAction (A B : Matrix ι ι ℝ) :
    ⁅matrixDeriv X A, (matrixAction I M B).restrictScalars ℝ⁆ = matrixDeriv X ⁅A, B⁆ := by
  refine LinearMap.ext fun s ↦ ContMDiffSection.ext fun x ↦ ?_
  have hd : mvfderiv I (matrixAction I M B s) x (X x) = B *ᵥ mvfderiv I s x (X x) := by
    have hf : ⇑(matrixAction I M B s) =
        ⇑(LinearMap.toContinuousLinearMap (Matrix.mulVecLin B)) ∘ ⇑s :=
      funext fun y ↦ by simp
    have h := CovariantDerivative.trivial_comp_apply s.mdifferentiableAt
      (LinearMap.toContinuousLinearMap (Matrix.mulVecLin B)) (X x)
    simp only [CovariantDerivative.trivial_apply] at h
    rw [hf, h, LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply]
  simp only [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_eq_comp, LinearMap.comp_apply,
    LinearMap.restrictScalars_apply, ContMDiffSection.coe_sub, Pi.sub_apply, matrixDeriv_apply,
    matrixAction_apply, hd, Matrix.sub_mulVec, Matrix.mulVec_mulVec]

/-- **The one-order drop needs commuting matrices.** If at an interior point `x` the field `X`
does not vanish and the commutator `⁅A ∇_X, B⁆` of operators of orders `1` and `0` has order `0`,
then the matrices `A` and `B` commute: the principal symbols `ξ(X) A` and `B` commute at every
covector, and some covector `ξ` has `ξ(X x) ≠ 0`. -/
theorem commute_of_lie_matrixDeriv_matrixAction_mem_differentialOperators_zero
    {A B : Matrix ι ι ℝ} {x : M} (hx : I.IsInteriorPoint x) (hX : X x ≠ 0)
    (h : ⁅matrixDeriv X A, (matrixAction I M B).restrictScalars ℝ⁆ ∈
      differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; ι → ℝ, Bundle.Trivial M (ι → ℝ)⟯
        Cₛ^∞⟮I; ι → ℝ, Bundle.Trivial M (ι → ℝ)⟯ 0) :
    Commute A B := by
  obtain ⟨ξ, hξ⟩ : ∃ ξ : TangentSpace I x →L[ℝ] ℝ, ξ (X x) ≠ 0 :=
    SeparatingDual.exists_ne_zero (R := ℝ) (V := E) hX
  have hc := commute_sectionPrincipalSymbol_of_lie_mem_differentialOperators hx (by rfl)
    ⟨_, matrixDeriv_mem_differentialOperators_one X A⟩
    ⟨_, (matrixAction I M B).restrictScalars_mem_differentialOperators_zero⟩ h ξ
  rw [sectionPrincipalSymbol_matrixDeriv, sectionPrincipalSymbol_restrictScalars,
    smoothSectionFiberMap_matrixAction] at hc
  have hc' := hc.smul_left (ξ (X x))⁻¹
  rw [inv_smul_smul₀ hξ] at hc'
  classical exact (commute_map_iff (f := Matrix.mulVecModuleEnd) Matrix.mulVecLin_injective).1 hc'

/-- **`⁅A ∇_X, B⁆` loses an order exactly when `X = 0` or `A` and `B` commute.** On a boundaryless
manifold, the commutator of the operators `A ∇_X` and `B` of orders `1` and `0` has order `0`
exactly when the vector field `X` vanishes or the matrices `A` and `B` commute. -/
theorem lie_matrixDeriv_matrixAction_mem_differentialOperators_zero_iff
    [BoundarylessManifold I M] (A B : Matrix ι ι ℝ) :
    ⁅matrixDeriv X A, (matrixAction I M B).restrictScalars ℝ⁆ ∈
        differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; ι → ℝ, Bundle.Trivial M (ι → ℝ)⟯
          Cₛ^∞⟮I; ι → ℝ, Bundle.Trivial M (ι → ℝ)⟯ 0 ↔
      X = 0 ∨ Commute A B := by
  refine ⟨fun h ↦ or_iff_not_imp_left.2 fun hX ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨x, hx⟩ : ∃ x, X x ≠ 0 := by
      by_contra! h'
      exact hX (ContMDiffSection.ext h')
    exact commute_of_lie_matrixDeriv_matrixAction_mem_differentialOperators_zero X
      BoundarylessManifold.isInteriorPoint hx h
  · -- In both cases the commutator `⁅A, B⁆ ∇_X` is zero.
    have h0 : matrixDeriv X ⁅A, B⁆ = 0 := by
      rcases h with rfl | h
      · refine LinearMap.ext fun s ↦ ContMDiffSection.ext fun x ↦ ?_
        simp only [matrixDeriv_apply, ContMDiffSection.coe_zero, Pi.zero_apply, map_zero]
        exact Matrix.mulVec_zero _
      · exact commute_iff_lie_eq.1 h ▸ matrixDeriv_zero X
    rw [lie_matrixDeriv_matrixAction, h0]
    exact zero_mem _

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- **Scalar symbols always give the one-order drop.** The derivative `∇_X = 1 ∇_X` along `X`,
whose principal symbol `ξ(X) Id` is scalar, commutes with every constant matrix `B`, since
`⁅1, B⁆ = 0`. So on any manifold their commutator has order `0`. -/
theorem lie_alongVectorField_matrixAction_mem_differentialOperators_zero (B : Matrix ι ι ℝ) :
    ⁅(CovariantDerivative.trivial (I := I) (M := M) (ι → ℝ)).alongVectorField X,
        (matrixAction I M B).restrictScalars ℝ⁆ ∈
      differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; ι → ℝ, Bundle.Trivial M (ι → ℝ)⟯
        Cₛ^∞⟮I; ι → ℝ, Bundle.Trivial M (ι → ℝ)⟯ 0 := by
  classical
  rw [← matrixDeriv_one, lie_matrixDeriv_matrixAction, (Commute.one_left B).lie_eq,
    matrixDeriv_zero]
  exact zero_mem _

/-! ### The check with `e₁₂` and `e₂₁` -/

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- **`⁅e₁₂ ∇_X, e₂₁⁆ = diag(1, -1) ∇_X`.** -/
theorem lie_matrixDeriv_e₁₂_matrixAction_e₂₁ :
    ⁅matrixDeriv X e₁₂, (matrixAction I M e₂₁).restrictScalars ℝ⁆ =
      matrixDeriv X (Matrix.diagonal ![1, -1]) := by
  rw [lie_matrixDeriv_matrixAction, lie_e₁₂_e₂₁]

/-- **Commuting leading symbols are necessary for the one-order drop.** On a boundaryless
manifold and for a vector field `X ≠ 0`, the commutator `⁅e₁₂ ∇_X, e₂₁⁆ = diag(1, -1) ∇_X` of
operators of orders `1` and `0` on the sections of `M × ℝ²` does not have order `0`: the principal
symbols `ξ(X) e₁₂` and `e₂₁` do not commute. -/
theorem lie_matrixDeriv_e₁₂_matrixAction_e₂₁_notMem_differentialOperators_zero
    [BoundarylessManifold I M] (hX : X ≠ 0) :
    ⁅matrixDeriv X e₁₂, (matrixAction I M e₂₁).restrictScalars ℝ⁆ ∉
      differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; Fin 2 → ℝ, Bundle.Trivial M (Fin 2 → ℝ)⟯
        Cₛ^∞⟮I; Fin 2 → ℝ, Bundle.Trivial M (Fin 2 → ℝ)⟯ 0 := by
  rw [lie_matrixDeriv_matrixAction_mem_differentialOperators_zero_iff]
  exact fun h ↦ h.elim hX not_commute_e₁₂_e₂₁

end TauCeti.MatrixCommutatorExample
