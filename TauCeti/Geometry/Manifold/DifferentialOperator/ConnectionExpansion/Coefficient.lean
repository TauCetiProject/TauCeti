/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialOperator.PrincipalSymbol.LeadingCoefficient
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.IteratedCovariantDerivative

/-!
# Operators of order `m` through iterated covariant derivatives

Let `V` and `W` be smooth real vector bundles over a boundaryless finite-dimensional manifold `M`,
with `V` of finite rank, let `∇` be a smooth connection on `V` and `∇ᵀ` a smooth connection on the
tangent bundle. This file proves that every differential operator `P : Γ(V) → Γ(W)` of order at
most `m`, in Grothendieck's sense (`TauCeti.differentialOperators`), is

`(P σ)(x) = ∑_{j ≤ m} A_j((∇ʲσ)(x))`,

where `∇ʲσ` is the iterated covariant derivative of `σ`
(`CovariantDerivative.iteratedCovariantDerivative`), a section of the bundle `Mult^j(TM, V)` of
continuous multilinear maps `T_xM × ⋯ × T_xM → V_x`, and the coefficients `A_j` are bundle maps
`Mult^j(TM, V) → W` sending smooth sections to smooth sections. The orders one and two of this
expansion are `CovariantDerivative.apply_eq_sectionPrincipalCoefficient_add_zerothCoefficient` and
`CovariantDerivative.apply_eq_sectionSecondOrderCoefficient_add`.

* The top coefficient `A_m` is the leading coefficient `TauCeti.sectionLeadingCoefficient` of `P`,
  which is defined from the commutator symbol of `P` and does not depend on the connections. On the
  symmetric tensors `ξ ⊗ ⋯ ⊗ ξ ⊗ v` it is the principal symbol of `P`.
* The operator `σ ↦ A_m(∇ᵐσ)` (`CovariantDerivative.leadingPart`) is the composition of `∇ᵐ`, of
  order at most `m` with principal symbol `ξ ↦ ξ ⊗ ⋯ ⊗ ξ ⊗ ·`, with the bundle map `A_m`. So it has
  order at most `m` and the same principal symbol as `P`
  (`CovariantDerivative.sectionPrincipalSymbol_leadingPart`). Hence `P - A_m ∘ ∇ᵐ`
  (`CovariantDerivative.lowerOrderRemainder`) has order at most `m - 1`, and for `m = 0` the
  operator `P` is `A_0 ∘ ∇⁰` itself.
* The lower coefficients `A_j`, `j < m`, are by recursion those of `P - A_m ∘ ∇ᵐ`
  (`CovariantDerivative.expansionCoefficient`).

## Main definitions

* `CovariantDerivative.leadingPart cov covT P`: the operator `σ ↦ A_m(∇ᵐσ)` for an operator `P` of
  order at most `m`.
* `CovariantDerivative.lowerOrderRemainder cov covT P`: the operator `P - A_{m+1} ∘ ∇ᵐ⁺¹`, of order
  at most `m`, for an operator `P` of order at most `m + 1`.
* `CovariantDerivative.expansionCoefficient cov covT P j x`: the coefficient
  `A_{j,x} : Mult^j(T_xM, V_x) → W_x` of the expansion of `P`.

## Main results

* `CovariantDerivative.sub_leadingPart_mem_differentialOperators`: `P - A_{m+1} ∘ ∇ᵐ⁺¹` has order
  at most `m`.
* `CovariantDerivative.expansionCoefficient_self`: the top coefficient is the leading coefficient,
  independent of the connections.
* `CovariantDerivative.contMDiff_expansionCoefficient`: the coefficients are smooth bundle maps.
* `CovariantDerivative.expansionCoefficient_domDomCongr`: the coefficients are symmetric.
* `CovariantDerivative.apply_eq_sum_expansionCoefficient`: the expansion
  `(P σ)(x) = ∑_{j ≤ m} A_j((∇ʲσ)(x))`.

## References

* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer,
  1993, §§12, 19 (jets and linear differential operators between vector bundles).
* R. O. Wells, *Differential Analysis on Complex Manifolds*, 3rd ed., Springer GTM 65 (2008),
  Chapter IV, §2 (differential operators and their symbols).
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

/-! ### The leading part -/

/-- The leading coefficient of `P`, as a map from the smooth sections of `Mult^m(TM, V)` to those of
`W`, linear over the smooth functions. -/
private def leadingCoefficientMap
    (P : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m) :
    Cₛ^∞⟮I; ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) F,
        fun x ↦ ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ TangentSpace I x) (V x)⟯
      →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F', W⟯ where
  toFun θ := ⟨fun x ↦ sectionLeadingCoefficient I BoundarylessManifold.isInteriorPoint P (θ x),
    contMDiff_sectionLeadingCoefficient P θ.contMDiff⟩
  map_add' θ θ' := ContMDiffSection.ext fun x ↦ by simp
  map_smul' f θ := ContMDiffSection.ext fun x ↦ by simp

@[simp]
private theorem leadingCoefficientMap_apply
    (P : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m)
    (θ : Cₛ^∞⟮I; ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) F,
        fun x ↦ ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ TangentSpace I x) (V x)⟯) (x : M) :
    leadingCoefficientMap P θ x =
      sectionLeadingCoefficient I BoundarylessManifold.isInteriorPoint P (θ x) :=
  rfl

/-- The bundle map `A_m`, of order zero, composed with `∇ᵐ`, of order at most `m`, has order at
most `0 + m`. -/
private theorem comp_leadingCoefficientMap_mem_differentialOperators
    (P : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m) :
    (leadingCoefficientMap P).restrictScalars ℝ ∘ₗ iteratedCovariantDerivativeLinearMap covT cov m ∈
      differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ (0 + m) :=
  comp_mem_differentialOperators
    (LinearMap.restrictScalars_mem_differentialOperators_zero (leadingCoefficientMap P))
    (iteratedCovariantDerivativeLinearMap_mem_differentialOperators covT cov m)

/-- **The leading part of an operator relative to connections**: the operator `σ ↦ A_m(∇ᵐσ)` on
smooth sections, where `A_m` is the leading coefficient `TauCeti.sectionLeadingCoefficient` of an
operator `P : Γ(V) → Γ(W)` of order at most `m`, and `∇ᵐσ` is the `m`-th iterated covariant
derivative of `σ` for the connections `∇` on `V` and `∇ᵀ` on the tangent bundle. It has order at
most `m` (`CovariantDerivative.leadingPart_mem_differentialOperators`) and the principal symbol of
`P` (`CovariantDerivative.sectionPrincipalSymbol_leadingPart`). -/
def leadingPart (P : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m) :
    Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F', W⟯ :=
  (leadingCoefficientMap P).restrictScalars ℝ ∘ₗ iteratedCovariantDerivativeLinearMap covT cov m

private theorem leadingPart_eq_comp
    (P : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m) :
    cov.leadingPart covT P =
      (leadingCoefficientMap P).restrictScalars ℝ ∘ₗ
        iteratedCovariantDerivativeLinearMap covT cov m :=
  rfl

@[simp]
theorem leadingPart_apply
    (P : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m)
    (σ : Cₛ^∞⟮I; F, V⟯) (x : M) :
    cov.leadingPart covT P σ x = sectionLeadingCoefficient I BoundarylessManifold.isInteriorPoint P
      (iteratedCovariantDerivative covT cov m σ x) := by
  simp [leadingPart_eq_comp, iteratedCovariantDerivativeLinearMap_apply]

/-- **The leading part has order at most `m`.** -/
theorem leadingPart_mem_differentialOperators
    (P : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m) :
    cov.leadingPart covT P ∈
      differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m := by
  rw [leadingPart_eq_comp]
  exact differentialOperators_mono (zero_add m).le
    (comp_leadingCoefficientMap_mem_differentialOperators cov covT P)

/-- **The principal symbol of the leading part is that of the operator**:
`σ(A_m ∘ ∇ᵐ)(ξ) v = A_m(ξ ⊗ ⋯ ⊗ ξ ⊗ v) = σ(P)(ξ) v`. -/
@[simp]
theorem sectionPrincipalSymbol_leadingPart {x : M} (hx : I.IsInteriorPoint x)
    (P : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m)
    (ξ : TangentSpace I x →L[ℝ] ℝ) :
    sectionPrincipalSymbol I hx
        ⟨cov.leadingPart covT P, cov.leadingPart_mem_differentialOperators covT P⟩ ξ =
      sectionPrincipalSymbol I hx P ξ := by
  -- The leading part is the bundle map `A_m`, of order zero, composed with `∇ᵐ`.
  have h := sectionPrincipalSymbol_comp hx
    ⟨_, LinearMap.restrictScalars_mem_differentialOperators_zero (leadingCoefficientMap P)⟩
    ⟨_, iteratedCovariantDerivativeLinearMap_mem_differentialOperators covT cov m⟩ ξ
  dsimp only at h
  have hA : smoothSectionFiberMap x (leadingCoefficientMap P) =
      sectionLeadingCoefficient I BoundarylessManifold.isInteriorPoint P :=
    (smoothSectionFiberMap_eq_iff x _ _).2 fun θ ↦ leadingCoefficientMap_apply P θ x
  ext v
  rw [sectionPrincipalSymbol_congr hx (zero_add m).symm
    (P' := ⟨_, comp_leadingCoefficientMap_mem_differentialOperators cov covT P⟩)
    (leadingPart_eq_comp cov covT P), h,
    LinearMap.comp_apply, sectionPrincipalSymbol_restrictScalars, hA,
    sectionPrincipalSymbol_iteratedCovariantDerivativeLinearMap,
    sectionLeadingCoefficient_mkPiRing_compContinuousLinearMap_const]

/-- **An operator of order at most `m + 1` minus its leading part has order at most `m`.** For
smooth connections `∇` and `∇ᵀ`, the operator `σ ↦ P σ - A_{m+1}(∇ᵐ⁺¹σ)` is a differential
operator of order at most `m`. -/
theorem sub_leadingPart_mem_differentialOperators
    (P : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ (m + 1)) :
    (P : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F', W⟯) - cov.leadingPart covT P ∈
      differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m :=
  (forall_sectionPrincipalSymbol_eq_zero_iff
    (P - ⟨cov.leadingPart covT P, cov.leadingPart_mem_differentialOperators covT P⟩)).1
    fun x ξ ↦ by rw [sectionPrincipalSymbol_sub, sectionPrincipalSymbol_leadingPart, sub_self]

/-- **An operator of order zero is its leading part**: `P σ = A_0(∇⁰σ)`. -/
theorem leadingPart_eq_self_of_order_zero
    (P : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ 0) :
    cov.leadingPart covT P = P :=
  LinearMap.ext fun σ ↦ ContMDiffSection.ext fun x ↦ by
    -- In order zero, the principal symbol at any covector is the fibre map of the operator.
    have hL := sectionPrincipalSymbol_mvfderiv
      (BoundarylessManifold.isInteriorPoint (I := I) (x := x))
      ⟨cov.leadingPart covT P, cov.leadingPart_mem_differentialOperators covT P⟩ 0 σ
    have hP := sectionPrincipalSymbol_mvfderiv
      (BoundarylessManifold.isInteriorPoint (I := I) (x := x)) P 0 σ
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
      one_apply_eq_self] at hL hP
    rw [← hL, sectionPrincipalSymbol_leadingPart, hP]

/-! ### The lower-order remainder -/

/-- **The lower-order remainder of an operator relative to connections**: the operator
`P - A_{m+1} ∘ ∇ᵐ⁺¹` of order at most `m`, for an operator `P` of order at most `m + 1`, where
`A_{m+1} ∘ ∇ᵐ⁺¹` is the leading part `CovariantDerivative.leadingPart`. The coefficients of its
expansion are the lower coefficients of the expansion of `P`
(`CovariantDerivative.expansionCoefficient_of_ne`). -/
def lowerOrderRemainder
    (P : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ (m + 1)) :
    differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m :=
  ⟨P - cov.leadingPart covT P, cov.sub_leadingPart_mem_differentialOperators covT P⟩

@[simp]
theorem coe_lowerOrderRemainder
    (P : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ (m + 1)) :
    (cov.lowerOrderRemainder covT P : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F', W⟯) =
      P - cov.leadingPart covT P :=
  (rfl)

/-! ### The coefficients of the expansion -/

/-- **The coefficients of the expansion of an operator through connections**: for an operator `P`
of order at most `m`, the fibrewise linear maps `A_{j,x} : Mult^j(T_xM, V_x) → W_x` with
`(P σ)(x) = ∑_{j ≤ m} A_{j,x}((∇ʲσ)(x))`
(`CovariantDerivative.apply_eq_sum_expansionCoefficient`). The top coefficient `A_m` is the leading
coefficient `TauCeti.sectionLeadingCoefficient` of `P`
(`CovariantDerivative.expansionCoefficient_self`), the coefficients `A_j` with `j < m` are those of
the lower-order remainder `P - A_m ∘ ∇ᵐ` (`CovariantDerivative.expansionCoefficient_of_ne`), and
`A_j = 0` for `j > m` (`CovariantDerivative.expansionCoefficient_eq_zero_of_lt`). -/
def expansionCoefficient : {m : ℕ} →
    differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m → (j : ℕ) → (x : M) →
      ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ TangentSpace I x) (V x) →ₗ[ℝ] W x
  | 0, P => Function.update 0 0 fun _ ↦
      sectionLeadingCoefficient I BoundarylessManifold.isInteriorPoint P
  | m + 1, P => Function.update (expansionCoefficient (cov.lowerOrderRemainder covT P)) (m + 1)
      fun _ ↦ sectionLeadingCoefficient I BoundarylessManifold.isInteriorPoint P

/-- **The top coefficient is the leading coefficient**, which is determined by the commutator
symbol of `P` and does not depend on the connections. -/
@[simp]
theorem expansionCoefficient_self
    (P : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m) (x : M) :
    cov.expansionCoefficient covT P m x =
      sectionLeadingCoefficient I BoundarylessManifold.isInteriorPoint P := by
  cases m <;> simp [expansionCoefficient]

/-- Below the top order, the coefficients of the expansion of `P` are those of its lower-order
remainder `P - A_{m+1} ∘ ∇ᵐ⁺¹`. -/
theorem expansionCoefficient_of_ne
    (P : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ (m + 1)) {j : ℕ}
    (hj : j ≠ m + 1) :
    cov.expansionCoefficient covT P j =
      cov.expansionCoefficient covT (cov.lowerOrderRemainder covT P) j := by
  simp [expansionCoefficient, Function.update_of_ne hj]

/-- The coefficients of the expansion of an operator of order at most `m` vanish above order `m`. -/
theorem expansionCoefficient_eq_zero_of_lt
    (P : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m) {j : ℕ}
    (hj : m < j) :
    cov.expansionCoefficient covT P j = 0 := by
  induction m with
  | zero => simp [expansionCoefficient, Function.update_of_ne hj.ne']
  | succ m ih => rw [expansionCoefficient_of_ne cov covT P hj.ne', ih _ (by omega)]

/-- **The coefficients of the expansion are smooth bundle maps**: each sends a smooth section `θ`
of `Mult^j(TM, V)` to the smooth section `x ↦ A_{j,x}(θ x)` of `W`. -/
theorem contMDiff_expansionCoefficient
    (P : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m) {j : ℕ}
    {θ : Π x : M, ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ TangentSpace I x) (V x)}
    (hθ : ContMDiff I (I.prod 𝓘(ℝ, ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E) F)) ∞
      (fun x ↦ TotalSpace.mk' (ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E) F)
        (E := fun y ↦ ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ TangentSpace I y) (V y)) x
        (θ x))) :
    ContMDiff I (I.prod 𝓘(ℝ, F')) ∞
      (fun x ↦ TotalSpace.mk' F' x (cov.expansionCoefficient covT P j x (θ x))) := by
  induction m with
  | zero =>
    rcases eq_or_ne j 0 with rfl | hj
    · simpa using contMDiff_sectionLeadingCoefficient P hθ
    · simpa [expansionCoefficient_eq_zero_of_lt cov covT P (Nat.pos_of_ne_zero hj)] using
        (0 : Cₛ^∞⟮I; F', W⟯).contMDiff
  | succ m ih =>
    rcases eq_or_ne j (m + 1) with rfl | hj
    · simpa using contMDiff_sectionLeadingCoefficient P hθ
    · simpa [expansionCoefficient_of_ne cov covT P hj] using ih (cov.lowerOrderRemainder covT P)

/-- **The coefficients of the expansion are symmetric**: permuting the arguments of a tensor `a`
does not change the value of `A_{j,x}` on it. So `A_{j,x}` only depends on the symmetrization of
`a`, and factors through the symmetric tensors `Sym^j(T*_xM) ⊗ V_x`. -/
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

/-- **The expansion of a differential operator through connections.** For an operator `P` of order
at most `m` and smooth connections `∇` on `V` and `∇ᵀ` on the tangent bundle,

`(P σ)(x) = ∑_{j ≤ m} A_{j,x}((∇ʲσ)(x))`,

where `∇ʲσ` is the `j`-th iterated covariant derivative of `σ` and the coefficients `A_j`
(`CovariantDerivative.expansionCoefficient`) are smooth bundle maps
(`CovariantDerivative.contMDiff_expansionCoefficient`); the top coefficient `A_m` is the leading
coefficient of `P` and does not depend on the connections
(`CovariantDerivative.expansionCoefficient_self`). -/
theorem apply_eq_sum_expansionCoefficient
    (P : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m)
    (σ : Cₛ^∞⟮I; F, V⟯) (x : M) :
    (P : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F', W⟯) σ x = ∑ j ∈ Finset.range (m + 1),
      cov.expansionCoefficient covT P j x (iteratedCovariantDerivative covT cov j σ x) := by
  induction m with
  | zero => simp [← cov.leadingPart_eq_self_of_order_zero covT P]
  | succ m ih =>
    -- Split off the leading part; the rest is the expansion of the lower-order remainder.
    have h := ih (cov.lowerOrderRemainder covT P)
    rw [coe_lowerOrderRemainder, LinearMap.sub_apply, ContMDiffSection.coe_sub, Pi.sub_apply,
      sub_eq_iff_eq_add] at h
    rw [h, Finset.sum_range_succ (n := m + 1), expansionCoefficient_self cov covT P x,
      leadingPart_apply]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [expansionCoefficient_of_ne cov covT P (Finset.mem_range.1 hj).ne]

end CovariantDerivative
