/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.Basic
public import TauCeti.Geometry.Lie.TestFunction.Continuity
public import TauCeti.Geometry.Lie.TestFunction.RightDeriv.Basic
import TauCeti.Geometry.Lie.Adjoint.Smooth

/-!
# Continuity of right differentiation of test functions

Let `G` be a Lie group with finite-dimensional Lie algebra. The right differentiation
`R(X) a (g) = d/dt|₀ a (g exp(tX))` (`TauCeti.LieTestFunction.rightDeriv`) differentiates along
the left-invariant vector field `X^L`, while the fixed-support seminorms are built from the left
differentiations `L_Y`, which differentiate along right-invariant vector fields. The two kinds of
fields are related by the adjoint action, `X^L(g) = (Ad_g X)^R(g)`
(`TauCeti.Lie.mulInvariantVectorField_eq_mulRightInvariantVectorField_adjoint`). Hence
`R(X) a (g) = L_{Ad_g X} a (g)`.

Since `L_Y` and `R(X)` commute, `L_w (R(X) a) = R(X) (L_w a)` for every word `w`
(`TauCeti.LieTestFunction.leftDerivWord_rightDeriv`). Expanding `Ad_g X = ∑ᵢ cᵢ(g) Yᵢ` in a basis
`Yᵢ`, with coefficients `cᵢ` continuous in `g` (`TauCeti.Lie.continuous_repr_adjoint`), bounds
`|L_w (R(X) a)|` on a compact set `C` by a constant times the fixed-support seminorms of `a` along
the words `Yᵢ :: w`. So `R(X)` is a continuous linear map on the fixed-support space of a compact
set, and continuous for the LF topology.

Conversely `L_Y a (g) = R(Ad_{g⁻¹} Y) a (g)`, so on a compact set the seminorm along `Y :: w` is
bounded by the seminorms along `w` of the right derivatives `R(Yᵢ) a`. Estimates for right
derivatives, which pass through a convolution onto its second factor, therefore control the
fixed-support seminorms.

## Main definitions

* `TauCeti.LieTestFunction.FixedSupport.rightDeriv`: right differentiation `R(X)` as a continuous
  linear map on the fixed-support space of a compact set.

## Main results

* `TauCeti.LieTestFunction.rightDeriv_apply_eq_leftDeriv_adjoint`:
  `R(X) a (g) = L_{Ad_g X} a (g)`.
* `TauCeti.LieTestFunction.exists_fixedSupportSeminorm_rightDeriv_le`: the seminorm bound on a
  compact set.
* `TauCeti.LieTestFunction.leftDeriv_apply_eq_rightDeriv_adjoint`:
  `L_Y a (g) = R(Ad_{g⁻¹} Y) a (g)`.
* `TauCeti.LieTestFunction.exists_fixedSupportSeminorm_cons_le_rightDeriv`: conversely, on a
  compact set the seminorm along `Y :: w` is bounded by the seminorms along `w` of the right
  derivatives in a basis.
* `TauCeti.LieTestFunction.continuous_rightDeriv`: `R(X)` is continuous for the LF topology.

## References

* J. Getz, *An introduction to automorphic representations*, course notes, §3.3, pp. 17–18.
-/

public section

noncomputable section

open Function Set TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti

open Lie

namespace LieTestFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

/-- **Right differentiation is pointwise a left differentiation**:
`R(X) a (g) = L_{Ad_g X} a (g)`. -/
theorem rightDeriv_apply_eq_leftDeriv_adjoint (X : GroupLieAlgebra I G) (a : LieTestFunction I G)
    (g : G) : rightDeriv X a g = leftDeriv (adjointContinuousLinearMap (I := I) g X) a g := by
  rw [rightDeriv_apply, leftDeriv_apply,
    mulInvariantVectorField_eq_mulRightInvariantVectorField_adjoint]

/-- On a compact set `C`, a combination `∑ i, r g i * s i` with coefficients `r · i` continuous
in `g` is bounded by a constant, which depends only on `C` and `r`, times any common bound `S` of
the `‖s i‖`. -/
private theorem exists_norm_sum_mul_le {α ι : Type*} [TopologicalSpace α] [Fintype ι] {C : Set α}
    (hC : IsCompact C) {r : α → ι → ℝ} (hr : ∀ i, Continuous fun g ↦ r g i) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ g ∈ C, ∀ (s : ι → ℂ) (S : ℝ), 0 ≤ S → (∀ i, ‖s i‖ ≤ S) →
      ‖∑ i, (r g i : ℂ) * s i‖ ≤ K * S := by
  obtain ⟨K, hK⟩ := hC.exists_bound_of_continuousOn
    (continuous_finsetSum _ fun i _ ↦ (hr i).norm).continuousOn
  refine ⟨max K 0, le_max_right _ _, fun g hg s S hS hs ↦ ?_⟩
  calc ‖∑ i, (r g i : ℂ) * s i‖ ≤ ∑ i, ‖r g i‖ * S := norm_sum_le_of_le _ fun i _ ↦ by
        rw [norm_mul, Complex.norm_real]
        exact mul_le_mul_of_nonneg_left (hs i) (norm_nonneg _)
    _ = (∑ i, ‖r g i‖) * S := (Finset.sum_mul _ _ _).symm
    _ ≤ max K 0 * S := by
        refine mul_le_mul_of_nonneg_right ?_ hS
        have := hK g hg
        rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ ↦ norm_nonneg _)] at this
        exact this.trans (le_max_left _ _)

/-- **The seminorm bound for right differentiation.** On test functions supported in a compact
set `C`, each fixed-support seminorm of `R(X) a` along a word `w` is bounded by a constant, which
depends only on `C` and `X`, times the sum of the fixed-support seminorms of `a` along the words
`b i :: w`, for a basis `b` of the Lie algebra. -/
theorem exists_fixedSupportSeminorm_rightDeriv_le {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ (GroupLieAlgebra I G)) {C : Set G} (hC : IsCompact C)
    (X : GroupLieAlgebra I G) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (w : List (GroupLieAlgebra I G)) (a : LieTestFunction I G),
      tsupport a ⊆ C →
        fixedSupportSeminorm w (rightDeriv X a) ≤
          K * ∑ i, fixedSupportSeminorm (b i :: w) a := by
  -- The basis `b` is finite, so the Lie algebra, which is the model space `E`, is
  -- finite-dimensional.
  have : FiniteDimensional ℝ E := Module.Finite.of_basis b
  have := FiniteDimensional.completeSpace ℝ E
  -- The coordinates of `Ad_g X` are continuous in `g`.
  obtain ⟨K, hK0, hK⟩ := exists_norm_sum_mul_le hC (continuous_repr_adjoint b X)
  refine ⟨K, hK0, fun w a ha ↦ ?_⟩
  have hS : 0 ≤ ∑ i, fixedSupportSeminorm (b i :: w) a :=
    Finset.sum_nonneg fun i _ ↦ apply_nonneg _ _
  refine fixedSupportSeminorm_le_of_tsupport_subset w
    ((tsupport_rightDeriv_subset X a).trans ha) (mul_nonneg hK0 hS) fun g hg ↦ ?_
  rw [leftDerivWord_rightDeriv, rightDeriv_apply_eq_leftDeriv_adjoint,
    leftDeriv_apply_eq_sum_basis b]
  refine hK g hg _ _ hS fun i ↦ ?_
  have hi := norm_leftDerivWord_le (b i :: w) a g
  rw [leftDerivWord_cons, LinearMap.comp_apply] at hi
  exact hi.trans <| Finset.single_le_sum (f := fun j ↦ fixedSupportSeminorm (b j :: w) a)
    (fun j _ ↦ apply_nonneg _ _) (Finset.mem_univ i)

/-- **Left differentiation is pointwise a right differentiation**:
`L_Y a (g) = R(Ad_{g⁻¹} Y) a (g)`. -/
theorem leftDeriv_apply_eq_rightDeriv_adjoint (Y : GroupLieAlgebra I G) (a : LieTestFunction I G)
    (g : G) : leftDeriv Y a g = rightDeriv (adjointContinuousLinearMap (I := I) g⁻¹ Y) a g := by
  rw [rightDeriv_apply_eq_leftDeriv_adjoint,
    adjointContinuousLinearMap_adjointContinuousLinearMap_inv]

/-- Expansion of a right differentiation in a basis of the Lie algebra. -/
theorem rightDeriv_eq_sum_basis {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ (GroupLieAlgebra I G)) (X : GroupLieAlgebra I G) :
    rightDeriv (I := I) (G := G) X = ∑ i, ((b.repr X i : ℝ) : ℂ) • rightDeriv (b i) := by
  have h := map_sum (AddMonoidHom.mk' (rightDeriv (I := I) (G := G)) rightDeriv_add)
    (fun i ↦ b.repr X i • b i) Finset.univ
  simp only [AddMonoidHom.mk'_apply, b.sum_repr] at h
  rw [h]
  simp only [rightDeriv_smul]

/-- Pointwise expansion of a right differentiation in a basis of the Lie algebra. -/
theorem rightDeriv_apply_eq_sum_basis {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ (GroupLieAlgebra I G)) (X : GroupLieAlgebra I G)
    (a : LieTestFunction I G) (g : G) :
    rightDeriv X a g = ∑ i, ((b.repr X i : ℝ) : ℂ) * rightDeriv (b i) a g := by
  have h := congrArg (fun T ↦ toFunction I G (T a) g) (rightDeriv_eq_sum_basis b X)
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul] at h
  simpa only [Finset.sum_apply, Pi.smul_apply, toFunction_apply, smul_eq_mul] using h

/-- **The seminorm bound by right differentiations.** On test functions supported in a compact
set `C`, the fixed-support seminorm of `a` along a word `Y :: w` is bounded by a constant, which
depends only on `C` and `Y`, times the sum of the fixed-support seminorms along `w` of the right
derivatives `R(b i) a`, for a basis `b` of the Lie algebra. -/
theorem exists_fixedSupportSeminorm_cons_le_rightDeriv {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ (GroupLieAlgebra I G)) {C : Set G} (hC : IsCompact C)
    (Y : GroupLieAlgebra I G) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (w : List (GroupLieAlgebra I G)) (a : LieTestFunction I G),
      tsupport a ⊆ C →
        fixedSupportSeminorm (Y :: w) a ≤
          K * ∑ i, fixedSupportSeminorm w (rightDeriv (b i) a) := by
  -- The basis `b` is finite, so the Lie algebra, which is the model space `E`, is
  -- finite-dimensional.
  have : FiniteDimensional ℝ E := Module.Finite.of_basis b
  have := FiniteDimensional.completeSpace ℝ E
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  -- The coordinates of `Ad_{g⁻¹} Y` are continuous in `g`.
  obtain ⟨K, hK0, hK⟩ := exists_norm_sum_mul_le hC
    (r := fun g i ↦ b.repr (adjointContinuousLinearMap (I := I) g⁻¹ Y) i)
    fun i ↦ (continuous_repr_adjoint b Y i).comp continuous_inv
  refine ⟨K, hK0, fun w a ha ↦ ?_⟩
  have hS : 0 ≤ ∑ i, fixedSupportSeminorm w (rightDeriv (b i) a) :=
    Finset.sum_nonneg fun i _ ↦ apply_nonneg _ _
  refine fixedSupportSeminorm_le_of_tsupport_subset (Y :: w) ha (mul_nonneg hK0 hS)
    fun g hg ↦ ?_
  rw [leftDerivWord_cons, LinearMap.comp_apply, leftDeriv_apply_eq_rightDeriv_adjoint,
    rightDeriv_apply_eq_sum_basis b]
  refine hK g hg _ _ hS fun i ↦ ?_
  rw [← leftDerivWord_rightDeriv]
  exact (norm_leftDerivWord_le w _ g).trans <|
    Finset.single_le_sum (f := fun j ↦ fixedSupportSeminorm w (rightDeriv (b j) a))
      (fun j _ ↦ apply_nonneg _ _) (Finset.mem_univ i)

variable [FiniteDimensional ℝ E]

namespace FixedSupport

/-- **Right differentiation** `R(X)` on the fixed-support space of a compact set `C`, a
continuous linear map, by the seminorm bound
`TauCeti.LieTestFunction.exists_fixedSupportSeminorm_rightDeriv_le`. -/
def rightDeriv {C : Set G} (hC : IsCompact C) (X : GroupLieAlgebra I G) :
    FixedSupport I G C →L[ℂ] FixedSupport I G C :=
  mkCLM (LieTestFunction.rightDeriv X) (fun a ha ↦ (tsupport_rightDeriv_subset X a).trans ha)
    fun w ↦ by
      let b := Module.finBasis ℝ (GroupLieAlgebra I G)
      obtain ⟨K, -, hK⟩ := exists_fixedSupportSeminorm_rightDeriv_le b hC X
      refine ⟨Finset.univ.map ⟨fun i ↦ b i :: w, fun i j h ↦ b.injective (List.cons.inj h).1⟩,
        K, fun a ha ↦ ?_⟩
      rw [Finset.sum_map]
      exact hK w a ha

@[simp]
theorem inclusion_rightDeriv {C : Set G} (hC : IsCompact C) (X : GroupLieAlgebra I G)
    (a : FixedSupport I G C) :
    inclusion I G C (rightDeriv hC X a) = LieTestFunction.rightDeriv X (inclusion I G C a) :=
  inclusion_mkCLM _ _ _ a

end FixedSupport

/-- **Right differentiation `R(X)` is continuous for the LF topology.** -/
theorem continuous_rightDeriv (X : GroupLieAlgebra I G) :
    Continuous (rightDeriv (I := I) (G := G) X) :=
  continuous_of_fixedSupport_lift _ fun C ↦
    ⟨C, FixedSupport.rightDeriv C.isCompact X, FixedSupport.inclusion_rightDeriv C.isCompact X⟩

end LieTestFunction

end TauCeti
