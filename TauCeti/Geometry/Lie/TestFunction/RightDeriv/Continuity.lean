/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.Basic
public import TauCeti.Geometry.Lie.TestFunction.Continuity
public import TauCeti.Geometry.Lie.TestFunction.RightDeriv.Basic
public import TauCeti.Geometry.Manifold.VectorField.Frame.Deriv
import TauCeti.Geometry.Lie.InvariantVectorField.Deriv
import TauCeti.Topology.Compactness.Normed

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
`Yᵢ`, with coefficients `cᵢ` continuous in `g` (`Module.Basis.continuous_repr_adjoint`), bounds
`|L_w (R(X) a)|` on a compact set `C` by a constant times the fixed-support seminorms of `a` along
the words `Yᵢ :: w`. So `R(X)` is a continuous linear map on the fixed-support space of a compact
set, and continuous for the LF topology.

Conversely `L_Y a (g) = R(Ad_{g⁻¹} Y) a (g)`, so on a compact set the seminorm along `Y :: w` is
bounded by the seminorms along `w` of the right derivatives `R(Yᵢ) a`. Estimates for right
derivatives, which pass through a convolution onto its second factor, therefore control the
fixed-support seminorms.

Inversion `a ↦ a (·⁻¹)` exchanges `L_X` and `R(-X)`, so the continuity of the right differentiations
also shows that inversion, and with it the involution `a^* g = conj (a g⁻¹)`, is continuous.

## Main definitions

* `TauCeti.LieTestFunction.FixedSupport.rightDeriv`: right differentiation `R(X)` as a continuous
  linear map on the fixed-support space of a compact set.
* `TauCeti.LieTestFunction.FixedSupport.inversion`: inversion as a continuous linear map from the
  fixed-support space of a compact set `C` to that of `C⁻¹`.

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
* `TauCeti.LieTestFunction.FixedSupport.exists_clm_frameDerivWord_mulInvariantVectorField`:
  iterated right differentiation is continuous on the fixed-support space of a compact set.
* `TauCeti.LieTestFunction.continuous_rightDeriv`: `R(X)` is continuous for the LF topology.
* `TauCeti.LieTestFunction.leftDerivWord_inversion_apply`: left differentiation of `a (·⁻¹)` is
  right differentiation of `a` up to sign.
* `TauCeti.LieTestFunction.continuous_inversion`, `TauCeti.LieTestFunction.continuous_involution`:
  inversion and the involution are continuous for the LF topology.

## References

* J. Getz, *An introduction to automorphic representations*, course notes, §3.3, pp. 17–18.
-/

public section

noncomputable section

open Function Set TopologicalSpace
open scoped ContDiff Manifold Pointwise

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
  -- The coordinates of `Ad_g X` are continuous in `g`.
  obtain ⟨K, hK0, hK⟩ := hC.exists_norm_sum_smul_le (F := ℂ)
    fun i ↦ (b.continuous_repr_adjoint X i).continuousOn
  refine ⟨K, hK0, fun w a ha ↦ ?_⟩
  have hS : 0 ≤ ∑ i, fixedSupportSeminorm (b i :: w) a :=
    Finset.sum_nonneg fun i _ ↦ apply_nonneg _ _
  refine fixedSupportSeminorm_le_of_tsupport_subset w
    ((tsupport_rightDeriv_subset X a).trans ha) (mul_nonneg hK0 hS) fun g hg ↦ ?_
  rw [leftDerivWord_rightDeriv, rightDeriv_apply_eq_leftDeriv_adjoint,
    leftDeriv_apply_eq_sum_basis b]
  simp_rw [← Complex.real_smul]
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

/-- Pointwise expansion of a right differentiation in a basis of the Lie algebra. -/
theorem rightDeriv_apply_eq_sum_basis {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ (GroupLieAlgebra I G)) (X : GroupLieAlgebra I G)
    (a : LieTestFunction I G) (g : G) :
    rightDeriv X a g = ∑ i, ((b.repr X i : ℝ) : ℂ) * rightDeriv (b i) a g := by
  simpa only [Finset.sum_apply, Pi.smul_apply, frameDeriv_apply, ← rightDeriv_apply,
    Complex.real_smul] using
    congrFun (frameDeriv_mulInvariantVectorField_eq_sum_basis b X a) g

/-- Expansion of a right differentiation in a basis of the Lie algebra. -/
theorem rightDeriv_eq_sum_basis {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ (GroupLieAlgebra I G)) (X : GroupLieAlgebra I G) :
    rightDeriv (I := I) (G := G) X = ∑ i, ((b.repr X i : ℝ) : ℂ) • rightDeriv (b i) := by
  refine LinearMap.ext fun a ↦ toFunction_injective (funext fun g ↦ ?_)
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, Finset.sum_apply,
    Pi.smul_apply, toFunction_apply, smul_eq_mul]
  exact rightDeriv_apply_eq_sum_basis b X a g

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
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  -- The coordinates of `Ad_{g⁻¹} Y` are continuous in `g`.
  obtain ⟨K, hK0, hK⟩ := hC.exists_norm_sum_smul_le (F := ℂ)
    (r := fun g i ↦ b.repr (adjointContinuousLinearMap (I := I) g⁻¹ Y) i)
    fun i ↦ ((b.continuous_repr_adjoint Y i).comp continuous_inv).continuousOn
  refine ⟨K, hK0, fun w a ha ↦ ?_⟩
  have hS : 0 ≤ ∑ i, fixedSupportSeminorm w (rightDeriv (b i) a) :=
    Finset.sum_nonneg fun i _ ↦ apply_nonneg _ _
  refine fixedSupportSeminorm_le_of_tsupport_subset (Y :: w) ha (mul_nonneg hK0 hS)
    fun g hg ↦ ?_
  rw [leftDerivWord_cons, LinearMap.comp_apply, leftDeriv_apply_eq_rightDeriv_adjoint,
    rightDeriv_apply_eq_sum_basis b]
  simp_rw [← Complex.real_smul]
  refine hK g hg _ _ hS fun i ↦ ?_
  rw [← leftDerivWord_rightDeriv]
  exact (norm_leftDerivWord_le w _ g).trans <|
    Finset.single_le_sum (f := fun j ↦ fixedSupportSeminorm w (rightDeriv (b j) a))
      (fun j _ ↦ apply_nonneg _ _) (Finset.mem_univ i)

/-- **Inversion exchanges left and right differentiation up to sign**: iterated left differentiation
of `a (·⁻¹)` along `w` is iterated right differentiation of `a` along the word of the negatives,
evaluated at the inverse. -/
theorem leftDerivWord_inversion_apply (w : List (GroupLieAlgebra I G))
    (a : LieTestFunction I G) (g : G) :
    leftDerivWord w (inversion a) g =
      frameDerivWord I mulInvariantVectorField (w.map (-·)) a g⁻¹ := by
  obtain _ | _ := subsingleton_or_finiteDimensional I G
  · simp [Subsingleton.elim a 0, frameDerivWord_zero]
  rw [coe_leftDerivWord, funext (inversion_apply a)]
  simpa [invariantDeriv_def] using congrFun (invariantDeriv_comp_inv a.contMDiff w []) g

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

/-- Iterated right differentiation is continuous on the fixed-support space of a compact set. -/
theorem exists_clm_frameDerivWord_mulInvariantVectorField {C : Set G} (hC : IsCompact C)
    (v : List (GroupLieAlgebra I G)) :
    ∃ T : FixedSupport I G C →L[ℂ] FixedSupport I G C, ∀ a, ⇑(inclusion I G C (T a)) =
      frameDerivWord I mulInvariantVectorField v (inclusion I G C a) := by
  induction v with
  | nil => exact ⟨.id ℂ _, fun a ↦ by simp⟩
  | cons X v ih =>
    obtain ⟨T, hT⟩ := ih
    refine ⟨(rightDeriv hC X).comp T, fun a ↦ ?_⟩
    rw [ContinuousLinearMap.comp_apply, inclusion_rightDeriv, coe_rightDeriv, hT,
      frameDerivWord_cons]

/-- **Inversion** `a ↦ a (·⁻¹)`, from the fixed-support space of a compact set `C` to that of `C⁻¹`,
a continuous linear map: it exchanges left and right differentiation up to sign. -/
def inversion {C : Set G} (hC : IsCompact C) : FixedSupport I G C →L[ℂ] FixedSupport I G C⁻¹ :=
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  let f : FixedSupport I G C →ₗ[ℂ] FixedSupport I G C⁻¹ :=
    { toFun a := mk (LieTestFunction.inversion (inclusion I G C a)) <| by
        rw [tsupport_inversion]
        exact inv_subset_inv.2 (tsupport_inclusion_subset a)
      map_add' a b := ext (by simp)
      map_smul' c a := ext (by simp) }
  ⟨f, (withSeminorms I G C⁻¹).continuous_of_continuous_comp f fun w ↦ by
    obtain ⟨T, hT⟩ := exists_clm_frameDerivWord_mulInvariantVectorField hC (w.map (-·))
    refine (((withSeminorms I G C).continuous_seminorm []).comp T.continuous).congr fun a ↦ ?_
    -- Both sides are the supremum norm of the derivative `R(-X_w) a`, up to `g ↦ g⁻¹`.
    have h (g : G) : leftDerivWord w (LieTestFunction.inversion (inclusion I G C a)) g =
        inclusion I G C (T a) g⁻¹ := by
      rw [leftDerivWord_inversion_apply, hT]
    simp only [comp_apply, seminormFamily_apply, Seminorm.comp_apply]
    refine le_antisymm ((fixedSupportSeminorm_le_iff _ _ (apply_nonneg _ _)).2 fun g ↦ ?_)
      ((fixedSupportSeminorm_le_iff _ _ (apply_nonneg _ _)).2 fun g ↦ ?_)
    · simpa [f, h] using norm_leftDerivWord_le w (inclusion I G C⁻¹ (f a)) g⁻¹
    · simpa [f, h] using norm_leftDerivWord_le [] (inclusion I G C (T a)) g⁻¹⟩

@[simp]
theorem inclusion_inversion {C : Set G} (hC : IsCompact C) (a : FixedSupport I G C) :
    inclusion I G C⁻¹ (inversion hC a) = LieTestFunction.inversion (inclusion I G C a) :=
  inclusion_mk _ _

end FixedSupport

/-- **Right differentiation `R(X)` is continuous for the LF topology.** -/
theorem continuous_rightDeriv (X : GroupLieAlgebra I G) :
    Continuous (rightDeriv (I := I) (G := G) X) :=
  continuous_of_fixedSupport_lift _ fun C ↦
    ⟨C, FixedSupport.rightDeriv C.isCompact X, FixedSupport.inclusion_rightDeriv C.isCompact X⟩

omit [FiniteDimensional ℝ E] in
/-- **Inversion is continuous for the LF topology.** -/
theorem continuous_inversion : Continuous (inversion (I := I) (G := G)) := by
  obtain _ | _ := subsingleton_or_finiteDimensional I G
  · exact continuous_of_const fun _ _ ↦ Subsingleton.elim _ _
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  exact continuous_of_fixedSupport_lift _ fun C ↦
    ⟨⟨(C : Set G)⁻¹, C.isCompact.inv⟩, FixedSupport.inversion C.isCompact,
      FixedSupport.inclusion_inversion C.isCompact⟩

omit [FiniteDimensional ℝ E] in
/-- **The involution `a^* g = conj (a g⁻¹)` is continuous for the LF topology.** -/
theorem continuous_involution : Continuous (involution (I := I) (G := G)) :=
  (continuous_conj.comp continuous_inversion).congr fun a ↦ (involution_eq_conj_inversion a).symm

end LieTestFunction

end TauCeti
