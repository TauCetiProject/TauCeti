/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Alternating.Wedge
public import Mathlib.Analysis.Normed.Operator.Mul
import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Covector

/-!
# Scalar and algebra-valued wedge products

The ordinary wedge of real-valued forms and the wedge of forms valued in a normed real algebra
are the multiplication specializations of the paired wedge. They use its determinant
normalization: the wedge of two one-forms evaluates as a two-term determinant. The scalar
product is graded commutative, while the algebra-valued product is graded commutative when
the algebra is commutative. The paired wedge of decomposable vector-valued forms `a x` and `b y`,
with real forms `a` and `b`, is the real wedge `a ∧ b` with coefficient `μ(x, y)`
(`ContinuousAlternatingMap.pairedWedge_smulRight_smulRight`).

The convention follows John M. Lee, *Introduction to Smooth Manifolds*, second edition,
Chapter 14. The underlying paired construction is `ContinuousAlternatingMap.pairedWedge`.
-/

public section

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
variable {k l m : ℕ}

namespace ContinuousAlternatingMap

/-- The real-valued wedge product, normalized so that the wedge of two covectors is their
two-term determinant. -/
noncomputable def wedge (φ : E [⋀^Fin k]→L[ℝ] ℝ) (ψ : E [⋀^Fin l]→L[ℝ] ℝ) :
    E [⋀^Fin (k + l)]→L[ℝ] ℝ :=
  pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂ φ ψ

/-- The real wedge is the paired wedge for multiplication. -/
theorem wedge_def (φ : E [⋀^Fin k]→L[ℝ] ℝ) (ψ : E [⋀^Fin l]→L[ℝ] ℝ) :
    wedge φ ψ =
      pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂ φ ψ :=
  wedge.eq_def φ ψ

/-- Wedging with a nonzero real one-form detects exactly the restriction to its kernel. -/
theorem wedge_eq_iff_compContinuousLinearMap_subtypeL_eq {a : E [⋀^Fin 1]→L[ℝ] ℝ} (ha : a ≠ 0)
    {N : Submodule ℝ E} (hN : ∀ u, u ∈ N ↔ a ![u] = 0) {α β : E [⋀^Fin k]→L[ℝ] ℝ} :
    a.wedge α = a.wedge β ↔
      α.compContinuousLinearMap N.subtypeL = β.compContinuousLinearMap N.subtypeL := by
  rw [wedge_def, wedge_def]
  refine ⟨fun h ↦ ?_, pairedWedge_congr_right_of_compContinuousLinearMap_subtypeL_eq a hN⟩
  obtain ⟨r, hr⟩ := not_forall.mp (mt (eq_zero_iff_forall_apply_fin_one a).mpr ha)
  ext w
  rw [compContinuousLinearMap_apply, compContinuousLinearMap_apply]
  have hw : ∀ i, a ![(N.subtypeL ∘ w) i] = 0 := fun i ↦ (hN _).mp (w i).property
  have he := DFunLike.congr_fun h (Matrix.vecCons r (N.subtypeL ∘ w) ∘ Fin.cast (Nat.add_comm 1 k))
  rw [pairedWedge_apply_vecCons_of_forall _ _ _ _ r _ hw,
    pairedWedge_apply_vecCons_of_forall _ _ _ _ r _ hw, ContinuousLinearMap.mul_apply',
    ContinuousLinearMap.mul_apply'] at he
  exact mul_left_cancel₀ hr he

/-- The wedge of two real one-forms evaluates as a determinant. -/
@[simp]
theorem wedge_apply_one_one (φ ψ : E [⋀^Fin 1]→L[ℝ] ℝ) (v w : E) :
    wedge φ ψ ![v, w] = φ ![v] * ψ ![w] - φ ![w] * ψ ![v] := by
  simpa only [wedge, ContinuousLinearMap.mul_apply'] using
    (pairedWedge_apply_one_one (ContinuousLinearMap.mul ℝ ℝ).continuous₂ φ ψ v w)

/-- The real wedge is additive in its first argument. -/
@[simp]
theorem wedge_add_left (φ φ' : E [⋀^Fin k]→L[ℝ] ℝ) (ψ : E [⋀^Fin l]→L[ℝ] ℝ) :
    wedge (φ + φ') ψ = wedge φ ψ + wedge φ' ψ :=
  pairedWedge_add_left _ _ _ _ _

/-- The real wedge is additive in its second argument. -/
@[simp]
theorem wedge_add_right (φ : E [⋀^Fin k]→L[ℝ] ℝ) (ψ ψ' : E [⋀^Fin l]→L[ℝ] ℝ) :
    wedge φ (ψ + ψ') = wedge φ ψ + wedge φ ψ' :=
  pairedWedge_add_right _ _ _ _ _

/-- The real wedge respects scalar multiplication in its first argument. -/
@[simp]
theorem wedge_smul_left (c : ℝ) (φ : E [⋀^Fin k]→L[ℝ] ℝ)
    (ψ : E [⋀^Fin l]→L[ℝ] ℝ) : wedge (c • φ) ψ = c • wedge φ ψ :=
  pairedWedge_smul_left _ _ _ _ _

/-- The real wedge respects scalar multiplication in its second argument. -/
@[simp]
theorem wedge_smul_right (c : ℝ) (φ : E [⋀^Fin k]→L[ℝ] ℝ)
    (ψ : E [⋀^Fin l]→L[ℝ] ℝ) : wedge φ (c • ψ) = c • wedge φ ψ :=
  pairedWedge_smul_right _ _ _ _ _

/-- The real wedge distributes over finite sums in its first argument. -/
@[simp]
theorem wedge_sum_left {ι : Type*} (s : Finset ι) (φ : ι → E [⋀^Fin k]→L[ℝ] ℝ)
    (ψ : E [⋀^Fin l]→L[ℝ] ℝ) : wedge (∑ i ∈ s, φ i) ψ = ∑ i ∈ s, wedge (φ i) ψ :=
  pairedWedge_sum_left _ _ _ _ _

/-- The real wedge distributes over finite sums in its second argument. -/
@[simp]
theorem wedge_sum_right {ι : Type*} (s : Finset ι) (φ : E [⋀^Fin k]→L[ℝ] ℝ)
    (ψ : ι → E [⋀^Fin l]→L[ℝ] ℝ) : wedge φ (∑ i ∈ s, ψ i) = ∑ i ∈ s, wedge φ (ψ i) :=
  pairedWedge_sum_right _ _ _ _ _

/-- The real wedge vanishes when its first form is zero. -/
@[simp]
theorem wedge_zero_left (ψ : E [⋀^Fin l]→L[ℝ] ℝ) : wedge (0 : E [⋀^Fin k]→L[ℝ] ℝ) ψ = 0 :=
  pairedWedge_zero_left _ _ _

/-- The real wedge vanishes when its second form is zero. -/
@[simp]
theorem wedge_zero_right (φ : E [⋀^Fin k]→L[ℝ] ℝ) : wedge φ (0 : E [⋀^Fin l]→L[ℝ] ℝ) = 0 :=
  pairedWedge_zero_right _ _ _

/-- The real wedge obeys the binomial operator-norm bound. -/
theorem norm_wedge_le (φ : E [⋀^Fin k]→L[ℝ] ℝ) (ψ : E [⋀^Fin l]→L[ℝ] ℝ) :
    ‖wedge φ ψ‖ ≤ (k + l).choose k * ‖φ‖ * ‖ψ‖ := by
  simpa only [wedge, ContinuousLinearMap.opNorm_mul, mul_one] using
    norm_pairedWedge_le (ContinuousLinearMap.mul ℝ ℝ) φ ψ

/-- Pulling both real forms back along a continuous linear map commutes with wedge. -/
@[simp]
theorem wedge_compContinuousLinearMap {E' : Type*} [SeminormedAddCommGroup E']
    [NormedSpace ℝ E'] (f : E' →L[ℝ] E) (φ : E [⋀^Fin k]→L[ℝ] ℝ)
    (ψ : E [⋀^Fin l]→L[ℝ] ℝ) :
    wedge (φ.compContinuousLinearMap f) (ψ.compContinuousLinearMap f) =
      (wedge φ ψ).compContinuousLinearMap f :=
  (pairedWedge_compContinuousLinearMap _ _ _ _ _).symm

/-- The real wedge is graded commutative. -/
theorem wedge_comm (φ : E [⋀^Fin k]→L[ℝ] ℝ) (ψ : E [⋀^Fin l]→L[ℝ] ℝ)
    (v : Fin (k + l) → E) :
    wedge φ ψ v = (-1 : ℝ) ^ (k * l) •
      wedge ψ φ (v ∘ Fin.cast (Nat.add_comm l k)) := by
  exact pairedWedge_comm (ContinuousLinearMap.mul ℝ ℝ).continuous₂
    (fun a b : ℝ => mul_comm a b) φ ψ v

/-- The wedge of a real form of odd degree with itself vanishes. -/
theorem wedge_self_of_odd (hk : Odd k) (φ : E [⋀^Fin k]→L[ℝ] ℝ) : wedge φ φ = 0 :=
  pairedWedge_self_eq_zero_of_odd (ContinuousLinearMap.mul ℝ ℝ).continuous₂ mul_comm hk φ

/-- The real wedge is associative, up to the canonical reassociation of its degree. -/
theorem wedge_assoc (φ : E [⋀^Fin k]→L[ℝ] ℝ) (ψ : E [⋀^Fin l]→L[ℝ] ℝ)
    (χ : E [⋀^Fin m]→L[ℝ] ℝ) (v : Fin (k + l + m) → E) :
    wedge (wedge φ ψ) χ v =
      wedge φ (wedge ψ χ) (v ∘ Fin.cast (Nat.add_assoc k l m).symm) :=
  pairedWedge_mul_assoc φ ψ χ v

/-- The wedge of forms valued in a normed real algebra, using multiplication in the algebra. -/
noncomputable def wedgeMul {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (φ : E [⋀^Fin k]→L[ℝ] A) (ψ : E [⋀^Fin l]→L[ℝ] A) :
    E [⋀^Fin (k + l)]→L[ℝ] A :=
  pairedWedge (ContinuousLinearMap.mul ℝ A) (ContinuousLinearMap.mul ℝ A).continuous₂ φ ψ

/-- The algebra-valued wedge is the paired wedge for multiplication. -/
theorem wedgeMul_def {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (φ : E [⋀^Fin k]→L[ℝ] A) (ψ : E [⋀^Fin l]→L[ℝ] A) :
    wedgeMul φ ψ =
      pairedWedge (ContinuousLinearMap.mul ℝ A) (ContinuousLinearMap.mul ℝ A).continuous₂ φ ψ :=
  wedgeMul.eq_def φ ψ

/-- The algebra-valued wedge of two one-forms is the antisymmetrized product. -/
@[simp]
theorem wedgeMul_apply_one_one {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (φ ψ : E [⋀^Fin 1]→L[ℝ] A) (v w : E) :
    wedgeMul φ ψ ![v, w] = φ ![v] * ψ ![w] - φ ![w] * ψ ![v] := by
  simpa only [wedgeMul, ContinuousLinearMap.mul_apply'] using
    (pairedWedge_apply_one_one (ContinuousLinearMap.mul ℝ A).continuous₂ φ ψ v w)

/-- The algebra-valued wedge is additive in its first argument. -/
@[simp]
theorem wedgeMul_add_left {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (φ φ' : E [⋀^Fin k]→L[ℝ] A) (ψ : E [⋀^Fin l]→L[ℝ] A) :
    wedgeMul (φ + φ') ψ = wedgeMul φ ψ + wedgeMul φ' ψ :=
  pairedWedge_add_left _ _ _ _ _

/-- The algebra-valued wedge is additive in its second argument. -/
@[simp]
theorem wedgeMul_add_right {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (φ : E [⋀^Fin k]→L[ℝ] A) (ψ ψ' : E [⋀^Fin l]→L[ℝ] A) :
    wedgeMul φ (ψ + ψ') = wedgeMul φ ψ + wedgeMul φ ψ' :=
  pairedWedge_add_right _ _ _ _ _

/-- The algebra-valued wedge respects real scalar multiplication in its first argument. -/
@[simp]
theorem wedgeMul_smul_left {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] (c : ℝ)
    (φ : E [⋀^Fin k]→L[ℝ] A) (ψ : E [⋀^Fin l]→L[ℝ] A) :
    wedgeMul (c • φ) ψ = c • wedgeMul φ ψ :=
  pairedWedge_smul_left _ _ _ _ _

/-- The algebra-valued wedge respects real scalar multiplication in its second argument. -/
@[simp]
theorem wedgeMul_smul_right {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] (c : ℝ)
    (φ : E [⋀^Fin k]→L[ℝ] A) (ψ : E [⋀^Fin l]→L[ℝ] A) :
    wedgeMul φ (c • ψ) = c • wedgeMul φ ψ :=
  pairedWedge_smul_right _ _ _ _ _

/-- The algebra-valued wedge obeys the binomial operator-norm bound. -/
theorem norm_wedgeMul_le {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (φ : E [⋀^Fin k]→L[ℝ] A) (ψ : E [⋀^Fin l]→L[ℝ] A) :
    ‖wedgeMul φ ψ‖ ≤ (k + l).choose k * ‖φ‖ * ‖ψ‖ := by
  calc
    ‖wedgeMul φ ψ‖ ≤ (k + l).choose k * ‖ContinuousLinearMap.mul ℝ A‖ * ‖φ‖ * ‖ψ‖ :=
      norm_pairedWedge_le (ContinuousLinearMap.mul ℝ A) φ ψ
    _ ≤ (k + l).choose k * ‖φ‖ * ‖ψ‖ := by
      gcongr
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_mul_le ℝ A)
          (show 0 ≤ ((k + l).choose k : ℝ) by positivity)

/-- Pulling both algebra-valued forms back along a continuous linear map commutes with wedge. -/
@[simp]
theorem wedgeMul_compContinuousLinearMap {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {E' : Type*} [SeminormedAddCommGroup E'] [NormedSpace ℝ E']
    (f : E' →L[ℝ] E) (φ : E [⋀^Fin k]→L[ℝ] A) (ψ : E [⋀^Fin l]→L[ℝ] A) :
    wedgeMul (φ.compContinuousLinearMap f) (ψ.compContinuousLinearMap f) =
      (wedgeMul φ ψ).compContinuousLinearMap f :=
  (pairedWedge_compContinuousLinearMap _ _ _ _ _).symm

/-- The algebra-valued wedge is associative, up to reassociation of its degree. -/
theorem wedgeMul_assoc {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (φ : E [⋀^Fin k]→L[ℝ] A) (ψ : E [⋀^Fin l]→L[ℝ] A)
    (χ : E [⋀^Fin m]→L[ℝ] A) (v : Fin (k + l + m) → E) :
    wedgeMul (wedgeMul φ ψ) χ v =
      wedgeMul φ (wedgeMul ψ χ) (v ∘ Fin.cast (Nat.add_assoc k l m).symm) :=
  pairedWedge_mul_assoc φ ψ χ v

/-- For a commutative normed algebra, the algebra-valued wedge is graded commutative. -/
theorem wedgeMul_comm {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A]
    (φ : E [⋀^Fin k]→L[ℝ] A) (ψ : E [⋀^Fin l]→L[ℝ] A)
    (v : Fin (k + l) → E) :
    wedgeMul φ ψ v = (-1 : ℝ) ^ (k * l) •
      wedgeMul ψ φ (v ∘ Fin.cast (Nat.add_comm l k)) := by
  exact pairedWedge_comm (ContinuousLinearMap.mul ℝ A).continuous₂
    (fun a b : A => mul_comm a b) φ ψ v

end ContinuousAlternatingMap

/-! ### Wedges of decomposable vector-valued forms -/

namespace ContinuousAlternatingMap

section Decomposable

variable {M F₁ F₂ F₃ : Type*} [AddCommGroup M] [Module ℝ M] [TopologicalSpace M]
  [AddCommGroup F₁] [Module ℝ F₁] [TopologicalSpace F₁] [ContinuousSMul ℝ F₁]
  [AddCommGroup F₂] [Module ℝ F₂] [TopologicalSpace F₂] [ContinuousSMul ℝ F₂]
  [AddCommGroup F₃] [Module ℝ F₃] [TopologicalSpace F₃] [IsTopologicalAddGroup F₃]
  [ContinuousSMul ℝ F₃]

/-- The paired wedge of the decomposable forms `a x` and `b y`, with real forms `a` and `b`, is
`(a ∧ b) μ(x, y)`. -/
theorem pairedWedge_smulRight_smulRight (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃)
    (hμ : Continuous (Function.uncurry fun x y ↦ μ x y)) (a : M [⋀^Fin k]→L[ℝ] ℝ)
    (b : M [⋀^Fin l]→L[ℝ] ℝ) (x : F₁) (y : F₂) :
    pairedWedge μ hμ (a.smulRight x) (b.smulRight y) =
      (pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂ a
        b).smulRight (μ x y) := by
  -- Both decomposable forms, and the result, are images of real forms under `t ↦ t • z`.
  rw [smulRight_eq_compContinuousAlternatingMap a x, smulRight_eq_compContinuousAlternatingMap b y,
    smulRight_eq_compContinuousAlternatingMap _ (μ x y),
    compContinuousAlternatingMap_pairedWedge _ _ μ hμ]
  intro s t
  simp [smul_smul, mul_comm]

end Decomposable

end ContinuousAlternatingMap
