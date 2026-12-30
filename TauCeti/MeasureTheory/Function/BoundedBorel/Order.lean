/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import TauCeti.Analysis.CStarAlgebra.Matrix.Order
public import TauCeti.MeasureTheory.Function.BoundedBorel.Basic
import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap

/-!
# The C⋆-algebra order on bounded Borel symbols

The commutative unital C⋆-algebra `TauCeti.BoundedBorelFunction X` carries its spectral order
`CStarAlgebra.spectralOrder`, making it a `StarOrderedRing`. This file identifies that order
pointwise: a symbol is nonnegative exactly when every value lies in `[0, ∞)` in `ℂ`, and a
`CStarMatrix` of symbols is positive exactly when it is positive semidefinite at every point of `X`.

These characterizations feed the Stinespring route to Naimark's dilation theorem: integration
against a positive operator-valued measure defines a positive, hence completely positive, map from
`BoundedBorelFunction X` into `H →L[ℂ] H`.

## Main declarations

* `TauCeti.BoundedBorelFunction.instPartialOrder` and
  `TauCeti.BoundedBorelFunction.instStarOrderedRing`: the C⋆-algebra order on
  `BoundedBorelFunction X`.
* `TauCeti.BoundedBorelFunction.nonneg_iff` and `TauCeti.BoundedBorelFunction.le_iff`: pointwise
  characterizations of positivity and order.
* `TauCeti.BoundedBorelFunction.ofRealFunction_nonneg_iff`: positivity for real-valued symbols.
* `TauCeti.BoundedBorelFunction.indicator_one_nonneg` and
  `TauCeti.BoundedBorelFunction.indicator_one_le_one`: indicators of measurable sets are effects.
* `CStarMatrix.evalMatrix`, `CStarMatrix.measurable_evalMatrix`,
  `CStarMatrix.norm_ofMatrix_evalMatrix_le`, `CStarMatrix.exists_bound_evalMatrix`,
  `CStarMatrix.exists_bound_entry_iff_ofMatrix`, `CStarMatrix.ofBoundedMeasurableMatrix`,
  `CStarMatrix.evalMatrix_injective`, `CStarMatrix.mem_range_evalMatrix_iff`: correspondence
  between matrices over `BoundedBorelFunction X` and bounded measurable matrix-valued functions.
* `CStarMatrix.nonneg_iff_forall_eval_posSemidef`: a matrix over `BoundedBorelFunction X`
  is positive iff it is pointwise positive semidefinite.
-/

public section

noncomputable section

open scoped ComplexOrder MatrixOrder

namespace TauCeti.BoundedBorelFunction

variable {X : Type*} [MeasurableSpace X]

/-- The C⋆-algebra spectral order on `BoundedBorelFunction X`. -/
instance instPartialOrder : PartialOrder (BoundedBorelFunction X) :=
  CStarAlgebra.spectralOrder _

/-- `BoundedBorelFunction X` is a star-ordered ring for its spectral order. -/
instance instStarOrderedRing : StarOrderedRing (BoundedBorelFunction X) :=
  CStarAlgebra.spectralOrderedRing _

/-- A bounded Borel symbol is nonnegative iff all of its values are nonnegative in `ℂ`. -/
theorem nonneg_iff {f : BoundedBorelFunction X} : 0 ≤ f ↔ ∀ x, 0 ≤ f x := by
  refine ⟨fun hf x => ?_, fun hf => ?_⟩
  · obtain ⟨s, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hf
    rw [_root_.mul_apply, star_apply]
    exact star_mul_self_nonneg (s x)
  · have hre_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |(f x).re| ≤ M :=
      ⟨‖f‖, norm_nonneg f, fun x => (Complex.abs_re_le_norm (f x)).trans (norm_coe_le_norm f x)⟩
    have hre_meas : Measurable (Complex.re ∘ ⇑f) :=
      Complex.continuous_re.measurable.comp f.measurable
    have hEq : f = ofRealFunction (Complex.re ∘ ⇑f) hre_meas hre_bound := by
      ext x
      have hx := Complex.nonneg_iff.mp (hf x)
      rw [ofRealFunction_apply]
      exact Complex.ext rfl hx.2.symm
    obtain ⟨s, hs⟩ := exists_star_mul_self_ofRealFunction hre_meas hre_bound
      (fun x => (Complex.nonneg_iff.mp (hf x)).1)
    rw [hEq, hs]
    exact star_mul_self_nonneg s

/-- Order on bounded Borel symbols is pointwise order of values in `ℂ`. -/
theorem le_iff {f g : BoundedBorelFunction X} : f ≤ g ↔ ∀ x, f x ≤ g x := by
  rw [← sub_nonneg, nonneg_iff]
  simp [sub_nonneg]

/-- A real-valued bounded Borel symbol is nonnegative iff its real values are nonnegative. -/
@[simp]
theorem ofRealFunction_nonneg_iff {g : X → ℝ} (hg : Measurable g)
    (hbound : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |g x| ≤ M) :
    0 ≤ ofRealFunction g hg hbound ↔ ∀ x, 0 ≤ g x := by
  rw [nonneg_iff]
  simp [Complex.nonneg_iff]

/-- The indicator of a measurable set is nonnegative. -/
theorem indicator_one_nonneg (s : Set X) (hs : MeasurableSet s) :
    0 ≤ indicator s hs 1 :=
  ((IsStarProjection.one _).map (indicator s hs)).nonneg

/-- The indicator of a measurable set is bounded above by `1`. -/
theorem indicator_one_le_one (s : Set X) (hs : MeasurableSet s) :
    indicator s hs 1 ≤ 1 :=
  ((IsStarProjection.one _).map (indicator s hs)).le_one

end TauCeti.BoundedBorelFunction

namespace CStarMatrix

/-- Evaluate a matrix of bounded Borel symbols pointwise to obtain a matrix-valued function. -/
def evalMatrix {X m n : Type*} [MeasurableSpace X]
    (M : CStarMatrix m n (TauCeti.BoundedBorelFunction X)) (x : X) : Matrix m n ℂ :=
  Matrix.of fun i j => M i j x

/-- Entrywise evaluation of `CStarMatrix.evalMatrix`. -/
@[simp]
theorem evalMatrix_apply {X m n : Type*} [MeasurableSpace X]
    (M : CStarMatrix m n (TauCeti.BoundedBorelFunction X)) (x : X) (i : m) (j : n) :
    M.evalMatrix x i j = M i j x :=
  (rfl)

/-- Pointwise evaluation of a matrix of bounded Borel symbols is measurable. -/
theorem measurable_evalMatrix {X m n : Type*} [MeasurableSpace X]
    (M : CStarMatrix m n (TauCeti.BoundedBorelFunction X)) : Measurable M.evalMatrix :=
  Matrix.measurable_iff.mpr fun i j => (M i j).measurable

/-- Pointwise evaluation is contractive for the C⋆-matrix norm. -/
theorem norm_ofMatrix_evalMatrix_le {X n : Type*} [MeasurableSpace X] [Fintype n]
    (M : CStarMatrix n n (TauCeti.BoundedBorelFunction X)) (x : X) :
    ‖ofMatrix (M.evalMatrix x)‖ ≤ ‖M‖ := by
  have heq : ofMatrix (M.evalMatrix x) =
      mapₙₐ (TauCeti.BoundedBorelFunction.evalStarAlgHom x).toNonUnitalStarAlgHom M := by
    ext i j
    simp [CStarMatrix.mapₙₐ_apply, CStarMatrix.ofMatrix_apply]
  rw [heq]
  exact NonUnitalStarAlgHom.norm_apply_le _ M

/-- A finite matrix of bounded Borel symbols has uniformly bounded entries. -/
theorem exists_bound_evalMatrix {X m n : Type*} [MeasurableSpace X] [Finite m] [Finite n]
    (M : CStarMatrix m n (TauCeti.BoundedBorelFunction X)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x i j, ‖M.evalMatrix x i j‖ ≤ C := by
  have : Fintype m := Fintype.ofFinite m
  have : Fintype n := Fintype.ofFinite n
  refine ⟨∑ i, ∑ j, ‖M i j‖, Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    norm_nonneg _, fun x i j => ?_⟩
  refine (TauCeti.BoundedBorelFunction.norm_coe_le_norm (M i j) x).trans ?_
  exact (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (Finset.mem_univ i))

/-- For finite index types, uniform entrywise boundedness of a matrix-valued function is
equivalent to uniform boundedness in the C⋆-matrix norm. -/
theorem exists_bound_entry_iff_ofMatrix {X m n : Type*} [Fintype m] [Fintype n]
    (F : X → Matrix m n ℂ) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ x i j, ‖F x i j‖ ≤ C) ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖ofMatrix (F x)‖ ≤ C := by
  classical
  refine ⟨fun ⟨C, hC, h⟩ => ⟨C * ∑ i : m, ∑ j : n, ‖ofMatrix (Matrix.single i j (1 : ℂ))‖,
    mul_nonneg hC (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _),
    fun x => ?_⟩, fun ⟨C, hC, h⟩ => ⟨C, hC, fun x i j => norm_entry_le_norm.trans (h x)⟩⟩
  have hexp : ofMatrix (F x) =
      ∑ i : m, ∑ j : n, F x i j • ofMatrix (Matrix.single i j (1 : ℂ)) := by
    have hF : F x = ∑ i : m, ∑ j : n, F x i j • Matrix.single i j (1 : ℂ) := by
      ext i j
      simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
    let L := CStarMatrix.ofMatrixₗ (R := ℂ) (m := m) (n := n) (A := ℂ)
    calc ofMatrix (F x) = L (F x) := rfl
      _ = L (∑ i : m, ∑ j : n, F x i j • Matrix.single i j (1 : ℂ)) := congrArg L hF
      _ = ∑ i : m, ∑ j : n, F x i j • ofMatrix (Matrix.single i j (1 : ℂ)) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_sum]
        exact Finset.sum_congr rfl fun j _ => map_smul L (F x i j) (Matrix.single i j (1 : ℂ))
  rw [hexp, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (h x i j) (norm_nonneg _)

/-- Bundle a bounded measurable matrix-valued function as a matrix of bounded Borel symbols. -/
def ofBoundedMeasurableMatrix {X m n : Type*} [MeasurableSpace X]
    (F : X → Matrix m n ℂ) (hF : Measurable F)
    (hbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x i j, ‖F x i j‖ ≤ C) :
    CStarMatrix m n (TauCeti.BoundedBorelFunction X) :=
  ofMatrix (Matrix.of fun i j =>
    TauCeti.BoundedBorelFunction.ofFunction (fun x => F x i j) hF.eval_matrix
      (let ⟨C, hC, h⟩ := hbound; ⟨C, hC, fun x => h x i j⟩))

/-- Entrywise evaluation of `CStarMatrix.ofBoundedMeasurableMatrix`. -/
@[simp]
theorem ofBoundedMeasurableMatrix_apply {X m n : Type*} [MeasurableSpace X]
    (F : X → Matrix m n ℂ) (hF : Measurable F)
    (hbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x i j, ‖F x i j‖ ≤ C) (i : m) (j : n) (x : X) :
    ofBoundedMeasurableMatrix F hF hbound i j x = F x i j := by
  simp [ofBoundedMeasurableMatrix]

/-- Evaluating a bundled bounded measurable matrix-valued function recovers the function. -/
@[simp]
theorem evalMatrix_ofBoundedMeasurableMatrix {X m n : Type*} [MeasurableSpace X]
    (F : X → Matrix m n ℂ) (hF : Measurable F)
    (hbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x i j, ‖F x i j‖ ≤ C) :
    (ofBoundedMeasurableMatrix F hF hbound).evalMatrix = F := by
  ext x i j
  simp [evalMatrix_apply]

/-- Bundling the pointwise evaluation of a matrix of bounded Borel symbols recovers the matrix. -/
@[simp]
theorem ofBoundedMeasurableMatrix_evalMatrix {X m n : Type*} [MeasurableSpace X]
    (M : CStarMatrix m n (TauCeti.BoundedBorelFunction X))
    (hbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x i j, ‖M.evalMatrix x i j‖ ≤ C) :
    ofBoundedMeasurableMatrix M.evalMatrix M.measurable_evalMatrix hbound = M := by
  ext i j x
  simp [evalMatrix_apply]

/-- Pointwise evaluation is injective on matrices of bounded Borel symbols. -/
theorem evalMatrix_injective {X m n : Type*} [MeasurableSpace X] :
    Function.Injective (evalMatrix (X := X) (m := m) (n := n)) := by
  intro M N h
  ext i j x
  exact congrFun (congrFun (congrFun h x) i) j

/-- For finite index types, the range of `CStarMatrix.evalMatrix` consists precisely of the
uniformly bounded measurable matrix-valued functions. -/
theorem mem_range_evalMatrix_iff {X m n : Type*} [MeasurableSpace X] [Finite m] [Finite n]
    {F : X → Matrix m n ℂ} :
    F ∈ Set.range (evalMatrix (X := X) (m := m) (n := n)) ↔
      Measurable F ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ x i j, ‖F x i j‖ ≤ C :=
  ⟨fun ⟨M, hM⟩ => hM ▸ ⟨M.measurable_evalMatrix, M.exists_bound_evalMatrix⟩,
    fun ⟨hF, hbound⟩ => ⟨ofBoundedMeasurableMatrix F hF hbound,
      evalMatrix_ofBoundedMeasurableMatrix F hF hbound⟩⟩

/-- A matrix of bounded Borel symbols is positive in `CStarMatrix n n (BoundedBorelFunction X)`
iff evaluating it at every point `x : X` produces a positive semidefinite complex matrix. -/
theorem nonneg_iff_forall_eval_posSemidef {X n : Type*} [MeasurableSpace X] [Fintype n]
    (M : CStarMatrix n n (TauCeti.BoundedBorelFunction X)) :
    0 ≤ M ↔ ∀ x : X, (M.evalMatrix x).PosSemidef := by
  refine ⟨fun hM x => ?_, fun hM => ?_⟩
  · have hpos :
        0 ≤ M.map (CompletelyPositiveMap.ofClass (TauCeti.BoundedBorelFunction.evalStarAlgHom x)) :=
      (CompletelyPositiveMap.ofClass
        (TauCeti.BoundedBorelFunction.evalStarAlgHom x)).map_cstarMatrix_nonneg M hM
    have heq : M.evalMatrix x =
        CStarMatrix.ofMatrix.symm (M.map
          (CompletelyPositiveMap.ofClass (TauCeti.BoundedBorelFunction.evalStarAlgHom x))) := by
      ext i j
      simp [CStarMatrix.ofMatrix_symm_apply, CStarMatrix.map_apply,
        CompletelyPositiveMap.coe_ofClass, TauCeti.BoundedBorelFunction.evalStarAlgHom_apply]
    rw [heq]
    exact CStarMatrix.nonneg_iff_posSemidef.mp hpos
  · rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
    intro z
    rw [TauCeti.BoundedBorelFunction.nonneg_iff]
    intro x
    have hv := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hM x)).2 (fun i => z i x)
    simpa [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc] using hv

end CStarMatrix
