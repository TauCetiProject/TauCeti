/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HyperbolicSet.Inverse
public import TauCeti.Dynamics.HyperbolicSet.Linear
public import TauCeti.Examples.Dynamics.HyperbolicSet.Linear.Splitting
public import Mathlib.NumberTheory.Real.GoldenRatio
import TauCeti.Algebra.Module.Submodule.Map
import TauCeti.Analysis.Normed.Module.EigenlineIterate
import TauCeti.Dynamics.CatMap
import TauCeti.Geometry.Manifold.Riemannian.Basic

/-!
# Inverses and iterates of hyperbolic linear fixed points

Checks of the inverse and iterate statements of `TauCeti.Dynamics.HyperbolicSet.Inverse` on two
linear maps of `ℝ²` (the Euclidean plane `EuclideanSpace ℝ (Fin 2)`).

* **The square of `diag(2, 1/2)`.** The fixed point `0` of `f = diag(2, 1/2)` has the hyperbolic
  splitting `TauCeti.Examples.diagTwoHalfSplitting` with `E^s` the second axis, `E^u` the first,
  `C = 1` and rate `1/2`. Its square `f² = diag(4, 1/4)`
  (`TauCeti.Examples.diagCLE_four_quarter_eq_iterate_two`) has rate `1/4 = (1/2)²` and the same
  subspaces (`TauCeti.Examples.diagTwoHalfSplitting_iterate_two_rate`,
  `TauCeti.Examples.diagTwoHalfSplitting_iterate_two_stable`,
  `TauCeti.Examples.diagTwoHalfSplitting_iterate_two_unstable`).
* **The cat map and its inverse.** The cat map `A = (2 1; 1 1)` (`TauCeti.Examples.catCLE`, the
  action of the integer matrix `TauCeti.catMap` on `ℝ²`) has inverse `A⁻¹ = (1 −1; −1 2)`
  (`TauCeti.Examples.catCLE_symm_apply`). With the golden ratio `φ = (1 + √5)/2` and its
  conjugate `ψ = (1 − √5)/2`, the eigenvalues of `A` are `φ² = (3 + √5)/2` and
  `ψ² = (3 − √5)/2`, and the vectors `v₊ = (φ, 1)` and `v₋ = (ψ, 1)` satisfy `A v₊ = φ² v₊`,
  `A v₋ = ψ² v₋`, `A⁻¹ v₊ = ψ² v₊` and `A⁻¹ v₋ = φ² v₋`
  (`TauCeti.Examples.catCLE_vPlus`, `TauCeti.Examples.catCLE_vMinus`,
  `TauCeti.Examples.catCLE_symm_vPlus`, `TauCeti.Examples.catCLE_symm_vMinus`): `A⁻¹` has the
  same eigenlines, with the roles of the eigenvalues exchanged. The fixed point `0` is hyperbolic
  for `A`, with `E^s = ℝ v₋`, `E^u = ℝ v₊`, `C = 1` and rate `ψ²`
  (`TauCeti.Examples.catSplitting`); the splitting of `A⁻¹` exchanges the subspaces and keeps the
  rate (`TauCeti.Examples.catSplitting_symm_stable`,
  `TauCeti.Examples.catSplitting_symm_unstable`, `TauCeti.Examples.catSplitting_symm_rate`), and
  `0` is a hyperbolic set of `A⁻¹` (`TauCeti.Examples.isHyperbolicSet_catCLE_symm`).
-/

public section

noncomputable section

open Bundle Function Set
open Real
open scoped Manifold ContDiff goldenRatio

namespace TauCeti.Examples

/-! ### The square of `diag(2, 1/2)` -/

/-- `diag(2, 1/2)² = diag(4, 1/4)`. -/
theorem diagCLE_four_quarter_eq_iterate_two :
    ⇑((diagCLE ![4, 1 / 4] (by intro i; fin_cases i <;> norm_num)).toContDiffDiffeomorph 1) =
      (⇑(diagTwoHalf.toContDiffDiffeomorph 1))^[2] := by
  funext x
  ext i
  fin_cases i <;> simp <;> ring

/-- **Check: the square of `diag(2, 1/2)`.** The splitting of `f² = diag(4, 1/4)` obtained from
that of `f` has rate `1/4 = (1/2)²`. -/
theorem diagTwoHalfSplitting_iterate_two_rate :
    (diagTwoHalfSplitting.iterate two_ne_zero diagCLE_four_quarter_eq_iterate_two).rate =
      1 / 4 := by
  rw [HyperbolicSplitting.iterate_rate, diagTwoHalfSplitting_rate]
  norm_num

/-- **Check: the square of `diag(2, 1/2)`.** The splitting of `f² = diag(4, 1/4)` obtained from
that of `f` has the same stable subspace, the second axis. -/
theorem diagTwoHalfSplitting_iterate_two_stable :
    (diagTwoHalfSplitting.iterate two_ne_zero diagCLE_four_quarter_eq_iterate_two).stable =
      fun _ ↦ axisKer 0 := by
  funext x
  rw [HyperbolicSplitting.iterate_stable, diagTwoHalfSplitting_stable]

/-- **Check: the square of `diag(2, 1/2)`.** The splitting of `f² = diag(4, 1/4)` obtained from
that of `f` has the same unstable subspace, the first axis. -/
theorem diagTwoHalfSplitting_iterate_two_unstable :
    (diagTwoHalfSplitting.iterate two_ne_zero diagCLE_four_quarter_eq_iterate_two).unstable =
      fun _ ↦ axisKer 1 := by
  funext x
  rw [HyperbolicSplitting.iterate_unstable, diagTwoHalfSplitting_unstable]

/-! ### The cat map -/

/-- The cat map `A = (2 1; 1 1)` as a continuous linear automorphism of `ℝ²`: the action of the
integer matrix `TauCeti.catMap`, of determinant `1`, in the standard basis. -/
def catCLE : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (Matrix.toLinearEquiv (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (catMap.map ((↑) : ℤ → ℝ))
    (by simp [← Int.cast_det, det_catMap])).toContinuousLinearEquiv

@[simp]
theorem catCLE_apply (x : EuclideanSpace ℝ (Fin 2)) :
    catCLE x = !₂[2 * x 0 + x 1, x 0 + x 1] := by
  ext i
  fin_cases i <;>
    simp [catCLE, catMap_def, Matrix.toLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- **Check: the inverse of the cat map** is `A⁻¹ = (1 −1; −1 2)`. -/
@[simp]
theorem catCLE_symm_apply (x : EuclideanSpace ℝ (Fin 2)) :
    catCLE.symm x = !₂[x 0 - x 1, -x 0 + 2 * x 1] :=
  catCLE.symm_apply_eq.2 <| by
    ext i
    fin_cases i <;> simp <;> ring

/-- The expanding eigenvector `v₊ = (φ, 1)` of the cat map. -/
def vPlus : EuclideanSpace ℝ (Fin 2) := !₂[φ, 1]

/-- The contracting eigenvector `v₋ = (ψ, 1)` of the cat map. -/
def vMinus : EuclideanSpace ℝ (Fin 2) := !₂[ψ, 1]

/-- `A v₊ = φ² v₊`. -/
theorem catCLE_vPlus : catCLE vPlus = φ ^ 2 • vPlus := by
  ext i
  fin_cases i
  · simp [vPlus]
    linear_combination -goldenRatio_sq
  · simp [vPlus]

/-- `A v₋ = ψ² v₋`. -/
theorem catCLE_vMinus : catCLE vMinus = ψ ^ 2 • vMinus := by
  ext i
  fin_cases i
  · simp [vMinus]
    linear_combination -goldenConj_sq
  · simp [vMinus]

/-- **Check: `A⁻¹ v₊ = ψ² v₊`**: the expanding eigenline of `A` is contracting for `A⁻¹`. -/
theorem catCLE_symm_vPlus : catCLE.symm vPlus = ψ ^ 2 • vPlus := by
  ext i
  fin_cases i
  · simp [vPlus]
    linear_combination -goldenRatio_mul_goldenConj
  · simp [vPlus]
    linear_combination -goldenRatio_add_goldenConj

/-- **Check: `A⁻¹ v₋ = φ² v₋`**: the contracting eigenline of `A` is expanding for `A⁻¹`. -/
theorem catCLE_symm_vMinus : catCLE.symm vMinus = φ ^ 2 • vMinus := by
  ext i
  fin_cases i
  · simp [vMinus]
    linear_combination -goldenRatio_mul_goldenConj
  · simp [vMinus]
    linear_combination -goldenRatio_add_goldenConj

/-- The lines `ℝ v₋` and `ℝ v₊` are complementary in `ℝ²`. -/
theorem isCompl_span_vMinus_vPlus : IsCompl (ℝ ∙ vMinus) (ℝ ∙ vPlus) := by
  have h5 : √5 ≠ 0 := by positivity
  refine ⟨Submodule.disjoint_def.2 fun x h₁ h₂ ↦ ?_,
    codisjoint_iff.2 (eq_top_iff.2 fun x _ ↦ ?_)⟩
  · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 h₁
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 h₂
    have h0 : b * φ = a * ψ := by simpa [vPlus, vMinus] using congrArg (· 0) hb
    have h1 : b = a := by simpa [vPlus, vMinus] using congrArg (· 1) hb
    subst h1
    have hb0 : b * √5 = 0 := by linear_combination h0 - b * goldenRatio_sub_goldenConj
    simp [(mul_eq_zero.1 hb0).resolve_right h5]
  · -- `x = a v₋ + b v₊` with `a = (φ x₁ − x₀) / √5` and `b = (x₀ − ψ x₁) / √5`.
    refine Submodule.mem_sup.2 ⟨((φ * x 1 - x 0) / √5) • vMinus,
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _),
      ((x 0 - ψ * x 1) / √5) • vPlus,
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), ?_⟩
    ext i
    fin_cases i <;> simp [vPlus, vMinus] <;> field_simp <;> ring_nf

/-- **The hyperbolic splitting of the cat map** at its fixed point `0`: `E^s = ℝ v₋`,
`E^u = ℝ v₊`, `C = 1` and rate `ψ²`. -/
def catSplitting :
    HyperbolicSplitting 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (catCLE.toContDiffDiffeomorph 1) {0} :=
  catCLE.hyperbolicSplittingSingletonZero isCompl_span_vMinus_vPlus
    (LinearMap.map_span_singleton_of_apply_eq_smul _ (pow_ne_zero 2 goldenConj_ne_zero).isUnit
      catCLE_vMinus)
    (LinearMap.map_span_singleton_of_apply_eq_smul _ (pow_ne_zero 2 goldenRatio_ne_zero).isUnit
      catCLE_vPlus)
    one_pos (sq_pos_of_ne_zero goldenConj_ne_zero)
    ((sq_lt_one_iff_abs_lt_one _).2
      (abs_lt.2 ⟨neg_one_lt_goldenConj, goldenConj_neg.trans one_pos⟩))
    (fun n _ hw ↦ by
      rw [one_mul, norm_iterate_of_mem_span_singleton catCLE catCLE_vMinus n hw,
        Real.norm_eq_abs, abs_sq])
    (fun n _ hw ↦ by
      rw [one_mul, norm_iterate_of_mem_span_singleton catCLE.symm catCLE_symm_vPlus n hw,
        Real.norm_eq_abs, abs_sq])

@[simp]
theorem catSplitting_C : catSplitting.C = 1 := by
  rw [catSplitting, ContinuousLinearEquiv.hyperbolicSplittingSingletonZero_C]

@[simp]
theorem catSplitting_rate : catSplitting.rate = ψ ^ 2 := by
  rw [catSplitting, ContinuousLinearEquiv.hyperbolicSplittingSingletonZero_rate]

@[simp]
theorem catSplitting_stable (x : ({0} : Set (EuclideanSpace ℝ (Fin 2)))) :
    catSplitting.stable x = ℝ ∙ vMinus := by
  rw [catSplitting, ContinuousLinearEquiv.hyperbolicSplittingSingletonZero_stable]

@[simp]
theorem catSplitting_unstable (x : ({0} : Set (EuclideanSpace ℝ (Fin 2)))) :
    catSplitting.unstable x = ℝ ∙ vPlus := by
  rw [catSplitting, ContinuousLinearEquiv.hyperbolicSplittingSingletonZero_unstable]

/-- **Check: the inverse of the cat map** has the splitting with `E^s` and `E^u` exchanged: its
stable line is `ℝ v₊`. -/
theorem catSplitting_symm_stable (x : ({0} : Set (EuclideanSpace ℝ (Fin 2)))) :
    (catSplitting.symm (by simp [MapsTo])).stable x = ℝ ∙ vPlus := by
  rw [HyperbolicSplitting.symm_stable, catSplitting_unstable]

/-- **Check: the inverse of the cat map** has the splitting with `E^s` and `E^u` exchanged: its
unstable line is `ℝ v₋`. -/
theorem catSplitting_symm_unstable (x : ({0} : Set (EuclideanSpace ℝ (Fin 2)))) :
    (catSplitting.symm (by simp [MapsTo])).unstable x = ℝ ∙ vMinus := by
  rw [HyperbolicSplitting.symm_unstable, catSplitting_stable]

/-- **Check: the inverse of the cat map** has the same rate `ψ²` as the cat map. -/
theorem catSplitting_symm_rate : (catSplitting.symm (by simp [MapsTo])).rate = ψ ^ 2 := by
  rw [HyperbolicSplitting.symm_rate, catSplitting_rate]

/-- The fixed point `0` is a hyperbolic set of the inverse of the cat map. -/
theorem isHyperbolicSet_catCLE_symm :
    IsHyperbolicSet 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (catCLE.toContDiffDiffeomorph 1).symm {0} :=
  -- The canonical metric of `ℝ²` is analytic (`IsContMDiffRiemannianBundle.vectorSpace`), hence
  -- continuous.
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (n := ω) (F := EuclideanSpace ℝ (Fin 2))
    (V := fun x : EuclideanSpace ℝ (Fin 2) ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x)
  IsHyperbolicSet.symm (.mk isCompact_singleton (by simp) catSplitting)

end TauCeti.Examples
