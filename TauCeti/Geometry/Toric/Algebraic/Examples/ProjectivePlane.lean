/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.Geometry.Toric.Algebraic.Surface.BoundaryOrthogonal
public import TauCeti.Geometry.Toric.Algebraic.Surface.Period.Map

import Mathlib.Tactic.FinCases
import TauCeti.Data.ZMod.FinEquiv
import TauCeti.LinearAlgebra.BilinearMap.Multilinear
import TauCeti.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The ray cycle of the projective plane

This file constructs the ray cycle `TauCeti.Toric.RayCycle.projectivePlane` of `ℙ²`, with
primitive ray generators `u_0 = (1, 0)`, `u_1 = (0, 1)`, `u_2 = (-1, -1)` indexed by `ZMod 3`,
and checks its wall coefficients, boundary intersection degrees, counterclockwise and clockwise
area identities, and an example showing that the area sum can depend on the cut when
`∑ s_j u_j ≠ 0`. Blowing up one point on each side sends `(1, 1, 1) ∈ ker V` to the class
`h - E₁ - E₂ - E₃` of square `-2` and ordered-form value `2`.

The three-centre period is the negative inverse product and the rational-orbit cokernel vanishes.
-/

public section

namespace TauCeti.Toric.RayCycle
open TauCeti.SplitTorus

/-- The ray cycle of `ℙ²`, with primitive rays `u_0 = (1, 0)`, `u_1 = (0, 1)`, `u_2 = (-1, -1)`,
indexed by `ZMod 3`. -/
def projectivePlane :
    RayCycle (Matrix.detRowAlternating : (Fin 2 → ℤ) [⋀^Fin 2]→ₗ[ℤ] ℤ) 3 (ZMod 3) where
  ray j := if j = 0 then ![1, 0] else if j = 1 then ![0, 1] else ![-1, -1]
  det_succ j := by
    rw [Matrix.detRowAlternating_fin_two]
    obtain ⟨j, rfl⟩ := (ZMod.finEquiv 3).surjective j
    fin_cases j <;> simp +decide

/-- The `0`-th primitive ray of `ℙ²` is `(1, 0)`. -/
@[simp]
theorem projectivePlane_ray_zero : projectivePlane 0 = ![1, 0] := by
  simp [projectivePlane]

/-- The `1`-st primitive ray of `ℙ²` is `(0, 1)`. -/
@[simp]
theorem projectivePlane_ray_one : projectivePlane 1 = ![0, 1] := by
  simp [projectivePlane]

/-- The `2`-nd primitive ray of `ℙ²` is `(-1, -1)`. -/
@[simp]
theorem projectivePlane_ray_two : projectivePlane 2 = ![-1, -1] := by
  simp [projectivePlane, show (2 : ZMod 3) ≠ 0 by decide, show (2 : ZMod 3) ≠ 1 by decide]

/-- Every wall coefficient of `ℙ²` is `-1`, so every boundary line has self-intersection `1`. -/
@[simp]
theorem projectivePlane_wallCoeff (j : ZMod 3) : projectivePlane.wallCoeff j = -1 := by
  rw [wallCoeff_def, Matrix.detRowAlternating_fin_two]
  obtain ⟨j, rfl⟩ := (ZMod.finEquiv 3).surjective j
  fin_cases j <;> simp +decide

/-- On `ℙ²`, a boundary line has intersection degree `1` with every boundary line. -/
theorem projectivePlane_classDegree_rayDivisorClass (i j : ZMod 3) :
    projectivePlane.classDegree (Module.finrank_fin_fun ℤ) (projectivePlane.rayDivisorClass i) j =
      1 := by
  rw [classDegree_rayDivisorClass, divisorDegree_apply, projectivePlane_wallCoeff]
  obtain ⟨i, rfl⟩ := (ZMod.finEquiv 3).surjective i
  obtain ⟨j, rfl⟩ := (ZMod.finEquiv 3).surjective j
  fin_cases i <;> fin_cases j <;> simp +decide [Finsupp.single_apply, vadd_eq_add]

/-- On `ℙ²`, the counterclockwise area sum of the degrees `(1, 1, 1)` of a line is `1 = H²`, for
every cut. -/
theorem projectivePlane_counterclockwiseAreaSum_rayDivisorClass (i₀ i : ZMod 3) :
    (Matrix.detRowAlternating : (Fin 2 → ℤ) [⋀^Fin 2]→ₗ[ℤ] ℤ).counterclockwiseAreaSum i₀
      (fun j ↦ projectivePlane.classDegree (Module.finrank_fin_fun ℤ)
        (projectivePlane.rayDivisorClass i) j • projectivePlane j) = 1 := by
  rw [counterclockwiseAreaSum_classDegree, classIntersectionForm_rayDivisorClass_self,
    projectivePlane_wallCoeff, neg_neg]

/-- On `ℙ²`, the clockwise area sum of the degrees `(1, 1, 1)` of a line is `-1 = -H²`, for every
cut. -/
theorem projectivePlane_clockwiseAreaSum_rayDivisorClass (i₀ i : ZMod 3) :
    (Matrix.detRowAlternating : (Fin 2 → ℤ) [⋀^Fin 2]→ₗ[ℤ] ℤ).clockwiseAreaSum i₀
      (fun j ↦ projectivePlane.classDegree (Module.finrank_fin_fun ℤ)
        (projectivePlane.rayDivisorClass i) j • projectivePlane j) = -1 := by
  rw [clockwiseAreaSum_classDegree, classIntersectionForm_rayDivisorClass_self,
    projectivePlane_wallCoeff, neg_neg]

/-- Without `∑ s_j u_j = 0`, the area sum can depend on the cut: on `ℙ²`, `s = (1, 1, 0)` gives
`1` when cut at `0` and `-1` when cut at `1`. -/
theorem projectivePlane_counterclockwiseAreaSum_single_add_single :
    (Matrix.detRowAlternating : (Fin 2 → ℤ) [⋀^Fin 2]→ₗ[ℤ] ℤ).counterclockwiseAreaSum 0
        (fun j ↦ (Pi.single 0 (1 : ℤ) + Pi.single 1 1 : ZMod 3 → ℤ) j •
          projectivePlane j) = 1 ∧
      (Matrix.detRowAlternating : (Fin 2 → ℤ) [⋀^Fin 2]→ₗ[ℤ] ℤ).counterclockwiseAreaSum 1
        (fun j ↦ (Pi.single 0 (1 : ℤ) + Pi.single 1 1 : ZMod 3 → ℤ) j •
          projectivePlane j) = -1 := by
  constructor <;>
    simp +decide [AlternatingMap.counterclockwiseAreaSum_def, ← Finset.filter_lt_eq_Ioi,
      Finset.sum_filter, Fin.sum_univ_three, Matrix.detRowAlternating_fin_two, Pi.single_apply,
      vadd_eq_add]

/-- Blowing up one smooth point on each side of the triangle of `ℙ²`, ordered clockwise as
`(2, 1, 0)`, sends `x = (1, 1, 1) ∈ ker V` to the class `h - E₁ - E₂ - E₃`, where
`h = rayDivisorClass 0`, of square `-2` and ordered-form value `2`. -/
theorem projectivePlane_three_centers_check :
    let j : Fin 3 → ZMod 3 := ![2, 1, 0]
    let x : Fin 3 → ℤ := ![1, 1, 1]
    Monotone ((TauCeti.zmodTorsorClockwiseEquiv (2 : ZMod 3)).symm ∘ j) ∧
      ∃ hx : x ∈ LinearMap.ker (Fintype.linearCombination ℤ (projectivePlane ∘ j)),
        ((projectivePlane.toricCoordEquiv (Module.finrank_fin_fun ℤ) j).symm ⟨x, hx⟩).val =
            (projectivePlane.rayDivisorClass 0, ![-1, -1, -1]) ∧
          projectivePlane.blowupIntersectionForm (Module.finrank_fin_fun ℤ) (Fin 3)
            ((projectivePlane.toricCoordEquiv (Module.finrank_fin_fun ℤ) j).symm ⟨x, hx⟩).val
            ((projectivePlane.toricCoordEquiv (Module.finrank_fin_fun ℤ) j).symm ⟨x, hx⟩).val = -2 ∧
          LinearMap.BilinForm.orderedForm
            (Matrix.detRowAlternating : (Fin 2 → ℤ) [⋀^Fin 2]→ₗ[ℤ] ℤ).toMultilinearMap.toBilinMap
            (projectivePlane ∘ j) x x = 2 := by
  intro j x
  have hmono : Monotone ((TauCeti.zmodTorsorClockwiseEquiv (2 : ZMod 3)).symm ∘ j) := by
    have heq : ((TauCeti.zmodTorsorClockwiseEquiv (2 : ZMod 3)).symm ∘ j) = id := by
      funext a
      apply (TauCeti.zmodTorsorClockwiseEquiv (2 : ZMod 3)).injective
      rw [Function.comp_apply, Equiv.apply_symm_apply, id_eq,
        TauCeti.zmodTorsorClockwiseEquiv_apply]
      fin_cases a <;> decide
    rw [heq]
    exact monotone_id
  have hx : x ∈ LinearMap.ker (Fintype.linearCombination ℤ (projectivePlane ∘ j)) := by
    rw [LinearMap.mem_ker, Fintype.linearCombination_apply, Fin.sum_univ_three]
    ext t
    fin_cases t <;> simp [j, x]
  set p := (projectivePlane.toricCoordEquiv (Module.finrank_fin_fun ℤ) j).symm ⟨x, hx⟩
  have hinv : p.val = (projectivePlane.rayDivisorClass 0, ![-1, -1, -1]) := by
    refine (projectivePlane.toricCoordEquiv_symm_eq_iff (Module.finrank_fin_fun ℤ) j
      ⟨x, hx⟩ _ _).mpr ⟨?_, fun c ↦ ?_⟩
    · ext i
      fin_cases i <;> simp [x]
    · rw [projectivePlane_classDegree_rayDivisorClass]
      obtain ⟨c, rfl⟩ := (ZMod.finEquiv 3).surjective c
      fin_cases c <;> simp +decide [Finset.sum_filter, Fin.sum_univ_three, j, x]
  have hsq : projectivePlane.blowupIntersectionForm (Module.finrank_fin_fun ℤ) (Fin 3)
      p.val p.val = -2 := by
    rw [hinv, blowupIntersectionForm_apply, classIntersectionForm_rayDivisorClass_self,
      projectivePlane_wallCoeff]
    simp [Fin.sum_univ_three]
  refine ⟨hmono, hx, hinv, hsq, ?_⟩
  have hpx : (projectivePlane.toricCoordEquiv (Module.finrank_fin_fun ℤ) j p : Fin 3 → ℤ) = x :=
    congrArg Subtype.val
      ((projectivePlane.toricCoordEquiv (Module.finrank_fin_fun ℤ) j).apply_symm_apply ⟨x, hx⟩)
  rw [← hpx,
    projectivePlane.orderedForm_toricCoordEquiv_self (Module.finrank_fin_fun ℤ) j 2 hmono p, hsq]
  norm_num

/-- On `ℙ²` with one centre on each side, `(1, 1, 1) ∈ ker V` has period `-(t₀ t₁ t₂)⁻¹`,
and the rational-orbit cokernel is trivial over every commutative ring `A`. -/
theorem projectivePlane_three_centers_periodMap_check {A : Type*} [CommRing A] (t : ZMod 3 → Aˣ) :
    let x : ZMod 3 → ℤ := fun _ ↦ 1
    let V := Fintype.linearCombination ℤ (projectivePlane ∘ (id : ZMod 3 → ZMod 3))
    ∃ hx : x ∈ LinearMap.ker V,
      periodMap (projectivePlane ∘ id) t (Multiplicative.ofAdd ⟨x, hx⟩) = -(t 0 * t 1 * t 2)⁻¹ ∧
        Subsingleton (projectivePlane.rationalOrbitCokernel id A) := by
  intro x V
  have hx : x ∈ LinearMap.ker V := by
    have hdeg := projectivePlane.linearCombination_classDegree (Module.finrank_fin_fun ℤ)
      (projectivePlane.rayDivisorClass 0)
    have hvec : projectivePlane.classDegree (Module.finrank_fin_fun ℤ)
        (projectivePlane.rayDivisorClass 0) = x :=
      funext fun i ↦ projectivePlane_classDegree_rayDivisorClass 0 i
    rw [LinearMap.mem_ker, ← hvec]
    exact hdeg
  have hrange : LinearMap.range V = ⊤ :=
    LinearMap.range_eq_top.mpr (projectivePlane.linearCombination_surjective
      (Module.finrank_fin_fun ℤ))
  have : Module.IsTorsionFree ℤ ((Fin 2 → ℤ) ⧸ LinearMap.range V) := by rw [hrange]; infer_instance
  refine ⟨hx, ?_, projectivePlane.subsingleton_rationalOrbitCokernel_of_isTorsionFree_quotient
      (Module.finrank_fin_fun ℤ) id A⟩
  rw [periodMap_apply, torusCharacter_def, ← (ZMod.finEquiv 3).prod_comp]
  simp only [Fin.prod_univ_three, x, zpow_one, toAdd_ofAdd]; ext; simp [mul_assoc, mul_comm]

end TauCeti.Toric.RayCycle
