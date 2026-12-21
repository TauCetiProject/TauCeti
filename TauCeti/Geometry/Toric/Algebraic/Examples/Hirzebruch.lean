/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Basic.Complex.Basic
public import TauCeti.Geometry.Toric.Algebraic.Surface.PeriodMap

import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Order.Ring.Units
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Algebra.Order.Ring.Units
import TauCeti.FieldTheory.IsAlgClosed.Units
import TauCeti.FieldTheory.SquareClassGroup.Real
import TauCeti.Data.ZMod.FinEquiv
import TauCeti.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The ray cycles of Hirzebruch surfaces

This file constructs the ray cycle `TauCeti.Toric.RayCycle.hirzebruch k` of the Hirzebruch
surface `F_k`, with primitive ray generators `u_0 = (1, 0)`, `u_1 = (0, 1)`, `u_2 = (-1, -k)`,
`u_3 = (0, -1)` indexed by `ZMod 4`, and checks its wall coefficients and intersection numbers
for `F_0 = ℙ¹ × ℙ¹`.

We compute the opposite-centre period for `F_0` and compare real and complex orbits for `F_{-2}`.
-/

public section

namespace TauCeti.Toric.RayCycle
open TauCeti.SplitTorus

/-- The ray cycle of the Hirzebruch surface `F_k`, with primitive rays
`u_0 = (1, 0)`, `u_1 = (0, 1)`, `u_2 = (-1, -k)`, `u_3 = (0, -1)`, indexed by `ZMod 4`. -/
def hirzebruch (k : ℤ) :
    RayCycle (Matrix.detRowAlternating : (Fin 2 → ℤ) [⋀^Fin 2]→ₗ[ℤ] ℤ) 4 (ZMod 4) where
  ray j :=
    if j = 0 then ![1, 0] else if j = 1 then ![0, 1] else if j = 2 then ![-1, -k] else ![0, -1]
  det_succ j := by
    rw [Matrix.detRowAlternating_fin_two]
    obtain ⟨j, rfl⟩ := (ZMod.finEquiv 4).surjective j
    fin_cases j <;> simp +decide

/-- The `0`-th primitive ray of `F_k` is `(1, 0)`. -/
@[simp]
theorem hirzebruch_ray_zero (k : ℤ) : hirzebruch k 0 = ![1, 0] := by
  simp +decide [hirzebruch]

/-- The `1`-st primitive ray of `F_k` is `(0, 1)`. -/
@[simp]
theorem hirzebruch_ray_one (k : ℤ) : hirzebruch k 1 = ![0, 1] := by
  simp +decide [hirzebruch]

/-- The `2`-nd primitive ray of `F_k` is `(-1, -k)`. -/
@[simp]
theorem hirzebruch_ray_two (k : ℤ) : hirzebruch k 2 = ![-1, -k] := by
  simp +decide [hirzebruch]

/-- The `3`-rd primitive ray of `F_k` is `(0, -1)`. -/
@[simp]
theorem hirzebruch_ray_three (k : ℤ) : hirzebruch k 3 = ![0, -1] := by
  simp +decide [hirzebruch]

/-- The wall coefficients of `F_k` are `(0, -k, 0, k)`. -/
@[simp]
theorem hirzebruch_wallCoeff (k : ℤ) (j : ZMod 4) :
    (hirzebruch k).wallCoeff j =
      if j = 0 then 0 else if j = 1 then -k else if j = 2 then 0 else k := by
  rw [wallCoeff_def, Matrix.detRowAlternating_fin_two]
  obtain ⟨j, rfl⟩ := (ZMod.finEquiv 4).surjective j
  fin_cases j <;> simp +decide [hirzebruch]

/-- On `F_0 = ℙ¹ × ℙ¹`, the class `H = a D_0 + b D_1` has intersection degrees `(b, a, b, a)`. -/
theorem hirzebruch_zero_classDegree (a b : ℤ) (j : ZMod 4) :
    (hirzebruch 0).classDegree (Module.finrank_fin_fun ℤ)
        (a • (hirzebruch 0).rayDivisorClass 0 + b • (hirzebruch 0).rayDivisorClass 1) j =
      if j = 0 ∨ j = 2 then b else a := by
  simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    classDegree_rayDivisorClass, divisorDegree_apply, hirzebruch_wallCoeff, Finsupp.single_apply]
  obtain ⟨j, rfl⟩ := (ZMod.finEquiv 4).surjective j
  fin_cases j <;> simp +decide

/-- On `F_0 = ℙ¹ × ℙ¹`, the class `H = a D_0 + b D_1` has self-intersection `H · H = 2 a b`. -/
theorem hirzebruch_zero_classIntersectionForm_self (a b : ℤ) :
    (hirzebruch 0).classIntersectionForm (Module.finrank_fin_fun ℤ)
        (a • (hirzebruch 0).rayDivisorClass 0 + b • (hirzebruch 0).rayDivisorClass 1)
        (a • (hirzebruch 0).rayDivisorClass 0 + b • (hirzebruch 0).rayDivisorClass 1) =
      2 * a * b := by
  have h01 := (hirzebruch 0).classIntersectionForm_rayDivisorClass_succ (Module.finrank_fin_fun ℤ) 0
  have h10 := (hirzebruch 0).classIntersectionForm_rayDivisorClass_pred (Module.finrank_fin_fun ℤ) 1
  rw [vadd_eq_add, add_zero] at h01
  rw [vadd_eq_add, neg_add_cancel] at h10
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    classIntersectionForm_rayDivisorClass_self, hirzebruch_wallCoeff, h01, h10, neg_zero, ite_self]
  ring

/-- On `ℙ¹ × ℙ¹ = F₀` with opposite centres, `(1, 1) ∈ ker V` has period `(t₀ t₁)⁻¹`; over `ℚ`,
`(1, 1)` and `(1, 2)` have distinct periods `1` and `2⁻¹`. -/
theorem hirzebruch_zero_opposite_centers_periodMap_check :
    let j : Fin 2 → ZMod 4 := ![0, 2]; let x : Fin 2 → ℤ := ![1, 1]
    ∃ hx : x ∈ LinearMap.ker (Fintype.linearCombination ℤ (hirzebruch 0 ∘ j)),
      (∀ (A : Type) [CommRing A] (t : Fin 2 → Aˣ),
        periodMap (hirzebruch 0 ∘ j) t (Multiplicative.ofAdd ⟨x, hx⟩) = (t 0 * t 1)⁻¹) ∧
        periodMap (hirzebruch 0 ∘ j) (![1, 1] : Fin 2 → ℚˣ) (Multiplicative.ofAdd ⟨x, hx⟩) = 1 ∧
        periodMap (hirzebruch 0 ∘ j) (![1, Units.mk0 (2 : ℚ) two_ne_zero] : Fin 2 → ℚˣ)
          (Multiplicative.ofAdd ⟨x, hx⟩) = (Units.mk0 (2 : ℚ) two_ne_zero)⁻¹ := by
  intro j x
  have hx : x ∈ LinearMap.ker (Fintype.linearCombination ℤ (hirzebruch 0 ∘ j)) := by
    rw [LinearMap.mem_ker, Fintype.linearCombination_apply, Fin.sum_univ_two]
    ext i; fin_cases i <;> simp [j, x]
  have hf (A : Type) [CommRing A] (t : Fin 2 → Aˣ) :
      periodMap (hirzebruch 0 ∘ j) t (Multiplicative.ofAdd ⟨x, hx⟩) = (t 0 * t 1)⁻¹ := by
    rw [periodMap_apply, Fin.prod_univ_two]; ext; simp [x, mul_comm]
  exact ⟨hx, hf, by simpa using hf ℚ ![1, 1], by simpa using hf ℚ ![1, Units.mk0 2 two_ne_zero]⟩

private theorem hirzebruchNegTwo_ker :
    let u := hirzebruch (-2); let j : Fin 2 → ZMod 4 := ![0, 2]
    Subsingleton (LinearMap.ker (Fintype.linearCombination ℤ (u ∘ j))) := by
  intro u j
  have h0 (x : LinearMap.ker (Fintype.linearCombination ℤ (u ∘ j))) : x.val = 0 := by
    have hx := x.property
    rw [LinearMap.mem_ker, Fintype.linearCombination_apply, Fin.sum_univ_two] at hx
    have e0 := congrFun hx 0; have e1 := congrFun hx 1
    simp [u, j] at e0 e1; ext k; fin_cases k <;> dsimp <;> omega
  exact ⟨fun a b ↦ Subtype.ext ((h0 a).trans (h0 b).symm)⟩

private theorem hirzebruchNegTwo_samePeriod :
    let u := hirzebruch (-2); let j : Fin 2 → ZMod 4 := ![0, 2]
    periodMap (u ∘ j) (![1, 1] : Fin 2 → ℝˣ) =
      periodMap (u ∘ j) (![1, -1] : Fin 2 → ℝˣ) := by
  intro u j
  have := hirzebruchNegTwo_ker
  exact Subsingleton.elim _ _

private theorem hirzebruchNegTwo_signCharacter_of_mul_eq (t : Fin 2 → ℝˣ)
    (ht : t * ![1, 1] = ![1, -1]) :
    (Units.posSubgroup ℝ).indexTwoCharacter (Units.index_posSubgroup ℝ) (t 0 * t 1) =
      Multiplicative.ofAdd 1 := by
  rw [show t 0 = 1 by simpa using congrFun ht 0,
    show t 1 = -1 by simpa using congrFun ht 1, one_mul]
  exact Multiplicative.toAdd.injective
    (Subgroup.toAdd_indexTwoCharacter_of_notMem (Units.index_posSubgroup ℝ) (by simp))

private noncomputable def hirzebruchNegTwoSignChar :
    let u := hirzebruch (-2); let j : Fin 2 → ZMod 4 := ![0, 2]
    (Multiplicative (LinearMap.range (Fintype.linearCombination ℤ (u ∘ j))) →* ℝˣ) →*
      Multiplicative (ZMod 2) :=
  let u := hirzebruch (-2)
  let j : Fin 2 → ZMod 4 := ![0, 2]
  let ev := Pi.evalMonoidHom (fun _ : Fin 2 ↦ ℝˣ)
  ((Units.posSubgroup ℝ).indexTwoCharacter (Units.index_posSubgroup ℝ)).comp
    ((ev 0 * ev 1).comp (imagePointsMap (u ∘ j)))

private theorem hirzebruchNegTwoSignChar_ker :
    let u := hirzebruch (-2); let j : Fin 2 → ZMod 4 := ![0, 2]
    hirzebruchNegTwoSignChar.ker = (u.torusToImagePoints j (A := ℝ)).range := by
  intro u j
  have hsum : u.positiveCharacter (j 0) + u.positiveCharacter (j 1) =
      (-2 : ℤ) • LinearMap.proj 0 := LinearMap.ext fun w ↦ by
    simp [u, j, Matrix.detRowAlternating_fin_two]; ring
  ext s
  simp only [MonoidHom.mem_ker, MonoidHom.mem_range, hirzebruchNegTwoSignChar, MonoidHom.comp_apply,
    MonoidHom.mul_apply, Pi.evalMonoidHom_apply]
  refine ⟨fun hs ↦ ?_, fun ⟨τ, hτ⟩ ↦ ?_⟩
  · have hp := (Subgroup.indexTwoCharacter_eq_one_iff (Units.index_posSubgroup ℝ)).mp hs
    obtain ⟨a, ha⟩ := (isSquare_iff_exists_sq _).mp
      ((Units.isSquare_iff_pos _).mpr ((Units.mem_posSubgroup _).mp hp))
    let b : ℝˣ := imagePointsMap (u ∘ j) s 0
    let τ : Multiplicative (Module.Dual ℤ (Fin 2 → ℤ)) →* ℝˣ :=
      { toFun := fun φ ↦ a⁻¹ ^ (φ.toAdd ![1, 0]) * b ^ (φ.toAdd ![0, 1])
        map_one' := by simp
        map_mul' := fun _ _ ↦ by
          rw [toAdd_mul, LinearMap.add_apply, LinearMap.add_apply, zpow_add, zpow_add,
            mul_mul_mul_comm] }
    have hsq : a ^ (2 : ℤ) = imagePointsMap (u ∘ j) s 0 * imagePointsMap (u ∘ j) s 1 := by
      exact (zpow_natCast a 2).trans ha.symm
    refine ⟨τ, imagePointsMap_injective (u ∘ j) (funext fun i ↦ ?_)⟩
    rw [imagePointsMap_torusToImagePoints]
    fin_cases i <;> simp [τ, u, j, b, Matrix.detRowAlternating_fin_two, zpow_neg, hsq]
  · have hprod :
        imagePointsMap (u ∘ j) (u.torusToImagePoints j τ) 0 *
          imagePointsMap (u ∘ j) (u.torusToImagePoints j τ) 1 =
            τ (Multiplicative.ofAdd
              (u.positiveCharacter (j 0) + u.positiveCharacter (j 1))) := by
      rw [imagePointsMap_torusToImagePoints,
        torusActionPoints_apply, torusActionPoints_apply, ofAdd_add, map_mul]
    rw [← hτ, hprod, hsum, ofAdd_zsmul, map_zpow]
    apply (Subgroup.indexTwoCharacter_eq_one_iff (Units.index_posSubgroup ℝ)).mpr
    apply (Units.mem_posSubgroup _).mpr
    apply (Units.isSquare_iff_pos _).mp
    exact (isSquare_iff_exists_sq _).mpr
      ⟨(τ (Multiplicative.ofAdd (LinearMap.proj 0)))⁻¹, by simp [zpow_neg, inv_pow]⟩

private theorem hirzebruchNegTwo_signChar_spec :
    let u := hirzebruch (-2); let j : Fin 2 → ZMod 4 := ![0, 2]
    ∃ χ : (Multiplicative (LinearMap.range (Fintype.linearCombination ℤ (u ∘ j))) →* ℝˣ) →*
        Multiplicative (ZMod 2),
      Function.Surjective χ ∧ χ.ker = (u.torusToImagePoints j (A := ℝ)).range ∧
        ∀ s, imagePointsMap (u ∘ j) s * ![1, 1] = ![1, -1] → χ s = Multiplicative.ofAdd 1 := by
  intro u j
  let χ := hirzebruchNegTwoSignChar
  have hsign (s) (hs : imagePointsMap (u ∘ j) s * ![1, 1] = ![1, -1]) :
      χ s = Multiplicative.ofAdd 1 :=
    hirzebruchNegTwo_signCharacter_of_mul_eq (imagePointsMap (u ∘ j) s) hs
  have hsurj : Function.Surjective χ := fun z ↦ by
    obtain ⟨z, rfl⟩ := Multiplicative.ofAdd.surjective z; fin_cases z
    · exact ⟨1, by rw [map_one]; rfl⟩
    · obtain ⟨s, hs, _⟩ := (periodMap_eq_iff_existsUnique_imagePointsMap (u ∘ j)).mp
        hirzebruchNegTwo_samePeriod
      exact ⟨s, hsign s hs⟩
  exact ⟨χ, hsurj, hirzebruchNegTwoSignChar_ker, hsign⟩

/-- On `F_{-2}` (`hirzebruch (-2)`) with opposite centres `0` and `2`, `ker V` is trivial, `(1, 1)`
and `(1, -1)` share the same period and lie in one `T(ℂ)`-orbit but distinct `T(ℝ)`-orbits, and
the `ℝ`-orbit cokernel has order `2`. -/
theorem hirzebruch_negTwo_rational_vs_complex_orbits_check :
    let u := hirzebruch (-2); let j : Fin 2 → ZMod 4 := ![0, 2]
    Subsingleton (LinearMap.ker (Fintype.linearCombination ℤ (u ∘ j))) ∧
      periodMap (u ∘ j) (![1, 1] : Fin 2 → ℝˣ) = periodMap (u ∘ j) (![1, -1] : Fin 2 → ℝˣ) ∧
      (∃ τ : Multiplicative (Module.Dual ℤ (Fin 2 → ℤ)) →* ℂˣ,
        u.torusActionPoints j τ * (![1, 1] : Fin 2 → ℂˣ) = ![1, -1]) ∧
      (¬ ∃ τ : Multiplicative (Module.Dual ℤ (Fin 2 → ℤ)) →* ℝˣ,
        u.torusActionPoints j τ * (![1, 1] : Fin 2 → ℝˣ) = ![1, -1]) ∧
      Nat.card (u.rationalOrbitCokernel j ℝ) = 2 := by
  intro u j
  have hker : Subsingleton (LinearMap.ker (Fintype.linearCombination ℤ (u ∘ j))) :=
    hirzebruchNegTwo_ker
  have hper := hirzebruchNegTwo_samePeriod
  have hcomplex : ∃ τ : Multiplicative (Module.Dual ℤ (Fin 2 → ℤ)) →* ℂˣ,
      u.torusActionPoints j τ * (![1, 1] : Fin 2 → ℂˣ) = ![1, -1] := by
    apply (u.subsingleton_rationalOrbitCokernel_iff j).mp
      (u.subsingleton_rationalOrbitCokernel_of_isRootableBy (Module.finrank_fin_fun ℤ) j ℂ)
    exact Subsingleton.elim _ _
  obtain ⟨χ, hsurj, hχker, hχ⟩ := hirzebruchNegTwo_signChar_spec
  have hreal : ¬ ∃ τ : Multiplicative (Module.Dual ℤ (Fin 2 → ℤ)) →* ℝˣ,
      u.torusActionPoints j τ * (![1, 1] : Fin 2 → ℝˣ) = ![1, -1] := by
    rintro ⟨τ, hτ⟩
    have hmem : u.torusToImagePoints j τ ∈ χ.ker := hχker.symm ▸ ⟨τ, rfl⟩
    have hbad := hχ (u.torusToImagePoints j τ) (by
      -- Express the specialized tuple with the local names for the rays and chosen centres.
      change imagePointsMap (u ∘ j) (u.torusToImagePoints j τ) * ![1, 1] = ![1, -1]
      rwa [imagePointsMap_torusToImagePoints])
    exact (by decide : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1) (hbad.symm.trans hmem)
  have hcard : Nat.card (u.rationalOrbitCokernel j ℝ) = 2 := by
    unfold rationalOrbitCokernel
    rw [← hχker, Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective χ hsurj).toEquiv]
    simp [Nat.card_eq_fintype_card]
  exact ⟨hker, hper, hcomplex, hreal, hcard⟩

end TauCeti.Toric.RayCycle
