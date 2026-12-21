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
import Mathlib.Analysis.Complex.Polynomial.Basic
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

private theorem hirzebruchNegTwo_smith :
    let u := hirzebruch (-2); let j : Fin 2 → ZMod 4 := ![0, 2]
    ∃ snf : Module.Basis.SmithNormalForm
        (LinearMap.range (Fintype.linearCombination ℤ (u ∘ j))) (Fin 2) 2,
      snf.a = ![1, 2] ∧ (snf.bN 1).val = u (j 0) + u (j 1) := by
  intro u j
  let V := Fintype.linearCombination ℤ (u ∘ j)
  have hk : Subsingleton (LinearMap.ker V) := hirzebruchNegTwo_ker
  have hinj : Function.Injective V := LinearMap.ker_eq_bot.mp <|
    eq_bot_iff.mpr fun x hx ↦ congrArg Subtype.val (hk.elim ⟨x, hx⟩ 0)
  let e : (Fin 2 → ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ) :=
    { toFun := fun x ↦ ![x 0 + x 1, x 1]
      invFun := fun x ↦ ![x 0 - x 1, x 1]
      left_inv := fun x ↦ by ext i; fin_cases i <;> simp
      right_inv := fun x ↦ by ext i; fin_cases i <;> simp
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp; ring
      map_smul' := fun a x ↦ by ext i; fin_cases i <;> simp [mul_add] }
  let b := (Pi.basisFun ℤ (Fin 2)).map (e.trans (LinearEquiv.ofInjective V hinj))
  have hb (i : Fin 2) : (b i).val = V (e (Pi.single i 1)) := by
    simp [b, Pi.basisFun_apply]
  have hdiag (i : Fin 2) : (b i).val = (![1, 2] : Fin 2 → ℤ) i • Pi.basisFun ℤ (Fin 2) i := by
    rw [hb]
    ext k
    fin_cases i <;> fin_cases k <;>
      simp [V, e, Fintype.linearCombination_apply, Fin.sum_univ_two, u, j]
  refine ⟨⟨Pi.basisFun ℤ _, b, Function.Embedding.refl _, ![1, 2], hdiag⟩, rfl, ?_⟩
  exact (hb 1).trans (by simp [V, e, Fintype.linearCombination_apply, Fin.sum_univ_two])

private theorem hirzebruchNegTwo_noRealOrbit :
    let u := hirzebruch (-2); let j : Fin 2 → ZMod 4 := ![0, 2]
    ∀ snf : Module.Basis.SmithNormalForm
        (LinearMap.range (Fintype.linearCombination ℤ (u ∘ j))) (Fin 2) 2,
      snf.a = ![1, 2] → (snf.bN 1).val = u (j 0) + u (j 1) →
      ¬ ∃ τ : Multiplicative (Module.Dual ℤ (Fin 2 → ℤ)) →* ℝˣ,
        u.torusActionPoints j τ * (![1, 1] : Fin 2 → ℝˣ) = ![1, -1] := by
  intro u j snf ha hb
  have hper := hirzebruchNegTwo_samePeriod
  let E := u.rationalOrbitCokernelEquivPi (Module.finrank_fin_fun ℤ) j snf ℝ
  let I := {i : Fin 2 // 1 < (snf.a i).natAbs}
  let idx : I := ⟨1, by rw [ha]; decide⟩
  rintro ⟨τ, hτ⟩
  let s := u.torusToImagePoints j τ
  have hs : imagePointsMap (u ∘ j) s * ![1, 1] = ![1, -1] := by
    rwa [show s = u.torusToImagePoints j τ from rfl, imagePointsMap_torusToImagePoints]
  have hprod : s (Multiplicative.ofAdd (snf.bN 1)) = -1 := by
    have hsum : snf.bN 1 =
        ⟨(u ∘ j) 0, Fintype.mem_range_linearCombination ℤ (u ∘ j) 0⟩ +
        ⟨(u ∘ j) 1, Fintype.mem_range_linearCombination ℤ (u ∘ j) 1⟩ := Subtype.ext hb
    rw [hsum, ofAdd_add, map_mul, ← imagePointsMap_apply (u ∘ j) s 0,
      ← imagePointsMap_apply (u ∘ j) s 1]
    rw [show imagePointsMap (u ∘ j) s 0 = 1 by simpa using congrFun hs 0,
      show imagePointsMap (u ∘ j) s 1 = -1 by simpa using congrFun hs 1, one_mul]
  have hz : (QuotientGroup.mk s : u.rationalOrbitCokernel j ℝ) = 1 := by
    rw [← u.orbitObstruction_eq_mk_of_mul_eq j hper hs]
    exact (u.orbitObstruction_eq_one_iff j hper).mpr ⟨τ, hτ⟩
  have ht := congrFun ((congrArg E hz).trans (map_one E)) idx
  rw [rationalOrbitCokernelEquivPi_mk_apply, Pi.one_apply] at ht
  have ha1 : (snf.a 1).natAbs = 2 := by rw [ha]; rfl
  -- The sole surviving coordinate idx has underlying index 1 by construction.
  change (QuotientGroup.mk (s (Multiplicative.ofAdd (snf.bN 1))) :
    ℝˣ ⧸ (powMonoidHom (snf.a 1).natAbs : ℝˣ →* ℝˣ).range) = 1 at ht
  rw [hprod, ha1] at ht
  have hpos := (powMonoidHom_two_range_mk_eq_one_iff_pos_real _).mp ht
  norm_num at hpos

private theorem hirzebruchNegTwo_card :
    let u := hirzebruch (-2); let j : Fin 2 → ZMod 4 := ![0, 2]
    ∀ snf : Module.Basis.SmithNormalForm
        (LinearMap.range (Fintype.linearCombination ℤ (u ∘ j))) (Fin 2) 2,
      snf.a = ![1, 2] → Nat.card (u.rationalOrbitCokernel j ℝ) = 2 := by
  intro u j snf ha
  let E := u.rationalOrbitCokernelEquivPi (Module.finrank_fin_fun ℤ) j snf ℝ
  let I := {i : Fin 2 // 1 < (snf.a i).natAbs}
  let idx : I := ⟨1, by rw [ha]; decide⟩
  let : Unique I := ⟨⟨idx⟩, fun ⟨i, hi⟩ ↦ by
    apply Subtype.ext
    rw [ha] at hi
    fin_cases i
    · exact absurd hi (by decide)
    · rfl⟩
  rw [Nat.card_congr E.toEquiv, Nat.card_congr (Equiv.piUnique (α := I) _)]
  have hd : (snf.a (default : I).val).natAbs = 2 := by
    -- The Unique instance above takes idx, the coordinate 1, as its default.
    change (snf.a 1).natAbs = 2
    rw [ha]; rfl
  rw [hd]
  have heq : (powMonoidHom 2 : ℝˣ →* ℝˣ).range = Subgroup.square ℝˣ := by
    ext x
    rw [Subgroup.mem_square]
    simp [IsSquare, sq, eq_comm]
  rw [heq]
  exact natCard_units_quotient_square_real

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
  obtain ⟨snf, ha, hb⟩ := hirzebruchNegTwo_smith
  exact ⟨hker, hper, hcomplex, hirzebruchNegTwo_noRealOrbit snf ha hb,
    hirzebruchNegTwo_card snf ha⟩

end TauCeti.Toric.RayCycle
