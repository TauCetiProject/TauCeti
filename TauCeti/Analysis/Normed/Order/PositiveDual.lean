/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# Positive functionals and restriction to solid ideals

For a continuous linear functional `φ` on a real normed vector lattice, the
Riesz–Kantorovich formula takes the supremum of `φ y` over `0 ≤ y ≤ x` in a solid
additive set. It is additive on the positive cone and extends continuously.
Taking the whole space gives the positive part of `φ`, and every functional
is a difference of two positive ones.

## Main declarations

* `TauCeti.IsPositiveFunctional`: positivity of a continuous linear functional.
* `TauCeti.idealFun`: restriction to a solid additive set.
* `TauCeti.exists_pos_sub`: positive decomposition of a real continuous linear functional.

## References

* P. van den Bosch, *GrothendieckMarcinkiewicz*, `GM.idealFun` and `GM.exists_pos_sub` (Apache-2.0).
  <https://github.com/pascalvdbosch/GrothendieckMarcinkiewicz/tree/d21e468561467f1c8944006c718fea52ce016e4b>
* P. Meyer-Nieberg, *Banach Lattices*, Springer, 1991, §1.4.
-/

public noncomputable section

open Set

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E]
  [NormedSpace ℝ E]

/-- A real continuous linear functional is positive if it is nonnegative on the positive cone. -/
def IsPositiveFunctional (φ : StrongDual ℝ E) : Prop :=
  ∀ x, 0 ≤ x → 0 ≤ φ x

omit [NormedSpace ℝ E] in
theorem norm_le_of_nonneg_le {x y : E} (hx : 0 ≤ x) (hxy : x ≤ y) : ‖x‖ ≤ ‖y‖ := by
  have hy : 0 ≤ y := hx.trans hxy
  exact norm_le_norm_of_abs_le_abs (by rw [abs_of_nonneg hx, abs_of_nonneg hy]; exact hxy)

omit [HasSolidNorm E] [NormedSpace ℝ E] in
theorem posPart_le_abs' (x : E) : x⁺ ≤ |x| := by
  rw [← posPart_add_negPart x]; exact le_add_of_nonneg_right (negPart_nonneg x)

omit [HasSolidNorm E] [NormedSpace ℝ E] in
theorem negPart_le_abs' (x : E) : x⁻ ≤ |x| := by
  rw [← posPart_add_negPart x]; exact le_add_of_nonneg_left (posPart_nonneg x)

omit [NormedSpace ℝ E] in
theorem norm_posPart_le (x : E) : ‖x⁺‖ ≤ ‖x‖ := by
  rw [← norm_abs_eq_norm x]; exact norm_le_of_nonneg_le (posPart_nonneg x) (posPart_le_abs' x)

omit [NormedSpace ℝ E] in
theorem norm_negPart_le (x : E) : ‖x⁻‖ ≤ ‖x‖ := by
  rw [← norm_abs_eq_norm x]; exact norm_le_of_nonneg_le (negPart_nonneg x) (negPart_le_abs' x)

/-! ### Restriction of a functional to an ideal -/

/-- A set closed under sums and solid in the positive cone. -/
def IsIdealSet (I : Set E) : Prop :=
  (0 : E) ∈ I ∧ (∀ y z, y ∈ I → z ∈ I → y + z ∈ I) ∧ ∀ y z, 0 ≤ y → y ≤ z → z ∈ I → y ∈ I

/-- `sup {φ y : 0 ≤ y ≤ x, y ∈ I}`. -/
def idealSup (φ : StrongDual ℝ E) (I : Set E) (x : E) : ℝ :=
  sSup ((fun y => φ y) '' {y | 0 ≤ y ∧ y ≤ x ∧ y ∈ I})

section IdealSup

variable {φ : StrongDual ℝ E} {I : Set E}

theorem apply_le_of_le {x y : E} (hy : 0 ≤ y) (hyx : y ≤ x) : φ y ≤ ‖φ‖ * ‖x‖ :=
  (le_abs_self _).trans ((φ.le_opNorm y).trans (by gcongr; exact norm_le_of_nonneg_le hy hyx))

theorem bddAbove_idealSup (x : E) :
    BddAbove ((fun y => φ y) '' {y | 0 ≤ y ∧ y ≤ x ∧ y ∈ I}) :=
  ⟨‖φ‖ * ‖x‖, by rintro _ ⟨y, ⟨hy, hyx, -⟩, rfl⟩; exact apply_le_of_le hy hyx⟩

theorem le_idealSup {x y : E} (hy : 0 ≤ y) (hyx : y ≤ x) (hyI : y ∈ I) : φ y ≤ idealSup φ I x :=
  le_csSup (bddAbove_idealSup x) ⟨y, ⟨hy, hyx, hyI⟩, rfl⟩

omit [IsOrderedAddMonoid E] [HasSolidNorm E] in
theorem idealSup_le {x : E} (hx : 0 ≤ x) (hI : IsIdealSet I) {B : ℝ}
    (h : ∀ y, 0 ≤ y → y ≤ x → y ∈ I → φ y ≤ B) : idealSup φ I x ≤ B :=
  csSup_le ⟨φ 0, 0, ⟨le_rfl, hx, hI.1⟩, rfl⟩ (by
    rintro _ ⟨y, ⟨hy, hyx, hyI⟩, rfl⟩
    exact h y hy hyx hyI)

theorem idealSup_nonneg {x : E} (hx : 0 ≤ x) (hI : IsIdealSet I) : 0 ≤ idealSup φ I x := by
  simpa using le_idealSup (φ := φ) le_rfl hx hI.1

theorem idealSup_le_norm {x : E} (hx : 0 ≤ x) (hI : IsIdealSet I) :
    idealSup φ I x ≤ ‖φ‖ * ‖x‖ :=
  idealSup_le hx hI fun _ hy hyx _ => apply_le_of_le hy hyx

theorem idealSup_zero (hI : IsIdealSet I) : idealSup φ I 0 = 0 := by
  refine le_antisymm (idealSup_le le_rfl hI fun y hy hy0 _ => ?_) (idealSup_nonneg le_rfl hI)
  rw [le_antisymm hy0 hy, map_zero]

/-- Additivity on the cone (Riesz decomposition). -/
theorem idealSup_add {x z : E} (hx : 0 ≤ x) (hz : 0 ≤ z) (hI : IsIdealSet I) :
    idealSup φ I (x + z) = idealSup φ I x + idealSup φ I z := by
  apply le_antisymm
  · refine idealSup_le (add_nonneg hx hz) hI fun y hy hyxz hyI => ?_
    have h1 : 0 ≤ y ⊓ x := le_inf hy hx
    have h2 : y ⊓ x ≤ y := inf_le_left
    have h3 : 0 ≤ y - y ⊓ x := sub_nonneg.2 h2
    have h4 : y - y ⊓ x ≤ z := by
      rw [sub_le_iff_le_add, add_inf]
      exact le_inf (le_add_of_nonneg_left hz) (by rw [add_comm]; exact hyxz)
    have h5 : y - y ⊓ x ≤ y := sub_le_self _ h1
    calc φ y = φ (y ⊓ x) + φ (y - y ⊓ x) := by rw [← map_add, add_sub_cancel]
      _ ≤ idealSup φ I x + idealSup φ I z := add_le_add
          (le_idealSup h1 inf_le_right (hI.2.2 _ _ h1 h2 hyI))
          (le_idealSup h3 h4 (hI.2.2 _ _ h3 h5 hyI))
  · have key : ∀ y₁, 0 ≤ y₁ → y₁ ≤ x → y₁ ∈ I → ∀ y₂, 0 ≤ y₂ → y₂ ≤ z → y₂ ∈ I →
        φ y₁ + φ y₂ ≤ idealSup φ I (x + z) := fun y₁ h1 h1x h1I y₂ h2 h2z h2I => by
      rw [← map_add]
      exact le_idealSup (add_nonneg h1 h2) (add_le_add h1x h2z) (hI.2.1 _ _ h1I h2I)
    have hx' : idealSup φ I x ≤ idealSup φ I (x + z) - idealSup φ I z := by
      refine idealSup_le hx hI fun y₁ h1 h1x h1I => ?_
      have : idealSup φ I z ≤ idealSup φ I (x + z) - φ y₁ :=
        idealSup_le hz hI fun y₂ h2 h2z h2I => by linarith [key y₁ h1 h1x h1I y₂ h2 h2z h2I]
      linarith
    linarith

end IdealSup

/-- The extension of `idealSup` to a functional: `x ↦ P(x⁺) - P(x⁻)`. -/
def idealAdd (φ : StrongDual ℝ E) {I : Set E} (hI : IsIdealSet I) : E →+ ℝ :=
  AddMonoidHom.mk' (fun x => idealSup φ I x⁺ - idealSup φ I x⁻) fun a b => by
    have hdec : ∀ {a p q : E}, 0 ≤ p → 0 ≤ q → a = p - q →
        idealSup φ I a⁺ - idealSup φ I a⁻ = idealSup φ I p - idealSup φ I q := by
      intro a p q hp hq ha
      have : a⁺ + q = p + a⁻ := by
        rw [← sub_eq_sub_iff_add_eq_add, posPart_sub_negPart, ha]
      have h1 := congrArg (idealSup φ I) this
      rw [idealSup_add (posPart_nonneg a) hq hI, idealSup_add hp (negPart_nonneg a) hI] at h1
      linarith
    rw [hdec (add_nonneg (posPart_nonneg a) (posPart_nonneg b))
      (add_nonneg (negPart_nonneg a) (negPart_nonneg b))
      (by rw [add_sub_add_comm, posPart_sub_negPart, posPart_sub_negPart]),
      idealSup_add (posPart_nonneg a) (posPart_nonneg b) hI,
      idealSup_add (negPart_nonneg a) (negPart_nonneg b) hI]
    ring

theorem norm_idealAdd_le (φ : StrongDual ℝ E) {I : Set E} (hI : IsIdealSet I) (x : E) :
    ‖idealAdd φ hI x‖ ≤ (2 * ‖φ‖) * ‖x‖ := by
  change |idealSup φ I x⁺ - idealSup φ I x⁻| ≤ _
  have h1 := idealSup_nonneg (φ := φ) (posPart_nonneg x) hI
  have h2 := idealSup_nonneg (φ := φ) (negPart_nonneg x) hI
  have h3 := (idealSup_le_norm (φ := φ) (posPart_nonneg x) hI).trans
    (mul_le_mul_of_nonneg_left (norm_posPart_le x) (norm_nonneg φ))
  have h4 := (idealSup_le_norm (φ := φ) (negPart_nonneg x) hI).trans
    (mul_le_mul_of_nonneg_left (norm_negPart_le x) (norm_nonneg φ))
  rw [abs_le]; constructor <;> nlinarith

/-- The restriction of `φ` to the ideal `I`, a positive functional.
Adapted from `GM.idealFun` in P. van den Bosch’s formalization. -/
def idealFun (φ : StrongDual ℝ E) {I : Set E} (hI : IsIdealSet I) :
    StrongDual ℝ E :=
  (idealAdd φ hI).toRealLinearMap
    (AddMonoidHomClass.continuous_of_bound _ _ (norm_idealAdd_le φ hI))

theorem idealFun_apply {φ : StrongDual ℝ E} {I : Set E} (hI : IsIdealSet I) {x : E}
    (hx : 0 ≤ x) : idealFun φ hI x = idealSup φ I x := by
  change idealSup φ I x⁺ - idealSup φ I x⁻ = _
  rw [posPart_of_nonneg hx, negPart_eq_zero.2 hx, idealSup_zero hI, sub_zero]

theorem idealFun_isPos (φ : StrongDual ℝ E) {I : Set E} (hI : IsIdealSet I) :
    IsPositiveFunctional (idealFun φ hI) := fun x hx => by
  rw [idealFun_apply hI hx]; exact idealSup_nonneg hx hI

omit [IsOrderedAddMonoid E] [HasSolidNorm E] [NormedSpace ℝ E] in
theorem isIdealSet_univ : IsIdealSet (univ : Set E) :=
  ⟨mem_univ _, fun _ _ _ _ => mem_univ _, fun _ _ _ _ _ => mem_univ _⟩

/-- Every functional is a difference of two positive functionals.
Adapted from `GM.exists_pos_sub` in P. van den Bosch’s formalization. -/
theorem exists_pos_sub (φ : StrongDual ℝ E) :
    ∃ g h : StrongDual ℝ E, IsPositiveFunctional g ∧ IsPositiveFunctional h ∧ φ = g - h := by
  refine ⟨idealFun φ isIdealSet_univ, idealFun φ isIdealSet_univ - φ,
    idealFun_isPos φ isIdealSet_univ, fun x hx => ?_, by abel⟩
  rw [sub_apply, idealFun_apply isIdealSet_univ hx, sub_nonneg]
  exact le_idealSup hx le_rfl (mem_univ x)

end TauCeti
