/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Positive
import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
import TauCeti.Algebra.Order.Group.Pointwise.Interval
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# Positive parts of functionals relative to solid additive sets

For a continuous linear functional `φ` on a real normed vector lattice, the
Riesz–Kantorovich formula takes the supremum of `φ y` over `0 ≤ y ≤ x` in a solid
additive set. It is additive on the positive cone and extends continuously.
Taking the whole space gives the positive part of `φ`, and every functional
is a difference of two positive ones.

## Main declarations

* `StrongDual.posPartOn`: the positive part relative to a solid additive set.
* `StrongDual.exists_eq_sub_positive`: positive decomposition of a real continuous functional.

## References

* P. van den Bosch, *GrothendieckMarcinkiewicz*, `GM.idealFun` and `GM.exists_pos_sub` (Apache-2.0).
  <https://github.com/pascalvdbosch/GrothendieckMarcinkiewicz/tree/d21e468561467f1c8944006c718fea52ce016e4b>
* P. Meyer-Nieberg, *Banach Lattices*, Springer, 1991, §1.4.
-/

public noncomputable section

open Set

/-- A set containing zero, closed under addition, and downward closed within the positive cone. -/
def IsAddSolidSet {E : Type*} [Zero E] [Add E] [LE E] (I : Set E) : Prop :=
  (0 : E) ∈ I ∧ (∀ y z, y ∈ I → z ∈ I → y + z ∈ I) ∧ ∀ y z, 0 ≤ y → y ≤ z → z ∈ I → y ∈ I

/-- The whole space is a solid additive set. -/
@[simp]
theorem isAddSolidSet_univ {E : Type*} [Zero E] [Add E] [LE E] : IsAddSolidSet (univ : Set E) :=
  ⟨mem_univ _, fun _ _ _ _ ↦ mem_univ _, fun _ _ _ _ _ ↦ mem_univ _⟩

namespace StrongDual

open scoped Pointwise

variable {E : Type*} [NormedAddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E]
  [NormedSpace ℝ E]

/-- `sup {φ y : 0 ≤ y ≤ x, y ∈ I}`. -/
def posPartSupOn (φ : StrongDual ℝ E) (I : Set E) (x : E) : ℝ :=
  sSup ((fun y => φ y) '' {y | 0 ≤ y ∧ y ≤ x ∧ y ∈ I})

section Supremum

variable {φ : StrongDual ℝ E} {I : Set E}

private theorem apply_le_opNorm_mul_norm_of_nonneg_of_le {x y : E} (hy : 0 ≤ y) (hyx : y ≤ x) :
    φ y ≤ ‖φ‖ * ‖x‖ :=
  (le_abs_self _).trans <| (φ.le_opNorm y).trans <|
    mul_le_mul_of_nonneg_left (norm_le_norm_of_abs_le_abs (by
      rwa [abs_of_nonneg hy, abs_of_nonneg (hy.trans hyx)])) (norm_nonneg φ)

private theorem bddAbove_posPartSupOn (x : E) :
    BddAbove ((fun y => φ y) '' {y | 0 ≤ y ∧ y ≤ x ∧ y ∈ I}) :=
  ⟨‖φ‖ * ‖x‖, by
    rintro _ ⟨y, ⟨hy, hyx, -⟩, rfl⟩
    exact apply_le_opNorm_mul_norm_of_nonneg_of_le hy hyx⟩

/-- Each admissible vector gives a lower bound for the defining supremum. -/
theorem le_posPartSupOn {x y : E} (hy : 0 ≤ y) (hyx : y ≤ x) (hyI : y ∈ I) :
    φ y ≤ posPartSupOn φ I x :=
  le_csSup (bddAbove_posPartSupOn x) ⟨y, ⟨hy, hyx, hyI⟩, rfl⟩

omit [IsOrderedAddMonoid E] [HasSolidNorm E] in
/-- A uniform upper bound for admissible evaluations bounds the defining supremum. -/
theorem posPartSupOn_le {x : E} (hx : 0 ≤ x) (hI : IsAddSolidSet I) {B : ℝ}
    (h : ∀ y, 0 ≤ y → y ≤ x → y ∈ I → φ y ≤ B) : posPartSupOn φ I x ≤ B :=
  csSup_le ⟨φ 0, 0, ⟨le_rfl, hx, hI.1⟩, rfl⟩ (by
    rintro _ ⟨y, ⟨hy, hyx, hyI⟩, rfl⟩
    exact h y hy hyx hyI)

/-- The supremum is nonnegative because zero is admissible. -/
theorem posPartSupOn_nonneg {x : E} (hx : 0 ≤ x) (hI : IsAddSolidSet I) :
    0 ≤ posPartSupOn φ I x := by
  simpa using le_posPartSupOn (φ := φ) le_rfl hx hI.1

/-- The defining supremum is bounded by the operator norm times the norm of the endpoint. -/
theorem posPartSupOn_le_opNorm_mul_norm {x : E} (hx : 0 ≤ x) (hI : IsAddSolidSet I) :
    posPartSupOn φ I x ≤ ‖φ‖ * ‖x‖ :=
  posPartSupOn_le hx hI fun _ hy hyx _ => apply_le_opNorm_mul_norm_of_nonneg_of_le hy hyx

/-- The supremum at zero is zero. -/
@[simp]
theorem posPartSupOn_zero (hI : IsAddSolidSet I) : posPartSupOn φ I 0 = 0 := by
  refine le_antisymm (posPartSupOn_le le_rfl hI fun y hy hy0 _ ↦ ?_)
    (posPartSupOn_nonneg le_rfl hI)
  rw [le_antisymm hy0 hy, map_zero]

/-- The supremum formula is additive on the positive cone by Riesz decomposition. -/
theorem posPartSupOn_add {x z : E} (hx : 0 ≤ x) (hz : 0 ≤ z) (hI : IsAddSolidSet I) :
    posPartSupOn φ I (x + z) = posPartSupOn φ I x + posPartSupOn φ I z := by
  let A (w : E) := {y | 0 ≤ y ∧ y ≤ w ∧ y ∈ I}
  have hA : A x + A z = A (x + z) := by
    ext y
    rw [Set.mem_add]
    constructor
    · rintro ⟨u, ⟨hu₀, hux, huI⟩, v, ⟨hv₀, hvz, hvI⟩, rfl⟩
      exact ⟨add_nonneg hu₀ hv₀, add_le_add hux hvz, hI.2.1 _ _ huI hvI⟩
    · rintro ⟨hy, hyxz, hyI⟩
      have hy' : y ∈ Icc (0 : E) x + Icc 0 z := by
        rw [Icc_add_Icc_of_semilatticeSup hx hz, zero_add]
        exact ⟨hy, hyxz⟩
      obtain ⟨u, hu, v, hv, rfl⟩ := Set.mem_add.1 hy'
      exact ⟨u, ⟨hu.1, hu.2, hI.2.2 _ _ hu.1 (le_add_of_nonneg_right hv.1) hyI⟩,
        v, ⟨hv.1, hv.2, hI.2.2 _ _ hv.1 (le_add_of_nonneg_left hu.1) hyI⟩, rfl⟩
  have hn {w : E} (hw : 0 ≤ w) : (φ '' A w).Nonempty :=
    ⟨φ 0, 0, ⟨le_rfl, hw, hI.1⟩, rfl⟩
  change sSup (φ.toAddMonoidHom '' A (x + z)) = sSup (φ '' A x) + sSup (φ '' A z)
  rw [← hA, Set.image_add]
  exact csSup_add (hn hx) (bddAbove_posPartSupOn x) (hn hz) (bddAbove_posPartSupOn z)

end Supremum

private theorem posPartSupOn_sub_eq (φ : StrongDual ℝ E) {I : Set E} (hI : IsAddSolidSet I)
    {x u v : E} (hu : 0 ≤ u) (hv : 0 ≤ v) (hx : x = u - v) :
    posPartSupOn φ I x⁺ - posPartSupOn φ I x⁻ = posPartSupOn φ I u - posPartSupOn φ I v := by
  have he : x⁺ + v = u + x⁻ := by
    rw [← sub_eq_sub_iff_add_eq_add, posPart_sub_negPart, hx]
  have hs := congrArg (posPartSupOn φ I) he
  rw [posPartSupOn_add (posPart_nonneg x) hv hI, posPartSupOn_add hu (negPart_nonneg x) hI] at hs
  linarith

private def posPartAddOn (φ : StrongDual ℝ E) {I : Set E} (hI : IsAddSolidSet I) : E →+ ℝ :=
  AddMonoidHom.mk' (fun x ↦ posPartSupOn φ I x⁺ - posPartSupOn φ I x⁻) fun a b ↦ by
    rw [posPartSupOn_sub_eq φ hI (add_nonneg (posPart_nonneg a) (posPart_nonneg b))
      (add_nonneg (negPart_nonneg a) (negPart_nonneg b))
      (by rw [add_sub_add_comm, posPart_sub_negPart, posPart_sub_negPart]),
      posPartSupOn_add (posPart_nonneg a) (posPart_nonneg b) hI,
      posPartSupOn_add (negPart_nonneg a) (negPart_nonneg b) hI]
    ring

private theorem posPartAddOn_apply (φ : StrongDual ℝ E) {I : Set E} (hI : IsAddSolidSet I) (x : E) :
    posPartAddOn φ hI x = posPartSupOn φ I x⁺ - posPartSupOn φ I x⁻ := rfl

private theorem norm_posPartAddOn_le (φ : StrongDual ℝ E) {I : Set E} (hI : IsAddSolidSet I)
    (x : E) :
    ‖posPartAddOn φ hI x‖ ≤ ‖φ‖ * ‖x‖ := by
  rw [posPartAddOn_apply, Real.norm_eq_abs]
  have hx₁ : ‖x⁺‖ ≤ ‖x‖ := by simpa [posPart_def] using norm_sup_sub_sup_le_norm x 0 0
  have hx₂ : ‖x⁻‖ ≤ ‖x‖ := by
    simpa [negPart_def] using norm_sup_sub_sup_le_norm (-x) 0 0
  have h₁ := posPartSupOn_nonneg (φ := φ) (posPart_nonneg x) hI
  have h₂ := posPartSupOn_nonneg (φ := φ) (negPart_nonneg x) hI
  have h₃ := (posPartSupOn_le_opNorm_mul_norm (φ := φ) (posPart_nonneg x) hI).trans
    (mul_le_mul_of_nonneg_left hx₁ (norm_nonneg φ))
  have h₄ := (posPartSupOn_le_opNorm_mul_norm (φ := φ) (negPart_nonneg x) hI).trans
    (mul_le_mul_of_nonneg_left hx₂ (norm_nonneg φ))
  rw [abs_le]
  constructor <;> linarith

private def posPartContinuousOn (φ : StrongDual ℝ E) {I : Set E} (hI : IsAddSolidSet I) :
    StrongDual ℝ E :=
  (posPartAddOn φ hI).toRealLinearMap
    (AddMonoidHomClass.continuous_of_bound _ _ (norm_posPartAddOn_le φ hI))

private theorem posPartContinuousOn_apply (φ : StrongDual ℝ E) {I : Set E} (hI : IsAddSolidSet I)
    (x : E) : posPartContinuousOn φ hI x = posPartAddOn φ hI x := rfl

/-- The Riesz–Kantorovich positive part of `φ` relative to `I`. For `I = univ`
this is the positive part of `φ`. -/
def posPartOn (φ : StrongDual ℝ E) {I : Set E} (hI : IsAddSolidSet I) : E →P[ℝ] ℝ :=
  PositiveContinuousLinearMap.mk₀ (posPartContinuousOn φ hI) fun x hx ↦ by
    rw [posPartContinuousOn_apply, posPartAddOn_apply, posPart_of_nonneg hx, negPart_eq_zero.2 hx,
      posPartSupOn_zero hI, sub_zero]
    exact posPartSupOn_nonneg hx hI

/-- Evaluate the positive part on an arbitrary vector using its positive and negative parts. -/
theorem posPartOn_apply (φ : StrongDual ℝ E) {I : Set E} (hI : IsAddSolidSet I) (x : E) :
    φ.posPartOn hI x = posPartSupOn φ I x⁺ - posPartSupOn φ I x⁻ := by
  rw [posPartOn, PositiveContinuousLinearMap.mk₀_apply, posPartContinuousOn_apply,
    posPartAddOn_apply]

/-- On the positive cone, the positive part is the supremum in the defining formula. -/
theorem posPartOn_apply_of_nonneg (φ : StrongDual ℝ E) {I : Set E} (hI : IsAddSolidSet I) {x : E}
    (hx : 0 ≤ x) : φ.posPartOn hI x = posPartSupOn φ I x := by
  rw [posPartOn_apply, posPart_of_nonneg hx, negPart_eq_zero.2 hx, posPartSupOn_zero hI, sub_zero]

/-- The positive part dominates `φ` on nonnegative elements of the solid set. -/
theorem le_posPartOn_apply (φ : StrongDual ℝ E) {I : Set E} (hI : IsAddSolidSet I)
    {x : E} (hx : 0 ≤ x) (hxI : x ∈ I) : φ x ≤ φ.posPartOn hI x := by
  rw [posPartOn_apply_of_nonneg φ hI hx]
  exact le_posPartSupOn hx le_rfl hxI

/-- Every continuous real functional on a normed vector lattice is a difference of two positive
continuous linear functionals. -/
theorem exists_eq_sub_positive (φ : StrongDual ℝ E) :
    ∃ g h : E →P[ℝ] ℝ, φ = g.toContinuousLinearMap - h.toContinuousLinearMap := by
  let g := φ.posPartOn isAddSolidSet_univ
  let h := PositiveContinuousLinearMap.mk₀ (g.toContinuousLinearMap - φ) fun x hx ↦ by
    rw [sub_apply, sub_nonneg]
    exact φ.le_posPartOn_apply isAddSolidSet_univ hx (mem_univ x)
  refine ⟨g, h, ?_⟩
  simp only [h, PositiveContinuousLinearMap.toContinuousLinearMap_mk₀, sub_sub_cancel]

end StrongDual
