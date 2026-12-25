/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Order.Lattice.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Positive
public import TauCeti.Algebra.Order.Group.PositivePartHom
import Mathlib.Topology.Instances.RealVectorSpace
import TauCeti.Algebra.Order.Group.Lattice
import Mathlib.Tactic.Linarith

/-!
# Positive parts of functionals relative to hereditary additive submonoids

For a continuous linear functional `φ` on a real normed vector lattice, the
Riesz–Kantorovich formula takes the supremum of `φ y` over `0 ≤ y ≤ x` in a hereditary
additive submonoid. It is additive on the positive cone and extends continuously.
Taking the whole space gives the positive part of `φ`, and every functional
is a difference of two positive ones.

## Main declarations

* `StrongDual.posPartOn`: the positive part relative to a hereditary additive submonoid.
* `StrongDual.exists_eq_sub_positive`: positive decomposition of a real continuous functional.
* `PositiveContinuousLinearMap.exists_le_apply_eq_zero_and_forall_apply_eq`: a positive functional
  dominates a positive functional that vanishes at `x` and agrees with it on every `y` such that
  `y ⊓ x = 0`.

## References

* P. van den Bosch, *GrothendieckMarcinkiewicz*, `GM.idealFun` and `GM.exists_pos_sub` (Apache-2.0).
  <https://github.com/pascalvdbosch/GrothendieckMarcinkiewicz/tree/d21e468561467f1c8944006c718fea52ce016e4b>
* P. Meyer-Nieberg, *Banach Lattices*, Springer, 1991, §1.4.
-/

public noncomputable section

open Set

namespace StrongDual

open scoped Pointwise

variable {E : Type*} [NormedAddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E]
  [NormedSpace ℝ E]

/-- The supremum of evaluations of `φ` on `I ∩ Icc 0 x`. -/
abbrev posPartSupOn (φ : StrongDual ℝ E) (I : AddSubmonoid E) (x : E) : ℝ :=
  φ.toAddMonoidHom.posPartSupOn I x

omit [IsOrderedAddMonoid E] [HasSolidNorm E] in
/-- The positive-part supremum over the full submonoid is an interval supremum. -/
theorem posPartSupOn_top_eq_sSup_image_Icc (φ : StrongDual ℝ E) (x : E) :
    φ.posPartSupOn ⊤ x = sSup (φ '' Icc 0 x) := by
  simp only [posPartSupOn, AddMonoidHom.posPartSupOn_top_eq_sSup_image_Icc,
    LinearMap.toAddMonoidHom_coe, ContinuousLinearMap.coe_coe]

section Supremum

variable {φ : StrongDual ℝ E} {I : AddSubmonoid E}

/-- Bound the evaluation at a nonnegative vector by the norm of an upper bound. -/
theorem apply_le_opNorm_mul_norm_of_nonneg_of_le {x y : E} (hy : 0 ≤ y) (hyx : y ≤ x) :
    φ y ≤ ‖φ‖ * ‖x‖ :=
  (le_abs_self _).trans <| (φ.le_opNorm y).trans <|
    mul_le_mul_of_nonneg_left (TauCeti.norm_le_norm_of_le_of_nonneg hyx hy) (norm_nonneg φ)

/-- A continuous functional on a solid-norm lattice is bounded above on every interval
from zero to a vector. -/
theorem bddAbove_image_Icc (φ : StrongDual ℝ E) (x : E) : BddAbove (φ.toAddMonoidHom '' Icc 0 x) :=
  ⟨‖φ‖ * ‖x‖, by
    rintro _ ⟨y, hy, rfl⟩
    exact apply_le_opNorm_mul_norm_of_nonneg_of_le hy.1 hy.2⟩

/-- Each admissible vector gives a lower bound for the defining supremum. -/
theorem le_posPartSupOn {x y : E} (hy : 0 ≤ y) (hyx : y ≤ x) (hyI : y ∈ I) :
    φ y ≤ posPartSupOn φ I x :=
  AddMonoidHom.le_posPartSupOn (bddAbove_image_Icc φ) hy hyx hyI

/-- The supremum is nonnegative because zero is admissible. -/
theorem posPartSupOn_nonneg {x : E} (hx : 0 ≤ x) :
    0 ≤ posPartSupOn φ I x :=
  AddMonoidHom.posPartSupOn_nonneg (bddAbove_image_Icc φ) hx

/-- The defining supremum is bounded by the operator norm times the norm of the endpoint. -/
theorem posPartSupOn_le_opNorm_mul_norm {x : E} (hx : 0 ≤ x) :
    posPartSupOn φ I x ≤ ‖φ‖ * ‖x‖ :=
  AddMonoidHom.posPartSupOn_le (φ := φ.toAddMonoidHom) hx fun _ hy hyx _ =>
    apply_le_opNorm_mul_norm_of_nonneg_of_le hy hyx

end Supremum

private theorem norm_posPartAddOn_le (φ : StrongDual ℝ E) {I : AddSubmonoid E}
    (hI : TauCeti.IsHereditary I)
    (x : E) :
    ‖φ.toAddMonoidHom.posPartAddOn (bddAbove_image_Icc φ) hI x‖ ≤ ‖φ‖ * ‖x‖ := by
  rw [AddMonoidHom.posPartAddOn_apply, Real.norm_eq_abs]
  have h₁ := posPartSupOn_nonneg (φ := φ) (I := I) (posPart_nonneg x)
  have h₂ := posPartSupOn_nonneg (φ := φ) (I := I) (negPart_nonneg x)
  have h₃ := (posPartSupOn_le_opNorm_mul_norm (φ := φ) (I := I) (posPart_nonneg x)).trans
    (mul_le_mul_of_nonneg_left (TauCeti.norm_posPart_le x) (norm_nonneg φ))
  have h₄ := (posPartSupOn_le_opNorm_mul_norm (φ := φ) (I := I) (negPart_nonneg x)).trans
    (mul_le_mul_of_nonneg_left (TauCeti.norm_negPart_le x) (norm_nonneg φ))
  rw [abs_le]
  constructor <;> linarith

/-- The Riesz–Kantorovich positive part of `φ` relative to `I`. For `I = univ`
this is the positive part of `φ`. -/
def posPartOn (φ : StrongDual ℝ E) {I : AddSubmonoid E}
    (hI : TauCeti.IsHereditary I) : E →P[ℝ] ℝ :=
  PositiveContinuousLinearMap.mk₀
    ((φ.toAddMonoidHom.posPartAddOn (bddAbove_image_Icc φ) hI).toRealLinearMap
      (AddMonoidHomClass.continuous_of_bound _ _ (norm_posPartAddOn_le φ hI))) fun x hx ↦ by
    rw [AddMonoidHom.coe_toRealLinearMap, AddMonoidHom.posPartAddOn_apply_of_nonneg _ _ _ hx]
    exact posPartSupOn_nonneg hx

/-- Evaluate the positive part on an arbitrary vector using its positive and negative parts. -/
theorem posPartOn_apply (φ : StrongDual ℝ E) {I : AddSubmonoid E}
    (hI : TauCeti.IsHereditary I) (x : E) :
    φ.posPartOn hI x = posPartSupOn φ I x⁺ - posPartSupOn φ I x⁻ := by
  rw [posPartOn, PositiveContinuousLinearMap.mk₀_apply, AddMonoidHom.coe_toRealLinearMap,
    AddMonoidHom.posPartAddOn_apply]

/-- On the positive cone, the positive part is the supremum in the defining formula. -/
theorem posPartOn_apply_of_nonneg (φ : StrongDual ℝ E) {I : AddSubmonoid E}
    (hI : TauCeti.IsHereditary I) {x : E}
    (hx : 0 ≤ x) : φ.posPartOn hI x = posPartSupOn φ I x := by
  rw [posPartOn, PositiveContinuousLinearMap.mk₀_apply, AddMonoidHom.coe_toRealLinearMap,
    AddMonoidHom.posPartAddOn_apply_of_nonneg _ _ _ hx]

/-- The positive part dominates `φ` on nonnegative elements of the hereditary submonoid. -/
theorem le_posPartOn_apply (φ : StrongDual ℝ E) {I : AddSubmonoid E}
    (hI : TauCeti.IsHereditary I)
    {x : E} (hx : 0 ≤ x) (hxI : x ∈ I) : φ x ≤ φ.posPartOn hI x := by
  rw [posPartOn_apply_of_nonneg φ hI hx]
  exact le_posPartSupOn hx le_rfl hxI

/-- A positive functional dominating `φ` on nonnegative elements of `I` dominates
the positive part relative to `I`. -/
theorem posPartOn_apply_le_of_le (φ : StrongDual ℝ E) {I : AddSubmonoid E}
    (hI : TauCeti.IsHereditary I) (g : E →P[ℝ] ℝ)
    (hg : ∀ x, 0 ≤ x → x ∈ I → φ x ≤ g x) {x : E} (hx : 0 ≤ x) :
    φ.posPartOn hI x ≤ g x := by
  rw [posPartOn_apply_of_nonneg φ hI hx]
  exact AddMonoidHom.posPartSupOn_le (φ := φ.toAddMonoidHom) hx fun y hy hyx hyI =>
    (hg y hy hyI).trans (g.monotone hyx)

/-- Taking a positive part relative to a hereditary submonoid is norm contractive. -/
theorem norm_posPartOn_le (φ : StrongDual ℝ E) {I : AddSubmonoid E}
    (hI : TauCeti.IsHereditary I) : ‖(φ.posPartOn hI).toContinuousLinearMap‖ ≤ ‖φ‖ := by
  rw [posPartOn, PositiveContinuousLinearMap.toContinuousLinearMap_mk₀]
  exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg φ) fun x => by
    rw [AddMonoidHom.coe_toRealLinearMap]
    exact norm_posPartAddOn_le φ hI x

/-- The positive part given by the Riesz–Kantorovich formula on the whole space. -/
def posPart (φ : StrongDual ℝ E) : E →P[ℝ] ℝ :=
  φ.posPartOn AddSubmonoid.isHereditary_top

/-- The positive part acts by the difference of the suprema on the positive and negative parts. -/
theorem posPart_apply (φ : StrongDual ℝ E) (x : E) :
    φ.posPart x = posPartSupOn φ ⊤ x⁺ - posPartSupOn φ ⊤ x⁻ :=
  φ.posPartOn_apply AddSubmonoid.isHereditary_top x

/-- On a nonnegative vector the positive part is the defining supremum. -/
theorem posPart_apply_of_nonneg (φ : StrongDual ℝ E) {x : E} (hx : 0 ≤ x) :
    φ.posPart x = posPartSupOn φ ⊤ x :=
  φ.posPartOn_apply_of_nonneg AddSubmonoid.isHereditary_top hx

/-- The positive part dominates the original functional on the positive cone. -/
theorem le_posPart_apply (φ : StrongDual ℝ E) {x : E} (hx : 0 ≤ x) :
    φ x ≤ φ.posPart x :=
  φ.le_posPartOn_apply AddSubmonoid.isHereditary_top hx (AddSubmonoid.mem_top x)

/-- A positive functional dominating `φ` on nonnegative vectors also dominates its positive part. -/
theorem posPart_apply_le_of_le (φ : StrongDual ℝ E) (g : E →P[ℝ] ℝ)
    (hg : ∀ x, 0 ≤ x → φ x ≤ g x) {x : E} (hx : 0 ≤ x) : φ.posPart x ≤ g x :=
  φ.posPartOn_apply_le_of_le AddSubmonoid.isHereditary_top g (fun y hy _ => hg y hy) hx

/-- The positive part has operator norm bounded by that of the original functional. -/
theorem norm_posPart_le (φ : StrongDual ℝ E) : ‖φ.posPart.toContinuousLinearMap‖ ≤ ‖φ‖ :=
  φ.norm_posPartOn_le AddSubmonoid.isHereditary_top

/-- The negative part is the positive part of the negated functional. -/
def negPart (φ : StrongDual ℝ E) : E →P[ℝ] ℝ := (-φ).posPart

/-- The negative part is the positive part of the negated functional. -/
theorem negPart_eq_posPart_neg (φ : StrongDual ℝ E) : φ.negPart = (-φ).posPart := by
  rw [negPart]

private theorem posPartSupOn_top_le_add_neg (φ : StrongDual ℝ E) (x : E) (hx : 0 ≤ x) :
    φ.posPartSupOn ⊤ x ≤ φ x + (-φ).posPartSupOn ⊤ x := by
  refine AddMonoidHom.posPartSupOn_le (φ := φ.toAddMonoidHom) hx fun y hy hyx _ => ?_
  have h := le_posPartSupOn (φ := -φ) (sub_nonneg.2 hyx) (sub_le_self _ hy)
    (AddSubmonoid.mem_top (x - y))
  rw [neg_apply, map_sub] at h
  have hy' : φ y ≤ φ x + (-φ).posPartSupOn ⊤ x := by linarith
  simpa only [← ContinuousLinearMap.coe_coe, LinearMap.toAddMonoidHom_coe] using hy'

private theorem posPart_sub_negPart_apply_of_nonneg (φ : StrongDual ℝ E) (x : E) (hx : 0 ≤ x) :
    φ.posPart x - φ.negPart x = φ x := by
  rw [negPart, posPart_apply_of_nonneg φ hx, posPart_apply_of_nonneg (-φ) hx]
  have h₁ := posPartSupOn_top_le_add_neg φ x hx
  have h₂ := posPartSupOn_top_le_add_neg (-φ) x hx
  rw [neg_neg, neg_apply] at h₂
  linarith

/-- Subtracting the negative part from the positive part recovers the original functional. -/
@[simp] theorem posPart_sub_negPart (φ : StrongDual ℝ E) :
    φ.posPart.toContinuousLinearMap - φ.negPart.toContinuousLinearMap = φ := by
  ext x
  have he (y : E) (hy : 0 ≤ y) :
      (φ.posPart.toContinuousLinearMap - φ.negPart.toContinuousLinearMap) y = φ y := by
    simpa only [sub_apply, PositiveContinuousLinearMap.coe_toContinuousLinearMap] using
      φ.posPart_sub_negPart_apply_of_nonneg y hy
  rw [← _root_.posPart_sub_negPart x, map_sub, map_sub,
    he _ (posPart_nonneg x), he _ (negPart_nonneg x)]

/-- Evaluating the negative part subtracts the original value from the positive part. -/
theorem negPart_apply (φ : StrongDual ℝ E) (x : E) :
    φ.negPart x = φ.posPart x - φ x := by
  have h := congrArg (fun g : StrongDual ℝ E => g x) φ.posPart_sub_negPart
  simp only [sub_apply, PositiveContinuousLinearMap.coe_toContinuousLinearMap] at h
  linarith

/-- The negative part dominates the negated functional on the positive cone. -/
theorem neg_apply_le_negPart_apply (φ : StrongDual ℝ E) {x : E} (hx : 0 ≤ x) :
    -φ x ≤ φ.negPart x := by
  simpa only [neg_apply, negPart] using (-φ).le_posPart_apply hx

/-- Every positive majorant of the negated functional bounds its negative part. -/
theorem negPart_apply_le_of_le (φ : StrongDual ℝ E) (g : E →P[ℝ] ℝ)
    (hg : ∀ x, 0 ≤ x → -φ x ≤ g x) {x : E} (hx : 0 ≤ x) : φ.negPart x ≤ g x := by
  rw [negPart]
  exact (-φ).posPart_apply_le_of_le g (fun y hy => by simpa only [neg_apply] using hg y hy) hx

/-- The operator norm of the negative part is bounded by the original norm. -/
theorem norm_negPart_le (φ : StrongDual ℝ E) : ‖φ.negPart.toContinuousLinearMap‖ ≤ ‖φ‖ := by
  simpa only [negPart, norm_neg] using (-φ).norm_posPart_le

/-- Every continuous real functional on a normed vector lattice is a difference of two positive
continuous linear functionals. -/
theorem exists_eq_sub_positive (φ : StrongDual ℝ E) :
    ∃ g h : E →P[ℝ] ℝ, φ = g.toContinuousLinearMap - h.toContinuousLinearMap :=
  ⟨φ.posPart, φ.negPart, φ.posPart_sub_negPart.symm⟩

end StrongDual

/-- For a positive functional `f` and a vector `x` there is a positive functional `g ≤ f` that
vanishes at `x` and agrees with `f` on every `y` with `y ⊓ x = 0`. -/
theorem PositiveContinuousLinearMap.exists_le_apply_eq_zero_and_forall_apply_eq
    {E : Type*} [NormedAddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E]
    [NormedSpace ℝ E] (f : E →P[ℝ] ℝ) (x : E) :
    ∃ g : E →P[ℝ] ℝ, (∀ y, 0 ≤ y → g y ≤ f y) ∧ g x = 0 ∧ ∀ y, y ⊓ x = 0 → g y = f y := by
  by_cases hx : 0 ≤ x
  swap
  -- If `x` is not nonnegative, then no `y` satisfies `y ⊓ x = 0`.
  · exact ⟨0, fun y hy ↦ f.map_nonneg hy, rfl, fun y hy ↦ (hx (hy.ge.trans inf_le_right)).elim⟩
  -- Otherwise take the positive part of `f` relative to the vectors disjoint from `x`.
  let D : AddSubmonoid E :=
    { carrier := {y | 0 ≤ y ∧ y ⊓ x = 0}
      zero_mem' := ⟨le_rfl, inf_of_le_left hx⟩
      add_mem' := fun {a b} ha hb ↦ ⟨add_nonneg ha.1 hb.1, le_antisymm
        ((TauCeti.add_inf_le_inf_add_inf_of_nonneg ha.1 hb.1 hx).trans_eq
          (by rw [ha.2, hb.2, add_zero])) (le_inf (add_nonneg ha.1 hb.1) hx)⟩ }
  have hD : TauCeti.IsHereditary D := TauCeti.isHereditary_def.2 fun a b ha hab hb ↦
    ⟨ha, le_antisymm ((inf_le_inf_right x hab).trans_eq hb.2) (le_inf ha hx)⟩
  let φ : StrongDual ℝ E := f.toContinuousLinearMap
  have hle (y : E) (hy : 0 ≤ y) : φ.posPartOn hD y ≤ f y :=
    φ.posPartOn_apply_le_of_le hD f (fun _ _ _ ↦ le_rfl) hy
  refine ⟨φ.posPartOn hD, hle, le_antisymm ?_ ((φ.posPartOn hD).map_nonneg hx), fun y hy ↦ ?_⟩
  · rw [φ.posPartOn_apply_of_nonneg hD hx]
    refine AddMonoidHom.posPartSupOn_le hx fun y _ hyx hyD ↦ ?_
    rw [← inf_of_le_left hyx, hyD.2, map_zero]
  · have hy₀ : 0 ≤ y := hy.ge.trans inf_le_left
    exact le_antisymm (hle y hy₀) (φ.le_posPartOn_apply hD hy₀ ⟨hy₀, hy⟩)
