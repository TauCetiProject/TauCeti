/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Order.Lattice
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Positive
public import TauCeti.Order.Hereditary
import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
import TauCeti.Algebra.Order.Group.Pointwise.Interval
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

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

/-- `sup {φ y : 0 ≤ y ≤ x, y ∈ I}`. -/
def posPartSupOn (φ : StrongDual ℝ E) (I : AddSubmonoid E) (x : E) : ℝ :=
  sSup ((fun y => φ y) '' {y | 0 ≤ y ∧ y ≤ x ∧ y ∈ I})

section Supremum

variable {φ : StrongDual ℝ E} {I : AddSubmonoid E}

/-- Bound the evaluation at a nonnegative vector by the norm of an upper bound. -/
theorem apply_le_opNorm_mul_norm_of_nonneg_of_le {x y : E} (hy : 0 ≤ y) (hyx : y ≤ x) :
    φ y ≤ ‖φ‖ * ‖x‖ :=
  (le_abs_self _).trans <| (φ.le_opNorm y).trans <|
    mul_le_mul_of_nonneg_left (TauCeti.norm_le_norm_of_le_of_nonneg hyx hy) (norm_nonneg φ)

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
theorem posPartSupOn_le {x : E} (hx : 0 ≤ x) {B : ℝ}
    (h : ∀ y, 0 ≤ y → y ≤ x → y ∈ I → φ y ≤ B) : posPartSupOn φ I x ≤ B :=
  csSup_le ⟨φ 0, 0, ⟨le_rfl, hx, I.zero_mem⟩, rfl⟩ (by
    rintro _ ⟨y, ⟨hy, hyx, hyI⟩, rfl⟩
    exact h y hy hyx hyI)

/-- The supremum is nonnegative because zero is admissible. -/
theorem posPartSupOn_nonneg {x : E} (hx : 0 ≤ x) :
    0 ≤ posPartSupOn φ I x := by
  simpa using le_posPartSupOn (φ := φ) le_rfl hx I.zero_mem

/-- The defining supremum is bounded by the operator norm times the norm of the endpoint. -/
theorem posPartSupOn_le_opNorm_mul_norm {x : E} (hx : 0 ≤ x) :
    posPartSupOn φ I x ≤ ‖φ‖ * ‖x‖ :=
  posPartSupOn_le hx fun _ hy hyx _ => apply_le_opNorm_mul_norm_of_nonneg_of_le hy hyx

/-- The supremum at zero is zero. -/
@[simp]
theorem posPartSupOn_zero : posPartSupOn φ I 0 = 0 := by
  refine le_antisymm (posPartSupOn_le le_rfl fun y hy hy0 _ ↦ ?_)
    (posPartSupOn_nonneg le_rfl)
  rw [le_antisymm hy0 hy, map_zero]

/-- The supremum formula is additive on the positive cone by Riesz decomposition. -/
theorem posPartSupOn_add {x z : E} (hx : 0 ≤ x) (hz : 0 ≤ z) (hI : TauCeti.IsHereditary I) :
    posPartSupOn φ I (x + z) = posPartSupOn φ I x + posPartSupOn φ I z := by
  let A (w : E) := {y | 0 ≤ y ∧ y ≤ w ∧ y ∈ I}
  have hA : A x + A z = A (x + z) := by
    ext y
    rw [Set.mem_add]
    constructor
    · rintro ⟨u, ⟨hu₀, hux, huI⟩, v, ⟨hv₀, hvz, hvI⟩, rfl⟩
      exact ⟨add_nonneg hu₀ hv₀, add_le_add hux hvz, I.add_mem huI hvI⟩
    · rintro ⟨hy, hyxz, hyI⟩
      have hy' : y ∈ Icc (0 : E) x + Icc 0 z := by
        rw [Icc_add_Icc_of_semilatticeSup hx hz, zero_add]
        exact ⟨hy, hyxz⟩
      obtain ⟨u, hu, v, hv, rfl⟩ := Set.mem_add.1 hy'
      exact ⟨u, ⟨hu.1, hu.2, hI.mem_of_le hu.1 (le_add_of_nonneg_right hv.1) hyI⟩,
        v, ⟨hv.1, hv.2, hI.mem_of_le hv.1 (le_add_of_nonneg_left hu.1) hyI⟩, rfl⟩
  have hn {w : E} (hw : 0 ≤ w) : (φ '' A w).Nonempty :=
    ⟨φ 0, 0, ⟨le_rfl, hw, I.zero_mem⟩, rfl⟩
  -- Use the bundled additive map so that `Set.image_add` applies.
  change sSup (φ.toAddMonoidHom '' A (x + z)) = sSup (φ '' A x) + sSup (φ '' A z)
  rw [← hA, Set.image_add]
  exact csSup_add (hn hx) (bddAbove_posPartSupOn x) (hn hz) (bddAbove_posPartSupOn z)

end Supremum

private theorem posPartSupOn_sub_eq (φ : StrongDual ℝ E) {I : AddSubmonoid E}
    (hI : TauCeti.IsHereditary I)
    {x u v : E} (hu : 0 ≤ u) (hv : 0 ≤ v) (hx : x = u - v) :
    posPartSupOn φ I x⁺ - posPartSupOn φ I x⁻ = posPartSupOn φ I u - posPartSupOn φ I v := by
  have he : x⁺ + v = u + x⁻ := by
    rw [← sub_eq_sub_iff_add_eq_add, posPart_sub_negPart, hx]
  have hs := congrArg (posPartSupOn φ I) he
  rw [posPartSupOn_add (posPart_nonneg x) hv hI, posPartSupOn_add hu (negPart_nonneg x) hI] at hs
  linarith

private def posPartAddOn (φ : StrongDual ℝ E) {I : AddSubmonoid E}
    (hI : TauCeti.IsHereditary I) : E →+ ℝ :=
  AddMonoidHom.mk' (fun x ↦ posPartSupOn φ I x⁺ - posPartSupOn φ I x⁻) fun a b ↦ by
    rw [posPartSupOn_sub_eq φ hI (add_nonneg (posPart_nonneg a) (posPart_nonneg b))
      (add_nonneg (negPart_nonneg a) (negPart_nonneg b))
      (by rw [add_sub_add_comm, posPart_sub_negPart, posPart_sub_negPart]),
      posPartSupOn_add (posPart_nonneg a) (posPart_nonneg b) hI,
      posPartSupOn_add (negPart_nonneg a) (negPart_nonneg b) hI]
    ring

private theorem posPartAddOn_apply (φ : StrongDual ℝ E) {I : AddSubmonoid E}
    (hI : TauCeti.IsHereditary I) (x : E) :
    posPartAddOn φ hI x = posPartSupOn φ I x⁺ - posPartSupOn φ I x⁻ := rfl

private theorem posPartAddOn_apply_of_nonneg (φ : StrongDual ℝ E) {I : AddSubmonoid E}
    (hI : TauCeti.IsHereditary I) {x : E} (hx : 0 ≤ x) :
    posPartAddOn φ hI x = posPartSupOn φ I x := by
  rw [posPartAddOn_apply, posPart_of_nonneg hx, negPart_eq_zero.2 hx, posPartSupOn_zero, sub_zero]

private theorem norm_posPartAddOn_le (φ : StrongDual ℝ E) {I : AddSubmonoid E}
    (hI : TauCeti.IsHereditary I)
    (x : E) :
    ‖posPartAddOn φ hI x‖ ≤ ‖φ‖ * ‖x‖ := by
  rw [posPartAddOn_apply, Real.norm_eq_abs]
  have h₁ := posPartSupOn_nonneg (φ := φ) (I := I) (posPart_nonneg x)
  have h₂ := posPartSupOn_nonneg (φ := φ) (I := I) (negPart_nonneg x)
  have h₃ := (posPartSupOn_le_opNorm_mul_norm (φ := φ) (I := I) (posPart_nonneg x)).trans
    (mul_le_mul_of_nonneg_left (TauCeti.norm_posPart_le x) (norm_nonneg φ))
  have h₄ := (posPartSupOn_le_opNorm_mul_norm (φ := φ) (I := I) (negPart_nonneg x)).trans
    (mul_le_mul_of_nonneg_left (TauCeti.norm_negPart_le x) (norm_nonneg φ))
  rw [abs_le]
  constructor <;> linarith

private def posPartContinuousOn (φ : StrongDual ℝ E) {I : AddSubmonoid E}
    (hI : TauCeti.IsHereditary I) :
    StrongDual ℝ E :=
  (posPartAddOn φ hI).toRealLinearMap
    (AddMonoidHomClass.continuous_of_bound _ _ (norm_posPartAddOn_le φ hI))

private theorem posPartContinuousOn_apply (φ : StrongDual ℝ E) {I : AddSubmonoid E}
    (hI : TauCeti.IsHereditary I)
    (x : E) : posPartContinuousOn φ hI x = posPartAddOn φ hI x := rfl

/-- The Riesz–Kantorovich positive part of `φ` relative to `I`. For `I = univ`
this is the positive part of `φ`. -/
def posPartOn (φ : StrongDual ℝ E) {I : AddSubmonoid E}
    (hI : TauCeti.IsHereditary I) : E →P[ℝ] ℝ :=
  PositiveContinuousLinearMap.mk₀ (posPartContinuousOn φ hI) fun x hx ↦ by
    rw [posPartContinuousOn_apply, posPartAddOn_apply_of_nonneg φ hI hx]
    exact posPartSupOn_nonneg hx

/-- Evaluate the positive part on an arbitrary vector using its positive and negative parts. -/
theorem posPartOn_apply (φ : StrongDual ℝ E) {I : AddSubmonoid E}
    (hI : TauCeti.IsHereditary I) (x : E) :
    φ.posPartOn hI x = posPartSupOn φ I x⁺ - posPartSupOn φ I x⁻ := by
  rw [posPartOn, PositiveContinuousLinearMap.mk₀_apply, posPartContinuousOn_apply,
    posPartAddOn_apply]

/-- On the positive cone, the positive part is the supremum in the defining formula. -/
theorem posPartOn_apply_of_nonneg (φ : StrongDual ℝ E) {I : AddSubmonoid E}
    (hI : TauCeti.IsHereditary I) {x : E}
    (hx : 0 ≤ x) : φ.posPartOn hI x = posPartSupOn φ I x := by
  rw [posPartOn, PositiveContinuousLinearMap.mk₀_apply, posPartContinuousOn_apply]
  exact posPartAddOn_apply_of_nonneg φ hI hx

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
  exact posPartSupOn_le hx fun y hy hyx hyI => (hg y hy hyI).trans (g.monotone hyx)

/-- Taking a positive part relative to a hereditary submonoid is norm contractive. -/
theorem norm_posPartOn_le (φ : StrongDual ℝ E) {I : AddSubmonoid E}
    (hI : TauCeti.IsHereditary I) : ‖(φ.posPartOn hI).toContinuousLinearMap‖ ≤ ‖φ‖ := by
  rw [posPartOn, PositiveContinuousLinearMap.toContinuousLinearMap_mk₀]
  exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg φ) fun x => by
    rw [posPartContinuousOn_apply]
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

private theorem posPart_sub_negPart_apply_of_nonneg (φ : StrongDual ℝ E) (x : E) (hx : 0 ≤ x) :
    φ.posPart x - φ.negPart x = φ x := by
  rw [negPart, posPart_apply_of_nonneg φ hx, posPart_apply_of_nonneg (-φ) hx]
  apply le_antisymm
  · rw [sub_le_iff_le_add, add_comm]
    refine posPartSupOn_le hx fun y hy hyx _ => ?_
    have h := le_posPartSupOn (φ := -φ) (sub_nonneg.2 hyx) (sub_le_self _ hy)
      (AddSubmonoid.mem_top (x - y))
    rw [neg_apply, map_sub] at h
    linarith
  · rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le]
    refine posPartSupOn_le hx fun y hy hyx _ => ?_
    have h := le_posPartSupOn (φ := φ) (sub_nonneg.2 hyx) (sub_le_self _ hy)
      (AddSubmonoid.mem_top (x - y))
    rw [neg_apply]
    rw [map_sub] at h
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
