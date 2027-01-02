/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.PosPart
public import TauCeti.Order.Hereditary
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
import Mathlib.Data.Set.Lattice.Image
import TauCeti.Algebra.Order.Group.Pointwise.Interval

/-!
# Positive parts of order-bounded additive functionals

For a real-valued additive map bounded above on each interval `Icc 0 x`, the interval supremum
over a hereditary additive submonoid is additive on the positive cone by Riesz decomposition.
The additive extension gives the common construction used for the Banach lattice dual and
signed Riesz–Markov–Kakutani representation. The extension step itself applies to every map into
an additive commutative group that is additive on the positive cone.

## Main declarations

* `AddMonoidHom.ofMapAddNonneg`: a map `f` that is additive on the positive cone of a lattice
  ordered group extends to the additive map `x ↦ f x⁺ - f x⁻`.
* `AddMonoidHom.posPartSupOn`: the supremum of evaluations on `I ∩ Icc 0 x`.
* `AddMonoidHom.posPartSupOn_add`: additivity on nonnegative vectors.
* `AddMonoidHom.posPartAddOn`: the additive extension to the whole lattice.

## References

* P. van den Bosch, *GrothendieckMarcinkiewicz*, `GM.idealFun` (Apache-2.0).
  <https://github.com/pascalvdbosch/GrothendieckMarcinkiewicz/blob/d21e468561467f1c8944006c718fea52ce016e4b/GrothendieckMarcinkiewicz/Lattice/Theorem27.lean>
* P. Meyer-Nieberg, *Banach Lattices*, §1.4.
-/

public noncomputable section

open Set
open scoped Pointwise

namespace AddMonoidHom

variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]

section OfMapAddNonneg

variable {F : Type*} [AddCommGroup F]

private theorem map_posPart_sub_map_negPart_eq {f : E → F}
    (hf : ∀ x y, 0 ≤ x → 0 ≤ y → f (x + y) = f x + f y) {x u v : E} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hx : x = u - v) : f x⁺ - f x⁻ = f u - f v := by
  rw [sub_eq_sub_iff_add_eq_add, ← hf _ _ (posPart_nonneg x) hv, ← hf _ _ hu (negPart_nonneg x),
    sub_eq_sub_iff_add_eq_add.1 ((posPart_sub_negPart x).trans hx)]

/-- A map `f` that is additive on the positive cone extends to the additive map
`x ↦ f x⁺ - f x⁻` on the whole group. -/
def ofMapAddNonneg (f : E → F) (hf : ∀ x y, 0 ≤ x → 0 ≤ y → f (x + y) = f x + f y) : E →+ F :=
  .mk' (fun x ↦ f x⁺ - f x⁻) fun a b ↦ by
    rw [map_posPart_sub_map_negPart_eq hf (add_nonneg (posPart_nonneg a) (posPart_nonneg b))
      (add_nonneg (negPart_nonneg a) (negPart_nonneg b))
      (by rw [add_sub_add_comm, posPart_sub_negPart, posPart_sub_negPart]),
      hf _ _ (posPart_nonneg a) (posPart_nonneg b), hf _ _ (negPart_nonneg a) (negPart_nonneg b),
      add_sub_add_comm]

/-- The extension is the difference of the values of `f` at the positive and negative parts. -/
@[simp]
theorem ofMapAddNonneg_apply (f : E → F) (hf : ∀ x y, 0 ≤ x → 0 ≤ y → f (x + y) = f x + f y)
    (x : E) : ofMapAddNonneg f hf x = f x⁺ - f x⁻ := by rfl

/-- The extension agrees with `f` on nonnegative elements. -/
theorem ofMapAddNonneg_apply_of_nonneg (f : E → F)
    (hf : ∀ x y, 0 ≤ x → 0 ≤ y → f (x + y) = f x + f y) {x : E} (hx : 0 ≤ x) :
    ofMapAddNonneg f hf x = f x := by
  have h0 : f 0 = 0 := by simpa using hf 0 0 le_rfl le_rfl
  rw [ofMapAddNonneg_apply, posPart_of_nonneg hx, negPart_eq_zero.2 hx, h0, sub_zero]

end OfMapAddNonneg

/-- `sup {φ y : 0 ≤ y ≤ x, y ∈ I}`. -/
def posPartSupOn (φ : E →+ ℝ) (I : AddSubmonoid E) (x : E) : ℝ :=
  sSup (φ '' {y | 0 ≤ y ∧ y ≤ x ∧ y ∈ I})

omit [IsOrderedAddMonoid E] in
/-- On the full submonoid, the positive-part supremum ranges over the interval `Icc 0 x`. -/
theorem posPartSupOn_top_eq_sSup_image_Icc (φ : E →+ ℝ) (x : E) :
    posPartSupOn φ ⊤ x = sSup (φ '' Icc 0 x) := by
  simp only [posPartSupOn, AddSubmonoid.mem_top, and_true, Set.Icc]

section Supremum

variable {φ : E →+ ℝ} {I : AddSubmonoid E}

variable (hφ : ∀ x : E, BddAbove (φ '' Icc 0 x))
include hφ

omit [IsOrderedAddMonoid E] in
private theorem bddAbove_posPartSupOn (x : E) :
    BddAbove (φ '' {y | 0 ≤ y ∧ y ≤ x ∧ y ∈ I}) :=
  (hφ x).mono (by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨y, ⟨hy.1, hy.2.1⟩, rfl⟩)

omit [IsOrderedAddMonoid E] in
/-- Each admissible vector gives a lower bound for the defining supremum. -/
theorem le_posPartSupOn {x y : E} (hy : 0 ≤ y) (hyx : y ≤ x) (hyI : y ∈ I) :
    φ y ≤ posPartSupOn φ I x :=
  le_csSup (bddAbove_posPartSupOn hφ x) ⟨y, ⟨hy, hyx, hyI⟩, rfl⟩

omit hφ [IsOrderedAddMonoid E] in
/-- A uniform upper bound for admissible evaluations bounds the defining supremum. -/
theorem posPartSupOn_le {x : E} (hx : 0 ≤ x) {B : ℝ}
    (h : ∀ y, 0 ≤ y → y ≤ x → y ∈ I → φ y ≤ B) : posPartSupOn φ I x ≤ B :=
  csSup_le ⟨φ 0, 0, ⟨le_rfl, hx, I.zero_mem⟩, rfl⟩ (by
    rintro _ ⟨y, ⟨hy, hyx, hyI⟩, rfl⟩
    exact h y hy hyx hyI)

omit [IsOrderedAddMonoid E] in
/-- The supremum is nonnegative because zero is admissible. -/
theorem posPartSupOn_nonneg {x : E} (hx : 0 ≤ x) :
    0 ≤ posPartSupOn φ I x := by
  simpa using le_posPartSupOn (φ := φ) hφ le_rfl hx I.zero_mem

omit [IsOrderedAddMonoid E] in
/-- The supremum at zero is zero. -/
@[simp]
theorem posPartSupOn_zero : posPartSupOn φ I 0 = 0 := by
  refine le_antisymm (posPartSupOn_le le_rfl fun y hy hy0 _ ↦ ?_)
    (posPartSupOn_nonneg hφ le_rfl)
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
  -- The set A collects the admissible vectors in each defining supremum.
  change sSup (φ '' A (x + z)) = sSup (φ '' A x) + sSup (φ '' A z)
  rw [← hA, Set.image_add]
  exact csSup_add (hn hx) (bddAbove_posPartSupOn hφ x) (hn hz) (bddAbove_posPartSupOn hφ z)

end Supremum

/-- The extension of the admissible supremum to an additive functional on the whole group. -/
def posPartAddOn (φ : E →+ ℝ) (hφ : ∀ x : E, BddAbove (φ '' Icc 0 x)) {I : AddSubmonoid E}
    (hI : TauCeti.IsHereditary I) : E →+ ℝ :=
  ofMapAddNonneg (posPartSupOn φ I) fun _ _ hx hz ↦ posPartSupOn_add hφ hx hz hI

/-- Evaluate the extension by taking the difference of the two admissible suprema. -/
theorem posPartAddOn_apply (φ : E →+ ℝ) (hφ : ∀ x : E, BddAbove (φ '' Icc 0 x)) {I : AddSubmonoid E}
    (hI : TauCeti.IsHereditary I) (x : E) :
    posPartAddOn φ hφ hI x = posPartSupOn φ I x⁺ - posPartSupOn φ I x⁻ := by rfl

/-- On nonnegative elements the additive extension equals the admissible supremum. -/
theorem posPartAddOn_apply_of_nonneg (φ : E →+ ℝ)
    (hφ : ∀ x : E, BddAbove (φ '' Icc 0 x)) {I : AddSubmonoid E}
    (hI : TauCeti.IsHereditary I) {x : E} (hx : 0 ≤ x) :
    posPartAddOn φ hφ hI x = posPartSupOn φ I x := by
  rw [posPartAddOn, ofMapAddNonneg_apply_of_nonneg _ _ hx]

end AddMonoidHom
