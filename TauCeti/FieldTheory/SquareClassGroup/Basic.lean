/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Even
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.RingTheory.Finiteness.Cardinality
import TauCeti.Data.ZMod.Two

/-!
# The square-class group `Kˣ ⧸ (Kˣ)²`

For a field `K`, the **square-class group** is the quotient of `Kˣ` by its squares. Every element
has order dividing `2`, so the quotient is an `𝔽₂ = ZMod 2`-vector space (Mathlib's
`QuotientAddGroup.zmodModule`, written additively on `Additive Kˣ`).

A `ZMod 2`-linear combination of the classes of a finite family of units is, up to the `{0, 1}`
coefficients, exactly a subset product, and it vanishes precisely when that subset product is a
square. So linear independence of the classes is the **Finset form** of square-class independence
(no nonempty subset product is a square), one subset at a time.

## Main definitions and results

* `TauCeti.SquareClassGroup`: the square-class group `Kˣ ⧸ (Kˣ)²`, an `𝔽₂`-vector space.
* `TauCeti.squareClass`: the additive class of a unit, with `squareClass_eq_zero_iff`
  characterising the trivial class as the squares, and `squareClass_mul`, `squareClass_prod`,
  `squareClass_pow`, `squareClass_zpow` computing it on products and powers, and
  `squareClass_sq_mul` saying that a square factor does not change it.
* The multiplicative quotient map `TauCeti.squareClassHom` is developed in
  `TauCeti.FieldTheory.SquareClassGroup.Multiplicative`.
* `TauCeti.squareClass_eq_iff_isSquare_mul`: equality of square classes read as a square product.
* `TauCeti.isSquare_div_iff_squareClass_eq`: a quotient `x / y` is a square iff `x` and `y` have
  the same square class.
* `TauCeti.SquareClassGroup.two_nsmul_eq_zero`: the square-class group is killed by two.
* `TauCeti.linearIndependent_squareClass_iff`: the classes of `d : ι → Kˣ` are `ZMod 2`-linearly
  independent iff no nonempty subset product is a square.
* `TauCeti.squareClass_mem_span_image_iff`: the class of `u` lies in the span of the classes of the
  `d j` with `j ∈ s` iff `u` times a finite subset product of those `d j` is a square.
* `TauCeti.exists_linearIndependent_squareClass`: a field with infinitely many square classes has
  `r` independent square classes for every `r`.
-/

public section

namespace TauCeti

variable {K : Type*} [Field K]

/-- **The square-class group** `Kˣ ⧸ (Kˣ)²`, written additively on `Additive Kˣ`. -/
abbrev SquareClassGroup (K : Type*) [Field K] : Type _ :=
  Additive Kˣ ⧸ (Subgroup.square Kˣ).toAddSubgroup

/-- The square-class group is a `ZMod 2`-module: every element has order dividing two, since the
double of any unit class is the class of a square. -/
instance : Module (ZMod 2) (SquareClassGroup K) :=
  QuotientAddGroup.zmodModule fun x => by
    rw [Additive.mem_toAddSubgroup, Subgroup.mem_square, toMul_nsmul]
    exact ⟨Additive.toMul x, pow_two _⟩

/-- The square class of a unit. -/
def squareClass (u : Kˣ) : SquareClassGroup K :=
  QuotientAddGroup.mk (Additive.ofMul u)

/-- The square class of a unit is its image under the additive quotient map. -/
theorem squareClass_def (u : Kˣ) :
    squareClass u = QuotientAddGroup.mk (Additive.ofMul u) :=
  (rfl)

/-- The unit underlying a quotient representative has the original square class. -/
@[simp]
theorem squareClass_toMul_out (x : SquareClassGroup K) :
    squareClass (Additive.toMul (Quotient.out x)) = x := by
  rw [squareClass_def, ofMul_toMul]
  exact Quotient.out_eq x

/-- A unit has trivial square class iff it is a square. -/
@[simp] theorem squareClass_eq_zero_iff (u : Kˣ) : squareClass u = 0 ↔ IsSquare u := by
  rw [squareClass, QuotientAddGroup.eq_zero_iff, Additive.mem_toAddSubgroup, Subgroup.mem_square]
  simp

/-- The unit `1` has trivial square class. -/
@[simp]
theorem squareClass_one : squareClass (1 : Kˣ) = 0 := by
  rw [squareClass_def, ofMul_one, QuotientAddGroup.mk_zero]

/-- The square class of a product of two units is the sum of their square classes. -/
@[simp]
theorem squareClass_mul (u v : Kˣ) : squareClass (u * v) = squareClass u + squareClass v := by
  simp only [squareClass_def, ofMul_mul, QuotientAddGroup.mk_add]

/-- The square class of a product is the sum of the square classes. -/
theorem squareClass_prod {ι : Type*} (S : Finset ι) (d : ι → Kˣ) :
    squareClass (∏ i ∈ S, d i) = ∑ i ∈ S, squareClass (d i) := by
  simp only [squareClass, ofMul_prod]
  rw [← QuotientAddGroup.mk'_apply, map_sum]
  simp only [QuotientAddGroup.mk'_apply]

/-- **Two units have the same square class exactly when their product is a square.** This is the
quotient-free reading of equality in the square-class group. -/
theorem squareClass_eq_iff_isSquare_mul (u v : Kˣ) :
    squareClass u = squareClass v ↔ IsSquare (u * v) := by
  rw [← squareClass_eq_zero_iff, squareClass_mul, add_eq_zero_iff_eq_neg,
    ← neg_one_smul (ZMod 2) (squareClass v), show (-1 : ZMod 2) = 1 by decide, one_smul]

/-- The square class of an integer power is the corresponding multiple of the square class. -/
@[simp]
theorem squareClass_zpow (u : Kˣ) (n : ℤ) : squareClass (u ^ n) = n • squareClass u := by
  simp only [squareClass_def, ofMul_zpow, QuotientAddGroup.mk_zsmul]

/-- The square class of a power is the corresponding multiple of the square class. -/
@[simp]
theorem squareClass_pow (u : Kˣ) (n : ℕ) : squareClass (u ^ n) = n • squareClass u := by
  simpa using squareClass_zpow (u := u) (n := (n : ℤ))

/-- Multiplying a unit by a square does not change its square class. -/
theorem squareClass_sq_mul (w u : Kˣ) : squareClass (w ^ 2 * u) = squareClass u :=
  (squareClass_eq_iff_isSquare_mul _ _).mpr ⟨w * u, by rw [sq]; ac_rfl⟩

/-- **A quotient is a square exactly when numerator and denominator have the same square class.**
This is equality in the square-class group read on elements of `K` rather than on units. -/
theorem isSquare_div_iff_squareClass_eq {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    IsSquare (x / y) ↔ squareClass (Units.mk0 x hx) = squareClass (Units.mk0 y hy) := by
  have h : Units.mk0 x hx * Units.mk0 y hy = Units.mk0 y hy ^ 2 * Units.mk0 (x / y) (by simp [*]) :=
    Units.ext <| by simp [sq, mul_assoc, mul_div_cancel₀ x hy, mul_comm x]
  rw [squareClass_eq_iff_isSquare_mul, ← squareClass_eq_zero_iff, h, squareClass_sq_mul,
    squareClass_eq_zero_iff, ← Units.isSquare_coe_iff, Units.val_mk0]

/-- A `ZMod 2`-linear combination of square classes is the class of the corresponding subset
product (the subset where the coefficient is `1`). -/
private theorem sum_smul_squareClass {ι : Type*} (S : Finset ι)
    (d : ι → Kˣ) (g : ι → ZMod 2) :
    ∑ i ∈ S, g i • squareClass (d i) = squareClass (∏ i ∈ S with g i = 1, d i) := by
  rw [squareClass_prod, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases ZMod.eq_zero_or_eq_one (g i) with h | h
  · rw [h, zero_smul]; exact (ite_eq_right (by decide)).symm
  · rw [h, one_smul]; exact (ite_eq_left rfl).symm

/-- **Square-class independence is `ZMod 2`-linear independence.** For any family of units
`d : ι → Kˣ`, the square classes `squareClass (d i)` are `ZMod 2`-linearly independent in the
square-class group iff no nonempty subset product `∏_{i ∈ S} d i` is a square. The right-hand side
is the Finset form of square-class independence that the multiquadratic degree theorem consumes. -/
theorem linearIndependent_squareClass_iff {ι : Type*} (d : ι → Kˣ) :
    LinearIndependent (ZMod 2) (fun i => squareClass (d i)) ↔
      ∀ S : Finset ι, S.Nonempty → ¬ IsSquare (∏ i ∈ S, d i) := by
  classical
  rw [linearIndependent_iff']
  contrapose
  push Not
  constructor
  · -- A linear dependence singles out a nonempty square subset product.
    intro ⟨T, g, _, i, hi, hgi⟩
    set S : Finset _ := T.filter (fun i ↦ g i = 1) with hS
    use S
    constructor
    · use i
      rw [hS, Finset.mem_filter]
      exact ⟨hi, (ZMod.eq_zero_or_eq_one (g i)).resolve_left hgi⟩
    · rwa [← squareClass_eq_zero_iff, ← sum_smul_squareClass]
  · -- A nonempty square subset product would give a nontrivial linear dependence.
    intro ⟨S, ⟨_, _⟩, _⟩
    let g i : ZMod 2 := if i ∈ S then 1 else 0
    use S, g
    constructor
    · have hS : S.filter (fun i ↦ g i = 1) = S := by
        ext i
        rw [Finset.mem_filter]
        simp [g]
      rwa [sum_smul_squareClass, hS, squareClass_eq_zero_iff]
    · grind only

/-- **Membership in a span of square classes.** The class of `u` lies in the `ZMod 2`-span of the
classes of the `d j` with `j ∈ s` exactly when `u` times a finite subset product of those `d j` is a
square. -/
theorem squareClass_mem_span_image_iff {ι : Type*} {d : ι → Kˣ} {s : Set ι} {u : Kˣ} :
    squareClass u ∈ Submodule.span (ZMod 2) ((fun j ↦ squareClass (d j)) '' s) ↔
      ∃ T : Finset ι, ↑T ⊆ s ∧ IsSquare (u * ∏ j ∈ T, d j) := by
  classical
  constructor
  · intro h
    obtain ⟨c, hc, hsum⟩ := (Finsupp.mem_span_image_iff_linearCombination (ZMod 2)).1 h
    refine ⟨c.support.filter (c · = 1), fun j hj ↦ (Finsupp.mem_supported _ c).1 hc
      (Finset.mem_filter.1 hj).1, ?_⟩
    rw [← squareClass_eq_iff_isSquare_mul, ← sum_smul_squareClass, ← hsum,
      Finsupp.linearCombination_apply, Finsupp.sum]
  · rintro ⟨T, hT, hsq⟩
    rw [(squareClass_eq_iff_isSquare_mul _ _).2 hsq, squareClass_prod]
    exact Submodule.sum_mem _ fun j hj ↦ Submodule.subset_span ⟨j, hT hj, rfl⟩

/-- **Infinitely many square classes give independent families of every size.** If the
square-class group of `K` is infinite, then for every `r` there are units `a₀, …, a_{r-1}` whose
square classes are `ZMod 2`-linearly independent: an infinite `𝔽₂`-vector space has infinite
dimension. -/
theorem exists_linearIndependent_squareClass [Infinite (SquareClassGroup K)] (r : ℕ) :
    ∃ a : Fin r → Kˣ, LinearIndependent (ZMod 2) fun i ↦ squareClass (a i) := by
  have hrank : Cardinal.aleph0 ≤ Module.rank (ZMod 2) (SquareClassGroup K) := by
    by_contra h
    have := Module.rank_lt_aleph0_iff.mp (not_le.mp h)
    have := Module.finite_of_finite (ZMod 2) (M := SquareClassGroup K)
    exact not_finite (SquareClassGroup K)
  obtain ⟨v, hv⟩ := Module.le_rank_iff.mp ((Cardinal.natCast_lt_aleph0 (n := r)).le.trans hrank)
  exact ⟨fun i ↦ Additive.toMul (Quotient.out (v i)), by simpa using hv⟩

end TauCeti
