/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Algebra.Order.Hom.Monoid
public import Mathlib.Geometry.Convex.Cone.Pointed
public import TauCeti.Combinatorics.Hive.Lattice
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Int.Order.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Hives, gauge symmetries, and dihedral actions

A normalized **hive** of size `n` with values in a preordered additive commutative monoid `R` is a
function `h : Hive.Vertex n → R` vanishing at `A = (n, 0, 0)` such that on every unit rhombus
`(a, b, c, d)` in perimeter order with obtuse corners `a, c`, `h b + h d ≤ h a + h c`.
For ordered abelian group values, equivalently every unit-rhombus slack
`h a + h c - (h b + h d)` is nonnegative, and every mixed second forward difference
`(h(p + v + w) - h(p + w)) - (h(p + v) - h(p))` along unit lattice steps
`v, w` of inner product `1` is nonpositive. Restricting to unit steps is essential: on `Δ₇` the
hive `h(x, y, z) = 49 - x²` has unit slacks `0` and `2`, yet its mixed second difference at
`(3, 4, 0)` along `(2, -3, 1)` and `(-3, -1, 4)` is `+12`.

Adding a barycentric-affine function `c₀ + x • α + y • β + z • γ` preserves every rhombus slack,
and subtracting the value at `A` normalizes any rhombus-concave function (`Hive.ofRhombusConcave`).
Normalized hives form an `AddCommMonoid` (`IntegerHive n`) and, over an ordered semiring, a pointed
cone (`Hive.pointedCone`). Clockwise rotation (`Hive.rotate`) and reflection (`Hive.reflect`)
generate a dihedral action on normalized hives. For the clockwise boundary operator and
dominant-weight boundary triples, see `TauCeti.Combinatorics.Hive.Boundary`.

## Main definitions

* `TauCeti.Hive n R`, `TauCeti.IntegerHive n`, `TauCeti.RealHive n`: normalized hives.
* `TauCeti.Hive.rhombusSlack`, `TauCeti.Hive.IsRhombusConcave`, `TauCeti.Hive.ofRhombusConcave`:
  unit-rhombus slacks, unnormalized concavity, and corner normalization.
* `TauCeti.Hive.barycentricLinear`, `TauCeti.Hive.affine`, `TauCeti.Hive.subtriangle`,
  `TauCeti.Hive.pointedCone`: affine gauge maps, affine hives, subtriangles, and the hive cone.
* `TauCeti.Hive.rotate`, `TauCeti.Hive.reflect`: dihedral symmetries of normalized hives.
* `TauCeti.Hive.counterexampleSeven`, `TauCeti.Hive.exampleTwo`, `TauCeti.Hive.detTwo`: explicit
  rank-`7` and rank-`2` hives.

## Main results

* `TauCeti.Hive.isRhombusConcave_iff_ofChart`, `TauCeti.Hive.rhombusSlack_add_barycentricLinear`,
  `TauCeti.Hive.ofRhombusConcave_eq_iff`.
* `TauCeti.Hive.IsRhombusConcave.mixedDiff_nonpos_of_isUnitStep`,
  `TauCeti.Hive.counterexampleSeven_nonunit_mixedDiff_pos`.
* `TauCeti.Hive.rotate_rotate_apply`, `TauCeti.Hive.rotate_rotate_rotate`,
  `TauCeti.Hive.reflect_rotate`.

## References

* A. Knutson and T. Tao, *The honeycomb model of $\mathrm{GL}_n(\mathbb{C})$ tensor products I:
  proof of the saturation conjecture*, J. Amer. Math. Soc. **12** (1999), 1055–1090, §2 and
  Appendix 2, Proposition 4.
* A. Knutson, T. Tao, and C. Woodward, *A positive proof of the Littlewood–Richardson rule using
  the octahedron recurrence*, Electron. J. Combin. **11** (2004), R61, §2.
-/

public section

open scoped BigOperators

namespace TauCeti

namespace Hive

/-- A lattice function is **rhombus-concave** (an unnormalized hive) if on every unit rhombus the
sum at the obtuse corners is at least the sum at the acute corners. -/
def IsRhombusConcave {n : ℕ} {R : Type*} [Add R] [LE R] (f : Vertex n → R) : Prop :=
  ∀ ⦃a b c d : Vertex n⦄, IsRhombus a b c d → f b + f d ≤ f a + f c

theorem isRhombusConcave_def {n : ℕ} {R : Type*} [Add R] [LE R] (f : Vertex n → R) :
    IsRhombusConcave f ↔ ∀ ⦃a b c d : Vertex n⦄, IsRhombus a b c d → f b + f d ≤ f a + f c :=
  Iff.rfl

instance {n : ℕ} {R : Type*} [Add R] [LE R] [DecidableLE R] (f : Vertex n → R) :
    Decidable (IsRhombusConcave f) :=
  decidable_of_iff _ (isRhombusConcave_def f).symm

section Concavity

variable {n : ℕ} {R : Type*}

/-- Evaluate rhombus concavity on a unit rhombus. -/
theorem IsRhombusConcave.le [Add R] [LE R] {f : Vertex n → R}
    (hf : IsRhombusConcave f) {a b c d : Vertex n} (hr : IsRhombus a b c d) :
    f b + f d ≤ f a + f c := hf hr

/-- **Product-chart characterization of rhombus concavity**: a lattice function `f : Vertex n → R`
is rhombus-concave if and only if it satisfies the three product-chart unit-rhombus families
(`isRhombus_ofChart_diag_y`, `isRhombus_ofChart_diag_z`, and `isRhombus_ofChart_diag_x`). -/
theorem isRhombusConcave_iff_ofChart [AddCommMagma R] [LE R] (f : Vertex n → R) :
    IsRhombusConcave f ↔
      (∀ i j (hij : i < j) (hj : j < n),
        f (Vertex.ofChart n (i + 1) j hij hj.le) +
          f (Vertex.ofChart n i (j + 1) (by omega) hj) ≤
          f (Vertex.ofChart n i j hij.le hj.le) +
            f (Vertex.ofChart n (i + 1) (j + 1) (Nat.succ_le_succ hij.le) hj)) ∧
      (∀ i j (hij : i < j) (hj : j < n),
        f (Vertex.ofChart n i j hij.le hj.le) +
          f (Vertex.ofChart n (i + 2) (j + 1) (Nat.succ_le_succ hij) hj) ≤
          f (Vertex.ofChart n (i + 1) j hij hj.le) +
            f (Vertex.ofChart n (i + 1) (j + 1) (Nat.succ_le_succ hij.le) hj)) ∧
      (∀ i j (hij : i ≤ j) (hj : j + 2 ≤ n),
        f (Vertex.ofChart n i j hij (by omega)) +
          f (Vertex.ofChart n (i + 1) (j + 2) (by omega) hj) ≤
          f (Vertex.ofChart n i (j + 1) (by omega) (by omega)) +
            f (Vertex.ofChart n (i + 1) (j + 1) (Nat.succ_le_succ hij) (by omega))) :=
  ⟨fun hf => ⟨fun i j hij hj => hf (isRhombus_ofChart_diag_y hij hj),
    fun i j hij hj => hf (isRhombus_ofChart_diag_z hij hj),
    fun i j hij hj => hf (isRhombus_ofChart_diag_x hij hj)⟩,
   fun ⟨hy, hz, hx⟩ _ _ _ _ hr => hr.elim_ofChart
    (P := fun a b c d => f b + f d ≤ f a + f c)
    (fun {_ _ c _} h => by rwa [add_comm (f c)])
    (fun {_ _ _ d} h => by rwa [add_comm (f d)]) hy hz hx⟩

/-- Clockwise rotation preserves rhombus concavity. -/
theorem IsRhombusConcave.rotate [Add R] [LE R] {f : Vertex n → R}
    (hf : IsRhombusConcave f) : IsRhombusConcave (fun p => f p.rotate) :=
  fun _ _ _ _ hr => hf hr.rotate

/-- Reflection preserves rhombus concavity. -/
theorem IsRhombusConcave.reflect [Add R] [LE R] {f : Vertex n → R}
    (hf : IsRhombusConcave f) : IsRhombusConcave (fun p => f p.reflect) :=
  fun _ _ _ _ hr => hf hr.reflect

@[simp] theorem isRhombusConcave_rotate_iff [Add R] [LE R] (f : Vertex n → R) :
    IsRhombusConcave (fun p => f p.rotate) ↔ IsRhombusConcave f := by
  refine ⟨fun hf => ?_, IsRhombusConcave.rotate⟩
  simpa only [Vertex.rotate_rotate_rotate] using hf.rotate.rotate

@[simp] theorem isRhombusConcave_reflect_iff [Add R] [LE R] (f : Vertex n → R) :
    IsRhombusConcave (fun p => f p.reflect) ↔ IsRhombusConcave f := by
  refine ⟨fun hf => ?_, IsRhombusConcave.reflect⟩
  simpa only [Vertex.reflect_reflect] using hf.reflect

/-- Restriction to a translated subtriangle preserves rhombus concavity. -/
theorem IsRhombusConcave.subtriangle [Add R] [LE R] {m : ℕ} {f : Vertex (m + n) → R}
    (hf : IsRhombusConcave f) (p : Vertex m) : IsRhombusConcave (fun q => f (p.add q)) :=
  fun _ _ _ _ hr => hf (hr.add p)

@[simp] theorem isRhombusConcave_const [Add R] [Preorder R] (c : R) :
    IsRhombusConcave (fun _ : Vertex n => c) := fun _ _ _ _ _ => le_rfl

@[simp] theorem isRhombusConcave_zero [Add R] [Zero R] [Preorder R] :
    IsRhombusConcave (0 : Vertex n → R) := isRhombusConcave_const 0

/-- Pointwise addition preserves rhombus concavity. -/
theorem IsRhombusConcave.add [AddCommMonoid R] [Preorder R] [IsOrderedAddMonoid R]
    {f g : Vertex n → R} (hf : IsRhombusConcave f) (hg : IsRhombusConcave g) :
    IsRhombusConcave (f + g) := by
  intro a b c d hr
  simpa only [Pi.add_apply, add_add_add_comm] using add_le_add (hf hr) (hg hr)

/-- Natural scaling preserves rhombus concavity. -/
theorem IsRhombusConcave.nsmul [AddCommMonoid R] [Preorder R] [IsOrderedAddMonoid R]
    {f : Vertex n → R} (hf : IsRhombusConcave f) (k : ℕ) : IsRhombusConcave (k • f) := by
  intro a b c d hr
  simpa only [Pi.smul_apply, smul_add] using nsmul_le_nsmul_right (hf.le hr) k

/-- Adding a constant does not affect rhombus concavity, even for monoid values. -/
@[simp] theorem isRhombusConcave_add_const_iff [AddCommMonoid R] [Preorder R]
    [IsOrderedCancelAddMonoid R] (f : Vertex n → R) (c : R) :
    IsRhombusConcave (fun p => f p + c) ↔ IsRhombusConcave f := by
  constructor <;> intro hf a b c' d hr
  · have hi : (f b + f d) + (c + c) ≤ (f a + f c') + (c + c) := by
      convert hf hr using 1 <;> dsimp only <;> abel
    exact (add_le_add_iff_right _).mp hi
  · convert add_le_add_right (hf hr) (c + c) using 1 <;> dsimp only <;> abel

@[simp] theorem isRhombusConcave_const_add_iff [AddCommMonoid R] [Preorder R]
    [IsOrderedCancelAddMonoid R] (c : R) (f : Vertex n → R) :
    IsRhombusConcave (fun p => c + f p) ↔ IsRhombusConcave f := by
  simpa only [add_comm] using isRhombusConcave_add_const_iff f c

@[simp] theorem isRhombusConcave_sub_const_iff [AddCommGroup R] [Preorder R]
    [IsOrderedAddMonoid R] (f : Vertex n → R) (c : R) :
    IsRhombusConcave (fun p => f p - c) ↔ IsRhombusConcave f := by
  simpa only [sub_eq_add_neg] using isRhombusConcave_add_const_iff f (-c)

/-- Nonnegative distributive scaling preserves rhombus concavity. -/
theorem IsRhombusConcave.smul_of_nonneg {S : Type*} [Zero S] [Preorder S]
    [AddZeroClass R] [Preorder R] [DistribSMul S R] [PosSMulMono S R]
    {c : S} (hc : 0 ≤ c) {f : Vertex n → R} (hf : IsRhombusConcave f) :
    IsRhombusConcave (c • f) := by
  intro a b c' d hr
  simpa only [Pi.smul_apply, smul_add] using smul_le_smul_of_nonneg_left (hf.le hr) hc

/-- Order-preserving additive maps preserve rhombus concavity. -/
theorem IsRhombusConcave.map [Add R] [Preorder R]
    {S F : Type*} [FunLike F R S] [Add S] [Preorder S]
    [AddHomClass F R S] [OrderHomClass F R S] (φ : F)
    {f : Vertex n → R} (hf : IsRhombusConcave f) : IsRhombusConcave (fun p => φ (f p)) := by
  intro a b c d hr
  simpa only [map_add] using OrderHomClass.mono φ (hf.le hr)

end Concavity

end Hive

/-- A normalized **hive** of size `n` with values in a preordered additive commutative monoid `R`:
a function on the triangular lattice `Hive.Vertex n` vanishing at `A = (n, 0, 0)` such that on
every unit rhombus `(a, b, c, d)` in
perimeter order with obtuse corners `a, c`, `value b + value d ≤ value a + value c`. -/
structure Hive (n : ℕ) (R : Type*) [AddCommMonoid R] [Preorder R] where
  /-- The value assigned to each vertex of the triangular lattice. -/
  value : Hive.Vertex n → R
  /-- Hives are normalized to vanish at the top corner `A = (n, 0, 0)`. -/
  value_cornerA' : value (Hive.Vertex.cornerA n) = 0
  /-- Every unit rhombus satisfies the obtuse-corner concavity inequality. -/
  le_of_isRhombus' : ∀ {a b c d : Hive.Vertex n}, Hive.IsRhombus a b c d →
    value b + value d ≤ value a + value c

/-- Normalized integer-valued hives of size `n`, counted by Littlewood–Richardson multiplicities. -/
abbrev IntegerHive (n : ℕ) : Type := Hive n ℤ

/-- Normalized real-valued hives of size `n`, the points of the real hive cone. -/
abbrev RealHive (n : ℕ) : Type := Hive n ℝ

namespace Hive

section Basic

variable {n : ℕ} {R : Type*} [AddCommMonoid R] [Preorder R]

instance instFunLike : FunLike (Hive n R) (Vertex n) R where
  coe := Hive.value
  coe_injective h₁ h₂ heq := by cases h₁; cases h₂; congr

@[simp] theorem value_eq_coe (h : Hive n R) : h.value = ⇑h := (rfl)

@[ext] theorem ext {h₁ h₂ : Hive n R} (H : ∀ p, h₁ p = h₂ p) : h₁ = h₂ := DFunLike.ext h₁ h₂ H

instance [DecidableEq R] : DecidableEq (Hive n R) := fun h₁ h₂ =>
  decidable_of_iff (∀ p, h₁ p = h₂ p) ⟨ext, fun h p => congrArg (· p) h⟩

@[simp] theorem coe_mk (f : Vertex n → R) (hA : f (Vertex.cornerA n) = 0)
    (hr : ∀ {a b c d : Vertex n}, IsRhombus a b c d → f b + f d ≤ f a + f c) :
    ⇑(⟨f, hA, hr⟩ : Hive n R) = f := (rfl)

@[simp] theorem mk_coe (h : Hive n R) (hA : h (Vertex.cornerA n) = 0)
    (hr : ∀ {a b c d : Vertex n}, IsRhombus a b c d → h b + h d ≤ h a + h c) :
    (⟨⇑h, hA, hr⟩ : Hive n R) = h := (rfl)

@[simp] theorem mk_apply (f : Vertex n → R) (hA : f (Vertex.cornerA n) = 0)
    (hr : ∀ {a b c d : Vertex n}, IsRhombus a b c d → f b + f d ≤ f a + f c) (p : Vertex n) :
    (⟨f, hA, hr⟩ : Hive n R) p = f p := (rfl)

/-- Normalized hives vanish at the top corner `A = (n, 0, 0)`. -/
@[simp] theorem apply_cornerA (h : Hive n R) : h (Vertex.cornerA n) = 0 := h.value_cornerA'

/-- On every unit rhombus `(a, b, c, d)` with obtuse corners `a, c`, `h b + h d ≤ h a + h c`. -/
theorem le_of_isRhombus (h : Hive n R) {a b c d : Vertex n} (hr : IsRhombus a b c d) :
    h b + h d ≤ h a + h c := h.le_of_isRhombus' hr

@[simp] theorem isRhombusConcave (h : Hive n R) : IsRhombusConcave (h : Vertex n → R) :=
  fun _ _ _ _ hr => h.le_of_isRhombus hr

end Basic

/-! ### Rhombus slacks, unnormalized hives, and affine gauge transformations -/

section Barycentric

variable {n : ℕ} {R : Type*} [AddCommMonoid R]

/-- A barycentric-affine function `p ↦ c₀ + p.x • α + p.y • β + p.z • γ` on `Vertex n`. -/
def barycentricLinear (c₀ α β γ : R) (p : Vertex n) : R := c₀ + p.x • α + p.y • β + p.z • γ

@[simp] theorem barycentricLinear_apply (c₀ α β γ : R) (p : Vertex n) :
    barycentricLinear c₀ α β γ p = c₀ + p.x • α + p.y • β + p.z • γ := (rfl)

/-- Barycentric-affine functions have equal sums on opposite corners of a unit rhombus. -/
theorem barycentricLinear_add_eq_of_isRhombus (c₀ α β γ : R)
    {a b c d : Vertex n} (hr : IsRhombus a b c d) :
    barycentricLinear c₀ α β γ a + barycentricLinear c₀ α β γ c =
      barycentricLinear c₀ α β γ b + barycentricLinear c₀ α β γ d := by
  simp only [barycentricLinear_apply]
  calc (c₀ + a.x • α + a.y • β + a.z • γ) + (c₀ + c.x • α + c.y • β + c.z • γ)
      = (c₀ + c₀) + (a.x + c.x) • α + (a.y + c.y) • β + (a.z + c.z) • γ := by
          simp only [add_nsmul]; abel
    _ = (c₀ + c₀) + (b.x + d.x) • α + (b.y + d.y) • β + (b.z + d.z) • γ := by
          rw [hr.midpoint_x, hr.midpoint_y, hr.midpoint_z]
    _ = (c₀ + b.x • α + b.y • β + b.z • γ) + (c₀ + d.x • α + d.y • β + d.z • γ) := by
          simp only [add_nsmul]; abel

@[simp] theorem isRhombusConcave_barycentricLinear [Preorder R] (c₀ α β γ : R) :
    IsRhombusConcave (barycentricLinear c₀ α β γ : Vertex n → R) :=
  fun _ _ _ _ hr => le_of_eq (barycentricLinear_add_eq_of_isRhombus c₀ α β γ hr).symm

/-- Rhombus concavity is invariant under adding any barycentric-affine function. -/
@[simp] theorem isRhombusConcave_add_barycentricLinear_iff [Preorder R]
    [IsOrderedCancelAddMonoid R] (f : Vertex n → R) (c₀ α β γ : R) :
    IsRhombusConcave (f + barycentricLinear c₀ α β γ) ↔ IsRhombusConcave f := by
  have heq (p q : Vertex n) :
      (f p + barycentricLinear c₀ α β γ p) + (f q + barycentricLinear c₀ α β γ q) =
        (f p + f q) + (barycentricLinear c₀ α β γ p + barycentricLinear c₀ α β γ q) :=
    add_add_add_comm _ _ _ _
  refine forall₄_congr fun a b c d => imp_congr_right fun hr => ?_
  simp only [Pi.add_apply]
  rw [heq, heq, ← barycentricLinear_add_eq_of_isRhombus c₀ α β γ hr, add_le_add_iff_right]

end Barycentric

section Gauge

variable {n : ℕ} {R : Type*} [AddCommGroup R]

/-- The **rhombus slack** `f a + f c - (f b + f d)` on `(a, b, c, d)` with obtuse corners `a, c`. -/
def rhombusSlack (f : Vertex n → R) (a b c d : Vertex n) : R := f a + f c - (f b + f d)

theorem rhombusSlack_def (f : Vertex n → R) (a b c d : Vertex n) :
    rhombusSlack f a b c d = f a + f c - (f b + f d) := (rfl)

@[simp] theorem rhombusSlack_zero (a b c d : Vertex n) :
    rhombusSlack (0 : Vertex n → R) a b c d = 0 := by simp [rhombusSlack]

@[simp] theorem rhombusSlack_add (f g : Vertex n → R) (a b c d : Vertex n) :
    rhombusSlack (f + g) a b c d = rhombusSlack f a b c d + rhombusSlack g a b c d := by
  simp only [rhombusSlack, Pi.add_apply]; abel

@[simp] theorem rhombusSlack_sub (f g : Vertex n → R) (a b c d : Vertex n) :
    rhombusSlack (f - g) a b c d = rhombusSlack f a b c d - rhombusSlack g a b c d := by
  simp only [rhombusSlack, Pi.sub_apply]; abel

@[simp] theorem rhombusSlack_smul {S : Type*} [DistribSMul S R]
    (c : S) (f : Vertex n → R) (a b c' d : Vertex n) :
    rhombusSlack (c • f) a b c' d = c • rhombusSlack f a b c' d := by
  simp [rhombusSlack, smul_sub, smul_add]

@[simp] theorem rhombusSlack_neg (f : Vertex n → R) (a b c d : Vertex n) :
    rhombusSlack (-f) a b c d = -rhombusSlack f a b c d := by
  simp only [rhombusSlack_def, Pi.neg_apply]; abel

@[simp] theorem rhombusSlack_const (c : R) (a b c' d : Vertex n) :
    rhombusSlack (fun _ => c) a b c' d = 0 := sub_self (c + c)

/-- Every barycentric-affine function has zero slack on every unit rhombus, because opposite
corners share the same midpoint in barycentric coordinates. -/
@[simp] theorem rhombusSlack_barycentricLinear (c₀ α β γ : R)
    {a b c d : Vertex n} (hr : IsRhombus a b c d) :
    rhombusSlack (barycentricLinear c₀ α β γ) a b c d = 0 := by
  exact sub_eq_zero.mpr (barycentricLinear_add_eq_of_isRhombus c₀ α β γ hr)

/-- Adding a barycentric-affine function leaves all unit-rhombus slacks unchanged. -/
theorem rhombusSlack_add_barycentricLinear (f : Vertex n → R) (c₀ α β γ : R)
    {a b c d : Vertex n} (hr : IsRhombus a b c d) :
    rhombusSlack (f + barycentricLinear c₀ α β γ) a b c d = rhombusSlack f a b c d := by
  rw [rhombusSlack_add, rhombusSlack_barycentricLinear c₀ α β γ hr, add_zero]

@[simp] theorem rhombusSlack_add_const (f : Vertex n → R) (k : R) (a b c d : Vertex n) :
    rhombusSlack (fun p => f p + k) a b c d = rhombusSlack f a b c d := by
  simp only [rhombusSlack_def]; abel

@[simp] theorem rhombusSlack_const_add (k : R) (f : Vertex n → R) (a b c d : Vertex n) :
    rhombusSlack (fun p => k + f p) a b c d = rhombusSlack f a b c d := by
  simpa only [add_comm] using rhombusSlack_add_const f k a b c d

@[simp] theorem rhombusSlack_sub_const (f : Vertex n → R) (k : R) (a b c d : Vertex n) :
    rhombusSlack (fun p => f p - k) a b c d = rhombusSlack f a b c d := by
  simpa only [sub_eq_add_neg] using rhombusSlack_add_const f (-k) a b c d

section Ordered

variable [Preorder R]

variable [IsOrderedAddMonoid R]

/-- Rhombus concavity is equivalent to nonnegativity of every unit-rhombus slack. -/
theorem isRhombusConcave_iff_rhombusSlack_nonneg (f : Vertex n → R) :
    IsRhombusConcave f ↔ ∀ ⦃a b c d : Vertex n⦄, IsRhombus a b c d → 0 ≤ rhombusSlack f a b c d :=
  forall₄_congr fun _ _ _ _ => imp_congr_right fun _ => sub_nonneg.symm

theorem rhombusSlack_nonneg (h : Hive n R) {a b c d : Vertex n} (hr : IsRhombus a b c d) :
    0 ≤ rhombusSlack h a b c d := sub_nonneg.mpr (h.le_of_isRhombus hr)

/-- Normalize an unnormalized rhombus-concave function by subtracting its value at `A = (n, 0, 0)`.
-/
def ofRhombusConcave (f : Vertex n → R) (hf : IsRhombusConcave f) : Hive n R where
  value p := f p - f (Vertex.cornerA n)
  value_cornerA' := sub_self _
  le_of_isRhombus' hr := ((isRhombusConcave_sub_const_iff f (f (Vertex.cornerA n))).mpr hf) hr

/-- The labelling underlying normalization. -/
theorem coe_ofRhombusConcave (f : Vertex n → R) (hf : IsRhombusConcave f) :
    ⇑(ofRhombusConcave f hf) = fun p => f p - f (Vertex.cornerA n) := (rfl)

@[simp] theorem ofRhombusConcave_apply (f : Vertex n → R) (hf : IsRhombusConcave f) (p : Vertex n) :
    ofRhombusConcave f hf p = f p - f (Vertex.cornerA n) := (rfl)

/-- Normalization preserves every rhombus slack. -/
@[simp] theorem rhombusSlack_ofRhombusConcave (f : Vertex n → R) (hf : IsRhombusConcave f)
    (a b c d : Vertex n) :
    rhombusSlack (ofRhombusConcave f hf) a b c d = rhombusSlack f a b c d := by
  rw [coe_ofRhombusConcave, rhombusSlack_sub_const]

@[simp] theorem ofRhombusConcave_coe (h : Hive n R) : ofRhombusConcave h h.isRhombusConcave = h :=
  by ext p; simp

/-- Normalization removes an additive constant on the right. -/
@[simp] theorem ofRhombusConcave_add_const (f : Vertex n → R) (k : R)
    (hf : IsRhombusConcave (fun p => f p + k)) :
    ofRhombusConcave (fun p => f p + k) hf =
      ofRhombusConcave f ((isRhombusConcave_add_const_iff f k).mp hf) := by
  ext p; simp only [ofRhombusConcave_apply]; abel

/-- Normalization removes an additive constant on the left. -/
@[simp] theorem ofRhombusConcave_const_add (k : R) (f : Vertex n → R)
    (hf : IsRhombusConcave (fun p => k + f p)) :
    ofRhombusConcave (fun p => k + f p) hf =
      ofRhombusConcave f ((isRhombusConcave_const_add_iff k f).mp hf) := by
  ext p; simp only [ofRhombusConcave_apply]; abel

/-- Normalization removes a subtracted constant. -/
@[simp] theorem ofRhombusConcave_sub_const (f : Vertex n → R) (k : R)
    (hf : IsRhombusConcave (fun p => f p - k)) :
    ofRhombusConcave (fun p => f p - k) hf =
      ofRhombusConcave f ((isRhombusConcave_sub_const_iff f k).mp hf) := by
  ext p; simp only [ofRhombusConcave_apply]; abel

/-- Two unnormalized hives normalize to the same `Hive` iff they differ by an additive constant. -/
theorem ofRhombusConcave_eq_iff {f₁ f₂ : Vertex n → R}
    (hf₁ : IsRhombusConcave f₁) (hf₂ : IsRhombusConcave f₂) :
    ofRhombusConcave f₁ hf₁ = ofRhombusConcave f₂ hf₂ ↔ ∃ c : R, ∀ p, f₁ p = f₂ p + c := by
  refine ⟨fun h => ⟨f₁ (Vertex.cornerA n) - f₂ (Vertex.cornerA n), fun p => ?_⟩, ?_⟩
  · have hp : f₁ p - f₁ (Vertex.cornerA n) = f₂ p - f₂ (Vertex.cornerA n) :=
      congrArg (fun k : Hive n R => k p) h
    calc f₁ p = (f₁ p - f₁ (Vertex.cornerA n)) + f₁ (Vertex.cornerA n) := by abel
      _ = (f₂ p - f₂ (Vertex.cornerA n)) + f₁ (Vertex.cornerA n) := by rw [hp]
      _ = f₂ p + (f₁ (Vertex.cornerA n) - f₂ (Vertex.cornerA n)) := by abel
  · rintro ⟨c, hc⟩; ext p; simp only [ofRhombusConcave_apply, hc]; abel

end Ordered

end Gauge

/-! ### Monoid structure, nonnegative scaling, affine hives, and subtriangle restriction -/

section Algebra

variable {n : ℕ} {R : Type*} [AddCommMonoid R] [Preorder R]

instance : Zero (Hive n R) := ⟨⟨0, rfl, fun hr => isRhombusConcave_zero.le hr⟩⟩
instance : Inhabited (Hive n R) := ⟨0⟩

@[simp] theorem coe_zero : ⇑(0 : Hive n R) = 0 := (rfl)
@[simp] theorem zero_apply (p : Vertex n) : (0 : Hive n R) p = 0 := (rfl)

/-- Nonnegative scalars from a partially ordered semiring act on hives. -/
instance instSMulWithZeroNonneg {S : Type*} [Semiring S] [PartialOrder S]
    [Module S R] [PosSMulMono S R] : SMulWithZero (Nonneg S) (Hive n R) where
  smul c h :=
    ⟨c.val • ⇑h, by simp, fun hr => (h.isRhombusConcave.smul_of_nonneg c.val_nonneg).le hr⟩
  smul_zero c := by ext _; exact smul_zero c.val
  zero_smul h := by ext p; exact zero_smul S (h p)

@[simp] theorem coe_smul_nonneg {S : Type*} [Semiring S] [PartialOrder S]
    [Module S R] [PosSMulMono S R] (c : Nonneg S) (h : Hive n R) : ⇑(c • h) = c.val • ⇑h := (rfl)

@[simp] theorem smul_nonneg_apply {S : Type*} [Semiring S] [PartialOrder S]
    [Module S R] [PosSMulMono S R] (c : Nonneg S) (h : Hive n R) (p : Vertex n) :
    (c • h) p = c.val • h p := (rfl)

/-- Nonnegative scaling satisfies the multiplicative action laws. -/
instance instMulActionWithZeroNonneg {S : Type*} [Semiring S] [PartialOrder S]
    [IsOrderedRing S] [Module S R] [PosSMulMono S R] :
    MulActionWithZero (Nonneg S) (Hive n R) where
  __ := instSMulWithZeroNonneg
  one_smul h := by ext p; simp only [smul_nonneg_apply, Nonneg.coe_one, one_smul]
  mul_smul c d h := by ext p; simp only [smul_nonneg_apply, Nonneg.coe_mul, mul_smul]

/-- Push a hive forward along an order-preserving additive monoid homomorphism. -/
def map {S : Type*} [AddCommMonoid S] [Preorder S] (φ : R →+o S) (h : Hive n R) : Hive n S where
  value p := φ (h p)
  value_cornerA' := by simp
  le_of_isRhombus' hr := (h.isRhombusConcave.map φ).le hr

@[simp] theorem map_apply {S : Type*} [AddCommMonoid S] [Preorder S]
    (φ : R →+o S) (h : Hive n R) (p : Vertex n) : h.map φ p = φ (h p) := (rfl)

/-- The function underlying pushforward along an ordered additive map. -/
theorem coe_map {S : Type*} [AddCommMonoid S] [Preorder S]
    (φ : R →+o S) (h : Hive n R) : ⇑(h.map φ) = φ ∘ ⇑h := (rfl)

@[simp] theorem map_id (h : Hive n R) : h.map (OrderAddMonoidHom.id R) = h := by
  ext p; simp

@[simp] theorem map_map {S T : Type*} [AddCommMonoid S] [Preorder S]
    [AddCommMonoid T] [Preorder T] (ψ : S →+o T) (φ : R →+o S) (h : Hive n R) :
    (h.map φ).map ψ = h.map (ψ.comp φ) := by ext p; rfl

@[simp] theorem map_zero {S : Type*} [AddCommMonoid S] [Preorder S] (φ : R →+o S) :
    (0 : Hive n R).map φ = 0 := by ext p; simp

section OrderedAdd

variable [IsOrderedAddMonoid R]

instance : Add (Hive n R) where
  add h₁ h₂ := ⟨h₁ + h₂, by simp, fun hr => (h₁.isRhombusConcave.add h₂.isRhombusConcave).le hr⟩

@[simp] theorem coe_add (h₁ h₂ : Hive n R) : ⇑(h₁ + h₂) = ⇑h₁ + ⇑h₂ := (rfl)
@[simp] theorem add_apply (h₁ h₂ : Hive n R) (p : Vertex n) : (h₁ + h₂) p = h₁ p + h₂ p := (rfl)

instance : SMul ℕ (Hive n R) where
  smul k h := ⟨k • ⇑h, by simp, fun hr => (h.isRhombusConcave.nsmul k).le hr⟩

@[simp] theorem coe_nsmul (k : ℕ) (h : Hive n R) : ⇑(k • h) = k • ⇑h := (rfl)
@[simp] theorem nsmul_apply (k : ℕ) (h : Hive n R) (p : Vertex n) : (k • h) p = k • h p := (rfl)

instance : AddCommMonoid (Hive n R) :=
  DFunLike.coe_injective.addCommMonoid _ coe_zero coe_add fun _ _ => rfl

/-- Evaluation as an additive monoid homomorphism from `Hive n R` to lattice functions. -/
def coeAddMonoidHom (n : ℕ) (R : Type*) [AddCommMonoid R] [Preorder R] [IsOrderedAddMonoid R] :
    Hive n R →+ (Vertex n → R) := ⟨⟨fun h => ⇑h, rfl⟩, fun _ _ => rfl⟩

@[simp] theorem coeAddMonoidHom_apply (h : Hive n R) : coeAddMonoidHom n R h = ⇑h := (rfl)

/-- Hives form a module over the semiring of nonnegative scalars. -/
instance instModuleNonneg {S : Type*} [Semiring S] [PartialOrder S] [IsOrderedRing S]
    [Module S R] [PosSMulMono S R] : Module (Nonneg S) (Hive n R) :=
  Function.Injective.module (Nonneg S) (coeAddMonoidHom n R)
    (fun _ _ heq => DFunLike.coe_injective (by simpa only [coeAddMonoidHom_apply] using heq))
    (fun _ _ => by simp only [coeAddMonoidHom_apply, coe_smul_nonneg, Nonneg.coe_smul])

@[simp] theorem map_add {S : Type*} [AddCommMonoid S] [Preorder S] [IsOrderedAddMonoid S]
    (φ : R →+o S) (h₁ h₂ : Hive n R) : (h₁ + h₂).map φ = h₁.map φ + h₂.map φ := by
  ext p; simp

/-- Pushforward commutes with natural scaling, as every additive map does. -/
@[simp] theorem map_nsmul {S : Type*} [AddCommMonoid S] [Preorder S] [IsOrderedAddMonoid S]
    (φ : R →+o S) (k : ℕ) (h : Hive n R) : (k • h).map φ = k • h.map φ := by
  ext p; simp

end OrderedAdd

/-- Normalized affine hive `p ↦ p.y • β + p.z • γ`, vanishing at `A` with zero slack everywhere. -/
def affine (n : ℕ) (β γ : R) : Hive n R where
  value p := p.y • β + p.z • γ
  value_cornerA' := by simp
  le_of_isRhombus' hr := by
    simpa [barycentricLinear] using isRhombusConcave_barycentricLinear (n := n) (0 : R) 0 β γ hr

/-- The labelling underlying an affine hive. -/
theorem coe_affine (β γ : R) :
    ⇑(affine n β γ) = fun p => p.y • β + p.z • γ := (rfl)

@[simp] theorem affine_apply (β γ : R) (p : Vertex n) : affine n β γ p = p.y • β + p.z • γ := (rfl)

/-- Zero slopes give the zero hive. -/
@[simp] theorem affine_zero : affine n (0 : R) 0 = 0 := by ext p; simp

/-- Addition of affine hives adds their slopes. -/
@[simp] theorem affine_add_affine [IsOrderedAddMonoid R] (u v u' v' : R) :
    affine n u v + affine n u' v' = affine n (u + u') (v + v') := by
  ext p; simp only [affine_apply, add_apply, nsmul_add]; abel

/-- Natural scaling of an affine hive scales its slopes. -/
@[simp] theorem nsmul_affine [IsOrderedAddMonoid R] (k : ℕ) (β γ : R) :
    k • affine n β γ = affine n (k • β) (k • γ) := by
  ext p; simp only [nsmul_apply, affine_apply, smul_add, smul_comm k]

/-- Nonnegative scaling of an affine hive scales its slopes. -/
@[simp] theorem smul_nonneg_affine {S : Type*} [Semiring S] [PartialOrder S]
    [Module S R] [PosSMulMono S R] (c : Nonneg S) (β γ : R) :
    c • affine n β γ = affine n (c.val • β) (c.val • γ) := by
  ext p; simp only [smul_nonneg_apply, affine_apply, smul_add, smul_comm c.val]

/-- Pushforward of an affine hive applies the map to its slopes. -/
@[simp] theorem map_affine {S : Type*} [AddCommMonoid S] [Preorder S]
    (φ : R →+o S) (β γ : R) : (affine n β γ).map φ = affine n (φ β) (φ γ) := by
  ext p; simp

end Algebra

section Restriction

variable {n : ℕ} {R : Type*} [AddCommGroup R] [Preorder R]

@[simp] theorem rhombusSlack_affine (β γ : R) {a b c d : Vertex n} (hr : IsRhombus a b c d) :
    rhombusSlack (affine n β γ) a b c d = 0 := by
  simpa [barycentricLinear, rhombusSlack, affine_apply] using
    rhombusSlack_barycentricLinear (n := n) (0 : R) 0 β γ hr

/-- Rhombus slacks commute with pushforward along an ordered additive map. -/
@[simp] theorem rhombusSlack_map {S : Type*} [AddCommGroup S] [Preorder S]
    (φ : R →+o S) (h : Hive n R) (a b c d : Vertex n) :
    rhombusSlack (h.map φ) a b c d = φ (rhombusSlack h a b c d) := by
  simp [rhombusSlack_def, map_sub]

variable [IsOrderedAddMonoid R]

/-- Normalization commutes with natural scaling. -/
@[simp] theorem ofRhombusConcave_nsmul (k : ℕ) (f : Vertex n → R)
    (hf : IsRhombusConcave f) :
    ofRhombusConcave (k • f) (hf.nsmul k) = k • ofRhombusConcave f hf := by
  ext p; simp only [ofRhombusConcave_apply, nsmul_apply, Pi.smul_apply, smul_sub]

/-- Normalization commutes with nonnegative scaling. -/
@[simp] theorem ofRhombusConcave_smul_nonneg {S : Type*} [Semiring S] [PartialOrder S]
    [Module S R] [PosSMulMono S R] (c : Nonneg S) (f : Vertex n → R)
    (hf : IsRhombusConcave f) :
    ofRhombusConcave (c • f) (hf.smul_of_nonneg c.val_nonneg) = c • ofRhombusConcave f hf := by
  ext p; simp [smul_sub]

/-- Normalization removes the constant and the common barycentric slope. -/
@[simp] theorem ofRhombusConcave_barycentricLinear (c₀ α β γ : R) :
    ofRhombusConcave (barycentricLinear c₀ α β γ : Vertex n → R)
      (isRhombusConcave_barycentricLinear c₀ α β γ) = affine n (β - α) (γ - α) := by
  ext p
  simp only [ofRhombusConcave_apply, barycentricLinear_apply, affine_apply,
    Vertex.cornerA_x, Vertex.cornerA_y, Vertex.cornerA_z, zero_nsmul, add_zero, nsmul_sub]
  have hn : n • α = p.x • α + p.y • α + p.z • α := by
    rw [← add_nsmul, ← add_nsmul, p.sum_eq]
  rw [hn]; abel

/-- Restrict a hive on `Δ_{m + k}` to the subtriangle of side `k` translated by `p : Δ_m`,
normalizing at `p.add (cornerA k)`. -/
def subtriangle {m k : ℕ} (h : Hive (m + k) R) (p : Vertex m) : Hive k R :=
  ofRhombusConcave (fun q => h (p.add q)) (h.isRhombusConcave.subtriangle p)

/-- The labelling underlying normalized restriction. -/
theorem coe_subtriangle {m k : ℕ} (h : Hive (m + k) R) (p : Vertex m) :
    ⇑(h.subtriangle p) = fun q => h (p.add q) - h (p.add (Vertex.cornerA k)) := (rfl)

@[simp] theorem subtriangle_apply {m k : ℕ} (h : Hive (m + k) R) (p : Vertex m) (q : Vertex k) :
    h.subtriangle p q = h (p.add q) - h (p.add (Vertex.cornerA k)) := (rfl)

/-- Restriction to a translated subtriangle preserves every unit-rhombus slack. -/
@[simp] theorem rhombusSlack_subtriangle {m k : ℕ} (h : Hive (m + k) R) (p : Vertex m)
    (a b c d : Vertex k) :
    rhombusSlack (h.subtriangle p) a b c d =
      rhombusSlack h (p.add a) (p.add b) (p.add c) (p.add d) := by
  simp only [rhombusSlack, subtriangle_apply]; abel

@[simp] theorem subtriangle_zero {m k : ℕ} (p : Vertex m) :
    (0 : Hive (m + k) R).subtriangle p = 0 := by ext q; simp

@[simp] theorem subtriangle_add {m k : ℕ} (h₁ h₂ : Hive (m + k) R) (p : Vertex m) :
    (h₁ + h₂).subtriangle p = h₁.subtriangle p + h₂.subtriangle p := by
  ext q; simp only [subtriangle_apply, add_apply]; abel

/-- Restriction commutes with natural scaling. -/
@[simp] theorem subtriangle_nsmul {m k : ℕ} (a : ℕ) (h : Hive (m + k) R) (p : Vertex m) :
    (a • h).subtriangle p = a • h.subtriangle p := by ext q; simp [smul_sub]

/-- Restriction commutes with nonnegative scaling. -/
@[simp] theorem subtriangle_smul_nonneg {S : Type*} [Semiring S] [PartialOrder S]
    [Module S R] [PosSMulMono S R] {m k : ℕ} (c : Nonneg S) (h : Hive (m + k) R)
    (p : Vertex m) : (c • h).subtriangle p = c • h.subtriangle p := by
  ext q; simp [smul_sub]

/-- Restriction commutes with pushforward along an ordered additive map. -/
@[simp] theorem map_subtriangle {S : Type*} [AddCommGroup S] [Preorder S]
    [IsOrderedAddMonoid S] (φ : R →+o S) {m k : ℕ} (h : Hive (m + k) R) (p : Vertex m) :
    (h.subtriangle p).map φ = (h.map φ).subtriangle p := by
  ext q; simp [map_sub]

/-- Restriction preserves the slopes of an affine hive. -/
@[simp] theorem subtriangle_affine {m k : ℕ} (u v : R) (p : Vertex m) :
    (affine (m + k) u v).subtriangle p = affine k u v := by
  ext q
  simp only [subtriangle_apply, affine_apply, Vertex.add_y, Vertex.add_z, add_nsmul,
    Vertex.cornerA_y, Vertex.cornerA_z, add_zero]; abel

/-- Normalization sends every constant labelling to the zero hive. -/
@[simp] theorem ofRhombusConcave_const (c : R) :
    ofRhombusConcave (fun _ : Vertex n => c) (isRhombusConcave_const c) = 0 := by ext p; simp

@[simp] theorem ofRhombusConcave_zero :
    ofRhombusConcave (0 : Vertex n → R) isRhombusConcave_zero = 0 := by ext p; simp

/-- Normalization commutes with pointwise addition. -/
@[simp] theorem ofRhombusConcave_add (f g : Vertex n → R)
    (hf : IsRhombusConcave f) (hg : IsRhombusConcave g) :
    ofRhombusConcave (f + g) (hf.add hg) = ofRhombusConcave f hf + ofRhombusConcave g hg := by
  ext p; simp only [ofRhombusConcave_apply, add_apply, Pi.add_apply]; abel

end Restriction

section Cone

variable {n : ℕ}

/-- Embed `IntegerHive n` into `Hive n R` for any ordered ring `R` via `Int.cast`. -/
def ofInt (R : Type*) [Ring R] [PartialOrder R] [IsOrderedRing R] {n : ℕ} :
    IntegerHive n →+ Hive n R where
  toFun h := h.map ⟨⟨⟨Int.cast, Int.cast_zero⟩, Int.cast_add⟩, fun _ _ hle => Int.cast_mono hle⟩
  map_zero' := by ext p; simp
  map_add' _ _ := by ext p; simp

@[simp] theorem ofInt_apply {R : Type*} [Ring R] [PartialOrder R] [IsOrderedRing R]
    (h : IntegerHive n) (p : Vertex n) : ofInt R h p = (h p : R) := (rfl)

/-- The labelling underlying the integer-hive embedding. -/
theorem coe_ofInt {R : Type*} [Ring R] [PartialOrder R] [IsOrderedRing R]
    (h : IntegerHive n) : ⇑(ofInt R h) = fun p => (h p : R) := (rfl)

/-- Rhombus slacks commute with the integer-hive embedding. -/
@[simp] theorem rhombusSlack_ofInt {R : Type*} [Ring R] [PartialOrder R] [IsOrderedRing R]
    (h : IntegerHive n) (a b c d : Vertex n) :
    rhombusSlack (ofInt R h) a b c d = (rhombusSlack (R := ℤ) h a b c d : R) := by
  simp [rhombusSlack_def]

/-- The integer-hive embedding preserves affine hives. -/
@[simp] theorem ofInt_affine {R : Type*} [Ring R] [PartialOrder R] [IsOrderedRing R]
    (β γ : ℤ) : ofInt R (affine n β γ) = affine n (β : R) (γ : R) := by ext p; simp

/-- The integer-hive embedding commutes with restriction. -/
@[simp] theorem ofInt_subtriangle {R : Type*} [Ring R] [PartialOrder R] [IsOrderedRing R]
    {m k : ℕ} (h : IntegerHive (m + k)) (p : Vertex m) :
    ofInt R (h.subtriangle p) = (ofInt R h).subtriangle p := by ext q; simp

/-- Canonical additive monoid embedding of integer hives into real hives. -/
abbrev toReal {n : ℕ} : IntegerHive n →+ RealHive n := ofInt ℝ

theorem ofInt_injective (R : Type*) [Ring R] [PartialOrder R] [IsOrderedRing R] [CharZero R]
    {n : ℕ} : Function.Injective (ofInt R (n := n)) := fun _ _ heq =>
  ext fun p => Int.cast_injective (congrArg (fun k : Hive n R => k p) heq)

/-- The pointed cone of normalized hives inside `Vertex n → R` over an ordered semiring `R`. -/
def pointedCone (R : Type*) [Semiring R] [PartialOrder R] [IsOrderedRing R] (n : ℕ) :
    PointedCone R (Vertex n → R) where
  carrier := {f | f (Vertex.cornerA n) = 0 ∧ IsRhombusConcave f}
  zero_mem' := ⟨rfl, isRhombusConcave_zero⟩
  add_mem' hf hg := ⟨by simp [hf.1, hg.1], hf.2.add hg.2⟩
  smul_mem' c f hf := ⟨by simp [hf.1], hf.2.smul_of_nonneg c.val_nonneg⟩

@[simp] theorem mem_pointedCone_iff {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
    {f : Vertex n → R} : f ∈ pointedCone R n ↔ f (Vertex.cornerA n) = 0 ∧ IsRhombusConcave f :=
  Iff.rfl

theorem coe_mem_pointedCone {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
    (h : Hive n R) : (h : Vertex n → R) ∈ pointedCone R n := ⟨h.apply_cornerA, h.isRhombusConcave⟩

end Cone

/-! ### Mixed second differences along unit lattice steps -/

section UnitSteps

/-- Along unit lattice steps of inner product `1`, a rhombus-concave labelling has nonpositive
mixed second forward difference. -/
theorem IsRhombusConcave.mixedDiff_nonpos_of_isUnitStep {n : ℕ} {R : Type*}
    [AddCommGroup R] [Preorder R] [IsOrderedAddMonoid R] {h : Vertex n → R}
    (hf : IsRhombusConcave h) {p pv pw pvw : Vertex n} {v w : Fin 3 → ℤ}
    (hv : IsUnitStep v) (hw : IsUnitStep w) (hdot : (∑ i, v i * w i) = 1)
    (hpv : HasStep p pv v) (hpw : HasStep p pw w) (hpvw : HasStep p pvw (v + w)) :
    (h pvw - h pw) - (h pv - h p) ≤ 0 := by
  have hle := hf.le ((isRhombus_of_hasStep_iff hv hw hpv hpw hpvw).mpr hdot)
  calc (h pvw - h pw) - (h pv - h p) = (h p + h pvw) - (h pv + h pw) := by abel
    _ ≤ (h pv + h pw) - (h pv + h pw) := sub_le_sub_right hle _
    _ = 0 := sub_self _

/-- The quadratic hive `h(x, y, z) = 49 - x²` on `Δ₇`: all unit-rhombus slacks are `0` or `2`, yet
non-unit directions of inner product `1` can have positive mixed second difference. -/
def counterexampleSeven : IntegerHive 7 where
  value p := 49 - (p.x : ℤ) ^ 2
  value_cornerA' := by norm_num
  le_of_isRhombus' {a b c d} hr := by
    have hmx : (a.x : ℤ) + c.x = (b.x : ℤ) + d.x := by exact_mod_cast hr.midpoint_x
    set vx : ℤ := (a.x : ℤ) - b.x
    set wx : ℤ := (c.x : ℤ) - b.x
    have hab := hr.side_ab; rw [Vertex.sqDist_def] at hab
    have hbc := hr.side_bc; rw [Vertex.sqDist_comm, Vertex.sqDist_def] at hbc
    have hshort := hr.short; rw [Vertex.sqDist_def] at hshort
    have hvx : -1 ≤ vx ∧ vx ≤ 1 := by
      simpa [abs_le] using (Int.abs_le_sqrt_iff_sq_le (b := 2) (by decide)).mpr
        (by linarith [sq_nonneg ((a.y : ℤ) - b.y), sq_nonneg ((a.z : ℤ) - b.z)])
    have hwx : -1 ≤ wx ∧ wx ≤ 1 := by
      simpa [abs_le] using (Int.abs_le_sqrt_iff_sq_le (b := 2) (by decide)).mpr
        (by linarith [sq_nonneg ((c.y : ℤ) - b.y), sq_nonneg ((c.z : ℤ) - b.z)])
    have hdiff : -1 ≤ vx - wx ∧ vx - wx ≤ 1 := by
      rw [show vx - wx = (a.x : ℤ) - c.x by omega]
      simpa [abs_le] using (Int.abs_le_sqrt_iff_sq_le (a := (a.x : ℤ) - c.x) (b := 2)
        (by decide)).mpr (by linarith [sq_nonneg ((a.y : ℤ) - c.y), sq_nonneg ((a.z : ℤ) - c.z)])
    have hvwx : 0 ≤ vx * wx := by
      rcases (by omega : vx = -1 ∨ vx = 0 ∨ vx = 1) with hv | hv | hv <;> rw [hv] <;> omega
    have hident : ((49 - (a.x : ℤ) ^ 2) + (49 - (c.x : ℤ) ^ 2)) -
        ((49 - (b.x : ℤ) ^ 2) + (49 - (d.x : ℤ) ^ 2)) = 2 * (vx * wx) := by
      rw [show (d.x : ℤ) = a.x + c.x - b.x by omega]; simp only [vx, wx]; ring
    linarith

@[simp] theorem counterexampleSeven_apply (p : Vertex 7) :
    counterexampleSeven p = 49 - (p.x : ℤ) ^ 2 := (rfl)

/-- On `Δ₇`, `counterexampleSeven` has positive mixed second difference `+12` at `p = (3, 4, 0)`
along the non-unit steps `v = (2, -3, 1)` and `w = (-3, -1, 4)` of inner product `1`. -/
theorem counterexampleSeven_nonunit_mixedDiff_pos :
    let p : Vertex 7 := ⟨3, 4, 0, rfl⟩
    let pv : Vertex 7 := ⟨5, 1, 1, rfl⟩
    let pw : Vertex 7 := ⟨0, 3, 4, rfl⟩
    let pvw : Vertex 7 := ⟨2, 0, 5, rfl⟩
    let v : Fin 3 → ℤ := ![2, -3, 1]
    let w : Fin 3 → ℤ := ![-3, -1, 4]
    (∑ i, v i) = 0 ∧ (∑ i, w i) = 0 ∧ (∑ i, v i * w i) = 1 ∧
      HasStep p pv v ∧ HasStep p pw w ∧ HasStep p pvw (v + w) ∧
      (counterexampleSeven pvw - counterexampleSeven pw) -
        (counterexampleSeven pv - counterexampleSeven p) = 12 := by
  refine ⟨by decide, by decide, by decide, hasStep_iff.mpr fun i => ?_,
    hasStep_iff.mpr fun i => ?_, hasStep_iff.mpr fun i => ?_, ?_⟩
  · fin_cases i <;> simp
  · fin_cases i <;> simp
  · fin_cases i <;> simp
  · norm_num [counterexampleSeven_apply]

end UnitSteps

/-! ### Dihedral action on normalized hives -/

section MonoidSymmetries

variable {n : ℕ} {R : Type*} [AddCommMonoid R] [Preorder R]

/-- Reflection of a normalized hive across `A`: pull back along `Vertex.reflect`. -/
def reflect (h : Hive n R) : Hive n R :=
  ⟨fun p => h p.reflect, by simp, fun hr => h.isRhombusConcave.reflect hr⟩

/-- The labelling underlying reflection. -/
theorem coe_reflect (h : Hive n R) : ⇑h.reflect = fun p => h p.reflect := (rfl)

@[simp] theorem reflect_apply (h : Hive n R) (p : Vertex n) : h.reflect p = h p.reflect := (rfl)

/-- Reflection commutes with pushforward along an ordered additive map. -/
@[simp] theorem map_reflect {S : Type*} [AddCommMonoid S] [Preorder S]
    (φ : R →+o S) (h : Hive n R) : h.reflect.map φ = (h.map φ).reflect := by ext p; simp

/-- Reflection commutes with the integer-hive embedding. -/
@[simp] theorem ofInt_reflect {R : Type*} [Ring R] [PartialOrder R] [IsOrderedRing R]
    (h : IntegerHive n) : ofInt R h.reflect = (ofInt R h).reflect := by ext p; simp

@[simp] theorem reflect_zero : (0 : Hive n R).reflect = 0 := by ext p; simp

@[simp] theorem reflect_add [IsOrderedAddMonoid R] (h₁ h₂ : Hive n R) :
    (h₁ + h₂).reflect = h₁.reflect + h₂.reflect := by ext p; simp

@[simp] theorem reflect_nsmul [IsOrderedAddMonoid R] (k : ℕ) (h : Hive n R) :
    (k • h).reflect = k • h.reflect := by ext p; simp

@[simp] theorem reflect_smul_nonneg {S : Type*} [Semiring S] [PartialOrder S]
    [Module S R] [PosSMulMono S R] (c : Nonneg S) (h : Hive n R) :
    (c • h).reflect = c • h.reflect := by ext p; simp

@[simp] theorem reflect_affine (β γ : R) : (affine n β γ).reflect = affine n γ β := by
  ext p; simp [add_comm]

@[simp] theorem reflect_reflect (h : Hive n R) : h.reflect.reflect = h := by ext p; simp

theorem reflect_involutive : Function.Involutive (reflect (n := n) (R := R)) := reflect_reflect
theorem reflect_injective : Function.Injective (reflect (n := n) (R := R)) :=
  reflect_involutive.injective

end MonoidSymmetries

section Symmetries

variable {n : ℕ} {R : Type*} [AddCommGroup R] [Preorder R]

/-- Clockwise rotation of a normalized hive, re-normalized at `A = (n, 0, 0)`. -/
def rotate [IsOrderedAddMonoid R] (h : Hive n R) : Hive n R :=
  ofRhombusConcave (fun p => h p.rotate) h.isRhombusConcave.rotate

/-- The labelling underlying normalized rotation. -/
theorem coe_rotate [IsOrderedAddMonoid R] (h : Hive n R) :
    ⇑h.rotate = fun p => h p.rotate - h (Vertex.cornerA n).rotate := (rfl)

@[simp] theorem rotate_apply [IsOrderedAddMonoid R] (h : Hive n R) (p : Vertex n) :
    h.rotate p = h p.rotate - h (Vertex.cornerA n).rotate := (rfl)

/-- Rotation commutes with pushforward along an ordered additive map. -/
@[simp] theorem map_rotate [IsOrderedAddMonoid R] {S : Type*} [AddCommGroup S] [Preorder S]
    [IsOrderedAddMonoid S] (φ : R →+o S) (h : Hive n R) :
    h.rotate.map φ = (h.map φ).rotate := by ext p; simp [map_sub]

/-- Rotation commutes with the integer-hive embedding. -/
@[simp] theorem ofInt_rotate {R : Type*} [Ring R] [PartialOrder R] [IsOrderedRing R]
    (h : IntegerHive n) : ofInt R h.rotate = (ofInt R h).rotate := by ext p; simp

@[simp] theorem rotate_zero [IsOrderedAddMonoid R] : (0 : Hive n R).rotate = 0 := by
  ext p; simp

@[simp] theorem rotate_add [IsOrderedAddMonoid R] (h₁ h₂ : Hive n R) :
    (h₁ + h₂).rotate = h₁.rotate + h₂.rotate := by
  ext p; simp only [rotate_apply, add_apply]; abel

@[simp] theorem rotate_nsmul [IsOrderedAddMonoid R] (k : ℕ) (h : Hive n R) :
    (k • h).rotate = k • h.rotate := by ext p; simp [smul_sub]

@[simp] theorem rotate_smul_nonneg [IsOrderedAddMonoid R]
    {S : Type*} [Semiring S] [PartialOrder S] [Module S R] [PosSMulMono S R]
    (c : Nonneg S) (h : Hive n R) : (c • h).rotate = c • h.rotate := by
  ext p; simp [smul_sub]

@[simp] theorem rotate_affine [IsOrderedAddMonoid R] (β γ : R) :
    (affine n β γ).rotate = affine n (γ - β) (-β) := by
  ext p
  simp only [rotate_apply, affine_apply, Vertex.rotate_y, Vertex.rotate_z,
    Vertex.cornerA_x, Vertex.cornerA_y, zero_nsmul, add_zero, nsmul_sub, smul_neg]
  have hn : n • β = p.x • β + p.y • β + p.z • β := by
    rw [← add_nsmul, ← add_nsmul, p.sum_eq]
  rw [hn]; abel

@[simp] theorem rhombusSlack_reflect (h : Hive n R) (a b c d : Vertex n) :
    rhombusSlack h.reflect a b c d = rhombusSlack h a.reflect b.reflect c.reflect d.reflect := by
  simp only [rhombusSlack_def, reflect_apply]

@[simp] theorem rhombusSlack_rotate [IsOrderedAddMonoid R] (h : Hive n R)
    (a b c d : Vertex n) :
    rhombusSlack h.rotate a b c d = rhombusSlack h a.rotate b.rotate c.rotate d.rotate := by
  simp only [rhombusSlack_def, rotate_apply]; abel

/-- Two clockwise rotations evaluate `h` at `p.rotate.rotate`, re-normalized by subtracting the
value at `C = (0, 0, n) = (cornerA n).rotate.rotate`. -/
theorem rotate_rotate_apply [IsOrderedAddMonoid R] (h : Hive n R) (p : Vertex n) :
    h.rotate.rotate p = h p.rotate.rotate - h (Vertex.cornerA n).rotate.rotate := by
  simp only [rotate_apply]; abel

@[simp] theorem rotate_rotate_rotate [IsOrderedAddMonoid R] (h : Hive n R) :
    h.rotate.rotate.rotate = h := by
  ext p; simp only [rotate_apply, Vertex.rotate_rotate_rotate, apply_cornerA]; abel

theorem rotate_injective [IsOrderedAddMonoid R] :
    Function.Injective (rotate (n := n) (R := R)) := fun _ _ heq => by
  simpa using congrArg (fun k : Hive n R => k.rotate.rotate) heq

/-- Reflection conjugates clockwise rotation to counterclockwise rotation. -/
@[simp] theorem reflect_rotate [IsOrderedAddMonoid R] (h : Hive n R) :
    h.rotate.reflect = h.reflect.rotate.rotate := by
  ext p
  simp only [reflect_apply, rotate_apply, Vertex.reflect_rotate, Vertex.rotate_rotate_rotate,
    Vertex.reflect_cornerA]; abel

end Symmetries

/-! ### Small-rank structure and explicit examples -/

section SmallRankMonoid

variable {R : Type*} [AddCommMonoid R] [Preorder R]

/-- At size `0`, the unique normalized hive is `0` with empty boundary. -/
instance uniqueZero : Unique (Hive 0 R) where
  default := 0
  uniq h := ext fun p => by
    have hp : p = Vertex.cornerA 0 := by have := p.sum_eq; ext <;> simp <;> omega
    rw [hp, h.apply_cornerA, zero_apply]

/-- At size `1`, there are no unit rhombi, so normalized hives correspond freely to `(h B, h C)`. -/
def equivOne : Hive 1 R ≃ (R × R) where
  toFun h := (h ⟨0, 1, 0, rfl⟩, h ⟨0, 0, 1, rfl⟩)
  invFun bc := ⟨fun p => if p.y = 1 then bc.1 else if p.z = 1 then bc.2 else 0, by simp,
    fun hr => absurd hr.two_le (by decide)⟩
  left_inv h := ext fun p => by
    have := p.sum_eq
    rcases (by omega : p.x = 1 ∧ p.y = 0 ∧ p.z = 0 ∨ p.x = 0 ∧ p.y = 1 ∧ p.z = 0 ∨
        p.x = 0 ∧ p.y = 0 ∧ p.z = 1) with ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩
    · rw [show p = Vertex.cornerA 1 by ext <;> simp [hx, hy, hz]]; simp
    · rw [show p = ⟨0, 1, 0, rfl⟩ by ext <;> simp [hx, hy, hz]]; rfl
    · rw [show p = ⟨0, 0, 1, rfl⟩ by ext <;> simp [hx, hy, hz]]; rfl
  right_inv _ := rfl

@[simp] theorem equivOne_apply (h : Hive 1 R) :
    equivOne h = (h ⟨0, 1, 0, rfl⟩, h ⟨0, 0, 1, rfl⟩) := (rfl)

@[simp] theorem equivOne_symm_apply (bc : R × R) (p : Vertex 1) :
    equivOne.symm bc p = if p.y = 1 then bc.1 else if p.z = 1 then bc.2 else 0 := (rfl)

end SmallRankMonoid

section SmallRank

/-- Size-`2` check: clockwise perimeter `(0, 1, 1, 2, 2, 2)` has boundary `((1,0),(1,0),(0,-2))`. -/
def exampleTwo : IntegerHive 2 where
  value p := (if p.x = 2 then 0 else 1) + (if p.z = 0 then 0 else 1)
  value_cornerA' := by simp
  le_of_isRhombus' {a b c d} hr := by
    have hshort := hr.short; rw [Vertex.sqDist_def] at hshort
    have hdx : -1 ≤ (a.x : ℤ) - c.x ∧ (a.x : ℤ) - c.x ≤ 1 := by
      simpa [abs_le] using (Int.abs_le_sqrt_iff_sq_le (a := (a.x : ℤ) - c.x) (b := 2)
        (by decide)).mpr (by linarith [sq_nonneg ((a.y : ℤ) - c.y), sq_nonneg ((a.z : ℤ) - c.z)])
    have hdz : -1 ≤ (a.z : ℤ) - c.z ∧ (a.z : ℤ) - c.z ≤ 1 := by
      simpa [abs_le] using (Int.abs_le_sqrt_iff_sq_le (a := (a.z : ℤ) - c.z) (b := 2)
        (by decide)).mpr (by linarith [sq_nonneg ((a.x : ℤ) - c.x), sq_nonneg ((a.y : ℤ) - c.y)])
    have := hr.midpoint_x; have := hr.midpoint_z
    have := a.sum_eq; have := b.sum_eq; have := c.sum_eq; have := d.sum_eq; omega

@[simp] theorem exampleTwo_apply (p : Vertex 2) :
    exampleTwo p = (if p.x = 2 then 0 else 1) + (if p.z = 0 then 0 else 1) := (rfl)

theorem slacks_exampleTwo :
    rhombusSlack exampleTwo ⟨1, 1, 0, rfl⟩ (Vertex.cornerA 2) ⟨1, 0, 1, rfl⟩ ⟨0, 1, 1, rfl⟩ = 1 ∧
    rhombusSlack exampleTwo (⟨1, 1, 0, rfl⟩ : Vertex 2).rotate (Vertex.cornerA 2).rotate
      (⟨1, 0, 1, rfl⟩ : Vertex 2).rotate (⟨0, 1, 1, rfl⟩ : Vertex 2).rotate = 0 ∧
    rhombusSlack exampleTwo (⟨1, 1, 0, rfl⟩ : Vertex 2).rotate.rotate
      (Vertex.cornerA 2).rotate.rotate (⟨1, 0, 1, rfl⟩ : Vertex 2).rotate.rotate
      (⟨0, 1, 1, rfl⟩ : Vertex 2).rotate.rotate = 1 := by simp [rhombusSlack_def]

/-- Rank-`2` check for `λ = μ = (1, 0)`, `γ = (1, 1)`: perimeter `(0, 1, 1, 2, 2, 1)`, slacks
`(0, 1, 0)`. -/
def detTwo : IntegerHive 2 where
  value p := (p.z : ℤ) + if p.y = 0 then 0 else 1
  value_cornerA' := by simp
  le_of_isRhombus' {a b c d} hr := by
    have hshort := hr.short; rw [Vertex.sqDist_def] at hshort
    have hbdy : -1 ≤ (a.y : ℤ) - c.y ∧ (a.y : ℤ) - c.y ≤ 1 := by
      simpa [abs_le] using (Int.abs_le_sqrt_iff_sq_le (a := (a.y : ℤ) - c.y) (b := 2)
        (by decide)).mpr (by linarith [sq_nonneg ((a.x : ℤ) - c.x), sq_nonneg ((a.z : ℤ) - c.z)])
    have := hr.midpoint_y; have := hr.midpoint_z
    have := a.sum_eq; have := b.sum_eq; have := c.sum_eq; have := d.sum_eq; omega

@[simp] theorem detTwo_apply (p : Vertex 2) :
    detTwo p = (p.z : ℤ) + if p.y = 0 then 0 else 1 := (rfl)

theorem slacks_detTwo :
    rhombusSlack detTwo ⟨1, 1, 0, rfl⟩ (Vertex.cornerA 2) ⟨1, 0, 1, rfl⟩ ⟨0, 1, 1, rfl⟩ = 0 ∧
    rhombusSlack detTwo (⟨1, 1, 0, rfl⟩ : Vertex 2).rotate (Vertex.cornerA 2).rotate
      (⟨1, 0, 1, rfl⟩ : Vertex 2).rotate (⟨0, 1, 1, rfl⟩ : Vertex 2).rotate = 1 ∧
    rhombusSlack detTwo (⟨1, 1, 0, rfl⟩ : Vertex 2).rotate.rotate
      (Vertex.cornerA 2).rotate.rotate (⟨1, 0, 1, rfl⟩ : Vertex 2).rotate.rotate
      (⟨0, 1, 1, rfl⟩ : Vertex 2).rotate.rotate = 0 := by simp [rhombusSlack_def]

/-- Size-`2` non-hive check: setting `1` only at `m_BC = (0, 1, 1)` gives slack `-1` at `A`. -/
theorem not_isRhombusConcave_indicator_mBC :
    let f : Vertex 2 → ℤ := fun p => if p = ⟨0, 1, 1, rfl⟩ then 1 else 0
    rhombusSlack f ⟨1, 1, 0, rfl⟩ (Vertex.cornerA 2) ⟨1, 0, 1, rfl⟩ ⟨0, 1, 1, rfl⟩ = -1 ∧
      ¬ IsRhombusConcave f := by
  refine ⟨by simp [rhombusSlack_def, Vertex.ext_iff], fun hf => ?_⟩
  have h := hf isRhombus_at_cornerA; simp [Vertex.ext_iff] at h

end SmallRank

end Hive

end TauCeti
