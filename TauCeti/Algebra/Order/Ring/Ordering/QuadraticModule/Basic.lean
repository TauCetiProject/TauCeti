/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Adjoin.Basic
public import Mathlib.Algebra.Ring.SumsOfSquares
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Geometry.Convex.Cone.Pointed
import Mathlib.Algebra.Order.Nonneg.Module
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Algebra.NatCast

/-!
# Quadratic modules, preprimes and bounded elements

Let `A` be a commutative real algebra. A *quadratic module* of `A` (`TauCeti.IsQuadraticModule`)
is a subset containing `1` that is closed under addition and under `q ↦ a * a * q`; a *preprime*
(`TauCeti.IsPreprime`, Schmüdgen's "semiring") is a subset containing the nonnegative scalars that
is closed under addition and multiplication. A subset `Q` is *Archimedean*
(`TauCeti.IsArchimedeanCone`) when every `a` has `c - a ∈ Q` for some real `c`, and the *bounded
elements* of `Q` (`TauCeti.boundedElements`) are those `a` with `c - a ∈ Q` and `c + a ∈ Q` for
some real `c`.

For a quadratic module or a preprime, the bounded elements form a unital subalgebra
(`TauCeti.exists_subalgebra_eq_boundedElements`). For a quadratic module, `a` is bounded exactly
when `c - a² ∈ Q` for some real `c` (`TauCeti.IsQuadraticModule.mem_boundedElements_iff`), by
`λ² - a² = ((λ + a)²(λ - a) + (λ - a)²(λ + a)) / (2λ)` and
`2 (λ ∓ a) = (c - a²) + (a ∓ 1)² + (2λ - c - 1)` for `λ = |c| + 1`.
A subset `Q` is Archimedean exactly when every element of the ambient algebra `A` is bounded with
respect to `Q`, as soon as `Q` contains the nonnegative scalars and is closed under addition
(`TauCeti.isArchimedeanCone_iff_boundedElements_eq_univ`).
A preprime is the carrier of a subalgebra over `ℝ≥0` (`TauCeti.isPreprime_iff`). If the elements
`x i` generate `A`, a quadratic module is Archimedean exactly when it contains some `cᵢ - (x i)²`
for each `i` (`TauCeti.IsQuadraticModule.isArchimedeanCone_iff_forall_sub_sq_mem`), since the
bounded elements then form a subalgebra containing the generators. For finitely many generators
this holds exactly when `Q` contains `c - ∑ i, (x i)²` for some real `c`
(`TauCeti.IsQuadraticModule.isArchimedeanCone_iff_exists_sub_sum_sq_mem`). More generally, a
quadratic module or a preprime that bounds a set of algebra generators is Archimedean
(`TauCeti.isArchimedeanCone_of_adjoin_eq_top`).

The sums of squares form a quadratic module and a preprime, and quadratic modules and preprimes of
a real algebra are pointed convex cones (`TauCeti.IsQuadraticModule.toPointedCone`,
`TauCeti.IsPreprime.toPointedCone`).

## Main definitions

* `TauCeti.IsQuadraticModule`, `TauCeti.IsPreprime`: quadratic modules and preprimes.
* `TauCeti.IsArchimedeanCone`: the Archimedean property.
* `TauCeti.boundedElements`: the bounded elements `A_b(Q)`.
* `TauCeti.IsQuadraticModule.boundedSubalgebra`, `TauCeti.IsPreprime.boundedSubalgebra`: the
  bounded elements of a quadratic module or of a preprime, as a subalgebra.
* `TauCeti.IsPreprime.toSubalgebra`: a preprime as an `ℝ≥0`-subalgebra.

## Main statements

* `TauCeti.exists_subalgebra_eq_boundedElements`: the bounded elements of a quadratic module or of
  a preprime form a unital subalgebra.
* `TauCeti.IsQuadraticModule.mem_boundedElements_iff`: `a` is bounded for a quadratic module `Q`
  exactly when `c - a² ∈ Q` for some `c`.
* `TauCeti.isArchimedeanCone_iff_boundedElements_eq_univ`: Archimedean means every element is
  bounded.
* `TauCeti.half_add_one_mul_self_sub_half_sub_one_mul_self`: every element is a difference of
  two squares, `a = ((a + 1) / 2)² - ((a - 1) / 2)²`.
* `TauCeti.IsQuadraticModule.eq_univ_of_neg_one_mem`: a quadratic module containing `-1` is the
  whole algebra.
* `TauCeti.IsQuadraticModule.eq_univ_of_algebraMap_sub_sq_mem`: a quadratic module containing
  `r - c²` for some real `r < 0` is the whole algebra.
* `TauCeti.isPreprime_iff`: preprimes are the carriers of `ℝ≥0`-subalgebras.
* `TauCeti.IsQuadraticModule.isArchimedeanCone_iff_forall_sub_sq_mem`,
  `TauCeti.IsQuadraticModule.isArchimedeanCone_iff_exists_sub_sum_sq_mem`: the Archimedean
  property is detected by algebra generators.
* `TauCeti.isArchimedeanCone_of_adjoin_eq_top`: a quadratic module or a preprime that bounds a set
  of algebra generators is Archimedean.

The arguments for quadratic modules are adapted from B. Braams, `lean-POLY`,
<https://github.com/bjbraams/lean-POLY>, files `POLY/Positivity/Representation.lean` and
`POLY/Positivity/Archimedean.lean`.

## References

* K. Schmüdgen, *The Moment Problem*, Graduate Texts in Mathematics 277, Springer, 2017,
  Definitions 12.1 and 12.5, pp. 284 and 286, Lemmas 12.6 and 12.7 and Corollary 12.8,
  pp. 286-287.
-/

public section

open scoped NNReal

namespace TauCeti

section CommSemiring

variable {A : Type*} [CommSemiring A]

/-- A *quadratic module* of a commutative semiring `A`: a subset containing `1` that is closed under
addition and under multiplication by squares (Schmüdgen, Definition 12.1). -/
structure IsQuadraticModule (Q : Set A) : Prop where
  one_mem : (1 : A) ∈ Q
  add_mem {a b : A} : a ∈ Q → b ∈ Q → a + b ∈ Q
  mul_self_mul_mem (a : A) {q : A} : q ∈ Q → a * a * q ∈ Q

namespace IsQuadraticModule

variable {Q : Set A} (hQ : IsQuadraticModule Q)
include hQ

/-- A quadratic module contains `0`. -/
theorem zero_mem : (0 : A) ∈ Q := by
  simpa using hQ.mul_self_mul_mem 0 hQ.one_mem

/-- A sum of squares times an element of a quadratic module lies in it. -/
theorem mul_mem_of_isSumSq {s q : A} (hs : IsSumSq s) (hq : q ∈ Q) : s * q ∈ Q := by
  induction hs with
  | zero => simpa using hQ.zero_mem
  | sq_add a _ ih => rw [add_mul]; exact hQ.add_mem (hQ.mul_self_mul_mem a hq) ih

/-- Every sum of squares lies in a quadratic module. -/
theorem mem_of_isSumSq {s : A} (hs : IsSumSq s) : s ∈ Q := by
  simpa using hQ.mul_mem_of_isSumSq hs hQ.one_mem

end IsQuadraticModule

/-- The sums of squares of `A` form a quadratic module, the smallest one by
`TauCeti.IsQuadraticModule.mem_of_isSumSq`. -/
theorem isQuadraticModule_setOf_isSumSq : IsQuadraticModule {a : A | IsSumSq a} where
  one_mem := IsSumSq.one
  add_mem := IsSumSq.add
  mul_self_mul_mem a _ hq := (IsSumSq.mul_self a).mul hq

end CommSemiring

variable {A : Type*} [CommRing A] [Algebra ℝ A]

/-- A *preprime* of a real algebra `A`, called a semiring by Schmüdgen (Definition 12.1): a subset
containing the nonnegative scalars that is closed under addition and multiplication. -/
structure IsPreprime (S : Set A) : Prop where
  algebraMap_mem {c : ℝ} : 0 ≤ c → algebraMap ℝ A c ∈ S
  add_mem {a b : A} : a ∈ S → b ∈ S → a + b ∈ S
  mul_mem {a b : A} : a ∈ S → b ∈ S → a * b ∈ S

/-- A subset `Q` is *Archimedean* when every element is bounded above by a scalar: `c - a ∈ Q` for
some real `c` (Schmüdgen, Definition 12.5). -/
def IsArchimedeanCone (Q : Set A) : Prop :=
  ∀ a : A, ∃ c : ℝ, algebraMap ℝ A c - a ∈ Q

/-- The *bounded elements* `A_b(Q)` of a subset `Q`: those `a` with `c - a ∈ Q` and `c + a ∈ Q`
for some real `c` (Schmüdgen, Definition 12.5). -/
def boundedElements (Q : Set A) : Set A :=
  {a | ∃ c : ℝ, algebraMap ℝ A c - a ∈ Q ∧ algebraMap ℝ A c + a ∈ Q}

/-- The defining property of an Archimedean subset. -/
theorem isArchimedeanCone_def {Q : Set A} :
    IsArchimedeanCone Q ↔ ∀ a : A, ∃ c : ℝ, algebraMap ℝ A c - a ∈ Q :=
  Iff.rfl

/-- Membership in the bounded elements. -/
@[simp]
theorem mem_boundedElements {Q : Set A} {a : A} :
    a ∈ boundedElements Q ↔ ∃ c : ℝ, algebraMap ℝ A c - a ∈ Q ∧ algebraMap ℝ A c + a ∈ Q :=
  Iff.rfl

theorem boundedElements_mono {Q Q' : Set A} (h : Q ⊆ Q') :
    boundedElements Q ⊆ boundedElements Q' :=
  fun _ ⟨c, h₁, h₂⟩ ↦ ⟨c, h h₁, h h₂⟩

theorem IsArchimedeanCone.mono {Q Q' : Set A} (hQ : IsArchimedeanCone Q) (h : Q ⊆ Q') :
    IsArchimedeanCone Q' :=
  fun a ↦ (hQ a).imp fun _ hc ↦ h hc

/-- The bounded elements of any subset are closed under negation. -/
theorem neg_mem_boundedElements {Q : Set A} {a : A} (ha : a ∈ boundedElements Q) :
    -a ∈ boundedElements Q := by
  obtain ⟨c, h₁, h₂⟩ := ha
  exact ⟨c, by rwa [sub_neg_eq_add], by rwa [← sub_eq_add_neg]⟩

theorem neg_mem_boundedElements_iff {Q : Set A} {a : A} :
    -a ∈ boundedElements Q ↔ a ∈ boundedElements Q :=
  ⟨fun h ↦ neg_neg a ▸ neg_mem_boundedElements h, neg_mem_boundedElements⟩

/-- Every element of a real algebra is a difference of two squares:
`((a + 1) / 2)² - ((a - 1) / 2)² = a`, where `/ 2` is multiplication by `algebraMap ℝ A 2⁻¹`. -/
theorem half_add_one_mul_self_sub_half_sub_one_mul_self (a : A) :
    algebraMap ℝ A 2⁻¹ * (a + 1) * (algebraMap ℝ A 2⁻¹ * (a + 1)) -
      algebraMap ℝ A 2⁻¹ * (a - 1) * (algebraMap ℝ A 2⁻¹ * (a - 1)) = a := by
  linear_combination a * (2 * algebraMap ℝ A 2⁻¹ + 1) *
    algebraMap_inv_mul_ofNat (A := A) (two_ne_zero : (2 : ℝ) ≠ 0)

section Cone

variable {Q : Set A} (h₀ : ∀ c : ℝ, 0 ≤ c → algebraMap ℝ A c ∈ Q)
  (hadd : ∀ a b : A, a ∈ Q → b ∈ Q → a + b ∈ Q)
include h₀ hadd

/-- Raising the constant: if `Q` contains the nonnegative scalars and is closed under addition,
`c - a ∈ Q` and `c ≤ d`, then `d - a ∈ Q`. -/
theorem algebraMap_sub_mem_of_le {a : A} {c d : ℝ} (h : algebraMap ℝ A c - a ∈ Q) (hcd : c ≤ d) :
    algebraMap ℝ A d - a ∈ Q := by
  have := hadd _ _ (h₀ _ (sub_nonneg.2 hcd)) h
  rwa [map_sub, sub_add_sub_cancel] at this

omit hadd in
/-- The scalars are bounded for a subset that contains the nonnegative scalars. -/
theorem algebraMap_mem_boundedElements (r : ℝ) : algebraMap ℝ A r ∈ boundedElements Q :=
  ⟨|r|, by simpa [map_sub] using h₀ _ (sub_nonneg.2 (le_abs_self r)),
    by simpa [map_add] using h₀ _ (neg_le_iff_add_nonneg'.1 (neg_abs_le r))⟩

omit h₀ in
/-- The bounded elements of a subset closed under addition are closed under addition. -/
theorem add_mem_boundedElements {a b : A} (ha : a ∈ boundedElements Q)
    (hb : b ∈ boundedElements Q) : a + b ∈ boundedElements Q := by
  obtain ⟨c, hc₁, hc₂⟩ := ha
  obtain ⟨d, hd₁, hd₂⟩ := hb
  refine ⟨c + d, ?_, ?_⟩
  · convert hadd _ _ hc₁ hd₁ using 1; rw [map_add]; ring
  · convert hadd _ _ hc₂ hd₂ using 1; rw [map_add]; ring

/-- A subset `Q` that contains the nonnegative scalars and is closed under addition is
Archimedean exactly when every element of the ambient algebra `A` is bounded with respect to `Q`. -/
theorem isArchimedeanCone_iff_boundedElements_eq_univ :
    IsArchimedeanCone Q ↔ boundedElements Q = Set.univ := by
  refine ⟨fun hQ => Set.eq_univ_of_forall fun a => ?_, fun hQ a => ?_⟩
  · obtain ⟨c, hc⟩ := hQ a
    obtain ⟨d, hd⟩ := hQ (-a)
    refine ⟨max c d, algebraMap_sub_mem_of_le h₀ hadd hc (le_max_left c d), ?_⟩
    simpa using algebraMap_sub_mem_of_le h₀ hadd hd (le_max_right c d)
  · obtain ⟨c, hc, -⟩ := (hQ ▸ Set.mem_univ a : a ∈ boundedElements Q)
    exact ⟨c, hc⟩

end Cone

namespace IsQuadraticModule

variable {Q : Set A} (hQ : IsQuadraticModule Q)
include hQ

/-- A quadratic module is closed under multiplication by nonnegative reals. -/
theorem smul_mem {c : ℝ} (hc : 0 ≤ c) {q : A} (hq : q ∈ Q) : c • q ∈ Q := by
  have h := hQ.mul_self_mul_mem (algebraMap ℝ A √c) hq
  rwa [← map_mul, Real.mul_self_sqrt hc, ← Algebra.smul_def] at h

/-- A quadratic module contains the nonnegative scalars. -/
theorem algebraMap_mem {c : ℝ} (hc : 0 ≤ c) : algebraMap ℝ A c ∈ Q := by
  simpa [Algebra.smul_def] using hQ.smul_mem hc hQ.one_mem

/-- A quadratic module containing `-1` is the whole algebra, since
`a = ((a + 1) / 2)² - ((a - 1) / 2)²`. -/
theorem eq_univ_of_neg_one_mem (h : (-1 : A) ∈ Q) : Q = Set.univ := by
  refine Set.eq_univ_of_forall fun a ↦ ?_
  convert hQ.add_mem (hQ.mul_self_mul_mem (algebraMap ℝ A 2⁻¹ * (a + 1)) hQ.one_mem)
    (hQ.mul_self_mul_mem (algebraMap ℝ A 2⁻¹ * (a - 1)) h) using 1
  rw [mul_one, mul_neg_one, ← sub_eq_add_neg, half_add_one_mul_self_sub_half_sub_one_mul_self]

/-- A quadratic module containing `r - c ^ 2` for some real `r < 0` is the whole algebra: it
contains `r = (r - c ^ 2) + c ^ 2`, hence `-1`. -/
theorem eq_univ_of_algebraMap_sub_sq_mem {c : A} {r : ℝ} (hc : algebraMap ℝ A r - c ^ 2 ∈ Q)
    (hr : r < 0) : Q = Set.univ := by
  have hrQ : algebraMap ℝ A r ∈ Q := by
    simpa [sq] using hQ.add_mem hc (hQ.mul_self_mul_mem c hQ.one_mem)
  refine hQ.eq_univ_of_neg_one_mem ?_
  simpa [Algebra.smul_def, ← map_mul, hr.ne] using
    hQ.smul_mem (inv_nonneg.2 (neg_nonneg.2 hr.le)) hrQ

/-- A quadratic module of a real algebra, as a pointed convex cone. -/
def toPointedCone : PointedCone ℝ A where
  carrier := Q
  add_mem' := hQ.add_mem
  zero_mem' := hQ.zero_mem
  smul_mem' c _ hq := by
    rw [← Nonneg.coe_smul]
    exact hQ.smul_mem c.val_nonneg hq

@[simp]
theorem coe_toPointedCone : (hQ.toPointedCone : Set A) = Q :=
  (rfl)

@[simp]
theorem mem_toPointedCone {a : A} : a ∈ hQ.toPointedCone ↔ a ∈ Q :=
  Iff.rfl

/-- **Bounded elements of a quadratic module** (Schmüdgen, Lemma 12.6): `a` is bounded exactly
when `c - a² ∈ Q` for some real `c`. -/
theorem mem_boundedElements_iff {a : A} :
    a ∈ boundedElements Q ↔ ∃ c : ℝ, algebraMap ℝ A c - a ^ 2 ∈ Q := by
  constructor
  · rintro ⟨c, h₁, h₂⟩
    -- With `l = |c| + 1 > 0`: `l² - a² = ((l + a)²(l - a) + (l - a)²(l + a)) / (2l)`.
    set l := |c| + 1
    have hl : 0 < l := by positivity
    have hcl : c ≤ l := by simp only [l]; linarith [le_abs_self c]
    have hr {b : A} (hb : algebraMap ℝ A c - b ∈ Q) : algebraMap ℝ A l - b ∈ Q :=
      algebraMap_sub_mem_of_le (fun _ => hQ.algebraMap_mem) (fun _ _ => hQ.add_mem) hb hcl
    have h₁' := hr h₁
    have h₂' : algebraMap ℝ A l - -a ∈ Q := hr (by rwa [sub_neg_eq_add])
    have e : algebraMap ℝ A (2 * l)⁻¹ * (2 * algebraMap ℝ A l) = 1 := by
      simpa only [map_mul, map_ofNat] using
        map_mul_eq_one (algebraMap ℝ A) (inv_mul_cancel₀ (mul_pos two_pos hl).ne')
    refine ⟨l ^ 2, ?_⟩
    convert hQ.smul_mem (inv_nonneg.2 (mul_pos two_pos hl).le)
      (hQ.add_mem (hQ.mul_self_mul_mem (algebraMap ℝ A l + a) h₁')
        (hQ.mul_self_mul_mem (algebraMap ℝ A l - a) h₂')) using 1
    rw [Algebra.smul_def, map_pow]
    linear_combination (a ^ 2 - algebraMap ℝ A l ^ 2) * e
  · rintro ⟨c, h⟩
    -- `2 ((|c| + 1) - b) = (c - b²) + (b - 1)² + (2 (|c| + 1) - c - 1)` for `b = ±a`.
    have e : algebraMap ℝ A 2⁻¹ * 2 = 1 := by
      simpa only [map_ofNat] using
        map_mul_eq_one (algebraMap ℝ A) (inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0))
    have aux (b : A) (hb : algebraMap ℝ A c - b ^ 2 ∈ Q) :
        algebraMap ℝ A (|c| + 1) - b ∈ Q := by
      convert hQ.smul_mem (inv_nonneg.2 zero_le_two) (hQ.add_mem (hQ.add_mem hb
        (hQ.mem_of_isSumSq (IsSumSq.mul_self (b - 1))))
        (hQ.algebraMap_mem (c := 2 * (|c| + 1) - c - 1)
          (by linarith [le_abs_self c, abs_nonneg c]))) using 1
      rw [Algebra.smul_def]
      simp only [map_sub, map_add, map_mul, map_one, map_ofNat]
      linear_combination (b - algebraMap ℝ A |c| - 1) * e
    refine ⟨|c| + 1, aux a h, ?_⟩
    simpa using aux (-a) (by rwa [neg_sq])

/-- The bounded elements of a quadratic module are closed under multiplication: with `0 ≤ c`,
`0 ≤ d`, `c - a² ∈ Q` and `d - b² ∈ Q`, `cd - (ab)² = c (d - b²) + b² (c - a²)`. -/
theorem mul_mem_boundedElements {a b : A} (ha : a ∈ boundedElements Q)
    (hb : b ∈ boundedElements Q) : a * b ∈ boundedElements Q := by
  have h₀ : ∀ c : ℝ, 0 ≤ c → algebraMap ℝ A c ∈ Q := fun _ => hQ.algebraMap_mem
  have hadd : ∀ x y : A, x ∈ Q → y ∈ Q → x + y ∈ Q := fun _ _ => hQ.add_mem
  obtain ⟨c, hc⟩ := hQ.mem_boundedElements_iff.1 ha
  obtain ⟨d, hd⟩ := hQ.mem_boundedElements_iff.1 hb
  have hc' := algebraMap_sub_mem_of_le h₀ hadd hc (le_max_left c 0)
  have hd' := algebraMap_sub_mem_of_le h₀ hadd hd (le_max_left d 0)
  refine hQ.mem_boundedElements_iff.2 ⟨max c 0 * max d 0, ?_⟩
  convert hQ.add_mem (hQ.smul_mem (le_max_right c 0) hd') (hQ.mul_self_mul_mem b hc') using 1
  rw [Algebra.smul_def, map_mul]
  ring

/-- The bounded elements of a quadratic module, as a subalgebra (Schmüdgen, Lemma 12.7 (i)). -/
def boundedSubalgebra : Subalgebra ℝ A where
  carrier := boundedElements Q
  mul_mem' := hQ.mul_mem_boundedElements
  add_mem' := add_mem_boundedElements (fun _ _ => hQ.add_mem)
  algebraMap_mem' := algebraMap_mem_boundedElements (fun _ => hQ.algebraMap_mem)

@[simp]
theorem coe_boundedSubalgebra : (hQ.boundedSubalgebra : Set A) = boundedElements Q :=
  (rfl)

@[simp]
theorem mem_boundedSubalgebra {a : A} : a ∈ hQ.boundedSubalgebra ↔ a ∈ boundedElements Q :=
  Iff.rfl

end IsQuadraticModule

namespace IsPreprime

variable {S : Set A} (hS : IsPreprime S)
include hS

theorem zero_mem : (0 : A) ∈ S := by
  simpa using hS.algebraMap_mem le_rfl

theorem one_mem : (1 : A) ∈ S := by
  simpa using hS.algebraMap_mem zero_le_one

/-- A preprime is closed under multiplication by nonnegative reals. -/
theorem smul_mem {c : ℝ} (hc : 0 ≤ c) {a : A} (ha : a ∈ S) : c • a ∈ S := by
  rw [Algebra.smul_def]; exact hS.mul_mem (hS.algebraMap_mem hc) ha

/-- A preprime as a pointed convex cone. -/
def toPointedCone : PointedCone ℝ A where
  carrier := S
  add_mem' := hS.add_mem
  zero_mem' := hS.zero_mem
  smul_mem' c _ ha := by
    rw [← Nonneg.coe_smul]
    exact hS.smul_mem c.val_nonneg ha

@[simp]
theorem coe_toPointedCone : (hS.toPointedCone : Set A) = S :=
  (rfl)

@[simp]
theorem mem_toPointedCone {a : A} : a ∈ hS.toPointedCone ↔ a ∈ S :=
  Iff.rfl

/-- A preprime as a subalgebra over `ℝ≥0`, for the `ℝ≥0`-algebra structure that `A` inherits
from `ℝ`. -/
def toSubalgebra : Subalgebra ℝ≥0 A where
  carrier := S
  mul_mem' := hS.mul_mem
  add_mem' := hS.add_mem
  algebraMap_mem' r := by
    simpa only [IsScalarTower.algebraMap_apply ℝ≥0 ℝ A, NNReal.algebraMap_eq_coe] using
      hS.algebraMap_mem r.coe_nonneg

@[simp]
theorem coe_toSubalgebra : (hS.toSubalgebra : Set A) = S :=
  (rfl)

@[simp]
theorem mem_toSubalgebra {a : A} : a ∈ hS.toSubalgebra ↔ a ∈ S :=
  Iff.rfl

/-- The bounded elements of a preprime are closed under multiplication (Schmüdgen, p. 287):
`cd ± ab = ((c + a)(d ± b) + (c - a)(d ∓ b)) / 2`. -/
theorem mul_mem_boundedElements {a b : A} (ha : a ∈ boundedElements S)
    (hb : b ∈ boundedElements S) : a * b ∈ boundedElements S := by
  obtain ⟨c, hc₁, hc₂⟩ := ha
  obtain ⟨d, hd₁, hd₂⟩ := hb
  have e : algebraMap ℝ A 2⁻¹ * 2 = 1 := by
    simpa only [map_ofNat] using
      map_mul_eq_one (algebraMap ℝ A) (inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0))
  refine ⟨c * d, ?_, ?_⟩
  · convert hS.smul_mem (inv_nonneg.2 zero_le_two)
      (hS.add_mem (hS.mul_mem hc₂ hd₁) (hS.mul_mem hc₁ hd₂)) using 1
    rw [Algebra.smul_def, map_mul]
    linear_combination (a * b - algebraMap ℝ A c * algebraMap ℝ A d) * e
  · convert hS.smul_mem (inv_nonneg.2 zero_le_two)
      (hS.add_mem (hS.mul_mem hc₂ hd₂) (hS.mul_mem hc₁ hd₁)) using 1
    rw [Algebra.smul_def, map_mul]
    linear_combination (-(a * b) - algebraMap ℝ A c * algebraMap ℝ A d) * e

/-- The bounded elements of a preprime, as a subalgebra (Schmüdgen, Lemma 12.7 (i)). -/
def boundedSubalgebra : Subalgebra ℝ A where
  carrier := boundedElements S
  mul_mem' := hS.mul_mem_boundedElements
  add_mem' := add_mem_boundedElements (fun _ _ => hS.add_mem)
  algebraMap_mem' := algebraMap_mem_boundedElements (fun _ => hS.algebraMap_mem)

@[simp]
theorem coe_boundedSubalgebra : (hS.boundedSubalgebra : Set A) = boundedElements S :=
  (rfl)

@[simp]
theorem mem_boundedSubalgebra {a : A} : a ∈ hS.boundedSubalgebra ↔ a ∈ boundedElements S :=
  Iff.rfl

end IsPreprime

/-- The sums of squares of `A` form a preprime. -/
theorem isPreprime_setOf_isSumSq : IsPreprime {a : A | IsSumSq a} where
  algebraMap_mem {c} hc := by
    simpa [← map_mul, Real.mul_self_sqrt hc] using IsSumSq.mul_self (algebraMap ℝ A √c)
  add_mem := IsSumSq.add
  mul_mem := IsSumSq.mul

/-- **The bounded elements form a subalgebra** (Schmüdgen, Lemma 12.7 (i)): for a quadratic module
or a preprime `Q`, `boundedElements Q` is the carrier of a unital subalgebra. -/
theorem exists_subalgebra_eq_boundedElements {Q : Set A}
    (hQ : IsQuadraticModule Q ∨ IsPreprime Q) :
    ∃ S : Subalgebra ℝ A, (S : Set A) = boundedElements Q :=
  hQ.elim (fun hQ ↦ ⟨hQ.boundedSubalgebra, hQ.coe_boundedSubalgebra⟩)
    fun hQ ↦ ⟨hQ.boundedSubalgebra, hQ.coe_boundedSubalgebra⟩

/-- **Preprimes are `ℝ≥0`-subalgebras**: `S` is a preprime exactly when it is the carrier of a
subalgebra of `A` over `ℝ≥0`, for the `ℝ≥0`-algebra structure that `A` inherits from `ℝ`. -/
theorem isPreprime_iff {S : Set A} : IsPreprime S ↔ ∃ T : Subalgebra ℝ≥0 A, (T : Set A) = S := by
  constructor
  · exact fun hS ↦ ⟨hS.toSubalgebra, hS.coe_toSubalgebra⟩
  · rintro ⟨T, rfl⟩
    refine ⟨fun {c} hc => ?_, T.add_mem, T.mul_mem⟩
    simpa only [SetLike.mem_coe, IsScalarTower.algebraMap_apply ℝ≥0 ℝ A, NNReal.algebraMap_eq_coe,
      Real.coe_toNNReal c hc] using T.algebraMap_mem c.toNNReal

/-- A quadratic module or a preprime is Archimedean as soon as it bounds a set of algebra
generators of `A` (Schmüdgen, proof of Corollary 12.8). -/
theorem isArchimedeanCone_of_adjoin_eq_top {Q : Set A} (hQ : IsQuadraticModule Q ∨ IsPreprime Q)
    {s : Set A} (hs : Algebra.adjoin ℝ s = ⊤) (hsQ : s ⊆ boundedElements Q) :
    IsArchimedeanCone Q := by
  obtain ⟨S, hS⟩ := exists_subalgebra_eq_boundedElements hQ
  have htop := Algebra.adjoin_le (hS ▸ hsQ : s ⊆ S)
  rw [hs, top_le_iff] at htop
  intro a
  obtain ⟨c, hc, -⟩ : a ∈ boundedElements Q := by
    rw [← hS, SetLike.mem_coe, htop]
    exact Algebra.mem_top
  exact ⟨c, hc⟩

/-- **The Archimedean property is detected by generators** (Schmüdgen, Corollary 12.8): if the
elements `x i` generate `A` as a real algebra, a quadratic module `Q` is Archimedean exactly when
for each `i` some `c - (x i)² ∈ Q`. -/
theorem IsQuadraticModule.isArchimedeanCone_iff_forall_sub_sq_mem {Q : Set A}
    (hQ : IsQuadraticModule Q) {ι : Type*} {x : ι → A}
    (hx : Algebra.adjoin ℝ (Set.range x) = ⊤) :
    IsArchimedeanCone Q ↔ ∀ i, ∃ c : ℝ, algebraMap ℝ A c - x i ^ 2 ∈ Q := by
  have hb := isArchimedeanCone_iff_boundedElements_eq_univ (Q := Q) (fun _ => hQ.algebraMap_mem)
    (fun _ _ => hQ.add_mem)
  refine ⟨fun h i => hQ.mem_boundedElements_iff.1 (hb.1 h ▸ Set.mem_univ _), fun h => ?_⟩
  refine isArchimedeanCone_of_adjoin_eq_top (Or.inl hQ) hx ?_
  rintro _ ⟨i, rfl⟩
  exact hQ.mem_boundedElements_iff.2 (h i)

/-- **The Archimedean property from one sum of squares** (Schmüdgen, Corollary 12.8): if finitely
many elements `x i` generate `A` as a real algebra, a quadratic module `Q` is Archimedean exactly
when `c - ∑ i, (x i)² ∈ Q` for some real `c`. -/
theorem IsQuadraticModule.isArchimedeanCone_iff_exists_sub_sum_sq_mem {Q : Set A}
    (hQ : IsQuadraticModule Q) {ι : Type*} [Fintype ι] {x : ι → A}
    (hx : Algebra.adjoin ℝ (Set.range x) = ⊤) :
    IsArchimedeanCone Q ↔ ∃ c : ℝ, algebraMap ℝ A c - ∑ i, x i ^ 2 ∈ Q := by
  classical
  refine ⟨fun h => isArchimedeanCone_def.1 h _, fun ⟨c, hc⟩ =>
    (hQ.isArchimedeanCone_iff_forall_sub_sq_mem hx).2 fun i => ⟨c, ?_⟩⟩
  -- `c - xᵢ² = (c - ∑ xⱼ²) + ∑_{j ≠ i} xⱼ²`.
  convert hQ.add_mem hc (hQ.mem_of_isSumSq
    (IsSumSq.sum_sq (Finset.univ.erase i) fun j => x j)) using 1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  ring

end TauCeti
