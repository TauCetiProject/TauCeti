/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.Ring.SumsOfSquares
public import Mathlib.Algebra.Order.Nonneg.Module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Geometry.Convex.Cone.Pointed
import Mathlib.Tactic.NoncommRing

/-! # Quadratic modules, preprimes and bounded elements

Let `A` be a commutative ring. A *quadratic module* of `A` is a subset containing `1` that is
closed under addition and under multiplication by squares. When `A` is an `ℝ`-algebra, a
*preprime* (a "semiring" in Schmüdgen's terminology) is a subset containing the nonnegative
scalars that is closed under addition and multiplication. These are the cones of the Archimedean
Positivstellensätze of Putinar and Handelman, and both are pointed convex cones containing `1`.

An element `a` is *bounded* with respect to a subset `Q` when `c - a` and `c + a` lie in `Q` for
some real `c`, and `Q` is *Archimedean* when `c - a ∈ Q` for every `a` and some `c`. The main
result is that the bounded elements of a quadratic module or of a preprime form a unital
subalgebra. Consequently such a cone is Archimedean as soon as it bounds a set of algebra
generators, which reduces the Archimedean property to finitely many checks for finitely
generated algebras such as polynomial rings.

## Main definitions

* `TauCeti.IsQuadraticModule`: quadratic modules.
* `TauCeti.IsPreprime`: preprimes.
* `TauCeti.IsArchimedeanCone`: the Archimedean property.
* `TauCeti.boundedElements`: the bounded elements `A_b(Q)`.
* `PointedCone.boundedSubmodule`: the bounded elements of a pointed cone, as a submodule.
* `TauCeti.IsQuadraticModule.boundedSubalgebra`, `TauCeti.IsPreprime.boundedSubalgebra`: the
  bounded elements of a quadratic module or of a preprime, as a subalgebra.

## Main results

* `TauCeti.IsQuadraticModule.mem_boundedElements_iff`: for a quadratic module, `a` is bounded
  exactly when `c - a * a ∈ Q` for some real `c`.
* `TauCeti.exists_subalgebra_eq_boundedElements`: the bounded elements of a quadratic module or
  of a preprime are the carrier of a subalgebra.
* `TauCeti.isArchimedeanCone_of_adjoin_eq_top`: a quadratic module or a preprime that bounds a
  set of algebra generators is Archimedean.
* `PointedCone.isArchimedeanCone_iff_boundedElements_eq_univ`: a pointed cone containing `1` is
  Archimedean exactly when every element is bounded.
* `TauCeti.isPreprime_iff_exists_subalgebra`: preprimes are the carriers of the
  `ℝ≥0`-subalgebras of `A`.

## References

* K. Schmüdgen, *The Moment Problem*, Graduate Texts in Mathematics 277, Springer, 2017:
  Definitions 12.1 and 12.5, Lemmas 12.6 and 12.7.
-/

public section

open scoped NNReal

namespace TauCeti

/-! ### Quadratic modules and preprimes -/

section CommSemiring

variable {A : Type*} [CommSemiring A]

/-- A quadratic module of `A` (Schmüdgen, Definition 12.1): a subset containing `1` and closed
under addition and under multiplication by squares. -/
structure IsQuadraticModule (Q : Set A) : Prop where
  one_mem : (1 : A) ∈ Q
  add_mem {a b : A} : a ∈ Q → b ∈ Q → a + b ∈ Q
  mul_self_mul_mem (a : A) {q : A} : q ∈ Q → a * a * q ∈ Q

namespace IsQuadraticModule

variable {Q : Set A} (hQ : IsQuadraticModule Q)
include hQ

theorem zero_mem : (0 : A) ∈ Q := by
  simpa using hQ.mul_self_mul_mem 0 hQ.one_mem

theorem mul_self_mem (a : A) : a * a ∈ Q := by
  simpa using hQ.mul_self_mul_mem a hQ.one_mem

/-- A quadratic module contains every sum of squares. -/
theorem isSumSq_mem {a : A} (ha : IsSumSq a) : a ∈ Q := by
  induction ha with
  | zero => exact hQ.zero_mem
  | sq_add a _ ih => exact hQ.add_mem (hQ.mul_self_mem a) ih

end IsQuadraticModule

/-- The sums of squares of `A` form a quadratic module, the smallest one. -/
theorem isQuadraticModule_setOf_isSumSq : IsQuadraticModule {a : A | IsSumSq a} where
  one_mem := IsSumSq.one
  add_mem := IsSumSq.add
  mul_self_mul_mem a _ hq := (IsSumSq.mul_self a).mul hq

variable [Algebra ℝ A]

namespace IsQuadraticModule

variable {Q : Set A} (hQ : IsQuadraticModule Q)
include hQ

/-- A quadratic module of an `ℝ`-algebra is closed under multiplication by nonnegative scalars,
since these are squares. -/
theorem smul_mem {c : ℝ} (hc : 0 ≤ c) {q : A} (hq : q ∈ Q) : c • q ∈ Q := by
  have h := hQ.mul_self_mul_mem (algebraMap ℝ A √c) hq
  rwa [← map_mul, Real.mul_self_sqrt hc, ← Algebra.smul_def] at h

theorem algebraMap_mem {c : ℝ} (hc : 0 ≤ c) : algebraMap ℝ A c ∈ Q := by
  simpa [Algebra.algebraMap_eq_smul_one] using hQ.smul_mem hc hQ.one_mem

/-- A quadratic module of an `ℝ`-algebra, as a pointed convex cone. -/
def toPointedCone : PointedCone ℝ A where
  carrier := Q
  add_mem' := hQ.add_mem
  zero_mem' := hQ.zero_mem
  smul_mem' c _ hq := by
    rw [← Nonneg.coe_smul]
    exact hQ.smul_mem c.property hq

@[simp]
theorem coe_toPointedCone : (hQ.toPointedCone : Set A) = Q :=
  (rfl)

@[simp]
theorem mem_toPointedCone {a : A} : a ∈ hQ.toPointedCone ↔ a ∈ Q :=
  Iff.rfl

end IsQuadraticModule

end CommSemiring

section Semiring

variable {A : Type*} [Semiring A] [Algebra ℝ A]

/-- A preprime of `A`, called a semiring by Schmüdgen (Definition 12.1): a subset containing the
nonnegative scalars and closed under addition and multiplication. -/
structure IsPreprime (S : Set A) : Prop where
  algebraMap_mem {c : ℝ} : 0 ≤ c → algebraMap ℝ A c ∈ S
  add_mem {a b : A} : a ∈ S → b ∈ S → a + b ∈ S
  mul_mem {a b : A} : a ∈ S → b ∈ S → a * b ∈ S

namespace IsPreprime

variable {S : Set A} (hS : IsPreprime S)
include hS

theorem zero_mem : (0 : A) ∈ S := by
  simpa using hS.algebraMap_mem le_rfl

theorem one_mem : (1 : A) ∈ S := by
  simpa using hS.algebraMap_mem zero_le_one

theorem smul_mem {c : ℝ} (hc : 0 ≤ c) {a : A} (ha : a ∈ S) : c • a ∈ S := by
  rw [Algebra.smul_def]
  exact hS.mul_mem (hS.algebraMap_mem hc) ha

/-- A preprime as a pointed convex cone. -/
def toPointedCone : PointedCone ℝ A where
  carrier := S
  add_mem' := hS.add_mem
  zero_mem' := hS.zero_mem
  smul_mem' c _ ha := by
    rw [← Nonneg.coe_smul]
    exact hS.smul_mem c.property ha

@[simp]
theorem coe_toPointedCone : (hS.toPointedCone : Set A) = S :=
  (rfl)

@[simp]
theorem mem_toPointedCone {a : A} : a ∈ hS.toPointedCone ↔ a ∈ S :=
  Iff.rfl

/-- A preprime as an `ℝ≥0`-subalgebra of `A`. -/
def toSubalgebra : Subalgebra ℝ≥0 A where
  carrier := S
  mul_mem' := hS.mul_mem
  add_mem' := hS.add_mem
  algebraMap_mem' c := hS.algebraMap_mem c.property

@[simp]
theorem coe_toSubalgebra : (hS.toSubalgebra : Set A) = S :=
  (rfl)

@[simp]
theorem mem_toSubalgebra {a : A} : a ∈ hS.toSubalgebra ↔ a ∈ S :=
  Iff.rfl

end IsPreprime

/-- Preprimes of `A` are exactly the carriers of `ℝ≥0`-subalgebras of `A`, for the
`ℝ≥0`-algebra structure that `A` inherits from `ℝ`. -/
theorem isPreprime_iff_exists_subalgebra {S : Set A} :
    IsPreprime S ↔ ∃ T : Subalgebra ℝ≥0 A, (T : Set A) = S := by
  refine ⟨fun hS ↦ ⟨hS.toSubalgebra, hS.coe_toSubalgebra⟩, ?_⟩
  rintro ⟨T, rfl⟩
  exact ⟨fun hc ↦ T.algebraMap_mem (⟨_, hc⟩ : ℝ≥0), T.add_mem, T.mul_mem⟩

end Semiring

/-- The sums of squares of `A` form a preprime. -/
theorem isPreprime_setOf_isSumSq {A : Type*} [CommSemiring A] [Algebra ℝ A] :
    IsPreprime {a : A | IsSumSq a} where
  algebraMap_mem {c} hc := by
    simpa [← map_mul, Real.mul_self_sqrt hc] using IsSumSq.mul_self (algebraMap ℝ A √c)
  add_mem := IsSumSq.add
  mul_mem := IsSumSq.mul

/-! ### The Archimedean property and bounded elements -/

section Ring

variable {A : Type*} [Ring A] [Algebra ℝ A]

/-- A subset `Q` of `A` is Archimedean when every element lies below a scalar: `c - a ∈ Q` for
some real `c` (Schmüdgen, Definition 12.5). -/
def IsArchimedeanCone (Q : Set A) : Prop :=
  ∀ a : A, ∃ c : ℝ, algebraMap ℝ A c - a ∈ Q

theorem isArchimedeanCone_def {Q : Set A} :
    IsArchimedeanCone Q ↔ ∀ a : A, ∃ c : ℝ, algebraMap ℝ A c - a ∈ Q :=
  Iff.rfl

/-- The bounded elements `A_b(Q)` of a subset `Q`: the elements `a` with `c - a ∈ Q` and
`c + a ∈ Q` for some real `c` (Schmüdgen, Definition 12.5). -/
def boundedElements (Q : Set A) : Set A :=
  {a | ∃ c : ℝ, algebraMap ℝ A c - a ∈ Q ∧ algebraMap ℝ A c + a ∈ Q}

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

@[simp]
theorem neg_mem_boundedElements_iff {Q : Set A} {a : A} :
    -a ∈ boundedElements Q ↔ a ∈ boundedElements Q :=
  ⟨fun h ↦ neg_neg a ▸ neg_mem_boundedElements h, neg_mem_boundedElements⟩

end Ring

end TauCeti

/-! ### Bounded elements of a pointed cone -/

namespace PointedCone

open TauCeti

variable {A : Type*} [Ring A] [Algebra ℝ A] {C : PointedCone ℝ A}

/-- A pointed cone containing `1` contains the nonnegative scalars. -/
theorem algebraMap_mem (h1 : (1 : A) ∈ C) {c : ℝ} (hc : 0 ≤ c) : algebraMap ℝ A c ∈ C := by
  simpa [Algebra.algebraMap_eq_smul_one] using C.smul_mem hc h1

/-- Enlarging the scalar keeps `c - a` in a pointed cone containing `1`. -/
theorem algebraMap_sub_mem_of_le (h1 : (1 : A) ∈ C) {a : A} {c d : ℝ}
    (ha : algebraMap ℝ A c - a ∈ C) (hcd : c ≤ d) : algebraMap ℝ A d - a ∈ C := by
  have := C.add_mem (algebraMap_mem h1 (sub_nonneg.2 hcd)) ha
  rwa [map_sub, sub_add_sub_cancel] at this

/-- Enlarging the scalar keeps `c + a` in a pointed cone containing `1`. -/
theorem algebraMap_add_mem_of_le (h1 : (1 : A) ∈ C) {a : A} {c d : ℝ}
    (ha : algebraMap ℝ A c + a ∈ C) (hcd : c ≤ d) : algebraMap ℝ A d + a ∈ C := by
  simpa using algebraMap_sub_mem_of_le (a := -a) h1 (by simpa using ha) hcd

theorem algebraMap_mem_boundedElements (h1 : (1 : A) ∈ C) (r : ℝ) :
    algebraMap ℝ A r ∈ boundedElements (C : Set A) :=
  ⟨|r|, by simpa [← map_sub] using algebraMap_mem h1 (sub_nonneg.2 (le_abs_self r)),
    by simpa [← map_add] using algebraMap_mem h1 (neg_le_iff_add_nonneg'.1 (neg_abs_le r))⟩

theorem add_mem_boundedElements {a b : A} (ha : a ∈ boundedElements (C : Set A))
    (hb : b ∈ boundedElements (C : Set A)) : a + b ∈ boundedElements (C : Set A) := by
  obtain ⟨c, hc₁, hc₂⟩ := ha
  obtain ⟨d, hd₁, hd₂⟩ := hb
  refine ⟨c + d, ?_, ?_⟩ <;> rw [SetLike.mem_coe, map_add]
  · convert C.add_mem hc₁ hd₁ using 1; abel
  · convert C.add_mem hc₂ hd₂ using 1; abel

theorem smul_mem_boundedElements (r : ℝ) {a : A} (ha : a ∈ boundedElements (C : Set A)) :
    r • a ∈ boundedElements (C : Set A) := by
  wlog hr : 0 ≤ r generalizing r
  · simpa [neg_smul] using neg_mem_boundedElements (this (-r) (by linarith))
  obtain ⟨c, hc₁, hc₂⟩ := ha
  refine ⟨r * c, ?_, ?_⟩ <;> rw [SetLike.mem_coe, map_mul, ← Algebra.smul_def]
  · simpa [smul_sub] using C.smul_mem hr hc₁
  · simpa [smul_add] using C.smul_mem hr hc₂

variable (C) in
/-- The bounded elements of a pointed cone, as a real subspace. -/
def boundedSubmodule : Submodule ℝ A where
  carrier := boundedElements (C : Set A)
  add_mem' := add_mem_boundedElements
  zero_mem' := ⟨0, by simp, by simp⟩
  smul_mem' := smul_mem_boundedElements

variable (C) in
@[simp]
theorem coe_boundedSubmodule : (C.boundedSubmodule : Set A) = boundedElements (C : Set A) :=
  (rfl)

@[simp]
theorem mem_boundedSubmodule {a : A} : a ∈ C.boundedSubmodule ↔ a ∈ boundedElements (C : Set A) :=
  Iff.rfl

/-- A pointed cone containing `1` is Archimedean exactly when every element is bounded. -/
theorem isArchimedeanCone_iff_boundedElements_eq_univ (h1 : (1 : A) ∈ C) :
    IsArchimedeanCone (C : Set A) ↔ boundedElements (C : Set A) = Set.univ := by
  refine ⟨fun hC ↦ Set.eq_univ_of_forall fun a ↦ ?_, fun hC a ↦ ?_⟩
  · obtain ⟨c, hc⟩ := hC a
    obtain ⟨d, hd⟩ := hC (-a)
    rw [sub_neg_eq_add] at hd
    exact ⟨max c d, algebraMap_sub_mem_of_le h1 hc (le_max_left c d),
      algebraMap_add_mem_of_le h1 hd (le_max_right c d)⟩
  · obtain ⟨c, hc, -⟩ := hC ▸ Set.mem_univ a
    exact ⟨c, hc⟩

end PointedCone

namespace TauCeti

section CommRing

variable {A : Type*} [CommRing A] [Algebra ℝ A]

/-! ### Bounded elements of quadratic modules -/

namespace IsQuadraticModule

variable {Q : Set A} (hQ : IsQuadraticModule Q)
include hQ

omit hQ in
/-- The identity `2 l (c - a²) = (l + a)² (l - a) + (l - a)² (l + a)` with `c = l²`. -/
private theorem two_mul_sub_mul_self (l : ℝ) (a : A) :
    (algebraMap ℝ A l + a) * (algebraMap ℝ A l + a) * (algebraMap ℝ A l - a) +
        (algebraMap ℝ A l - a) * (algebraMap ℝ A l - a) * (algebraMap ℝ A l + a) =
      (2 * l) • (algebraMap ℝ A (l * l) - a * a) := by
  rw [Algebra.smul_def, map_mul, map_mul, map_ofNat]
  ring

/-- An element `a` is bounded with respect to a quadratic module exactly when `c - a * a` lies in
it for some real `c` (Schmüdgen, Lemma 12.6). -/
theorem mem_boundedElements_iff {a : A} :
    a ∈ boundedElements Q ↔ ∃ c : ℝ, algebraMap ℝ A c - a * a ∈ Q := by
  have h1 := hQ.mem_toPointedCone.2 hQ.one_mem
  constructor
  · rintro ⟨c, hc₁, hc₂⟩
    -- With `l = max c 1 > 0`, `l² - a² = ((l + a)² (l - a) + (l - a)² (l + a)) / (2 l)`.
    set l := max c 1
    have hl : 0 < l := lt_of_lt_of_le one_pos (le_max_right c 1)
    have h₁ : algebraMap ℝ A l - a ∈ Q := hQ.mem_toPointedCone.1 <|
      PointedCone.algebraMap_sub_mem_of_le h1 (hQ.mem_toPointedCone.2 hc₁) (le_max_left c 1)
    have h₂ : algebraMap ℝ A l + a ∈ Q := hQ.mem_toPointedCone.1 <|
      PointedCone.algebraMap_add_mem_of_le h1 (hQ.mem_toPointedCone.2 hc₂) (le_max_left c 1)
    refine ⟨l * l, ?_⟩
    have h := hQ.smul_mem (inv_nonneg.2 (mul_nonneg zero_le_two hl.le))
      (hQ.add_mem (hQ.mul_self_mul_mem (algebraMap ℝ A l + a) h₁)
        (hQ.mul_self_mul_mem (algebraMap ℝ A l - a) h₂))
    rwa [two_mul_sub_mul_self, inv_smul_smul₀ (by positivity)] at h
  · rintro ⟨c, hc⟩
    -- With `l = max c 1`, `l ± a = ((l ± a)² + (l² - a²)) / (2 l)`.
    set l := max c 1
    have hl : 0 < l := lt_of_lt_of_le one_pos (le_max_right c 1)
    have h : algebraMap ℝ A (l * l) - a * a ∈ Q := hQ.mem_toPointedCone.1 <|
      PointedCone.algebraMap_sub_mem_of_le h1 (hQ.mem_toPointedCone.2 hc)
        (le_trans (le_max_left c 1) (le_mul_of_one_le_left hl.le (le_max_right c 1)))
    have key (b : A) (hb : b * b = a * a) : algebraMap ℝ A l + b ∈ Q := by
      have e : (algebraMap ℝ A l + b) * (algebraMap ℝ A l + b) +
          (algebraMap ℝ A (l * l) - a * a) = (2 * l) • (algebraMap ℝ A l + b) := by
        rw [Algebra.smul_def, map_mul, map_mul, map_ofNat, ← hb]
        ring
      have h' := hQ.smul_mem (inv_nonneg.2 (mul_nonneg zero_le_two hl.le))
        (hQ.add_mem (hQ.mul_self_mem (algebraMap ℝ A l + b)) h)
      rwa [e, inv_smul_smul₀ (by positivity)] at h'
    refine ⟨l, ?_, key a rfl⟩
    simpa [sub_eq_add_neg] using key (-a) (neg_mul_neg a a)

theorem mul_self_mem_boundedElements {a : A} (ha : a ∈ boundedElements Q) :
    a * a ∈ boundedElements Q := by
  obtain ⟨c, hc⟩ := hQ.mem_boundedElements_iff.1 ha
  have h1 := hQ.mem_toPointedCone.2 hQ.one_mem
  refine ⟨max c 0, hQ.mem_toPointedCone.1 <|
    PointedCone.algebraMap_sub_mem_of_le h1 (hQ.mem_toPointedCone.2 hc) (le_max_left c 0), ?_⟩
  exact hQ.add_mem (hQ.algebraMap_mem (le_max_right c 0)) (hQ.mul_self_mem a)

/-- The bounded elements of a quadratic module are closed under multiplication, by
`4 a b = (a + b)² - (a - b)²` (Schmüdgen, Lemma 12.7). -/
theorem mul_mem_boundedElements {a b : A} (ha : a ∈ boundedElements Q)
    (hb : b ∈ boundedElements Q) : a * b ∈ boundedElements Q := by
  obtain ⟨M, hM⟩ : ∃ M : Submodule ℝ A, (M : Set A) = boundedElements Q :=
    ⟨hQ.toPointedCone.boundedSubmodule, by simp⟩
  have hsq (x : A) (hx : x ∈ M) : x * x ∈ M := by
    rw [← SetLike.mem_coe, hM] at hx ⊢
    exact hQ.mul_self_mem_boundedElements hx
  have hab : a * b = (4⁻¹ : ℝ) • ((a + b) * (a + b) - (a - b) * (a - b)) := by
    rw [eq_inv_smul_iff₀ (by norm_num), Algebra.smul_def, map_ofNat]
    ring
  rw [← hM, SetLike.mem_coe] at ha hb ⊢
  rw [hab]
  exact M.smul_mem _ (M.sub_mem (hsq _ (M.add_mem ha hb)) (hsq _ (M.sub_mem ha hb)))

/-- The bounded elements of a quadratic module, as a subalgebra (Schmüdgen, Lemma 12.7). -/
def boundedSubalgebra : Subalgebra ℝ A where
  carrier := boundedElements Q
  mul_mem' := hQ.mul_mem_boundedElements
  add_mem' ha hb := by
    simpa using PointedCone.add_mem_boundedElements (C := hQ.toPointedCone)
      (by simpa using ha) (by simpa using hb)
  algebraMap_mem' r := by
    simpa using PointedCone.algebraMap_mem_boundedElements (hQ.mem_toPointedCone.2 hQ.one_mem) r

@[simp]
theorem coe_boundedSubalgebra : (hQ.boundedSubalgebra : Set A) = boundedElements Q :=
  (rfl)

@[simp]
theorem mem_boundedSubalgebra {a : A} : a ∈ hQ.boundedSubalgebra ↔ a ∈ boundedElements Q :=
  Iff.rfl

end IsQuadraticModule

end CommRing

/-! ### Preprimes -/

section Ring

variable {A : Type*} [Ring A] [Algebra ℝ A]

namespace IsPreprime

variable {S : Set A} (hS : IsPreprime S)
include hS

/-- The bounded elements of a preprime are closed under multiplication, by
`2 (c d ± a b) = (c ± a) (d + b) + (c ∓ a) (d - b)` (Schmüdgen, Lemma 12.7). -/
theorem mul_mem_boundedElements {a b : A} (ha : a ∈ boundedElements S)
    (hb : b ∈ boundedElements S) : a * b ∈ boundedElements S := by
  obtain ⟨c, hc₁, hc₂⟩ := ha
  obtain ⟨d, hd₁, hd₂⟩ := hb
  have half {x : A} (hx : (2 : ℝ) • x ∈ S) : x ∈ S := by
    simpa [smul_smul] using hS.smul_mem (inv_nonneg.2 zero_le_two) hx
  refine ⟨c * d, half ?_, half ?_⟩ <;> rw [Algebra.smul_def, map_mul, map_ofNat]
  · convert hS.add_mem (hS.mul_mem hc₂ hd₁) (hS.mul_mem hc₁ hd₂) using 1; noncomm_ring
  · convert hS.add_mem (hS.mul_mem hc₂ hd₂) (hS.mul_mem hc₁ hd₁) using 1; noncomm_ring

/-- The bounded elements of a preprime, as a subalgebra (Schmüdgen, Lemma 12.7). -/
def boundedSubalgebra : Subalgebra ℝ A where
  carrier := boundedElements S
  mul_mem' := hS.mul_mem_boundedElements
  add_mem' ha hb := by
    simpa using PointedCone.add_mem_boundedElements (C := hS.toPointedCone)
      (by simpa using ha) (by simpa using hb)
  algebraMap_mem' r := by
    simpa using PointedCone.algebraMap_mem_boundedElements (hS.mem_toPointedCone.2 hS.one_mem) r

@[simp]
theorem coe_boundedSubalgebra : (hS.boundedSubalgebra : Set A) = boundedElements S :=
  (rfl)

@[simp]
theorem mem_boundedSubalgebra {a : A} : a ∈ hS.boundedSubalgebra ↔ a ∈ boundedElements S :=
  Iff.rfl

end IsPreprime

end Ring

section CommRing

variable {A : Type*} [CommRing A] [Algebra ℝ A]

/-- The bounded elements of a quadratic module or of a preprime are the carrier of a unital
subalgebra (Schmüdgen, Lemma 12.7 (i)). -/
theorem exists_subalgebra_eq_boundedElements {Q : Set A}
    (hQ : IsQuadraticModule Q ∨ IsPreprime Q) :
    ∃ S : Subalgebra ℝ A, (S : Set A) = boundedElements Q :=
  hQ.elim (fun hQ ↦ ⟨hQ.boundedSubalgebra, hQ.coe_boundedSubalgebra⟩)
    fun hQ ↦ ⟨hQ.boundedSubalgebra, hQ.coe_boundedSubalgebra⟩

/-- A quadratic module or a preprime is Archimedean as soon as it bounds a set of algebra
generators of `A` (Schmüdgen, proof of Corollary 12.8). -/
theorem isArchimedeanCone_of_adjoin_eq_top {Q : Set A} (hQ : IsQuadraticModule Q ∨ IsPreprime Q)
    {s : Set A} (hs : Algebra.adjoin ℝ s = ⊤) (hsQ : s ⊆ boundedElements Q) :
    IsArchimedeanCone Q := by
  obtain ⟨S, hS⟩ := exists_subalgebra_eq_boundedElements hQ
  have htop := Algebra.adjoin_le (hS ▸ hsQ : s ⊆ S)
  rw [hs, top_le_iff] at htop
  intro a
  have ha : a ∈ (S : Set A) := by simp [htop]
  rw [hS] at ha
  obtain ⟨c, hc, -⟩ := ha
  exact ⟨c, hc⟩

end CommRing

end TauCeti
