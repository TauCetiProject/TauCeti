/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Exact.BaseChange
public import TauCeti.CategoryTheory.Exact.Biproduct
public import TauCeti.CategoryTheory.Exact.Functor
public import TauCeti.CategoryTheory.Exact.Split
public import TauCeti.CategoryTheory.ObjectProperty.FiniteProducts
public import Mathlib.CategoryTheory.ObjectProperty.ContainsZero
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
public import Mathlib.CategoryTheory.ObjectProperty.Small
import Mathlib.CategoryTheory.ObjectProperty.ColimitsClosure

/-!
# Finite resolutions in an exact category

Let `E` be an exact structure on an additive category `C` and let `P` be a property of objects
of `C`. A *finite `P`-resolution* of an object `X` is a finite chain of `E`-conflations

```text
K₁ ↪ Q₀ ↠ X,   K₂ ↪ Q₁ ↠ K₁,   …,   Kₙ ↪ Qₙ₋₁ ↠ Kₙ₋₁
```

whose resolving terms `Q₀, …, Qₙ₋₁` and whose last syzygy `Kₙ` all satisfy `P`. Equivalently, it
is a bounded exact augmented complex `0 → Kₙ → Qₙ₋₁ → ⋯ → Q₀ → X → 0` built from conflations.
`TauCeti.ExactStructure.FiniteResolution` records exactly that chain, as data, by recursion on
its length.

This file is the reusable resolution vocabulary in which the resolution theorem is stated. It
develops the operations a later Euler-class argument needs -- length, syzygies and truncation,
transport along an isomorphism, zero padding, and direct sums -- for an arbitrary object
property, before any projectivity hypothesis is available.

## Main definitions

* `TauCeti.ExactStructure.FiniteResolution E P X`: a finite `P`-resolution of `X`, as data.
* `TauCeti.ExactStructure.FiniteResolution.length`: the number of conflations in the chain.
* `TauCeti.ExactStructure.FiniteResolution.foldAlternating`: the alternating fold of a function on
  the objects satisfying `P` along a resolution, the common shape of the Euler-type invariants of
  a resolution.
* `TauCeti.ExactStructure.FiniteResolution.syzygy` and
  `TauCeti.ExactStructure.FiniteResolution.truncate`: the `n`-th syzygy of a resolution, and the
  resolution of it obtained by discarding the first `n` conflations.
* `TauCeti.ExactStructure.FiniteResolution.ofIso`: transport along an isomorphism of the resolved
  object.
* `TauCeti.ExactStructure.FiniteResolution.zeroPad` and
  `TauCeti.ExactStructure.FiniteResolution.pad`: lengthen a resolution by adjoining trivial
  conflations `0 ↪ Kₙ ↠ Kₙ` at its far end.
* `TauCeti.ExactStructure.FiniteResolution.biprod`: the componentwise direct sum of two
  resolutions.
* `TauCeti.ExactStructure.FiniteResolution.map`: the image of a resolution under a
  conflation-exact functor carrying `P` into `P'`, a finite `P'`-resolution of the image.
* `TauCeti.ExactStructure.admitsFiniteResolution`: the object property of admitting some finite
  `P`-resolution, the object-property presentation of the above data.
* `TauCeti.ExactStructure.admitsFiniteResolutionOfLengthLE`: the object property of admitting a
  finite `P`-resolution of length at most `n`.

## Main results

* `TauCeti.ExactStructure.FiniteResolution.syzygy_truncate` and
  `TauCeti.ExactStructure.FiniteResolution.syzygy_eq_syzygy_length_of_length_le`: truncating
  shifts the syzygies, and they stabilise at the last one past the length.
* `TauCeti.ExactStructure.FiniteResolution.prop_syzygy_length`: the last syzygy of a resolution
  satisfies `P`; more generally `TauCeti.ExactStructure.FiniteResolution.prop_syzygy` covers
  every index beyond the length.
* `TauCeti.ExactStructure.FiniteResolution.length_biprod`: a direct sum of resolutions has the
  larger of the two lengths, the shorter chain being padded against the longer one.
* `TauCeti.ExactStructure.exists_conflation_of_exists_finiteResolution_length_le_succ`: if `P`
  contains a zero object, a resolution of length at most `n + 1` yields a first conflation
  `K ↪ Q ↠ X` together with a resolution of `K` of length at most `n`; this is how an induction on
  the length peels off one step.
* `TauCeti.ExactStructure.exists_conflation_prop_X₂_admitsFiniteResolution_X₁`: if `P` contains a
  zero object, an object admitting a finite resolution has a conflation whose middle term satisfies
  `P` and whose kernel still admits a finite resolution.
* `TauCeti.ExactStructure.exists_finiteResolution_X₁_length_le_of_prop_X₃`: kernel closure for `P`
  preserves the resolution-length bound along a deflation onto an object satisfying `P`.
* `TauCeti.ExactStructure.admitsFiniteResolution_induction`: the object property of admitting a
  finite `P`-resolution is the smallest one containing `P` and closed under passing from the
  subobject of a conflation with resolving middle term to its quotient.
* `TauCeti.ExactStructure.admitsFiniteResolution_le_inverseImage`: a conflation-exact functor
  carrying `P` into `P'` carries objects of finite `P`-dimension to objects of finite
  `P'`-dimension; `TauCeti.ExactStructure.admitsFiniteResolutionOfLengthLE_le_inverseImage` is the
  version for dimension at most `n`.
* `TauCeti.ExactStructure.admitsFiniteResolutionOfLengthLE_succ_iff`: the recursive description of
  the objects of `P`-dimension at most `n + 1`, if `P` contains a zero object.
* `TauCeti.ExactStructure.iSup_admitsFiniteResolutionOfLengthLE`: the objects admitting a finite
  `P`-resolution are the union of the increasing sequence of those admitting one of length at most
  `n`.

## Implementation notes

The recursion is on the *deep* end of the chain: `TauCeti.ExactStructure.FiniteResolution.base`
is a resolution of length zero of an object already satisfying `P`, and
`TauCeti.ExactStructure.FiniteResolution.step` prepends one conflation `K ↪ Q ↠ X` to a
resolution of `K`. This is the presentation in which zero padding is the operation that rewrites
the `base` leaf. The conflations are stored by their two maps rather than as a
`CategoryTheory.ShortComplex`, so that the resolved object is a genuine index of the family and
`FiniteResolution E P X` never needs an equality of objects to be matched on.

Every operation is sealed behind its `@[simp]` equations, with two exceptions.
`TauCeti.ExactStructure.FiniteResolution.syzygy` is the type index of
`TauCeti.ExactStructure.FiniteResolution.truncate`, so the statements of the `truncate` equations
only typecheck when its body is exposed. `TauCeti.ExactStructure.FiniteResolution.map` is exposed
so that the terms of an image resolution reduce on constructors: the identification
`TauCeti.ExactStructure.FiniteResolution.termMapIso` of those terms with the images of the
original terms is defined by recursion along the resolution, and each of its cases only
typechecks when the image of a constructor unfolds to a constructor.

The closure hypotheses on `P` are Mathlib's object-property type classes, and are assumed only
where they are used: repleteness for `ofIso`, `CategoryTheory.ObjectProperty.ContainsZero` for
padding, and closure under binary products for direct sums, the last of these reaching
biproducts through
`CategoryTheory.ObjectProperty.prop_biprod_of_isClosedUnderBinaryProducts`. The
resolving-subcategory package,
which bundles these with extension closure and closure under kernels of deflations, is
downstream.

## References

* Charles A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter II, Section 7,
  where finite resolutions by a resolving subcategory and the resolution theorem are developed.
* Theo Bühler, *Exact categories*, Expositiones Mathematicae **28** (2010), 1--69, Sections
  11--12, for resolutions in a Quillen exact category.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits ZeroObject

universe w v v' u u'

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

namespace ExactStructure

variable (E : ExactStructure C)

/-- A finite `P`-resolution of an object `X` of an exact category: a finite chain of conflations

```text
K₁ ↪ Q₀ ↠ X,   K₂ ↪ Q₁ ↠ K₁,   …,   Kₙ ↪ Qₙ₋₁ ↠ Kₙ₋₁
```

whose resolving terms `Qᵢ` satisfy `P`, ending at a syzygy `Kₙ` which satisfies `P` as well.
The recursion is on the deep end: `base` is the empty chain, available when `X` already
satisfies `P`, and `step` prepends one conflation to a resolution of its subobject. -/
inductive FiniteResolution (E : ExactStructure C) (P : ObjectProperty C) : C → Type (max u v)
  /-- An object satisfying `P` is its own resolution, of length zero. -/
  | base {X : C} (hX : P X) : FiniteResolution E P X
  /-- Prepend a conflation `K ↪ Q ↠ X` with resolving term `Q` to a resolution of `K`. -/
  | step {K Q X : C} (hQ : P Q) (i : K ⟶ Q) (p : Q ⟶ X) (zero : i ≫ p = 0)
      (hp : E.Conflation (ShortComplex.mk i p zero)) (r : FiniteResolution E P K) :
      FiniteResolution E P X

namespace FiniteResolution

variable {E} {P : ObjectProperty C}

/-- The length of a resolution: the number of conflations in its chain. -/
def length : ∀ {X : C}, FiniteResolution E P X → ℕ
  | _, .base _ => 0
  | _, .step _ _ _ _ _ r => r.length + 1

@[simp] theorem length_base {X : C} (hX : P X) : (base (E := E) hX).length = 0 := (rfl)

@[simp] theorem length_step {K Q X : C} (hQ : P Q) (i : K ⟶ Q) (p : Q ⟶ X) (zero : i ≫ p = 0)
    (hp : E.Conflation (ShortComplex.mk i p zero)) (r : FiniteResolution E P K) :
    (step hQ i p zero hp r).length = r.length + 1 := (rfl)

/-- The alternating fold of `f` along a resolution: `f Q₀ - (f Q₁ - (⋯ - (f Qₙ₋₁ - f Kₙ)))`, where
`f` assigns an element of an additive group to every object satisfying `P`. When the values of `f`
commute, for instance when the group is commutative, this is the alternating sum
`f Q₀ - f Q₁ + ⋯ + (-1)ⁿ f Kₙ`.

This is the common shape of the Euler-type invariants of a finite resolution;
`TauCeti.ExactStructure.FiniteResolution.homEuler` is the alternating Hom dimension obtained
from it. -/
def foldAlternating {A : Type*} [AddGroup A] (f : ∀ Z : C, P Z → A) :
    ∀ {X : C}, FiniteResolution E P X → A
  | _, .base hX => f _ hX
  | _, .step (Q := Q) hQ _ _ _ _ r => f Q hQ - foldAlternating f r

@[simp] theorem foldAlternating_base {A : Type*} [AddGroup A] (f : ∀ Z : C, P Z → A) {X : C}
    (hX : P X) : (base (E := E) hX).foldAlternating f = f X hX := (rfl)

@[simp] theorem foldAlternating_step {A : Type*} [AddGroup A] (f : ∀ Z : C, P Z → A) {K Q X : C}
    (hQ : P Q) (i : K ⟶ Q) (p : Q ⟶ X) (zero : i ≫ p = 0)
    (hp : E.Conflation (ShortComplex.mk i p zero)) (r : FiniteResolution E P K) :
    (step hQ i p zero hp r).foldAlternating f = f Q hQ - r.foldAlternating f := (rfl)

/-- The `n`-th syzygy of a resolution of `X`: the object resolved by what is left after
discarding the first `n` conflations. It is `X` itself for `n = 0`, and it stabilises at the
last syzygy once `n` reaches the length. -/
@[expose] def syzygy : ∀ {X : C}, FiniteResolution E P X → ℕ → C
  | X, .base _, _ => X
  | X, .step _ _ _ _ _ _, 0 => X
  | _, .step _ _ _ _ _ r, n + 1 => r.syzygy n

@[simp] theorem syzygy_base {X : C} (hX : P X) (n : ℕ) :
    (base (E := E) hX).syzygy n = X := rfl

@[simp] theorem syzygy_zero {X : C} (r : FiniteResolution E P X) : r.syzygy 0 = X := by
  cases r <;> rfl

@[simp] theorem syzygy_step_succ {K Q X : C} (hQ : P Q) (i : K ⟶ Q) (p : Q ⟶ X)
    (zero : i ≫ p = 0) (hp : E.Conflation (ShortComplex.mk i p zero))
    (r : FiniteResolution E P K) (n : ℕ) :
    (step hQ i p zero hp r).syzygy (n + 1) = r.syzygy n := rfl

/-- The truncation of a resolution below degree `n`: the chain that remains after discarding the
first `n` conflations, a resolution of the `n`-th syzygy. -/
def truncate : ∀ {X : C} (r : FiniteResolution E P X) (n : ℕ),
    FiniteResolution E P (r.syzygy n)
  | _, .base hX, _ => .base hX
  | _, .step hQ i p zero hp r, 0 => .step hQ i p zero hp r
  | _, .step _ _ _ _ _ r, n + 1 => r.truncate n

@[simp] theorem truncate_base {X : C} (hX : P X) (n : ℕ) :
    (base (E := E) hX).truncate n = base hX := by
  cases n <;> rfl

@[simp] theorem truncate_step_zero {K Q X : C} (hQ : P Q) (i : K ⟶ Q) (p : Q ⟶ X)
    (zero : i ≫ p = 0) (hp : E.Conflation (ShortComplex.mk i p zero))
    (r : FiniteResolution E P K) :
    (step hQ i p zero hp r).truncate 0 = step hQ i p zero hp r := (rfl)

@[simp] theorem truncate_step_succ {K Q X : C} (hQ : P Q) (i : K ⟶ Q) (p : Q ⟶ X)
    (zero : i ≫ p = 0) (hp : E.Conflation (ShortComplex.mk i p zero))
    (r : FiniteResolution E P K) (n : ℕ) :
    (step hQ i p zero hp r).truncate (n + 1) = r.truncate n := (rfl)

/-- The syzygies of a truncation are the syzygies of the original chain, shifted. -/
@[simp] theorem syzygy_truncate {X : C} (r : FiniteResolution E P X) (n m : ℕ) :
    (r.truncate n).syzygy m = r.syzygy (n + m) := by
  induction r generalizing n with
  | base hX => simp
  | step hQ i p zero hp r ih =>
      cases n with
      | zero =>
          simp only [truncate_step_zero, Nat.zero_add]
          -- the two sides now differ only in the type index `(step … r).syzygy 0`, which is `X`
          rfl
      | succ n => simpa [Nat.succ_add] using ih n

@[simp] theorem length_truncate {X : C} (r : FiniteResolution E P X) (n : ℕ) :
    (r.truncate n).length = r.length - n := by
  induction r generalizing n with
  | base hX => cases n <;> simp
  | step hQ i p zero hp r ih =>
      cases n with
      | zero => rfl
      | succ n => simpa using ih n

/-- Once the index reaches the length, the syzygies stabilise at the last one. -/
theorem syzygy_eq_syzygy_length_of_length_le {X : C} (r : FiniteResolution E P X) {n : ℕ}
    (hn : r.length ≤ n) : r.syzygy n = r.syzygy r.length := by
  induction r generalizing n with
  | base hX => simp
  | step hQ i p zero hp r ih =>
      cases n with
      | zero => simp at hn
      | succ n => simpa using ih (by simpa using hn)

/-- Every syzygy of index at least the length satisfies `P`: the chain has run out. -/
theorem prop_syzygy {X : C} (r : FiniteResolution E P X) {n : ℕ} (hn : r.length ≤ n) :
    P (r.syzygy n) := by
  induction r generalizing n with
  | base hX => exact hX
  | step hQ i p zero hp r ih =>
      cases n with
      | zero => simp at hn
      | succ n => exact ih (by simpa using hn)

/-- The last syzygy of a resolution satisfies `P`. -/
theorem prop_syzygy_length {X : C} (r : FiniteResolution E P X) : P (r.syzygy r.length) :=
  r.prop_syzygy le_rfl

section Eq

variable {E' : ExactStructure C}

/-- Transport a resolution along an equality of exact structures. -/
def ofEq (h : E = E') {X : C} (r : FiniteResolution E P X) : FiniteResolution E' P X :=
  h ▸ r

/-- Transport along an equality of exact structures preserves the length. -/
@[simp] theorem length_ofEq (h : E = E') {X : C} (r : FiniteResolution E P X) :
    (ofEq h r).length = r.length := by
  subst h
  rfl

/-- Transport along an equality of exact structures preserves the alternating fold. -/
@[simp] theorem foldAlternating_ofEq {A : Type*} [AddGroup A] (f : ∀ Z : C, P Z → A)
    (h : E = E') {X : C} (r : FiniteResolution E P X) :
    (ofEq h r).foldAlternating f = r.foldAlternating f := by
  subst h
  rfl

end Eq

section Iso

variable [P.IsClosedUnderIsomorphisms]

/-- Transport a resolution along an isomorphism of the resolved object, for `P` closed under
isomorphisms. -/
def ofIso : ∀ {X Y : C}, (X ≅ Y) → FiniteResolution E P X → FiniteResolution E P Y
  | _, _, e, .base hX => .base (P.prop_of_iso e hX)
  | _, _, e, .step hQ i p zero hp r =>
      .step hQ i (p ≫ e.hom) (by rw [← Category.assoc, zero, zero_comp])
        (E.conflation_of_iso (S := ShortComplex.mk i p zero)
          (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) e (by simp) (by simp)) hp) r

@[simp] theorem ofIso_base {X Y : C} (e : X ≅ Y) (hX : P X) :
    ofIso (E := E) e (base hX) = base (P.prop_of_iso e hX) := by
  simp [ofIso]

@[simp] theorem ofIso_step {K Q X Y : C} (e : X ≅ Y) (hQ : P Q) (i : K ⟶ Q) (p : Q ⟶ X)
    (zero : i ≫ p = 0) (hp : E.Conflation (ShortComplex.mk i p zero))
    (r : FiniteResolution E P K) :
    ofIso e (step hQ i p zero hp r) =
      step hQ i (p ≫ e.hom) (by rw [← Category.assoc, zero, zero_comp])
        (E.conflation_of_iso (S := ShortComplex.mk i p zero)
          (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) e (by simp) (by simp)) hp) r := by
  simp [ofIso]

@[simp] theorem length_ofIso {X Y : C} (e : X ≅ Y) (r : FiniteResolution E P X) :
    (ofIso e r).length = r.length := by
  cases r <;> simp [ofIso]

end Iso

section Pad

variable [P.IsClosedUnderIsomorphisms] [P.ContainsZero]

/-- Lengthen a resolution by one, adjoining the trivial conflation `0 ↪ Kₙ ↠ Kₙ` at its last
syzygy, for `P` closed under isomorphisms and containing a zero object. -/
noncomputable def zeroPad :
    ∀ {X : C}, FiniteResolution E P X → FiniteResolution E P X
  | X, .base hX =>
      .step hX (0 : (0 : C) ⟶ X) (𝟙 X) (by simp) (E.conflation_zero_id X) (.base P.prop_zero)
  | _, .step hQ i p zero hp r => .step hQ i p zero hp r.zeroPad

@[simp] theorem zeroPad_base {X : C} (hX : P X) :
    (base (E := E) hX).zeroPad =
      step hX (0 : (0 : C) ⟶ X) (𝟙 X) (by simp) (E.conflation_zero_id X)
        (base P.prop_zero) := by
  simp [zeroPad]

@[simp] theorem zeroPad_step {K Q X : C} (hQ : P Q) (i : K ⟶ Q) (p : Q ⟶ X) (zero : i ≫ p = 0)
    (hp : E.Conflation (ShortComplex.mk i p zero)) (r : FiniteResolution E P K) :
    (step hQ i p zero hp r).zeroPad = step hQ i p zero hp r.zeroPad := by
  simp [zeroPad]

@[simp] theorem length_zeroPad {X : C} (r : FiniteResolution E P X) :
    r.zeroPad.length = r.length + 1 := by
  induction r with
  | base hX => simp [zeroPad]
  | step hQ i p zero hp r ih => simpa [zeroPad] using ih

/-- Zero padding does not change the syzygies in the original resolution. -/
@[simp] theorem syzygy_zeroPad_of_le_length {X : C} (r : FiniteResolution E P X) {n : ℕ}
    (hn : n ≤ r.length) : r.zeroPad.syzygy n = r.syzygy n := by
  induction r generalizing n with
  | base hX => simp_all
  | step hQ i p zero hp r ih =>
      cases n with
      | zero => simp
      | succ n => simpa using ih (by simpa using hn)

/-- After the original resolution ends, every syzygy of its zero padding is the zero object. -/
@[simp] theorem syzygy_zeroPad_of_length_lt {X : C} (r : FiniteResolution E P X) {n : ℕ}
    (hn : r.length < n) : r.zeroPad.syzygy n = (0 : C) := by
  induction r generalizing n with
  | base hX =>
      cases n with
      | zero => simp at hn
      | succ n => simp
  | step hQ i p zero hp r ih =>
      cases n with
      | zero => simp at hn
      | succ n => simpa using ih (by simpa using hn)

/-- Lengthen a resolution by `n`, adjoining `n` trivial conflations at its last syzygy. -/
noncomputable def pad {X : C} (r : FiniteResolution E P X) :
    ℕ → FiniteResolution E P X
  | 0 => r
  | n + 1 => (r.pad n).zeroPad

@[simp] theorem pad_zero {X : C} (r : FiniteResolution E P X) : r.pad 0 = r := by
  simp [pad]

@[simp] theorem pad_succ {X : C} (r : FiniteResolution E P X) (n : ℕ) :
    r.pad (n + 1) = (r.pad n).zeroPad := by
  simp [pad]

@[simp] theorem length_pad {X : C} (r : FiniteResolution E P X) (n : ℕ) :
    (r.pad n).length = r.length + n := by
  induction n with
  | zero => simp
  | succ n ih => simp [pad, ih, Nat.add_assoc]

/-- Iterated padding does not change the syzygies in the original resolution. -/
@[simp] theorem syzygy_pad_of_le_length {X : C} (r : FiniteResolution E P X) (m : ℕ) {n : ℕ}
    (hn : n ≤ r.length) : (r.pad m).syzygy n = r.syzygy n := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [pad_succ, syzygy_zeroPad_of_le_length]
      · exact ih
      · simpa using hn.trans (Nat.le_add_right r.length m)

/-- After the original resolution ends, every syzygy of a positive padding is the zero object. -/
theorem syzygy_pad_succ_of_length_lt {X : C} (r : FiniteResolution E P X) (m : ℕ)
    {n : ℕ} (hn : r.length < n) : (r.pad (m + 1)).syzygy n = (0 : C) := by
  induction m with
  | zero => simpa using syzygy_zeroPad_of_length_lt r hn
  | succ m ih =>
      rw [pad_succ]
      by_cases h : n ≤ (r.pad (m + 1)).length
      · rw [syzygy_zeroPad_of_le_length _ h]
        exact ih
      · exact syzygy_zeroPad_of_length_lt _ (Nat.lt_of_not_ge h)

end Pad

section Biprod

variable [P.IsClosedUnderIsomorphisms] [P.IsClosedUnderBinaryProducts]

/-- The componentwise direct sum of two finite `P`-resolutions, for `P` closed under isomorphisms
and binary products. Where one chain has run out, it is padded against the other by the trivial
conflation on its last syzygy. -/
noncomputable def biprod :
    ∀ {X Y : C}, FiniteResolution E P X → FiniteResolution E P Y →
      FiniteResolution E P (X ⊞ Y)
  | _, _, .base hX, .base hY =>
      .base (P.prop_biprod_of_isClosedUnderBinaryProducts hX hY)
  | X, _, .base hX, .step hQ i p zero hp s =>
      .step (P.prop_biprod_of_isClosedUnderBinaryProducts hX hQ)
        (Limits.biprod.map (0 : (0 : C) ⟶ X) i) (Limits.biprod.map (𝟙 X) p)
        (by apply Limits.biprod.hom_ext' <;> simp [reassoc_of% zero])
        (E.conflation_biprod (E.conflation_zero_id X) hp)
        (s.ofIso (isoZeroBiprod (isZero_zero C)))
  | _, Y, .step hQ i p zero hp r, .base hY =>
      .step (P.prop_biprod_of_isClosedUnderBinaryProducts hQ hY)
        (Limits.biprod.map i (0 : (0 : C) ⟶ Y)) (Limits.biprod.map p (𝟙 Y))
        (by apply Limits.biprod.hom_ext' <;> simp [reassoc_of% zero])
        (E.conflation_biprod hp (E.conflation_zero_id Y))
        (r.ofIso (isoBiprodZero (isZero_zero C)))
  | _, _, .step hQ i p zero hp r, .step hQ' i' p' zero' hp' s =>
      .step (P.prop_biprod_of_isClosedUnderBinaryProducts hQ hQ')
        (Limits.biprod.map i i') (Limits.biprod.map p p')
        (by apply Limits.biprod.hom_ext' <;> simp [reassoc_of% zero, reassoc_of% zero'])
        (E.conflation_biprod hp hp') (r.biprod s)

@[simp] theorem biprod_base_base {X Y : C} (hX : P X) (hY : P Y) :
    (base (E := E) hX).biprod (base hY) =
      base (P.prop_biprod_of_isClosedUnderBinaryProducts hX hY) := by
  simp [biprod]

@[simp] theorem biprod_base_step {X K Q Y : C} (hX : P X) (hQ : P Q) (i : K ⟶ Q) (p : Q ⟶ Y)
    (zero : i ≫ p = 0) (hp : E.Conflation (ShortComplex.mk i p zero))
    (s : FiniteResolution E P K) :
    (base (E := E) hX).biprod (step hQ i p zero hp s) =
      step (P.prop_biprod_of_isClosedUnderBinaryProducts hX hQ)
        (Limits.biprod.map (0 : (0 : C) ⟶ X) i) (Limits.biprod.map (𝟙 X) p)
        (by apply Limits.biprod.hom_ext' <;> simp [reassoc_of% zero])
        (E.conflation_biprod (E.conflation_zero_id X) hp)
        (s.ofIso (isoZeroBiprod (isZero_zero C))) := by
  simp [biprod]

@[simp] theorem biprod_step_base {K Q X Y : C} (hQ : P Q) (i : K ⟶ Q) (p : Q ⟶ X)
    (zero : i ≫ p = 0) (hp : E.Conflation (ShortComplex.mk i p zero))
    (r : FiniteResolution E P K) (hY : P Y) :
    (step hQ i p zero hp r).biprod (base hY) =
      step (P.prop_biprod_of_isClosedUnderBinaryProducts hQ hY)
        (Limits.biprod.map i (0 : (0 : C) ⟶ Y)) (Limits.biprod.map p (𝟙 Y))
        (by apply Limits.biprod.hom_ext' <;> simp [reassoc_of% zero])
        (E.conflation_biprod hp (E.conflation_zero_id Y))
        (r.ofIso (isoBiprodZero (isZero_zero C))) := by
  simp [biprod]

@[simp] theorem biprod_step_step {K Q X K' Q' Y : C} (hQ : P Q) (i : K ⟶ Q) (p : Q ⟶ X)
    (zero : i ≫ p = 0) (hp : E.Conflation (ShortComplex.mk i p zero))
    (r : FiniteResolution E P K) (hQ' : P Q') (i' : K' ⟶ Q') (p' : Q' ⟶ Y)
    (zero' : i' ≫ p' = 0) (hp' : E.Conflation (ShortComplex.mk i' p' zero'))
    (s : FiniteResolution E P K') :
    (step hQ i p zero hp r).biprod (step hQ' i' p' zero' hp' s) =
      step (P.prop_biprod_of_isClosedUnderBinaryProducts hQ hQ')
        (Limits.biprod.map i i') (Limits.biprod.map p p')
        (by apply Limits.biprod.hom_ext' <;> simp [reassoc_of% zero, reassoc_of% zero'])
        (E.conflation_biprod hp hp') (r.biprod s) := by
  simp [biprod]

@[simp] theorem length_biprod {X Y : C} (r : FiniteResolution E P X)
    (s : FiniteResolution E P Y) : (r.biprod s).length = max r.length s.length := by
  induction r generalizing Y with
  | base hX => cases s <;> simp [biprod, length]
  | step hQ i p zero hp r ih => cases s <;> simp [biprod, length, ih]

end Biprod

section Map

variable {D : Type u'} [Category.{v'} D] [Preadditive D] [HasZeroObject D] [HasBinaryBiproducts D]
  {E' : ExactStructure D} {P' : ObjectProperty D} {F : C ⥤ D} [F.Additive]

/-- The image of a finite `P`-resolution under a conflation-exact functor `F` carrying `P` into
`P'`: applying `F` to every conflation of the chain gives a finite `P'`-resolution of `F X`. -/
@[expose] def map (hF : E.IsConflationExact E' F) (hPP' : P ≤ P'.inverseImage F) :
    ∀ {X : C}, FiniteResolution E P X → FiniteResolution E' P' (F.obj X)
  | _, .base hX => .base ((P'.prop_inverseImage_iff F _).mp (hPP' _ hX))
  | _, .step hQ i p zero hp r =>
      .step ((P'.prop_inverseImage_iff F _).mp (hPP' _ hQ)) (F.map i) (F.map p)
        (by rw [← F.map_comp, zero, F.map_zero]) (hF.map_conflation hp) (r.map hF hPP')

@[simp] theorem map_base (hF : E.IsConflationExact E' F) (hPP' : P ≤ P'.inverseImage F) {X : C}
    (hX : P X) :
    (base (E := E) hX).map hF hPP' = base ((P'.prop_inverseImage_iff F _).mp (hPP' _ hX)) := by
  simp [map]

@[simp] theorem map_step (hF : E.IsConflationExact E' F) (hPP' : P ≤ P'.inverseImage F)
    {K Q X : C} (hQ : P Q) (i : K ⟶ Q) (p : Q ⟶ X) (zero : i ≫ p = 0)
    (hp : E.Conflation (ShortComplex.mk i p zero)) (r : FiniteResolution E P K) :
    (step hQ i p zero hp r).map hF hPP' =
      step ((P'.prop_inverseImage_iff F _).mp (hPP' _ hQ)) (F.map i) (F.map p)
        (by rw [← F.map_comp, zero, F.map_zero]) (hF.map_conflation hp) (r.map hF hPP') := by
  simp [map]

@[simp] theorem length_map (hF : E.IsConflationExact E' F) (hPP' : P ≤ P'.inverseImage F)
    {X : C} (r : FiniteResolution E P X) : (r.map hF hPP').length = r.length := by
  induction r with
  | base hX => simp
  | step hQ i p zero hp r ih => simp [ih]

end Map

end FiniteResolution

/-- The first step of a finite `P`-resolution of length at most `n + 1`, for `P` containing a zero
object: a conflation `K ↪ Q ↠ X` with `P Q`, whose subobject `K` still admits a finite
`P`-resolution of length at most `n`. A resolution of length zero contributes the trivial conflation
`Z ↪ X ↠ X`, where `Z` is a zero object satisfying `P`. -/
theorem exists_conflation_of_exists_finiteResolution_length_le_succ {P : ObjectProperty C}
    [P.ContainsZero] {X : C} {n : ℕ}
    (h : ∃ r : E.FiniteResolution P X, r.length ≤ n + 1) :
    ∃ (K Q : C) (m : K ⟶ Q) (a : Q ⟶ X) (hm : m ≫ a = 0), P Q ∧
      E.Conflation (ShortComplex.mk m a hm) ∧ ∃ s : E.FiniteResolution P K, s.length ≤ n := by
  obtain ⟨r, hr⟩ := h
  cases r with
  | base hX =>
      obtain ⟨Z, hZ, hPZ⟩ := P.exists_prop_of_containsZero
      exact ⟨Z, X, 0, 𝟙 X, by simp, hX,
        E.conflation_of_splitting (.ofIsZeroOfIsIso _ hZ inferInstance), .base hPZ, by simp⟩
  | step hQ i p zero hp r =>
      exact ⟨_, _, i, p, zero, hQ, hp, r, by simpa using hr⟩

variable (P : ObjectProperty C)

/-- The object property of admitting some finite `P`-resolution: the object-property
presentation of `TauCeti.ExactStructure.FiniteResolution`. -/
def admitsFiniteResolution : ObjectProperty C := fun X => Nonempty (FiniteResolution E P X)

@[simp] theorem admitsFiniteResolution_iff {X : C} :
    E.admitsFiniteResolution P X ↔ Nonempty (FiniteResolution E P X) := Iff.rfl

section ResolutionCover

variable {E P} [P.ContainsZero]

/-- If `P` contains a zero object, an object admitting a finite `P`-resolution is the quotient of a
conflation `K ↪ Q ↠ X` whose middle term satisfies `P` and whose kernel again admits a finite
`P`-resolution. -/
theorem exists_conflation_prop_X₂_admitsFiniteResolution_X₁ (X : C)
    (hX : E.admitsFiniteResolution P X) :
    ∃ (K Q : C) (i : K ⟶ Q) (p : Q ⟶ X) (hip : i ≫ p = 0), P Q ∧
      E.Conflation (ShortComplex.mk i p hip) ∧ E.admitsFiniteResolution P K := by
  obtain ⟨r⟩ := (E.admitsFiniteResolution_iff P).mp hX
  obtain ⟨K, Q, i, p, hip, hQ, hc, s, -⟩ :=
    E.exists_conflation_of_exists_finiteResolution_length_le_succ (n := r.length) ⟨r, by omega⟩
  exact ⟨K, Q, i, p, hip, hQ, hc, (E.admitsFiniteResolution_iff P).mpr ⟨s⟩⟩

end ResolutionCover

section KernelResolution

variable {E P}

/-- For a property closed under kernels of deflations between its objects, the kernel of a
deflation from an object of `P`-dimension at most `n` onto an object of `P` has `P`-dimension at
most `n`. -/
theorem exists_finiteResolution_X₁_length_le_of_prop_X₃ {n : ℕ}
    (hkernel : ∀ {T : ShortComplex C}, E.Conflation T → P T.X₂ → P T.X₃ → P T.X₁)
    {S : ShortComplex C} (hS : E.Conflation S) (h₃ : P S.X₃)
    (h₂ : ∃ r : E.FiniteResolution P S.X₂, r.length ≤ n) :
    ∃ r : E.FiniteResolution P S.X₁, r.length ≤ n := by
  let _ : P.ContainsZero := ⟨(0 : C), isZero_zero C,
    hkernel (E.conflation_zero_id S.X₃) h₃ h₃⟩
  cases n with
  | zero =>
      obtain ⟨r, hr⟩ := h₂
      have hX₂ : P S.X₂ := by simpa using r.prop_syzygy hr
      exact ⟨.base (hkernel hS hX₂ h₃), by simp⟩
  | succ n =>
      obtain ⟨K, Q, i, a, hia, hQ, hc, s, hs⟩ :=
        E.exists_conflation_of_exists_finiteResolution_length_le_succ h₂
      -- The kernel `L` of the composite deflation `Q ↠ X₂ ↠ X₃` satisfies `P`, and `K ↪ L ↠ X₁`.
      obtain ⟨L, c, α, β, hc', hβ, hL, hKL, -, -⟩ := E.exists_conflation_comp' hS hc
      exact ⟨.step (hkernel (T := ShortComplex.mk c (a ≫ S.g) hc') hL hQ h₃)
        β α hβ hKL s, by simpa using hs⟩

end KernelResolution

/-- An object satisfying `P` admits a finite `P`-resolution, namely the empty chain. -/
theorem le_admitsFiniteResolution : P ≤ E.admitsFiniteResolution P :=
  fun _ hX => ⟨.base hX⟩

/-- Admitting a finite `P`-resolution passes from the subobject of a conflation with resolving
middle term to its quotient. -/
theorem admitsFiniteResolution_of_conflation {K Q X : C} (hQ : P Q) {i : K ⟶ Q} {p : Q ⟶ X}
    {zero : i ≫ p = 0} (hp : E.Conflation (ShortComplex.mk i p zero))
    (hK : E.admitsFiniteResolution P K) : E.admitsFiniteResolution P X :=
  ⟨.step hQ i p zero hp hK.some⟩

/-- **The object-property presentation.** Admitting a finite `P`-resolution is the smallest
object property containing `P` and closed under passing from the subobject of a conflation with
resolving middle term to its quotient. -/
theorem admitsFiniteResolution_induction {motive : ObjectProperty C} (hP : P ≤ motive)
    (hstep : ∀ {K Q X : C}, P Q → ∀ {i : K ⟶ Q} {p : Q ⟶ X} {zero : i ≫ p = 0},
      E.Conflation (ShortComplex.mk i p zero) → motive K → motive X)
    {X : C} (hX : E.admitsFiniteResolution P X) : motive X := by
  obtain ⟨r⟩ := hX
  induction r with
  | base hX => exact hP _ hX
  | step hQ i p zero hp _ ih => exact hstep hQ hp ih

instance [P.IsClosedUnderIsomorphisms] :
    (E.admitsFiniteResolution P).IsClosedUnderIsomorphisms where
  of_iso e hX := ⟨.ofIso e hX.some⟩

instance [P.ContainsZero] : (E.admitsFiniteResolution P).ContainsZero :=
  have ⟨X, hX, h⟩ := P.exists_prop_of_containsZero
  ⟨X, hX, E.le_admitsFiniteResolution P X h⟩

/-- Admitting a finite `P`-resolution is closed under binary direct sums, if `P` is closed under
isomorphisms and binary products. -/
theorem admitsFiniteResolution_biprod [P.IsClosedUnderIsomorphisms]
    [P.IsClosedUnderBinaryProducts] {X Y : C} (hX : E.admitsFiniteResolution P X)
    (hY : E.admitsFiniteResolution P Y) : E.admitsFiniteResolution P (X ⊞ Y) :=
  ⟨hX.some.biprod hY.some⟩

instance [P.IsClosedUnderIsomorphisms] [P.IsClosedUnderBinaryProducts] :
    (E.admitsFiniteResolution P).IsClosedUnderBinaryProducts :=
  ObjectProperty.isClosedUnderBinaryProducts_of_prop_biprod (E.admitsFiniteResolution P)
    fun _ _ hX hY => E.admitsFiniteResolution_biprod P hX hY

/-- Admitting a finite `P`-resolution is closed under binary products if `P` is and contains a zero
object. Closure of `P` under isomorphisms follows from these two hypotheses. -/
instance [P.ContainsZero] [P.IsClosedUnderBinaryProducts] :
    (E.admitsFiniteResolution P).IsClosedUnderBinaryProducts :=
  have : P.IsClosedUnderIsomorphisms := ObjectProperty.isClosedUnderIsomorphisms_of_containsZero P
  inferInstance

/-- In a locally small category, the objects with a finite resolution by objects of an essentially
small class form an essentially small class: they are obtained from it by iterated cokernels. -/
instance [LocallySmall.{w} C] [ObjectProperty.EssentiallySmall.{w} P] :
    ObjectProperty.EssentiallySmall.{w} (E.admitsFiniteResolution P) :=
  have hP := P.le_colimitsClosure fun _ : Unit ↦ WalkingParallelPair
  .of_le (Q := P.colimitClosure WalkingParallelPair) fun _ ↦
    E.admitsFiniteResolution_induction P hP fun hQ _ _ _ hp hK ↦
      ObjectProperty.prop_of_isColimit _ (E.isKernelCokernelPair _ hp).gIsCokernel fun
        | .zero => hK
        | .one => hP _ hQ

/-- A conflation-exact functor carrying `P` into `P'` carries objects of finite `P`-dimension to
objects of finite `P'`-dimension, by `TauCeti.ExactStructure.FiniteResolution.map`. -/
theorem admitsFiniteResolution_le_inverseImage {D : Type u'} [Category.{v'} D] [Preadditive D]
    [HasZeroObject D] [HasBinaryBiproducts D] {E' : ExactStructure D} {P' : ObjectProperty D}
    {F : C ⥤ D} [F.Additive] (hF : E.IsConflationExact E' F) (hPP' : P ≤ P'.inverseImage F) :
    E.admitsFiniteResolution P ≤ (E'.admitsFiniteResolution P').inverseImage F :=
  fun _ hX => ⟨hX.some.map hF hPP'⟩

/-! ### Resolutions of bounded length -/

/-- The objects with a finite `P`-resolution of length at most `n`, that is, of `P`-dimension at
most `n`. -/
def admitsFiniteResolutionOfLengthLE (n : ℕ) : ObjectProperty C :=
  fun X ↦ ∃ r : E.FiniteResolution P X, r.length ≤ n

/-- An object has `P`-dimension at most `n` if and only if it has a finite `P`-resolution of length
at most `n`. This is not a simp lemma, because `admitsFiniteResolutionOfLengthLE_zero` is one and
gives a different normal form for `n = 0`. -/
theorem admitsFiniteResolutionOfLengthLE_iff {n : ℕ} {X : C} :
    E.admitsFiniteResolutionOfLengthLE P n X ↔ ∃ r : E.FiniteResolution P X, r.length ≤ n :=
  Iff.rfl

/-- The objects of `P`-dimension at most `n` increase with `n`. -/
theorem monotone_admitsFiniteResolutionOfLengthLE :
    Monotone (E.admitsFiniteResolutionOfLengthLE P) :=
  fun _ _ h _ ⟨r, hr⟩ ↦ ⟨r, hr.trans h⟩

/-- The objects of `P`-dimension zero are those satisfying `P`. -/
@[simp]
theorem admitsFiniteResolutionOfLengthLE_zero : E.admitsFiniteResolutionOfLengthLE P 0 = P := by
  ext X
  exact ⟨fun ⟨r, hr⟩ ↦ by simpa using r.prop_syzygy hr, fun h ↦ ⟨.base h, by simp⟩⟩

/-- If `P` contains a zero object, an object `X` has `P`-dimension at most `n + 1` if and only if
there is a conflation `K ↪ Q ↠ X` where `Q` satisfies `P` and `K` has `P`-dimension at most `n`. -/
theorem admitsFiniteResolutionOfLengthLE_succ_iff [P.ContainsZero] {n : ℕ} {X : C} :
    E.admitsFiniteResolutionOfLengthLE P (n + 1) X ↔
      ∃ (K Q : C) (i : K ⟶ Q) (p : Q ⟶ X) (w : i ≫ p = 0), P Q ∧
        E.Conflation (ShortComplex.mk i p w) ∧ E.admitsFiniteResolutionOfLengthLE P n K :=
  ⟨E.exists_conflation_of_exists_finiteResolution_length_le_succ,
    fun ⟨_, _, i, p, w, hQ, hc, r, hr⟩ ↦ ⟨.step hQ i p w hc r, by simpa using hr⟩⟩

/-- The objects satisfying `P` have `P`-dimension at most `n`. -/
theorem le_admitsFiniteResolutionOfLengthLE (n : ℕ) :
    P ≤ E.admitsFiniteResolutionOfLengthLE P n :=
  fun _ h ↦ ⟨.base h, by simp⟩

/-- An object of `P`-dimension at most `n` has a finite `P`-resolution. -/
theorem admitsFiniteResolutionOfLengthLE_le (n : ℕ) :
    E.admitsFiniteResolutionOfLengthLE P n ≤ E.admitsFiniteResolution P :=
  fun _ ⟨r, _⟩ ↦ (E.admitsFiniteResolution_iff P).2 ⟨r⟩

/-- An object with a finite `P`-resolution has `P`-dimension at most `n` for some `n`. -/
theorem exists_admitsFiniteResolutionOfLengthLE {X : C} (h : E.admitsFiniteResolution P X) :
    ∃ n, E.admitsFiniteResolutionOfLengthLE P n X :=
  have ⟨r⟩ := (E.admitsFiniteResolution_iff P).1 h
  ⟨r.length, r, le_rfl⟩

/-- The objects with a finite `P`-resolution are the union of those of `P`-dimension at most `n`. -/
theorem iSup_admitsFiniteResolutionOfLengthLE :
    ⨆ n, E.admitsFiniteResolutionOfLengthLE P n = E.admitsFiniteResolution P :=
  le_antisymm (iSup_le (E.admitsFiniteResolutionOfLengthLE_le P)) fun _ h ↦ by
    simpa using E.exists_admitsFiniteResolutionOfLengthLE P h

/-- A conflation-exact functor carrying `P` into `P'` carries objects of `P`-dimension at most `n`
to objects of `P'`-dimension at most `n`. -/
theorem admitsFiniteResolutionOfLengthLE_le_inverseImage {D : Type u'} [Category.{v'} D]
    [Preadditive D] [HasZeroObject D] [HasBinaryBiproducts D] {E' : ExactStructure D}
    {P' : ObjectProperty D} {F : C ⥤ D} [F.Additive] (hF : E.IsConflationExact E' F)
    (hPP' : P ≤ P'.inverseImage F) (n : ℕ) :
    E.admitsFiniteResolutionOfLengthLE P n ≤
      (E'.admitsFiniteResolutionOfLengthLE P' n).inverseImage F :=
  fun _ ⟨r, hr⟩ ↦ ⟨r.map hF hPP', by simpa using hr⟩

instance [P.IsClosedUnderIsomorphisms] (n : ℕ) :
    (E.admitsFiniteResolutionOfLengthLE P n).IsClosedUnderIsomorphisms where
  of_iso e := fun ⟨r, hr⟩ ↦ ⟨r.ofIso e, by simpa using hr⟩

instance [LocallySmall.{w} C] [ObjectProperty.EssentiallySmall.{w} P] (n : ℕ) :
    ObjectProperty.EssentiallySmall.{w} (E.admitsFiniteResolutionOfLengthLE P n) :=
  .of_le (E.admitsFiniteResolutionOfLengthLE_le P n)

instance [P.ContainsZero] (n : ℕ) : (E.admitsFiniteResolutionOfLengthLE P n).ContainsZero :=
  have ⟨X, hX, h⟩ := P.exists_prop_of_containsZero
  ⟨X, hX, E.le_admitsFiniteResolutionOfLengthLE P n X h⟩

/-- The objects of `P`-dimension at most `n` are closed under binary products if `P` is, and is
closed under isomorphisms. -/
instance [P.IsClosedUnderIsomorphisms] [P.IsClosedUnderBinaryProducts] (n : ℕ) :
    (E.admitsFiniteResolutionOfLengthLE P n).IsClosedUnderBinaryProducts :=
  ObjectProperty.isClosedUnderBinaryProducts_of_prop_biprod _
    fun _ _ ⟨r, hr⟩ ⟨s, hs⟩ ↦ ⟨r.biprod s, by simpa using ⟨hr, hs⟩⟩

/-- The objects of `P`-dimension at most `n` are closed under binary products if `P` is and contains
a zero object. Closure of `P` under isomorphisms follows from these two hypotheses. -/
instance [P.ContainsZero] [P.IsClosedUnderBinaryProducts] (n : ℕ) :
    (E.admitsFiniteResolutionOfLengthLE P n).IsClosedUnderBinaryProducts :=
  have : P.IsClosedUnderIsomorphisms := ObjectProperty.isClosedUnderIsomorphisms_of_containsZero P
  inferInstance

end ExactStructure

end TauCeti
