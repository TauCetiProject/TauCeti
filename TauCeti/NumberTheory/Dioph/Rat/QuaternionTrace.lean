/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import TauCeti.Algebra.Quaternion.NormForm
public import TauCeti.Algebra.Quaternion.ReducedTrace
public import TauCeti.LinearAlgebra.QuadraticForm.Representation
public import TauCeti.NumberTheory.HilbertSymbol.Basic
import TauCeti.Algebra.Quaternion.AlgEquiv

/-!
# Quaternion trace sets and semilocal trace sets

For a commutative ring `R` and parameters `a, b : R`, the *quaternion trace set* `S_{a,b}` is the
set of reduced traces of elements of `ℍ[R,a,b]` of reduced norm `1`:
```text
S_{a,b} = {2 x₁ : ∃ x₂ x₃ x₄ : R, x₁² - a x₂² - b x₃² + a b x₄² = 1}.
```
The *semilocal trace set* is the sumset `T_{a,b} = S_{a,b} + S_{a,b}`, and over a field `K` the
*trace unit set* is `T_{a,b}ˣ = {x ∈ K : x ≠ 0 ∧ x ∈ T_{a,b} ∧ x⁻¹ ∈ T_{a,b}}`.

Over `ℚ`, the finite and real ramification places of `ℍ[ℚ,a,b]` are given by
`TauCeti.QuaternionAlgebra.IsRamifiedAtPrime`, `TauCeti.QuaternionAlgebra.ramifiedFinitePlaces`,
and `TauCeti.QuaternionAlgebra.IsRamifiedAtReal`.

## Main definitions

* `TauCeti.quaternionTraceSet`: the set of reduced traces of norm-one elements of `ℍ[R,a,b]`.
* `TauCeti.semilocalTraceSet`: the sumset `quaternionTraceSet a b + quaternionTraceSet a b`.
* `TauCeti.semilocalTraceUnits`: the nonzero elements `x` with `x` and `x⁻¹` in
  `semilocalTraceSet a b`.

## Main results

* `TauCeti.mem_quaternionTraceSet_iff_exists_coords`: explicit coordinate characterization of
  `S_{a,b}`.
* `TauCeti.mem_add_semilocalTraceSet_iff_exists_coords`: explicit coordinate characterization of
  `T_{a,b} + T_{c,d}`.
* `TauCeti.mem_quaternionTraceSet_iff_represents`: over a field with `2` invertible, membership in
  `S_{a,b}` is representation of `(t / 2) ^ 2 - 1` by the ternary form `⟨a, b, -ab⟩`.
* `TauCeti.quaternionTraceSet_eq_of_algEquiv`, `TauCeti.semilocalTraceSet_eq_of_algEquiv`,
  `TauCeti.semilocalTraceUnits_eq_of_algEquiv`: invariance under `R`-algebra equivalences of
  quaternion algebras when `2` is regular.
* `TauCeti.quaternionTraceSet_eq_univ_of_hilbertSymbol_eq_one`,
  `TauCeti.semilocalTraceSet_eq_univ_of_hilbertSymbol_eq_one`, and
  `TauCeti.semilocalTraceUnits_eq_compl_zero_of_hilbertSymbol_eq_one`: when `ℍ[K,a,b]` is split,
  `S_{a,b}` and `T_{a,b}` are the entire field and `T_{a,b}ˣ` is the nonzero elements.

## References

* J. Koenigsmann, *Defining `ℤ` in `ℚ`*, Ann. of Math. 183 (2016), §2, pp. 75–78.
-/

public section

open scoped Quaternion Pointwise

namespace TauCeti

section CommRing

variable {R : Type*} [CommRing R]

/-- The quaternion trace set `S_{a,b}`: the set of reduced traces of elements of `ℍ[R,a,b]`
having reduced norm `1`. -/
def quaternionTraceSet (a b : R) : Set R :=
  {t : R | ∃ x : ℍ[R,a,b], QuaternionAlgebra.normForm a 0 b x = 1 ∧
    QuaternionAlgebra.reducedTrace a 0 b x = t}

/-- The semilocal trace set `T_{a,b} = S_{a,b} + S_{a,b}`. -/
def semilocalTraceSet (a b : R) : Set R :=
  quaternionTraceSet a b + quaternionTraceSet a b

/-- Unfolds membership in `quaternionTraceSet`. -/
theorem mem_quaternionTraceSet_iff {a b t : R} :
    t ∈ quaternionTraceSet a b ↔
      ∃ x : ℍ[R,a,b], QuaternionAlgebra.normForm a 0 b x = 1 ∧
        QuaternionAlgebra.reducedTrace a 0 b x = t :=
  Iff.rfl

/-- Explicit coordinate characterization of `quaternionTraceSet`: `t ∈ S_{a,b}` if and only if
`t = 2 x₁` for some `x₁, x₂, x₃, x₄` with `x₁² - a x₂² - b x₃² + a b x₄² = 1`. -/
theorem mem_quaternionTraceSet_iff_exists_coords {a b t : R} :
    t ∈ quaternionTraceSet a b ↔
      ∃ x₁ x₂ x₃ x₄ : R, t = 2 * x₁ ∧
        x₁ ^ 2 - a * x₂ ^ 2 - b * x₃ ^ 2 + a * b * x₄ ^ 2 = 1 := by
  rw [mem_quaternionTraceSet_iff]
  constructor
  · rintro ⟨x, hnorm, htr⟩
    refine ⟨x.re, x.imI, x.imJ, x.imK, ?_, ?_⟩
    · simpa [QuaternionAlgebra.reducedTrace_apply] using htr.symm
    · rw [QuaternionAlgebra.normForm_apply_coordinates] at hnorm
      linear_combination hnorm
  · rintro ⟨x₁, x₂, x₃, x₄, rfl, h⟩
    refine ⟨⟨x₁, x₂, x₃, x₄⟩, ?_, ?_⟩
    · rw [QuaternionAlgebra.normForm_apply_coordinates]
      linear_combination h
    · simp [QuaternionAlgebra.reducedTrace_apply]

/-- `2` belongs to every quaternion trace set (witnessed by `1 ∈ ℍ[R,a,b]`). -/
@[simp]
theorem two_mem_quaternionTraceSet (a b : R) : (2 : R) ∈ quaternionTraceSet a b :=
  mem_quaternionTraceSet_iff.mpr ⟨1, by simp, QuaternionAlgebra.reducedTrace_one a 0 b⟩

/-- `quaternionTraceSet` is closed under negation. -/
theorem neg_mem_quaternionTraceSet {a b t : R} (ht : t ∈ quaternionTraceSet a b) :
    -t ∈ quaternionTraceSet a b := by
  obtain ⟨x, hnorm, htr⟩ := mem_quaternionTraceSet_iff.mp ht
  exact mem_quaternionTraceSet_iff.mpr ⟨-x, by simpa using hnorm, by simp [htr]⟩

/-- Membership in `quaternionTraceSet` is invariant under negation. -/
@[simp]
theorem neg_mem_quaternionTraceSet_iff {a b t : R} :
    -t ∈ quaternionTraceSet a b ↔ t ∈ quaternionTraceSet a b :=
  ⟨fun h ↦ neg_neg t ▸ neg_mem_quaternionTraceSet h, neg_mem_quaternionTraceSet⟩

/-- `quaternionTraceSet` is symmetric in its two parameters. -/
theorem quaternionTraceSet_comm (a b : R) :
    quaternionTraceSet a b = quaternionTraceSet b a := by
  ext t
  simp only [mem_quaternionTraceSet_iff_exists_coords]
  constructor
  · rintro ⟨x₁, x₂, x₃, x₄, htr, h⟩
    exact ⟨x₁, x₃, x₂, x₄, htr, by linear_combination h⟩
  · rintro ⟨x₁, x₂, x₃, x₄, htr, h⟩
    exact ⟨x₁, x₃, x₂, x₄, htr, by linear_combination h⟩

/-- An `R`-algebra equivalence between quaternion algebras preserves `quaternionTraceSet` when `2`
is regular in `R`. -/
theorem quaternionTraceSet_eq_of_algEquiv (h2 : IsRegular (2 : R)) {a b c d : R}
    (e : ℍ[R,a,b] ≃ₐ[R] ℍ[R,c,d]) :
    quaternionTraceSet a b = quaternionTraceSet c d := by
  ext t
  simp only [mem_quaternionTraceSet_iff]
  constructor
  · rintro ⟨x, hnorm, htr⟩
    exact ⟨e x, by simpa [QuaternionAlgebra.normForm_eq_of_algEquiv h2 e] using hnorm,
      by simpa [QuaternionAlgebra.reducedTrace_eq_of_algEquiv h2 e] using htr⟩
  · rintro ⟨y, hnorm, htr⟩
    exact ⟨e.symm y, by simpa [QuaternionAlgebra.normForm_eq_of_algEquiv h2 e.symm] using hnorm,
      by simpa [QuaternionAlgebra.reducedTrace_eq_of_algEquiv h2 e.symm] using htr⟩

/-- Over a commutative ring in which `2` is invertible, every element belongs to
`quaternionTraceSet 1 1`. -/
@[simp]
theorem quaternionTraceSet_one_one [Invertible (2 : R)] :
    quaternionTraceSet (1 : R) 1 = Set.univ := by
  ext t
  simp only [Set.mem_univ, iff_true, mem_quaternionTraceSet_iff_exists_coords]
  exact ⟨⅟2 * t, ⅟2 * t, 0, 1, by rw [← mul_assoc, mul_invOf_self, one_mul], by ring⟩

/-- Membership in `semilocalTraceSet` means being a sum of two elements of `quaternionTraceSet`. -/
theorem mem_semilocalTraceSet_iff {a b x : R} :
    x ∈ semilocalTraceSet a b ↔
      ∃ s ∈ quaternionTraceSet a b, ∃ t ∈ quaternionTraceSet a b, s + t = x :=
  Set.mem_add

/-- Explicit coordinate characterization of a sum of two semilocal trace sets:
`x ∈ T_{a,b} + T_{c,d}` if and only if `x = 2 (s₀ + t₀ + u₀ + v₀)` for coordinate vectors `s, t`
of reduced norm `1` in `ℍ[R,a,b]` and `u, v` of reduced norm `1` in `ℍ[R,c,d]`. In particular such
a sum is defined by a finite system of polynomial equations with sixteen existential variables,
uniformly in `a, b, c, d`. -/
theorem mem_add_semilocalTraceSet_iff_exists_coords {a b c d x : R} :
    x ∈ semilocalTraceSet a b + semilocalTraceSet c d ↔
      ∃ s t u v : Fin 4 → R, x = 2 * (s 0 + t 0 + u 0 + v 0) ∧
        s 0 ^ 2 - a * s 1 ^ 2 - b * s 2 ^ 2 + a * b * s 3 ^ 2 = 1 ∧
        t 0 ^ 2 - a * t 1 ^ 2 - b * t 2 ^ 2 + a * b * t 3 ^ 2 = 1 ∧
        u 0 ^ 2 - c * u 1 ^ 2 - d * u 2 ^ 2 + c * d * u 3 ^ 2 = 1 ∧
        v 0 ^ 2 - c * v 1 ^ 2 - d * v 2 ^ 2 + c * d * v 3 ^ 2 = 1 := by
  simp only [Set.mem_add, mem_semilocalTraceSet_iff, mem_quaternionTraceSet_iff_exists_coords]
  constructor
  · rintro ⟨_, ⟨_, ⟨s₀, s₁, s₂, s₃, rfl, hs⟩, _, ⟨t₀, t₁, t₂, t₃, rfl, ht⟩, rfl⟩, _,
      ⟨_, ⟨u₀, u₁, u₂, u₃, rfl, hu⟩, _, ⟨v₀, v₁, v₂, v₃, rfl, hv⟩, rfl⟩, rfl⟩
    exact ⟨![s₀, s₁, s₂, s₃], ![t₀, t₁, t₂, t₃], ![u₀, u₁, u₂, u₃], ![v₀, v₁, v₂, v₃],
      by simp only [Matrix.cons_val_zero]; ring, hs, ht, hu, hv⟩
  · rintro ⟨s, t, u, v, rfl, hs, ht, hu, hv⟩
    exact ⟨2 * s 0 + 2 * t 0, ⟨_, ⟨_, _, _, _, rfl, hs⟩, _, ⟨_, _, _, _, rfl, ht⟩, rfl⟩,
      2 * u 0 + 2 * v 0, ⟨_, ⟨_, _, _, _, rfl, hu⟩, _, ⟨_, _, _, _, rfl, hv⟩, rfl⟩, by ring⟩

/-- `semilocalTraceSet` is symmetric in its two parameters. -/
theorem semilocalTraceSet_comm (a b : R) :
    semilocalTraceSet a b = semilocalTraceSet b a := by
  simp only [semilocalTraceSet, quaternionTraceSet_comm]

/-- An `R`-algebra equivalence between quaternion algebras preserves `semilocalTraceSet` when `2`
is regular in `R`. -/
theorem semilocalTraceSet_eq_of_algEquiv (h2 : IsRegular (2 : R)) {a b c d : R}
    (e : ℍ[R,a,b] ≃ₐ[R] ℍ[R,c,d]) :
    semilocalTraceSet a b = semilocalTraceSet c d := by
  simp only [semilocalTraceSet, quaternionTraceSet_eq_of_algEquiv h2 e]

/-- `0` belongs to every semilocal trace set (`2 + (-2) = 0`). -/
@[simp]
theorem zero_mem_semilocalTraceSet (a b : R) : (0 : R) ∈ semilocalTraceSet a b :=
  mem_semilocalTraceSet_iff.mpr
    ⟨2, two_mem_quaternionTraceSet a b, -2, by simp, by ring⟩

/-- `4` belongs to every semilocal trace set (`2 + 2 = 4`). -/
@[simp]
theorem four_mem_semilocalTraceSet (a b : R) : (4 : R) ∈ semilocalTraceSet a b :=
  mem_semilocalTraceSet_iff.mpr
    ⟨2, two_mem_quaternionTraceSet a b, 2, two_mem_quaternionTraceSet a b, by norm_num⟩

/-- `semilocalTraceSet` is closed under negation. -/
theorem neg_mem_semilocalTraceSet {a b x : R} (hx : x ∈ semilocalTraceSet a b) :
    -x ∈ semilocalTraceSet a b := by
  obtain ⟨s, hs, t, ht, rfl⟩ := mem_semilocalTraceSet_iff.mp hx
  exact mem_semilocalTraceSet_iff.mpr
    ⟨-s, neg_mem_quaternionTraceSet hs, -t, neg_mem_quaternionTraceSet ht, by ring⟩

/-- Membership in `semilocalTraceSet` is invariant under negation. -/
@[simp]
theorem neg_mem_semilocalTraceSet_iff {a b x : R} :
    -x ∈ semilocalTraceSet a b ↔ x ∈ semilocalTraceSet a b :=
  ⟨fun h ↦ neg_neg x ▸ neg_mem_semilocalTraceSet h, neg_mem_semilocalTraceSet⟩

end CommRing

section Field

variable {K : Type*} [Field K]

/-- The trace unit set `T_{a,b}ˣ = {x ∈ Kˣ : x ∈ T_{a,b} ∧ x⁻¹ ∈ T_{a,b}}`, viewed as a subset of
`K` with explicit nonzeroness guard. -/
def semilocalTraceUnits (a b : K) : Set K :=
  {x : K | x ≠ 0 ∧ x ∈ semilocalTraceSet a b ∧ x⁻¹ ∈ semilocalTraceSet a b}

/-- Unfolds membership in `semilocalTraceUnits`. -/
theorem mem_semilocalTraceUnits_iff {a b x : K} :
    x ∈ semilocalTraceUnits a b ↔
      x ≠ 0 ∧ x ∈ semilocalTraceSet a b ∧ x⁻¹ ∈ semilocalTraceSet a b :=
  Iff.rfl

/-- `semilocalTraceUnits` is symmetric in its two parameters. -/
theorem semilocalTraceUnits_comm (a b : K) :
    semilocalTraceUnits a b = semilocalTraceUnits b a := by
  simp only [semilocalTraceUnits, semilocalTraceSet_comm]

/-- A `K`-algebra equivalence between quaternion algebras preserves `semilocalTraceUnits` when `2`
is regular in `K`. -/
theorem semilocalTraceUnits_eq_of_algEquiv (h2 : IsRegular (2 : K)) {a b c d : K}
    (e : ℍ[K,a,b] ≃ₐ[K] ℍ[K,c,d]) :
    semilocalTraceUnits a b = semilocalTraceUnits c d := by
  simp only [semilocalTraceUnits, semilocalTraceSet_eq_of_algEquiv h2 e]

/-- Membership in `semilocalTraceUnits` is invariant under negation. -/
@[simp]
theorem neg_mem_semilocalTraceUnits_iff {a b x : K} :
    -x ∈ semilocalTraceUnits a b ↔ x ∈ semilocalTraceUnits a b := by
  simp [mem_semilocalTraceUnits_iff]

/-- Membership in `semilocalTraceUnits` is invariant under inversion. -/
@[simp]
theorem inv_mem_semilocalTraceUnits_iff {a b x : K} :
    x⁻¹ ∈ semilocalTraceUnits a b ↔ x ∈ semilocalTraceUnits a b := by
  simp only [mem_semilocalTraceUnits_iff, ne_eq, inv_eq_zero, inv_inv]
  tauto

/-- Over a field in which `2` is invertible, `t ∈ S_{a,b}` if and only if the ternary diagonal
form `⟨a, b, -ab⟩` represents `(t / 2)² - 1`. -/
theorem mem_quaternionTraceSet_iff_represents [Invertible (2 : K)] {a b t : K} :
    t ∈ quaternionTraceSet a b ↔
      QuadraticMap.Represents (QuadraticMap.weightedSumSquares K ![a, b, -(a * b)])
        ((t / 2) ^ 2 - 1) := by
  have h2 : (2 : K) ≠ 0 := Invertible.ne_zero 2
  rw [mem_quaternionTraceSet_iff_exists_coords, QuadraticMap.represents_iff]
  constructor
  · rintro ⟨x₁, x₂, x₃, x₄, htr, h⟩
    have hx₁ : x₁ = t / 2 := by rw [htr]; field_simp
    refine ⟨![x₂, x₃, x₄], ?_⟩
    simp only [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, smul_eq_mul]
    rw [← hx₁]
    linear_combination -h
  · rintro ⟨v, hv⟩
    refine ⟨t / 2, v 0, v 1, v 2, by field_simp, ?_⟩
    simp only [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, smul_eq_mul] at hv
    linear_combination -hv

/-- Over a field in which `2` is invertible, if the Hilbert symbol `(a, b)` is `1` (so `ℍ[K,a,b]`
splits), then `quaternionTraceSet a b = Set.univ`. -/
theorem quaternionTraceSet_eq_univ_of_hilbertSymbol_eq_one [Invertible (2 : K)] {a b : Kˣ}
    (h : hilbertSymbol a b = 1) :
    quaternionTraceSet (a : K) b = Set.univ := by
  have h2 : IsRegular (2 : K) := isRegular_iff_ne_zero.mpr (Invertible.ne_zero 2)
  obtain ⟨e₁⟩ := (hilbertSymbol_eq_one_iff_nonempty_algEquiv_matrix a b).mp h
  obtain ⟨e₂⟩ := (hilbertSymbol_eq_one_iff_nonempty_algEquiv_matrix (1 : Kˣ) 1).mp
    (hilbertSymbol_one_left 1)
  rw [quaternionTraceSet_eq_of_algEquiv h2 (e₁.trans e₂.symm)]
  exact quaternionTraceSet_one_one

/-- Over a field in which `2` is invertible, if the Hilbert symbol `(a, b)` is `1`, then
`semilocalTraceSet a b = Set.univ`. -/
theorem semilocalTraceSet_eq_univ_of_hilbertSymbol_eq_one [Invertible (2 : K)] {a b : Kˣ}
    (h : hilbertSymbol a b = 1) :
    semilocalTraceSet (a : K) b = Set.univ := by
  simp [semilocalTraceSet, quaternionTraceSet_eq_univ_of_hilbertSymbol_eq_one h]

/-- Over a field in which `2` is invertible, if the Hilbert symbol `(a, b)` is `1`, then
`semilocalTraceUnits a b = {0}ᶜ`. -/
theorem semilocalTraceUnits_eq_compl_zero_of_hilbertSymbol_eq_one [Invertible (2 : K)] {a b : Kˣ}
    (h : hilbertSymbol a b = 1) :
    semilocalTraceUnits (a : K) b = {(0 : K)}ᶜ := by
  ext x
  simp [mem_semilocalTraceUnits_iff, semilocalTraceSet_eq_univ_of_hilbertSymbol_eq_one h]

end Field

end TauCeti
