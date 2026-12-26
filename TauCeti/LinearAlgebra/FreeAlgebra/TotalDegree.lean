/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.FreeAlgebra

/-!
# Total degree of a noncommutative polynomial

The word basis `FreeAlgebra.basisFreeMonoid` records the coefficients after cancellation.
The longest surviving words determine the degree, so adding a polynomial of strictly
smaller degree preserves it. This lets us measure the degree of a polynomial identity
even when all its evaluations vanish.

The degree convention follows Mathlib's `MvPolynomial.totalDegree`, with ordered words
in place of commutative monomials. The sum and product bounds follow from Mathlib's
`AddMonoidAlgebra.supDegree` rules because word lengths add under concatenation.
-/

public section

namespace FreeAlgebra

variable {R X : Type*} [CommSemiring R]

/-- The largest length of a word with nonzero coefficient, or zero for the zero polynomial. -/
noncomputable def totalDegree (f : FreeAlgebra R X) : ℕ :=
  ((basisFreeMonoid R X).repr f).support.sup fun w => w.toList.length

/-- Total degree is the supremum of word lengths over the support in the word basis. -/
theorem totalDegree_def (f : FreeAlgebra R X) :
    f.totalDegree = ((basisFreeMonoid R X).repr f).support.sup fun w => w.toList.length :=
  (rfl)

/-- The zero polynomial has total degree zero. -/
@[simp]
theorem totalDegree_zero : (0 : FreeAlgebra R X).totalDegree = 0 := by
  simp [totalDegree_def]

/-- Positive total degree certifies that a polynomial is nonzero. -/
theorem ne_zero_of_totalDegree_ne_zero {f : FreeAlgebra R X} (h : f.totalDegree ≠ 0) :
    f ≠ 0 :=
  ne_of_apply_ne totalDegree (by simpa using h)

/-- A degree bound is equivalent to the vanishing of all coefficients above it. -/
theorem totalDegree_le_iff {f : FreeAlgebra R X} {n : ℕ} :
    f.totalDegree ≤ n ↔ ∀ w : FreeMonoid X, n < w.toList.length →
      (basisFreeMonoid R X).repr f w = 0 := by
  simp only [totalDegree_def, Finset.sup_le_iff, Finsupp.mem_support_iff]
  exact forall_congr' fun _ => by rw [← not_le, not_imp_comm]

/-- The coefficient of a word longer than the total degree vanishes. -/
theorem basisFreeMonoid_repr_eq_zero_of_totalDegree_lt {f : FreeAlgebra R X} {w : FreeMonoid X}
    (h : f.totalDegree < w.toList.length) : (basisFreeMonoid R X).repr f w = 0 :=
  totalDegree_le_iff.mp le_rfl w h

/-- The length of any word with nonzero coefficient is at most the total degree. -/
theorem le_totalDegree {f : FreeAlgebra R X} {w : FreeMonoid X}
    (h : (basisFreeMonoid R X).repr f w ≠ 0) : w.toList.length ≤ f.totalDegree :=
  le_of_not_gt fun hw => h (basisFreeMonoid_repr_eq_zero_of_totalDegree_lt hw)

/-- A nonzero polynomial has a word of maximal length with nonzero coefficient. -/
theorem exists_length_eq_totalDegree {f : FreeAlgebra R X} (hf : f ≠ 0) :
    ∃ w : FreeMonoid X, (basisFreeMonoid R X).repr f w ≠ 0 ∧ w.toList.length = f.totalDegree := by
  rw [totalDegree_def]
  simp only [← Finsupp.mem_support_iff, eq_comm (a := List.length _)]
  exact Finset.exists_mem_eq_sup _ (by simpa [Finsupp.support_nonempty_iff] using hf) _

open AddMonoidAlgebra

/-- Total degree is the supremum degree for word length in the monoid algebra. -/
theorem totalDegree_eq_supDegree (f : FreeAlgebra R X) :
    f.totalDegree = supDegree (fun w => w.toMul.toList.length)
      (MonoidAlgebra.toAdditive R (FreeMonoid X) (equivMonoidAlgebraFreeMonoid f)) := by
  classical
  have hcoeff : (basisFreeMonoid R X).repr f = (equivMonoidAlgebraFreeMonoid f).coeff := by
    simp [basisFreeMonoid]
  simp only [totalDegree_def, hcoeff, supDegree, MonoidAlgebra.coeff_toAdditive_apply,
    Finsupp.mapDomain_support_of_injective Additive.ofMul.injective, Finset.sup_image,
    Function.comp_def, toMul_ofMul]

/-- A sum has degree at most the larger of the two degrees. -/
theorem totalDegree_add_le (f g : FreeAlgebra R X) :
    (f + g).totalDegree ≤ max f.totalDegree g.totalDegree := by
  simp only [totalDegree_eq_supDegree, map_add]
  exact supDegree_add_le

/-- A common degree bound for finitely many polynomials also bounds their sum. -/
theorem totalDegree_finsetSum_le {κ : Type*} {s : Finset κ} {f : κ → FreeAlgebra R X} {d : ℕ}
    (hf : ∀ i ∈ s, (f i).totalDegree ≤ d) : (∑ i ∈ s, f i).totalDegree ≤ d := by
  simp only [totalDegree_eq_supDegree, map_sum] at hf ⊢
  exact supDegree_sum_le.trans (Finset.sup_le hf)

/-- A summand of strictly lower degree leaves the total degree unchanged. -/
theorem totalDegree_add_eq_left_of_totalDegree_lt {f g : FreeAlgebra R X}
    (h : g.totalDegree < f.totalDegree) : (f + g).totalDegree = f.totalDegree := by
  simp only [totalDegree_eq_supDegree, map_add] at h ⊢
  exact supDegree_add_eq_left h

/-- A product has degree at most the sum of the degrees of its factors. -/
theorem totalDegree_mul_le (f g : FreeAlgebra R X) :
    (f * g).totalDegree ≤ f.totalDegree + g.totalDegree := by
  simp only [totalDegree_eq_supDegree, map_mul]
  exact supDegree_mul_le fun _ _ => by simp

/-- The degree of a power is at most the exponent times the degree of the base. -/
theorem totalDegree_pow_le (f : FreeAlgebra R X) (n : ℕ) :
    (f ^ n).totalDegree ≤ n * f.totalDegree := by
  simp only [totalDegree_eq_supDegree, map_pow, supDegree, ← Nat.nsmul_eq_mul]
  exact sup_support_pow_le (by simp) (fun _ _ => by simp) n _

/-- A difference over a commutative ring has degree at most the larger degree. -/
theorem totalDegree_sub_le {S : Type*} [CommRing S] (f g : FreeAlgebra S X) :
    (f - g).totalDegree ≤ max f.totalDegree g.totalDegree := by
  simp only [totalDegree_eq_supDegree, map_sub]
  exact supDegree_sub_le

/-- A word with nonzero coefficient has total degree equal to its length. -/
theorem totalDegree_smul_prod_map_ι {r : R} (hr : r ≠ 0) (l : List X) :
    (r • (l.map (ι R)).prod).totalDegree = l.length := by
  rw [← FreeMonoid.toList_ofList l, ← TauCeti.basisFreeMonoid_apply]
  simp only [totalDegree_def, map_smul, Module.Basis.repr_self, Finsupp.smul_single]
  simp [hr]

section ScalarTower

variable {S : Type*} [SMul S R] [SMul S (FreeAlgebra R X)] [IsScalarTower S R (FreeAlgebra R X)]

/-- A scalar acting through the coefficients cannot increase the total degree. -/
theorem totalDegree_smul_le (s : S) (f : FreeAlgebra R X) :
    (s • f).totalDegree ≤ f.totalDegree := by
  rw [← smul_one_smul R s, totalDegree_def, map_smul, totalDegree_def]
  exact Finset.sup_mono Finsupp.support_smul

/-- A word scaled through the coefficients has degree equal to its length
if the scalar does not annihilate one. -/
@[simp↓]
theorem totalDegree_smul_prod_map_ι_of_smul_one_ne_zero {s : S} (hs : s • (1 : R) ≠ 0)
    (l : List X) : (s • (l.map (ι R)).prod).totalDegree = l.length := by
  rw [← smul_one_smul R s, totalDegree_smul_prod_map_ι hs]

/-- A scaled letter has degree one if the scalar does not annihilate one. -/
@[simp↓]
theorem totalDegree_smul_ι {s : S} (hs : s • (1 : R) ≠ 0) (x : X) :
    (s • ι R x).totalDegree = 1 := by
  simpa using totalDegree_smul_prod_map_ι_of_smul_one_ne_zero hs [x]

/-- A scaled two-letter word has degree two if the scalar does not annihilate one. -/
@[simp↓]
theorem totalDegree_smul_ι_mul_ι {s : S} (hs : s • (1 : R) ≠ 0)
    (x y : X) : (s • (ι R x * ι R y)).totalDegree = 2 := by
  simpa using totalDegree_smul_prod_map_ι_of_smul_one_ne_zero hs [x, y]

end ScalarTower

/-- Constants have degree zero, including over the zero semiring. -/
@[simp↓]
theorem totalDegree_algebraMap (r : R) :
    (algebraMap R (FreeAlgebra R X) r).totalDegree = 0 := by
  by_cases hr : r = 0
  · simp [hr]
  simpa [Algebra.algebraMap_eq_smul_one] using totalDegree_smul_prod_map_ι hr ([] : List X)

/-- A polynomial has degree zero exactly when it is the constant given by its coefficient
at the empty word. -/
theorem totalDegree_eq_zero_iff_eq_algebraMap {f : FreeAlgebra R X} :
    f.totalDegree = 0 ↔ f = algebraMap R _ ((basisFreeMonoid R X).repr f 1) := by
  refine ⟨fun h => (basisFreeMonoid R X).repr.injective (Finsupp.ext fun w => ?_),
    fun h => by rw [h, totalDegree_algebraMap]⟩
  have h1 : (1 : FreeAlgebra R X) = basisFreeMonoid R X 1 := by
    simp [TauCeti.basisFreeMonoid_apply]
  rw [Algebra.algebraMap_eq_smul_one, map_smul, h1, Module.Basis.repr_self]
  by_cases hw : w = 1
  · simp [hw]
  rw [totalDegree_le_iff.mp h.le w (List.length_pos_iff.mpr fun hl => hw (FreeMonoid.ext hl))]
  simp [Ne.symm hw]

/-- The empty word has degree zero. -/
@[simp]
theorem totalDegree_one : (1 : FreeAlgebra R X).totalDegree = 0 := by
  simpa only [map_one] using totalDegree_algebraMap (X := X) (1 : R)

/-- Natural number constants have degree zero. -/
@[simp]
theorem totalDegree_natCast (n : ℕ) : (n : FreeAlgebra R X).totalDegree = 0 := by
  simpa only [map_natCast] using totalDegree_algebraMap (X := X) (n : R)

/-- Numeral constants have degree zero. -/
@[simp]
theorem totalDegree_ofNat (n : ℕ) [n.AtLeastTwo] :
    (ofNat(n) : FreeAlgebra R X).totalDegree = 0 := by
  simpa only [map_ofNat] using totalDegree_algebraMap (X := X) (ofNat(n) : R)

/-- Negating a polynomial preserves its total degree. -/
@[simp↓]
theorem totalDegree_neg {S : Type*} [CommRing S] (f : FreeAlgebra S X) :
    (-f).totalDegree = f.totalDegree := by
  simp [totalDegree_def]

/-- Integer constants have degree zero. -/
@[simp]
theorem totalDegree_intCast {S : Type*} [CommRing S] (n : ℤ) :
    (n : FreeAlgebra S X).totalDegree = 0 := by
  simpa only [map_intCast] using totalDegree_algebraMap (X := X) (n : S)

variable [Nontrivial R]

/-- Over a nontrivial semiring the degree of a product of letters counts repetitions. -/
@[simp↓]
theorem totalDegree_prod_map_ι (l : List X) :
    (l.map (ι R)).prod.totalDegree = l.length := by
  simpa only [one_smul] using totalDegree_smul_prod_map_ι (one_ne_zero (α := R)) l

/-- Each letter has degree one over a nontrivial semiring. -/
@[simp]
theorem totalDegree_ι (x : X) : (ι R x).totalDegree = 1 := by
  simpa only [one_smul] using totalDegree_smul_ι (R := R) (s := (1 : R)) (by simp) x

/-- Over a nontrivial semiring the degree of a power of a letter is its exponent. -/
@[simp]
theorem totalDegree_ι_pow (x : X) (n : ℕ) : (ι R x ^ n).totalDegree = n := by
  simpa only [List.map_replicate, List.prod_replicate, List.length_replicate] using
    totalDegree_prod_map_ι (R := R) (List.replicate n x)

/-- Over a nontrivial semiring a product of two letters has degree two,
even when the letters coincide. -/
@[simp]
theorem totalDegree_ι_mul_ι (x y : X) : (ι R x * ι R y).totalDegree = 2 := by
  simpa only [one_smul] using totalDegree_smul_ι_mul_ι (R := R) (s := (1 : R)) (by simp) x y

end FreeAlgebra
