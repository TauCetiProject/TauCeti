/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Lift
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Algebra.Ring.NegOnePow

/-!
# Bigraded Poincaré series

This file defines the Poincaré series of a finite-dimensional bigraded vector space, together
with its total dimension and its Alexander- and Maslov-graded Euler characteristics.

## Main definitions

* `TauCeti.Bigraded.Series`: the Poincaré series of a finite-dimensional bigraded vector space.
* `TauCeti.Bigraded.IsDiagonal`: a series whose nonzero coefficients lie in bidegrees `(d, d)`.
* `TauCeti.Bigraded.totalDim`: the total dimension, as a ring homomorphism.
* `TauCeti.Bigraded.euler`: the Alexander-graded Euler characteristic.
* `TauCeti.Bigraded.maslovEuler`: the Maslov-graded Euler characteristic, which agrees with
  `TauCeti.Bigraded.euler` on a series without coefficients on one side of the diagonal exactly
  when the series is diagonal (`TauCeti.Bigraded.euler_eq_maslovEuler_iff_isDiagonal`).
* `TauCeti.Bigraded.reindex`: the action of an additive automorphism of bidegrees on series, the
  common form of the conjugation and mirror symmetries of knot Floer homology.
-/

public section

namespace TauCeti

namespace Bigraded

open AddMonoidAlgebra

/-- The Poincaré series of a finite-dimensional bigraded vector space: the dimension of the
summand in each bidegree `(Maslov, Alexander)`, all but finitely many of them zero.

Over a field, a bigraded vector space with only finitely many nonzero finite-dimensional summands
is determined up to bigraded isomorphism by this function, and the product is the Poincaré series
of the tensor product. -/
abbrev Series : Type := AddMonoidAlgebra ℕ (ℤ × ℤ)

/-- A bigraded Poincaré series is **diagonal** when every coefficient outside a bidegree
`(d, d)` vanishes. -/
def IsDiagonal (P : Series) : Prop :=
  ∀ m a : ℤ, m ≠ a → P.coeff (m, a) = 0

/-- A bigraded Poincaré series is diagonal exactly when all its off-diagonal coefficients
vanish. -/
theorem isDiagonal_iff (P : Series) :
    IsDiagonal P ↔ ∀ m a : ℤ, m ≠ a → P.coeff (m, a) = 0 :=
  Iff.rfl

/-- The zero bigraded Poincaré series is diagonal. -/
@[simp]
theorem isDiagonal_zero : IsDiagonal 0 := by
  intro m a _
  simp

section TotalDim

/-- The total dimension of a finite-dimensional bigraded vector space, as a ring homomorphism:
the tensor product multiplies total dimensions. -/
noncomputable def totalDim : Series →+* ℕ :=
  liftNCRingHom (RingHom.id ℕ) (1 : Multiplicative (ℤ × ℤ) →* ℕ) fun _ _ => Commute.all _ _

/-- The total dimension is the sum of the dimensions of all the bigraded summands. -/
theorem totalDim_apply (P : Series) : totalDim P = P.coeff.sum fun _ c => c := by
  simp [totalDim, liftNCRingHom, AddMonoidAlgebra.liftNC]

/-- The total dimension of a series concentrated in one bidegree. -/
@[simp]
theorem totalDim_single (g : ℤ × ℤ) (r : ℕ) : totalDim (single g r) = r := by
  simp [totalDim]

/-- Only the zero series has total dimension zero. -/
@[simp]
theorem totalDim_eq_zero_iff (P : Series) : totalDim P = 0 ↔ P = 0 := by
  rw [totalDim_apply, Finsupp.sum, Finset.sum_eq_zero_iff]
  constructor
  · intro h
    ext g
    by_cases hg : g ∈ P.coeff.support
    · simpa using h g hg
    · simpa using Finsupp.notMem_support_iff.mp hg
  · rintro rfl
    simp

end TotalDim

section Euler

open LaurentPolynomial

/-- The Alexander-graded Euler characteristic of a bigraded vector space, as a monoid
homomorphism on bidegrees: bidegree `(m, a)` contributes `(-1)^m T^a`. -/
noncomputable def eulerMonoidHom : Multiplicative (ℤ × ℤ) →* ℤ[T;T⁻¹] where
  toFun g := single g.toAdd.2 (g.toAdd.1.negOnePow : ℤ)
  map_one' := rfl
  map_mul' g h := by
    simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, Int.negOnePow_add, Units.val_mul,
      single_mul_single]

/-- The Alexander-graded Euler characteristic of a finite-dimensional bigraded vector space: the
Laurent polynomial whose `T^a` coefficient is the alternating sum, over the Maslov grading, of
the dimensions in Alexander grading `a`.

This is a ring homomorphism, so it turns the tensor product into a product of Laurent
polynomials. -/
noncomputable def euler : Series →+* ℤ[T;T⁻¹] :=
  liftNCRingHom (Nat.castRingHom _) eulerMonoidHom fun _ _ => Commute.all _ _

/-- The Euler characteristic of a series concentrated in one bidegree. -/
@[simp]
theorem euler_single (m a : ℤ) (r : ℕ) :
    euler (single (m, a) r) = (r : ℤ[T;T⁻¹]) * single a (m.negOnePow : ℤ) :=
  liftNCRingHom_single _ _ _ _ _

/-- The coefficient of `T^a` in the Alexander-graded Euler characteristic is the alternating sum
of the dimensions in Alexander grading `a`. -/
theorem coeff_euler (P : Series) (a : ℤ) :
    (euler P).coeff a =
      P.coeff.sum fun g c ↦ if g.2 = a then (g.1.negOnePow : ℤ) * c else 0 := by
  induction P using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add P Q hP hQ =>
    rw [map_add, coeff_add, add_apply, hP, hQ, coeff_add,
      Finsupp.sum_add_index' (by simp) (fun _ _ _ ↦ by split_ifs <;> simp [mul_add])]
  | single g r =>
    obtain ⟨m, a'⟩ := g
    rw [euler_single, coeff_single, Finsupp.sum_single_index (by simp),
      AddMonoidAlgebra.natCast_def, single_mul_single, zero_add, coeff_single, Finsupp.single_apply]
    split_ifs <;> simp_all [mul_comm]

/-- The coefficient of `T^a` in the Alexander-graded Euler characteristic, as an alternating
`finsum` over the Maslov degrees `m` of the coefficients in bidegree `(m, a)`. -/
theorem coeff_euler_eq_finsum (P : Series) (a : ℤ) :
    (euler P).coeff a = ∑ᶠ m : ℤ, (m.negOnePow : ℤ) * P.coeff (m, a) := by
  classical
  have hinj : Set.InjOn Prod.fst (P.coeff.support.filter (·.2 = a) : Set (ℤ × ℤ)) :=
    fun g hg g' hg' h ↦
      Prod.ext h ((Finset.mem_filter.1 hg).2.trans (Finset.mem_filter.1 hg').2.symm)
  rw [finsum_eq_sum_of_support_subset _ (s := (P.coeff.support.filter (·.2 = a)).image Prod.fst)
      fun m hm ↦ Finset.mem_image.2 ⟨(m, a), Finset.mem_filter.2
        ⟨Finsupp.mem_support_iff.2 fun h ↦ hm (by simp [h]), rfl⟩, rfl⟩,
    Finset.sum_image hinj, coeff_euler, Finsupp.sum, ← Finset.sum_filter]
  exact Finset.sum_congr rfl fun g hg ↦ by rw [← (Finset.mem_filter.1 hg).2]

/-- The Maslov-graded Euler characteristic, as a monoid homomorphism on bidegrees: bidegree
`(m, a)` contributes `(-1)^m T^m`. -/
noncomputable def maslovEulerMonoidHom : Multiplicative (ℤ × ℤ) →* ℤ[T;T⁻¹] where
  toFun g := single g.toAdd.1 (g.toAdd.1.negOnePow : ℤ)
  map_one' := rfl
  map_mul' g h := by
    simp only [toAdd_mul, Prod.fst_add, Int.negOnePow_add, Units.val_mul, single_mul_single]

/-- The Maslov-graded Euler characteristic of a finite-dimensional bigraded vector space: the
Laurent polynomial whose `T^m` coefficient is `(-1)^m` times the total dimension in Maslov
grading `m`. Equivalently, it is the Poincaré polynomial of the Maslov grading alone, evaluated at
`-T`.

It agrees with the Alexander-graded `TauCeti.Bigraded.euler` on diagonal series. -/
noncomputable def maslovEuler : Series →+* ℤ[T;T⁻¹] :=
  liftNCRingHom (Nat.castRingHom _) maslovEulerMonoidHom fun _ _ => Commute.all _ _

/-- The Maslov-graded Euler characteristic of a series concentrated in one bidegree. -/
@[simp]
theorem maslovEuler_single (m a : ℤ) (r : ℕ) :
    maslovEuler (single (m, a) r) = (r : ℤ[T;T⁻¹]) * single m (m.negOnePow : ℤ) :=
  liftNCRingHom_single _ _ _ _ _

/-- The coefficient of `T^m` in the Maslov-graded Euler characteristic is `(-1)^m` times the
total dimension in Maslov grading `m`. -/
theorem coeff_maslovEuler (P : Series) (m : ℤ) :
    (maslovEuler P).coeff m =
      P.coeff.sum fun g c ↦ if g.1 = m then (g.1.negOnePow : ℤ) * c else 0 := by
  induction P using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add P Q hP hQ =>
    rw [map_add, coeff_add, add_apply, hP, hQ, coeff_add,
      Finsupp.sum_add_index' (by simp) (fun _ _ _ ↦ by split_ifs <;> simp [mul_add])]
  | single g r =>
    obtain ⟨m', a⟩ := g
    rw [maslovEuler_single, coeff_single, Finsupp.sum_single_index (by simp),
      AddMonoidAlgebra.natCast_def, single_mul_single, zero_add, coeff_single,
      Finsupp.single_apply]
    split_ifs <;> simp_all [mul_comm]

/-- **The two Euler characteristics agree exactly on diagonal series**, for a series with no
coefficients strictly on one side of the diagonal: none strictly below it (bidegrees `(m, a)` with
`a < m`), or none strictly above it (bidegrees with `m < a`). Some such triangularity hypothesis is
needed: the series with coefficient one in bidegrees `(0, 2)` and `(2, 0)` has equal Euler
characteristics `1 + T^2` but is not diagonal. -/
theorem euler_eq_maslovEuler_iff_isDiagonal (P : Series)
    (hP : (∀ m a : ℤ, a < m → P.coeff (m, a) = 0) ∨ ∀ m a : ℤ, m < a → P.coeff (m, a) = 0) :
    euler P = maslovEuler P ↔ IsDiagonal P := by
  classical
  constructor
  · intro h
    by_contra hdiag
    obtain ⟨m, a, hma, hc⟩ : ∃ m a : ℤ, m ≠ a ∧ P.coeff (m, a) ≠ 0 := by
      simpa [IsDiagonal] using hdiag
    -- Let `S` be the set of off-diagonal summands, all of which lie on one side of the diagonal.
    set S := P.coeff.support.filter fun g ↦ g.1 ≠ g.2
    have hS : (S.image Prod.fst).Nonempty :=
      ⟨m, Finset.mem_image.mpr
        ⟨(m, a), Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hc, hma⟩, rfl⟩⟩
    -- Pick a Maslov degree `m₀` of an off-diagonal summand that is not the Alexander degree of any
    -- off-diagonal summand: the least such Maslov degree if `S` lies above the diagonal, and the
    -- greatest one if `S` lies below it.
    obtain ⟨m₀, hm₀S, hm₀⟩ : ∃ m₀ ∈ S.image Prod.fst, ∀ g ∈ S, g.2 ≠ m₀ := by
      rcases hP with hP | hP
      · refine ⟨(S.image Prod.fst).min' hS, Finset.min'_mem _ _, fun g hg h2 ↦ ?_⟩
        obtain ⟨hg, hne⟩ := Finset.mem_filter.mp hg
        have hle : g.1 ≤ g.2 := not_lt.mp fun hlt ↦ Finsupp.mem_support_iff.mp hg (hP _ _ hlt)
        have hmin := (S.image Prod.fst).min'_le _
          (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hg, hne⟩))
        exact hne (le_antisymm hle (h2 ▸ hmin))
      · refine ⟨(S.image Prod.fst).max' hS, Finset.max'_mem _ _, fun g hg h2 ↦ ?_⟩
        obtain ⟨hg, hne⟩ := Finset.mem_filter.mp hg
        have hle : g.2 ≤ g.1 := not_lt.mp fun hlt ↦ Finsupp.mem_support_iff.mp hg (hP _ _ hlt)
        have hmax := (S.image Prod.fst).le_max' _
          (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hg, hne⟩))
        exact hne (le_antisymm (h2 ▸ hmax) hle)
    obtain ⟨g₀, hg₀S, hg₀⟩ := Finset.mem_image.mp hm₀S
    -- The coefficient of `T^m₀` in the Maslov-graded Euler characteristic counts every summand of
    -- Maslov degree `m₀` with the same sign, while in the Alexander-graded one only the summand
    -- in bidegree `(m₀, m₀)` survives. So the two differ by the off-diagonal part in Maslov
    -- degree `m₀`, which contains the summand `g₀`.
    have hterm : ∀ g ∈ P.coeff.support,
        (if g.2 = m₀ then (g.1.negOnePow : ℤ) * P.coeff g else 0) =
          (if g.1 = m₀ then (g.1.negOnePow : ℤ) * P.coeff g else 0) -
            (m₀.negOnePow : ℤ) * (if g.1 = m₀ ∧ g.2 ≠ m₀ then (P.coeff g : ℤ) else 0) := by
      intro g hg
      by_cases h1 : g.1 = m₀
      · by_cases h2 : g.2 = m₀ <;> simp [h1, h2]
      · have h2 : g.2 ≠ m₀ := fun h2 ↦
          hm₀ g (Finset.mem_filter.mpr ⟨hg, fun h12 ↦ h1 (h12.trans h2)⟩) h2
        simp [h1, h2]
    have hcoeff := congrArg (fun f : ℤ[T;T⁻¹] ↦ f.coeff m₀) h
    simp only [coeff_euler, coeff_maslovEuler, Finsupp.sum] at hcoeff
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, sub_eq_self, ← Finset.mul_sum,
      mul_eq_zero, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ by positivity)] at hcoeff
    rcases hcoeff with hunit | hzero
    · exact Units.ne_zero _ hunit
    · have hg₀ne : g₀.2 ≠ m₀ := hm₀ g₀ hg₀S
      have := hzero g₀ (Finset.mem_filter.mp hg₀S).1
      simp only [hg₀, hg₀ne, ne_eq, not_false_eq_true, and_self, ite_true] at this
      exact Finsupp.mem_support_iff.mp (Finset.mem_filter.mp hg₀S).1 (by exact_mod_cast this)
  · intro hdiag
    ext a
    rw [coeff_euler, coeff_maslovEuler]
    refine Finsupp.sum_congr fun g hg ↦ ?_
    have : g.1 = g.2 := by
      by_contra hne
      exact Finsupp.mem_support_iff.mp hg (hdiag g.1 g.2 hne)
    simp [this]

end Euler

section Reindex

open AddMonoidAlgebra

/-- The action of an additive automorphism `e` of the bidegrees on bigraded Poincaré series: the
series of the bigraded vector space whose piece in bidegree `e g` is the piece of the original
space in bidegree `g`. It is an algebra automorphism, so it is compatible with tensor products. -/
noncomputable def reindex (e : ℤ × ℤ ≃+ ℤ × ℤ) : Series ≃ₐ[ℕ] Series :=
  domCongr ℕ ℕ e

variable (e : ℤ × ℤ ≃+ ℤ × ℤ)

/-- The coefficient of the reindexed series in bidegree `g` is the coefficient of the original
series in bidegree `e.symm g`. -/
@[simp]
theorem coeff_reindex (P : Series) (g : ℤ × ℤ) : (reindex e P).coeff g = P.coeff (e.symm g) :=
  coeff_domCongr _ _ _

/-- Reindexing moves a series concentrated in bidegree `g` to bidegree `e g`. -/
@[simp]
theorem reindex_single (g : ℤ × ℤ) (r : ℕ) : reindex e (single g r) = single (e g) r :=
  domCongr_single _ _ _

/-- The inverse of reindexing along `e` is reindexing along `e.symm`. -/
@[simp]
theorem reindex_symm : (reindex e).symm = reindex e.symm :=
  domCongr_symm _

/-- Reindexing preserves the total dimension. -/
@[simp]
theorem totalDim_reindex (P : Series) : totalDim (reindex e P) = totalDim P := by
  induction P using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add P Q hP hQ => rw [map_add, map_add, map_add, hP, hQ]
  | single g r => rw [reindex_single, totalDim_single, totalDim_single]

/-- If `e` negates the Alexander degree and keeps the parity of the Maslov degree, reindexing
along `e` inverts the Alexander variable of the Euler characteristic: a class of bidegree
`(m, a)` contributes `(-1)^m T^a`, and its image `(-1)^m T^(-a)`. -/
theorem euler_reindex (he₁ : ∀ g, (e g).1.negOnePow = g.1.negOnePow)
    (he₂ : ∀ g, (e g).2 = -g.2) (P : Series) :
    euler (reindex e P) = LaurentPolynomial.invert (euler P) := by
  induction P using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | single g r =>
    obtain ⟨m, a⟩ := g
    have hinv : LaurentPolynomial.invert (single a ((m.negOnePow : ℤˣ) : ℤ)) =
        single (-a) ((m.negOnePow : ℤˣ) : ℤ) := by
      rw [LaurentPolynomial.single_eq_C_mul_T, map_mul, LaurentPolynomial.invert_C,
        LaurentPolynomial.invert_T, ← LaurentPolynomial.single_eq_C_mul_T]
    rw [reindex_single, ← Prod.mk.eta (p := e (m, a)), euler_single, euler_single, map_mul,
      map_natCast, hinv, he₁, he₂]

end Reindex

end Bigraded

end TauCeti
