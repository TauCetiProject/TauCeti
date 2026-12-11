/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MvPolynomial.Division
public import TauCeti.Algebra.MvPolynomial.Laurent.Order
public import TauCeti.Algebra.MvPolynomial.Laurent.Polynomial
public import TauCeti.Algebra.MvPolynomial.Laurent.Sum

import Mathlib.Algebra.MonoidAlgebra.Support

/-!
# Denominator vectors and reduced numerators of Laurent polynomials

Every nonzero multivariable Laurent polynomial `p : LaurentRing R K` factors uniquely as
`MvPolynomial.toLaurent N * AddMonoidAlgebra.single (-d) 1`, where `d : K →₀ ℤ` is the
coordinatewise denominator vector of `p` (`denominatorVector p`, taking `i ↦ -min_{m ∈ supp p} m i`)
and `N : MvPolynomial K R` is the reduced numerator (`reducedNumerator p`), a nonzero multivariate
polynomial divisible by no variable `X i`. Over a commutative semiring without zero divisors, both
`denominatorVector` and `reducedNumerator` are multiplicative on nonzero elements.

We also compare `denominatorVector` with `LaurentRing.variableOrder` over a domain, with variable
reindexing (`LaurentRing.renameEquiv`), with injective coefficient changes
(`AddMonoidAlgebra.mapRingHom`), and with variable regrouping (`LaurentRing.sumAlgEquiv`).

## References

* S. Fomin and A. Zelevinsky, *Cluster algebras II: Finite type classification*,
  Inventiones Mathematicae 154 (2003), §1 and §5.
-/

public section

noncomputable section

open AddMonoidAlgebra

namespace TauCeti.LaurentRing

variable {R K : Type*}

section CommSemiring

variable [CommSemiring R]

private theorem coeff_support_nonempty_iff {p : LaurentRing R K} :
    p.coeff.support.Nonempty ↔ p ≠ 0 := by
  rw [Finsupp.support_nonempty_iff, ne_eq, coeff_eq_zero]

private theorem finite_support_neg_inf' {p : LaurentRing R K} (hp : p ≠ 0) :
    (Function.support fun i ↦
      -p.coeff.support.inf' (coeff_support_nonempty_iff.mpr hp) fun a ↦ a i).Finite := by
  classical
  have hsub : (Function.support fun i ↦
      -p.coeff.support.inf' (coeff_support_nonempty_iff.mpr hp) fun a ↦ a i) ⊆
      ↑(p.coeff.support.biUnion Finsupp.support) := by
    intro i hi
    rw [Function.mem_support, ne_eq, neg_eq_zero] at hi
    by_contra hnot
    apply hi
    refine le_antisymm ?_ ?_
    · obtain ⟨a₀, ha₀⟩ := coeff_support_nonempty_iff.mpr hp
      have ha₀i : a₀ i = 0 := by
        by_contra hne
        exact hnot (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨a₀, ha₀,
          Finsupp.mem_support_iff.mpr hne⟩))
      exact (Finset.inf'_le (fun a ↦ a i) ha₀).trans_eq ha₀i
    · refine Finset.le_inf' _ _ fun a ha ↦ ?_
      have hai : a i = 0 := by
        by_contra hne
        exact hnot (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨a, ha,
          Finsupp.mem_support_iff.mpr hne⟩))
      exact hai.ge
  exact (Finset.finite_toSet _).subset hsub

/-- The denominator vector `d : K →₀ ℤ` of a Laurent polynomial `p`, defined as `0` for `p = 0`
and `d i = -min_{a ∈ supp p} a i` for `p ≠ 0`. -/
def denominatorVector (p : LaurentRing R K) : K →₀ ℤ :=
  open scoped Classical in
  if hp : p = 0 then 0
  else Finsupp.ofSupportFinite
    (fun i ↦ -p.coeff.support.inf' (coeff_support_nonempty_iff.mpr hp) fun a ↦ a i)
    (finite_support_neg_inf' hp)

@[simp]
theorem denominatorVector_zero : denominatorVector (0 : LaurentRing R K) = 0 := by
  classical
  simp [denominatorVector]

/-- At each variable `i`, the denominator vector of a nonzero Laurent polynomial is the negation
of the minimum exponent of `i` in its support. -/
theorem denominatorVector_apply {p : LaurentRing R K} (hp : p ≠ 0) (i : K) :
    denominatorVector p i =
      -p.coeff.support.inf' (Finsupp.support_nonempty_iff.mpr (mt coeff_eq_zero.mp hp))
        fun a ↦ a i := by
  classical
  simp [denominatorVector, hp]

/-- Every exponent vector in the support of `p` is bounded below coordinatewise by
`-denominatorVector p`. -/
theorem neg_denominatorVector_le_of_mem_support {p : LaurentRing R K} {a : K →₀ ℤ}
    (ha : a ∈ p.coeff.support) (i : K) :
    -denominatorVector p i ≤ a i := by
  have hp : p ≠ 0 := coeff_support_nonempty_iff.mp ⟨a, ha⟩
  rw [denominatorVector_apply hp, neg_neg]
  exact Finset.inf'_le (fun b ↦ b i) ha

/-- Every variable attains `-denominatorVector p i` at some exponent vector in the support of a
nonzero Laurent polynomial `p`. -/
theorem exists_mem_support_eq_neg_denominatorVector {p : LaurentRing R K} (hp : p ≠ 0) (i : K) :
    ∃ a ∈ p.coeff.support, a i = -denominatorVector p i := by
  rw [denominatorVector_apply hp, neg_neg]
  obtain ⟨a, ha, hai⟩ := Finset.exists_mem_eq_inf' (coeff_support_nonempty_iff.mpr hp) fun a ↦ a i
  exact ⟨a, ha, hai.symm⟩

@[simp]
theorem denominatorVector_single {m : K →₀ ℤ} {r : R} (hr : r ≠ 0) :
    denominatorVector (single m r) = -m := by
  ext i
  have hne : (single m r : LaurentRing R K) ≠ 0 := by simp [hr]
  rw [denominatorVector_apply hne]
  simp [hr]

@[simp]
theorem denominatorVector_X [Nontrivial R] (i : K) :
    denominatorVector (X i : LaurentRing R K) = -Finsupp.single i 1 := by
  rw [X_def, denominatorVector_single one_ne_zero]

@[simp]
theorem denominatorVector_one [Nontrivial R] :
    denominatorVector (1 : LaurentRing R K) = 0 := by
  rw [one_def, denominatorVector_single one_ne_zero, neg_zero]

/-- Multiplying a nonzero Laurent polynomial by a monic monomial shifts its denominator vector
by the negative of the exponent. -/
theorem denominatorVector_mul_single {p : LaurentRing R K} (hp : p ≠ 0) (m : K →₀ ℤ) :
    denominatorVector (p * single m (1 : R)) = denominatorVector p - m := by
  have hpm : p * single m (1 : R) ≠ 0 := by
    intro hzero
    have := congrArg (· * single (-m) (1 : R)) hzero
    simp only [mul_assoc, single_mul_single, add_neg_cancel, mul_one, ← one_def, zero_mul] at this
    exact hp this
  ext i
  rw [denominatorVector_apply hpm, Finsupp.sub_apply, denominatorVector_apply hp]
  have hsupp : (p * single m (1 : R)).coeff.support = p.coeff.support.map (addRightEmbedding m) :=
    support_coeff_mul_single p (1 : R) (fun _ ↦ by simp) m
  have heq :
      (p * single m (1 : R)).coeff.support.inf' (coeff_support_nonempty_iff.mpr hpm) (fun a ↦ a i) =
        p.coeff.support.inf' (coeff_support_nonempty_iff.mpr hp) (fun a ↦ a i + m i) := by
    refine le_antisymm ?_ ?_
    · refine Finset.le_inf' _ _ fun a ha ↦ ?_
      have ham : a + m ∈ (p * single m (1 : R)).coeff.support := by
        rw [hsupp]
        exact Finset.mem_map.mpr ⟨a, ha, rfl⟩
      have hle := Finset.inf'_le (fun b ↦ b i) ham
      simpa only [Finsupp.add_apply] using hle
    · refine Finset.le_inf' _ _ fun b hb ↦ ?_
      rw [hsupp, Finset.mem_map] at hb
      obtain ⟨a, ha, rfl⟩ := hb
      have hle := Finset.inf'_le (fun c ↦ c i + m i) ha
      simpa only [addRightEmbedding_apply, Finsupp.add_apply] using hle
  rw [heq]
  have hshift :
      p.coeff.support.inf' (coeff_support_nonempty_iff.mpr hp) (fun a ↦ a i + m i) =
        p.coeff.support.inf' (coeff_support_nonempty_iff.mpr hp) (fun a ↦ a i) + m i := by
    refine le_antisymm ?_ ?_
    · obtain ⟨a, ha, hai⟩ := Finset.exists_mem_eq_inf' (coeff_support_nonempty_iff.mpr hp)
        fun a ↦ a i
      have hle := Finset.inf'_le (fun b ↦ b i + m i) ha
      simpa only [hai] using hle
    · refine Finset.le_inf' _ _ fun a ha ↦ add_le_add_left (Finset.inf'_le _ ha) (m i)
  rw [hshift]
  omega

/-- A nonzero polynomial has zero denominator vector as a Laurent polynomial if and only if no
variable divides it. -/
theorem denominatorVector_toLaurent_eq_zero_iff {q : MvPolynomial K R} (hq : q ≠ 0) :
    denominatorVector (MvPolynomial.toLaurent q) = 0 ↔ ∀ i, ¬ MvPolynomial.X i ∣ q := by
  classical
  have hne : MvPolynomial.toLaurent q ≠ 0 := MvPolynomial.toLaurent_ne_zero.mpr hq
  constructor
  · intro h i hdvd
    obtain ⟨m, hm_supp, hm_eq⟩ := Finset.exists_mem_eq_inf'
      (coeff_support_nonempty_iff.mpr hne) fun a ↦ a i
    have hmi : m i = 0 := by
      have hi := congrArg (fun v : K →₀ ℤ ↦ v i) h
      rw [denominatorVector_apply hne, Finsupp.zero_apply, neg_eq_zero, hm_eq] at hi
      exact hi
    rw [MvPolynomial.support_toLaurent, Finset.mem_image] at hm_supp
    obtain ⟨s, hs, rfl⟩ := hm_supp
    have hsi : s i ≠ 0 := MvPolynomial.X_dvd_iff.mp hdvd s hs
    exact hsi (by simpa using hmi)
  · intro hnot
    ext i
    rw [denominatorVector_apply hne, Finsupp.zero_apply, neg_eq_zero]
    refine le_antisymm ?_ ?_
    · by_contra! hpos
      have hdvd : MvPolynomial.X i ∣ q := MvPolynomial.X_dvd_iff.mpr fun s hs ↦ by
        have hmem : s.mapRange Nat.cast Nat.cast_zero ∈
            (MvPolynomial.toLaurent q).coeff.support := by
          rw [MvPolynomial.support_toLaurent]
          exact Finset.mem_image_of_mem _ hs
        have hle := hpos.trans_le (Finset.inf'_le (fun a ↦ a i) hmem)
        simp only [Finsupp.mapRange_apply] at hle
        omega
      exact hnot i hdvd
    · refine Finset.le_inf' _ _ fun m hm ↦ ?_
      rw [MvPolynomial.support_toLaurent, Finset.mem_image] at hm
      obtain ⟨s, -, rfl⟩ := hm
      simp

private theorem mul_single_denominatorVector_mem_range_toLaurent (p : LaurentRing R K) :
    p * single (denominatorVector p) (1 : R) ∈
      (MvPolynomial.toLaurent : MvPolynomial K R →ₐ[R] LaurentRing R K).range := by
  classical
  rw [MvPolynomial.mem_range_toLaurent_iff]
  intro m hm i
  by_cases hp : p = 0
  · simp [hp] at hm
  · rw [support_coeff_mul_single p (1 : R) (fun _ ↦ by simp), Finset.mem_map] at hm
    obtain ⟨a, ha, rfl⟩ := hm
    have hle := neg_denominatorVector_le_of_mem_support ha i
    simp only [addRightEmbedding_apply, Finsupp.add_apply]
    omega

/-- The reduced polynomial numerator `N : MvPolynomial K R` of `p : LaurentRing R K`, satisfying
`toLaurent N = p * single (denominatorVector p) 1`. -/
def reducedNumerator (p : LaurentRing R K) : MvPolynomial K R :=
  ((AlgHom.mem_range _).mp (mul_single_denominatorVector_mem_range_toLaurent p)).choose

@[simp]
theorem toLaurent_reducedNumerator (p : LaurentRing R K) :
    MvPolynomial.toLaurent (reducedNumerator p) = p * single (denominatorVector p) (1 : R) :=
  ((AlgHom.mem_range _).mp (mul_single_denominatorVector_mem_range_toLaurent p)).choose_spec

/-- Every Laurent polynomial factors as `toLaurent (reducedNumerator p)` times the monomial
`single (-denominatorVector p) 1`. -/
theorem eq_toLaurent_reducedNumerator_mul_single (p : LaurentRing R K) :
    p = MvPolynomial.toLaurent (reducedNumerator p) * single (-denominatorVector p) (1 : R) := by
  rw [toLaurent_reducedNumerator, mul_assoc, single_mul_single, add_neg_cancel, mul_one, ← one_def,
    mul_one]

@[simp]
theorem reducedNumerator_zero : reducedNumerator (0 : LaurentRing R K) = 0 := by
  apply MvPolynomial.toLaurent_injective
  simp

@[simp]
theorem reducedNumerator_eq_zero_iff {p : LaurentRing R K} :
    reducedNumerator p = 0 ↔ p = 0 := by
  constructor
  · intro h
    have hp := p.eq_toLaurent_reducedNumerator_mul_single
    rw [h, map_zero, zero_mul] at hp
    exact hp
  · rintro rfl
    exact reducedNumerator_zero

theorem reducedNumerator_ne_zero_iff {p : LaurentRing R K} :
    reducedNumerator p ≠ 0 ↔ p ≠ 0 :=
  reducedNumerator_eq_zero_iff.not

/-- No variable `X i` divides the reduced numerator of a nonzero Laurent polynomial. -/
theorem not_X_dvd_reducedNumerator {p : LaurentRing R K} (hp : p ≠ 0) (i : K) :
    ¬ MvPolynomial.X i ∣ reducedNumerator p := by
  refine (denominatorVector_toLaurent_eq_zero_iff (reducedNumerator_ne_zero_iff.mpr hp)).mp ?_ i
  rw [toLaurent_reducedNumerator, denominatorVector_mul_single hp, sub_self]

@[simp]
theorem reducedNumerator_single {m : K →₀ ℤ} {r : R} (hr : r ≠ 0) :
    reducedNumerator (single m r : LaurentRing R K) = MvPolynomial.C r := by
  apply MvPolynomial.toLaurent_injective
  rw [toLaurent_reducedNumerator, denominatorVector_single hr, single_mul_single,
    add_neg_cancel, mul_one, MvPolynomial.C_apply, MvPolynomial.toLaurent_monomial,
    Finsupp.mapRange_zero]

@[simp]
theorem reducedNumerator_X [Nontrivial R] (i : K) :
    reducedNumerator (X i : LaurentRing R K) = 1 := by
  rw [X_def, reducedNumerator_single one_ne_zero, map_one]

@[simp]
theorem reducedNumerator_one [Nontrivial R] :
    reducedNumerator (1 : LaurentRing R K) = 1 := by
  rw [one_def, reducedNumerator_single one_ne_zero, map_one]

/-- A Laurent polynomial lies in the polynomial subring if and only if its denominator vector is
nonpositive everywhere. -/
theorem mem_range_toLaurent_iff_denominatorVector_nonpos {p : LaurentRing R K} :
    p ∈ (MvPolynomial.toLaurent : MvPolynomial K R →ₐ[R] LaurentRing R K).range ↔
      denominatorVector p ≤ 0 := by
  rw [MvPolynomial.mem_range_toLaurent_iff]
  constructor
  · intro h i
    by_cases hp : p = 0
    · simp [hp]
    · obtain ⟨a, ha, hai⟩ := exists_mem_support_eq_neg_denominatorVector hp i
      exact neg_nonneg.mp (hai ▸ h a ha i)
  · intro h m hm i
    have hle := neg_denominatorVector_le_of_mem_support hm i
    have hi : denominatorVector p i ≤ 0 := h i
    omega

/-- A nonzero polynomial divisible by no variable is its own reduced numerator. -/
theorem reducedNumerator_toLaurent_of_forall_not_X_dvd {q : MvPolynomial K R} (hq : q ≠ 0)
    (hX : ∀ i, ¬ MvPolynomial.X i ∣ q) :
    reducedNumerator (MvPolynomial.toLaurent q) = q := by
  apply MvPolynomial.toLaurent_injective
  rw [toLaurent_reducedNumerator, (denominatorVector_toLaurent_eq_zero_iff hq).mpr hX, ← one_def,
    mul_one]

/-- Uniqueness of the reduced numerator and denominator vector: any factorization
`p = toLaurent N * single (-d) 1` with `N ≠ 0` divisible by no variable recovers
`d = denominatorVector p` and `N = reducedNumerator p`. -/
theorem eq_denominatorVector_and_reducedNumerator_of_eq_toLaurent_mul_single
    {p : LaurentRing R K} {d : K →₀ ℤ} {N : MvPolynomial K R} (hN : N ≠ 0)
    (hX : ∀ i, ¬ MvPolynomial.X i ∣ N)
    (hp : p = MvPolynomial.toLaurent N * single (-d) (1 : R)) :
    d = denominatorVector p ∧ N = reducedNumerator p := by
  have hp0 : p ≠ 0 := by
    intro hzero
    have hmul := congrArg (· * single d (1 : R)) hzero
    rw [hp, mul_assoc, single_mul_single, neg_add_cancel, mul_one, ← one_def, mul_one, zero_mul]
      at hmul
    exact MvPolynomial.toLaurent_ne_zero.mpr hN hmul
  have hmul : p * single d (1 : R) = MvPolynomial.toLaurent N := by
    rw [hp, mul_assoc, single_mul_single, neg_add_cancel, mul_one, ← one_def, mul_one]
  have hd : d = denominatorVector p := by
    have hdv := congrArg denominatorVector hmul
    rw [denominatorVector_mul_single hp0, (denominatorVector_toLaurent_eq_zero_iff hN).mpr hX]
      at hdv
    exact (sub_eq_zero.mp hdv).symm
  refine ⟨hd, MvPolynomial.toLaurent_injective ?_⟩
  rw [toLaurent_reducedNumerator, ← hd, hmul]

end CommSemiring

section NoZeroDivisors

variable [CommSemiring R] [NoZeroDivisors R]

private theorem denominatorVector_and_reducedNumerator_mul
    {p q : LaurentRing R K} (hp : p ≠ 0) (hq : q ≠ 0) :
    denominatorVector p + denominatorVector q = denominatorVector (p * q) ∧
      reducedNumerator p * reducedNumerator q = reducedNumerator (p * q) := by
  have hpqN : reducedNumerator p * reducedNumerator q ≠ 0 :=
    mul_ne_zero (reducedNumerator_ne_zero_iff.mpr hp) (reducedNumerator_ne_zero_iff.mpr hq)
  have hX : ∀ i, ¬ MvPolynomial.X i ∣ reducedNumerator p * reducedNumerator q := fun i h ↦ by
    rcases MvPolynomial.X_dvd_mul_iff_of_noZeroDivisors.mp h with hp' | hq'
    · exact not_X_dvd_reducedNumerator hp i hp'
    · exact not_X_dvd_reducedNumerator hq i hq'
  have hfac : p * q = MvPolynomial.toLaurent (reducedNumerator p * reducedNumerator q) *
      single (-(denominatorVector p + denominatorVector q)) (1 : R) := by
    conv_lhs =>
      rw [p.eq_toLaurent_reducedNumerator_mul_single, q.eq_toLaurent_reducedNumerator_mul_single]
    rw [mul_mul_mul_comm, ← map_mul, single_mul_single, mul_one, ← neg_add]
  exact eq_denominatorVector_and_reducedNumerator_of_eq_toLaurent_mul_single hpqN hX hfac

/-- Over a commutative semiring without zero divisors, `denominatorVector` is additive on
nonzero products. -/
theorem denominatorVector_mul {p q : LaurentRing R K} (hp : p ≠ 0) (hq : q ≠ 0) :
    denominatorVector (p * q) = denominatorVector p + denominatorVector q :=
  (denominatorVector_and_reducedNumerator_mul hp hq).1.symm

/-- Over a commutative semiring without zero divisors, `reducedNumerator` is multiplicative on
nonzero products. -/
theorem reducedNumerator_mul {p q : LaurentRing R K} (hp : p ≠ 0) (hq : q ≠ 0) :
    reducedNumerator (p * q) = reducedNumerator p * reducedNumerator q :=
  (denominatorVector_and_reducedNumerator_mul hp hq).2.symm

/-- Over a nontrivial commutative semiring without zero divisors, `denominatorVector` scales by
the exponent on powers of nonzero Laurent polynomials. -/
theorem denominatorVector_pow [Nontrivial R] {p : LaurentRing R K} (hp : p ≠ 0) (n : ℕ) :
    denominatorVector (p ^ n) = n • denominatorVector p := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, denominatorVector_mul (pow_ne_zero n hp) hp, ih, succ_nsmul]

/-- Over a nontrivial commutative semiring without zero divisors, `reducedNumerator` commutes with
natural powers on nonzero Laurent polynomials. -/
theorem reducedNumerator_pow [Nontrivial R] {p : LaurentRing R K} (hp : p ≠ 0) (n : ℕ) :
    reducedNumerator (p ^ n) = reducedNumerator p ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, reducedNumerator_mul (pow_ne_zero n hp) hp, ih, pow_succ]

end NoZeroDivisors

section Comparisons

/-- Over a domain, the variable order of a nonzero Laurent polynomial is the negation of its
denominator vector. -/
theorem variableOrder_algebraMap_eq_neg_denominatorVector {R K F : Type*} [CommRing R] [IsDomain R]
    [Field F] [Algebra (LaurentRing R K) F] [IsFractionRing (LaurentRing R K) F]
    {p : LaurentRing R K} (hp : p ≠ 0) (i : K) :
    variableOrder R i (algebraMap (LaurentRing R K) F p) = (-denominatorVector p i : ℤ) := by
  classical
  rw [variableOrder_algebraMap, denominatorVector_apply hp, neg_neg]
  refine le_antisymm ?_ ?_
  · obtain ⟨m, hm_supp, hm_eq⟩ := Finset.exists_mem_eq_inf'
      (coeff_support_nonempty_iff.mpr hp) fun m ↦ m i
    rw [hm_eq]
    exact Finset.inf_le hm_supp
  · exact Finset.le_inf fun m hm ↦ WithTop.coe_le_coe.mpr (Finset.inf'_le (fun a ↦ a i) hm)

/-- Reindexing the variables of a Laurent polynomial maps its denominator vector accordingly. -/
theorem denominatorVector_renameEquiv [CommSemiring R] {K' : Type*} (e : K ≃ K')
    (p : LaurentRing R K) :
    denominatorVector (renameEquiv R e p) = (denominatorVector p).mapDomain e := by
  classical
  by_cases hp : p = 0
  · subst hp
    simp
  have hpe : renameEquiv R e p ≠ 0 :=
    (map_ne_zero_iff _ (renameEquiv R e).injective).mpr hp
  ext i'
  obtain ⟨i, rfl⟩ := e.surjective i'
  rw [denominatorVector_apply hpe, Finsupp.mapDomain_equiv_apply, Equiv.symm_apply_apply,
    denominatorVector_apply hp]
  have hsupp : (renameEquiv R e p).coeff.support =
      p.coeff.support.image (Finsupp.mapDomain e) := by
    rw [renameEquiv_apply, rename_apply, coeff_mapDomain]
    exact Finsupp.mapDomain_support_of_injective (Finsupp.mapDomain_injective e.injective) p.coeff
  have hinf :
      (renameEquiv R e p).coeff.support.inf'
          (coeff_support_nonempty_iff.mpr hpe) (fun b ↦ b (e i)) =
        p.coeff.support.inf' (coeff_support_nonempty_iff.mpr hp) (fun a ↦ a i) := by
    refine le_antisymm ?_ ?_
    · refine Finset.le_inf' _ _ fun a ha ↦ ?_
      have ha' : a.mapDomain e ∈ (renameEquiv R e p).coeff.support := by
        rw [hsupp]
        exact Finset.mem_image_of_mem _ ha
      have hle := Finset.inf'_le (fun b ↦ b (e i)) ha'
      simpa only [Finsupp.mapDomain_apply_of_injective e.injective] using hle
    · refine Finset.le_inf' _ _ fun b hb ↦ ?_
      rw [hsupp, Finset.mem_image] at hb
      obtain ⟨a, ha, rfl⟩ := hb
      have hle := Finset.inf'_le (fun c ↦ c i) ha
      simpa only [Finsupp.mapDomain_apply_of_injective e.injective] using hle
  rw [hinf]

/-- Applying an injective coefficient homomorphism does not change the denominator vector. -/
theorem denominatorVector_mapRingHom [CommSemiring R] {S : Type*} [CommSemiring S]
    {φ : R →+* S} (hφ : Function.Injective φ) (p : LaurentRing R K) :
    denominatorVector (mapRingHom (K →₀ ℤ) φ p) = denominatorVector p := by
  by_cases hp : p = 0
  · subst hp
    simp
  have hφp : mapRingHom (K →₀ ℤ) φ p ≠ 0 :=
    (map_ne_zero_iff _ (AddMonoidAlgebra.mapRingHom_injective hφ)).mpr hp
  have hsupp : (mapRingHom (K →₀ ℤ) φ p).coeff.support = p.coeff.support := by
    ext m
    simp [Finsupp.mem_support_iff, map_eq_zero_iff φ hφ]
  ext i
  rw [denominatorVector_apply hφp, denominatorVector_apply hp]
  congr 1
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf' _ _ fun m hm ↦ ?_
    rw [← hsupp] at hm
    exact Finset.inf'_le (fun a ↦ a i) hm
  · refine Finset.le_inf' _ _ fun m hm ↦ ?_
    rw [hsupp] at hm
    exact Finset.inf'_le (fun a ↦ a i) hm

/-- Regrouping variables preserves the denominator vector on the left block of variables. -/
theorem denominatorVector_sumAlgEquiv_apply [CommSemiring R] {J : Type*}
    (p : LaurentRing R (K ⊕ J)) (k : K) :
    denominatorVector (sumAlgEquiv R K J p) k = denominatorVector p (Sum.inl k) := by
  by_cases hp : p = 0
  · subst hp
    simp
  have hsp : sumAlgEquiv R K J p ≠ 0 := by
    simpa [map_eq_zero_iff] using hp
  rw [denominatorVector_apply hsp, denominatorVector_apply hp]
  congr 1
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf' _ _ fun m hm ↦ ?_
    obtain ⟨a, b, rfl⟩ : ∃ a b, Finsupp.sumFinsuppAddEquivProdFinsupp.symm (a, b) = m :=
      ⟨(Finsupp.sumFinsuppAddEquivProdFinsupp m).1,
        (Finsupp.sumFinsuppAddEquivProdFinsupp m).2, by simp⟩
    have ha : a ∈ (sumAlgEquiv R K J p).coeff.support := by
      rw [Finsupp.mem_support_iff] at hm ⊢
      intro hzero
      apply hm
      rw [← coeff_coeff_sumAlgEquiv, hzero]
      rfl
    have hainf : (sumAlgEquiv R K J p).coeff.support.inf' (coeff_support_nonempty_iff.mpr hsp)
        (fun x ↦ x k) ≤ a k := Finset.inf'_le (fun x ↦ x k) ha
    simpa [Finsupp.sumFinsuppAddEquivProdFinsupp_symm_inl] using hainf
  · refine Finset.le_inf' _ _ fun a ha ↦ ?_
    have ha' : (sumAlgEquiv R K J p).coeff a ≠ 0 := Finsupp.mem_support_iff.mp ha
    obtain ⟨b, hb⟩ := coeff_support_nonempty_iff.mpr ha'
    have hm : Finsupp.sumFinsuppAddEquivProdFinsupp.symm (a, b) ∈ p.coeff.support := by
      rw [Finsupp.mem_support_iff, ← coeff_coeff_sumAlgEquiv]
      exact Finsupp.mem_support_iff.mp hb
    have hminf : p.coeff.support.inf' (coeff_support_nonempty_iff.mpr hp)
        (fun x ↦ x (Sum.inl k)) ≤
        (Finsupp.sumFinsuppAddEquivProdFinsupp.symm (a, b)) (Sum.inl k) :=
      Finset.inf'_le (fun x ↦ x (Sum.inl k)) hm
    simpa [Finsupp.sumFinsuppAddEquivProdFinsupp_symm_inl] using hminf

end Comparisons

end TauCeti.LaurentRing
