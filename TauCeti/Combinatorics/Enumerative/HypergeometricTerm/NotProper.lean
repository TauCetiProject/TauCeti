/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Combinatorics.Enumerative.HypergeometricTerm.Bivariate
public import TauCeti.Combinatorics.Enumerative.HypergeometricTerm.Proper
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import TauCeti.RingTheory.DedekindDomain.Circle
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# A hypergeometric term that is not proper

The function `F(n, k) = 1 / (n² + k² + 1)` is a bivariate hypergeometric term, but it is not proper:
the shift quotient `F(n + 1, k) / F(n, k)` is the shift ratio `ρ(1, 0)` of no proper hypergeometric
term `P(n, k) ∏ᵢ (aᵢ n + bᵢ k + cᵢ)! / ∏ⱼ (uⱼ n + vⱼ k + wⱼ)! · zᵏ`.

## Main results

* `TauCeti.HasShiftQuotients.unique`: the shift quotients of `F` are unique if the nonzero values of
  `F` lie on no algebraic curve.
* `TauCeti.hasShiftQuotients_inv_evalNK`: the shift quotients of `1 / Q(n, k)` for a polynomial `Q`
  without zeros on `ℕ × ℤ`.
* `TauCeti.isHypergeometricTerm₂_of_charP`: in characteristic `p` every function is a bivariate
  hypergeometric term.
* `TauCeti.RatFunc₂.irreducible_polyShift_iff`: a shift of a polynomial is irreducible if and
  only if the polynomial is.
* `TauCeti.ProperHypergeometricTerm.shiftRatio_one_zero_ne_div`: if `Q` is irreducible of total
  degree at least `2` and is associated to none of the shifts `Q(n + i, k)`, `i ≥ 1`, then
  `Q(n, k) / Q(n + 1, k)` is the shift ratio `ρ(1, 0)` of no proper hypergeometric term.
* `TauCeti.exists_evalNK_ne_zero`: in characteristic zero a nonzero polynomial has a nonzero value
  on `ℕ × ℤ`.
* `TauCeti.hasShiftQuotients_inv_sq_add_sq_add_one`,
  `TauCeti.isHypergeometricTerm₂_inv_sq_add_sq_add_one`,
  `TauCeti.not_hasShiftQuotients_shiftRatio_inv_sq_add_sq_add_one`: the example.

## Proof

The factorials contribute to `ρ(1, 0)` only products and quotients of affine forms, which have no
irreducible factor `Q(n + i, k)`. So if `ρ(1, 0) = Q(n, k) / Q(n + 1, k)`, the polynomial factor `P`
of the term satisfies `P(n + 1, k) Q(n + 1, k) A = P(n, k) Q(n, k) B` with `A` and `B` prime to a
given `Q(n + i, k)`. For `i = 0` this shows that `Q(n - 1, k)` divides `P`, and inductively that
`Q(n - i, k)` divides `P` for every `i ≥ 1`, which is impossible for `P ≠ 0`.

## References

* M. Petkovšek, H. S. Wilf, D. Zeilberger, *A = B*, A K Peters, 1996, p. 65.
* M. Kauers, P. Paule, *The Concrete Tetrahedron*, Texts and Monographs in Symbolic Computation,
  Springer, 2011, p. 94.
-/

public section

open MvPolynomial

namespace TauCeti

/-- The shifts of a polynomial are irreducible if and only if the polynomial is. -/
@[simp]
theorem RatFunc₂.irreducible_polyShift_iff {K : Type*} [CommRing K] {s t : ℤ}
    {Q : MvPolynomial (Fin 2) K} : Irreducible (RatFunc₂.polyShift s t Q) ↔ Irreducible Q :=
  MulEquiv.irreducible_iff (AlgEquiv.ofAlgHom (RatFunc₂.polyShift s t)
    (RatFunc₂.polyShift (-s) (-t)) (AlgHom.ext fun P ↦ by simp) (AlgHom.ext fun P ↦ by simp))

section Domain

variable {K : Type*} [CommRing K] [IsDomain K]

/-- The shift quotients of `F` are unique if the nonzero values of `F` lie on no algebraic curve,
that is, every polynomial `D ≠ 0` has `F(n, k) ≠ 0` and `D(n, k) ≠ 0` at some `(n, k)`. -/
theorem HasShiftQuotients.unique {F : ℕ → ℤ → K} {u v u' v' : RatFunc₂ K}
    (h : HasShiftQuotients F u v) (h' : HasShiftQuotients F u' v')
    (hF : ∀ D : MvPolynomial (Fin 2) K, D ≠ 0 → ∃ (n : ℕ) (k : ℤ), F n k ≠ 0 ∧ evalNK n k D ≠ 0) :
    u = u' ∧ v = v' := by
  obtain ⟨P₁, Q₁, P₂, Q₂, hQ₁, hQ₂, -, -, rfl, rfl, hrel⟩ := hasShiftQuotients_iff.1 h
  obtain ⟨P₁', Q₁', P₂', Q₂', hQ₁', hQ₂', -, -, rfl, rfl, hrel'⟩ := hasShiftQuotients_iff.1 h'
  have key {P Q P' Q' : MvPolynomial (Fin 2) K} (hQ : Q ≠ 0) (hQ' : Q' ≠ 0) (G : ℕ → ℤ → K)
      (hG : ∀ n k, evalNK n k Q * G n k = evalNK n k P * F n k)
      (hG' : ∀ n k, evalNK n k Q' * G n k = evalNK n k P' * F n k) :
      algebraMap _ (RatFunc₂ K) P / algebraMap _ _ Q = algebraMap _ _ P' / algebraMap _ _ Q' := by
    rw [div_eq_div_iff (by simpa using hQ) (by simpa using hQ'), ← map_mul, ← map_mul]
    congr 1
    by_contra hne
    obtain ⟨n, k, hFnk, hD⟩ := hF _ (sub_ne_zero.2 hne)
    refine hD (mul_left_cancel₀ hFnk ?_)
    simp only [map_sub, map_mul]
    linear_combination evalNK n k Q * hG' n k - evalNK n k Q' * hG n k
  exact ⟨key hQ₁ hQ₁' (fun n k ↦ F (n + 1) k) (fun n k ↦ (hrel n k).1) fun n k ↦ (hrel' n k).1,
    key hQ₂ hQ₂' (fun n k ↦ F n (k + 1)) (fun n k ↦ (hrel n k).2) fun n k ↦ (hrel' n k).2⟩

/-- In characteristic zero a nonzero polynomial has a nonzero value on `ℕ × ℤ`. -/
theorem exists_evalNK_ne_zero [CharZero K] {D : MvPolynomial (Fin 2) K} (hD : D ≠ 0) :
    ∃ (n : ℕ) (k : ℤ), evalNK n k D ≠ 0 := by
  by_contra! h
  refine hD (funext_set (fun _ ↦ Set.range ((↑) : ℕ → K))
    (fun _ ↦ Set.infinite_range_of_injective Nat.cast_injective) fun x hx ↦ ?_)
  obtain ⟨n, hn⟩ := hx 0 (Set.mem_univ _)
  obtain ⟨k, hk⟩ := hx 1 (Set.mem_univ _)
  have hx' : x = ![(n : K), ((k : ℤ) : K)] := by
    ext i
    fin_cases i <;> simp [hn, hk]
  rw [hx', map_zero]
  exact h n k

/-- The coefficient of `x_i ^ p` in `x_i ^ p - x_i`, `p > 1`, is `1`. -/
private theorem coeff_X_pow_sub_X {K : Type*} [CommRing K] {p : ℕ} (hp : 1 < p) (i : Fin 2) :
    (X i ^ p - X i : MvPolynomial (Fin 2) K).coeff (Finsupp.single i p) = 1 := by
  have h : Finsupp.single i p ≠ Finsupp.single i 1 := fun h ↦
    hp.ne' (Finsupp.single_injective i h)
  simp [coeff_X_pow, coeff_X, h]

/-- A divisor of `x_i ^ p - x_i`, `p > 1`, does not involve the other variable. -/
private theorem degreeOf_eq_zero_of_dvd {K : Type*} [CommRing K] [IsDomain K] {p : ℕ} (hp : 1 < p)
    {i j : Fin 2} (hij : j ≠ i) {d : MvPolynomial (Fin 2) K} (hd : d ∣ X i ^ p - X i) :
    d.degreeOf j = 0 := by
  have h0 : (X i ^ p - X i : MvPolynomial (Fin 2) K) ≠ 0 := fun h ↦ by
    simpa [h] using coeff_X_pow_sub_X (K := K) hp i
  obtain ⟨e, he⟩ := hd
  have h := congrArg (degreeOf j) he
  rw [degreeOf_mul_eq (by rintro rfl; simp_all) (by rintro rfl; simp_all)] at h
  have h1 := degreeOf_sub_le j (X i ^ p : MvPolynomial (Fin 2) K) (X i)
  have h2 := degreeOf_pow_le j (X i : MvPolynomial (Fin 2) K) p
  rw [degreeOf_X_of_ne hij] at h1 h2
  omega

/-- In characteristic `p` every function is a bivariate hypergeometric term: the relatively prime
polynomials `n ^ p - n` and `k ^ p - k` vanish at every point of `ℕ × ℤ`. -/
theorem isHypergeometricTerm₂_of_charP {K : Type*} [CommRing K] [IsDomain K] (p : ℕ) [NeZero p]
    [CharP K p] (F : ℕ → ℤ → K) : IsHypergeometricTerm₂ F := by
  have hp : p.Prime := (CharP.char_is_prime_or_zero K p).resolve_right (NeZero.ne p)
  have := Fact.mk hp
  have h0 : (X 0 ^ p - X 0 : MvPolynomial (Fin 2) K) ≠ 0 := fun h ↦ by
    simpa [h] using coeff_X_pow_sub_X (K := K) hp.one_lt 0
  have hrel : IsRelPrime (X 1 ^ p - X 1) (X 0 ^ p - X 0 : MvPolynomial (Fin 2) K) := by
    intro d h₁ h₂
    have hd : d = C (d.coeff 0) := by
      rw [← vars_eq_empty_iff_eq_C, Finset.eq_empty_iff_forall_notMem]
      intro i
      rw [mem_vars_iff_degreeOf_ne_zero, not_not]
      fin_cases i
      · exact degreeOf_eq_zero_of_dvd hp.one_lt (by decide) h₁
      · exact degreeOf_eq_zero_of_dvd hp.one_lt (by decide) h₂
    rw [hd] at h₂ ⊢
    exact (isUnit_of_dvd_one
      (coeff_X_pow_sub_X (K := K) hp.one_lt 0 ▸ (C_dvd_iff_dvd_coeff _ _).1 h₂ _)).map C
  have hn (n : ℕ) (k : ℤ) : evalNK n k (X 0 ^ p - X 0 : MvPolynomial (Fin 2) K) = 0 := by
    simp [show (n : K) ^ p = n by rw [← frobenius_def, map_natCast]]
  have hk (n : ℕ) (k : ℤ) : evalNK n k (X 1 ^ p - X 1 : MvPolynomial (Fin 2) K) = 0 := by
    simp [show (k : K) ^ p = k by rw [← frobenius_def, map_intCast]]
  exact (hasShiftQuotients_iff.2 ⟨_, _, _, _, h0, h0, hrel, hrel, rfl, rfl,
    fun n k ↦ by simp only [hn, hk, zero_mul, and_self]⟩).isHypergeometricTerm₂

/-- `x` is a quotient `A / B` of polynomials that `p` does not divide. -/
private def IsUnitAt (p : MvPolynomial (Fin 2) K) (x : RatFunc₂ K) : Prop :=
  ∃ A B : MvPolynomial (Fin 2) K, ¬p ∣ A ∧ ¬p ∣ B ∧ x = algebraMap _ _ A / algebraMap _ _ B

/-- For a prime `p` the property `IsUnitAt p` is multiplicative. -/
private theorem IsUnitAt.mul {p : MvPolynomial (Fin 2) K} (hp : Prime p) {x y : RatFunc₂ K}
    (hx : IsUnitAt p x) (hy : IsUnitAt p y) : IsUnitAt p (x * y) := by
  obtain ⟨A, B, hA, hB, rfl⟩ := hx
  obtain ⟨A', B', hA', hB', rfl⟩ := hy
  exact ⟨A * A', B * B', hp.not_dvd_mul hA hA', hp.not_dvd_mul hB hB', by
    rw [map_mul, map_mul, div_mul_div_comm]⟩

/-- The inverse of `A / B` is `B / A`. -/
private theorem IsUnitAt.inv {p : MvPolynomial (Fin 2) K} {x : RatFunc₂ K} (hx : IsUnitAt p x) :
    IsUnitAt p x⁻¹ := by
  obtain ⟨A, B, hA, hB, rfl⟩ := hx
  exact ⟨B, A, hB, hA, inv_div _ _⟩

/-- A prime `p` does not divide `1`. -/
private theorem isUnitAt_one {p : MvPolynomial (Fin 2) K} (hp : Prime p) :
    IsUnitAt p (1 : RatFunc₂ K) :=
  ⟨1, 1, hp.not_dvd_one, hp.not_dvd_one, by simp⟩

namespace ProperHypergeometricTerm

/-- A nonzero factorial shift ratio is a quotient of products of affine forms, so it has numerator
and denominator prime to every prime `p` that divides no nonzero affine form. -/
private theorem isUnitAt_factorialShiftRatio {p : MvPolynomial (Fin 2) K} (hp : Prime p)
    (hlf : ∀ abc : ℤ × ℤ × K, linearForm abc ≠ 0 → ¬p ∣ linearForm abc) {abc : ℤ × ℤ × K}
    {s t : ℤ} (h : factorialShiftRatio abc s t ≠ 0) :
    IsUnitAt p (factorialShiftRatio abc s t) := by
  have hlin (m : ℤ) (hm : algebraMap _ (RatFunc₂ K) (linearForm abc) + m ≠ 0) :
      IsUnitAt p (algebraMap _ (RatFunc₂ K) (linearForm abc) + m) := by
    have hform : algebraMap _ (RatFunc₂ K) (linearForm abc) + m =
        algebraMap _ _ (linearForm (abc.1, abc.2.1, abc.2.2 + m)) := by
      rw [← map_intCast (algebraMap (MvPolynomial (Fin 2) K) (RatFunc₂ K)), ← map_add]
      simp only [linearForm_def, map_add, map_intCast, add_assoc]
    rw [hform] at hm ⊢
    exact ⟨_, 1, hlf _ (by simpa using hm), hp.not_dvd_one, by simp⟩
  have hpoch (m : ℤ) (d : ℕ) (hm : (ascPochhammer (RatFunc₂ K) d).eval
      (algebraMap _ (RatFunc₂ K) (linearForm abc) + m) ≠ 0) :
      IsUnitAt p ((ascPochhammer (RatFunc₂ K) d).eval
        (algebraMap _ (RatFunc₂ K) (linearForm abc) + m)) := by
    rw [ascPochhammer_eval_eq_prod_range] at hm ⊢
    refine Finset.prod_induction _ _ (fun _ _ ↦ .mul hp) (isUnitAt_one hp) fun j hj ↦ ?_
    have hj0 := Finset.prod_ne_zero_iff.1 hm j hj
    have hcast : algebraMap _ (RatFunc₂ K) (linearForm abc) + m + (j : RatFunc₂ K) =
        algebraMap _ (RatFunc₂ K) (linearForm abc) + ((m + j : ℤ) : RatFunc₂ K) := by
      push_cast; ring
    rw [hcast] at hj0 ⊢
    exact hlin _ hj0
  rw [factorialShiftRatio_def, factorialRatio_def] at h ⊢
  split_ifs at h ⊢ with hd
  · simpa using hpoch 1 _ (by simpa using h)
  · rw [add_assoc] at h ⊢
    exact .inv (by simpa using hpoch (abc.1 * s + abc.2.1 * t + 1) _ (by simpa using h))

/-- The statement of `isUnitAt_factorialShiftRatio` for a product of factorial shift ratios. -/
private theorem isUnitAt_prod_factorialShiftRatio {p : MvPolynomial (Fin 2) K} (hp : Prime p)
    (hlf : ∀ abc : ℤ × ℤ × K, linearForm abc ≠ 0 → ¬p ∣ linearForm abc)
    {S : Multiset (ℤ × ℤ × K)} {s t : ℤ}
    (h : (S.map fun abc ↦ factorialShiftRatio abc s t).prod ≠ 0) :
    IsUnitAt p (S.map fun abc ↦ factorialShiftRatio abc s t).prod := by
  refine Multiset.prod_induction _ _ (fun _ _ ↦ .mul hp) (isUnitAt_one hp) fun x hx ↦ ?_
  have hx0 : x ≠ 0 := fun h0 ↦ h (Multiset.prod_eq_zero (h0 ▸ hx))
  obtain ⟨abc, -, rfl⟩ := Multiset.mem_map.1 hx
  exact isUnitAt_factorialShiftRatio hp hlf hx0

/-- The shift by `(i, 0)` maps `P(n + j, k)` to `P(n + i + j, k)`. -/
private theorem polyShift_zero_polyShift_zero {K : Type*} [CommRing K] (i j : ℤ)
    (P : MvPolynomial (Fin 2) K) :
    RatFunc₂.polyShift i 0 (RatFunc₂.polyShift j 0 P) = RatFunc₂.polyShift (i + j) 0 P := by
  rw [RatFunc₂.polyShift_polyShift, add_zero]

/-- If `Q` is associated to none of its shifts `Q(n + i, k)`, `i ≥ 1`, then no two of the
polynomials `Q(n + i, k)`, `i ∈ ℤ`, are associated. -/
private theorem not_associated_polyShift {K : Type*} [CommRing K] {Q : MvPolynomial (Fin 2) K}
    (hshift : ∀ i : ℕ, i ≠ 0 → ¬Associated (RatFunc₂.polyShift i 0 Q) Q) {i j : ℤ} (hij : i ≠ j) :
    ¬Associated (RatFunc₂.polyShift i 0 Q) (RatFunc₂.polyShift j 0 Q) := by
  wlog hlt : j < i generalizing i j
  · exact fun ha ↦ this hij.symm (by omega) ha.symm
  refine fun ha ↦ hshift (i - j).toNat (by omega) ?_
  have h := ha.map (RatFunc₂.polyShift (-j) 0)
  rwa [polyShift_zero_polyShift_zero, polyShift_zero_polyShift_zero, neg_add_cancel,
    RatFunc₂.polyShift_zero_zero, neg_add_eq_sub,
    ← Int.toNat_of_nonneg (sub_nonneg.2 hlt.le)] at h

/-- A shift of a polynomial of total degree at least `2` divides no nonzero affine form. -/
private theorem not_polyShift_dvd_linearForm {Q : MvPolynomial (Fin 2) K}
    (hdeg : 1 < Q.totalDegree) (i : ℤ) (abc : ℤ × ℤ × K) (h0 : linearForm abc ≠ 0) :
    ¬RatFunc₂.polyShift i 0 Q ∣ linearForm abc := by
  intro hd
  have hd' := map_dvd (RatFunc₂.polyShift (-i) 0) hd
  rw [polyShift_zero_polyShift_zero, neg_add_cancel, RatFunc₂.polyShift_zero_zero] at hd'
  refine (hdeg.trans_le (totalDegree_le_of_dvd_of_isDomain hd'
    (RatFunc₂.polyShift_eq_zero_iff.not.2 h0))).not_ge ?_
  rw [polyShift_linearForm]
  refine (totalDegree_add _ _).trans (max_le (totalDegree_linearForm_le abc) ?_)
  rw [← map_intCast (C : K →+* MvPolynomial (Fin 2) K), totalDegree_C]
  exact zero_le_one

/-- A nonzero polynomial `P` has, up to units, only finitely many divisors, so it cannot be
divisible by `Q(n - 1, k)` and, with every `Q(n + i, k)`, `i < 0`, also by `Q(n + i - 1, k)`. -/
private theorem not_forall_polyShift_dvd {K : Type*} [CommRing K]
    [UniqueFactorizationMonoid K] {P Q : MvPolynomial (Fin 2) K} (hP : P ≠ 0)
    (hshift : ∀ i : ℕ, i ≠ 0 → ¬Associated (RatFunc₂.polyShift i 0 Q) Q) :
    ¬∀ i : ℤ, i ≠ 1 → RatFunc₂.polyShift i 0 Q ∣ P * Q → RatFunc₂.polyShift (i - 1) 0 Q ∣ P := by
  intro hstep
  have hall (m : ℕ) : RatFunc₂.polyShift (-(m : ℤ) - 1) 0 Q ∣ P := by
    induction m with
    | zero =>
      simpa using hstep 0 zero_ne_one (by
        rw [RatFunc₂.polyShift_zero_zero]
        exact dvd_mul_left _ _)
    | succ m ih =>
      have h := hstep (-(m : ℤ) - 1) (by omega) (ih.mul_right Q)
      rwa [show -((m + 1 : ℕ) : ℤ) - 1 = -(m : ℤ) - 1 - 1 by push_cast; ring]
  have := UniqueFactorizationMonoid.fintypeSubtypeDvd (Associates.mk P) (by simpa using hP)
  refine not_injective_infinite_finite
    (fun m : ℕ ↦ (⟨_, Associates.mk_dvd_mk.2 (hall m)⟩ : {x // x ∣ Associates.mk P}))
    fun m m' hmm ↦ ?_
  by_contra hne
  exact not_associated_polyShift hshift (i := -(m : ℤ) - 1) (j := -(m' : ℤ) - 1) (by omega)
    (Associates.mk_eq_mk_iff_associated.1 (Subtype.ext_iff.1 hmm))

/-- Let `Q` be an irreducible polynomial of total degree at least `2` that is associated to none of
its shifts `Q(n + i, k)`, `i ≥ 1`. Then `Q(n, k) / Q(n + 1, k)` is not the shift ratio
`F(n + 1, k) / F(n, k)` of a proper hypergeometric term `F`. -/
theorem shiftRatio_one_zero_ne_div [UniqueFactorizationMonoid K] (T : ProperHypergeometricTerm K)
    {Q : MvPolynomial (Fin 2) K} (hQ : Irreducible Q) (hdeg : 1 < Q.totalDegree)
    (hshift : ∀ i : ℕ, i ≠ 0 → ¬Associated (RatFunc₂.polyShift i 0 Q) Q) :
    T.shiftRatio 1 0 ≠ algebraMap _ _ Q / algebraMap _ _ (RatFunc₂.polyShift 1 0 Q) := by
  intro h
  have hρ : T.shiftRatio 1 0 ≠ 0 := by
    rw [h]
    simp [hQ.ne_zero]
  have hP : T.poly ≠ 0 := fun h0 ↦ hρ (shiftRatio_eq_zero_of_poly_eq_zero h0 1 0)
  rw [shiftRatio_def, pow_zero, mul_one, mul_div_assoc] at h hρ
  obtain ⟨hN, hD⟩ := div_ne_zero_iff.1 (right_ne_zero_of_mul hρ)
  refine not_forall_polyShift_dvd hP hshift fun i hi hd ↦ ?_
  have hirr (j : ℤ) : Irreducible (RatFunc₂.polyShift j 0 Q) :=
    RatFunc₂.irreducible_polyShift_iff.2 hQ
  have hp := (hirr i).prime
  have hlf := not_polyShift_dvd_linearForm hdeg i
  obtain ⟨A, B, hA, hB, hAB⟩ := (isUnitAt_prod_factorialShiftRatio hp hlf hN).mul hp
    (isUnitAt_prod_factorialShiftRatio hp hlf hD).inv
  have hB0 : B ≠ 0 := fun h0 ↦ hB (h0 ▸ dvd_zero _)
  rw [div_eq_mul_inv (Multiset.prod _), hAB, div_mul_div_comm, div_eq_div_iff
    (by simp [hP, hB0]) (by simp [hQ.ne_zero]), ← map_mul, ← map_mul, ← map_mul, ← map_mul] at h
  have h' : RatFunc₂.polyShift 1 0 T.poly * A * RatFunc₂.polyShift 1 0 Q = Q * (T.poly * B) :=
    IsFractionRing.injective (MvPolynomial (Fin 2) K) (RatFunc₂ K) h
  -- `Q(n + i, k)` divides `P(n + 1, k) A Q(n + 1, k)`, but neither `A` nor `Q(n + 1, k)`.
  have hd' : RatFunc₂.polyShift i 0 Q ∣
      RatFunc₂.polyShift 1 0 T.poly * A * RatFunc₂.polyShift 1 0 Q := by
    rw [h', ← mul_assoc, mul_comm Q]
    exact hd.mul_right B
  have hd₁ := (hp.dvd_or_dvd ((hp.dvd_or_dvd hd').resolve_right fun h1 ↦
    not_associated_polyShift hshift hi ((hirr i).associated_of_dvd (hirr 1) h1))).resolve_right hA
  have hd₂ := map_dvd (RatFunc₂.polyShift (-1) 0) hd₁
  rwa [polyShift_zero_polyShift_zero, polyShift_zero_polyShift_zero, neg_add_cancel,
    RatFunc₂.polyShift_zero_zero, neg_add_eq_sub] at hd₂

end ProperHypergeometricTerm

end Domain

/-- If `Q` and `R` have no zeros on `ℕ × ℤ`, then the reduced form `A / B` of `Q / R` satisfies
`B(n, k) / R(n, k) = A(n, k) / Q(n, k)` on `ℕ × ℤ`. -/
private theorem exists_reduced_evalNK {K : Type*} [Field K] {Q R : MvPolynomial (Fin 2) K}
    (hQ : ∀ (n : ℕ) (k : ℤ), evalNK n k Q ≠ 0) (hR : ∀ (n : ℕ) (k : ℤ), evalNK n k R ≠ 0) :
    ∃ A B : MvPolynomial (Fin 2) K, B ≠ 0 ∧ IsRelPrime A B ∧
      algebraMap _ (RatFunc₂ K) A / algebraMap _ _ B = algebraMap _ _ Q / algebraMap _ _ R ∧
      ∀ (n : ℕ) (k : ℤ), evalNK n k B * (evalNK n k R)⁻¹ = evalNK n k A * (evalNK n k Q)⁻¹ := by
  have hQ0 : Q ≠ 0 := fun h ↦ hQ 0 0 (by simp [h])
  have hR0 : R ≠ 0 := fun h ↦ hR 0 0 (by simp [h])
  obtain ⟨A, B, c, hAB, rfl, rfl⟩ := UniqueFactorizationMonoid.exists_reduced_factors Q hQ0 R
  refine ⟨A, B, right_ne_zero_of_mul hR0, hAB, ?_, fun n k ↦ ?_⟩
  · rw [map_mul, map_mul, mul_div_mul_left _ _ (by simpa using left_ne_zero_of_mul hR0)]
  · rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff (hR n k) (hQ n k)]
    simp only [evalNK, map_mul]
    ring

/-- If the polynomial `Q` has no zero on `ℕ × ℤ`, then `1 / Q(n, k)` has the shift quotients
`Q(n, k) / Q(n + 1, k)` and `Q(n, k) / Q(n, k + 1)`. -/
theorem hasShiftQuotients_inv_evalNK {K : Type*} [Field K] {Q : MvPolynomial (Fin 2) K}
    (hQ : ∀ (n : ℕ) (k : ℤ), evalNK n k Q ≠ 0) :
    HasShiftQuotients (fun n k ↦ (evalNK n k Q)⁻¹)
      (algebraMap _ _ Q / algebraMap _ _ (RatFunc₂.polyShift 1 0 Q))
      (algebraMap _ _ Q / algebraMap _ _ (RatFunc₂.polyShift 0 1 Q)) := by
  have h₁ (n : ℕ) (k : ℤ) : evalNK n k (RatFunc₂.polyShift 1 0 Q) = evalNK (n + 1) k Q := by
    have h := RatFunc₂.evalNK_polyShift n k 1 0 Q
    rwa [Nat.cast_one, add_zero] at h
  have h₂ (n : ℕ) (k : ℤ) : evalNK n k (RatFunc₂.polyShift 0 1 Q) = evalNK n (k + 1) Q := by
    have h := RatFunc₂.evalNK_polyShift n k 0 1 Q
    rwa [Nat.cast_zero, add_zero] at h
  obtain ⟨A₁, B₁, hB₁, hAB₁, hq₁, hr₁⟩ := exists_reduced_evalNK hQ
    fun n k ↦ by rw [h₁]; exact hQ (n + 1) k
  obtain ⟨A₂, B₂, hB₂, hAB₂, hq₂, hr₂⟩ := exists_reduced_evalNK hQ
    fun n k ↦ by rw [h₂]; exact hQ n (k + 1)
  simp only [h₁] at hr₁
  simp only [h₂] at hr₂
  exact hasShiftQuotients_iff.2 ⟨A₁, B₁, A₂, B₂, hB₁, hB₂, hAB₁, hAB₂, hq₁, hq₂,
    fun n k ↦ ⟨hr₁ n k, hr₂ n k⟩⟩

section Example

variable {K : Type*} [Field K] [CharZero K]

/-- `n² + k² + 1` is irreducible. -/
private theorem irreducible_quadric :
    Irreducible (X 0 ^ 2 + X 1 ^ 2 + 1 : MvPolynomial (Fin 2) K) := by
  simpa using irreducible_X_zero_sq_add_X_one_sq_add_C K two_ne_zero one_ne_zero

/-- `n² + k² + 1` has total degree at least `2`. -/
private theorem one_lt_totalDegree_quadric {K : Type*} [Field K] :
    1 < (X 0 ^ 2 + X 1 ^ 2 + 1 : MvPolynomial (Fin 2) K).totalDegree := by
  have h : (Finsupp.single 0 2 : Fin 2 →₀ ℕ) ∈
      (X 0 ^ 2 + X 1 ^ 2 + 1 : MvPolynomial (Fin 2) K).support := by
    simp [mem_support_iff, coeff_X_pow, coeff_one, Finsupp.single_eq_single_iff]
  have h' := le_totalDegree h
  rwa [Finsupp.sum_single_index rfl] at h'

/-- `n² + k² + 1` divides none of its shifts `(n + s)² + k² + 1`, `s ≠ 0`. -/
private theorem not_quadric_dvd_polyShift {s : ℤ} (hs : s ≠ 0) :
    ¬(X 0 ^ 2 + X 1 ^ 2 + 1 : MvPolynomial (Fin 2) K) ∣
      RatFunc₂.polyShift s 0 (X 0 ^ 2 + X 1 ^ 2 + 1) := by
  intro hd
  -- The difference is the affine form `2 s n + s²`.
  have heq : RatFunc₂.polyShift s 0 (X 0 ^ 2 + X 1 ^ 2 + 1 : MvPolynomial (Fin 2) K) -
      (X 0 ^ 2 + X 1 ^ 2 + 1) = ProperHypergeometricTerm.linearForm
        (2 * s, 0, (s : K) ^ 2) := by
    simp only [ProperHypergeometricTerm.linearForm_def, map_add, map_pow, map_one,
      RatFunc₂.polyShift_X_zero, RatFunc₂.polyShift_X_one, map_intCast]
    push_cast
    ring
  have hd' := heq ▸ dvd_sub_self_right.2 hd
  have hne : ProperHypergeometricTerm.linearForm (2 * s, 0, (s : K) ^ 2) ≠ 0 := by
    intro h
    have h0 := congrArg (eval 0) h
    rw [ProperHypergeometricTerm.eval_linearForm, map_zero] at h0
    exact hs (by simpa using h0)
  exact (one_lt_totalDegree_quadric.trans_le (totalDegree_le_of_dvd_of_isDomain hd' hne)).not_ge
    (ProperHypergeometricTerm.totalDegree_linearForm_le _)

/-- The value of `n² + k² + 1` at a point of `ℕ × ℤ`. -/
private theorem evalNK_quadric {K : Type*} [CommRing K] (n : ℕ) (k : ℤ) :
    evalNK n k (X 0 ^ 2 + X 1 ^ 2 + 1 : MvPolynomial (Fin 2) K) =
      (n : K) ^ 2 + (k : K) ^ 2 + 1 := by
  simp

/-- `n² + k² + 1` has no zero on `ℕ × ℤ`. -/
private theorem evalNK_quadric_ne_zero (n : ℕ) (k : ℤ) :
    evalNK n k (X 0 ^ 2 + X 1 ^ 2 + 1 : MvPolynomial (Fin 2) K) ≠ 0 := by
  rw [evalNK_quadric]
  have h : ((n ^ 2 + k ^ 2 + 1 : ℤ) : K) ≠ 0 := Int.cast_ne_zero.2 (by positivity)
  simpa using h

/-- The function `1 / (n² + k² + 1)` has the shift quotients
`(n² + k² + 1) / ((n + 1)² + k² + 1)` and `(n² + k² + 1) / (n² + (k + 1)² + 1)`. -/
theorem hasShiftQuotients_inv_sq_add_sq_add_one :
    HasShiftQuotients (fun n k ↦ ((n : K) ^ 2 + (k : K) ^ 2 + 1)⁻¹)
      (algebraMap (MvPolynomial (Fin 2) K) _ (X 0 ^ 2 + X 1 ^ 2 + 1) /
        algebraMap (MvPolynomial (Fin 2) K) _ ((X 0 + 1) ^ 2 + X 1 ^ 2 + 1))
      (algebraMap (MvPolynomial (Fin 2) K) _ (X 0 ^ 2 + X 1 ^ 2 + 1) /
        algebraMap (MvPolynomial (Fin 2) K) _ (X 0 ^ 2 + (X 1 + 1) ^ 2 + 1)) := by
  have h := hasShiftQuotients_inv_evalNK (K := K) evalNK_quadric_ne_zero
  simp only [evalNK_quadric] at h
  simpa only [map_add, map_pow, map_one, RatFunc₂.polyShift_X_zero,
    RatFunc₂.polyShift_X_one, Int.cast_one, Int.cast_zero, map_zero, add_zero] using h

/-- The function `1 / (n² + k² + 1)` is a bivariate hypergeometric term
(Petkovšek–Wilf–Zeilberger, p. 65; Kauers–Paule, p. 94). In characteristic zero its shift quotients
are given by `TauCeti.hasShiftQuotients_inv_sq_add_sq_add_one`; in characteristic `p` every function
is a term, by `TauCeti.isHypergeometricTerm₂_of_charP`. -/
theorem isHypergeometricTerm₂_inv_sq_add_sq_add_one {K : Type*} [Field K] :
    IsHypergeometricTerm₂ fun n k ↦ ((n : K) ^ 2 + (k : K) ^ 2 + 1)⁻¹ := by
  obtain _ | ⟨p, _, _⟩ := CharP.exists' K
  · exact hasShiftQuotients_inv_sq_add_sq_add_one.isHypergeometricTerm₂
  · have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    exact isHypergeometricTerm₂_of_charP p _

/-- The function `F = 1 / (n² + k² + 1)` is not a proper hypergeometric term
(Petkovšek–Wilf–Zeilberger, p. 65; Kauers–Paule, p. 94): for no proper term `T` is the ratio
`F(n + 1, k) / F(n, k)` the shift ratio `ρ(1, 0)` of `T`, whatever the second quotient `v`. -/
theorem not_hasShiftQuotients_shiftRatio_inv_sq_add_sq_add_one (T : ProperHypergeometricTerm K)
    (v : RatFunc₂ K) :
    ¬HasShiftQuotients (fun n k ↦ ((n : K) ^ 2 + (k : K) ^ 2 + 1)⁻¹) (T.shiftRatio 1 0) v := by
  intro h
  refine T.shiftRatio_one_zero_ne_div irreducible_quadric one_lt_totalDegree_quadric
    (fun i hi ha ↦ not_quadric_dvd_polyShift (K := K) (Int.natCast_ne_zero.2 hi)
      ha.symm.dvd) ?_
  have hu := (h.unique hasShiftQuotients_inv_sq_add_sq_add_one fun D hD ↦ ?_).1
  · simpa only [map_add, map_pow, map_one, RatFunc₂.polyShift_X_zero,
      RatFunc₂.polyShift_X_one, Int.cast_one, Int.cast_zero, map_zero, add_zero] using hu
  · obtain ⟨n, k, hnk⟩ := exists_evalNK_ne_zero hD
    exact ⟨n, k, inv_ne_zero (evalNK_quadric (K := K) n k ▸ evalNK_quadric_ne_zero n k), hnk⟩

end Example

end TauCeti
