/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Combinatorics.Enumerative.HypergeometricTerm.Bivariate
public import TauCeti.Combinatorics.Enumerative.HypergeometricTerm.Proper
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import TauCeti.Algebra.MvPolynomial.Fin.Two.Irreducible
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# A hypergeometric term that is not proper

Over every field the function `F(n, k) = 1 / (n² + k² + 1)` is a bivariate hypergeometric term.
Over a field of characteristic zero it is not proper. Its shift quotient
`F(n + 1, k) / F(n, k)` is the shift ratio `ρ(1, 0)` of no proper hypergeometric
term `P(n, k) ∏ᵢ (aᵢ n + bᵢ k + cᵢ)! / ∏ⱼ (uⱼ n + vⱼ k + wⱼ)! · zᵏ`.

## Main results

* `TauCeti.ProperHypergeometricTerm.shiftRatio_one_zero_ne_div`: over a unique factorization
  domain, if `Q` is irreducible of total degree at least `2` and is associated to none of the shifts
  `Q(n + i, k)`, `i ≥ 1`, then `Q(n, k) / Q(n + 1, k)` is the ratio `ρ(1, 0)` of no proper term.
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

section Domain

variable {K : Type*} [CommRing K] [IsDomain K]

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
  have h := totalDegree_le_of_dvd_of_isDomain hd h0
  rw [RatFunc₂.polyShift_eq_taylor, totalDegree_taylor] at h
  exact hdeg.not_ge (h.trans (totalDegree_linearForm_le abc))

/-- Over a unique factorization domain, suppose no shift `Q(n + i, k)`, `i ≥ 1`, is associated
to `Q`. A nonzero polynomial `P` has only finitely many divisors up to units, so it cannot be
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

/-- Let `K` be a unique factorization domain and `Q` an irreducible polynomial over `K` of total
degree at least `2` that is associated to none of its shifts `Q(n + i, k)`, `i ≥ 1`.
Then `Q(n, k) / Q(n + 1, k)` is not the shift ratio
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
  rw [shiftRatio_def, Nat.cast_one, Nat.cast_zero, pow_zero, mul_one, mul_div_assoc] at h hρ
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

/-- Over a field of characteristic zero, `1 / (n² + k² + 1)` has the shift quotients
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

/-- Over a field of characteristic zero, `F = 1 / (n² + k² + 1)` is not a proper hypergeometric term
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
