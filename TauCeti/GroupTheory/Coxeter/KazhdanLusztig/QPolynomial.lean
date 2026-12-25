/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.KazhdanLusztig.IncidenceInverse
public import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.SignTwist
import TauCeti.GroupTheory.Coxeter.KazhdanLusztig.Recurrence

/-!
# Inverse Kazhdan–Lusztig polynomials

The inverse family `CoxeterSystem.qPolynomial` is the signed incidence inverse of the
Kazhdan–Lusztig family: `Q(u,v) = (-1)^(ℓ(v)-ℓ(u)) J(u,v)` on comparable pairs,
where `J` is the unsigned inverse. Sign twisting is an automorphism of the same incidence
algebra, so both signed convolution identities hold, including for infinite Coxeter groups.
Together with Bruhat support, either identity determines Q uniquely. The identities also
give its two endpoint recursions.

The constant coefficient of J is the Bruhat Möbius function. The Eulerian identity thus
gives constant coefficient one for Q on comparable pairs. No positivity assertion is made.

Expanding J over strict Bruhat chains gives the strict-chain formula
`Q(u, v) = ∑_{u = a₀ < ⋯ < a_m = v} (-1)^(ℓ(v) - ℓ(u) + m) P(a₀, a₁) ⋯ P(a_{m-1}, a_m)`.
On a strict interval every chain has a step, so the degree bounds of P along a chain give
`2 deg Q(u, v) < ℓ(v) - ℓ(u)`, the same strict half-degree bound as for P. Hence Q is one on
every Bruhat interval of length at most two.

## References

A. Björner and F. Brenti, *Combinatorics of Coxeter Groups*, Springer GTM 231 (2005),
§§2.7 and 5.1, for the Eulerian identity and the KL family. The signed inverse here is
obtained algebraically from the finite geometric incidence inverse.
-/

public section

open Polynomial IncidenceAlgebra TauCeti

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) [DecidableEq W]

/-- The inverse Kazhdan–Lusztig polynomial, using the signed inverse convention. -/
noncomputable def qPolynomial (u v : W) : ℤ[X] := by
  let _ := cs.bruhatPartialOrder
  let _ := cs.bruhatLocallyFiniteOrder
  exact incidenceSignTwist cs.length cs.pIncidenceInverse u v

/-- The endpoint-sign formula, valid also outside Bruhat order. -/
theorem qPolynomial_def (u v : W) :
    cs.qPolynomial u v = (-1) ^ (cs.length u + cs.length v) * cs.pIncidenceInverse u v := by
  let _ := cs.bruhatPartialOrder
  let _ := cs.bruhatLocallyFiniteOrder
  exact incidenceSignTwist_apply cs.length cs.pIncidenceInverse u v

/-- On comparable pairs, Q is the unsigned inverse times the length-difference sign. -/
theorem qPolynomial_eq_neg_one_pow_mul {u v : W} (huv : cs.BruhatLE u v) :
    cs.qPolynomial u v = (-1) ^ (cs.length v - cs.length u) * cs.pIncidenceInverse u v := by
  rw [cs.qPolynomial_def, TauCeti.neg_one_pow_add_eq_sub huv.length_le]

/-- Inverse KL polynomials vanish outside Bruhat order. -/
theorem qPolynomial_eq_zero_of_not_bruhatLE {u v : W} (h : ¬cs.BruhatLE u v) :
    cs.qPolynomial u v = 0 := by
  rw [cs.qPolynomial_def, cs.pIncidenceInverse_eq_zero_of_not_bruhatLE h, mul_zero]

/-- Every diagonal inverse KL polynomial is one. -/
@[simp]
theorem qPolynomial_self (w : W) : cs.qPolynomial w w = 1 := by
  rw [cs.qPolynomial_eq_neg_one_pow_mul (cs.bruhatLE_refl w)]
  simp

omit [DecidableEq W] in
private theorem signTwist_pIncidenceAlgebra_apply {u v : W} (huv : cs.BruhatLE u v) :
    letI := cs.bruhatPartialOrder
    letI := cs.bruhatLocallyFiniteOrder
    incidenceSignTwist cs.length cs.pIncidenceAlgebra u v =
      (-1) ^ (cs.length v - cs.length u) * cs.pPolynomial u v := by
  let _ := cs.bruhatPartialOrder
  let _ := cs.bruhatLocallyFiniteOrder
  rw [incidenceSignTwist_apply_of_le cs.length cs.pIncidenceAlgebra huv.length_le,
    cs.pIncidenceAlgebra_apply]

omit [DecidableEq W] in
private theorem signTwist_pIncidenceAlgebra_mul_apply
    (g : letI := cs.bruhatPartialOrder; IncidenceAlgebra ℤ[X] W) (u v : W) :
    letI := cs.bruhatPartialOrder
    letI := cs.bruhatLocallyFiniteOrder
    (incidenceSignTwist cs.length cs.pIncidenceAlgebra * g) u v =
      ∑ x ∈ (cs.interval_finite u v).toFinset,
        (-1 : ℤ[X]) ^ (cs.length x - cs.length u) * cs.pPolynomial u x * g x v := by
  let _ := cs.bruhatPartialOrder
  let _ := cs.bruhatLocallyFiniteOrder
  rw [IncidenceAlgebra.mul_apply, cs.bruhatLocallyFiniteOrder_Icc]
  apply Finset.sum_congr rfl
  intro x hx
  rw [cs.signTwist_pIncidenceAlgebra_apply ((Set.Finite.mem_toFinset _).mp hx).1]

omit [DecidableEq W] in
private theorem mul_signTwist_pIncidenceAlgebra_apply
    (g : letI := cs.bruhatPartialOrder; IncidenceAlgebra ℤ[X] W) (u v : W) :
    letI := cs.bruhatPartialOrder
    letI := cs.bruhatLocallyFiniteOrder
    (g * incidenceSignTwist cs.length cs.pIncidenceAlgebra) u v =
      ∑ x ∈ (cs.interval_finite u v).toFinset,
        g u x * ((-1 : ℤ[X]) ^ (cs.length v - cs.length x) * cs.pPolynomial x v) := by
  let _ := cs.bruhatPartialOrder
  let _ := cs.bruhatLocallyFiniteOrder
  rw [IncidenceAlgebra.mul_apply, cs.bruhatLocallyFiniteOrder_Icc]
  apply Finset.sum_congr rfl
  intro x hx
  rw [cs.signTwist_pIncidenceAlgebra_apply ((Set.Finite.mem_toFinset _).mp hx).2]

/-- The convolution of the signed KL family with Q is the delta function. -/
theorem sum_neg_one_pow_mul_pPolynomial_mul_qPolynomial (u v : W) :
    ∑ x ∈ (cs.interval_finite u v).toFinset,
      (-1 : ℤ[X]) ^ (cs.length x - cs.length u) *
        cs.pPolynomial u x * cs.qPolynomial x v = if u = v then 1 else 0 := by
  let _ := cs.bruhatPartialOrder
  let _ := cs.bruhatLocallyFiniteOrder
  have h := congrArg (fun f : IncidenceAlgebra ℤ[X] W => f u v)
    (map_mul_eq_one (incidenceSignTwist cs.length) cs.pIncidenceAlgebra_mul_pIncidenceInverse)
  rw [cs.signTwist_pIncidenceAlgebra_mul_apply, IncidenceAlgebra.one_apply] at h
  simpa only [cs.qPolynomial_def, incidenceSignTwist_apply] using h

/-- The convolution of Q with the signed KL family is also the delta function. -/
theorem sum_qPolynomial_mul_neg_one_pow_mul_pPolynomial (u v : W) :
    ∑ x ∈ (cs.interval_finite u v).toFinset,
      cs.qPolynomial u x * ((-1 : ℤ[X]) ^ (cs.length v - cs.length x) *
        cs.pPolynomial x v) = if u = v then 1 else 0 := by
  let _ := cs.bruhatPartialOrder
  let _ := cs.bruhatLocallyFiniteOrder
  have h := congrArg (fun f : IncidenceAlgebra ℤ[X] W => f u v)
    (map_mul_eq_one (incidenceSignTwist cs.length) cs.pIncidenceInverse_mul_pIncidenceAlgebra)
  rw [cs.mul_signTwist_pIncidenceAlgebra_apply, IncidenceAlgebra.one_apply] at h
  simpa only [cs.qPolynomial_def, incidenceSignTwist_apply] using h

/-- The lower endpoint recursion for inverse KL polynomials. -/
theorem qPolynomial_eq_neg_sum_erase_left {u v : W} (huv : cs.BruhatLE u v)
    (hne : u ≠ v) :
    cs.qPolynomial u v = -∑ x ∈ (cs.interval_finite u v).toFinset.erase u,
      (-1 : ℤ[X]) ^ (cs.length x - cs.length u) *
        cs.pPolynomial u x * cs.qPolynomial x v := by
  rw [Finset.sum_erase_eq_sub (cs.left_mem_interval_toFinset huv),
    cs.sum_neg_one_pow_mul_pPolynomial_mul_qPolynomial]
  simp [hne]

/-- The upper endpoint recursion for inverse KL polynomials. -/
theorem qPolynomial_eq_neg_sum_erase_right {u v : W} (huv : cs.BruhatLE u v)
    (hne : u ≠ v) :
    cs.qPolynomial u v = -∑ x ∈ (cs.interval_finite u v).toFinset.erase v,
      cs.qPolynomial u x * ((-1 : ℤ[X]) ^ (cs.length v - cs.length x) *
        cs.pPolynomial x v) := by
  rw [Finset.sum_erase_eq_sub (cs.right_mem_interval_toFinset huv),
    cs.sum_qPolynomial_mul_neg_one_pow_mul_pPolynomial]
  simp [hne]

/-- Every inverse KL polynomial on a comparable pair has constant coefficient one. -/
theorem qPolynomial_coeff_zero {u v : W} (huv : cs.BruhatLE u v) :
    (cs.qPolynomial u v).coeff 0 = 1 := by
  rw [cs.qPolynomial_eq_neg_one_pow_mul huv, mul_coeff_zero,
    cs.pIncidenceInverse_coeff_zero huv]
  have hs : ((-1 : ℤ[X]) ^ (cs.length v - cs.length u)).coeff 0 =
      (-1 : ℤ) ^ (cs.length v - cs.length u) := by
    simp only [← constantCoeff_apply, map_pow, map_neg, map_one]
  rw [hs, TauCeti.neg_one_pow_mul_neg_one_pow]

/-- *Strict-chain formula* for inverse KL polynomials: `Q(u, v)` is the sum, over the strict
Bruhat chains `u = a₀ < ⋯ < a_m = v`, of
`(-1)^(ℓ(v) - ℓ(u) + m) P(a₀, a₁) ⋯ P(a_{m-1}, a_m)`. A strict chain has at most
`ℓ(v) - ℓ(u)` steps, so the range of `m` loses no chain. -/
theorem qPolynomial_eq_sum_strictChains (u v : W) :
    letI := cs.bruhatPartialOrder
    letI := cs.bruhatLocallyFiniteOrder
    cs.qPolynomial u v =
      ∑ m ∈ Finset.range (cs.length v - cs.length u + 1), ∑ l ∈ TauCeti.strictChains u v m,
        (-1) ^ (cs.length v - cs.length u + m) * (l.zipWith cs.pPolynomial l.tail).prod := by
  let _ := cs.bruhatPartialOrder
  let _ := cs.bruhatLocallyFiniteOrder
  by_cases huv : cs.BruhatLE u v
  · rw [cs.qPolynomial_eq_neg_one_pow_mul huv, cs.pIncidenceInverse_eq_sum_strictChains,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [pow_add, mul_assoc]
  · rw [cs.qPolynomial_eq_zero_of_not_bruhatLE huv]
    refine (Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun l hl => ?_).symm
    have h := TauCeti.le_of_mem_strictChains hl
    rw [cs.bruhatPartialOrder_le] at h
    exact absurd h huv

/-- On a strict Bruhat interval, the inverse KL polynomial has degree less than half its
length difference. -/
theorem two_mul_natDegree_qPolynomial_lt {u v : W} (huv : cs.BruhatLE u v) (hne : u ≠ v) :
    2 * (cs.qPolynomial u v).natDegree < cs.length v - cs.length u := by
  let _ := cs.bruhatPartialOrder
  let _ := cs.bruhatLocallyFiniteOrder
  have hlt := huv.length_lt_of_ne hne
  suffices h : (cs.qPolynomial u v).natDegree ≤ (cs.length v - cs.length u - 1) / 2 by omega
  rw [cs.qPolynomial_eq_sum_strictChains]
  refine natDegree_sum_le_of_forall_le _ _ fun m _ =>
    natDegree_sum_le_of_forall_le _ _ fun l hl => ?_
  have hm : m ≠ 0 := by
    rintro rfl
    exact hne (TauCeti.mem_strictChains_zero.1 hl).1
  have hchain := cs.two_mul_natDegree_prod_zipWith_pPolynomial_add_le hl
  calc ((-1 : ℤ[X]) ^ (cs.length v - cs.length u + m) *
        (l.zipWith cs.pPolynomial l.tail).prod).natDegree
      ≤ ((-1 : ℤ[X]) ^ (cs.length v - cs.length u + m)).natDegree +
          (l.zipWith cs.pPolynomial l.tail).prod.natDegree := natDegree_mul_le
    _ = (l.zipWith cs.pPolynomial l.tail).prod.natDegree := by simp
    _ ≤ (cs.length v - cs.length u - 1) / 2 := by omega

/-- For distinct `u` and `v`, the coefficient of `q^k` in the inverse KL polynomial `Q u v`
vanishes once `ℓ(v) - ℓ(u) ≤ 2k`; no Bruhat hypothesis is needed. -/
theorem qPolynomial_coeff_eq_zero {u v : W} (hne : u ≠ v)
    {k : ℕ} (hk : cs.length v - cs.length u ≤ 2 * k) : (cs.qPolynomial u v).coeff k = 0 := by
  by_cases huv : cs.BruhatLE u v
  · have hd := cs.two_mul_natDegree_qPolynomial_lt huv hne
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  · rw [cs.qPolynomial_eq_zero_of_not_bruhatLE huv, coeff_zero]

/-- On a Bruhat interval of length at most two, in particular on a cover, the inverse KL
polynomial is one. -/
theorem BruhatLE.qPolynomial_eq_one_of_length_sub_le_two {u v : W} (huv : cs.BruhatLE u v)
    (hlen : cs.length v - cs.length u ≤ 2) : cs.qPolynomial u v = 1 := by
  obtain rfl | hne := eq_or_ne u v
  · exact cs.qPolynomial_self u
  have hd := cs.two_mul_natDegree_qPolynomial_lt huv hne
  rw [eq_C_of_natDegree_eq_zero (p := cs.qPolynomial u v) (by omega),
    cs.qPolynomial_coeff_zero huv, C_1]

/-- An inverse KL polynomial vanishes exactly outside Bruhat order. -/
@[simp]
theorem qPolynomial_eq_zero_iff {u v : W} :
    cs.qPolynomial u v = 0 ↔ ¬cs.BruhatLE u v := by
  constructor
  · intro hz huv
    have h := cs.qPolynomial_coeff_zero huv
    simp [hz] at h
  · exact cs.qPolynomial_eq_zero_of_not_bruhatLE

/-- If every KL polynomial on subintervals of `[u, v]` is one, then its inverse KL polynomial
is one. -/
theorem qPolynomial_eq_one_of_forall_pPolynomial_eq_one
    {u v : W} (huv : cs.BruhatLE u v)
    (hP : ∀ a b, cs.BruhatLE u a → cs.BruhatLE a b → cs.BruhatLE b v →
      cs.pPolynomial a b = 1) : cs.qPolynomial u v = 1 := by
  classical
  induction hn : cs.length v - cs.length u using Nat.strong_induction_on generalizing u v with
  | ind n ih =>
    by_cases hsmall : cs.length v - cs.length u ≤ 2
    · exact BruhatLE.qPolynomial_eq_one_of_length_sub_le_two cs huv hsmall
    have hne : u ≠ v := by rintro rfl; simp at hsmall
    rw [cs.qPolynomial_eq_neg_sum_erase_left huv hne]
    have hsum : (∑ x ∈ (cs.interval_finite u v).toFinset.erase u,
        (-1 : ℤ[X]) ^ (cs.length x - cs.length u) *
          cs.pPolynomial u x * cs.qPolynomial x v) =
        ∑ x ∈ (cs.interval_finite u v).toFinset.erase u,
          (-1 : ℤ[X]) ^ (cs.length x - cs.length u) := by
      apply Finset.sum_congr rfl
      intro x hx
      obtain ⟨hxu, hx⟩ := Finset.mem_erase.mp hx
      obtain ⟨hux, hxv⟩ := (Set.Finite.mem_toFinset _).mp hx
      have hlt := hux.length_lt_of_ne hxu.symm
      have hle := hxv.length_le
      rw [hP u x (cs.bruhatLE_refl u) hux hxv,
        ih _ (by omega) hxv (fun a b hxa hab hbv => hP a b (hux.trans hxa) hab hbv) rfl,
        mul_one, mul_one]
    rw [hsum]
    have hs := congrArg (C : ℤ →+* ℤ[X])
      (cs.sum_neg_one_pow_length_sub_erase_eq_neg_one huv hne)
    simpa only [map_sum, map_pow, map_neg, map_one, neg_eq_iff_eq_neg, neg_neg] using hs

/-- The inverse Kazhdan–Lusztig polynomial on a Bruhat interval with upper endpoint of
length at most three is one. -/
theorem BruhatLE.qPolynomial_eq_one_of_length_le_three {cs : CoxeterSystem M W} {u v : W}
    (huv : cs.BruhatLE u v) (hv : cs.length v ≤ 3) : cs.qPolynomial u v = 1 :=
  cs.qPolynomial_eq_one_of_forall_pPolynomial_eq_one huv
    (fun _ _ _ hab hbv => hab.pPolynomial_eq_one_of_length_le_three (hbv.length_le.trans hv))

/-- A Bruhat-supported right convolution inverse of the signed KL family is Q. -/
theorem eq_qPolynomial_of_right_inverse {Q : W → W → ℤ[X]}
    (hzero : ∀ u v, ¬cs.BruhatLE u v → Q u v = 0)
    (hinv : ∀ u v, cs.BruhatLE u v → ∑ x ∈ (cs.interval_finite u v).toFinset,
      (-1 : ℤ[X]) ^ (cs.length x - cs.length u) * cs.pPolynomial u x * Q x v =
        if u = v then 1 else 0) : Q = cs.qPolynomial := by
  let _ := cs.bruhatPartialOrder
  let _ := cs.bruhatLocallyFiniteOrder
  let f : IncidenceAlgebra ℤ[X] W :=
    ⟨Q, fun u v h => hzero u v (by rwa [← cs.bruhatPartialOrder_le])⟩
  have hr : incidenceSignTwist cs.length cs.pIncidenceAlgebra * f = 1 := by
    apply IncidenceAlgebra.ext
    intro u v huv
    rw [cs.signTwist_pIncidenceAlgebra_mul_apply, IncidenceAlgebra.one_apply]
    exact hinv u v (by rwa [cs.bruhatPartialOrder_le] at huv)
  have hl : incidenceSignTwist cs.length cs.pIncidenceInverse *
      incidenceSignTwist cs.length cs.pIncidenceAlgebra = 1 :=
    map_mul_eq_one (incidenceSignTwist cs.length) cs.pIncidenceInverse_mul_pIncidenceAlgebra
  have heq := left_inv_eq_right_inv hl hr
  exact IncidenceAlgebra.coe_inj.mpr heq.symm

/-- A Bruhat-supported left convolution inverse of the signed KL family is Q. -/
theorem eq_qPolynomial_of_left_inverse {Q : W → W → ℤ[X]}
    (hzero : ∀ u v, ¬cs.BruhatLE u v → Q u v = 0)
    (hinv : ∀ u v, cs.BruhatLE u v → ∑ x ∈ (cs.interval_finite u v).toFinset,
      Q u x * ((-1 : ℤ[X]) ^ (cs.length v - cs.length x) * cs.pPolynomial x v) =
        if u = v then 1 else 0) : Q = cs.qPolynomial := by
  let _ := cs.bruhatPartialOrder
  let _ := cs.bruhatLocallyFiniteOrder
  let f : IncidenceAlgebra ℤ[X] W :=
    ⟨Q, fun u v h => hzero u v (by rwa [← cs.bruhatPartialOrder_le])⟩
  have hl : f * incidenceSignTwist cs.length cs.pIncidenceAlgebra = 1 := by
    apply IncidenceAlgebra.ext
    intro u v huv
    rw [cs.mul_signTwist_pIncidenceAlgebra_apply, IncidenceAlgebra.one_apply]
    exact hinv u v (by rwa [cs.bruhatPartialOrder_le] at huv)
  have hr : incidenceSignTwist cs.length cs.pIncidenceAlgebra *
      incidenceSignTwist cs.length cs.pIncidenceInverse = 1 :=
    map_mul_eq_one (incidenceSignTwist cs.length) cs.pIncidenceAlgebra_mul_pIncidenceInverse
  have heq := left_inv_eq_right_inv hl hr
  exact IncidenceAlgebra.coe_inj.mpr heq

end CoxeterSystem

namespace TauCeti

variable {B W : Type*} [Group W] {M : CoxeterMatrix B}
  (cs : CoxeterSystem M W) [DecidableEq W]

/-- The support and two signed convolution identities characterizing the inverse KL family.
The sign is attached to the P entry in both identities. -/
structure QConditions (Q : W → W → ℤ[X]) : Prop where
  /-- Entries outside native Bruhat order vanish. -/
  zero_of_not_bruhatLE : ∀ u v, ¬cs.BruhatLE u v → Q u v = 0
  /-- Q is a right convolution inverse of the signed P family. -/
  right_inverse : ∀ u v, cs.BruhatLE u v →
    ∑ x ∈ (cs.interval_finite u v).toFinset,
      (-1 : ℤ[X]) ^ (cs.length x - cs.length u) * cs.pPolynomial u x * Q x v =
        if u = v then 1 else 0
  /-- Q is a left convolution inverse of the signed P family. -/
  left_inverse : ∀ u v, cs.BruhatLE u v →
    ∑ x ∈ (cs.interval_finite u v).toFinset,
      Q u x * ((-1 : ℤ[X]) ^ (cs.length v - cs.length x) * cs.pPolynomial x v) =
        if u = v then 1 else 0

variable {cs}

/-- Families satisfying `QConditions` are uniquely equal to Q.
For uniqueness from support and only the right convolution identity, use
`CoxeterSystem.eq_qPolynomial_of_right_inverse`. -/
theorem QConditions.eq_qPolynomial {Q : W → W → ℤ[X]} (hQ : QConditions cs Q) :
    Q = cs.qPolynomial :=
  cs.eq_qPolynomial_of_right_inverse hQ.zero_of_not_bruhatLE hQ.right_inverse

end TauCeti

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B}
  (cs : CoxeterSystem M W) [DecidableEq W]

/-- The constructed inverse KL family satisfies both signed inverse identities. -/
theorem qConditions_qPolynomial : TauCeti.QConditions cs cs.qPolynomial :=
  ⟨fun _ _ h => cs.qPolynomial_eq_zero_of_not_bruhatLE h,
    fun u v _ => cs.sum_neg_one_pow_mul_pPolynomial_mul_qPolynomial u v,
    fun u v _ => cs.sum_qPolynomial_mul_neg_one_pow_mul_pPolynomial u v⟩

/-- Existence and uniqueness of the signed incidence inverse KL family. -/
theorem existsUnique_qConditions : ∃! Q : W → W → ℤ[X], TauCeti.QConditions cs Q :=
  ⟨cs.qPolynomial, cs.qConditions_qPolynomial, fun _ hQ => hQ.eq_qPolynomial⟩

end CoxeterSystem
