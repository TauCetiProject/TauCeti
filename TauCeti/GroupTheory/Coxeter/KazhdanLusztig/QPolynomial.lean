/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.KazhdanLusztig.IncidenceInverse
public import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.SignTwist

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

/-- An inverse KL polynomial vanishes exactly outside Bruhat order. -/
@[simp]
theorem qPolynomial_eq_zero_iff {u v : W} :
    cs.qPolynomial u v = 0 ↔ ¬cs.BruhatLE u v := by
  constructor
  · intro hz huv
    have h := cs.qPolynomial_coeff_zero huv
    simp [hz] at h
  · exact cs.qPolynomial_eq_zero_of_not_bruhatLE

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
  funext u v
  rw [cs.qPolynomial_def]
  simpa only [incidenceSignTwist_apply, f, coe_mk] using
    (congrArg (fun g : IncidenceAlgebra ℤ[X] W => g u v) heq).symm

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
  funext u v
  rw [cs.qPolynomial_def]
  simpa only [incidenceSignTwist_apply, f, coe_mk] using
    (congrArg (fun g : IncidenceAlgebra ℤ[X] W => g u v) heq)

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
