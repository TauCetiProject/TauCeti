/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.KazhdanLusztig.PPolynomial
public import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.GeometricInverse

/-!
# The incidence inverse of the Kazhdan–Lusztig polynomials

The KL family defines an element `CoxeterSystem.pIncidenceAlgebra` of the incidence algebra
of the native Bruhat order, with coefficients in integer polynomials. Its strict part `P - 1`
is locally nilpotent: powers greater than the length difference vanish on each interval.

`CoxeterSystem.pIncidenceInverse` is the finite geometric sum of powers of `-(P - 1)`, using
the length difference as cutoff. Both convolution laws hold in the same incidence algebra,
even for infinite Coxeter groups. Removing either endpoint gives the two triangular
recursions for its entries. This is the unsigned incidence inverse; the inverse KL family
is obtained by multiplying its entries by `(-1)` to the length difference. The constant
coefficient of the unsigned inverse is this sign, by the Eulerian identity.

## References

A. Björner and F. Brenti, *Combinatorics of Coxeter Groups*, Springer GTM 231 (2005),
§5.1, for the KL family being inverted. The inversion here is the finite geometric-series
identity applied separately on each Bruhat interval.
-/

public section

open Polynomial IncidenceAlgebra

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The KL family as an element of the incidence algebra of the native Bruhat order. -/
noncomputable def pIncidenceAlgebra :
    letI := cs.bruhatPartialOrder
    IncidenceAlgebra ℤ[X] W := by
  let _ := cs.bruhatPartialOrder
  refine ⟨cs.pPolynomial, fun u v h => cs.pPolynomial_eq_zero_of_not_bruhatLE ?_⟩
  rwa [← cs.bruhatPartialOrder_le]

/-- The entries of the KL incidence element are the KL polynomials. -/
@[simp]
theorem pIncidenceAlgebra_apply (u v : W) : cs.pIncidenceAlgebra u v = cs.pPolynomial u v :=
  (rfl)

variable [DecidableEq W]

/-- The strict part of the KL incidence element has zero diagonal. -/
@[simp]
theorem pIncidenceAlgebra_sub_one_apply_self (w : W) :
    letI := cs.bruhatPartialOrder
    (cs.pIncidenceAlgebra - 1) w w = 0 := by
  let _ := cs.bruhatPartialOrder
  simp [IncidenceAlgebra.sub_apply]

/-- The negative strict KL incidence element has zero diagonal. -/
theorem neg_pIncidenceAlgebra_sub_one_apply_self (w : W) :
    letI := cs.bruhatPartialOrder
    (-(cs.pIncidenceAlgebra - 1)) w w = 0 := by
  let _ := cs.bruhatPartialOrder
  simp only [IncidenceAlgebra.neg_apply, cs.pIncidenceAlgebra_sub_one_apply_self, neg_zero]

/-- Powers of the strict part of the KL incidence element vanish beyond the length difference.
This is local nilpotence on each interval, with no finiteness assumption on the group. -/
theorem pIncidenceAlgebra_sub_one_pow_apply_eq_zero {u v : W} {n : ℕ}
    (hn : cs.length v - cs.length u < n) :
    letI := cs.bruhatPartialOrder
    letI := cs.bruhatLocallyFiniteOrder
    ((cs.pIncidenceAlgebra - 1) ^ n) u v = 0 := by
  let _ := cs.bruhatPartialOrder
  let _ := cs.bruhatLocallyFiniteOrder
  apply pow_apply_eq_zero_of_rank_lt _ cs.length
    cs.pIncidenceAlgebra_sub_one_apply_self cs.bruhatPartialOrder_length_strictMono
  omega

/-- The unsigned incidence inverse of the KL family, constructed by a finite geometric sum
on each Bruhat interval. -/
noncomputable def pIncidenceInverse :
    letI := cs.bruhatPartialOrder
    IncidenceAlgebra ℤ[X] W := by
  let _ := cs.bruhatPartialOrder
  let _ := cs.bruhatLocallyFiniteOrder
  exact (-(cs.pIncidenceAlgebra - 1)).geometricInverse cs.length

/-- The unsigned KL incidence inverse vanishes outside Bruhat order. -/
theorem pIncidenceInverse_eq_zero_of_not_bruhatLE {u v : W}
    (h : ¬ cs.BruhatLE u v) : cs.pIncidenceInverse u v = 0 := by
  let _ := cs.bruhatPartialOrder
  apply apply_eq_zero_of_not_le _ cs.pIncidenceInverse
  rwa [cs.bruhatPartialOrder_le]

/-- The unsigned inverse is the geometric inverse of the negative strict KL element. -/
theorem pIncidenceInverse_def :
    letI := cs.bruhatPartialOrder
    letI := cs.bruhatLocallyFiniteOrder
    cs.pIncidenceInverse = (-(cs.pIncidenceAlgebra - 1)).geometricInverse cs.length := (rfl)

/-- The finite geometric formula for the unsigned inverse, with one term for every possible
number of strict steps in a Bruhat interval. -/
theorem pIncidenceInverse_apply (u v : W) :
    letI := cs.bruhatPartialOrder
    letI := cs.bruhatLocallyFiniteOrder
    cs.pIncidenceInverse u v =
      ∑ n ∈ Finset.range (cs.length v - cs.length u + 1),
        ((-(cs.pIncidenceAlgebra - 1)) ^ n) u v := by
  let _ := cs.bruhatPartialOrder
  let _ := cs.bruhatLocallyFiniteOrder
  rw [cs.pIncidenceInverse_def, geometricInverse_apply]

/-- The unsigned KL incidence inverse has diagonal one. -/
@[simp]
theorem pIncidenceInverse_self (w : W) : cs.pIncidenceInverse w w = 1 := by
  let _ := cs.bruhatPartialOrder
  let _ := cs.bruhatLocallyFiniteOrder
  rw [cs.pIncidenceInverse_def, geometricInverse_self]

/-- Multiplying the KL incidence element by its finite geometric inverse gives the delta
function. -/
@[simp]
theorem pIncidenceAlgebra_mul_pIncidenceInverse :
    letI := cs.bruhatPartialOrder
    letI := cs.bruhatLocallyFiniteOrder
    cs.pIncidenceAlgebra * cs.pIncidenceInverse = 1 := by
  let _ := cs.bruhatPartialOrder
  let _ := cs.bruhatLocallyFiniteOrder
  have h := one_sub_mul_geometricInverse (-(cs.pIncidenceAlgebra - 1)) cs.length
    cs.neg_pIncidenceAlgebra_sub_one_apply_self cs.bruhatPartialOrder_length_strictMono
  simpa only [sub_neg_eq_add, add_sub_cancel, pIncidenceInverse_def] using h

/-- The finite geometric inverse is a left inverse as well as a right inverse. -/
@[simp]
theorem pIncidenceInverse_mul_pIncidenceAlgebra :
    letI := cs.bruhatPartialOrder
    letI := cs.bruhatLocallyFiniteOrder
    cs.pIncidenceInverse * cs.pIncidenceAlgebra = 1 := by
  let _ := cs.bruhatPartialOrder
  let _ := cs.bruhatLocallyFiniteOrder
  have h := geometricInverse_mul_one_sub (-(cs.pIncidenceAlgebra - 1)) cs.length
    cs.neg_pIncidenceAlgebra_sub_one_apply_self cs.bruhatPartialOrder_length_strictMono
  simpa only [sub_neg_eq_add, add_sub_cancel, pIncidenceInverse_def] using h

/-- The right convolution law, expressed directly as a sum on a native Bruhat interval. -/
theorem sum_pPolynomial_mul_pIncidenceInverse (u v : W) :
    ∑ x ∈ (cs.interval_finite u v).toFinset,
      cs.pPolynomial u x * cs.pIncidenceInverse x v = if u = v then 1 else 0 := by
  let _ := cs.bruhatPartialOrder
  let _ := cs.bruhatLocallyFiniteOrder
  have h := congrArg (fun f : IncidenceAlgebra ℤ[X] W => f u v)
    cs.pIncidenceAlgebra_mul_pIncidenceInverse
  simpa only [IncidenceAlgebra.mul_apply, pIncidenceAlgebra_apply, IncidenceAlgebra.one_apply,
    cs.bruhatLocallyFiniteOrder_Icc] using h

/-- The left convolution law on the same native Bruhat interval. -/
theorem sum_pIncidenceInverse_mul_pPolynomial (u v : W) :
    ∑ x ∈ (cs.interval_finite u v).toFinset,
      cs.pIncidenceInverse u x * cs.pPolynomial x v = if u = v then 1 else 0 := by
  let _ := cs.bruhatPartialOrder
  let _ := cs.bruhatLocallyFiniteOrder
  have h := congrArg (fun f : IncidenceAlgebra ℤ[X] W => f u v)
    cs.pIncidenceInverse_mul_pIncidenceAlgebra
  simpa only [IncidenceAlgebra.mul_apply, pIncidenceAlgebra_apply, IncidenceAlgebra.one_apply,
    cs.bruhatLocallyFiniteOrder_Icc] using h

/-- The unsigned inverse entry is determined by entries with strictly larger lower endpoints. -/
theorem pIncidenceInverse_eq_neg_sum_erase_left {u v : W} (huv : cs.BruhatLE u v)
    (hne : u ≠ v) :
    cs.pIncidenceInverse u v =
      -∑ x ∈ (cs.interval_finite u v).toFinset.erase u,
        cs.pPolynomial u x * cs.pIncidenceInverse x v := by
  rw [Finset.sum_erase_eq_sub (cs.left_mem_interval_toFinset huv),
    cs.sum_pPolynomial_mul_pIncidenceInverse]
  simp [hne]

/-- The unsigned inverse entry is also determined by entries with strictly smaller upper
endpoints. -/
theorem pIncidenceInverse_eq_neg_sum_erase_right {u v : W} (huv : cs.BruhatLE u v)
    (hne : u ≠ v) :
    cs.pIncidenceInverse u v =
      -∑ x ∈ (cs.interval_finite u v).toFinset.erase v,
        cs.pIncidenceInverse u x * cs.pPolynomial x v := by
  rw [Finset.sum_erase_eq_sub (cs.right_mem_interval_toFinset huv),
    cs.sum_pIncidenceInverse_mul_pPolynomial]
  simp [hne]

/-- The constant coefficient of the unsigned KL inverse is the Eulerian Möbius sign. -/
theorem pIncidenceInverse_coeff_zero {u v : W} (huv : cs.BruhatLE u v) :
    (cs.pIncidenceInverse u v).coeff 0 = (-1 : ℤ) ^ (cs.length v - cs.length u) := by
  induction hd : cs.length v using Nat.strong_induction_on generalizing v with
  | ind n ih =>
    by_cases hne : u = v
    · subst v
      simp [← hd]
    · rw [cs.pIncidenceInverse_eq_neg_sum_erase_right huv hne, coeff_neg, finsetSum_coeff]
      have ht : ∀ x ∈ (cs.interval_finite u v).toFinset.erase v,
          (cs.pIncidenceInverse u x * cs.pPolynomial x v).coeff 0 =
            (-1 : ℤ) ^ (cs.length x - cs.length u) := by
        intro x hx
        obtain ⟨hxv, hux'⟩ := Finset.mem_erase.mp hx
        have hux := (Set.Finite.mem_toFinset _).mp hux'
        rw [mul_coeff_zero, cs.pPolynomial_coeff_zero hux.2, mul_one]
        exact ih _ (by have := hux.2.length_lt_of_ne hxv; omega) hux.1 rfl
      rw [Finset.sum_congr rfl ht, Finset.sum_erase_eq_sub
        (cs.right_mem_interval_toFinset huv), cs.sum_neg_one_pow_length_sub_eq_zero hne]
      simp [hd]

end CoxeterSystem
