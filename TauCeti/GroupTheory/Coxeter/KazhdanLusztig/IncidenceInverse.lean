/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.KazhdanLusztig.PPolynomial
public import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.GeometricInverse
public import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.StrictChain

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
coefficient of the unsigned inverse is this sign on Bruhat-comparable pairs `u ≤ v`,
by the Eulerian identity, and is zero otherwise.

Expanding each power of `-(P - 1)` over strict Bruhat chains gives the strict-chain formula
`J(u, v) = ∑_{u = a₀ < ⋯ < a_m = v} (-1)^m P(a₀, a₁) ⋯ P(a_{m-1}, a_m)`, with no repeated
vertices. Along such a chain the degree bounds of the KL polynomials add up:
twice the degree of the product, plus the number of steps, is at most `ℓ(v) - ℓ(u)`.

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

/-- The constant coefficient of the unsigned KL inverse is the Bruhat Möbius function
at arbitrary endpoints. -/
theorem pIncidenceInverse_coeff_zero_eq_mu (u v : W) :
    letI := cs.bruhatPartialOrder
    letI := cs.bruhatLocallyFiniteOrder
    (cs.pIncidenceInverse u v).coeff 0 = mu ℤ u v := by
  classical
  let _ := cs.bruhatPartialOrder
  let _ := cs.bruhatLocallyFiniteOrder
  let g : IncidenceAlgebra ℤ W :=
    ⟨fun a b => (cs.pIncidenceInverse a b).coeff 0, fun a b hab => by
      rw [apply_eq_zero_of_not_le hab, coeff_zero]⟩
  have hg : g * zeta ℤ = 1 := by
    ext a b
    rw [IncidenceAlgebra.mul_apply, cs.bruhatLocallyFiniteOrder_Icc, IncidenceAlgebra.one_apply]
    have h := congrArg (fun p : ℤ[X] => p.coeff 0)
      (cs.sum_pIncidenceInverse_mul_pPolynomial a b)
    simp only [finsetSum_coeff, mul_coeff_zero] at h
    convert h using 1
    · apply Finset.sum_congr rfl
      intro x hx
      have hxb := ((Set.Finite.mem_toFinset _).mp hx).2
      rw [zeta_of_le (by rwa [cs.bruhatPartialOrder_le]),
        cs.pPolynomial_coeff_zero hxb, mul_one, mul_one]
      rfl
    · split_ifs <;> simp
  have heq : g = mu ℤ := left_inv_eq_right_inv hg zeta_mul_mu
  exact congrArg (fun f : IncidenceAlgebra ℤ W => f u v) heq

/-- On Bruhat-comparable pairs, the constant coefficient of the unsigned KL inverse
is the Eulerian Möbius sign. -/
theorem pIncidenceInverse_coeff_zero {u v : W} (huv : cs.BruhatLE u v) :
    (cs.pIncidenceInverse u v).coeff 0 = (-1 : ℤ) ^ (cs.length v - cs.length u) := by
  rw [cs.pIncidenceInverse_coeff_zero_eq_mu, cs.mu_eq_neg_one_pow huv]

/-- *Strict-chain formula* for the unsigned KL inverse: `J(u, v)` is the sum, over the strict
Bruhat chains `u = a₀ < ⋯ < a_m = v`, of `(-1)^m P(a₀, a₁) ⋯ P(a_{m-1}, a_m)`. A strict chain
has at most `ℓ(v) - ℓ(u)` steps, so the range of `m` loses no chain. -/
theorem pIncidenceInverse_eq_sum_strictChains (u v : W) :
    letI := cs.bruhatPartialOrder
    letI := cs.bruhatLocallyFiniteOrder
    cs.pIncidenceInverse u v =
      ∑ m ∈ Finset.range (cs.length v - cs.length u + 1), ∑ l ∈ TauCeti.strictChains u v m,
        (-1) ^ m * (l.zipWith cs.pPolynomial l.tail).prod := by
  let _ := cs.bruhatPartialOrder
  let _ := cs.bruhatLocallyFiniteOrder
  rw [cs.pIncidenceInverse_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [pow_apply_eq_sum_strictChains _ cs.neg_pIncidenceAlgebra_sub_one_apply_self]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hneg : l.zipWith (fun x y => -cs.pPolynomial x y) l.tail =
      (l.zipWith cs.pPolynomial l.tail).map Neg.neg := by
    rw [List.map_zipWith]
  rw [TauCeti.prod_zipWith_congr_of_mem_strictChains (g := fun x y => -cs.pPolynomial x y)
    (fun x y hxy => by simp [IncidenceAlgebra.sub_apply, hxy.ne]) hl, hneg, List.prod_map_neg,
    List.length_zipWith, List.length_tail, (TauCeti.mem_strictChains.1 hl).1]
  simp

/-- Along a strict Bruhat chain with `m` steps from `a` to `b`, the product of the KL
polynomials of the steps satisfies `2 deg + m ≤ ℓ(b) - ℓ(a)`. The product may vanish only
through its factors, and then its degree is zero. -/
theorem two_mul_natDegree_prod_zipWith_pPolynomial_add_le {a b : W} {m : ℕ} {l : List W}
    (hl : letI := cs.bruhatPartialOrder
      letI := cs.bruhatLocallyFiniteOrder
      l ∈ TauCeti.strictChains a b m) :
    2 * (l.zipWith cs.pPolynomial l.tail).prod.natDegree + m ≤ cs.length b - cs.length a := by
  let _ := cs.bruhatPartialOrder
  let _ := cs.bruhatLocallyFiniteOrder
  induction m generalizing a l with
  | zero =>
    rw [TauCeti.strictChains_zero] at hl
    split_ifs at hl
    · simp_all
    · simp at hl
  | succ m ih =>
    obtain ⟨c, hc, l', hl', rfl⟩ := TauCeti.mem_strictChains_succ.1 hl
    have hac : a < c := (Finset.mem_Ioc.1 hc).1
    have hac' : cs.BruhatLE a c := by
      have h := hac.le
      rwa [cs.bruhatPartialOrder_le] at h
    have hcb : cs.BruhatLE c b := by
      have h := TauCeti.le_of_mem_strictChains hl'
      rwa [cs.bruhatPartialOrder_le] at h
    have h₁ := cs.two_mul_natDegree_pPolynomial_lt hac' hac.ne
    have h₂ := ih hl'
    have h₃ := hcb.length_le
    have h₄ : (cs.pPolynomial a c * (l'.zipWith cs.pPolynomial l'.tail).prod).natDegree ≤
        (cs.pPolynomial a c).natDegree + (l'.zipWith cs.pPolynomial l'.tail).prod.natDegree :=
      natDegree_mul_le
    rw [TauCeti.prod_zipWith_cons_of_mem_strictChains _ a hl']
    omega

end CoxeterSystem
