/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.CharP.ArtinSchreier
public import TauCeti.FieldTheory.FunctionField.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Eisenstein
public import TauCeti.RingTheory.Valuation.Discrete.PowerSubSelf

import Mathlib.Data.Nat.Prime.Int
import TauCeti.FieldTheory.ArtinSchreier.Basic
import TauCeti.FieldTheory.FunctionField.Place.Extension.Existence
import TauCeti.FieldTheory.FunctionField.Place.Extension.Independence

/-!
# Total ramification at a prime-to-characteristic Artin–Schreier pole

Suppose `F' = F(y)` and `y ^ p - y = u` in characteristic `p`. If `u` has a pole at `P`
whose order is not divisible by `p`, every place `P'` above `P` is totally ramified:
`[F' : F] = e(P' ∣ P) = p` and `ord_{P'} y = ord_P u`. The existing total-ramification
API then gives relative degree one and uniqueness of the place above `P`.

The results are stated in the characteristic-independent form `y ^ n - y = u`, `n > 1`,
and `gcd(n, ord_P u) = 1`. Taking orders gives `n · ord_{P'} y = e(P' ∣ P) · ord_P u`,
so `n` divides `e`. The polynomial relation bounds the degree by `n`, and the fundamental
inequality bounds `e` by that degree. Thus the extension degree is proved, rather than
assumed. No existence of a reduced representative is claimed: in the Artin–Schreier
application, the prime-to-`p` pole is an explicit input.

Applying the degree formula to a root of any irreducible factor of `Y ^ n - Y - u` shows
that the factor has degree `n`. This proves irreducibility over `F` in any characteristic.
The polynomial and Laurent plane curves in `ArtinSchreier/PlaneCurve` use this criterion
at infinity and at zero, respectively.

Replacing `y` by `y - w` with `w ∈ F` replaces `u` by the equivalent representative
`u - (w ^ p - w)` (`TauCeti.sub_algebraMap_pow_sub_self_eq`). Hence the same conclusions hold
when only some translate `u - (w ^ p - w)` has a prime-to-`p` pole, i.e. for a supplied reduced
Artin–Schreier representative.

The base-field obstruction is
`Valuation.ne_pow_sub_self_of_ord_neg_of_not_dvd`: such a pole also ensures
`u ≠ w ^ p - w` for every `w ∈ F`.

The Bezout identity between the characteristic and a reduced pole order gives an explicit
uniformizer generator `z = y ^ β * t ^ α`.  This is the generator whose Galois displacements
enter the derivative calculation for the Artin--Schreier different.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Proposition 3.7.8.
-/

public section

open Polynomial
open scoped IntermediateField

namespace TauCeti.Place

universe u u' v v'

variable {k : Type u} {k' : Type u'} {F : Type v} {F' : Type v'}
variable [Field k] [Field k'] [Field F] [Field F']
variable [Algebra k k'] [Algebra k F] [Algebra k' F'] [Algebra F F'] [Algebra k F']
variable [IsScalarTower k k' F'] [IsScalarTower k F F']
variable (k F) [Algebra.IsIntegral F F'] {P' : Place k' F'}

/-- Orders in `y ^ n - y = u` at a pole of `u`: the power term dominates, giving
`n · ord_{P'} y = e(P' ∣ P) · ord_P u`. -/
theorem natCast_mul_ord_eq_ramificationIdx_mul_ord_of_pow_sub_self_eq
    {y : F'} {n : ℕ} {u : F} (hn : 1 < n)
    (hy : y ^ n - y = algebraMap F F' u) (hu : (P'.restrict k F).ord u < 0) :
    (n : ℤ) * P'.ord y = ramificationIdx F P' * (P'.restrict k F).ord u := by
  have hneg : P'.ord (y ^ n - y) < 0 := by
    rw [hy, ord_algebraMap_restrict k F P']
    exact mul_neg_of_pos_of_neg (by exact_mod_cast ramificationIdx_pos F P') hu
  have hyneg : P'.valuation.ord y < 0 :=
    (P'.valuation.ord_pow_sub_self_neg_iff hn y).mp (by
      rwa [Valuation.ord_def, ← P'.ord_def])
  calc
    (n : ℤ) * P'.ord y = P'.ord (y ^ n - y) := by
      simpa only [Valuation.ord_def, ← P'.ord_def] using
        (P'.valuation.ord_pow_sub_self_of_ord_neg hn hyneg).symm
    _ = ramificationIdx F P' * (P'.restrict k F).ord u := by
      rw [hy, ord_algebraMap_restrict k F P']

/-- A pole of `u` of order coprime to `n` forces `n` to divide the ramification index in
`y ^ n - y = u`: comparing orders gives `n · ord_{P'} y = e(P' ∣ P) · ord_P u`. No generation
hypothesis on `y` is needed. -/
theorem dvd_ramificationIdx_of_pow_sub_self_eq_of_gcd_ord_eq_one
    {y : F'} {n : ℕ} {u : F} (hn : 1 < n)
    (hy : y ^ n - y = algebraMap F F' u) (hu : (P'.restrict k F).ord u < 0)
    (hcop : Int.gcd n ((P'.restrict k F).ord u) = 1) : n ∣ ramificationIdx F P' :=
  Int.natCast_dvd_natCast.mp <| Int.dvd_of_dvd_mul_left_of_gcd_one
    ⟨P'.ord y, (natCast_mul_ord_eq_ramificationIdx_mul_ord_of_pow_sub_self_eq k F hn hy hu).symm⟩
    hcop

private theorem finrank_eq_and_ramificationIdx_eq_of_pow_sub_self_eq
    {y : F'} {n : ℕ} {u : F} (hn : 1 < n) (hgen : F⟮y⟯ = ⊤)
    (hy : y ^ n - y = algebraMap F F' u) (hu : (P'.restrict k F).ord u < 0)
    (hcop : Int.gcd n ((P'.restrict k F).ord u) = 1) :
    Module.finrank F F' = n ∧ ramificationIdx F P' = n := by
  have hint : IsIntegral F y := Algebra.IsIntegral.isIntegral y
  have hfr : Module.finrank F F' = (minpoly F y).natDegree := by
    rw [← IntermediateField.finrank_top', ← hgen, IntermediateField.adjoin.finrank hint]
  have hfin : FiniteDimensional F F' := FiniteDimensional.of_finrank_pos (by
    rw [hfr]
    exact minpoly.natDegree_pos hint)
  have hmonic : (X ^ n - (X + C u) : F[X]).Monic :=
    monic_X_pow_sub (by rw [degree_X_add_C]; exact_mod_cast hn)
  have hroot : aeval y (X ^ n - (X + C u)) = 0 := by
    simp only [map_sub, map_pow, aeval_X, map_add, aeval_C]
    rw [sub_add_eq_sub_sub, hy, sub_self]
  have hdeg : (X ^ n - (X + C u) : F[X]).natDegree = n := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by
      rw [natDegree_X_add_C, natDegree_X_pow]
      exact hn), natDegree_X_pow]
  have hle : Module.finrank F F' ≤ n := by
    rw [hfr, ← hdeg]
    exact natDegree_le_natDegree (minpoly.min F y hmonic hroot)
  have hlow : n ≤ ramificationIdx F P' :=
    Nat.le_of_dvd (ramificationIdx_pos F P')
      (dvd_ramificationIdx_of_pow_sub_self_eq_of_gcd_ord_eq_one k F hn hy hu hcop)
  have he : ramificationIdx F P' ≤ Module.finrank F F' := ramificationIdx_le_finrank F P'
  omega

/-- A generator satisfying `y ^ n - y = u` has degree `n` if `u` has a pole of order
coprime to `n`. In particular this proves degree `p` for an Artin–Schreier equation with a
prime-to-`p` pole. -/
theorem finrank_eq_of_pow_sub_self_eq_of_gcd_ord_eq_one
    {y : F'} {n : ℕ} {u : F} (hn : 1 < n) (hgen : F⟮y⟯ = ⊤)
    (hy : y ^ n - y = algebraMap F F' u) (hu : (P'.restrict k F).ord u < 0)
    (hcop : Int.gcd n ((P'.restrict k F).ord u) = 1) : Module.finrank F F' = n :=
  (finrank_eq_and_ramificationIdx_eq_of_pow_sub_self_eq k F hn hgen hy hu hcop).1

/-- A pole of order coprime to `n` is totally ramified in a generated extension
`y ^ n - y = u`: the ramification index equals `n`. -/
theorem ramificationIdx_eq_of_pow_sub_self_eq_of_gcd_ord_eq_one
    {y : F'} {n : ℕ} {u : F} (hn : 1 < n) (hgen : F⟮y⟯ = ⊤)
    (hy : y ^ n - y = algebraMap F F' u) (hu : (P'.restrict k F).ord u < 0)
    (hcop : Int.gcd n ((P'.restrict k F).ord u) = 1) : ramificationIdx F P' = n :=
  (finrank_eq_and_ramificationIdx_eq_of_pow_sub_self_eq k F hn hgen hy hu hcop).2

/-- A pole of order coprime to `n` is totally ramified in `F(y) / F` when
`y ^ n - y = u`. The existing total-ramification API gives relative degree one and a
singleton fibre over the restricted place. -/
theorem isTotallyRamified_of_pow_sub_self_eq_of_gcd_ord_eq_one
    {y : F'} {n : ℕ} {u : F} (hn : 1 < n) (hgen : F⟮y⟯ = ⊤)
    (hy : y ^ n - y = algebraMap F F' u) (hu : (P'.restrict k F).ord u < 0)
    (hcop : Int.gcd n ((P'.restrict k F).ord u) = 1) : IsTotallyRamified F P' := by
  have h := finrank_eq_and_ramificationIdx_eq_of_pow_sub_self_eq k F hn hgen hy hu hcop
  rw [isTotallyRamified_iff, h.1, h.2]

/-- The generator has the same order as `u` below a totally ramified pole of
`y ^ n - y = u`, provided the pole order is coprime to `n`. -/
theorem ord_eq_of_pow_sub_self_eq_of_gcd_ord_eq_one
    {y : F'} {n : ℕ} {u : F} (hn : 1 < n) (hgen : F⟮y⟯ = ⊤)
    (hy : y ^ n - y = algebraMap F F' u) (hu : (P'.restrict k F).ord u < 0)
    (hcop : Int.gcd n ((P'.restrict k F).ord u) = 1) :
    P'.ord y = (P'.restrict k F).ord u := by
  have hkey := natCast_mul_ord_eq_ramificationIdx_mul_ord_of_pow_sub_self_eq k F hn hy hu
  rw [ramificationIdx_eq_of_pow_sub_self_eq_of_gcd_ord_eq_one k F hn hgen hy hu hcop] at hkey
  exact mul_left_cancel₀ (by exact_mod_cast (by omega : n ≠ 0)) hkey

/-- At a reduced Artin--Schreier pole, a Bezout combination of the pole generator and a
uniformizer from the field below is a uniformizer that still generates the extension.  The
displayed construction is the one used to evaluate Galois displacements in the different
formula. -/
theorem exists_eq_zpow_mul_adjoin_eq_top_ord_eq_one_of_pow_sub_self_eq_of_gcd_ord_eq_one
    {y : F'} {n : ℕ} {u : F} (hn : 1 < n) (hgen : F⟮y⟯ = ⊤)
    (hy : y ^ n - y = algebraMap F F' u) (hu : (P'.restrict k F).ord u < 0)
    (hcop : Int.gcd n ((P'.restrict k F).ord u) = 1) :
    ∃ (z : F') (t : F) (α β : ℤ),
      (P'.restrict k F).ord t = 1 ∧
      (n : ℤ) * α + (P'.restrict k F).ord u * β = 1 ∧
      z = y ^ β * algebraMap F F' t ^ α ∧ F⟮z⟯ = ⊤ ∧ P'.ord z = 1 := by
  let _ : FiniteDimensional F F' := FiniteDimensional.of_finrank_pos (by
    rw [finrank_eq_of_pow_sub_self_eq_of_gcd_ord_eq_one k F hn hgen hy hu hcop]
    omega)
  set α := Int.gcdA n ((P'.restrict k F).ord u)
  set β := Int.gcdB n ((P'.restrict k F).ord u)
  have hab : (n : ℤ) * α + (P'.restrict k F).ord u * β = 1 := by
    rw [← Int.gcd_eq_gcd_ab, hcop, Nat.cast_one]
  obtain ⟨t, ht0, ht⟩ := (P'.restrict k F).exists_ne_zero_ord_eq 1
  have hmap0 : algebraMap F F' t ≠ 0 := (_root_.map_ne_zero _).mpr ht0
  have hyord := ord_eq_of_pow_sub_self_eq_of_gcd_ord_eq_one k F hn hgen hy hu hcop
  have hy0 : y ≠ 0 := by
    intro hyzero
    rw [hyzero, P'.ord_zero] at hyord
    omega
  set z := y ^ β * algebraMap F F' t ^ α with hz
  have hzord : P'.ord z = 1 := by
    rw [hz, P'.ord_mul (zpow_ne_zero _ hy0) (zpow_ne_zero _ hmap0), P'.ord_zpow,
      P'.ord_zpow, hyord, ord_algebraMap_restrict k F P', ht]
    have he := ramificationIdx_eq_of_pow_sub_self_eq_of_gcd_ord_eq_one
      k F hn hgen hy hu hcop
    rw [he]
    linarith
  have htot := isTotallyRamified_of_pow_sub_self_eq_of_gcd_ord_eq_one
    k F hn hgen hy hu hcop
  exact ⟨z, t, α, β, ht, hab, rfl,
    adjoin_eq_top_of_isTotallyRamified_of_ord_eq_one F htot hzord, hzord⟩

/-- Shared setup for reduced Artin–Schreier poles: translating the generator by `-w` turns a
reduced pole of `u - (w ^ p - w)` into the prime-to-`p` pole case of
`finrank_eq_and_ramificationIdx_eq_of_pow_sub_self_eq`. -/
private theorem finrank_eq_and_ramificationIdx_eq_of_exists_reduced_artinSchreier_pole
    (p : ℕ) [Fact p.Prime] [CharP F p] {y : F'} {u : F}
    (hgen : F⟮y⟯ = ⊤) (hy : y ^ p - y = algebraMap F F' u)
    (hpole : ∃ w : F, (P'.restrict k F).ord (u - (w ^ p - w)) < 0 ∧
      ¬ (p : ℤ) ∣ (P'.restrict k F).ord (u - (w ^ p - w))) :
    Module.finrank F F' = p ∧ ramificationIdx F P' = p := by
  obtain ⟨w, hwneg, hwdvd⟩ := hpole
  -- Translating the generator by `-w` does not change the field it generates.
  have hadj : F⟮y - algebraMap F F' w⟯ = ⊤ := by
    simpa [sub_eq_add_neg] using
      (IntermediateField.adjoin_simple_add_algebraMap y (-w)).trans hgen
  have : CharP F' p := charP_of_injective_algebraMap (algebraMap F F').injective p
  apply finrank_eq_and_ramificationIdx_eq_of_pow_sub_self_eq k F
    (Fact.out : p.Prime).one_lt hadj
  · rw [sub_algebraMap_pow_sub_self_eq, hy, ← map_sub]
  · exact hwneg
  · exact Int.isCoprime_iff_gcd_eq_one.mp
      ((Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)).coprime_iff_not_dvd.mpr hwdvd)

/-- A reduced Artin–Schreier pole is totally ramified: if some representative
`u - (w ^ p - w)` of the class of `u` has a pole of order prime to `p` below `P'`, then `P'` is
totally ramified over that place. No perfection hypothesis on the residue field is needed. -/
theorem isTotallyRamified_of_exists_reduced_artinSchreier_pole
    (p : ℕ) [Fact p.Prime] [CharP F p] {y : F'} {u : F}
    (hgen : F⟮y⟯ = ⊤) (hy : y ^ p - y = algebraMap F F' u)
    (hpole : ∃ w : F, (P'.restrict k F).ord (u - (w ^ p - w)) < 0 ∧
      ¬ (p : ℤ) ∣ (P'.restrict k F).ord (u - (w ^ p - w))) :
    IsTotallyRamified F P' := by
  have h := finrank_eq_and_ramificationIdx_eq_of_exists_reduced_artinSchreier_pole k F p
    hgen hy hpole
  rw [isTotallyRamified_iff, h.1, h.2]

/-- A reduced Artin–Schreier pole forces the extension to have degree `p`: if some
representative `u - (w ^ p - w)` of the class of `u` has a pole of order prime to `p` below
`P'`, then `[F' : F] = p`. -/
theorem finrank_eq_of_exists_reduced_artinSchreier_pole
    (p : ℕ) [Fact p.Prime] [CharP F p] {y : F'} {u : F}
    (hgen : F⟮y⟯ = ⊤) (hy : y ^ p - y = algebraMap F F' u)
    (hpole : ∃ w : F, (P'.restrict k F).ord (u - (w ^ p - w)) < 0 ∧
      ¬ (p : ℤ) ∣ (P'.restrict k F).ord (u - (w ^ p - w))) :
    Module.finrank F F' = p :=
  (finrank_eq_and_ramificationIdx_eq_of_exists_reduced_artinSchreier_pole k F p
    hgen hy hpole).1

/-- At a reduced Artin–Schreier pole the ramification index is `p`. -/
theorem ramificationIdx_eq_of_exists_reduced_artinSchreier_pole
    (p : ℕ) [Fact p.Prime] [CharP F p] {y : F'} {u : F}
    (hgen : F⟮y⟯ = ⊤) (hy : y ^ p - y = algebraMap F F' u)
    (hpole : ∃ w : F, (P'.restrict k F).ord (u - (w ^ p - w)) < 0 ∧
      ¬ (p : ℤ) ∣ (P'.restrict k F).ord (u - (w ^ p - w))) :
    ramificationIdx F P' = p :=
  (finrank_eq_and_ramificationIdx_eq_of_exists_reduced_artinSchreier_pole k F p
    hgen hy hpole).2

/-- At a reduced Artin--Schreier pole, `p` divides the ramification index: comparing orders in
`(y - w) ^ p - (y - w) = u - (w ^ p - w)` gives `p · ord (y - w) = e · ord (u - (w ^ p - w))`,
and `p` does not divide the second order. -/
theorem dvd_ramificationIdx_of_exists_reduced_artinSchreier_pole
    (p : ℕ) [Fact p.Prime] [CharP F p] {y : F'} {u : F}
    (hy : y ^ p - y = algebraMap F F' u)
    (hpole : ∃ w : F, (P'.restrict k F).ord (u - (w ^ p - w)) < 0 ∧
      ¬ (p : ℤ) ∣ (P'.restrict k F).ord (u - (w ^ p - w))) :
    p ∣ ramificationIdx F P' := by
  obtain ⟨w, hwneg, hwdvd⟩ := hpole
  have : CharP F' p := charP_of_injective_algebraMap (algebraMap F F').injective p
  exact dvd_ramificationIdx_of_pow_sub_self_eq_of_gcd_ord_eq_one k F (Fact.out : p.Prime).one_lt
    (y := y - algebraMap F F' w) (P' := P')
    (by rw [sub_algebraMap_pow_sub_self_eq, hy, ← map_sub]) hwneg
    (Int.isCoprime_iff_gcd_eq_one.mp
      ((Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)).coprime_iff_not_dvd.mpr hwdvd))

end TauCeti.Place

namespace TauCeti.ArtinSchreier

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- If `u` has a pole of order coprime to `q > 1`, then `Y ^ q - Y - u` is irreducible over
the function field. The exponent and the characteristic may be chosen independently. -/
theorem irreducible_X_pow_sub_X_sub_C_of_coprime_pole (hF : IsFunctionField k F)
    (P : Place k F) {q : ℕ} (hq : 1 < q) {u : F} (hu : P.ord u < 0)
    (hcop : Int.gcd q (P.ord u) = 1) : Irreducible (X ^ q - X - C u : F[X]) := by
  classical
  have hdeg : (X ^ q - X - C u : F[X]).natDegree = q := by
    rw [natDegree_sub_C, natDegree_X_pow_sub_X hq]
  have hne : (X ^ q - X - C u : F[X]) ≠ 0 :=
    ne_zero_of_natDegree_gt (hdeg ▸ (by omega : 0 < q))
  have hnu : ¬ IsUnit (X ^ q - X - C u : F[X]) := by
    rw [isUnit_iff_degree_eq_zero, degree_eq_natDegree hne, hdeg, Nat.cast_eq_zero]
    omega
  -- A place over the pole bounds the degree of any irreducible factor from below.
  obtain ⟨g, hg, hdvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hne
  let : Fact (Irreducible g) := ⟨hg⟩
  let : FiniteDimensional F (AdjoinRoot g) := (AdjoinRoot.powerBasis hg.ne_zero).finite
  obtain ⟨Q, hQ : Q.restrict k F = P⟩ := Place.restrict_surjective_of_finiteDimensional
    (k' := k) (F' := AdjoinRoot g) hF hF.finite_extension P
  have hdegree := Place.finrank_eq_of_pow_sub_self_eq_of_gcd_ord_eq_one k F (P' := Q)
    hq (IntermediateField.adjoin_root_eq_top g) (root_pow_sub_root_of_dvd hdvd)
    (hQ ▸ hu) (hQ ▸ hcop)
  rw [(AdjoinRoot.powerBasis hg.ne_zero).finrank, AdjoinRoot.powerBasis_dim] at hdegree
  exact (associated_of_dvd_of_natDegree_le hdvd hne (hdeg.trans hdegree.symm).le).irreducible hg

end TauCeti.ArtinSchreier
