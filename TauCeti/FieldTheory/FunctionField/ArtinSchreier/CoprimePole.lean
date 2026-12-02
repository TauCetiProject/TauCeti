/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Basic
import TauCeti.FieldTheory.ArtinSchreier.Basic
import TauCeti.FieldTheory.FunctionField.Place.Extension.Existence

/-!
# Irreducibility from a pole of coprime order

At a pole of `u`, a root of `Y ^ q - Y - u` has negative order. If the ramification index
above the pole is `e`, the equation gives `q * ord(y) = e * ord(u)`. Coprimality forces
`q ∣ e`, and the ramification index is bounded by the degree of the root.

This gives the pole argument for the Artin–Schreier curves in §4.3 of
*Character Sums over Finite Fields*. Compare Stichtenoth, *Algebraic Function Fields and Codes*,
Proposition 3.7.8, for the characteristic-`p` case with exponent `p`.
-/

public section

open Polynomial

namespace TauCeti.ArtinSchreier

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

private theorem ord_pow_sub_self_of_pole (P : Place k F) {q : ℕ} (hq : 1 < q) {y : F}
    (h : P.ord (y ^ q - y) < 0) : P.ord (y ^ q - y) = q * P.ord y := by
  have hy : P.ord y < 0 := by
    by_contra! hpos
    have hmem := P.mem_integers_iff_ord_nonneg.mpr hpos
    exact h.not_ge (P.mem_integers_iff_ord_nonneg.mp
      (P.integers.sub_mem (P.integers.pow_mem hmem q) hmem))
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hy
  have hlt : (q : ℤ) * P.ord y < P.ord y := by
    have hq' : (1 : ℤ) < q := by exact_mod_cast hq
    simpa using mul_lt_mul_of_neg_right hq' hy
  rw [sub_eq_add_neg, P.ord_add_eq_min_of_ord_ne (pow_ne_zero q hy0) (neg_ne_zero.mpr hy0)
    (by simpa only [P.ord_pow, P.ord_neg] using hlt.ne), P.ord_pow, P.ord_neg, min_eq_left hlt.le]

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
  obtain ⟨Q, hQ⟩ := Place.restrict_surjective_of_finiteDimensional (k' := k) (F' := AdjoinRoot g)
    hF hF.finite_extension P
  change Q.restrict k F = P at hQ
  have hy := root_pow_sub_root_of_dvd hdvd
  have hord : Q.ord (AdjoinRoot.root g ^ q - AdjoinRoot.root g) =
      Place.ramificationIdx F Q * P.ord u := by
    rw [hy, Place.ord_algebraMap_restrict k F Q, hQ]
  have hpos := Place.ramificationIdx_pos F Q
  have hkey := ord_pow_sub_self_of_pole Q hq (hord ▸
    mul_neg_of_pos_of_neg (by exact_mod_cast hpos) hu)
  have hdiv : (q : ℤ) ∣ (Place.ramificationIdx F Q : ℤ) :=
    Int.dvd_of_dvd_mul_left_of_gcd_one ⟨Q.ord (AdjoinRoot.root g), hord.symm.trans hkey⟩ hcop
  have hle := Nat.le_of_dvd hpos (Int.natCast_dvd_natCast.mp hdiv)
  have hdeg' := Place.ramificationIdx_le_finrank F Q
  rw [(AdjoinRoot.powerBasis hg.ne_zero).finrank, AdjoinRoot.powerBasis_dim] at hdeg'
  have hassoc := associated_of_dvd_of_natDegree_le hdvd hne (hdeg.le.trans (hle.trans hdeg'))
  exact hassoc.irreducible hg

end TauCeti.ArtinSchreier
