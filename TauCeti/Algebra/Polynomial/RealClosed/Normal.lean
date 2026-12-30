/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.NormalPolynomial
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.FieldTheory.IsRealClosed.Basic
public import TauCeti.Algebra.Ring.Semireal
import Mathlib.Tactic.ComputeDegree
import TauCeti.Algebra.Polynomial.Coeff.Basic
import TauCeti.Algebra.Polynomial.Coeff.SignVariations
import TauCeti.Algebra.Polynomial.Normalize
import TauCeti.Algebra.QuadraticAlgebra.Basic
import TauCeti.Algebra.QuadraticAlgebra.RealPolynomial
import TauCeti.FieldTheory.RealClosure.AlgebraicClosed

/-!
# Sign variations of polynomials with roots in a sector

Let `R` be a real closed field and `R[i] = QuadraticAlgebra R (-1) 0`, and let `B` be the closed
sector `{z : Re z ≤ 0, (Im z)² ≤ 3 (Re z)²}` (`Polynomial.sector`). Then:

* if all roots of `T` in `R[i]` have nonpositive real part, `T` has no sign variation
  (`Polynomial.signVariations_eq_zero_of_forall_re_nonpos`, Proposition 2.39);
* a monic polynomial with all roots in `B` is normal (`Polynomial.isNormal_of_forall_mem_sector`,
  Proposition 2.40);
* if at most one root of `T`, counted with multiplicity, lies outside `B`, then the number of sign
  variations of `T` is the number of roots outside `B`
  (`Polynomial.signVariations_eq_countP_not_mem_sector`).

## Main definitions

* `Polynomial.sector`: the closed sector `B` of `R[i]`.

## Main statements

* `Polynomial.monic_induction_on_roots`: induction over the linear and irreducible quadratic
  factors of a monic polynomial over a real closed field with roots in a given set.
* `Polynomial.signVariations_eq_zero_of_forall_re_nonpos`: Proposition 2.39.
* `Polynomial.isNormal_of_forall_mem_sector`: Proposition 2.40.
* `Polynomial.signVariations_eq_countP_not_mem_sector`: Propositions 2.40 and 2.44.

## Proofs

The algebraic closedness of `R[i]` is
`TauCeti.RealClosure.isAlgClosed_quadraticAlgebra`.

The file is adapted from B. Braams, `lean-POLY`, <https://github.com/bjbraams/lean-POLY>, file
`POLY/RealRoots/Normal.lean`.

## References

* S. Basu, R. Pollack, M.-F. Roy, *Algorithms in Real Algebraic Geometry*, 2nd ed., Springer,
  2006, Propositions 2.39 and 2.40, Lemmas 2.41-2.43 and Proposition 2.44, pp. 47-49.
-/

public section

open Polynomial

namespace Polynomial

section Sector

variable {R : Type*} [Ring R] [PartialOrder R]

/-- The closed sector `B = {z ∈ R[i] : Re z ≤ 0, (Im z)² ≤ 3 (Re z)²}` of half-angle `π/3` about
the negative real axis (Basu–Pollack–Roy, Proposition 2.40, p. 48). -/
def sector : Set (QuadraticAlgebra R (-1) 0) := {z | z.re ≤ 0 ∧ z.im ^ 2 ≤ 3 * z.re ^ 2}

/-- Membership in the sector `B`. -/
@[simp]
theorem mem_sector {z : QuadraticAlgebra R (-1) 0} :
    z ∈ sector ↔ z.re ≤ 0 ∧ z.im ^ 2 ≤ 3 * z.re ^ 2 :=
  Iff.rfl

end Sector

section RealClosed

variable {R : Type*} [Field R] [IsRealClosed R]

open scoped TauCeti.RealClosure

/-- **Induction on the roots in `R[i]`.** Let `S ⊆ R[i]` and let `P` be a property of
polynomials over a real closed field `R` that holds for `1`, is closed under products, and holds
for `X - r` with `r ∈ S` and for `X² - 2 Re(z) X + |z|²` with `z ∈ S \ R`. Then `P` holds for
every monic polynomial all of whose roots in `R[i]` lie in `S`. -/
theorem monic_induction_on_roots {P : R[X] → Prop} {S : Set (QuadraticAlgebra R (-1) 0)}
    {T : R[X]} (hT : T.Monic)
    (h : ∀ z ∈ (T.map (algebraMap R (QuadraticAlgebra R (-1) 0))).roots, z ∈ S)
    (one : P 1) (mul : ∀ p q, P p → P q → P (p * q))
    (lin : ∀ r : R, algebraMap R (QuadraticAlgebra R (-1) 0) r ∈ S → P (X - C r))
    (quad : ∀ z ∈ S, z.im ≠ 0 → P (X ^ 2 - C (2 * z.re) * X + C (z.re ^ 2 + z.im ^ 2))) :
    P T := by
  set ι := algebraMap R (QuadraticAlgebra R (-1) 0)
  induction hn : T.natDegree using Nat.strong_induction_on generalizing T with
  | _ n ih =>
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · rwa [hT.natDegree_eq_zero.1 hn]
  have hTmap : T.map ι ≠ 0 := (hT.map ι).ne_zero
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (T.map ι) (by
    rw [degree_map, degree_eq_natDegree hT.ne_zero, hn]
    exact_mod_cast hpos.ne')
  have hzr : z ∈ (T.map ι).roots := (mem_roots hTmap).2 hz
  have descend : ∀ D : R[X], D.Monic → 0 < D.natDegree → P D → D ∣ T → P T := by
    intro D hD hDpos hPD ⟨T₁, hT₁⟩
    have hT₁m : T₁.Monic := hD.of_mul_monic_left (hT₁ ▸ hT)
    have hdeg : T₁.natDegree < n := by
      rw [← hn, hT₁, hD.natDegree_mul hT₁m]
      omega
    have hroots : ∀ w ∈ (T₁.map ι).roots, w ∈ S := fun w hw => h w (by
      rw [mem_roots hTmap, IsRoot, hT₁, Polynomial.map_mul, eval_mul,
        ((mem_roots (hT₁m.map ι).ne_zero).1 hw), mul_zero])
    rw [hT₁]
    exact mul _ _ hPD (ih _ hdeg hT₁m hroots rfl)
  by_cases him : z.im = 0
  · have hzx : ι z.re = z := QuadraticAlgebra.algebraMap_re_of_im_eq_zero him
    exact descend _ (monic_X_sub_C _) (by simp) (lin _ (hzx ▸ h z hzr))
      (dvd_iff_isRoot.2 (QuadraticAlgebra.isRoot_re_of_isRoot_map hz him))
  · -- In `R[i]` the trace of `z` is `2 Re z` and its norm is `(Re z)² + (Im z)²`.
    have htr : QuadraticAlgebra.trace z = 2 * z.re := by simp [QuadraticAlgebra.trace_def]
    have hnorm : QuadraticAlgebra.norm z = z.re ^ 2 + z.im ^ 2 := by
      rw [QuadraticAlgebra.norm_def]
      ring
    have hdvd := QuadraticAlgebra.X_sq_sub_C_mul_X_add_C_dvd_of_isRoot_map hz him
    rw [htr, hnorm] at hdvd
    refine descend _ ?_ ?_ (quad z (h z hzr) him) hdvd
    · monicity!
    · have : (X ^ 2 - C (2 * z.re) * X + C (z.re ^ 2 + z.im ^ 2) : R[X]).natDegree = 2 := by
        compute_degree!
      omega

variable [LinearOrder R] [IsStrictOrderedRing R]

/-- A monic polynomial over a real closed field all of whose roots in `R[i]` have nonpositive
real part has nonnegative coefficients. -/
theorem coeff_nonneg_of_forall_re_nonpos {T : R[X]} (hT : T.Monic)
    (h : ∀ z ∈ (T.map (algebraMap R (QuadraticAlgebra R (-1) 0))).roots, z.re ≤ 0) (i : ℕ) :
    0 ≤ T.coeff i := by
  refine monic_induction_on_roots (P := fun p => ∀ i, 0 ≤ p.coeff i) (S := {z | z.re ≤ 0}) hT h
    isNormal_one.coeff_nonneg (fun p q hp hq => coeff_mul_nonneg hp hq) (fun r hr => ?_)
    (fun z hz _ => ?_) i
  · exact (isNormal_X_sub_C (by simpa using hr)).coeff_nonneg
  · intro i
    have : z.re ≤ 0 := hz
    rw [coeff_X_sq_sub_C_mul_X_add_C]
    split_ifs <;> nlinarith

/-- If all roots in `R[i]` of a polynomial `T` over a real closed field have nonpositive real part,
then no coefficient of `T` has the sign opposite to that of the leading coefficient. -/
theorem leadingCoeff_mul_coeff_nonneg_of_forall_re_nonpos {T : R[X]}
    (h : ∀ z ∈ (T.map (algebraMap R (QuadraticAlgebra R (-1) 0))).roots, z.re ≤ 0) (i : ℕ) :
    0 ≤ T.leadingCoeff * T.coeff i := by
  obtain ⟨T', hT', hTT', hroots⟩ :=
    exists_monic_eq_C_leadingCoeff_mul (algebraMap R (QuadraticAlgebra R (-1) 0)) T
  have hi : T.coeff i = T.leadingCoeff * T'.coeff i := by
    conv_lhs => rw [hTT', coeff_C_mul]
  rw [hi, ← mul_assoc]
  exact mul_nonneg (mul_self_nonneg _) (coeff_nonneg_of_forall_re_nonpos hT' (hroots ▸ h) i)

/-- A monic polynomial over a real closed field all of whose roots in `R[i]` lie in the sector
`B` is normal (Basu–Pollack–Roy, Proposition 2.40, p. 48). -/
theorem isNormal_of_forall_mem_sector {T : R[X]} (hT : T.Monic)
    (h : ∀ z ∈ (T.map (algebraMap R (QuadraticAlgebra R (-1) 0))).roots, z ∈ sector) :
    IsNormal T :=
  monic_induction_on_roots hT h isNormal_one (fun _ _ => IsNormal.mul)
    (fun _ hr => isNormal_X_sub_C (by simpa using (mem_sector.mp hr).1))
    (fun _ hz _ => by
      obtain ⟨hre, him⟩ := mem_sector.mp hz
      exact isNormal_X_sq_sub_C_mul_X_add_C hre him)

/-- **No sign variation** (Basu–Pollack–Roy, Proposition 2.39, p. 47). If all roots in `R[i]`
of a polynomial `T` over a real closed field have nonpositive real part, then `T` has no sign
variation. -/
theorem signVariations_eq_zero_of_forall_re_nonpos {T : R[X]}
    (h : ∀ z ∈ (T.map (algebraMap R (QuadraticAlgebra R (-1) 0))).roots, z.re ≤ 0) :
    T.signVariations = 0 := by
  by_cases hT : T = 0
  · simp [hT, signVariations_zero]
  obtain ⟨T', hT', hTT', hroots⟩ :=
    exists_monic_eq_C_leadingCoeff_mul (algebraMap R (QuadraticAlgebra R (-1) 0)) T
  rw [hTT', signVariations_C_mul _ (leadingCoeff_ne_zero.2 hT)]
  exact signVariations_eq_zero_of_forall_coeff_nonneg
    (coeff_nonneg_of_forall_re_nonpos hT' (hroots ▸ h))

/-- A polynomial over a real closed field all of whose roots in `R[i]` lie in the sector `B` has
no sign variation. -/
theorem signVariations_eq_zero_of_forall_mem_sector {T : R[X]}
    (h : ∀ z ∈ (T.map (algebraMap R (QuadraticAlgebra R (-1) 0))).roots, z ∈ sector) :
    T.signVariations = 0 :=
  signVariations_eq_zero_of_forall_re_nonpos fun z hz => (mem_sector.mp (h z hz)).1

open scoped Classical in
/-- **One sign variation** (Basu–Pollack–Roy, Propositions 2.40 and 2.44, pp. 48–49). If all
roots in `R[i]` of a polynomial `T` over a real closed field, except at most one counted with
multiplicity, lie in the sector `B`, then the number of sign variations of `T` is the number of
roots outside `B`. For `T = 0` both numbers are `0`. -/
theorem signVariations_eq_countP_not_mem_sector {T : R[X]}
    (h : (T.map (algebraMap R (QuadraticAlgebra R (-1) 0))).roots.countP (· ∉ sector) ≤ 1) :
    T.signVariations =
      (T.map (algebraMap R (QuadraticAlgebra R (-1) 0))).roots.countP (· ∉ sector) := by
  by_cases hT : T = 0
  · simp [hT]
  set ι := algebraMap R (QuadraticAlgebra R (-1) 0)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h with h0 | h1
  · rw [h0]
    exact signVariations_eq_zero_of_forall_mem_sector fun z hz =>
      not_not.1 (Multiset.countP_eq_zero.1 h0 z hz)
  rw [h1]
  obtain ⟨y, hy, hyB⟩ := Multiset.countP_pos.1 (h1 ▸ Nat.one_pos)
  have hTmap : T.map ι ≠ 0 := (Polynomial.map_ne_zero hT)
  -- the root outside the sector is real: otherwise it and its conjugate are two roots outside
  have him : y.im = 0 := by
    by_contra him
    have hsyB : star y ∉ sector := by simpa [mem_sector] using hyB
    have hle := Multiset.countP_le_of_le (· ∉ sector)
      (QuadraticAlgebra.pair_star_le_roots_map hT ((mem_roots hTmap).1 hy) him)
    rw [h1, Multiset.insert_eq_cons, Multiset.countP_cons_of_pos (p := fun x => x ∉ sector) _ hyB,
      add_le_iff_nonpos_left, nonpos_iff_eq_zero, Multiset.countP_eq_zero] at hle
    exact hle _ (Multiset.mem_singleton_self _) hsyB
  have hyx : ι y.re = y := QuadraticAlgebra.algebraMap_re_of_im_eq_zero him
  have hr : 0 < y.re := by
    by_contra hr
    exact hyB (mem_sector.mpr ⟨not_lt.1 hr, by rw [him, zero_pow two_ne_zero]; positivity⟩)
  have hroot : T.IsRoot y.re :=
    QuadraticAlgebra.isRoot_re_of_isRoot_map ((mem_roots hTmap).1 hy) him
  set A := T /ₘ (X - C y.re)
  have hTA : (X - C y.re) * A = T := mul_divByMonic_eq_iff_isRoot.2 hroot
  have hA : A ≠ 0 := by rintro hA; rw [hA, mul_zero] at hTA; exact hT hTA.symm
  have hrootsT : (T.map ι).roots = y ::ₘ (A.map ι).roots := by
    rw [← hTA, Polynomial.map_mul, roots_mul (by
      simpa only [← Polynomial.map_mul, hTA] using hTmap)]
    simp only [Polynomial.map_sub, map_X, map_C, roots_X_sub_C, hyx, Multiset.singleton_add]
  have hAB : ∀ z ∈ (A.map ι).roots, z ∈ sector := by
    rw [hrootsT, Multiset.countP_cons_of_pos (p := fun x => x ∉ sector) _ hyB,
      Nat.add_eq_right] at h1
    exact fun z hz => not_not.1 (Multiset.countP_eq_zero.1 h1 z hz)
  obtain ⟨A', hA', hAA', hrootsA⟩ := exists_monic_eq_C_leadingCoeff_mul ι A
  rw [← hTA, hAA', mul_left_comm, signVariations_C_mul _ (leadingCoeff_ne_zero.2 hA)]
  exact (isNormal_of_forall_mem_sector hA' (hrootsA ▸ hAB)).signVariations_X_sub_C_mul hr

end RealClosed

end Polynomial
