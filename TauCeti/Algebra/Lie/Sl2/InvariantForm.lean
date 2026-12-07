/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Sl2.Standard
public import Mathlib.Algebra.Lie.InvariantForm
import TauCeti.Algebra.Regular.NatCast
import TauCeti.LinearAlgebra.SesquilinearForm.AdjointPair

/-!
# Invariant forms on the standard rank-one modules

An invariant bilinear form on `TauCeti.Sl2Std K n` has reflection sign `(-1)^n` when
`(n.factorial : K)` is regular. The result includes the zero form and degree zero and is stated
over an arbitrary commutative ring, without a field or algebraic-closure assumption.

`LinearMap.BilinForm.descFactorial_mul_apply_basis_rev_of_lieInvariant` states
`n.descFactorial i * B(vᵢ, vₙ₋ᵢ) = (-1)^i * i! * B(v₀, vₙ)`.
`LinearMap.BilinForm.factorial_mul_apply_basis_rev_of_lieInvariant` gives the corresponding identity
with `n!` on the left. Both hold without regularity hypotheses, including when factorials vanish.
Under factorial regularity, the form vanishes away from the antidiagonal and satisfies
`LinearMap.BilinForm.flip_eq_neg_one_pow_smul_of_lieInvariant`.
Degree one includes characteristic two.

The regularity hypothesis cannot be omitted in general: in characteristic three, the degree-five
module has a nonzero symmetric invariant form, which fails the negative reflection sign.

## References

* P. Etingof, *Lie Groups and Lie Algebras*, Proposition 32.14: the rank-one sign in the
  principal-`sl₂` proof of the invariant-form symmetry criterion.
-/

public section

open LieAlgebra TauCeti TauCeti.Sl2Std

namespace LinearMap.BilinForm

variable {K : Type*} [CommRing K] {n : ℕ}
  (B : LinearMap.BilinForm K (Sl2Std K n))
  (hB : B.lieInvariant (SpecialLinear.sl (Fin 2) K))

include hB

/-- For an invariant form, `n.descFactorial i * B(vᵢ, vₙ₋ᵢ) = (-1)^i * i! * B(v₀, vₙ)`
over every commutative ring, without a characteristic or scalar-regularity hypothesis. -/
theorem descFactorial_mul_apply_basis_rev_of_lieInvariant (i : Fin (n + 1)) :
    (n.descFactorial (i : ℕ) : K) * B (basis K n i) (basis K n i.rev) =
      (-1 : K) ^ (i : ℕ) * ((i : ℕ).factorial : K) *
        B (basis K n 0) (basis K n (Fin.last n)) := by
  have hadj : LinearMap.IsAdjointPair B B (lower K n)
      (-(lower K n) : Module.End K (Sl2Std K n)) := by
    intro v w
    simpa only [lie_slFinTwoBasis_one, LinearMap.neg_apply, map_neg] using
      hB (slFinTwoBasis K 1) v w
  have hleft : (lower K n ^ (i : ℕ)) (basis K n 0) =
      (n.descFactorial (i : ℕ) : K) • basis K n i := by
    funext j
    by_cases hk : (i : ℕ) ≤ (j : ℕ)
    · have heq : (⟨(j : ℕ) - (i : ℕ), by omega⟩ : Fin (n + 1)) = 0 ↔ j = i := by
        simp only [Fin.ext_iff, Fin.val_zero]
        omega
      by_cases hj : j = i
      · subst j; simp [lower_pow_apply, basis_apply,
          Nat.sub_add_cancel (Nat.le_of_lt_succ i.isLt)]
      · simp [lower_pow_apply, hk, basis_apply, heq, hj]
    · have hj : j ≠ i := by intro h; subst j; exact hk le_rfl
      simp [lower_pow_apply, hk, basis_apply, hj]
  have hright : (lower K n ^ (i : ℕ)) (basis K n i.rev) =
      ((i : ℕ).factorial : K) • basis K n (Fin.last n) := by
    funext j
    by_cases hk : (i : ℕ) ≤ (j : ℕ)
    · have heq : (⟨(j : ℕ) - (i : ℕ), by omega⟩ : Fin (n + 1)) = i.rev ↔
          j = Fin.last n := by
        simp only [Fin.ext_iff, Fin.val_rev, Fin.val_last]
        have := j.isLt
        omega
      by_cases hj : j = Fin.last n
      · subst j; simp [lower_pow_apply, basis_apply, Fin.ext_iff, Fin.val_rev,
          Nat.descFactorial_self, Nat.le_of_lt_succ i.isLt]
      · simp [lower_pow_apply, hk, basis_apply, heq, hj]
    · have hj : j ≠ Fin.last n := by
        intro h; subst j; exact hk (Nat.le_of_lt_succ i.isLt)
      simp [lower_pow_apply, hk, basis_apply, hj]
  have h := hadj.pow (i : ℕ) (basis K n 0) (basis K n i.rev)
  rw [hleft, neg_eq_neg_one_smul K (lower K n), smul_pow] at h
  simpa only [LinearMap.smul_apply, hright,
    map_smul, smul_apply, smul_eq_mul, mul_assoc] using h

/-- This computes `n!` times each antidiagonal entry of any invariant form.
The identity remains valid when the factorial vanishes or is a zero divisor. -/
theorem factorial_mul_apply_basis_rev_of_lieInvariant (i : Fin (n + 1)) :
    (n.factorial : K) * B (basis K n i) (basis K n i.rev) =
      (-1 : K) ^ (i : ℕ) * ((i : ℕ).factorial : K) * ((n - (i : ℕ)).factorial : K) *
        B (basis K n 0) (basis K n (Fin.last n)) := by
  have h := descFactorial_mul_apply_basis_rev_of_lieInvariant B hB i
  have hfac := congrArg (fun a : ℕ ↦ (a : K))
    (Nat.factorial_mul_descFactorial (Nat.le_of_lt_succ i.isLt))
  simp only [Nat.cast_mul] at hfac
  linear_combination ((n - (i : ℕ)).factorial : K) * h -
    B (basis K n i) (basis K n i.rev) * hfac

/-- An invariant form vanishes at an entry whose Cartan eigenvalue sum is regular. -/
@[simp]
theorem apply_basis_eq_zero_of_lieInvariant_of_isRegular (i j : Fin (n + 1))
    (hreg : IsRegular ((2 : K) * ((n : K) - (i : ℕ) - (j : ℕ)))) :
    B (basis K n i) (basis K n j) = 0 := by
  have h := hB (slFinTwoBasis K 2) (basis K n i) (basis K n j)
  simp only [lie_slFinTwoBasis_two, diag_basis, map_smul, LinearMap.smul_apply,
    smul_eq_mul] at h
  apply hreg.left
  simp only [mul_zero]
  linear_combination h

/-- Away from the antidiagonal, an invariant form vanishes when the factorial is regular. -/
@[simp]
theorem apply_basis_eq_zero_of_lieInvariant (hreg : IsRegular (n.factorial : K))
    (i j : Fin (n + 1)) (hij : (i : ℕ) + (j : ℕ) ≠ n) :
    B (basis K n i) (basis K n j) = 0 := by
  rcases Nat.lt_or_ge n 2 with hsmall | hlarge
  · interval_cases n
    · omega
    · have hr : raise K 1 (basis K 1 (Fin.last 1)) = basis K 1 0 := by
        have hindex : (⟨(Fin.last 1 : ℕ) - 1, by decide⟩ : Fin 2) = 0 := by
          apply Fin.ext; simp
        rw [raise_basis, hindex]
        simp
      have hl : lower K 1 (basis K 1 0) = basis K 1 (Fin.last 1) := by
        have hindex : (⟨((0 : Fin 2) : ℕ) + 1, by decide⟩ : Fin 2) = Fin.last 1 := by
          apply Fin.ext; simp
        rw [lower_basis _ (by decide), hindex]
        simp
      have he := hB (slFinTwoBasis K 0) (basis K 1 (Fin.last 1)) (basis K 1 0)
      have hf := hB (slFinTwoBasis K 1) (basis K 1 0) (basis K 1 (Fin.last 1))
      have he0 : B (basis K 1 0) (basis K 1 0) = 0 := by
        simpa only [lie_slFinTwoBasis_zero, hr, raise_basis_zero, map_zero, neg_zero] using he
      have hf1 : B (basis K 1 (Fin.last 1)) (basis K 1 (Fin.last 1)) = 0 := by
        simpa only [lie_slFinTwoBasis_one, hl, lower_basis_last, map_zero, neg_zero] using hf
      fin_cases i <;> fin_cases j
      · exact he0
      · exact False.elim (hij rfl)
      · exact False.elim (hij rfl)
      · have hindex : (⟨1, by decide⟩ : Fin 2) = Fin.last 1 := by apply Fin.ext; rfl
        rw [hindex]
        exact hf1
  · apply apply_basis_eq_zero_of_lieInvariant_of_isRegular B hB i j
    have htwo : IsRegular (2 : K) :=
      isRegular_natCast_of_dvd (Nat.dvd_factorial (by decide) hlarge) hreg
    by_cases hsum : (i : ℕ) + (j : ℕ) ≤ n
    · have hd : IsRegular (((n - ((i : ℕ) + (j : ℕ))) : ℕ) : K) :=
        isRegular_natCast_of_dvd (Nat.dvd_factorial (by omega) (by omega)) hreg
      simpa only [Nat.cast_sub hsum, Nat.cast_add, sub_add_eq_sub_sub] using htwo.mul hd
    · have hd : IsRegular ((((i : ℕ) + (j : ℕ) - n) : ℕ) : K) :=
        isRegular_natCast_of_dvd (Nat.dvd_factorial (by omega) (by omega)) hreg
      have hneg : IsRegular (-((((i : ℕ) + (j : ℕ) - n) : ℕ) : K)) :=
        IsRegular.of_mul_right (a := (-1 : K)) (by simpa only [neg_one_mul, neg_neg] using hd)
      convert htwo.mul hneg using 1
      congr 1
      rw [Nat.cast_sub (by omega : n ≤ (i : ℕ) + (j : ℕ)), Nat.cast_add]
      ring

/-- An invariant bilinear form on `V(n)` has reflection sign `(-1)^n` under regularity of `n!`.
The zero form and degree zero are included, without field or algebraic-closure hypotheses. -/
theorem flip_eq_neg_one_pow_smul_of_lieInvariant (hreg : IsRegular (n.factorial : K)) :
    B.flip = (-1 : K) ^ n • B := by
  apply ext_basis (b := basis K n)
  intro i j
  simp only [LinearMap.BilinForm.flip_apply, LinearMap.smul_apply, smul_eq_mul]
  by_cases hij : j = i.rev
  · subst j
    apply hreg.left
    have hi := factorial_mul_apply_basis_rev_of_lieInvariant B hB i
    have hr := factorial_mul_apply_basis_rev_of_lieInvariant B hB i.rev
    have hival : (i : ℕ) ≤ n := Nat.le_of_lt_succ i.isLt
    simp only [Fin.rev_rev, Fin.val_rev, Nat.add_sub_add_right,
      Nat.sub_sub_self hival] at hr
    have hsign : (-1 : K) ^ n * (-1 : K) ^ (i : ℕ) = (-1 : K) ^ (n - (i : ℕ)) := by
      have hexp : n + (i : ℕ) = (n - (i : ℕ)) + 2 * (i : ℕ) := by omega
      rw [← pow_add, hexp, pow_add, pow_mul]
      simp
    calc
      (n.factorial : K) * B (basis K n i.rev) (basis K n i) =
          (-1 : K) ^ (n - (i : ℕ)) * ((n - (i : ℕ)).factorial : K) *
            ((i : ℕ).factorial : K) * B (basis K n 0) (basis K n (Fin.last n)) := hr
      _ = (-1 : K) ^ n * ((-1 : K) ^ (i : ℕ) * ((i : ℕ).factorial : K) *
          ((n - (i : ℕ)).factorial : K) * B (basis K n 0) (basis K n (Fin.last n))) := by
        rw [← hsign]
        ring
      _ = (-1 : K) ^ n * ((n.factorial : K) * B (basis K n i) (basis K n i.rev)) := by rw [hi]
      _ = (n.factorial : K) * ((-1 : K) ^ n * B (basis K n i) (basis K n i.rev)) := by ring
  · have hoff : (i : ℕ) + (j : ℕ) ≠ n := by
      intro h
      apply hij
      apply Fin.ext
      have := i.add_rev_cast
      omega
    rw [apply_basis_eq_zero_of_lieInvariant B hB hreg i j hoff,
      apply_basis_eq_zero_of_lieInvariant B hB hreg j i (by omega), mul_zero]

end LinearMap.BilinForm
