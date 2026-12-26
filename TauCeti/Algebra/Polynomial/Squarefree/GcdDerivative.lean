/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Squarefree.Decomposition
public import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Polynomial.Radical
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.Algebra.Polynomial.Derivative

/-!
# The gcd of a polynomial with its derivative

Let `F` be a field, `f ∈ F[X]` and `g₁, g₂, …` the squarefree factors of `f`, so that
`f = lc(f) ∏_{1 ≤ i ≤ deg f} gᵢⁱ`. If the characteristic of `F` is `0` or larger than `deg f`,
then each `gᵢ` is separable, and for `f ≠ 0` the monic gcd of `f` and `f'` is
`∏_{1 ≤ i ≤ deg f} gᵢ^(i-1)`, so that `f / gcd(f, f') = lc(f) ∏_{1 ≤ i ≤ deg f} gᵢ` is `lc(f)`
times the radical of `f`.

The hypothesis on the characteristic is a sufficient condition: it makes every multiplicity and
the degree of every irreducible factor of `f` nonzero in `F`. It cannot be dropped: over a field
of characteristic `ℓ > 0`, `f = Xˡ` has `f' = 0`, so `gcd(f, f') = Xˡ`, while `∏ gᵢ^(i-1) = Xˡ⁻¹`.

The proof compares `gcd(f, f')` with `f / rad(f) = lc(f) ∏ gᵢ^(i-1)`, which divides both `f` and
`f'` (Mathlib's `divRadical_dvd_derivative`). The quotient divides `rad(f)`; an irreducible factor
`p` of it would divide some `gⱼ`, so `f = pʲ h` with `p ∤ h`, and `pʲ` would divide `f'`, which
fails when `p` is separable and `j ≠ 0` in `F` (`Polynomial.not_pow_dvd_derivative_pow_mul`).

## Main results

* `Polynomial.separable_of_squarefree_of_dvd`: every squarefree divisor of `f ≠ 0` is separable.
* `Polynomial.separable_squarefreeFactor`: each `gᵢ` is separable.
* `Polynomial.not_pow_dvd_derivative_of_dvd_squarefreeFactor`: for a non-unit divisor `p` of `gⱼ`,
  `pʲ ∤ f'`.
* `Polynomial.gcd_derivative_eq_prod_squarefreeFactor_pow`: `gcd(f, f') = ∏ gᵢ^(i-1)` for `f ≠ 0`.
* `Polynomial.div_gcd_derivative_eq`: `f / gcd(f, f') = lc(f) ∏ gᵢ`.

## References

* J. von zur Gathen, J. Gerhard, *Modern Computer Algebra*, 3rd ed., Cambridge University Press,
  2013, Algorithm 14.19 and Theorem 14.20, p. 394 (monic `f`, characteristic `0`), and
  Exercise 14.22, p. 425.

The proofs are adapted from B. Braams, `lean-POLY` (<https://github.com/bjbraams/lean-POLY>),
`POLY/Squarefree/Decomposition.lean` (`POLY.Polynomial.separable_squarefreeFactor`,
`POLY.Polynomial.not_pow_dvd_derivative`,
`POLY.Polynomial.gcd_derivative_eq_prod_squarefreeFactor_pow`,
`POLY.Polynomial.div_gcd_derivative_eq_prod_squarefreeFactor`), stated there for monic `f`.
-/

public section

open UniqueFactorizationMonoid

namespace Polynomial

variable {F : Type*} [Field F] [DecidableEq F]

omit [DecidableEq F] in
/-- If `ringChar F = 0` or `deg f < ringChar F`, an irreducible divisor of `f ≠ 0` is separable:
its degree is at most `deg f`, hence nonzero in `F`. -/
theorem separable_of_irreducible_of_dvd {f p : F[X]}
    (hchar : ringChar F = 0 ∨ f.natDegree < ringChar F) (hf : f ≠ 0) (hp : Irreducible p)
    (hpf : p ∣ f) : p.Separable :=
  hp.separable_of_natCast_natDegree_ne_zero <| Nat.cast_ne_zero_of_le_of_ringChar hchar
    hp.natDegree_pos.ne' (natDegree_le_of_dvd hpf hf)

omit [DecidableEq F] in
/-- If `ringChar F = 0` or `deg f < ringChar F`, each squarefree divisor of `f ≠ 0` is separable. -/
theorem separable_of_squarefree_of_dvd {f p : F[X]}
    (hchar : ringChar F = 0 ∨ f.natDegree < ringChar F) (hf : f ≠ 0) (hp : Squarefree p)
    (hpf : p ∣ f) : p.Separable := by
  induction p using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hp.ne_zero rfl).elim
  | unit u hu => exact separable_one.of_dvd hu.dvd
  | mul r q _ hq ih =>
    obtain ⟨hqr, _, hr⟩ := squarefree_mul_iff.mp hp
    exact (separable_of_irreducible_of_dvd hchar hf hq ((dvd_mul_right q r).trans hpf)).mul
      (ih hr ((dvd_mul_left r q).trans hpf)) hqr.isCoprime

/-- If `ringChar F = 0` or `deg f < ringChar F`, each squarefree factor of `f` is separable.
Some hypothesis is needed: over `F = 𝔽_ℓ(t)`, the polynomial `f = Xˡ - t` is irreducible, so
`g₁ = f`, but `f' = 0`. -/
theorem separable_squarefreeFactor {f : F[X]}
    (hchar : ringChar F = 0 ∨ f.natDegree < ringChar F) (i : ℕ) :
    (squarefreeFactor f i).Separable := by
  by_cases hi : i = 0 ∨ f.natDegree < i
  · rw [squarefreeFactor_eq_one hi]
    exact separable_one
  have hf : f ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  apply separable_of_squarefree_of_dvd hchar hf (squarefree_squarefreeFactor f i)
  apply dvd_trans _ radical_dvd_self
  rw [← prod_squarefreeFactor_eq_radical]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_Icc.mpr (by omega))

/-- If `ringChar F = 0` or `deg f < ringChar F` and the non-unit `p` divides the `j`-th
squarefree factor of `f`, then `pʲ ∤ f'`. For an irreducible factor `q` of `p`, `f = qʲ h` with
`q ∤ h`, `q` is separable and `j ≠ 0` in `F`, so differentiation lowers the multiplicity `j` of `q`
by one. The hypothesis on the characteristic cannot be dropped: over `𝔽_ℓ`, `f = Xˡ` has
`g_ℓ = X` and `f' = 0`. -/
theorem not_pow_dvd_derivative_of_dvd_squarefreeFactor {f p : F[X]}
    (hchar : ringChar F = 0 ∨ f.natDegree < ringChar F) (hp : ¬IsUnit p) {j : ℕ}
    (hpj : p ∣ squarefreeFactor f j) : ¬p ^ j ∣ derivative f := by
  obtain ⟨q, hq, hqp⟩ := WfDvdMonoid.exists_irreducible_factor hp
    (ne_zero_of_dvd_ne_zero (squarefreeFactor_ne_zero f j) hpj)
  have hqj := hqp.trans hpj
  have hj := Finset.mem_Icc.mp (mem_Icc_of_dvd_squarefreeFactor hp hpj)
  have hf : f ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  obtain ⟨h, hfh, hqh⟩ := exists_eq_pow_mul_of_dvd_squarefreeFactor hq.not_isUnit hqj
  have hsep := separable_of_irreducible_of_dvd hchar hf hq
    (hfh ▸ dvd_mul_of_dvd_left (dvd_pow_self q (by omega)) h)
  have hjF : ¬q ∣ C (j : F) := fun hd ↦ hq.not_isUnit (isUnit_of_dvd_unit hd
    (isUnit_C.mpr (Nat.cast_ne_zero_of_le_of_ringChar hchar (by omega) hj.2).isUnit))
  intro hd
  rw [hfh] at hd
  exact not_pow_dvd_derivative_pow_mul hq.prime
    (fun hd ↦ hq.not_isUnit (hsep.isUnit_of_dvd' dvd_rfl hd)) hjF hqh
    ((pow_dvd_pow_of_dvd hqp j).trans hd)

/-- **The gcd of `f` and `f'`.** If `f ≠ 0` and `ringChar F = 0` or `deg f < ringChar F`, then
the monic gcd of `f` and `f'` is `∏_{1 ≤ i ≤ deg f} gᵢ^(i-1)`. The hypothesis on the
characteristic cannot be dropped: over `𝔽_ℓ`, `f = Xˡ` has `gcd(f, f') = Xˡ` but
`∏ gᵢ^(i-1) = Xˡ⁻¹`. -/
theorem gcd_derivative_eq_prod_squarefreeFactor_pow {f : F[X]} (hf : f ≠ 0)
    (hchar : ringChar F = 0 ∨ f.natDegree < ringChar F) :
    gcd f (derivative f) = ∏ i ∈ Finset.Icc 1 f.natDegree, squarefreeFactor f i ^ (i - 1) := by
  set u := EuclideanDomain.divRadical f
  have hu : C f.leadingCoeff *
      ∏ i ∈ Finset.Icc 1 f.natDegree, squarefreeFactor f i ^ (i - 1) = u :=
    C_leadingCoeff_mul_prod_squarefreeFactor_pow_sub_one f
  have hu0 : u ≠ 0 := EuclideanDomain.divRadical_ne_zero hf
  have hd0 : gcd f (derivative f) ≠ 0 := gcd_ne_zero_of_left hf
  obtain ⟨e, he⟩ : u ∣ gcd f (derivative f) :=
    dvd_gcd (EuclideanDomain.divRadical_dvd_self f) (divRadical_dvd_derivative f)
  have hew : e ∣ radical f := by
    rw [← mul_dvd_mul_iff_left hu0, ← he, EuclideanDomain.divRadical_mul_radical]
    exact gcd_dvd_left _ _
  have he_unit : IsUnit e := by
    by_contra hne
    obtain ⟨p, hp, hpe⟩ := WfDvdMonoid.exists_irreducible_factor hne
      (right_ne_zero_of_mul (he ▸ hd0))
    rw [← prod_squarefreeFactor_eq_radical] at hew
    obtain ⟨j, hj, hpj⟩ := (hp.prime.dvd_finsetProd_iff _).mp (hpe.trans hew)
    refine not_pow_dvd_derivative_of_dvd_squarefreeFactor hchar hp.not_isUnit hpj ?_
    have h1 : p ^ (j - 1) ∣ u := by
      rw [← hu]
      exact dvd_mul_of_dvd_right ((pow_dvd_pow_of_dvd hpj (j - 1)).trans
        (Finset.dvd_prod_of_mem (fun i ↦ squarefreeFactor f i ^ (i - 1)) hj)) _
    have h2 : p ^ j ∣ u * e := by
      rw [← Nat.sub_add_cancel (Finset.mem_Icc.mp hj).1, pow_succ]
      exact mul_dvd_mul h1 hpe
    exact h2.trans (he ▸ gcd_dvd_right _ _)
  refine eq_of_monic_of_associated ?_ (monic_prod_of_monic _ _ fun i _ ↦
    (monic_squarefreeFactor f i).pow _) ?_
  · rw [← normalize_gcd]
    exact monic_normalize hd0
  · rw [he]
    exact (associated_mul_unit_left u e he_unit).trans (hu ▸ associated_unit_mul_left _ _
      (isUnit_C.mpr (leadingCoeff_ne_zero.mpr hf).isUnit))

/-- **The squarefree part.** If `ringChar F = 0` or `deg f < ringChar F`, then
`f / gcd(f, f') = lc(f) ∏_{1 ≤ i ≤ deg f} gᵢ`, `lc(f)` times the radical of `f`. For `f = 0` both
sides are `0`. The hypothesis cannot be dropped: over `𝔽_ℓ`, `f = Xˡ` gives `f / gcd(f, f') = 1`,
while `∏ gᵢ = X`. -/
theorem div_gcd_derivative_eq {f : F[X]} (hchar : ringChar F = 0 ∨ f.natDegree < ringChar F) :
    f / gcd f (derivative f) =
      C f.leadingCoeff * ∏ i ∈ Finset.Icc 1 f.natDegree, squarefreeFactor f i := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  have hfac : gcd f (derivative f) *
      (C f.leadingCoeff * ∏ i ∈ Finset.Icc 1 f.natDegree, squarefreeFactor f i) = f := by
    rw [gcd_derivative_eq_prod_squarefreeFactor_pow hf hchar, prod_squarefreeFactor_eq_radical,
      mul_left_comm, ← mul_assoc, C_leadingCoeff_mul_prod_squarefreeFactor_pow_sub_one,
      EuclideanDomain.divRadical_mul_radical]
  -- Rewrite only the numerator `f`, not the `f` inside the gcd.
  nth_rewrite 1 [← hfac]
  exact mul_div_cancel_left₀ _ (gcd_ne_zero_of_left hf)

end Polynomial
