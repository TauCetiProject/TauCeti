/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticStatistics.LocalDiscriminant.Monic
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.FieldTheory.Perfect
import TauCeti.Algebra.Polynomial.Map.ZMod
import TauCeti.Algebra.Squarefree
import TauCeti.NumberTheory.ArithmeticStatistics.LocalDiscriminant.PMaximal
import TauCeti.RingTheory.Polynomial.Monic.Count
import TauCeti.RingTheory.Polynomial.Monic.Squarefree
import TauCeti.RingTheory.Polynomial.Resultant.DoubleRoot

/-!
# The proportion of monic polynomials with discriminant of valuation one

For an odd prime `p` and `n ≥ 3`, the proportion `ν₁(n, p)` of monic polynomials of degree `n`
over `ℤ_p` whose discriminant has `p`-adic valuation exactly one is

`ν₁(n, p) = (1 - 1/p) ^ 2 (1 - (-p) ^ (2 - n)) / (p + 1)`.

Together with `ν₀(n, p) = 1 - 1/p` this is the local factor `λ_n(p) = ν₀(n, p) + ν₁(n, p)` of the
density of monic integer polynomials of degree `n` whose discriminant is not divisible by `p ^ 2`.
The exponent `2 - n` is essential: in degree four at `p = 3` it gives `ν₁ = 8/81`.

The count runs over the residues modulo `p ^ 2`, written as pairs `(a, b)` of residue tuples
modulo `p` through `f = F_a + p B_b`. The discriminant of `f` has valuation one only if the
reduction of `F_a` modulo `p` is `(X - r) ^ 2 g` with `g` squarefree and `g(r) ≠ 0`
(`Polynomial.Monic.exists_map_eq_X_sub_C_sq_mul_of_dvd_discr`), and for such `a` exactly when
`p ^ 2` does not divide `f(r) = F_a(r) + p B_b(r)`
(`Polynomial.dvd_discr_and_not_sq_dvd_discr_iff_of_dvd_sub_X_sub_C_sq_mul`). The value at `r` of
the reduction of `B_b` is equidistributed, so `p ^ n - p ^ (n - 1)` of the `p ^ n` tuples `b`
qualify (`TauCeti.Polynomial.ncard_monic_eval_ne`). The residue polynomials `(X - r) ^ 2 g` number
`p s'_(n-2)` (`Polynomial.ncard_X_sub_C_sq_mul_monicSquarefree`), where `s'_m` counts the monic
squarefree polynomials of degree `m` over `𝔽_p` with nonzero constant term, and
`(p + 1) s'_m = (p - 1) (p ^ m - (-1) ^ m)` for `m ≥ 1`
(`Polynomial.natCast_card_add_one_mul_ncard_monicSquarefree_eval_zero_ne_zero`).

## Main results

* `TauCeti.monicProportion_one_eq_of_three_le`: for an odd prime `p` and `n ≥ 3`,
  `ν₁(n, p) = (1 - 1/p) ^ 2 (1 - (-p) ^ (2 - n)) / (p + 1)`.
* `TauCeti.monicProportion_one`: for a prime `p` and `n ≥ 2`, `ν₁(n, p)` is `0` at `p = 2`,
  `p⁻¹ (1 - p⁻¹)` for `n = 2`, and the formula above otherwise.

## References

* A. Ash, J. Brakenhoff and T. Zarrabi, *Equality of polynomial and field discriminants*,
  Experiment. Math. 16 (2007), §6 (Propositions 6.4 and 6.7 and Theorem 6.8).
* M. Bhargava, A. Shankar and X. Wang, *Squarefree values of polynomial discriminants I*,
  Invent. Math. 228 (2022), §1.
-/

public section

open Polynomial

namespace TauCeti

section Count

variable {p : ℕ} [Fact p.Prime]

/-- The monic integral polynomial `F_a + p B_b` of degree `n` attached to the residue tuples `a`
and `b` modulo `p`: its lower coefficients are `(a i).val + p (b i).val`. -/
private noncomputable abbrev liftPair (p : ℕ) {n : ℕ} (a b : Fin n → ZMod p) : ℤ[X] :=
  Polynomial.monicOfCoeff (fun i ↦ ((a i).val : ℤ)) +
    C (p : ℤ) * ((degreeLTEquiv ℤ n).symm fun i ↦ ((b i).val : ℤ) : ℤ[X])

omit [Fact p.Prime] in
private theorem monic_liftPair {n : ℕ} (a b : Fin n → ZMod p) : (liftPair p a b).Monic := by
  refine (Polynomial.monic_monicOfCoeff _).add_of_left ?_
  rw [degree_eq_natDegree (Polynomial.monic_monicOfCoeff _).ne_zero,
    Polynomial.natDegree_monicOfCoeff]
  rw [← smul_eq_C_mul]
  exact (degree_smul_le _ _).trans_lt (mem_degreeLT.mp (Submodule.coe_mem _))

private theorem map_liftPair {n : ℕ} (a b : Fin n → ZMod p) :
    (liftPair p a b).map (Int.castRingHom (ZMod p)) = Polynomial.monicOfCoeff a := by
  simp [liftPair, Polynomial.map_monicOfCoeff]

/-- **The lifts of a residue polynomial on the stratum.** If the monic polynomial with lower
coefficients `a` over `𝔽_p`, `p` odd, is `(X - r) ^ 2 g` with `g` squarefree and `g(r) ≠ 0`, then
exactly `p ^ n - p ^ (n - 1)` of the `p ^ n` tuples `b` make the discriminant of `F_a + p B_b`
of valuation one. -/
private theorem natCard_liftPair_of_eq (hp2 : p ≠ 2) {n : ℕ} (hn : 1 ≤ n) (a : Fin n → ZMod p)
    {r : ZMod p} {g : (ZMod p)[X]} (hg : g.Monic) (hgs : Squarefree g) (hgr : g.eval r ≠ 0)
    (ha : Polynomial.monicOfCoeff a = (X - C r) ^ 2 * g) :
    Nat.card {b : Fin n → ZMod p //
        (p : ℤ) ∣ (liftPair p a b).discr ∧ ¬ (p : ℤ) ^ 2 ∣ (liftPair p a b).discr} =
      p ^ n - p ^ (n - 1) := by
  have hp : p.Prime := Fact.out
  set φ := Int.castRingHom (ZMod p)
  set F₀ : ℤ[X] := Polynomial.monicOfCoeff fun i ↦ ((a i).val : ℤ)
  -- Lift `g` and `r`, so that `F₀ ≡ (X - ρ) ^ 2 G (mod p)`.
  obtain ⟨G, hGφ, -, hG⟩ := lifts_and_natDegree_eq_and_monic
    ((mem_lifts _).mpr (map_surjective φ ZMod.intCast_surjective g)) hg
  set ρ : ℤ := (r.val : ℤ)
  have hρ : φ ρ = r := by simp [φ, ρ]
  have hF₀ : F₀.map φ = Polynomial.monicOfCoeff a := by
    simp [F₀, φ, Polynomial.map_monicOfCoeff]
  have hFG : C (p : ℤ) ∣ F₀ - (X - C ρ) ^ 2 * G := by
    obtain ⟨D, hD⟩ := exists_C_mul_eq_sub_of_map_zmod_eq (G := F₀) (G' := (X - C ρ) ^ 2 * G) <| by
      rw [hF₀, ha, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, map_X, map_C, hρ,
        hGφ]
    exact ⟨D, hD.symm⟩
  have hGr : ¬ (p : ℤ) ∣ G.eval ρ := by
    rwa [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← eq_intCast φ, ← eval_map_apply, hGφ, hρ]
  have hGd : ¬ (p : ℤ) ∣ G.discr := by
    rw [← hG.separable_map_zmod_iff_not_dvd_discr, hGφ, PerfectField.separable_iff_squarefree]
    exact hgs
  obtain ⟨u, hu⟩ : (p : ℤ) ∣ F₀.eval ρ := by simpa using eval_dvd (x := ρ) hFG
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  -- On this stratum the condition is `p ^ 2 ∤ f(ρ) = p (u + B_b(ρ))`, a condition modulo `p`.
  have hiff (b : Fin n → ZMod p) :
      ((p : ℤ) ∣ (liftPair p a b).discr ∧ ¬ (p : ℤ) ^ 2 ∣ (liftPair p a b).discr) ↔
        (Polynomial.monicOfCoeff b).eval r ≠ r ^ n - u := by
    set B : ℤ[X] := ((degreeLTEquiv ℤ n).symm fun i ↦ ((b i).val : ℤ) : ℤ[X])
    have hL : liftPair p a b = F₀ + C (p : ℤ) * B := rfl
    have hfG : C (p : ℤ) ∣ liftPair p a b - (X - C ρ) ^ 2 * G := by
      rw [hL, add_sub_right_comm]
      exact dvd_add hFG (dvd_mul_right _ _)
    have hval : (liftPair p a b).eval ρ = p * (u + B.eval ρ) := by
      rw [hL, eval_add, eval_mul, eval_C, hu]
      ring
    have hB : ((u + B.eval ρ : ℤ) : ZMod p) = (Polynomial.monicOfCoeff b).eval r - (r ^ n - u) := by
      rw [Polynomial.monicOfCoeff_eq_X_pow_add, eval_add, eval_X_pow,
        ← map_degreeLTEquiv_symm_zmod_val, ← hρ, eval_map_apply]
      simp only [φ, eq_intCast, B, Int.cast_add]
      ring
    rw [Polynomial.dvd_discr_and_not_sq_dvd_discr_iff_of_dvd_sub_X_sub_C_sq_mul hp hp2
      (monic_liftPair a b) hG hfG hGr hGd, hval, sq, mul_dvd_mul_iff_left hp0,
      ← ZMod.intCast_zmod_eq_zero_iff_dvd, hB, sub_eq_zero]
  rw [Nat.card_congr (Equiv.subtypeEquivRight hiff),
    ← Polynomial.ncard_setOf_monic_natDegree_eq_and fun g ↦ g.eval r ≠ r ^ n - u,
    Polynomial.ncard_monic_eval_ne hn, ZMod.card]

/-- Off the stratum no lift has discriminant of valuation one. -/
private theorem natCard_liftPair_eq_zero {n : ℕ} (a : Fin n → ZMod p)
    (ha : ¬ ∃ (r : ZMod p) (g : (ZMod p)[X]), g.Monic ∧ Squarefree g ∧ g.eval r ≠ 0 ∧
      Polynomial.monicOfCoeff a = (X - C r) ^ 2 * g) :
    Nat.card {b : Fin n → ZMod p //
        (p : ℤ) ∣ (liftPair p a b).discr ∧ ¬ (p : ℤ) ^ 2 ∣ (liftPair p a b).discr} = 0 := by
  refine Nat.card_eq_zero.mpr (.inl ⟨fun ⟨b, hb⟩ ↦ ha ?_⟩)
  obtain ⟨r, g, hg, hgs, hgr, hmap⟩ :=
    (monic_liftPair a b).exists_map_eq_X_sub_C_sq_mul_of_dvd_discr hb.1 hb.2
  exact ⟨r, g, hg, hgs, hgr, by rw [← map_liftPair a b, hmap]⟩

/-- **The count of residue tuples modulo `p ^ 2` with discriminant of valuation one.** For an odd
prime `p` and `n ≥ 1` it is the number of residue polynomials `(X - r) ^ 2 g` of degree `n` with
`g` squarefree and `g(r) ≠ 0`, times `p ^ n - p ^ (n - 1)`. -/
private theorem natCard_valuation_one (hp2 : p ≠ 2) {n : ℕ} (hn : 1 ≤ n) :
    Nat.card {c : Fin n → ZMod (p ^ 2) //
        (p : ℤ) ∣ (Polynomial.monicOfCoeff fun i ↦ ((c i).val : ℤ)).discr ∧
          ¬ (p : ℤ) ^ 2 ∣ (Polynomial.monicOfCoeff fun i ↦ ((c i).val : ℤ)).discr} =
      {F : (ZMod p)[X] | F.Monic ∧ F.natDegree = n ∧ ∃ (r : ZMod p) (g : (ZMod p)[X]),
        g.Monic ∧ Squarefree g ∧ g.eval r ≠ 0 ∧ F = (X - C r) ^ 2 * g}.ncard *
        (p ^ n - p ^ (n - 1)) := by
  classical
  set V : ℤ[X] → Prop := fun f ↦ (p : ℤ) ∣ f.discr ∧ ¬ (p : ℤ) ^ 2 ∣ f.discr
  set S : (ZMod p)[X] → Prop := fun F ↦ ∃ (r : ZMod p) (g : (ZMod p)[X]),
    g.Monic ∧ Squarefree g ∧ g.eval r ≠ 0 ∧ F = (X - C r) ^ 2 * g
  -- The residues modulo `p ^ 2` are the pairs of residues modulo `p`.
  have hpair (ab : (Fin n → ZMod p) × (Fin n → ZMod p)) :
      Polynomial.monicOfCoeff (fun i ↦ ((zmodSqPairEquiv p n ab i).val : ℤ)) =
        liftPair p ab.1 ab.2 :=
    monicOfCoeff_val_zmodSqPairEquiv ab
  calc Nat.card {c : Fin n → ZMod (p ^ 2) // V (Polynomial.monicOfCoeff fun i ↦ ((c i).val : ℤ))}
      = Nat.card {ab : (Fin n → ZMod p) × (Fin n → ZMod p) // V (liftPair p ab.1 ab.2)} :=
        Nat.card_congr (Equiv.subtypeEquiv (zmodSqPairEquiv p n) fun ab ↦ by rw [hpair]).symm
    _ = ∑ a, Nat.card {b // V (liftPair p a b)} := by
        rw [Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype fun a b ↦ V (liftPair p a b)),
          Nat.card_sigma]
    _ = ∑ a : Fin n → ZMod p, if S (Polynomial.monicOfCoeff a) then p ^ n - p ^ (n - 1) else 0 :=
        Finset.sum_congr rfl fun a _ ↦ by
          split_ifs with ha
          · obtain ⟨r, g, hg, hgs, hgr, hag⟩ := ha
            exact natCard_liftPair_of_eq hp2 hn a hg hgs hgr hag
          · exact natCard_liftPair_eq_zero a ha
    _ = _ := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
          Polynomial.ncard_setOf_monic_natDegree_eq_and S, Nat.card_eq_fintype_card,
          Fintype.card_subtype]

/-- The monic polynomials of degree `m + 2` on the single-double-root stratum are the products
`(X - r) ^ 2 g` with `g` monic squarefree of degree `m` and `g(r) ≠ 0`. -/
private theorem setOf_monic_natDegree_stratum_eq (m : ℕ) :
    {F : (ZMod p)[X] | F.Monic ∧ F.natDegree = m + 2 ∧ ∃ (r : ZMod p) (g : (ZMod p)[X]),
        g.Monic ∧ Squarefree g ∧ g.eval r ≠ 0 ∧ F = (X - C r) ^ 2 * g} =
      {F | ∃ (r : ZMod p) (g : (ZMod p)[X]), g ∈ monicSquarefreePolysOfDegree (ZMod p) m ∧
        g.eval r ≠ 0 ∧ F = (X - C r) ^ 2 * g} := by
  ext F
  simp only [Set.mem_ofPred_eq, mem_monicSquarefreePolysOfDegree_iff]
  constructor
  · rintro ⟨-, hd, r, g, hg, hs, hr, rfl⟩
    refine ⟨r, g, ⟨hg, hs, ?_⟩, hr, rfl⟩
    rw [((monic_X_sub_C r).pow 2).natDegree_mul hg, (monic_X_sub_C r).natDegree_pow,
      natDegree_X_sub_C] at hd
    omega
  · rintro ⟨r, g, ⟨hg, hs, hd⟩, hr, rfl⟩
    refine ⟨((monic_X_sub_C r).pow 2).mul hg, ?_, r, g, hg, hs, hr, rfl⟩
    rw [((monic_X_sub_C r).pow 2).natDegree_mul hg, (monic_X_sub_C r).natDegree_pow,
      natDegree_X_sub_C, hd]
    ring

end Count

/-- **The valuation-one proportion.** For an odd prime `p` and `n ≥ 3`, a proportion
`ν₁(n, p) = (1 - 1/p) ^ 2 (1 - (-p) ^ (2 - n)) / (p + 1)` of the monic polynomials of degree `n`
over `ℤ_p` have discriminant of valuation exactly one. -/
theorem monicProportion_one_eq_of_three_le {n : ℕ} (hn : 3 ≤ n) {p : ℕ+} (hp : (p : ℕ).Prime)
    (hp2 : (p : ℕ) ≠ 2) :
    monicProportion n p 1 =
      (1 - 1 / (p : ℝ)) ^ 2 * (1 - (-(p : ℝ)) ^ (2 - (n : ℤ))) / ((p : ℝ) + 1) := by
  have := Fact.mk hp
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  -- The count is `p s'_(m+1) (p ^ (m+3) - p ^ (m+2))`, with `(p + 1) s'_(m+1)` known.
  have hcount := natCard_valuation_one (p := (p : ℕ)) hp2 (n := m + 1 + 2) (by omega)
  rw [setOf_monic_natDegree_stratum_eq, ncard_X_sub_C_sq_mul_monicSquarefree,
    Nat.card_zmod] at hcount
  have hs := natCast_card_add_one_mul_ncard_monicSquarefree_eval_zero_ne_zero (ZMod (p : ℕ)) m
  rw [Nat.card_zmod] at hs
  generalize {g ∈ monicSquarefreePolysOfDegree (ZMod (p : ℕ)) (m + 1) | g.eval 0 ≠ 0}.ncard = s
    at hcount hs
  have hsR : ((p : ℝ) + 1) * s = ((p : ℝ) - 1) * ((p : ℝ) ^ (m + 1) - (-1) ^ (m + 1)) := by
    exact_mod_cast congrArg (Int.cast : ℤ → ℝ) hs
  have hle : (p : ℕ) ^ (m + 1 + 2 - 1) ≤ (p : ℕ) ^ (m + 1 + 2) :=
    Nat.pow_le_pow_right p.pos (by omega)
  -- Express `(-p) ^ (2 - n) = (-1) ^ (m + 1) * (p ^ (m + 1))⁻¹`, linear in the sign.
  have hzpow : (-(p : ℝ)) ^ (2 - ((m + 1 + 2 : ℕ) : ℤ)) =
      (-1) ^ (m + 1) * ((p : ℝ) ^ (m + 1))⁻¹ := by
    rw [show (2 : ℤ) - ((m + 1 + 2 : ℕ) : ℤ) = -((m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg,
      zpow_natCast, neg_pow, mul_inv, ← inv_pow (-1 : ℝ), inv_neg, inv_one]
  rw [show m + 3 = m + 1 + 2 by ring, monicProportion_def, show (1 : ℕ) + 1 = 2 from rfl, pow_one,
    hcount, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hle, Nat.cast_pow, Nat.cast_pow, hzpow,
    show m + 1 + 2 - 1 = m + 2 by omega]
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
  rw [show (s : ℝ) = ((p : ℝ) - 1) * ((p : ℝ) ^ (m + 1) - (-1) ^ (m + 1)) / ((p : ℝ) + 1) by
    rw [eq_div_iff hp1, mul_comm, hsR]]
  field_simp
  ring

/-- **The valuation-one proportions.** For a prime `p` and `n ≥ 2`, the proportion `ν₁(n, p)` of
monic polynomials of degree `n` over `ℤ_p` with discriminant of valuation exactly one is `0` at
`p = 2`, `p⁻¹ (1 - p⁻¹)` in degree two, and `(1 - 1/p) ^ 2 (1 - (-p) ^ (2 - n)) / (p + 1)` for
odd `p` and `n ≥ 3`. -/
theorem monicProportion_one {n : ℕ} (hn : 2 ≤ n) {p : ℕ+} (hp : (p : ℕ).Prime) :
    monicProportion n p 1 =
      if (p : ℕ) = 2 then 0 else if n = 2 then 1 / (p : ℝ) * (1 - 1 / (p : ℝ)) else
        (1 - 1 / (p : ℝ)) ^ 2 * (1 - (-(p : ℝ)) ^ (2 - (n : ℤ))) / ((p : ℝ) + 1) := by
  split_ifs with h2 hn2
  · exact monicProportion_one_eq_zero_of_eq_two h2 n
  · subst hn2
    rw [monicProportion_quadratic_eq_one_sub_one_div_div_pow (hp.odd_of_ne_two h2) 1]
    ring
  · exact monicProportion_one_eq_of_three_le (by omega) hp h2

end TauCeti
