/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OrthogonalPolynomials.UnitCircle.Support
import TauCeti.Algebra.Polynomial.FieldDivision
import TauCeti.Analysis.Bochner.Herglotz
import TauCeti.Analysis.Complex.Circle.Basic
import TauCeti.Analysis.Complex.Polynomial.Circle
import TauCeti.MeasureTheory.Measure.Real

/-!
# The Verblunsky coefficients determine the measure

Two finite measures on the unit circle with the same total mass and the same Verblunsky
coefficients are equal. This is the uniqueness part of Verblunsky's theorem. It is usually stated
for nontrivial probability measures; here the measures may also be carried by finitely many points.

The proof shows that the total mass and the coefficients `α₀, ..., αₙ₋₁` determine the moments up
to order `n`. If the inner product of `L²(μ)` is definite on the polynomials of degree at most
`n`, then Szegő's recursion determines `Φₙ₊₁`, and `∫ Φₙ₊₁ dμ = 0` gives the moment of order
`n + 1`. Otherwise a nonzero polynomial `p` of degree `d ≤ n` vanishes almost everywhere, and
`∫ zⁿ⁺¹⁻ᵈ p dμ = 0` gives it.

The moments of a finite measure up to order `n` are also determined by the inner products of one
polynomial `P` of degree `n` with the polynomials of degree at most `n`, if `P` is coprime to its
reversed polynomial `P*`; this holds if all zeros of `P` lie in the open unit disc. Bézout's
identity then writes every polynomial of degree at most `2 n` as `a P* - P b` with `a` and `b` of
degree at most `n`.

## Main statements

* `TauCeti.circleMoment_eq_of_verblunsky_eq`: if two measures have the same total mass (as a real
  number) and the same Verblunsky coefficients `α₀, ..., αₙ₋₁`, then their moments of order `n`
  agree.
* `TauCeti.eq_of_forall_norm_lt_one_imp_verblunsky_eq`: a finite measure is determined by its total
  mass and its Verblunsky coefficients up to the first one outside the open unit disc.
* `TauCeti.eq_of_verblunsky_eq`: a finite measure is determined by its total mass and its
  Verblunsky coefficients.
* `TauCeti.circleMoment_eq_of_forall_polyInner_eq`: if `P` is a polynomial of degree `n` that is
  coprime to its reversed polynomial, then the inner products `⟨q, P⟩` for `q` of degree at most
  `n` determine the moments of order `|k| ≤ n` of a finite measure.

## References

* B. Simon, *OPUC on one foot*, Bull. Amer. Math. Soc. 42 (2005), §2 of the preprint
  arXiv:math/0502485v1: uniqueness is proved on p. 6, just before Theorem 2.3, which is the
  existence part of Verblunsky's theorem.
* L. Golinskii, *Orthogonal polynomials on the unit circle*, Chapter 9 of M. E. H. Ismail (ed.),
  with assistance by W. Van Assche, *Encyclopedia of Special Functions: The Askey-Bateman Project*,
  Vol. 1, Cambridge University Press, 2020, pp. 199-241; Theorem 9.2.1, p. 203.
-/

public section

open MeasureTheory Polynomial ComplexConjugate

namespace TauCeti

variable {μ ν : Measure Circle}

/-- A polynomial with integral `0` gives its moment of highest order in terms of its lower
coefficients. -/
private theorem leadingCoeff_mul_circleMoment_natDegree [IsFiniteMeasure μ] {Q : ℂ[X]}
    (hQ : polyInner μ 1 Q = 0) :
    Q.leadingCoeff * μ.circleMoment Q.natDegree = -polyInner μ 1 Q.eraseLead := by
  have h : polyInner μ 1 (X ^ Q.natDegree) = μ.circleMoment Q.natDegree := by
    simpa using polyInner_X_pow_X_pow μ 0 Q.natDegree
  rw [← h, ← polyInner_C_mul_right, eq_neg_iff_add_eq_zero, add_comm, ← polyInner_add_right,
    eraseLead_add_C_mul_X_pow, hQ]

/-- If the moments of `μ` and `ν` agree up to order `n` and the Verblunsky coefficients `αₙ` agree,
then the moments of order `n + 1` agree. The coefficients need only agree when `α₀, ..., αₙ₋₁` lie
in the open unit disc. -/
private theorem circleMoment_succ_eq_of_verblunsky_eq {n : ℕ}
    (h : ∀ k ≤ n, μ.circleMoment k = ν.circleMoment k)
    (hα : (∀ j < n, ‖verblunsky μ j‖ < 1) → verblunsky μ n = verblunsky ν n) :
    μ.circleMoment ↑(n + 1) = ν.circleMoment ↑(n + 1) := by
  have hmass : μ.real Set.univ = ν.real Set.univ := by simpa using h 0 n.zero_le
  by_cases h0 : μ.real Set.univ = 0
  · rw [Measure.circleMoment_eq_zero_of_measureReal_univ_eq_zero h0,
      Measure.circleMoment_eq_zero_of_measureReal_univ_eq_zero (hmass ▸ h0)]
  have := isFiniteMeasure_of_measureReal_univ_ne_zero h0
  have := isFiniteMeasure_of_measureReal_univ_ne_zero (hmass ▸ h0)
  -- It suffices to find a polynomial of degree `n + 1` with integral `0` for both measures.
  suffices ∃ Q : ℂ[X], Q.natDegree = n + 1 ∧ polyInner μ 1 Q = 0 ∧ polyInner ν 1 Q = 0 by
    obtain ⟨Q, hdeg, hμ, hν⟩ := this
    have hQ : Q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 fun h ↦ by simp [h] at hdeg
    refine mul_left_cancel₀ hQ ?_
    rw [← hdeg, leadingCoeff_mul_circleMoment_natDegree hμ,
      leadingCoeff_mul_circleMoment_natDegree hν, polyInner_eq_of_circleMoment_eq h (by simp)
      (Q.eraseLead_natDegree_le.trans (by rw [hdeg, Nat.add_sub_cancel]))]
  have : NeZero μ := ⟨fun h ↦ h0 (by simp [h])⟩
  by_cases hdef : ∀ p : ℂ[X], p.degree < (n + 1 : ℕ) → polyInner μ p p = 0 → p = 0
  · -- Szegő's recursion gives the same `Φₙ₊₁` for both measures.
    have hdegree {p : ℂ[X]} (hp : p.degree < n) : p.degree < (n + 1 : ℕ) :=
      hp.trans (by exact_mod_cast n.lt_succ_self)
    have hdef' : ∀ p : ℂ[X], p.degree < n → polyInner ν p p = 0 → p = 0 := fun p hp hp0 ↦
      have hp' := natDegree_le_of_degree_le hp.le
      hdef p (hdegree hp) ((polyInner_eq_of_circleMoment_eq h hp' hp').trans hp0)
    have hΦ : monicOP μ (n + 1) = monicOP ν (n + 1) := by
      rw [monicOP_succ_of_forall_degree_lt fun p hp ↦ hdef p (hdegree hp),
        monicOP_succ_of_forall_degree_lt hdef', monicOP_eq_of_circleMoment_eq h,
        hα (forall_degree_lt_succ_iff_forall_norm_verblunsky_lt_one.1 hdef)]
    have horth (ρ : Measure Circle) : polyInner ρ 1 (monicOP ρ (n + 1)) = 0 := by
      simpa using polyInner_monicOP_monicOP_eq_zero (μ := ρ) n.succ_pos
    exact ⟨_, natDegree_monicOP μ _, horth μ, hΦ ▸ horth ν⟩
  · -- A nonzero polynomial `p` of degree at most `n` vanishes almost everywhere.
    push Not at hdef
    obtain ⟨p, hp, hp0, hpne⟩ := hdef
    have hpn : p.natDegree ≤ n := Nat.lt_succ_iff.1 ((natDegree_lt_iff_degree_lt hpne).2 hp)
    have horth {ρ : Measure Circle} [IsFiniteMeasure ρ] (hρ : polyInner ρ p p = 0) :
        polyInner ρ 1 (X ^ (n + 1 - p.natDegree) * p) = 0 := by
      rw [← polyInner_conj_symm, polyInner_eq_zero_of_polyInner_self_eq_zero
        ((polyInner_X_pow_mul_X_pow_mul ρ _ p p).trans hρ), map_zero]
    exact ⟨X ^ (n + 1 - p.natDegree) * p, by rw [natDegree_X_pow_mul _ hpne]; omega, horth hp0,
      horth ((polyInner_eq_of_circleMoment_eq h hpn hpn).symm.trans hp0)⟩

/-- If two measures on the unit circle have the same total mass, as a real number, and the same
Verblunsky coefficients `α₀, ..., αₙ₋₁`, then their moments of order `n` agree. The moments of
order `-n` are the complex conjugates, so they agree as well. The coefficients after the first one
outside the open unit disc play no role: `αⱼ` need only agree when `α₀, ..., αⱼ₋₁` lie in it. -/
theorem circleMoment_eq_of_verblunsky_eq (hmass : μ.real Set.univ = ν.real Set.univ) {n : ℕ}
    (h : ∀ j < n, (∀ i < j, ‖verblunsky μ i‖ < 1) → verblunsky μ j = verblunsky ν j) :
    μ.circleMoment n = ν.circleMoment n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · simp [hmass]
    · exact circleMoment_succ_eq_of_verblunsky_eq
        (fun k hk ↦ ih k (Nat.lt_succ_of_le hk) fun j hj ↦ h j (by omega)) (h n n.lt_succ_self)

/-- A finite measure on the unit circle is determined by its total mass and its Verblunsky
coefficients up to the first one outside the open unit disc. For a measure carried by exactly
`N + 1` points these are `α₀, ..., α_N`. -/
theorem eq_of_forall_norm_lt_one_imp_verblunsky_eq [IsFiniteMeasure μ]
    (hmass : μ Set.univ = ν Set.univ)
    (h : ∀ n, (∀ j < n, ‖verblunsky μ j‖ < 1) → verblunsky μ n = verblunsky ν n) : μ = ν := by
  have : IsFiniteMeasure ν := ⟨hmass ▸ measure_lt_top μ Set.univ⟩
  refine Measure.ext_of_forall_integral_circle_pow_eq fun n ↦ ?_
  simpa [Measure.circleMoment_def] using circleMoment_eq_of_verblunsky_eq (n := n)
    (by rw [measureReal_def, measureReal_def, hmass]) fun j _ ↦ h j

/-- **Verblunsky's theorem, uniqueness.** Two finite measures on the unit circle with the same total
mass and the same Verblunsky coefficients are equal. In particular two probability measures with the
same Verblunsky coefficients are equal. The measures need not be nontrivial. -/
theorem eq_of_verblunsky_eq [IsFiniteMeasure μ] (hmass : μ Set.univ = ν Set.univ)
    (h : verblunsky μ = verblunsky ν) : μ = ν :=
  eq_of_forall_norm_lt_one_imp_verblunsky_eq hmass fun n _ ↦ congrFun h n

/-- Let `P` be a polynomial of degree `n` that is coprime to its reversed polynomial
`reversedPoly n P`, for instance one with all zeros in the open unit disc
(`TauCeti.isCoprime_reversedPoly_natDegree`). If two finite measures on the circle give the same
inner products `⟨q, P⟩` for all `q` of degree at most `n`, then their moments of order `|k| ≤ n`
agree. -/
theorem circleMoment_eq_of_forall_polyInner_eq {P : ℂ[X]} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hP : IsCoprime P (reversedPoly P.natDegree P))
    (h : ∀ q : ℂ[X], q.natDegree ≤ P.natDegree → polyInner μ q P = polyInner ν q P) {k : ℤ}
    (hk : |k| ≤ P.natDegree) : μ.circleMoment k = ν.circleMoment k := by
  set n := P.natDegree with hn
  set P' := reversedPoly n P
  have hP'n : P'.natDegree ≤ n := natDegree_reversedPoly_le le_rfl
  have hmax : max P.natDegree P'.natDegree = n := max_eq_left hP'n
  -- Write `zⁿ⁺ᵏ = a P* - P b` with `a` and `b` of degree at most `n`.
  have hkn : ((n + k).toNat : ℤ) = n + k := Int.toNat_of_nonneg (by linarith [neg_abs_le k])
  obtain ⟨a, b, ha, hb, hab⟩ := exists_mul_sub_mul_eq_of_isCoprime
    (N := X ^ (n + k).toNat) hP (by
      rw [natDegree_X_pow, hmax]
      zify
      rw [hkn]
      linarith [le_abs_self k])
  rw [hmax] at ha hb
  -- For each finite measure `∫ zᵏ` is determined by the inner products with `P`.
  have key (ρ : Measure Circle) [IsFiniteMeasure ρ] : ρ.circleMoment k =
      conj (polyInner ρ a P) - polyInner ρ (reversedPoly n b) P := by
    have h₁ : polyInner ρ (X ^ n) (a * P') = polyInner ρ P a := by
      simp only [polyInner_def, P', eval_mul, eval_pow, eval_X, eval_reversedPoly hn.ge]
      congr 1 with z
      rw [mul_left_comm (a.eval _), ← mul_assoc, ← Complex.normSq_eq_conj_mul_self]
      simp [mul_comm]
    have h₂ : polyInner ρ (X ^ n) (P * b) = polyInner ρ (reversedPoly n b) P := by
      simp only [polyInner_def, eval_mul, eval_pow, eval_X, eval_reversedPoly hb]
      congr 1 with z
      simp only [map_mul, Complex.conj_conj]
      ring
    rw [polyInner_conj_symm, ← h₁, ← h₂, ← polyInner_sub_right, hab, polyInner_X_pow_X_pow, hkn,
      add_sub_cancel_left]
  rw [key μ, key ν, h a ha, h _ (natDegree_reversedPoly_le hb)]

end TauCeti
