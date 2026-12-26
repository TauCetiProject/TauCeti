/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Newforms.Newform
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.RationalRoot
import TauCeti.FieldTheory.IsAlgClosed.Automorphism
import TauCeti.NumberTheory.ModularForms.Newforms.Eigensequence
import TauCeti.NumberTheory.ModularForms.Newforms.Galois.Conjugate
import TauCeti.NumberTheory.ModularForms.Newforms.NumberField
import TauCeti.NumberTheory.ModularForms.SturmBound
import TauCeti.NumberTheory.ModularForms.TrivialNebentypus

/-!
# Rationality of a newform from finitely many prime coefficients

Let `f` be a newform of level `N` and weight `k` with trivial nebentypus, and write `μ(N)` for the
index `[SL(2, ℤ) : Γ₀(N)]`. If the Fourier coefficient `a_q(f)` is an integer at every prime `q`
with `12 q ≤ k μ(N)`, then every Fourier coefficient of `f` is an integer. In weight two, the case
used by Kraus, the condition is `q ≤ μ(N) / 6`.

The proof compares `f` with its Galois conjugates. A trivial-nebentypus newform is a
`Γ₀(N)`-cusp form, so the Sturm bound on `Γ₀(N)` determines it by its coefficients `a_n`,
`n ≤ k μ(N) / 12` (`HeckeRing.GL2.Newform.eq_of_forall_prime_qExpansion_coeff_eq`). These are in
turn determined by the coefficients at the primes in that range: the coefficients of a newform
form a normalized Hecke eigensequence whose recurrence at a prime `ℓ` has the constant
`χ(ℓ) ℓ ^ (k - 1)`, the same for all newforms of trivial nebentypus `χ`
(`TauCeti.IsHeckeEigensequence.apply_eq_of_forall_prime_le`).
Conjugating `f` by an automorphism `σ` of `ℂ` gives a newform of the same level, weight and
trivial nebentypus (`HeckeRing.GL2.Newform.exists_χ_eq_and_qExpansion_eq_map`), whose
coefficients at the small primes are those of `f` because these are integers; so the conjugate is
`f`. Each coefficient of `f` is therefore fixed by every automorphism of `ℂ`, hence rational
(`TauCeti.IsAlgClosed.mem_range_algebraMap_iff_fixed`), and it is an algebraic integer, hence an
integer.

## Main results

* `HeckeRing.GL2.Newform.eq_of_forall_prime_qExpansion_coeff_eq`: two trivial-nebentypus
  newforms of the same level and weight whose coefficients agree at the primes `p` with
  `12 p ≤ k μ(N)` are equal.
* `HeckeRing.GL2.Newform.exists_qExpansion_coeff_eq_intCast_of_forall_algEquiv_apply_eq`: a
  Fourier coefficient of a newform fixed by every automorphism of `ℂ` is an integer.
* `HeckeRing.GL2.Newform.rationality_of_small_prime_coefficients`: a trivial-nebentypus newform
  whose coefficients at those primes are integers has integral Fourier coefficients.

## References

* A. Kraus, *Majorations effectives pour l'équation de Fermat généralisée*, Canad. J. Math. 49
  (1997), 1139–1161, §3.2, Lemma 1 and its proof, pp. 1144–1145.
* J. Sturm, *On the congruence of modular forms*, Number theory (New York, 1984–1985), Lecture
  Notes in Math. 1240, Springer, 1987, 275–280.
-/

public section

open UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti

namespace HeckeRing.GL2.Newform

variable {N : ℕ} [NeZero N] {k : ℤ}

/-- **Trivial-nebentypus newforms are determined by their prime coefficients up to the Sturm
bound.** Two newforms of level `N` and weight `k` with trivial nebentypus whose Fourier
coefficients agree at every prime `p` with `12 p ≤ k [SL(2, ℤ) : Γ₀(N)]` are equal. -/
theorem eq_of_forall_prime_qExpansion_coeff_eq {f g : Newform N k} (hf : f.χ = 1) (hg : g.χ = 1)
    (h : ∀ p : ℕ, p.Prime → 12 * (p : ℤ) ≤ k * (Gamma0 N).index →
      (qExpansion 1 f.toCuspForm).coeff p = (qExpansion 1 g.toCuspForm).coeff p) :
    f = g := by
  set B := (k * (Gamma0 N).index).toNat / 12
  -- the coefficients of `f` and `g` agree up to the Sturm bound `B`
  have hlift : f.dirichletLift = g.dirichletLift := by
    rw [dirichletLift_def, dirichletLift_def, hf, hg]
  have hg' := g.isHeckeEigensequence_qExpansion_coeff
  rw [← hlift] at hg'
  have hcoeff (n : ℕ) (hn0 : 0 < n) (hn : n ≤ B) :
      (qExpansion 1 f.toCuspForm).coeff n = (qExpansion 1 g.toCuspForm).coeff n :=
    f.isHeckeEigensequence_qExpansion_coeff.apply_eq_of_forall_prime_le hg'
      (fun p hp hpB ↦ h p hp (by omega)) hn0.ne' hn
  -- as `Γ₀(N)`-cusp forms, `f` and `g` are equal by the Sturm bound
  let F := cuspFormCharSpaceOneEquiv N k ⟨f.toCuspForm, hf ▸ f.mem_charSpace⟩
  let G := cuspFormCharSpaceOneEquiv N k ⟨g.toCuspForm, hg ▸ g.mem_charSpace⟩
  have hF : ⇑F = ⇑f.toCuspForm := coe_cuspFormCharSpaceOneEquiv_apply _
  have hG : ⇑G = ⇑g.toCuspForm := coe_cuspFormCharSpaceOneEquiv_apply _
  have hFG : F = G := CuspForm.eq_of_sturm_bound_SL2Z fun i hi0 hi ↦ by
    rw [strictWidthInfty_Gamma0, hF, hG]
    exact hcoeff i hi0 hi
  have hfg := congrArg DFunLike.coe hFG
  rw [hF, hG] at hfg
  exact Newform.ext (CuspForm.ext (congrFun hfg))

/-- **A Galois-invariant Fourier coefficient of a newform is an integer**: if the Fourier
coefficient `a_n(f)` of a newform `f` is fixed by every automorphism of `ℂ`, then it lies in `ℤ`. -/
theorem exists_qExpansion_coeff_eq_intCast_of_forall_algEquiv_apply_eq (f : Newform N k) (n : ℕ)
    (h : ∀ σ : ℂ ≃ₐ[ℚ] ℂ,
      σ ((qExpansion 1 f.toCuspForm).coeff n) = (qExpansion 1 f.toCuspForm).coeff n) :
    ∃ z : ℤ, (qExpansion 1 f.toCuspForm).coeff n = z := by
  -- `a_n(f)` is rational, and an algebraic integer, hence an integer
  obtain ⟨r, hr⟩ := (IsAlgClosed.mem_range_algebraMap_iff_fixed (K := ℚ) _).2 h
  have hint := f.isIntegral_qExpansion_coeff n
  rw [← hr, isIntegral_algebraMap_iff] at hint
  obtain ⟨z, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  exact ⟨z, by rw [← hr]; simp⟩

/-- **Rationality from finitely many prime coefficients** (Kraus, Lemma 1). Let `f` be a newform
of level `N` and weight `k` with trivial nebentypus. If its Fourier coefficient `a_q(f)` is an
integer at every prime `q` with `12 q ≤ k [SL(2, ℤ) : Γ₀(N)]`, then every Fourier coefficient of
`f` is an integer. In weight two the condition reads `q ≤ [SL(2, ℤ) : Γ₀(N)] / 6`. -/
theorem rationality_of_small_prime_coefficients (f : Newform N k) (hχ : f.χ = 1)
    (hsmall : ∀ q : ℕ, q.Prime → 12 * (q : ℤ) ≤ k * (Gamma0 N).index →
      ∃ z : ℤ, (qExpansion 1 f.toCuspForm).coeff q = z) (n : ℕ) :
    ∃ z : ℤ, (qExpansion 1 f.toCuspForm).coeff n = z := by
  -- every automorphism of `ℂ` fixes `a_n(f)`: the conjugate newform agrees with `f` at the small
  -- primes, where the coefficients are integers, so it is `f`
  have hfix (σ : ℂ ≃+* ℂ) :
      σ ((qExpansion 1 f.toCuspForm).coeff n) = (qExpansion 1 f.toCuspForm).coeff n := by
    obtain ⟨g, hgχ, hg⟩ := f.exists_χ_eq_and_qExpansion_eq_map σ
    have hg1 : g.χ = 1 := by rw [hgχ, hχ, MonoidHom.comp_one]
    have hgf : g = f := eq_of_forall_prime_qExpansion_coeff_eq hg1 hχ fun p hp hpB ↦ by
      obtain ⟨z, hz⟩ := hsmall p hp hpB
      rw [hg, PowerSeries.coeff_map, hz, map_intCast]
    simpa [hgf] using (congrArg (PowerSeries.coeff n) hg).symm
  exact f.exists_qExpansion_coeff_eq_intCast_of_forall_algEquiv_apply_eq n
    fun τ ↦ hfix τ.toRingEquiv

end HeckeRing.GL2.Newform
