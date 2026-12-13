/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticFunction.HeckeEigensequence
public import TauCeti.NumberTheory.ModularForms.Newforms.Coefficient
public import TauCeti.NumberTheory.ModularForms.Newforms.FullEigenform
public import TauCeti.NumberTheory.ModularForms.QExpansion.Realization

/-!
# Normalized Hecke eigensequences of cusp forms

For a cusp form `f ∈ S_k(N, χ)` put `e ℓ = χ ℓ · ℓ ^ (k - 1)`, with the nebentypus extended by
zero to the primes dividing the level. The `q`-expansion of `f` is a normalized Hecke
eigensequence for this `e` (`TauCeti.IsHeckeEigensequence`) exactly when `a₁(f) = 1` and `f`
underlies a full Hecke eigenform, eigen for `T_ℓ` at the good primes and for `U_ℓ` at the primes
dividing the level. This identifies the ring-valued predicate with the coefficient
characterization of `HeckeRing.GL2.Eigenform`.

The same holds for a sequence `b` in a semiring `R` whose image under an injective
`ι : R →+* ℂ` is the `q`-expansion of `f`, with a second Euler sequence in `R` mapping to
`χ ℓ · ℓ ^ (k - 1)` at the primes. Stated for a realization in the sense of
`TauCeti.IsCuspFormRealization`, the eigenform is then the unique cusp form realizing `b`.
Reduction of such a sequence modulo an ideal of `R` is then a normalized Hecke eigensequence over
the quotient (`TauCeti.IsHeckeEigensequence.map`): that is the form in which a residual
eigensystem is read off a characteristic-zero eigenform.

## Main results

* `HeckeRing.GL2.Eigenform.isHeckeEigensequence_qExpansion_coeff_iff`: the `q`-expansion of
  `f ∈ S_k(N, χ)` is a normalized Hecke eigensequence exactly when `a₁(f) = 1` and `f` underlies a
  full Hecke eigenform of nebentypus `χ`.
* `HeckeRing.GL2.Eigenform.isHeckeEigensequence_iff_of_qExpansion_coeff_eq`: the same for a
  sequence `b` in a semiring `R` with `ι ∘ b` the `q`-expansion of `f`, for an injective
  `ι : R →+* ℂ`.
* `HeckeRing.GL2.Eigenform.isHeckeEigensequence_iff_of_isCuspFormRealization`: a sequence
  realized through an injective `ι`, whose realizing cusp form has nebentypus `χ`, is a normalized
  Hecke eigensequence exactly when `b 1 = 1` and an `Eigenform` of nebentypus `χ` realizes it.

## References

* [F. Diamond and J. Shurman, *A first course in modular forms*][diamondshurman2005], §5.8,
  Proposition 5.8.5.
* P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. ÉNS (4) 7 (1974), §1.6.
-/

public section

open Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup TauCeti

open scoped MatrixGroups

namespace HeckeRing.GL2.Eigenform

variable {N : ℕ} [NeZero N] {k : ℤ}

/-- **The `q`-expansion of a normalized full Hecke eigenform is a normalized Hecke
eigensequence, and conversely.** For `f ∈ S_k(N, χ)` and `e ℓ = χ ℓ · ℓ ^ (k - 1)`, with the
nebentypus extended by zero, the coefficients of `f` form a normalized Hecke eigensequence exactly
when `a₁(f) = 1` and `f` underlies an `Eigenform` of nebentypus `χ`. -/
theorem isHeckeEigensequence_qExpansion_coeff_iff
    {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k} {χ : (ZMod N)ˣ →* ℂˣ}
    (hχ : f ∈ cuspFormCharSpace k χ) :
    IsHeckeEigensequence
        (fun ℓ ↦ (MulChar.ofUnitHom χ : DirichletCharacter ℂ N) ℓ * (ℓ : ℂ) ^ (k - 1))
        (fun n ↦ (qExpansion 1 f).coeff n) ↔
      (∃ F : Eigenform N k, F.toCuspForm = f ∧ F.χ = χ) ∧ (qExpansion 1 f).coeff 1 = 1 := by
  rw [exists_toCuspForm_eq_and_χ_eq_iff_ne_zero_and_forall_prime_qExpansion_coeff_prime_mul hχ]
  constructor
  · intro h
    refine ⟨⟨?_, fun ℓ hℓ ↦ ⟨(qExpansion 1 f).coeff ℓ, h.apply_prime_mul hℓ⟩⟩, h.apply_one⟩
    rintro rfl
    simpa [qExpansion_zero] using h.apply_one
  · rintro ⟨⟨-, hrec⟩, h1⟩
    refine ⟨h1, fun ℓ hℓ n ↦ ?_⟩
    obtain ⟨c, hc⟩ := hrec ℓ hℓ
    -- At the index `1` the recurrence identifies the scalar `c` with `a_ℓ(f)`.
    have hcℓ : c = (qExpansion 1 f).coeff ℓ := by
      simpa [h1, Nat.Prime.ne_one hℓ] using (hc 1).symm
    rw [hc n, hcℓ, mul_ite, mul_zero, mul_assoc]
    abel

/-- **Ring-valued eigensequences realizing a cusp form.** Let `ι : R →+* ℂ` be injective, let
`b : ℕ → R` satisfy `ι (b n) = aₙ(f)` for every `n`, for some `f ∈ S_k(N, χ)`, and let
`e : ℕ → R` map to `χ ℓ · ℓ ^ (k - 1)` at every prime `ℓ`, with the nebentypus extended by zero.
Then `(e, b)` is a normalized Hecke eigensequence exactly when `b 1 = 1` and `f` underlies an
`Eigenform` of nebentypus `χ`. -/
theorem isHeckeEigensequence_iff_of_qExpansion_coeff_eq {R : Type*} [Semiring R]
    {ι : R →+* ℂ} (hι : Function.Injective ι) {e b : ℕ → R}
    {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k} {χ : (ZMod N)ˣ →* ℂˣ}
    (hχ : f ∈ cuspFormCharSpace k χ)
    (he : ∀ ℓ : ℕ, ℓ.Prime →
      ι (e ℓ) = (MulChar.ofUnitHom χ : DirichletCharacter ℂ N) ℓ * (ℓ : ℂ) ^ (k - 1))
    (hb : ∀ n : ℕ, (qExpansion 1 f).coeff n = ι (b n)) :
    IsHeckeEigensequence e b ↔ (∃ F : Eigenform N k, F.toCuspForm = f ∧ F.χ = χ) ∧ b 1 = 1 := by
  have hιb : ι ∘ b = fun n ↦ (qExpansion 1 f).coeff n := funext fun n ↦ (hb n).symm
  rw [← isHeckeEigensequence_map_iff hι, isHeckeEigensequence_congr_left (e := ι ∘ e)
    (e' := fun ℓ ↦ (MulChar.ofUnitHom χ : DirichletCharacter ℂ N) ℓ * (ℓ : ℂ) ^ (k - 1))
    (a := ι ∘ b) he,
    hιb, isHeckeEigensequence_qExpansion_coeff_iff hχ, hb 1, map_eq_one_iff ι hι]

/-- **Ring-valued eigensequences, for a realization.** Let `ι : R →+* ℂ` be injective, let
`b : ℕ → R` be realized through `ι` by a cusp form on `Γ₁(N)` of weight `k` lying in
`S_k(N, χ)`, and let `e : ℕ → R` map to `χ ℓ · ℓ ^ (k - 1)` at every prime `ℓ`, with the
nebentypus extended by zero. Then `(e, b)` is a normalized Hecke eigensequence exactly when
`b 1 = 1` and `b` is realized through `ι` by an `Eigenform` of nebentypus `χ`. -/
theorem isHeckeEigensequence_iff_of_isCuspFormRealization {R : Type*} [Semiring R]
    {ι : R →+* ℂ} (hι : Function.Injective ι) {e b : ℕ → R} {χ : (ZMod N)ˣ →* ℂˣ}
    (hb : IsCuspFormRealization N k ι b)
    (hχ : ∀ f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k,
      (∀ n : ℕ, (qExpansion 1 f).coeff n = ι (b n)) → f ∈ cuspFormCharSpace k χ)
    (he : ∀ ℓ : ℕ, ℓ.Prime →
      ι (e ℓ) = (MulChar.ofUnitHom χ : DirichletCharacter ℂ N) ℓ * (ℓ : ℂ) ^ (k - 1)) :
    IsHeckeEigensequence e b ↔
      (∃ F : Eigenform N k,
        (∀ n : ℕ, (qExpansion 1 F.toCuspForm).coeff n = ι (b n)) ∧ F.χ = χ) ∧ b 1 = 1 := by
  obtain ⟨f, hf, huniq⟩ := hb.existsUnique
  rw [isHeckeEigensequence_iff_of_qExpansion_coeff_eq hι (hχ f hf) he hf]
  refine and_congr_left' (exists_congr fun F ↦ and_congr_left' ⟨?_, huniq _⟩)
  rintro rfl
  exact hf

end HeckeRing.GL2.Eigenform

namespace HeckeRing.GL2.Newform

variable {N : ℕ} [NeZero N] {k : ℤ}

/-- **The `q`-expansion of a newform is a normalized Hecke eigensequence** for
`e ℓ = χ ℓ · ℓ ^ (k - 1)`, with the nebentypus `χ` extended by zero to the primes dividing the
level: a newform is a normalized full Hecke eigenform. -/
theorem isHeckeEigensequence_qExpansion_coeff (f : Newform N k) :
    IsHeckeEigensequence (fun ℓ ↦ f.dirichletLift ℓ * (ℓ : ℂ) ^ (k - 1))
      (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) := by
  rw [dirichletLift_def]
  exact (Eigenform.isHeckeEigensequence_qExpansion_coeff_iff f.mem_charSpace).2
    ⟨⟨f.toEigenform, f.toEigenform_toCuspForm, f.toEigenform_χ⟩, f.isNorm⟩

end HeckeRing.GL2.Newform
