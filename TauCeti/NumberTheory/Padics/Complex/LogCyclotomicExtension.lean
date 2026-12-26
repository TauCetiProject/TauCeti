/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Complex.TateTwist
public import TauCeti.NumberTheory.Padics.UnitsDecomposition.UnitLog
public import TauCeti.RepresentationTheory.Continuous.BanachRep.CharacterExtension

import TauCeti.FieldTheory.Galois.Restriction
import TauCeti.NumberTheory.Padics.Exp.Disc
import TauCeti.NumberTheory.Padics.UnitsDecomposition.Logarithm

/-!
# The `log χ` extension of `ℚ_p` by `ℚ_p`

Let `K` be a field between `ℚ_p` and `PadicAlgCl p`, let `G_K = Gal(PadicAlgCl p / K)` and let
`χ : G_K → ℤ_pˣ` be the cyclotomic character. Composing with the `p`-adic logarithm of units
gives the continuous additive character `log χ : G_K → ℚ_p`. The associated extension
representation `E(log χ)` is `ℚ_p²` with `σ` acting by `[[1, log χ(σ)], [0, 1]]`, and it sits in
the conflation `0 → ℚ_p → E(log χ) → ℚ_p → 0` of Banach representations of `G_K` over `ℚ_p`
(`TauCeti.BanachRep.characterExtensionShortComplex_conflation`).

For `K` finite over `ℚ_p` this conflation does not split equivariantly, since `log χ` is not
trivial. More is true: `log χ` is not a coboundary in `ℂ_p`. If `σ(c) - c = log χ(σ)` for `σ` near
`1`, then for large `n` the exponential of `p ^ n c` converges to a nonzero element of `ℂ_p` that
`σ` multiplies by `χ(σ) ^ (p ^ n)`, against Tate's theorem on the twist `ℂ_p(-p ^ n)`.

## Main definitions

* `TauCeti.padicAlgClLogCyclotomicCharacter p K`: the continuous additive character
  `log χ : G_K → ℚ_p`.

## Main results

* `PadicComplex.not_eventually_smul_sub_eq_padicUnitLog`: `log χ` is not a coboundary in `ℂ_p`, even
  near `1`.
* `TauCeti.padicAlgClLogCyclotomicCharacter_ne_one`: `log χ` is not trivial on `G_K` for `K`
  finite over `ℚ_p`.
* `TauCeti.not_nonempty_splitting_characterExtensionShortComplex_padicAlgClLogCyclotomicCharacter`:
  the conflation `0 → ℚ_p → E(log χ) → ℚ_p → 0` does not split for `K` finite over `ℚ_p`.

## References

* J.-M. Fontaine, *Presque `C_p`-représentations*, Documenta Mathematica, Extra Volume Kato
  (2003), 285–385, §1.2.
* J. Tate, *p-divisible groups*, Proceedings of a Conference on Local Fields (Driebergen, 1966),
  Springer, 1967, §3.3, Theorem 2.
-/

public section

open CategoryTheory Filter TauCeti
open scoped Topology

/-- **`log χ` is not a coboundary in `ℂ_p`**, even near `1`: no `c ∈ ℂ_p` satisfies
`σ(c) - c = log χ(σ)` for every `σ` in some neighbourhood of `1` in `Gal(PadicAlgCl p / ℚ_p)`. -/
theorem PadicComplex.not_eventually_smul_sub_eq_padicUnitLog {p : ℕ} [Fact p.Prime] (c : ℂ_[p]) :
    ¬∀ᶠ σ in 𝓝 (1 : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p), σ • c - c =
      algebraMap ℚ_[p] ℂ_[p]
        (padicUnitLog p (cyclotomicCharacter (PadicAlgCl p) p σ.toRingEquiv)) := by
  intro h
  -- For large `n` the exponential `y = exp (p ^ n c)` converges, and it is a nonzero element with
  -- `σ(y) = χ(σ) ^ (p ^ n) y` for `σ` near `1`, against Tate's theorem.
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ‖(p ^ n) • c‖ < amiceRadius p 0 := by
    have ht : Tendsto (fun n : ℕ ↦ ‖(p : ℚ_[p]) ^ n • c‖) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one
        (Padic.norm_p_lt_one (p := p))).smul_const c).norm
    obtain ⟨n, hn⟩ := (ht.eventually_lt_const (amiceRadius_pos (p := p) 0)).exists
    exact ⟨n, by rwa [← Nat.cast_smul_eq_nsmul ℚ_[p], Nat.cast_pow]⟩
  have hy : NormedSpace.exp ((p ^ n) • c) ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_exp_of_norm_lt hn]
    exact one_ne_zero
  refine hy (PadicComplex.eq_zero_of_eventually_twist_mul_smul_eq (u := 0) (v := (p ^ n : ℕ))
    (by exact_mod_cast (pow_ne_zero n (Fact.out : p.Prime).ne_zero).symm) ?_)
  have hχ : ∀ᶠ σ in 𝓝 (1 : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p),
      cyclotomicCharacter (PadicAlgCl p) p σ.toRingEquiv ∈
        unitsPrincipal p (padicUnitsDepth p) := by
    have hcont := (padicAlgClContinuousCyclotomicCharacter p ℚ_[p]).continuous_toFun
    have ht := hcont.continuousAt.preimage_mem_nhds
      ((isOpen_unitsPrincipal p (padicUnitsDepth p)).mem_nhds
        ((map_one (padicAlgClContinuousCyclotomicCharacter p ℚ_[p])).symm ▸ one_mem _))
    filter_upwards [ht] with σ hσ
    rw [← padicAlgClContinuousCyclotomicCharacter_apply]
    exact hσ
  filter_upwards [h, hχ] with σ hσ hσχ
  set x := cyclotomicCharacter (PadicAlgCl p) p σ.toRingEquiv
  have hx := norm_coe_sub_one_lt_amiceRadius_zero_of_mem_unitsPrincipal hσχ
  rw [padicUnitLog_eq_log hσχ, sub_eq_iff_eq_add'] at hσ
  set l := NormedSpace.log ((x : ℤ_[p]) : ℚ_[p])
  have hl : ‖l‖ < amiceRadius p 0 := by rwa [norm_log_of_norm_sub_one_lt hx]
  have hl' : ‖algebraMap ℚ_[p] ℂ_[p] l‖ < amiceRadius p 0 := by rwa [norm_algebraMap']
  have hsmul : σ • NormedSpace.exp ((p ^ n) • c) = NormedSpace.exp (σ • ((p ^ n) • c)) :=
    map_exp_of_norm_lt (MulSemiringAction.toRingHom _ ℂ_[p] σ) (continuous_const_smul σ) hn
  have hpow : ‖(p ^ n) • algebraMap ℚ_[p] ℂ_[p] l‖ < amiceRadius p 0 := by
    rw [nsmul_eq_mul, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (IsUltrametricDist.norm_natCast_le_one ℂ_[p] _)).trans_lt hl'
  rw [PadicComplex.twist_zero, one_mul, hsmul, smul_comm σ, hσ, smul_add,
    exp_add_of_norm_lt hn hpow, exp_nsmul_of_norm_lt _ hl',
    ← map_exp_of_norm_lt _ (continuous_algebraMap ℚ_[p] ℂ_[p]) hl,
    exp_log_of_norm_sub_one_lt hx, PadicComplex.twist_def, zpow_natCast, mul_comm,
    Units.val_pow_eq_pow_val, PadicInt.coe_pow, map_pow]

namespace TauCeti

variable (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p))

/-- **The character `log χ`** of `G_K = Gal(PadicAlgCl p / K)`: the `p`-adic logarithm of the
cyclotomic character, as a continuous homomorphism to `Multiplicative ℚ_p`. -/
noncomputable def padicAlgClLogCyclotomicCharacter :
    (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) →ₜ* Multiplicative ℚ_[p] :=
  (padicUnitLogHom p).comp (padicAlgClContinuousCyclotomicCharacter p K)

/-- `log χ(σ)` is the unit logarithm of `χ(σ)`. -/
@[simp]
theorem padicAlgClLogCyclotomicCharacter_apply (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) :
    (padicAlgClLogCyclotomicCharacter p K σ).toAdd =
      padicUnitLog p (cyclotomicCharacter (PadicAlgCl p) p σ.toRingEquiv) := by
  simp [padicAlgClLogCyclotomicCharacter]

/-- **`log χ` is not trivial on `G_K`** for `K` finite over `ℚ_p`. -/
theorem padicAlgClLogCyclotomicCharacter_ne_one [FiniteDimensional ℚ_[p] K] :
    padicAlgClLogCyclotomicCharacter p K ≠ 1 := by
  -- Otherwise `0 ∈ ℂ_p` would exhibit `log χ` as a coboundary on an open subgroup.
  intro h
  refine PadicComplex.not_eventually_smul_sub_eq_padicUnitLog (0 : ℂ_[p]) <| eventually_of_mem
    ((AlgEquiv.isOpenEmbedding_restrictScalarsHom ℚ_[p] K (PadicAlgCl p)).isOpen_range.mem_nhds
      ⟨1, map_one _⟩) ?_
  rintro _ ⟨σ, rfl⟩
  have hσ : padicUnitLog p (cyclotomicCharacter (PadicAlgCl p) p σ.toRingEquiv) = 0 := by
    simpa [h] using (padicAlgClLogCyclotomicCharacter_apply p K σ).symm
  exact (sub_eq_zero.mpr (smul_zero (σ.restrictScalars ℚ_[p]))).trans
    ((congrArg (algebraMap ℚ_[p] ℂ_[p]) hσ).trans (map_zero _)).symm

/-- **The `log χ` extension of `ℚ_p` by `ℚ_p` does not split** for `K` finite over `ℚ_p`: the
conflation `0 → ℚ_p → E(log χ) → ℚ_p → 0` of Banach representations of `G_K` has no splitting,
although it is a conflation of the strict exact structure
(`TauCeti.BanachRep.characterExtensionShortComplex_conflation`). -/
theorem not_nonempty_splitting_characterExtensionShortComplex_padicAlgClLogCyclotomicCharacter
    [FiniteDimensional ℚ_[p] K] :
    ¬Nonempty (BanachRep.characterExtensionShortComplex
      (padicAlgClLogCyclotomicCharacter p K)).Splitting :=
  (BanachRep.nonempty_splitting_characterExtensionShortComplex_iff _).not.mpr
    (padicAlgClLogCyclotomicCharacter_ne_one p K)

end TauCeti
