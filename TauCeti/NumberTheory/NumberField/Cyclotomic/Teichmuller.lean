/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.MulChar.Basic
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import TauCeti.NumberTheory.MulChar.Cyclic
import TauCeti.NumberTheory.NumberField.Cyclotomic.RootsOfUnity

/-!
# Teichmüller characters in a cyclotomic field

Let `K = ℚ(ζ_{p k})` with `p` prime, `p - 1 ∣ k` and `k ≠ 0`. Its ring of integers contains the
`(p - 1)`-th roots of unity, so at every prime `v` above `p` the reduction `𝔽_p → 𝓞 K / v` lifts to
a multiplicative character of `𝔽_p` with values in `𝓞 K`, the Teichmüller character of `v`.

## Main results

* `IsDedekindDomain.HeightOneSpectrum.exists_mulChar_mk_eq_of_isCyclotomicExtension`: at every
  prime `v` of `𝓞 K` above `p`, some character `ω` of `𝔽_p` with values in `𝓞 K` satisfies
  `ω x ≡ x (mod v)` for every `x`.
-/

public section

open NumberField

namespace IsDedekindDomain.HeightOneSpectrum

/-- **Teichmüller characters in a cyclotomic field.** Let `K = ℚ(ζ_{p k})` with `p - 1 ∣ k` and
`k ≠ 0`. At every prime `v` of `𝓞 K` above `p`, some character `ω` of `𝔽_p` with values in `𝓞 K`
lifts the reduction `𝔽_p → 𝓞 K / v`: `ω x ≡ x (mod v)` for every `x`. -/
theorem exists_mulChar_mk_eq_of_isCyclotomicExtension {p k : ℕ} [Fact p.Prime] {K : Type*}
    [Field K] [NumberField K] [IsCyclotomicExtension {p * k} ℚ K]
    (v : HeightOneSpectrum (𝓞 K)) (hk : p - 1 ∣ k) (hk₀ : k ≠ 0) (hv : (p : 𝓞 K) ∈ v.asIdeal) :
    ∃ (f : ZMod p →+* 𝓞 K ⧸ v.asIdeal) (ω : MulChar (ZMod p) (𝓞 K)),
      ∀ x, Ideal.Quotient.mk v.asIdeal (ω x) = f x := by
  have hp := (Fact.out : p.Prime)
  have : NeZero (p * k) := ⟨Nat.mul_ne_zero hp.ne_zero hk₀⟩
  have : HasEnoughRootsOfUnity (𝓞 K) (Nat.card (ZMod p) - 1) := by
    rw [Nat.card_zmod]
    exact HasEnoughRootsOfUnity.of_dvd (𝓞 K) (dvd_mul_of_dvd_right hk p)
  have : CharP (𝓞 K ⧸ v.asIdeal) p := (CharP.charP_iff_prime_eq_zero hp).mpr <| by
    rw [← map_natCast (Ideal.Quotient.mk v.asIdeal), Ideal.Quotient.eq_zero_iff_mem]
    exact hv
  exact ⟨_, ((Ideal.Quotient.mk v.asIdeal).existsUnique_mulChar_comp_eq
    (ZMod.castHom (dvd_refl p) (𝓞 K ⧸ v.asIdeal))).exists⟩

end IsDedekindDomain.HeightOneSpectrum
