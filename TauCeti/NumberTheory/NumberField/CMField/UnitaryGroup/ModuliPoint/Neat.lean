/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ModuliPoint

import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FrameFor.PosDef

/-!
# Neat levels

Let `E` be a CM field, `𝔸_f` its finite adeles, `Φ` a CM type of `E` with a base embedding
`φ₀ ∈ Φ`, and `n` a finite index set. An *automorphism* of a signed frame `(x, J)`
(`TauCeti.IsSignedFrame`) is a `y ∈ GL_n(E)` with `φ₀(y) J φ₀(y)⁻¹ = J`.

An ideal `𝔑` of `𝓞_E` is *neat* (`TauCeti.IsNeatLevel`) if `𝔑 ≠ 0` and every automorphism `y` of a
signed frame `(x, J)` with `x⁻¹ y x` in the principal level `K(𝔑)`
(`TauCeti.similitudePrincipalLevel`) is `1`. Every element of `K(𝔑)` is a frame for `1`
(`TauCeti.isFrameFor_one_of_mem_similitudePrincipalLevel`), and an automorphism `y` of a signed
frame with `(x⁻¹ y x)⁻¹` a frame for `1` and `x⁻¹ y x ≡ 1` modulo `IÔ`, for an ideal `I` with
`N(I) > (2n)^[E:ℚ]`, is `1` (`TauCeti.IsFrameFor.eq_one_of_conj_sub_one_mem_completedIdeal`). So
every ideal of norm `> (2n)^[E:ℚ]` is neat, and for all but finitely many finite places `w` of `E`
every nonzero `𝔑 ⊆ w` is neat. Neatness passes to smaller nonzero ideals.

## Main definitions

* `TauCeti.IsNeatLevel Φ φ₀ n 𝔑`: the ideal `𝔑` is a neat level.

## Main results

* `TauCeti.IsNeatLevel.mono`: a nonzero ideal contained in a neat level is a neat level.
* `TauCeti.isNeatLevel_of_lt_absNorm`: ideals of norm `> (2n)^[E:ℚ]` are neat levels.
* `TauCeti.eventually_isNeatLevel`: all but finitely many places contain only neat nonzero levels.

## References

* https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, file
  `src/Lib/Shimura/HeckeTower/HeckeData.lean` (`New.Variety.IsNeat`,
  `New.Variety.eventually_isNeat`); Apache 2.0, descended from https://github.com/lsernau/grh-lean.
  The statements are restated for Tau Ceti's `TauCeti.IsSignedFrame` and
  `TauCeti.similitudePrincipalLevel`, with the embeddings of a CM type in place of the infinite
  places.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix NumberField NumberField.IsCMField
  Module TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing ComplexOrder

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} {φ₀ : Φ}
  {n : Type*} [Fintype n] [DecidableEq n]

variable (Φ φ₀ n) in
/-- An ideal `𝔑` of `𝓞_E` is a **neat level** if `𝔑 ≠ 0` and every automorphism of a signed
frame at level `K(𝔑)` is trivial: whenever `(x, J)` is a signed frame and `y ∈ GL_n(E)` has
`x⁻¹ y x ∈ K(𝔑)` and `φ₀(y) J φ₀(y)⁻¹ = J`, then `y = 1`. -/
def IsNeatLevel (𝔑 : Ideal (𝓞 E)) : Prop :=
  𝔑 ≠ ⊥ ∧ ∀ ⦃x : GL n 𝔸ᶠ[E]⦄ ⦃J : Matrix n n ℂ⦄ ⦃y : GL n E⦄, IsSignedFrame Φ φ₀ x J →
    x⁻¹ * GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) y * x ∈ similitudePrincipalLevel E n 𝔑 →
    ConjAct.toConjAct (GeneralLinearGroup.map (φ₀ : E →+* ℂ) y) • J = J → y = 1

/-- Unfolding `TauCeti.IsNeatLevel`. -/
theorem isNeatLevel_iff {𝔑 : Ideal (𝓞 E)} :
    IsNeatLevel Φ φ₀ n 𝔑 ↔ 𝔑 ≠ ⊥ ∧ ∀ ⦃x : GL n 𝔸ᶠ[E]⦄ ⦃J : Matrix n n ℂ⦄ ⦃y : GL n E⦄,
      IsSignedFrame Φ φ₀ x J →
      x⁻¹ * GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) y * x ∈ similitudePrincipalLevel E n 𝔑 →
      ConjAct.toConjAct (GeneralLinearGroup.map (φ₀ : E →+* ℂ) y) • J = J → y = 1 :=
  Iff.rfl

/-- **Neatness passes to smaller levels**: a nonzero ideal `𝔑'` contained in a neat level `𝔑` is
a neat level, as `K(𝔑') ≤ K(𝔑)`. -/
theorem IsNeatLevel.mono {𝔑 𝔑' : Ideal (𝓞 E)} (h : IsNeatLevel Φ φ₀ n 𝔑) (hle : 𝔑' ≤ 𝔑)
    (h𝔑' : 𝔑' ≠ ⊥) : IsNeatLevel Φ φ₀ n 𝔑' :=
  ⟨h𝔑', fun _ _ _ hx hlevel hyJ ↦ h.2 hx (similitudePrincipalLevel_mono E n hle hlevel) hyJ⟩

/-- **Levels of large norm are neat**: an ideal `𝔑` of `𝓞_E` with `N(𝔑) > (2n)^[E:ℚ]` is a neat
level. -/
theorem isNeatLevel_of_lt_absNorm {𝔑 : Ideal (𝓞 E)}
    (hN : (2 * Fintype.card n) ^ finrank ℚ E < Ideal.absNorm 𝔑) : IsNeatLevel Φ φ₀ n 𝔑 := by
  refine ⟨fun h ↦ by simp [h] at hN, fun x J y hx hlevel hyJ ↦ ?_⟩
  obtain ⟨β, hβ, h₀, hφ⟩ := isSignedFrame_iff.1 hx
  obtain ⟨-, hint, -, hcong⟩ := mem_similitudePrincipalLevel_iff_forall.1 hlevel
  refine hβ.eq_one_of_conj_sub_one_mem_completedIdeal h₀ hφ
    (isFrameFor_one_of_mem_similitudePrincipalLevel (inv_mem hlevel)) hyJ hN
    fun i j ↦ ⟨_, hcong i j, ?_⟩
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

/-- **Almost all places contain only neat levels**: for all but finitely many finite places `w`
of `E`, every nonzero ideal `𝔑 ⊆ w` of `𝓞_E` is a neat level. -/
theorem eventually_isNeatLevel :
    ∀ᶠ w : HeightOneSpectrum (𝓞 E) in Filter.cofinite,
      ∀ 𝔑 : Ideal (𝓞 E), 𝔑 ≠ ⊥ → 𝔑 ≤ w.asIdeal → IsNeatLevel Φ φ₀ n 𝔑 := by
  -- only finitely many places have norm at most `(2n)^[E:ℚ]`, and `N(w) ∣ N(𝔑)` for `𝔑 ⊆ w`
  have hfin := (Ring.HasFiniteQuotients.finite_absNorm_le (S := 𝓞 E)
    ((2 * Fintype.card n) ^ finrank ℚ E)).preimage HeightOneSpectrum.asIdeal_injective.injOn
  filter_upwards [hfin.compl_mem_cofinite] with w hw 𝔑 h𝔑 hle
  refine isNeatLevel_of_lt_absNorm (lt_of_lt_of_le (not_le.1 hw) ?_)
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 h𝔑))
    (Ideal.absNorm_dvd_absNorm_of_le hle)

end TauCeti
