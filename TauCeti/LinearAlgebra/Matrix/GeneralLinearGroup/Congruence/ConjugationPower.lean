/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.CongruenceSubgroup
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Congruence.Conjugation
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.RingTheory.Localization.IntegerMultiple

/-!
# Powers of conjugates of congruence subgroups

Let `A` be a Noetherian local domain of dimension at most one, such as a discrete valuation ring,
with maximal ideal `𝔪` and fraction field `K`. For `g ∈ GL_ι(K)`, conjugation by `g` need not
carry the principal congruence subgroup `ker (GL_ι(A) → GL_ι(A ⧸ 𝔪))` into `GL_ι(A)`. If `q ∈ 𝔪`
is a natural number, however, then the `q ^ n`-th powers of the conjugates are integral for a
single `n` that depends only on `g` and `q`.

If `b` and `c` are denominators of `g⁻¹` and `g`, then `𝔪 ^ n ⊆ (b c)` for some `n`, since `𝔪` is
the only nonzero prime. The `q ^ n`-th power of an element of the congruence subgroup is congruent
to `1` modulo `𝔪 ^ (n + 1)`, hence modulo `b c`, so its conjugate by `g` is integral.

## Main results

* `Matrix.GeneralLinearGroup.exists_conj_pow_mem_range_map_algebraMap`: for `g ∈ GL_ι(K)` and
  `q ∈ 𝔪` there is `n` such that `(g * u * g⁻¹) ^ (q ^ n) ∈ GL_ι(A)` for every `u ∈ GL_ι(A)`
  congruent to `1` modulo `𝔪`.

## Attribution

Adapted from the local conjugation step of `New.Data.exists_conj_pow_mem_stdLevel` in
`src/New/UpperBound/Seesaw/Cut.lean` of [lsernau/grh-lean](https://github.com/lsernau/grh-lean) at
commit `72fead102f663d5c7a407964a13dc0cf9d977207` (Apache 2.0, Copyright 2026 Anthropic, PBC),
which treats completions of number fields.
-/

public section

open IsLocalRing

namespace Matrix.GeneralLinearGroup

/-- **Conjugation power integrality.** Let `A` be a Noetherian local ring of dimension at most one
with fraction field `K`, and let `q : ℕ` lie in the maximal ideal of `A`. For every `g ∈ GL_ι(K)`
there is `n : ℕ` such that `(g * u * g⁻¹) ^ (q ^ n) ∈ GL_ι(A)` for every `u` in the kernel of
reduction `GL_ι(A) → GL_ι(A ⧸ 𝔪)`. -/
theorem exists_conj_pow_mem_range_map_algebraMap {A K ι : Type*} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] [Ring.DimensionLEOne A] [Field K] [Algebra A K] [IsFractionRing A K]
    [Fintype ι] [DecidableEq ι] (g : GL ι K) {q : ℕ} (hq : (q : A) ∈ maximalIdeal A) :
    ∃ n : ℕ, ∀ u ∈ (map (n := ι) (residue A)).ker,
      (g * map (algebraMap A K) u * g⁻¹) ^ q ^ n ∈ (map (n := ι) (algebraMap A K)).range := by
  have : IsDomain A := (IsFractionRing.injective A K).isDomain (algebraMap A K)
  -- clear the denominators of `g⁻¹` and `g`
  obtain ⟨b, B, hB⟩ := TauCeti.IsLocalization.exists_matrix_map_eq_smul (nonZeroDivisors A)
    ((g⁻¹ : GL ι K) : Matrix ι ι K)
  obtain ⟨c, C, hC⟩ := TauCeti.IsLocalization.exists_matrix_map_eq_smul (nonZeroDivisors A)
    ((g⁻¹⁻¹ : GL ι K) : Matrix ι ι K)
  have hbc : (b : A) * c ≠ 0 :=
    mul_ne_zero (nonZeroDivisors.ne_zero b.property) (nonZeroDivisors.ne_zero c.property)
  -- the maximal ideal is the only nonzero prime, so a power of it lies in `(b c)`
  have hrad : maximalIdeal A ≤ (Ideal.span {(b : A) * c}).radical := by
    rw [Ideal.radical_eq_sInf]
    refine le_sInf fun P ⟨hP, hPprime⟩ ↦ ?_
    have hP0 : P ≠ ⊥ := fun h ↦ hbc (Ideal.span_singleton_eq_bot.mp (le_bot_iff.mp (h ▸ hP)))
    exact (eq_maximalIdeal (hPprime.isMaximal hP0)).ge
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad (IsNoetherian.noetherian _)
  refine ⟨n, fun u hu ↦ ?_⟩
  rw [RingHom.ext residue_def] at hu
  -- deepen the congruence of `u ^ q ^ n` to level `b c`
  have hpow := ker_map_quotientMk_mono ((Ideal.pow_le_pow_right n.le_succ).trans hn)
    (pow_pow_mem_ker_map_quotientMk_pow_succ hq hu n)
  rw [conj_pow, ← map_pow]
  simpa only [inv_inv] using inv_mul_map_mul_mem_range_map_algebraMap_of_mem_ker
    (IsFractionRing.injective A K) hB hC hpow

end Matrix.GeneralLinearGroup
