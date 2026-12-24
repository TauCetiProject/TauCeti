/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
public import TauCeti.RingTheory.IntegralClosure.Map
import Mathlib.RingTheory.Ideal.GoingUp

/-!
# The place of a number field below a maximal ideal of the algebraic integers

Let `F` be a number field and `L` a field extension of `F`, for instance `ℂ`. A maximal ideal `M` of
the ring `integralClosure ℤ L` of algebraic integers of `L` contracts to a nonzero prime ideal of
`𝓞 F`, that is, to a finite place of `F`, given as `TauCeti.heightOneSpectrumUnder F M` in
`HeightOneSpectrum (𝓞 F)`. Every finite place of `F` arises in this way.

## Main definitions

* `TauCeti.heightOneSpectrumUnder F M`: the finite place of `F` below `M`.

## Main results

* `TauCeti.asIdeal_heightOneSpectrumUnder`: the prime ideal of `heightOneSpectrumUnder F M` is the
  contraction of `M` along the restriction `𝓞 F → integralClosure ℤ L` of `F → L`.
* `TauCeti.mem_asIdeal_heightOneSpectrumUnder_iff`: an element of `𝓞 F` lies in
  `heightOneSpectrumUnder F M` exactly when its image in `L` lies in `M`.
* `TauCeti.algebraMap_mem_maximalIdeal_adicCompletionIntegers_heightOneSpectrumUnder_iff`: an
  element of `𝓞 F` lies in the maximal ideal of the valuation ring of the completion of `F` at
  `heightOneSpectrumUnder F M` exactly when its image in `L` lies in `M`.
* `TauCeti.exists_isMaximal_heightOneSpectrumUnder_eq`: every finite place of `F` is
  `heightOneSpectrumUnder F M` for some maximal ideal `M`.
-/

public section

noncomputable section

open IsDedekindDomain NumberField

namespace TauCeti

variable (F : Type*) {L : Type*} [Field F] [NumberField F] [Field L] [Algebra F L]

/-- **The place below a maximal ideal.** For a number field `F`, an extension `L` of `F` and a
maximal ideal `M` of the algebraic integers of `L`, the finite place of `F` whose prime ideal is
the contraction of `M` to `𝓞 F`. -/
def heightOneSpectrumUnder (M : Ideal (integralClosure ℤ L)) [M.IsMaximal] :
    HeightOneSpectrum (𝓞 F) where
  asIdeal := M.comap (IsIntegralClosure.map (𝓞 F) (integralClosure ℤ L)
    ((Algebra.ofId F L).restrictScalars ℤ)).toRingHom
  isPrime := inferInstance
  ne_bot h := by
    have hmax := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal _
      (IsIntegralClosure.isIntegral_map (𝓞 F) (integralClosure ℤ L)
        ((Algebra.ofId F L).restrictScalars ℤ)) M
    rw [h] at hmax
    exact RingOfIntegers.not_isField F (Ring.isField_iff_maximal_bot.mpr hmax)

/-- The prime ideal of the place of `F` below `M` is the contraction of `M` along the restriction of
`F → L` to the rings of integers. -/
theorem asIdeal_heightOneSpectrumUnder (M : Ideal (integralClosure ℤ L)) [M.IsMaximal] :
    (heightOneSpectrumUnder F M).asIdeal =
      M.comap (IsIntegralClosure.map (𝓞 F) (integralClosure ℤ L)
        ((Algebra.ofId F L).restrictScalars ℤ)).toRingHom :=
  (rfl)

variable {F}

/-- **Membership in the place below.** If `x ∈ 𝓞 F` and `y` is the same number read in `L`, then `x`
lies in the place of `F` below `M` exactly when `y` lies in `M`. -/
theorem mem_asIdeal_heightOneSpectrumUnder_iff {M : Ideal (integralClosure ℤ L)} [M.IsMaximal]
    {x : 𝓞 F} {y : integralClosure ℤ L} (h : (y : L) = algebraMap F L x) :
    x ∈ (heightOneSpectrumUnder F M).asIdeal ↔ y ∈ M := by
  have hy : IsIntegralClosure.map (𝓞 F) (integralClosure ℤ L)
      ((Algebra.ofId F L).restrictScalars ℤ) x = y :=
    Subtype.ext <| (IsIntegralClosure.algebraMap_map (𝓞 F) (integralClosure ℤ L)
      ((Algebra.ofId F L).restrictScalars ℤ) x).trans h.symm
  rw [asIdeal_heightOneSpectrumUnder, Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    hy]

/-- A natural number lies in the place of `F` below `M` exactly when it lies in `M`: in particular,
`heightOneSpectrumUnder F M` lies over the prime `p` exactly when `p ∈ M`. -/
@[simp]
theorem natCast_mem_asIdeal_heightOneSpectrumUnder_iff {M : Ideal (integralClosure ℤ L)}
    [M.IsMaximal] {n : ℕ} :
    (n : 𝓞 F) ∈ (heightOneSpectrumUnder F M).asIdeal ↔ (n : integralClosure ℤ L) ∈ M :=
  mem_asIdeal_heightOneSpectrumUnder_iff (by simp)

/-- **The maximal ideal of the completion at the place below.** If `x ∈ 𝓞 F` and `y` is the same
number read in `L`, then `x` lies in the maximal ideal of the valuation ring of the completion of
`F` at `heightOneSpectrumUnder F M` exactly when `y` lies in `M`. -/
theorem algebraMap_mem_maximalIdeal_adicCompletionIntegers_heightOneSpectrumUnder_iff
    {M : Ideal (integralClosure ℤ L)} [M.IsMaximal] {x : 𝓞 F} {y : integralClosure ℤ L}
    (h : (y : L) = algebraMap F L x) :
    algebraMap (𝓞 F) ((heightOneSpectrumUnder F M).adicCompletionIntegers F) x ∈
      IsLocalRing.maximalIdeal ((heightOneSpectrumUnder F M).adicCompletionIntegers F) ↔ y ∈ M := by
  rw [← Ideal.mem_under, HeightOneSpectrum.under_maximalIdeal_adicCompletionIntegers,
    mem_asIdeal_heightOneSpectrumUnder_iff h]

variable (L) in
/-- **Every finite place of a number field `F` lies below a maximal ideal** of the algebraic
integers of any extension `L` of `F`. -/
theorem exists_isMaximal_heightOneSpectrumUnder_eq (v : HeightOneSpectrum (𝓞 F)) :
    ∃ (M : Ideal (integralClosure ℤ L)) (_ : M.IsMaximal), heightOneSpectrumUnder F M = v := by
  obtain ⟨M, _, h⟩ := v.asIdeal.exists_isPrime_comap_isIntegralClosure_map_eq
    (integralClosure ℤ L) (f := (Algebra.ofId F L).restrictScalars ℤ) (algebraMap F L).injective
  have hM : M.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_comap _
    (IsIntegralClosure.isIntegral_map (𝓞 F) (integralClosure ℤ L)
        ((Algebra.ofId F L).restrictScalars ℤ)) M (h ▸ v.isMaximal)
  exact ⟨M, hM, HeightOneSpectrum.ext h⟩

end TauCeti
