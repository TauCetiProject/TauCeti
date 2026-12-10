/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.FinitePlace
public import TauCeti.RingTheory.DedekindDomain.PrimesAbove

/-!
# Safe places of a CM field

Let `E` be a CM field, `K₀ ⊆ E` a CM subfield (an imaginary quadratic field in the applications),
`𝔑` an ideal of `𝓞 E` and `β₀ ∈ 𝓞 K₀`. A finite place `w` of `E` is **safe** for `𝔑` and `β₀`
(`TauCeti.IsSafePlace`) if the place `u` of `K₀` below `w` contains `β₀ - b` for some `b ∈ ℤ` with
`β₀ - b` coprime to its conjugate, `𝔑 ⊄ w`, and `𝔑` lies in no place above `conj u`.

Since `β₀ - b` and its conjugate are coprime, they do not both lie in `u`, so `u ≠ conj u`. Hence
a safe place `w` is split, `conj w ≠ w`, and `𝔑 ⊄ conj w` as `conj w` lies over `conj u`. These
are the places at which the Hecke elements `τ_{w,j}` (`TauCeti.tauHecke`) are formed.

## Main definitions

* `TauCeti.IsSafePlace`: safe places.

## Main results

* `TauCeti.IsSafePlace.conjPlace_under_ne`: the place of `K₀` below a safe place is split.
* `TauCeti.IsSafePlace.conjPlace_ne`, `TauCeti.IsSafePlace.not_le_conjPlace`: a safe place is
  split, and `𝔑 ⊄ conj w`.

## Attribution

Adapted from `New.Variety.IsSafe`, `New.Variety.SafePlace` and `New.GaloisRep.IsSplitPrimeToDisc`
in `src/Lib/Shimura/HeckeTower/HeckeData.lean` of the Riemann Hypothesis project of the Lean
community (https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, at commit
`bc0e48a9c6`), which descends from grh-lean (https://github.com/lsernau/grh-lean).
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField NumberField.IsCMField

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {K₀ : Type*} [Field K₀] [NumberField K₀] [Algebra K₀ E]

namespace TauCeti

/-- A finite place `w` of `E` is **safe** for an ideal `𝔑` of `𝓞 E` and `β₀ ∈ 𝓞 K₀` if the
place `u` of `K₀` below `w` contains `β₀ - b` for some `b ∈ ℤ` with `β₀ - b` coprime to its
conjugate, `𝔑 ⊄ w`, and `𝔑` lies in no place of `E` above `conj u`. -/
structure IsSafePlace [IsCMField K₀] (β₀ : 𝓞 K₀) (𝔑 : Ideal (𝓞 E))
    (w : HeightOneSpectrum (𝓞 E)) : Prop where
  exists_sub_intCast_mem : ∃ b : ℤ, β₀ - b ∈ (w.under (𝓞 K₀)).asIdeal ∧
    IsCoprime (β₀ - b) (ringOfIntegersComplexConj K₀ (β₀ - b))
  not_le : ¬ 𝔑 ≤ w.asIdeal
  not_le_of_under_eq : ∀ v : HeightOneSpectrum (𝓞 E),
    v.under (𝓞 K₀) = (w.under (𝓞 K₀)).conjPlace → ¬ 𝔑 ≤ v.asIdeal

namespace IsSafePlace

variable [IsCMField K₀] {β₀ : 𝓞 K₀} {𝔑 : Ideal (𝓞 E)} {w : HeightOneSpectrum (𝓞 E)}

omit [NumberField E] [IsCMField E] in
/-- The place of `K₀` below a safe place is split. -/
theorem conjPlace_under_ne (hs : IsSafePlace β₀ 𝔑 w) :
    (w.under (𝓞 K₀)).conjPlace ≠ w.under (𝓞 K₀) := by
  obtain ⟨b, hb, hcop⟩ := hs.exists_sub_intCast_mem
  intro h
  -- `β₀ - b` and its conjugate are coprime, but both lie in the prime `u = conj u`
  refine Ideal.IsPrime.notMem_of_isCoprime_of_mem hcop hb ?_
  rw [← h, mem_asIdeal_conjPlace_iff, ringOfIntegersComplexConj_apply_apply]
  exact hb

/-- A safe place is split: `conj w ≠ w`. -/
theorem conjPlace_ne (hs : IsSafePlace β₀ 𝔑 w) : w.conjPlace ≠ w :=
  conjPlace_ne_of_liesOver (u := w.under (𝓞 K₀)) hs.conjPlace_under_ne

/-- At a safe place `w`, the ideal `𝔑` is not contained in `conj w`, which lies over the
conjugate of the place below `w`. -/
theorem not_le_conjPlace (hs : IsSafePlace β₀ 𝔑 w) : ¬ 𝔑 ≤ w.conjPlace.asIdeal :=
  hs.not_le_of_under_eq _ (under_eq_iff_liesOver.2 inferInstance)

end IsSafePlace

end TauCeti
