/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.ConjCompletion
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
import TauCeti.RingTheory.Henselian.InvolutionNorm

/-!
# Norms at finite places fixed by conjugation

At an odd finite place of a CM field where conjugation acts nontrivially on the residue field,
every conjugation-fixed unit of the completion integers is a norm. The proof applies
`TauCeti.HenselianLocalRing.exists_apply_mul_self_eq` to the restricted conjugation.

## References

* J.-P. Serre, *Local Fields*, Chapter V, §2, Proposition 3.
-/

public section

open IsDedekindDomain NumberField NumberField.IsCMField

namespace IsDedekindDomain.HeightOneSpectrum

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

/-- **Units of a completion fixed by conjugation are norms.** Let `w` be a finite place of a CM
field with `conj w = w`, not over `2` and unramified over the maximal real subfield, that is with
`conj x - x ∉ w` for some integer `x`. Then every `u ∈ E_w` with `|u|_w = 1` and `conj u = u` is
`conj y * y` for some `y ∈ O_w`, where `t ↦ conj t` is the automorphism of `E_w` extending the
conjugation of `E`. -/
theorem exists_adicCompletionCongr_mul_self_eq
    {w : HeightOneSpectrum (𝓞 E)} (h : w.conjPlace = w) (h2 : (2 : 𝓞 E) ∉ w.asIdeal)
    (hne : ∃ x, ringOfIntegersComplexConj E x - x ∉ w.asIdeal) {u : w.adicCompletion E}
    (hu₁ : Valued.v u = 1)
    (hσu : adicCompletionCongr w w _ (valuation_complexConj_of_conjPlace_eq h) u = u) :
    ∃ y ∈ w.adicCompletionIntegers E,
      adicCompletionCongr w w _ (valuation_complexConj_of_conjPlace_eq h) y * y = u := by
  set σ := adicCompletionCongr w w _ (valuation_complexConj_of_conjPlace_eq h)
  let σO := w.adicCompletionIntegersConj h
  have hσO := w.coe_adicCompletionIntegersConj h
  have hσσ := w.adicCompletionIntegersConj_apply_apply h
  -- `2` is a unit of `O_w`, and conjugation moves the image of `x` modulo `𝔪_w`
  have h2O : IsUnit (2 : w.adicCompletionIntegers E) := by
    rw [← map_ofNat (algebraMap (𝓞 E) (w.adicCompletionIntegers E)) 2]
    exact (w.isUnit_algebraMap_adicCompletionIntegers_iff (K := E) 2).2 h2
  obtain ⟨x, hx⟩ := hne
  have hxO : IsUnit (σO (algebraMap (𝓞 E) _ x) - algebraMap (𝓞 E) _ x) := by
    rw [adicCompletionIntegers.isUnit_iff_valued_eq_one, AddSubgroupClass.coe_sub, hσO,
      ← Valuation.map_neg, neg_sub]
    refine valued_algebraMap_sub_adicCompletionCongr_eq_one h fun hmem ↦ hx ?_
    simpa using neg_mem hmem
  -- the norm of a Henselian local ring with an involution
  obtain ⟨y, hy⟩ := TauCeti.HenselianLocalRing.exists_apply_mul_self_eq h2O hσσ hxO
    (u := ⟨u, (mem_adicCompletionIntegers _ _ _).2 hu₁.le⟩)
    (adicCompletionIntegers.isUnit_iff_valued_eq_one.2 hu₁)
    (Subtype.ext (by rw [hσO, hσu]))
  exact ⟨y, y.property, by
    have hh := congrArg Subtype.val hy
    rw [MulMemClass.coe_mul, hσO] at hh
    exact hh⟩

end IsDedekindDomain.HeightOneSpectrum
