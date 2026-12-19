/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.Vacuum

/-!
# Periodization of a mixed family

The vector sum of the slices over each translate of the rational lattice depends continuously
on the class of the translate in the adelic quotient. The mixed law moves translation onto the
datum, where the Wiener estimate controls the change in the sum.
-/

public section

open NumberField
open scoped NumberField.AdeleRing

namespace TauCeti.IsotropicSplitting

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p]
  {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
  {D : IsotropicSplitting V.gram V₀.gram p} {Φ : CMType E} (W : WeilData Φ)
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  {T : ((p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) → W.spaceOfData s →L[ℂ] W.spaceOfData s₀}

include h₄ h₇ in
/-- Summing a mixed family over rational vectors is Lipschitz in the input datum. -/
theorem IsMixedLaw.exists_lipschitzWith_tsum_rationalVectors (hT : D.IsMixedLaw W T) :
    ∃ M, LipschitzWith M fun f ↦ ∑' ξ : p → E,
      T ((FramedHermitianSpace.standard E p).rationalVectors ξ) f := by
  obtain ⟨M, hM⟩ := hT.exists_tsum_enorm_rationalVectors_le W h₄ h₇
  refine ⟨M, lipschitzWith_iff_dist_le_mul.mpr fun f g ↦ ?_⟩
  have hs := hT.summable_norm_rationalVectors W h₄ h₇
  rw [dist_eq_norm, dist_eq_norm, ← (hs f).of_norm.tsum_sub (hs g).of_norm]
  simp only [← map_sub]
  refine (norm_tsum_le_tsum_norm (hs (f - g))).trans ?_
  have h := ENNReal.toReal_mono (by finiteness) (hM (f - g))
  rw [ENNReal.tsum_toReal_eq (fun _ ↦ eNorm_ne_top)] at h
  simpa using h

include h₄ h₇ in
/-- For a mixed family, the sum over each rational coset defines a continuous function on
the adelic quotient, with values in the space of data of the core. -/
theorem IsMixedLaw.exists_continuous_hasSum_rationalVectors_add (hT : D.IsMixedLaw W T)
    (f : W.spaceOfData s) :
    ∃ F : ((p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) ⧸
        (FramedHermitianSpace.standard E p).rationalVectors.range → W.spaceOfData s₀,
      Continuous F ∧ ∀ a, HasSum (fun ξ : p → E ↦
        T ((FramedHermitianSpace.standard E p).rationalVectors ξ + a) f)
          (F (QuotientAddGroup.mk a)) := by
  let r := (FramedHermitianSpace.standard E p).rationalVectors
  let G := fun a ↦ ∑' ξ : p → E, T (r ξ + a) f
  have hc : Continuous G := by
    obtain ⟨M, hM⟩ := hT.exists_lipschitzWith_tsum_rationalVectors W h₄ h₇
    simp only [G, hT.apply_add]
    exact hM.continuous.comp ((W.dataHeisenbergRep s).continuous_apply_apply
      (map_continuous D.lVec) continuous_const)
  have he : ∀ a b, (QuotientAddGroup.mk a : _ ⧸ r.range) = QuotientAddGroup.mk b → G a = G b := by
    intro a b hab
    obtain ⟨η, hη⟩ := QuotientAddGroup.eq_iff_sub_mem.mp hab
    simpa only [G, Equiv.coe_addRight, map_add, add_assoc, hη, sub_add_cancel] using
      (Equiv.addRight η).tsum_eq fun ξ ↦ T (r ξ + b) f
  refine ⟨Quotient.lift G (fun a b hab ↦ he a b (Quotient.sound hab)), ?_, fun a ↦ ?_⟩
  · exact continuous_quot_lift _ hc
  · change HasSum _ (G a)
    unfold G
    apply Summable.hasSum
    simp only [hT.apply_add]
    exact (hT.summable_norm_rationalVectors W h₄ h₇ _).of_norm

end TauCeti.IsotropicSplitting
