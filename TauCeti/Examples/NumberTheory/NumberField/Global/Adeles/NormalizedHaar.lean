/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.NormalizedHaar

/-!
# The normalized Haar measure on the adeles of `ℚ`: the unit box

Check of `TauCeti.GlobalNumberFields.adeleHaar`: for `K = ℚ`, the box `[0,1) × ∏_p ℤ_p` in
`𝔸_ℚ = ℝ × 𝔸_{ℚ,f}` has mass `1` (`adeleHaar_unitBox`). The real factor `[0,1)` is the set of
infinite adeles whose coordinate at the unique (real) infinite place lies in `[0,1)`
(`realUnitInterval`); it has `infiniteAdeleHaar` mass `1` because `ℚ` has no complex place, so the
factor `2 ^ r₂` is `1` (`infiniteAdeleHaar_realUnitInterval`), and the integral adeles have
`finiteAdeleHaar` mass `1` by definition.
-/

public section

noncomputable section

open IsDedekindDomain MeasureTheory Measure NumberField TauCeti.GlobalNumberFields
  NumberField.mixedEmbedding

namespace TauCeti.Examples.RatAdeleHaar

/-- The unique infinite place of `ℚ`, as a real place. -/
abbrev realPlace : {w : InfinitePlace ℚ // w.IsReal} :=
  ⟨Rat.infinitePlace, Rat.isReal_infinitePlace⟩

/-- The infinite adeles of `ℚ` whose real coordinate lies in `[0, 1)`. -/
def realUnitInterval : Set (InfiniteAdeleRing ℚ) :=
  InfiniteAdeleRing.continuousAddEquivMixedSpace ℚ ⁻¹' {x | x.1 realPlace ∈ Set.Ico 0 1}

open scoped Classical in
/-- **`[0, 1)` has mass `1`** for the normalized Haar measure on the infinite adeles of `ℚ`. -/
theorem infiniteAdeleHaar_realUnitInterval : infiniteAdeleHaar ℚ realUnitInterval = 1 := by
  rw [infiniteAdeleHaar_apply, realUnitInterval,
    Set.image_preimage_eq _ (InfiniteAdeleRing.continuousAddEquivMixedSpace ℚ).surjective]
  have h0 : InfinitePlace.nrComplexPlaces ℚ = 0 :=
    InfinitePlace.nrComplexPlaces_eq_zero_of_finrank_eq_one (Module.finrank_self ℚ)
  have hS : {x : mixedSpace ℚ | x.1 realPlace ∈ Set.Ico 0 1} =
      (Set.univ.pi fun _ ↦ Set.Ico 0 1) ×ˢ Set.univ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_pi, Set.mem_univ, true_implies, and_true]
    exact ⟨fun h w ↦ Subsingleton.elim w realPlace ▸ h, fun h ↦ h realPlace⟩
  have : IsEmpty {w : InfinitePlace ℚ // w.IsComplex} :=
    ⟨fun w ↦ InfinitePlace.not_isComplex_iff_isReal.2
      (Subsingleton.elim w.val Rat.infinitePlace ▸ Rat.isReal_infinitePlace) w.property⟩
  rw [h0, pow_zero, one_mul, hS, volume_eq_prod, prod_prod, volume_pi_pi, volume_pi,
    Measure.pi_of_empty]
  simp

/-- **The Check `μ_𝔸([0,1) × ∏_p ℤ_p) = 1`** for `K = ℚ`. -/
theorem adeleHaar_unitBox :
    adeleHaar ℚ (realUnitInterval ×ˢ FiniteAdeleRing.integralAdeles (𝓞 ℚ) ℚ) = 1 := by
  rw [adeleHaar_prod, infiniteAdeleHaar_realUnitInterval, finiteAdeleHaar_integralAdeles, one_mul]

end TauCeti.Examples.RatAdeleHaar
