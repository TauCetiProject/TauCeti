/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Ideles.Haar
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Units.HaarFiltration

/-!
# The ideles of `ℚ` congruent to one modulo `4` at `2`

A check of the normalized Haar measure `d^×x` on the ideles of `ℚ`
(`TauCeti.GlobalNumberFields.ideleHaar`), which gives `ℤ_pˣ` mass one at every prime `p`: the
ideles with `x_2 ∈ 1 + 4ℤ₂`, `x_p ∈ ℤ_pˣ` for odd `p` and `x_∞ ∈ [1, e]` have mass `1/2`, the
index of `1 + 4ℤ₂` in `ℤ₂ˣ` being `(2 - 1) · 2 = 2`. Measured with the form measure `|dx/x|_2`,
which gives `ℤ₂ˣ` the mass `1 - 2⁻¹`, the factor at `2` is `(1 - 2⁻¹)⁻¹ · 4⁻¹ = 1/2`; without
the convergence factor `(1 - 2⁻¹)⁻¹` it would be `1/4`.
-/

public section

noncomputable section

open MeasureTheory NumberField NumberField.InfinitePlace IsDedekindDomain

namespace TauCeti.GlobalNumberFields

open scoped Classical in
/-- **The ideles of `ℚ` congruent to one modulo `4` at `2`.** For the place `v = (2)` of `ℚ`, the
ideles with `x_2 ∈ U(ℚ₂, 2) = 1 + 4ℤ₂`, `x_p ∈ ℤ_pˣ` at every odd prime `p` and `x_∞ ∈ [1, e]`
have `d^×x` mass `1/2`. -/
theorem ideleHaar_rat_unitFiltrationBox_two (v : HeightOneSpectrum (𝓞 ℚ))
    (hv : v.asIdeal = Ideal.span {2}) :
    ideleHaar ℚ (ContinuousMulEquiv.prodUnits _ _ ⁻¹'
        ((fun x : (InfiniteAdeleRing ℚ)ˣ ↦ InfiniteAdeleRing.ringEquiv_mixedSpace ℚ x) ⁻¹'
          (Set.univ.pi (fun _ ↦ Set.Icc 1 (Real.exp 1)) ×ˢ
            Set.univ.pi fun _ ↦ {z : ℂ | ‖z‖ ∈ Set.Icc 1 (Real.exp 1)})) ×ˢ
          (FiniteAdeleRing.unitFiltrationBox ℚ v 2)) = 2⁻¹ := by
  let _ (w : HeightOneSpectrum (𝓞 ℚ)) : MeasurableSpace (w.adicCompletion ℚ) := borel _
  have _ (w : HeightOneSpectrum (𝓞 ℚ)) : BorelSpace (w.adicCompletion ℚ) := ⟨rfl⟩
  have hnorm : Ideal.absNorm v.asIdeal = 2 := by
    rw [hv, Ideal.absNorm_span_singleton,
      show (2 : 𝓞 ℚ) = algebraMap ℤ (𝓞 ℚ) 2 from (map_ofNat _ 2).symm, Algebra.norm_algebraMap,
      RingOfIntegers.rank, Module.finrank_self]
    rfl
  rw [ideleHaar_preimage_prod, infiniteIdeleHaar_box_one_exp_one,
    nrComplexPlaces_eq_zero_of_finrank_eq_one (Module.finrank_self ℚ), pow_zero, one_mul,
    FiniteAdeleRing.haarMeasure_unitFiltrationBox_succ, hnorm]
  norm_num

end TauCeti.GlobalNumberFields
