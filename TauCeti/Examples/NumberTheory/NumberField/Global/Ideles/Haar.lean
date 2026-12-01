/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Embeddings
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Haar

/-!
# Checks for the normalized Haar measure on the ideles

AdelicAlgebraicGroups §0.4, "Normalized Haar measure on the ideles", Checks: over `ℚ(i)`, a
`4`-th cyclotomic extension of `ℚ` with no real place and one complex place, the ideles with
every finite component in `𝒪_vˣ` and infinite component in the annulus `1 ≤ |z| ≤ e` have
`d^×x` mass `4π` (`2 · 2π · log e`; the density `dx dy / (x² + y²)` without the factor `2` would
give `2π`).
-/

public section

noncomputable section

open MeasureTheory NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
  IsDedekindDomain

namespace TauCeti.GlobalNumberFields

variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {4} ℚ K]

open scoped Classical in
/-- **Check.** Over `ℚ(i)`, `d^×x` of `∏_v 𝒪_vˣ` times the annulus `1 ≤ |z| ≤ e` at the complex
place is `4π`. -/
theorem ideleHaar_gaussian_box_one_exp_one :
    ideleHaar K (ideleContinuousMulEquivProd K ⁻¹'
        ((fun x : (InfiniteAdeleRing K)ˣ ↦ InfiniteAdeleRing.ringEquiv_mixedSpace K x) ⁻¹'
          (Set.univ.pi (fun _ ↦ Set.Icc 1 (Real.exp 1)) ×ˢ
            Set.univ.pi fun _ ↦ {z : ℂ | ‖z‖ ∈ Set.Icc 1 (Real.exp 1)})) ×ˢ
          (FiniteAdeleRing.integralUnits (𝓞 K) K)) = ENNReal.ofReal (4 * Real.pi) := by
  have hc : nrComplexPlaces K = 1 := by
    rw [IsCyclotomicExtension.Rat.nrComplexPlaces_eq_totient_div_two 4 K]
    decide
  rw [ideleHaar_box_one_exp_one, hc, pow_one]

end TauCeti.GlobalNumberFields
