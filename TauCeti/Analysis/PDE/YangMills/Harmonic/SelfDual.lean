/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.YangMills.Harmonic.Basic
public import TauCeti.Analysis.PDE.YangMills.SelfDuality
import TauCeti.Analysis.PDE.YangMills.Harmonic.FirstVariation
import TauCeti.Analysis.PDE.YangMills.Rough.CharacteristicNumber.Bogomolnyi
import TauCeti.Analysis.PDE.YangMills.Rough.CharacteristicNumber.Variation

/-!
# Self-dual and anti-self-dual connections are harmonic

Let `A` be a potential of class `W^{1,2}_loc` on an open subset `Ω` of a four-dimensional oriented
Euclidean space, with curvature `F`. If `F` is anti-self-dual (`F⁺ = 0`) or self-dual (`F⁻ = 0`),
then `A` is harmonic Yang–Mills. Neither finite energy nor smoothness of `A` is needed.

For smooth connections this is the Bianchi identity `d_A F = 0`. Here the integrated form of that
identity is used: on a relatively compact open subset `V` of `Ω` the characteristic number
`χ = -∫_V ⟨F ∧ F⟩` does not change under variations with compact support in `V`, the energy on `V`
is at least `|χ|`, and there is equality for self-dual and anti-self-dual connections. So these
minimize the energy among compactly supported variations.

## Main results

In the namespace `TauCeti.CompactMatrixStructureGroup.HasCurvatureOn`:

* `isHarmonicYangMills_of_vectorFormSelfDualPart_eq_zero`: anti-self-dual connections are harmonic.
* `isHarmonicYangMills_of_vectorFormAntiSelfDualPart_eq_zero`: self-dual connections are harmonic.

## References

* S.-J. Oh and D. Tataru, *The Yang–Mills heat flow and the caloric gauge*, Astérisque 436
  (2022), arXiv:1709.08599, Section 1.
* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Section 2.1.
-/

public section

open MeasureTheory Module Set TopologicalSpace exteriorPower
open scoped Distributions ENNReal Topology

namespace TauCeti.CompactMatrixStructureGroup.HasCurvatureOn

variable {n E : Type*} [Fintype n] [DecidableEq n] {S : CompactMatrixStructureGroup n}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
  {A : E → E →L[ℝ] S.NormedLieAlgebra} {F : E → E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra}
  [Fact (finrank ℝ E = 4)] {o : Orientation ℝ E (Fin 4)} (hkl : 2 + 2 = finrank ℝ E)
  {F' : E → ⋀[ℝ]^2 E →ₗ[ℝ] S.NormedLieAlgebra}

/-- A rough potential in dimension four whose curvature has vanishing self-dual part or vanishing
anti-self-dual part minimizes the energy under compactly supported variations, so it is harmonic. -/
private theorem isHarmonicYangMills_of_selfDualPart_or (h : S.HasCurvatureOn Ω A F μ)
    (hA : S.IsRoughPotential Ω A μ)
    (hF' : ∀ᵐ x ∂μ.restrict Ω, ∀ v w, F' x (ιMulti ℝ 2 ![v, w]) = F x v w)
    (hF : (∀ᵐ x ∂μ.restrict Ω, o.vectorFormSelfDualPart hkl (F' x) = 0) ∨
      ∀ᵐ x ∂μ.restrict Ω, o.vectorFormAntiSelfDualPart hkl (F' x) = 0) :
    S.IsHarmonicYangMills Ω A μ := by
  have hd : finrank ℝ E = 4 := Fact.out
  obtain ⟨e, he⟩ : ∃ e : OrthonormalBasis (Fin 4) ℝ E, e.toBasis.orientation = o :=
    ⟨o.finOrthonormalBasis (by norm_num) Fact.out, o.finOrthonormalBasis_orientation _ _⟩
  refine hA.isHarmonicYangMills_of_eventually_energy_le hd.ge fun V hV hVΩ φ =>
    .of_forall fun t => ?_
  have hle : V ≤ Ω := subset_closure.trans hVΩ
  have hfin := hA.isFiniteEnergyPotential hd.ge hV hVΩ
  have hFV := h.mono hle
  -- The energy of `A` on `V` is the absolute value of its characteristic number.
  have hE := (hFV.abs_characteristicNumber_negInner_eq_toReal_energy_iff hkl he
    (ae_restrict_of_ae_restrict_of_subset hle hF') hfin.energy_lt_top).2
      (hF.imp (ae_restrict_of_ae_restrict_of_subset hle) (ae_restrict_of_ae_restrict_of_subset hle))
  -- The characteristic number does not change under the variation.
  have hχ : S.characteristicNumber (k := 2) V e S.negInner (fun x => A x + t • φ x) μ =
      S.characteristicNumber (k := 2) V e S.negInner A μ :=
    characteristicNumber_add_testFunction (k := 2) S.negInner_Ad hfin.isRoughPotential
      hFV (by exact_mod_cast hFV.energy_lt_top_iff.1 hfin.energy_lt_top) (t • φ)
  rw [← ENNReal.ofReal_toReal hfin.energy_lt_top.ne, ← hE, ← hχ]
  exact ofReal_abs_characteristicNumber_negInner_le_energy

/-- **Anti-self-dual connections are harmonic Yang–Mills**: in dimension four, a potential of class
`W^{1,2}_loc` whose curvature has self-dual part `F⁺ = 0` almost everywhere on `Ω` is harmonic. -/
theorem isHarmonicYangMills_of_vectorFormSelfDualPart_eq_zero (h : S.HasCurvatureOn Ω A F μ)
    (hA : S.IsRoughPotential Ω A μ)
    (hF' : ∀ᵐ x ∂μ.restrict Ω, ∀ v w, F' x (ιMulti ℝ 2 ![v, w]) = F x v w)
    (hF : ∀ᵐ x ∂μ.restrict Ω, o.vectorFormSelfDualPart hkl (F' x) = 0) :
    S.IsHarmonicYangMills Ω A μ :=
  h.isHarmonicYangMills_of_selfDualPart_or hkl hA hF' (.inl hF)

/-- **Self-dual connections are harmonic Yang–Mills**: in dimension four, a potential of class
`W^{1,2}_loc` whose curvature has anti-self-dual part `F⁻ = 0` almost everywhere on `Ω` is
harmonic. -/
theorem isHarmonicYangMills_of_vectorFormAntiSelfDualPart_eq_zero (h : S.HasCurvatureOn Ω A F μ)
    (hA : S.IsRoughPotential Ω A μ)
    (hF' : ∀ᵐ x ∂μ.restrict Ω, ∀ v w, F' x (ιMulti ℝ 2 ![v, w]) = F x v w)
    (hF : ∀ᵐ x ∂μ.restrict Ω, o.vectorFormAntiSelfDualPart hkl (F' x) = 0) :
    S.IsHarmonicYangMills Ω A μ :=
  h.isHarmonicYangMills_of_selfDualPart_or hkl hA hF' (.inr hF)

end TauCeti.CompactMatrixStructureGroup.HasCurvatureOn
