/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.NamedData.Modulus
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ProductsAndTransport.Neg
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.NamedData.Products
import TauCeti.Analysis.HeisenbergModel.Fock.PolynomialVector

/-!
# Data modulo an ideal under negation of the source

Let `E` be a CM field with Weil data `W`, `s` and `t = -s` signs on `ι`, `u` a unit of `Ô` with
`conj u · u = -1`, and `D` the antilinear transport along `x ↦ (x_∞, u⁻¹ x_f)` from data of the
signs `s` to data of the signs `t` (`TauCeti.WeilData.negSource`). For a conjugation-free modulus
`𝔪`, `D` carries the datum modulo `𝔪` (`TauCeti.WeilData.modDatum`) of a function `Ψ` of residues
and the polynomial vector `v_P` to the datum of `Ψ′(r) = conj Ψ([u⁻¹] r)` and `v_{conj P}`, where
`conj P` has the conjugate coefficients.

On the real coordinates `D` conjugates, and negating the signs conjugates `v_P` into `v_{conj P}`
(`TauCeti.Fock.conj_polyVector_apply`). On the finite coordinates `D` multiplies by `u⁻¹`, which
keeps the box of the support of `𝔪` and moves the lift of `Ψ` to that of `r ↦ Ψ([u⁻¹] r)`
(`TauCeti.integralBoxResidueLift_units_smul`); so the named operators are related by
`TauCeti.WeilData.CoordChange.map_schrodingerOp`.

## Main results

* `TauCeti.WeilData.negSource_map_modDatum`:
  `D (v_P ⊗ (lift Ψ · vac)) = v_{conj P} ⊗ (lift Ψ′ · vac)`.

## Attribution

Adapted from `New.map_negSource_modDatum` in `grh/src/Lib/Weil/DualPair/KernelLaws.lean` of
grh-lean (https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207,
Apache 2.0, Copyright 2026 Anthropic, PBC). There the signs are those of a pair and `u` is a chosen
element; here the signs are arbitrary and `u` is a parameter.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing ComplexConjugate

namespace TauCeti.WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {ι : Type*} [Fintype ι] [DecidableEq ι] {s t : ι → ℤˣ} [DecidableEq (InfinitePlace E)]
  {u : (integralAdeles (𝓞 E) E)ˣ} (hu : star u * u = -1) (ht : t = -s) {𝔪 : Modulus E}
  (h𝔪 : 𝔪.IsConjFree)

/-- **Data modulo `𝔪` under negation of the source**: the antilinear transport `D` along
`x ↦ (x_∞, u⁻¹ x_f)` carries the datum modulo `𝔪` of `Ψ` and `v_P` to the datum modulo `𝔪` of
`r ↦ conj Ψ([u⁻¹] r)` and `v_{conj P}`, where `[u⁻¹]` is the residue of `u⁻¹` and `conj P` has the
conjugate coefficients. -/
theorem negSource_map_modDatum
    (Ψ : (ι → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
    (P : MvPolynomial (InfinitePlace E × ι) ℂ) :
    (W.negSource hu ht).map (W.modDatum h𝔪 Ψ (Fock.polyVector _ P)) =
      W.modDatum h𝔪
        (fun r ↦ conj (Ψ (Ideal.Quotient.mk (completedIdeal E 𝔪.finitePart) ↑u⁻¹ • r)))
        (Fock.polyVector _ (MvPolynomial.map (starRingEnd ℂ) P)) := by
  set D := W.negSource hu ht
  -- Multiplying by `u⁻¹` commutes with multiplying by the indicator of a set of places.
  have hS (T : Set (HeightOneSpectrum (𝓞 E))) (x : ι → 𝔸ᶠ[E]) :
      D.finEquiv (indicatorOne (K := E) T • x) = indicatorOne (K := E) T • D.finEquiv x := by
    rw [negSource_finEquiv_apply, negSource_finEquiv_apply]
    exact smul_comm _ _ _
  -- On the real coordinates, `D` conjugates, and negating the signs conjugates `v_P` into
  -- `v_{conj P}`.
  have h_real : D.realMap (Fock.polyVector _ P) =
      Fock.polyVector _ (MvPolynomial.map (starRingEnd ℂ) P) := by
    refine ReproducingModel.ext fun y ↦ ?_
    rw [CoordChange.realMap_apply, negSource_realEquiv_apply, Fock.conj_polyVector_apply, ht,
      Fock.blockSign_neg]
  -- On the finite coordinates, `D` multiplies by `u⁻¹`, which moves the lift of `Ψ`.
  set L := W.integralBoxResidueLiftRange (n := ι) h𝔪.indicatorOne_support_mul_star_eq_zero
    𝔪.finitePart_ne_bot
  have h_fin (x : ι → 𝔸ᶠ[E]) :
      (L (fun r ↦ conj (Ψ (Ideal.Quotient.mk (completedIdeal E 𝔪.finitePart) ↑u⁻¹ • r))) :
        (ι → 𝔸ᶠ[E]) → ℂ) x = conj ((L Ψ : (ι → 𝔸ᶠ[E]) → ℂ) (D.finEquiv x)) := by
    rw [coe_integralBoxResidueLiftRange, coe_integralBoxResidueLiftRange,
      negSource_finEquiv_apply, integralBoxResidueLift_units_smul]
    simpa only [Pi.star_def, Complex.star_def] using
      congrFun (integralBoxResidueLift_star _ _
        (fun r ↦ Ψ (Ideal.Quotient.mk (completedIdeal E 𝔪.finitePart) ↑u⁻¹ • r))) x
  rw [modDatum_def, modDatum_def, CoordChange.map_realIntegrated, h_real,
    D.map_schrodingerOp (hS _) _ _ (hS _) _ _ h_fin, CoordChange.map_dataVacuum]

end TauCeti.WeilData
