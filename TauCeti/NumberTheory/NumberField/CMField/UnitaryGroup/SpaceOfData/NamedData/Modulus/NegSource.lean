/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.NamedData.Modulus
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ProductsAndTransport.Neg
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.NamedData.Products

/-!
# Data modulo an ideal under negation of the source

Let `E` be a CM field with Weil data `W`, `s` and `t = -s` signs on `ι`, `u` a unit of `Ô` with
`conj u · u = -1`, and `D` the antilinear transport along `x ↦ (x_∞, u⁻¹ x_f)` from data of the
signs `s` to data of the signs `t` (`TauCeti.WeilData.negSource`). For a conjugation-free modulus
`𝔪`, `D` carries the datum modulo `𝔪` (`TauCeti.WeilData.modDatum`) of a function `Ψ` of residues
and a Fock vector `v` to the datum of `Ψ′(r) = conj Ψ([u⁻¹] r)` and the transported Fock vector
`D_∞ v` (`TauCeti.WeilData.CoordChange.realMap`). For a polynomial vector, `D_∞ v_P = v_{conj P}`,
where `conj P` has the conjugate coefficients.

On the real coordinates `D` leaves the argument unchanged and conjugates the value of a Fock vector,
`(D_∞ v)(y) = conj (v(y))`, and negating the signs turns `conj ∘ v_P` into `v_{conj P}`
(`TauCeti.Fock.conj_polyVector_apply`). On the finite coordinates `D` transforms the lift of `Ψ`
into `x ↦ conj ((lift Ψ)(u⁻¹ • x))`; since `u⁻¹` keeps the box of the support of `𝔪`, this is the
lift of `Ψ′` (`TauCeti.integralBoxResidueLift_map_mulVec` for the scalar matrix `u⁻¹`, and
`TauCeti.integralBoxResidueLift_star`). So the named operators are related by
`TauCeti.WeilData.CoordChange.map_schrodingerOp`.

## Main results

* `TauCeti.WeilData.negSource_map_modDatum`: `D (v ⊗ (lift Ψ · vac)) = D_∞ v ⊗ (lift Ψ′ · vac)`.
* `TauCeti.WeilData.negSource_realMap_polyVector`: `D_∞ v_P = v_{conj P}`.

## Attribution

Adapted from `New.map_negSource_modDatum` in `grh/src/Lib/Weil/DualPair/KernelLaws.lean` of
grh-lean (https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207,
Apache 2.0, Copyright 2026 Anthropic, PBC). There the signs are those of a pair, the Fock vector is
a polynomial vector and `u` is a chosen element; here the signs and the Fock vector are arbitrary
and `u` is a parameter.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField TauCeti.GlobalNumberFields Matrix
open scoped NumberField.AdeleRing ComplexConjugate

namespace TauCeti.WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {ι : Type*} [Fintype ι] [DecidableEq ι] {s t : ι → ℤˣ} [DecidableEq (InfinitePlace E)]
  {u : (integralAdeles (𝓞 E) E)ˣ} (hu : star u * u = -1) (ht : t = -s) {𝔪 : Modulus E}
  (h𝔪 : 𝔪.IsConjFree)

/-- The real part of the negation of the source carries the polynomial vector `v_P` of the signs
`s` to the polynomial vector `v_{conj P}` of the signs `t = -s`, where `conj P` has the conjugate
coefficients. -/
theorem negSource_realMap_polyVector (P : MvPolynomial (InfinitePlace E × ι) ℂ) :
    (W.negSource hu ht).realMap (Fock.polyVector _ P) =
      Fock.polyVector _ (MvPolynomial.map (starRingEnd ℂ) P) := by
  refine ReproducingModel.ext fun y ↦ ?_
  rw [CoordChange.realMap_apply, negSource_realEquiv_apply, Fock.conj_polyVector_apply, ht,
    Fock.blockSign_neg]

/-- **Data modulo `𝔪` under negation of the source**: for a conjugation-free modulus `𝔪`, the
antilinear transport `D` along `x ↦ (x_∞, u⁻¹ x_f)` carries the datum modulo `𝔪` of `Ψ` and a Fock
vector `v` to the datum modulo `𝔪` of `r ↦ conj Ψ([u⁻¹] r)` and `D_∞ v`, where `[u⁻¹]` is the
residue of `u⁻¹` and `D_∞` is the real part of `D`. -/
theorem negSource_map_modDatum
    (Ψ : (ι → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) s)) :
    (W.negSource hu ht).map (W.modDatum h𝔪 Ψ v) =
      W.modDatum h𝔪
        (fun r ↦ conj (Ψ (Ideal.Quotient.mk (completedIdeal E 𝔪.finitePart) ↑u⁻¹ • r)))
        ((W.negSource hu ht).realMap v) := by
  set D := W.negSource hu ht
  -- Multiplying by `u⁻¹` commutes with multiplying by the indicator of a set of places.
  have hS (T : Set (HeightOneSpectrum (𝓞 E))) (x : ι → 𝔸ᶠ[E]) :
      D.finEquiv (indicatorOne (K := E) T • x) = indicatorOne (K := E) T • D.finEquiv x := by
    rw [negSource_finEquiv_apply, negSource_finEquiv_apply]
    exact smul_comm _ _ _
  -- The scalar matrix `u⁻¹` acts on finite adelic vectors and on residues as `u⁻¹`.
  have h_val (x : ι → 𝔸ᶠ[E]) : (GeneralLinearGroup.scalar ι u⁻¹ :
      Matrix ι ι (integralAdeles (𝓞 E) E)).map (integralAdeles (𝓞 E) E).val.toRingHom *ᵥ x =
        u⁻¹ • x := by
    rw [GeneralLinearGroup.coe_scalar, scalar_apply, diagonal_map (map_zero _),
      diagonal_const_mulVec, Units.smul_def, Subalgebra.smul_def, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, Subalgebra.coe_val]
  have h_mk (r : ι → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) :
      (GeneralLinearGroup.scalar ι u⁻¹ : Matrix ι ι (integralAdeles (𝓞 E) E)).map
          (Ideal.Quotient.mk (completedIdeal E 𝔪.finitePart)) *ᵥ r =
        Ideal.Quotient.mk (completedIdeal E 𝔪.finitePart) ↑u⁻¹ • r := by
    rw [GeneralLinearGroup.coe_scalar, scalar_apply, diagonal_map (map_zero _),
      diagonal_const_mulVec]
  -- On the finite coordinates, `D` multiplies by `u⁻¹`, which moves the lift of `Ψ`.
  set L := W.integralBoxResidueLiftRange (n := ι) h𝔪.indicatorOne_support_mul_star_eq_zero
    𝔪.finitePart_ne_bot
  have h_fin (x : ι → 𝔸ᶠ[E]) :
      (L (fun r ↦ conj (Ψ (Ideal.Quotient.mk (completedIdeal E 𝔪.finitePart) ↑u⁻¹ • r))) :
        (ι → 𝔸ᶠ[E]) → ℂ) x = conj ((L Ψ : (ι → 𝔸ᶠ[E]) → ℂ) (D.finEquiv x)) := by
    rw [coe_integralBoxResidueLiftRange, coe_integralBoxResidueLiftRange, negSource_finEquiv_apply,
      ← h_val, integralBoxResidueLift_map_mulVec]
    simpa only [h_mk, Pi.star_def, Complex.star_def] using
      congrFun (integralBoxResidueLift_star _ _
        (fun r ↦ Ψ (Ideal.Quotient.mk (completedIdeal E 𝔪.finitePart) ↑u⁻¹ • r))) x
  rw [modDatum_def, modDatum_def, CoordChange.map_realIntegrated,
    D.map_schrodingerOp (hS _) _ _ (hS _) _ _ h_fin, CoordChange.map_dataVacuum]

end TauCeti.WeilData
