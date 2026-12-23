/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.CompletionsAt
public import TauCeti.NumberTheory.NumberField.Global.Adeles.NormalizedHaar
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.MeasureTheory.Measure.Haar.DistribChar
import TauCeti.MeasureTheory.Measure.Haar.DistribChar.NormedField
import TauCeti.NumberTheory.LocalField.Haar.AdicCompletion

/-!
# The Haar character of the completions at finitely many places

Let `E` be a CM field, `S` a finite set of finite places of `E`, `T = S ∪ conj S`, and
`E_T = ∏_{w ∈ T} E_w` the product of the completions
(`NumberField.IsCMField.CompletionsAt E S`). A unit `u` of `E_T` scales its additive Haar measure
by `∏_{w ∈ T} ‖u_w‖`. Hence a finite idele whose components off `T` have norm one scales the Haar
measures of `E_T` and of the finite adeles `𝔸_f` by the same factor, and an element `x` of `E` that
is a unit at every finite place off `T` scales the Haar measure of `E_T` by `|N_{E/ℚ}(x)|⁻¹`, by the
product formula.

## Main results

* `NumberField.IsCMField.CompletionsAt.distribHaarChar_eq_distribHaarChar_equivPi`: the Haar
  character of `E_T` is that of the product `∏_{w ∈ T} E_w`.
* `NumberField.IsCMField.CompletionsAt.distribHaarChar_eq_finprod_nnnorm`: the Haar character of a
  unit `u` of `E_T` is `∏_{w ∈ T} ‖u_w‖`.
* `NumberField.IsCMField.CompletionsAt.distribHaarChar_map_restrict`: for a finite idele `a` with
  `‖a_w‖ = 1` at every place `w` off `T`, the restriction of `a` to `T` has the Haar character of
  `a`.
* `NumberField.IsCMField.CompletionsAt.coe_distribHaarChar_algebraMap`: for `x ∈ Eˣ` with
  `‖x‖_w = 1` at every finite place `w` off `T`, the Haar character of `x` on `E_T` is
  `|N_{E/ℚ}(x)|⁻¹`.

## Attribution

Adapted from `New.Floors.IntegralPlace.modulus_evalPlaces_rpow_half` in
`src/New/Spanning/MainTerm/GlobalToLocal.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC; descended from https://github.com/lsernau/grh-lean). There the
modulus of the place structure on `E_T` at an element `x` with `x` and `x⁻¹` integral off `T` is
computed through generalised indices, as the inverse square of `∏_v ‖Φ_v x‖` over the infinite
places; here it is the Haar character of `E_T`, computed from the norms of the components and the
product formula, and the norm hypothesis is stated at the places off `T`.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum MeasureTheory NumberField TauCeti
open scoped NNReal NumberField.AdeleRing

namespace NumberField.IsCMField.CompletionsAt

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {S : Finset (HeightOneSpectrum (𝓞 E))}

/-- The index set `T = S ∪ conj S` of the components of `E_T` is finite. -/
instance : Finite ↥(conjClosure S) :=
  (finite_conjClosure S).to_subtype

/-- The Haar character of a unit `u` of `E_T` is the Haar character of its image in the product
`∏_{w ∈ T} E_w`. -/
theorem distribHaarChar_eq_distribHaarChar_equivPi (u : (CompletionsAt E S)ˣ) :
    distribHaarChar (CompletionsAt E S) u =
      distribHaarChar (∀ w : ↥(conjClosure S), w.val.adicCompletion E)
        (Units.map (equivPi S).toMonoidHom u) :=
  (continuousAddEquivPi S).distribHaarChar_eq u _ fun x ↦ by
    simp [Units.smul_def, coe_continuousAddEquivPi]

/-- The Haar character of a unit `u` of `E_T` is the product of the norms `‖u_w‖` of its
components at the places `w ∈ T`. -/
theorem distribHaarChar_eq_finprod_nnnorm (u : (CompletionsAt E S)ˣ) :
    distribHaarChar (CompletionsAt E S) u =
      ∏ᶠ w : ↥(conjClosure S), ‖(u : CompletionsAt E S) w‖₊ := by
  have := Fintype.ofFinite ↥(conjClosure S)
  rw [distribHaarChar_eq_distribHaarChar_equivPi, distribHaarChar_pi_eq_prod_nnnorm
    (fun w : ↥(conjClosure S) ↦ w.val.distribHaarChar_adicCompletion_eq_nnnorm (K := E)),
    finprod_eq_prod_of_fintype]
  simp

/-- Let `a` be a finite idele whose components at the places off `T` have norm `1`. Then its
restriction to `E_T` scales the Haar measure of `E_T` by the same factor as `a` scales the Haar
measure of the finite adeles. -/
theorem distribHaarChar_map_restrict (a : 𝔸ᶠ[E]ˣ)
    (ha : ∀ w ∉ conjClosure S, ‖(a : 𝔸ᶠ[E]) w‖ = 1) :
    distribHaarChar (CompletionsAt E S) (Units.map (restrict S : 𝔸ᶠ[E] →* CompletionsAt E S) a) =
      distribHaarChar 𝔸ᶠ[E] a := by
  simp only [distribHaarChar_eq_finprod_nnnorm, Units.coe_map, MonoidHom.coe_ofClass,
    restrict_apply, GlobalNumberFields.distribHaarChar_finiteAdeleRing]
  exact finprod_comp_eq_of_injective Subtype.val_injective (fun w ↦ ‖(a : 𝔸ᶠ[E]) w‖₊)
    fun w hw ↦ NNReal.coe_eq_one.1 (ha w (by simpa using hw))

/-- Let `x` be a nonzero element of `E` with `‖x‖_w = 1` at every finite place `w` off `T`. Then
`x` scales the Haar measure of `E_T` by `|N_{E/ℚ}(x)|⁻¹`. -/
theorem coe_distribHaarChar_algebraMap (x : Eˣ)
    (hx : ∀ w ∉ conjClosure S, ‖algebraMap E (w.adicCompletion E) x‖ = 1) :
    (distribHaarChar (CompletionsAt E S)
        (Units.map (algebraMap E (CompletionsAt E S) : E →* CompletionsAt E S) x) : ℝ) =
      |(Algebra.norm ℚ (x : E) : ℝ)|⁻¹ := by
  have h : Units.map (algebraMap E (CompletionsAt E S) : E →* CompletionsAt E S) x =
      Units.map (restrict S : 𝔸ᶠ[E] →* CompletionsAt E S)
        (FiniteAdeleRing.unitEmbedding (𝓞 E) E x) :=
    Units.ext (algebraMap_def (x : E))
  rw [h, distribHaarChar_map_restrict _ fun w hw ↦ by
      simpa [HeightOneSpectrum.algebraMap_adicCompletion] using hx w hw,
    GlobalNumberFields.coe_distribHaarChar_unitEmbedding]

end NumberField.IsCMField.CompletionsAt
