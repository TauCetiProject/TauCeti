/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.BoundedCoefficients
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.Basic

/-!
# Euler products of norm-one pullbacks under inversion

Let `E` be a CM field, `χ` an automorphic character of its norm-one torus and `ψ` the Hecke
character `x ↦ χ(x / conj x)` (`TauCeti.GlobalNumberFields.HeckeCharacter.ofNormOne`).
Conjugation of ideles turns `x / conj x` into its inverse, so the component of `ψ` at the
conjugate place `conj v` is the inverse of the component at `v`, read through the isomorphism
`E_v ≃ E_{conj v}`. Consider a set `D` of finite places such that
* `D` is stable under conjugation, and
* `ψ` is unramified at every place of `D`.

Then the Euler product of `ψ⁻¹` over `D` equals that of `ψ`: inversion exchanges the factors at
`v` and `conj v`, which both occur. The uniformizers at which the components are evaluated may be
chosen independently at each place, conjugate places included. The identity is one of `tprod`
values and makes no convergence claim.

## Main results

* `ContinuousMonoidHom.primeEulerProduct_finiteComponent_inv_ofNormOne`: the Euler product of
  `ψ⁻¹` over a conjugation-stable set of unramified places equals that of `ψ`.

The local input is `ContinuousMonoidHom.finiteComponent_ofNormOne_conjPlace_eq_inv`, which rests on
`IsDedekindDomain.HeightOneSpectrum.complexConj_smul_ofAdicCompletion` (conjugation of a local
idele) and `TauCeti.GlobalNumberFields.ideleDivConj_complexConj_smul`.

## References

* A. Weil, *On a certain type of characters of the idèle-class group of an algebraic
  number-field*, Proc. Int. Symp. Algebraic Number Theory, Tokyo–Nikko (1956).
* The symmetry `New.AutChar.HasWeight.L_inv` in `grh/src/Lib/ClassField/Avatar/HeckeBaseChange.lean`
  of grh-lean at `72fead1` (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026
  Anthropic, PBC), and the local transport identity `New.star_locIdele` at the same revision,
  which `IsDedekindDomain.HeightOneSpectrum.complexConj_smul_ofAdicCompletion` follows.
-/

public section

open IsDedekindDomain NumberField NumberField.IsCMField TauCeti.GlobalNumberFields
  TauCeti.GlobalNumberFields.HeckeCharacter

namespace ContinuousMonoidHom

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

/-- **Inversion symmetry of norm-one Euler products.** Let `ψ` be the pullback of a norm-one
character `χ`, `D` a set of finite places stable under conjugation at each of which `ψ` is
unramified, and `π v` a uniformizer of `E_v` for `v ∈ D`. Then the Euler product over `D` of
`ψ⁻¹`, evaluated at the `π v`, equals that of `ψ`. -/
theorem primeEulerProduct_finiteComponent_inv_ofNormOne
    (χ : normOneIdeles (maximalRealSubfield E) E →ₜ* ℂˣ) (hχ)
    (D : Set (HeightOneSpectrum (𝓞 E))) (hD : HeightOneSpectrum.conjPlace ⁻¹' D = D)
    (hu : ∀ v ∈ D, (ofNormOne χ hχ).conductorExponent v = 0)
    (π : ∀ v : HeightOneSpectrum (𝓞 E), (v.adicCompletion E)ˣ)
    (hπ : ∀ v ∈ D, TauCeti.IsUniformizer (v.adicCompletion E) (π v)) (s : ℂ) :
    TauCeti.primeEulerProduct
      (D.indicator fun v ↦ (((ofNormOne χ hχ)⁻¹.finiteComponent v (π v) : ℂˣ) : ℂ)) s =
    TauCeti.primeEulerProduct
      (D.indicator fun v ↦ (((ofNormOne χ hχ).finiteComponent v (π v) : ℂˣ) : ℂ)) s := by
  set ψ := ofNormOne χ hχ
  have hinv : Function.Involutive (HeightOneSpectrum.conjPlace (E := E)) :=
    HeightOneSpectrum.conjPlace_conjPlace
  rw [TauCeti.primeEulerProduct_def, TauCeti.primeEulerProduct_def,
    ← (Function.Involutive.toPerm _ hinv).tprod_eq (f := fun v ↦
      (1 - D.indicator (fun v ↦ ((ψ.finiteComponent v (π v) : ℂˣ) : ℂ)) v /
        (Ideal.absNorm v.asIdeal : ℂ) ^ s)⁻¹)]
  refine tprod_congr fun v ↦ ?_
  have hmem : v.conjPlace ∈ D ↔ v ∈ D := by rw [← Set.mem_preimage, hD]
  rw [Function.Involutive.coe_toPerm, HeightOneSpectrum.absNorm_asIdeal_conjPlace]
  by_cases hv : v ∈ D
  · have hvc := hmem.mpr hv
    rw [Set.indicator_of_mem hv, Set.indicator_of_mem hvc, finiteComponent_inv_apply]
    let c := v.adicCompletionCongr v.conjPlace (complexConj E).toRingEquiv v.valuation_conjPlace
    have hc : TauCeti.IsUniformizer (v.conjPlace.adicCompletion E)
        (Units.map c.toMonoidHom (π v)) := by
      rw [v.conjPlace.isUniformizer_iff_valued_eq_exp_neg_one, Units.coe_map]
      exact (HeightOneSpectrum.valued_adicCompletionCongr _ _).trans
        (v.isUniformizer_iff_valued_eq_exp_neg_one.mp (hπ v hv))
    rw [← finiteComponent_ofNormOne_conjPlace_eq_inv,
      ψ.finiteComponent_eq_of_isUniformizer (hu _ hvc) (hπ _ hvc) hc]
  · rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem (hmem.not.mpr hv)]

end ContinuousMonoidHom
