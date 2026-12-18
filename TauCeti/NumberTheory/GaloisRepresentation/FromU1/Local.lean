/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.FiniteLocal
public import TauCeti.NumberTheory.GaloisRepresentation.FromU1
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

/-!
# Characters that come from `U(1)` at a finite place

Let `E` be a CM field, `v` a finite place of `E` with completion `E_v`, and
`ι_v : E_vˣ → 𝔸_{E,f}^×` the embedding of `E_vˣ` as the finite ideles concentrated at `v`. An
embedding `τ` of separable closures `Eˢ → E_vˢ` gives a map `G_{E_v} → G_E`
(`TauCeti.absoluteGaloisGroupMap τ`, read on Mathlib's absolute Galois groups through
`TauCeti.absoluteGaloisGroupRestrictEquiv`). Its image is the decomposition group `D_A` of the
place `A` of `E^alg` above `v` cut out by `τ`, and the image of the inertia subgroup of `G_{E_v}`
is the inertia group `I_A`; these identifications are not formalized here (see the implementation
notes), and the results below are stated for the images. The idele `ι_v(x) / star ι_v(x)` is
supported at `v` and `conj v`, so a character `χ : G_E → C` that comes from `U(1)` for `S`, `I`
(`TauCeti.GaloisRep.IsFromU1`) is trivial on the Artin symbol of `ι_v(x)` in two cases: when
`v ∈ S ∪ conj S`, and when `x` is a unit and `v` lies outside `I ∪ conj I`. As the global Artin
symbol of `ι_v(x)` is the image of the local one, this gives:

* `χ` is trivial on the image of `G_{E_v}` when `v ∈ S ∪ conj S`. Here `χ` is locally constant
  and the local Artin symbols are dense in `G_{E_v}^ab`, so every fibre of `χ` on the image meets
  them.
* `χ` is trivial on the image of the inertia subgroup of `G_{E_v}` when `v ∉ I ∪ conj I`, since
  the elements of inertia represent the Artin symbols of units.

## Main results

* `TauCeti.GaloisRep.IsFromU1.apply_absoluteGaloisGroupMap_eq_one`: for `v ∈ S ∪ conj S`, `χ` is
  trivial on the image of `G_{E_v}` in `G_E`.
* `TauCeti.GaloisRep.IsFromU1.apply_absoluteGaloisGroupMap_eq_one_of_mem_inertiaSubgroup`: for
  `v ∉ I ∪ conj I`, `χ` is trivial on the image of the inertia subgroup of `G_{E_v}`.

## Implementation notes

The decomposition and inertia groups are stated as the images in `G_E` of `G_{E_v}` and of its
inertia subgroup `TauCeti.inertiaSubgroup E_v`, for an arbitrary embedding `τ`: the different `τ`
give the conjugate decomposition groups at the places above `v`. Identifying these images with
the decomposition and inertia groups of the valuation subrings of `E^alg` above `v` (as in
`TauCeti.GaloisRep.inertiaAbove`) is a separate comparison, not made here.

## References

* J. S. Milne, *Class Field Theory*, v4.03, Chapter V, §5.

## Provenance

The two statements follow `New.IsFromU1.eq_one_of_mem_decompGroup` and
`New.IsFromU1.eq_one_of_mem_inertiaAbove` in `grh/src/Lib/ClassField/Global/CMSplittingCharacters`
of grh-lean (https://github.com/lsernau/grh-lean, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC). They are
restated for Tau Ceti's `absoluteGaloisGroupMap` and local inertia subgroups; the proofs are new.
-/

public section

open IsDedekindDomain NumberField
open scoped NumberField.AdeleRing

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

namespace TauCeti.GaloisRep.IsFromU1

open FiniteAdeleRing

variable {C : Type*} [CommMonoid C] {S I : Set (HeightOneSpectrum (𝓞 E))}
  {χ : Field.absoluteGaloisGroup E →* C} {v : HeightOneSpectrum (𝓞 E)}

/-- A character that comes from `U(1)` is trivial on the image in `G_E` of a representative
`σ ∈ G_{E_v}` of the geometric local Artin symbol of `x ∈ E_vˣ`, when `ι_v(x) / star ι_v(x)` is a
unit off `S ∪ conj S` and `≡ 1` at the places of `I` off `S ∪ conj S`. -/
theorem apply_absoluteGaloisGroupMap_eq_one_of_mk_eq_geometricArtinMap (h : IsFromU1 S I χ)
    (τ : SeparableClosure E →ₐ[E] SeparableClosure (v.adicCompletion E))
    {x : (v.adicCompletion E)ˣ}
    (hx : unitsOfAdicCompletion E v x / star (unitsOfAdicCompletion E v x) ∈
      sIntegralUnits (𝓞 E) E (S ∪ HeightOneSpectrum.conjPlace ⁻¹' S))
    (hI : ∀ w ∈ I \ (S ∪ HeightOneSpectrum.conjPlace ⁻¹' S),
      unitsProj E w (unitsOfAdicCompletion E v x / star (unitsOfAdicCompletion E v x)) ∈
        (Valued.v (R := w.adicCompletion E)).valuationSubring.principalUnitGroup)
    {σ : Field.absoluteGaloisGroup (v.adicCompletion E)}
    (hσ : (σ : Field.absoluteGaloisGroupAbelianization (v.adicCompletion E)) =
      ClassFieldTheory.geometricArtinMap (v.adicCompletion E) x) :
    χ ((absoluteGaloisGroupRestrictEquiv E).symm
      (absoluteGaloisGroupMap τ (absoluteGaloisGroupRestrictEquiv _ σ))) = 1 :=
  h.apply_eq_one_of_div_star_mem_of_congr_one hx hI
    (ClassFieldTheory.finiteIdeleArtinMap_unitsOfAdicCompletion_eq_of_mk_eq_geometricArtinMap
      v τ hσ).symm

/-- **A character that comes from `U(1)` is trivial on the decomposition groups above `S`.** For
`v ∈ S ∪ conj S` and an embedding `τ` of separable closures `Eˢ → E_vˢ`, a character `χ` that
comes from `U(1)` for `S`, `I` is trivial on the image of `G_{E_v}` in `G_E`. -/
theorem apply_absoluteGaloisGroupMap_eq_one (h : IsFromU1 S I χ)
    (hv : v ∈ S ∪ HeightOneSpectrum.conjPlace ⁻¹' S)
    (τ : SeparableClosure E →ₐ[E] SeparableClosure (v.adicCompletion E))
    (σ : Field.absoluteGaloisGroup (v.adicCompletion E)) :
    χ ((absoluteGaloisGroupRestrictEquiv E).symm
      (absoluteGaloisGroupMap τ (absoluteGaloisGroupRestrictEquiv _ σ))) = 1 := by
  let f : Field.absoluteGaloisGroup (v.adicCompletion E) → Field.absoluteGaloisGroup E :=
    fun σ ↦ (absoluteGaloisGroupRestrictEquiv E).symm
      (absoluteGaloisGroupMap τ (absoluteGaloisGroupRestrictEquiv _ σ))
  have hf : Continuous f := (absoluteGaloisGroupRestrictEquiv E).symm.continuous.comp
    ((absoluteGaloisGroupMap τ).continuous.comp (absoluteGaloisGroupRestrictEquiv _).continuous)
  -- The fibre `U` of `χ ∘ f` through `σ` is open; its image in `G_{E_v}^ab` is open and nonempty,
  -- so it contains a local Artin symbol `x`, represented by some `σ' ∈ U`.
  have hU := (h.isLocallyConstant.comp_continuous hf).isOpen_fiber (χ (f σ))
  obtain ⟨x, σ', hσ', hx⟩ := (ClassFieldTheory.denseRange_geometricArtinMap _).exists_mem_open
    (QuotientGroup.isOpenMap_coe _ hU) ⟨_, Set.mem_image_of_mem _ (Set.mem_ofPred.mpr rfl)⟩
  rw [Set.mem_ofPred_eq, Function.comp_apply] at hσ'
  rw [← hσ']
  have hsub : ({v, v.conjPlace} : Set _) ⊆ S ∪ HeightOneSpectrum.conjPlace ⁻¹' S :=
    Set.insert_subset hv (Set.singleton_subset_iff.mpr (hv.symm.imp id
      fun h ↦ by rwa [Set.mem_preimage, HeightOneSpectrum.conjPlace_conjPlace]))
  refine h.apply_absoluteGaloisGroupMap_eq_one_of_mk_eq_geometricArtinMap τ
    (sIntegralUnits_mono _ _ hsub (unitsOfAdicCompletion_div_star_mem_sIntegralUnits x))
    (fun w ⟨_, hw⟩ ↦ ?_) hx
  have hw' : w ∉ ({v, v.conjPlace} : Set _) := fun h ↦ hw (hsub h)
  rw [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hw'
  rw [unitsProj_unitsOfAdicCompletion_div_star_of_ne hw'.1 hw'.2]
  exact one_mem _

/-- **A character that comes from `U(1)` is trivial on inertia outside `I ∪ conj I`.** For a place
`v` outside `I ∪ conj I` and an embedding `τ` of separable closures `Eˢ → E_vˢ`, a character `χ`
that comes from `U(1)` for `S`, `I` is trivial on the image in `G_E` of the inertia subgroup of
`G_{E_v}`. -/
theorem apply_absoluteGaloisGroupMap_eq_one_of_mem_inertiaSubgroup (h : IsFromU1 S I χ)
    (hv : v ∉ I ∪ HeightOneSpectrum.conjPlace ⁻¹' I)
    (τ : SeparableClosure E →ₐ[E] SeparableClosure (v.adicCompletion E))
    {σ : Field.absoluteGaloisGroup (v.adicCompletion E)}
    (hσ : σ ∈ inertiaSubgroup (v.adicCompletion E)) :
    χ ((absoluteGaloisGroupRestrictEquiv E).symm
      (absoluteGaloisGroupMap τ (absoluteGaloisGroupRestrictEquiv _ σ))) = 1 := by
  have hσ' : (σ : Field.absoluteGaloisGroupAbelianization (v.adicCompletion E)) ∈
      (unitFiltration _ 0).map (ClassFieldTheory.artinMap _) := by
    rw [ClassFieldTheory.map_artinMap_unitFiltration_zero]
    exact Subgroup.mem_map_of_mem _ hσ
  obtain ⟨u, hu, huσ⟩ := hσ'
  have hval := (v.mem_unitFiltration_zero_adicCompletion_iff).mp (inv_mem hu)
  refine h.apply_absoluteGaloisGroupMap_eq_one_of_mk_eq_geometricArtinMap τ
    (x := u⁻¹) (sIntegralUnits_mono (𝓞 E) E (Set.empty_subset _)
      (by rw [sIntegralUnits_empty]; exact unitsOfAdicCompletion_div_star_mem_integralUnits hval))
    (fun w ⟨hw, _⟩ ↦ ?_) ?_
  · have hc : w ≠ v.conjPlace := by
      rintro rfl
      exact hv (Or.inr hw)
    rw [unitsProj_unitsOfAdicCompletion_div_star_of_ne (by rintro rfl; exact hv (Or.inl hw)) hc]
    exact one_mem _
  · rw [ClassFieldTheory.geometricArtinMap_apply, map_inv, inv_inv, huσ]

end TauCeti.GaloisRep.IsFromU1
