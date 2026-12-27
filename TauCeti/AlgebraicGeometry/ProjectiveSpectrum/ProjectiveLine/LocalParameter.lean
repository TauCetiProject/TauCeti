/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Points
public import TauCeti.AlgebraicGeometry.Scheme.Stalk.Subring
import TauCeti.AlgebraicGeometry.AffineScheme.Basic

/-!
# Local parameters on the projective line

Over a domain, at the image of the generic point of the base under the section with
coordinate `a`, the local parameter is `z - a` on the first chart and `z⁻¹ - a` on the second.
The parameters lie in the stalks viewed as subrings of the function field. Over a field
these are the rational points of the two charts, including infinity on the second chart.
-/

public section

open CategoryTheory Polynomial
open scoped AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.projectiveLine

open _root_.AlgebraicGeometry

universe u

variable (K : Type u) [CommRing K] [IsDomain K]

private theorem chart_parameter (i : Fin 2) (a : K) :
    ∃ t : (projectiveLine K).stalkSubring
        (polynomialPoint K (RingHom.id K) i a (⊥ : PrimeSpectrum K)),
      Irreducible t ∧ (∀ s, ¬ IsUnit s ↔ t ∣ s) ∧
      (t : (projectiveLine K).functionField) =
        (projectiveLine K).germToFunctionField (awayι K i ''ᵁ ⊤)
          ((chartSectionsEquiv K i).symm (X - C a)) := by
  let U := awayι K i ''ᵁ ⊤
  let e := chartSectionsEquiv K i
  let hU := isAffineOpen_image_awayι_top K i
  let p : PrimeSpectrum Γ(projectiveLine K, U) :=
    PrimeSpectrum.comap e.toRingHom (PrimeSpectrum.comap (evalRingHom a) ⊥)
  have hp : p.asIdeal = Ideal.span {e.symm (X - C a)} := by
    have hc : Ideal.comap e.toRingHom (Ideal.span {X - C a}) =
        Ideal.map e.symm.toRingHom (Ideal.span {X - C a}) := (Ideal.map_symm e).symm
    dsimp only [p]
    rw [PrimeSpectrum.comap_asIdeal, PrimeSpectrum.comap_asIdeal, PrimeSpectrum.asIdeal_bot,
      ← RingHom.ker_eq_comap_bot, ker_evalRingHom, hc, Ideal.map_span, Set.image_singleton,
      RingEquiv.coe_toRingHom]
  have hpt : polynomialPoint K (RingHom.id K) i a (⊥ : PrimeSpectrum K) = hU.fromSpec p := by
    have he : eval₂RingHom (RingHom.id K) a = evalRingHom a := rfl
    rw [polynomialPoint_def, ← SpecMap_chartSectionsEquiv_fromSpec, he]
    -- The argument has type PrimeSpectrum K, the underlying space of Spec K.
    erw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
  rw [hpt]
  have hx : hU.fromSpec p ∈ U := hU.fromSpec_mem p
  let S : CommRingCat := (projectiveLine K).presheaf.stalk (hU.fromSpec p)
  let := TopCat.Presheaf.algebra_section_stalk (projectiveLine K).presheaf
    (⟨hU.fromSpec p, hx⟩ : U)
  have : IsLocalization.AtPrime S p.asIdeal := hU.isLocalization_stalk' p hx
  let f := e.symm (X - C a)
  have hm : IsLocalRing.maximalIdeal S = Ideal.span {algebraMap Γ(projectiveLine K, U) S f} := by
    have h := IsLocalization.AtPrime.map_eq_maximalIdeal p.asIdeal S
    rw [hp, Ideal.map_span, Set.image_singleton] at h
    exact h.symm
  let E := (projectiveLine K).stalkSubringEquiv (hU.fromSpec p)
  refine ⟨E (algebraMap Γ(projectiveLine K, U) S f), Irreducible.map _ ?_, ?_,
    Scheme.coe_stalkSubringEquiv_germ hx f⟩
  · refine IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal _ ?_ hm
    exact (map_ne_zero_iff _ (IsLocalization.injective S
      p.asIdeal.primeCompl_le_nonZeroDivisors)).mpr
      ((map_ne_zero_iff _ e.symm.injective).mpr (X_sub_C_ne_zero a))
  · intro s
    obtain ⟨x, rfl⟩ := E.surjective s
    rw [isUnit_map_iff, map_dvd_iff, ← Ideal.mem_span_singleton, ← hm,
      IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]

/-- At the generic point of the section with affine coordinate `a` over a domain,
`z - a` is a local parameter. -/
theorem exists_irreducible_coordinateFunction_sub (a : K) :
    ∃ t : (projectiveLine K).stalkSubring
        (polynomialPoint K (RingHom.id K) 0 a (⊥ : PrimeSpectrum K)),
      Irreducible t ∧ (∀ s, ¬ IsUnit s ↔ t ∣ s) ∧
      (t : (projectiveLine K).functionField) =
        coordinateFunction K - algebraMap K (projectiveLine K).functionField a := by
  obtain ⟨t, ht, hm, he⟩ := chart_parameter K 0 a
  refine ⟨t, ht, hm, he.trans ?_⟩
  simp only [map_sub, germToFunctionField_chartSectionsEquiv_symm_C,
    ← functionFieldEquiv_symm_X, functionFieldEquiv_symm_X_eq_coordinateFunction]

/-- At the generic point of the section with reciprocal coordinate `a` over a domain,
`z⁻¹ - a` is a local parameter. In particular `z⁻¹` is a parameter at infinity. -/
theorem exists_irreducible_inv_coordinateFunction_sub (a : K) :
    ∃ t : (projectiveLine K).stalkSubring
        (polynomialPoint K (RingHom.id K) 1 a (⊥ : PrimeSpectrum K)),
      Irreducible t ∧ (∀ s, ¬ IsUnit s ↔ t ∣ s) ∧
      (t : (projectiveLine K).functionField) =
        (coordinateFunction K)⁻¹ - algebraMap K (projectiveLine K).functionField a := by
  obtain ⟨t, ht, hm, he⟩ := chart_parameter K 1 a
  refine ⟨t, ht, hm, he.trans ?_⟩
  simp only [map_sub, germToFunctionField_chartSectionsEquiv_symm_C,
    germToFunctionField_chartSectionsEquiv_one_symm_X]

end TauCeti.AlgebraicGeometry.projectiveLine
