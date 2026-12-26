/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Points
public import TauCeti.AlgebraicGeometry.Scheme.Stalk.Subring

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
      Irreducible t ∧ (t : (projectiveLine K).functionField) =
        (projectiveLine K).germToFunctionField (awayι K i ''ᵁ ⊤)
          ((chartSectionsEquiv K i).symm (X - C a)) := by
  let U := awayι K i ''ᵁ ⊤
  let e := chartSectionsEquiv K i
  let hU := isAffineOpen_image_awayι_top K i
  let p : PrimeSpectrum Γ(projectiveLine K, U) :=
    Spec.map (CommRingCat.ofHom e.toRingHom)
      (Spec.map (CommRingCat.ofHom (eval₂RingHom (RingHom.id K) a)) (⊥ : PrimeSpectrum K))
  have hp : p.asIdeal = Ideal.span {e.symm (X - C a)} := by
    change Ideal.comap (e : Γ(projectiveLine K, U) →+* K[X])
      (RingHom.ker (evalRingHom a)) = _
    rw [ker_evalRingHom,
      ← Ideal.map_symm e, Ideal.map_span, Set.image_singleton]
    rfl
  rw [polynomialPoint_def, ← SpecMap_chartSectionsEquiv_fromSpec]
  change ∃ t : (projectiveLine K).stalkSubring (hU.fromSpec p), _
  have hx : hU.fromSpec p ∈ U := by
    change hU.fromSpec p ∈ (U : Set (projectiveLine K))
    rw [← hU.range_fromSpec]
    exact Set.mem_range_self p
  let S : CommRingCat := (projectiveLine K).presheaf.stalk (hU.fromSpec p)
  let := TopCat.Presheaf.algebra_section_stalk (projectiveLine K).presheaf
    (⟨hU.fromSpec p, hx⟩ : U)
  have : IsLocalization.AtPrime S p.asIdeal := hU.isLocalization_stalk' p hx
  let f := e.symm (X - C a)
  refine ⟨(projectiveLine K).stalkSubringEquiv _ (algebraMap Γ(projectiveLine K, U) S f),
    Irreducible.map _ ?_, ?_⟩
  · apply IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal
    · exact (map_ne_zero_iff _ (IsLocalization.injective S
        p.asIdeal.primeCompl_le_nonZeroDivisors)).mpr
        ((map_ne_zero_iff _ e.symm.injective).mpr (X_sub_C_ne_zero a))
    · have h := IsLocalization.AtPrime.map_eq_maximalIdeal p.asIdeal S
      rw [hp, Ideal.map_span, Set.image_singleton] at h
      exact h.symm
  · exact Scheme.coe_stalkSubringEquiv_germ hx f

private theorem germ_constant (i : Fin 2) (a : K) :
    (projectiveLine K).germToFunctionField (awayι K i ''ᵁ ⊤)
        ((chartSectionsEquiv K i).symm (C a)) =
      algebraMap K (projectiveLine K).functionField a := by
  rw [Scheme.algebraMap_functionField_eq_baseRingToFunctionField,
    Scheme.baseRingToFunctionField_eq_comp_appLE K _ (awayι K i ''ᵁ ⊤), RingHom.comp_apply]
  congr 1
  rw [RingEquiv.symm_apply_eq, CommRingCat.comp_apply, chartSectionsEquiv_appLE,
    Iso.inv_hom_id_apply]

/-- At the generic point of the section with affine coordinate `a` over a domain,
`z - a` is a local parameter. -/
theorem exists_irreducible_coordinateFunction_sub (a : K) :
    ∃ t : (projectiveLine K).stalkSubring
        (polynomialPoint K (RingHom.id K) 0 a (⊥ : PrimeSpectrum K)),
      Irreducible t ∧ (t : (projectiveLine K).functionField) =
        coordinateFunction K - algebraMap K (projectiveLine K).functionField a := by
  obtain ⟨t, ht, he⟩ := chart_parameter K 0 a
  refine ⟨t, ht, he.trans ?_⟩
  rw [map_sub, map_sub, germ_constant, ← functionFieldEquiv_symm_X_eq_coordinateFunction,
    functionFieldEquiv_symm_X]

/-- At the generic point of the section with reciprocal coordinate `a` over a domain,
`z⁻¹ - a` is a local parameter. In particular `z⁻¹` is a parameter at infinity. -/
theorem exists_irreducible_inv_coordinateFunction_sub (a : K) :
    ∃ t : (projectiveLine K).stalkSubring
        (polynomialPoint K (RingHom.id K) 1 a (⊥ : PrimeSpectrum K)),
      Irreducible t ∧ (t : (projectiveLine K).functionField) =
        (coordinateFunction K)⁻¹ - algebraMap K (projectiveLine K).functionField a := by
  obtain ⟨t, ht, he⟩ := chart_parameter K 1 a
  refine ⟨t, ht, he.trans ?_⟩
  rw [map_sub, map_sub, germ_constant, chartSectionsEquiv_symm_X_eq_affineCoordinate,
    ← germToFunctionField_affineCoordinate_one]
  congr 1
  exact TopCat.Presheaf.germ_res_apply (projectiveLine K).presheaf
    (eqToHom (image_awayι_top K 1)) _ _ _

end TauCeti.AlgebraicGeometry.projectiveLine
