/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.AlgebraicGeometry.Birational.RationalMap
public import Mathlib.RingTheory.PrincipalIdealDomain
public import TauCeti.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.KrullDimension.PID
import TauCeti.AlgebraicGeometry.Birational.RationalMap.ValuationRing
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic
import TauCeti.AlgebraicGeometry.Scheme.Stalk.Specializes

/-!
# A rational map with codimension-one indeterminacy

The identity on the punctured affine line induces a rational map from the line to the
multiplicative group. The failure to extend at the origin shows that universal closedness
is needed for the codimension-two extension theorem.
-/

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme

universe u

namespace TauCeti.Examples

/-- **Properness cannot be dropped:** on `𝔸¹_k = Spec k[X]` over a field `k`, the origin `(X)`
has codimension one yet lies outside the domain of definition of the rational map `𝔸¹_k ⤏ 𝔾_{m,k}`
induced by the inclusion `D(X) ≅ Spec k[X, X⁻¹]`. -/
theorem coheight_eq_one_and_notMem_domain_affineLine_to_gm (k : Type u) [Field k] :
    let A := CommRingCat.of (Polynomial k)
    let B := CommRingCat.of (Localization.Away (Polynomial.X : Polynomial k))
    let origin : Spec A :=
      ⟨Ideal.span {Polynomial.X},
        (PrincipalIdealRing.isMaximal_of_irreducible Polynomial.irreducible_X).isPrime⟩
    let U : (Spec A).Opens := PrimeSpectrum.basicOpen (Polynomial.X : Polynomial k)
    let P : (Spec A).PartialMap (Spec B) :=
      ⟨U, PrimeSpectrum.dense_basicOpen_of_mem_nonZeroDivisors
        (mem_nonZeroDivisors_of_ne_zero Polynomial.X_ne_zero),
        (basicOpenIsoSpecAway (R := A) Polynomial.X).hom⟩
    Order.coheight origin = 1 ∧ origin ∉ P.toRationalMap.domain := by
  intro A B origin U P
  have hmax : origin.asIdeal.IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible Polynomial.irreducible_X
  refine ⟨by rw [← idealHeight_eq_coheight A origin, IsPrincipalIdealRing.height_eq_one_of_isMaximal
    origin.asIdeal (Polynomial.not_isField k)], fun hmem ↦ ?_⟩
  obtain ⟨g, horg, hgf⟩ := RationalMap.mem_domain.mp hmem
  let ιB : Spec B ⟶ Spec A := Spec.map (CommRingCat.ofHom (algebraMap A B))
  have hgf_ff : g.fromFunctionField ≫ ιB = (Spec A).fromSpecStalk (genericPoint (Spec A)) := by
    have hP : P.toRationalMap.fromFunctionField ≫ ιB =
        (Spec A).fromSpecStalk (genericPoint (Spec A)) := by
      rw [RationalMap.fromFunctionField_toRationalMap, PartialMap.fromFunctionField,
        PartialMap.fromSpecStalkOfMem, Category.assoc,
        basicOpenIsoSpecAway_hom_SpecMap (R := A) Polynomial.X, Opens.fromSpecStalkOfMem_ι]
    rwa [← hgf, RationalMap.fromFunctionField_toRationalMap] at hP
  have hg_loc : g.fromSpecStalkOfMem horg ≫ ιB = (Spec A).fromSpecStalk origin := by
    obtain ⟨φ₁, hφ₁⟩ := Spec.map_surjective (g.fromSpecStalkOfMem horg ≫ ιB)
    obtain ⟨φ₂, hφ₂⟩ := Spec.map_surjective ((Spec A).fromSpecStalk origin)
    have hspec : φ₁ ≫ (Spec A).presheaf.stalkSpecializes (genericPoint_specializes origin) =
        φ₂ ≫ (Spec A).presheaf.stalkSpecializes (genericPoint_specializes origin) := by
      rw [← Spec.map_inj, Spec.map_comp, Spec.map_comp, hφ₁, hφ₂,
        PartialMap.SpecMap_stalkSpecializes_fromSpecStalkOfMem_assoc, hgf_ff,
        SpecMap_stalkSpecializes_fromSpecStalk]
    have hring : φ₁ = φ₂ := CommRingCat.hom_ext (RingHom.ext fun r ↦
      TauCeti.AlgebraicGeometry.Scheme.stalkSpecializes_injective (genericPoint_specializes origin)
        (congrArg (fun h : A ⟶ _ ↦ h r) hspec))
    rw [← hφ₁, ← hφ₂, hring]
  let x0 : Spec ((Spec A).presheaf.stalk origin) := IsLocalRing.closedPoint _
  have hrange : origin ∈ Set.range (PrimeSpectrum.comap (algebraMap A B)) :=
    ⟨g.fromSpecStalkOfMem horg x0,
      (Spec.map_apply (CommRingCat.ofHom (algebraMap A B)) _).symm.trans
        (by rw [← Scheme.Hom.comp_apply, hg_loc, fromSpecStalk_closedPoint])⟩
  rw [PrimeSpectrum.localization_away_comap_range
    (Localization.Away (Polynomial.X : Polynomial k)) Polynomial.X] at hrange
  exact hrange (Ideal.subset_span rfl)

end TauCeti.Examples
