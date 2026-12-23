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
  -- `P` lies over `𝔸¹` via the inclusion `ιB : 𝔾ₘ ⟶ 𝔸¹`, hence so does its representative `g`.
  let ιB : Spec B ⟶ Spec A := Spec.map (CommRingCat.ofHom (algebraMap A B))
  have : P.IsOver (𝟙 (Spec A)) ιB :=
    ⟨(basicOpenIsoSpecAway_hom_SpecMap (R := A) Polynomial.X).trans (Category.comp_id _).symm⟩
  have : g.toRationalMap.IsOver (𝟙 (Spec A)) ιB := hgf ▸ inferInstance
  have hg : (g.hom ≫ ιB) ⟨origin, horg⟩ = origin := by
    rw [(PartialMap.isOver_toRationalMap_iff_of_isSeparated.mp this).over, Category.comp_id,
      Opens.ι_apply]
  unfold ιB at hg
  -- The open subscheme point is represented by a subtype, and points of Spec by primes.
  -- `erw` unfolds those carriers to match composition and the affine spectrum map.
  erw [Scheme.Hom.comp_apply, Spec.map_apply] at hg
  have hrange : origin ∈ Set.range (PrimeSpectrum.comap (algebraMap A B)) :=
    ⟨g.hom ⟨origin, horg⟩, hg⟩
  rw [PrimeSpectrum.localization_away_comap_range
    (Localization.Away (Polynomial.X : Polynomial k)) Polynomial.X] at hrange
  exact hrange (Ideal.subset_span rfl)

end TauCeti.Examples
