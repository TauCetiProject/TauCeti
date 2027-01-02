/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Noetherian
public import TauCeti.AlgebraicGeometry.Quotient.FiniteGroup.Glued.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Finite.SurjectiveDescent
import TauCeti.AlgebraicGeometry.Restrict
import TauCeti.RingTheory.Invariant.FiniteType

/-!
# Glued finite group quotients over a base

Let a finite group `G` act on a scheme `X` over a base `S`, that is, through automorphisms that
preserve the structure morphism `f : X ⟶ S`. The glued quotient `X/G` is a scheme over `S` through
the descent `TauCeti.InvariantQuotient.desc σ f hf : X/G ⟶ S` of `f`. This file describes that
morphism on charts, and deduces that it is locally of finite type, or finite, when `f` is and `S` is
locally Noetherian.

The quotient is covered by the charts `Spec Γ(X, U)ᴳ` of invariant affine opens `U` contained in
`f ⁻¹(V)` for an affine open `V` of `S`. The pullback of functions `Γ(S, V) → Γ(X, U)` takes values
in the invariants, and on such a chart the morphism to `S` is the spectrum of the resulting map to
`Γ(X, U)ᴳ`. By Noether's finiteness theorem, this map is of finite type if `Γ(S, V)` is Noetherian
and `Γ(X, U)` is of finite type over it.

## Main definitions

* `TauCeti.InvariantQuotient.appLEFixedPoints`: pullback of functions along an invariant morphism,
  as a map to the invariant sections.

## Main results

* `TauCeti.InvariantQuotient.exists_mem_opensRange_chartι_le_preimage`: the charts of the invariant
  affine opens lying over affine opens of the base cover `X/G`.
* `TauCeti.InvariantQuotient.desc_of_forall_le_preimage`: a property local on the source holds for
  `X/G ⟶ S` if it holds on these charts.
* `TauCeti.InvariantQuotient.chartι_desc_of_le`: the morphism `X/G ⟶ S` on charts.
* `TauCeti.InvariantQuotient.locallyOfFiniteType_desc`: over a locally Noetherian base, the quotient
  of a scheme locally of finite type is locally of finite type.
* `TauCeti.InvariantQuotient.isFinite_desc`: over a locally Noetherian base, the quotient of a
  finite scheme is finite.

## References

* M. Demazure and A. Grothendieck, *Schémas en groupes (SGA 3)*, Exposé V, §1.
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

namespace TauCeti.InvariantQuotient

universe u v

variable {X S : Scheme.{u}} {G : Type v} [Group G] {σ : G →* Aut X}

/-- Pullback of functions along a `G`-invariant morphism `f : X ⟶ S`, from an open `V` of `S` to
an invariant open `U` of `X` lying over it, as a map to the invariant sections over `U`. -/
noncomputable def appLEFixedPoints (f : X ⟶ S) (hf : ∀ g : G, (σ g).asIso.hom ≫ f = f)
    {U : X.Opens} (hU : U.IsInvariant σ) {V : S.Opens} (e : U ≤ f ⁻¹ᵁ V) :
    letI := Scheme.sectionsMulSemiringAction σ hU
    Γ(S, V) →+* FixedPoints.subring Γ(X, U) G :=
  letI := Scheme.sectionsMulSemiringAction σ hU
  (f.appLE V U e).hom.codRestrict _ fun a g ↦ by
    rw [Scheme.sectionsMulSemiringAction_smul_def, ← CommRingCat.comp_apply,
      Scheme.Hom.appLE_comp_appLE]
    simp only [hf]

/-- The section underlying `appLEFixedPoints` is the pullback of functions. -/
@[simp]
lemma coe_appLEFixedPoints (f : X ⟶ S) (hf : ∀ g : G, (σ g).asIso.hom ≫ f = f)
    {U : X.Opens} (hU : U.IsInvariant σ) {V : S.Opens} (e : U ≤ f ⁻¹ᵁ V) (a : Γ(S, V)) :
    letI := Scheme.sectionsMulSemiringAction σ hU
    (appLEFixedPoints f hf hU e a : Γ(X, U)) = f.appLE V U e a :=
  (rfl)

/-- `appLEFixedPoints` followed by the inclusion of the invariant sections is the pullback of
functions. -/
@[reassoc]
lemma ofHom_appLEFixedPoints_comp_algebraMap (f : X ⟶ S) (hf : ∀ g : G, (σ g).asIso.hom ≫ f = f)
    {U : X.Opens} (hU : U.IsInvariant σ) {V : S.Opens} (e : U ≤ f ⁻¹ᵁ V) :
    letI := Scheme.sectionsMulSemiringAction σ hU
    CommRingCat.ofHom (appLEFixedPoints f hf hU e) ≫
      CommRingCat.ofHom (algebraMap (FixedPoints.subring Γ(X, U) G) Γ(X, U)) = f.appLE V U e := by
  ext a
  exact coe_appLEFixedPoints f hf hU e a

/-- The sections over `U`, with the algebra structures given by `f` over the functions on `V` and
over the invariant sections, form a scalar tower. -/
lemma isScalarTower_appLEFixedPoints (f : X ⟶ S) (hf : ∀ g : G, (σ g).asIso.hom ≫ f = f)
    {U : X.Opens} (hU : U.IsInvariant σ) {V : S.Opens} (e : U ≤ f ⁻¹ᵁ V) :
    letI := Scheme.sectionsMulSemiringAction σ hU
    letI := (f.appLE V U e).hom.toAlgebra
    letI := (appLEFixedPoints f hf hU e).toAlgebra
    IsScalarTower Γ(S, V) (FixedPoints.subring Γ(X, U) G) Γ(X, U) :=
  letI := Scheme.sectionsMulSemiringAction σ hU
  letI := (f.appLE V U e).hom.toAlgebra
  letI := (appLEFixedPoints f hf hU e).toAlgebra
  .of_algebraMap_eq fun a ↦ (coe_appLEFixedPoints f hf hU e a).symm

variable [Finite G]

/-- The charts of the invariant affine opens lying over affine opens of `S` cover the glued
quotient, even when the invariant affine opens do not cover `X`. -/
lemma exists_mem_opensRange_chartι_le_preimage (f : X ⟶ S)
    (hf : ∀ g : G, (σ g).asIso.hom ≫ f = f) (y : quotient σ) :
    ∃ (U : InvariantAffineOpens σ) (V : S.Opens),
      IsAffineOpen V ∧ y ∈ (chartι σ U).opensRange ∧ U.val ≤ f ⁻¹ᵁ V := by
  obtain ⟨U, z, rfl⟩ := chartι_jointly_surjective y
  let := Scheme.sectionsMulSemiringAction σ U.property.2
  obtain ⟨p, rfl⟩ := Surjective.surj (f := AffineInvariantQuotient.projection Γ(X, U.val) G) z
  obtain ⟨V, hV, hx, -⟩ := exists_isAffineOpen_mem_and_subset
    (TopologicalSpace.Opens.mem_top (f (U.property.1.fromSpec p)))
  obtain ⟨r, hr, hrV⟩ := exists_basicOpen_le U (W := f ⁻¹ᵁ V)
    (Scheme.Opens.isInvariant_iff.mpr fun g ↦ by rw [← Scheme.Hom.comp_preimage, hf g])
    (U.property.1.range_fromSpec.le ⟨p, rfl⟩) hx
  rw [← U.coe_basicOpen r] at hr hrV
  let := Scheme.sectionsMulSemiringAction σ (U.basicOpen r).property.2
  obtain ⟨p', hp'⟩ := (U.basicOpen r).property.1.range_fromSpec.ge hr
  refine ⟨U.basicOpen r, V, hV,
    ⟨AffineInvariantQuotient.projection Γ(X, (U.basicOpen r).val) G p', ?_⟩, hrV⟩
  rw [← chartDiagram_map_chartι (homOfLE (U.basicOpen_le r)), Scheme.Hom.comp_apply,
    chartDiagram_map_projection_apply]
  congr 2
  apply U.property.1.fromSpec.isOpenEmbedding.injective
  rw [← hp', U.property.1.map_fromSpec_apply (U.basicOpen r).property.1]

/-- A property of morphisms which is local on the source holds for `X/G ⟶ S` as soon as it holds on
the charts of the invariant affine opens lying over affine opens of `S`. -/
theorem desc_of_forall_le_preimage {P : MorphismProperty Scheme.{u}} [IsZariskiLocalAtSource P]
    (f : X ⟶ S) (hf : ∀ g : G, (σ g).asIso.hom ≫ f = f)
    (h : ∀ (U : InvariantAffineOpens σ) (V : S.Opens), IsAffineOpen V → U.val ≤ f ⁻¹ᵁ V →
      P (chartι σ U ≫ desc σ f hf)) : P (desc σ f hf) := by
  refine IsZariskiLocalAtSource.of_forall_exists_ι_comp fun y ↦ ?_
  obtain ⟨U, V, hV, hy, e⟩ := exists_mem_opensRange_chartι_le_preimage f hf y
  refine ⟨(chartι σ U).opensRange, hy, ?_⟩
  rw [← Scheme.Hom.isoOpensRange_inv_comp_assoc]
  exact IsZariskiLocalAtSource.comp (h U V hV e) _

/-- On the chart of an invariant affine open `U` lying over an affine open `V` of `S`, the morphism
`X/G ⟶ S` is the spectrum of the pullback of functions `Γ(S, V) → Γ(X, U)ᴳ`. -/
@[reassoc]
lemma chartι_desc_of_le (f : X ⟶ S) (hf : ∀ g : G, (σ g).asIso.hom ≫ f = f)
    (U : InvariantAffineOpens σ) {V : S.Opens} (hV : IsAffineOpen V) (e : U.val ≤ f ⁻¹ᵁ V) :
    chartι σ U ≫ desc σ f hf =
      Spec.map (CommRingCat.ofHom (appLEFixedPoints f hf U.property.2 e)) ≫ hV.fromSpec := by
  let := Scheme.sectionsMulSemiringAction σ U.property.2
  rw [chartι_desc]
  apply AffineInvariantQuotient.hom_ext_of_finite (A := Γ(X, U.val)) (G := G)
  rw [AffineInvariantQuotient.projection_descOfFinite, AffineInvariantQuotient.projection_def,
    ← Spec.map_comp_assoc, ofHom_appLEFixedPoints_comp_algebraMap,
    IsAffineOpen.SpecMap_appLE_fromSpec f hV U.property.1 e]

section Noetherian

variable [IsLocallyNoetherian S] (f : X ⟶ S) [LocallyOfFiniteType f]
  (hf : ∀ g : G, (σ g).asIso.hom ≫ f = f)

/-- **Noether's finiteness theorem on charts.** If `X` is locally of finite type over a locally
Noetherian scheme `S`, then the invariant sections over an invariant affine open `U` lying over an
affine open `V` of `S` are of finite type over `Γ(S, V)`. -/
theorem finiteType_appLEFixedPoints (U : InvariantAffineOpens σ) {V : S.Opens}
    (hV : IsAffineOpen V) (e : U.val ≤ f ⁻¹ᵁ V) :
    (appLEFixedPoints f hf U.property.2 e).FiniteType := by
  let := Scheme.sectionsMulSemiringAction σ U.property.2
  have := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  let := (f.appLE V U.val e).hom.toAlgebra
  let := (appLEFixedPoints f hf U.property.2 e).toAlgebra
  have := isScalarTower_appLEFixedPoints f hf U.property.2 e
  have : Algebra.FiniteType Γ(S, V) Γ(X, U.val) := f.finiteType_appLE hV U.property.1 e
  exact Algebra.IsInvariant.finiteType Γ(S, V) _ Γ(X, U.val) G

/-- **Noether's finiteness theorem for schemes.** Let a finite group act on a scheme `X` locally of
finite type over a locally Noetherian scheme `S`, by automorphisms over `S`. Then the glued quotient
is locally of finite type over `S`. As the charts always cover the glued quotient, the invariant
affine opens need not cover `X`. -/
theorem locallyOfFiniteType_desc : LocallyOfFiniteType (desc σ f hf) := by
  have : IsZariskiLocalAtSource @LocallyOfFiniteType :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.FiniteType)
  refine desc_of_forall_le_preimage f hf fun U V hV e ↦ ?_
  rw [chartι_desc_of_le f hf U hV e]
  have : LocallyOfFiniteType
      (Spec.map (CommRingCat.ofHom (appLEFixedPoints f hf U.property.2 e))) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2
      (finiteType_appLEFixedPoints f hf U hV e)
  infer_instance

omit [LocallyOfFiniteType f] in
/-- **The quotient of a finite scheme over a locally Noetherian base is finite.** If a finite group
acts on a scheme `X` finite over a locally Noetherian scheme `S`, by automorphisms over `S`, then
the glued quotient is finite over `S`. -/
theorem isFinite_desc [IsFinite f] : IsFinite (desc σ f hf) := by
  have hσ : HasInvariantAffineCover σ := hasInvariantAffineCover_of_isAffineHom f hf
  have := isAffineHom_desc f hf
  have := locallyOfFiniteType_desc f hf
  have : IsIntegralHom (projection σ hσ ≫ desc σ f hf) := by
    rw [projection_desc]
    infer_instance
  exact .of_surjective_of_isIntegralHom_comp (projection σ hσ) _

end Noetherian

end TauCeti.InvariantQuotient
