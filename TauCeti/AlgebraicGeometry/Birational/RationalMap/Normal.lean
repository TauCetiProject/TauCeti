/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Birational.RationalMap.Over
public import TauCeti.AlgebraicGeometry.Birational.RationalMap.ValuationRing
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic
import TauCeti.Topology.KrullDimension.Basic
import TauCeti.Topology.NoetherianSpace.ClosedPoints

/-!
# Extension of rational maps and interior isomorphisms across codimension two

Let `X'` and `X` be schemes over a base scheme `S`, with `X'` locally Noetherian, normal, and
integral, and `X` universally closed, locally of finite type, and separated over `S`. By the
existence part of the valuative criterion, any `S`-rational map `f : X' ⤏ X` extends to a
neighbourhood of every point of `X'` whose local ring is a valuation ring, in particular every
point of codimension one (`AlgebraicGeometry.Scheme.RationalMap.mem_domainOver_of_coheight_eq_one`).
The relative maximal representative `f.toPartialMapOver` is therefore defined on an open subscheme
`V' = f.domainOver sX' sX` whose complement has codimension at least two
(`AlgebraicGeometry.Scheme.RationalMap.two_le_coheight_of_notMem_domainOver`), and on a normal
Noetherian surface this indeterminacy locus is a finite set of closed points.

When `f` arises from an `S`-isomorphism `φ : U' ≅ U` between a nonempty (hence dense) open
`U' ⊆ X'` and an open `U ⊆ X`, with `X'` also separated over `S`, the inverse `φ⁻¹ : U ⟶ U'`
forces the extension `φExt : V' ⟶ X` to satisfy `φExt⁻¹(U) = U'`, equivalently
`φExt⁻¹(X \ U) = V' ∩ (X' \ U')`, and to restrict to an isomorphism `φExt⁻¹(U) ≅ U`
(`exists_extension_of_iso_of_nonempty_opens`).
This extension lemma is used to pull back logarithmic forms between proper normal crossing
compactifications of a common interior (Deligne, *Théorie de Hodge II*, Théorème (3.2.5) (ii)
and Hacking–Keel, *Mirror symmetry and cluster algebras*, Remark 2-2).

## Main results

* `AlgebraicGeometry.Scheme.RationalMap.two_le_coheight_of_notMem_domainOver` and
  `AlgebraicGeometry.Scheme.RationalMap.two_le_coheight_of_notMem_domain`: every point outside the
  domain of an `S`-rational map from a locally Noetherian normal integral scheme into a scheme
  universally closed and locally of finite type over `S` has codimension at least two.
* `AlgebraicGeometry.Scheme.RationalMap.finite_compl_domainOver` and
  `AlgebraicGeometry.Scheme.RationalMap.finite_compl_domain`: on a normal Noetherian surface, the
  indeterminacy locus is finite and consists of closed points.
* `AlgebraicGeometry.Scheme.exists_extension_of_iso_of_nonempty_opens`: extension of an isomorphism
  `U' ≅ U` to an open `V' ⊆ X'` with codimension-at-least-two complement, preserving the interior
  and its complement.

## References

* [The Stacks Project, Tag 01KF](https://stacks.math.columbia.edu/tag/01KF) (valuative criterion
  for universal closedness).
* [The Stacks Project, Tag 0BX6](https://stacks.math.columbia.edu/tag/0BX6) (spreading out
  morphisms from local rings).
* [The Stacks Project, Tag 0A1Y](https://stacks.math.columbia.edu/tag/0A1Y) (maximal representative
  of a rational map).
* R. Hartshorne, *Algebraic Geometry*, Theorem II.4.7 and Lemma V.5.1.
* P. Deligne, *Théorie de Hodge II*, Publ. Math. IHÉS 40 (1971), Théorème (3.2.5) (ii).
* P. Hacking, S. Keel, *Mirror symmetry and cluster algebras*, Proc. ICM 2018, Vol. 2, Remark 2-2.
-/

public section

open CategoryTheory Limits Order TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

/-! ### Codimension-at-least-two indeterminacy locus -/

section CodimensionTwo

section DomainOver

variable {X Y S : Scheme.{u}} {sX : X ⟶ S} {sY : Y ⟶ S} [IsIntegral X]
  [UniversallyClosed sY] [LocallyOfFiniteType sY] (f : X ⤏ Y) [f.IsOver sX sY]

/-- Every point whose local ring is a valuation ring lies in the relative domain of definition of
an `S`-rational map into a universally closed, locally of finite type `S`-scheme. -/
theorem RationalMap.mem_domainOver_of_valuationRing (x : X) [ValuationRing (X.presheaf.stalk x)] :
    x ∈ f.domainOver sX sY := by
  obtain ⟨g, hx, hover, hff⟩ :=
    exists_partialMap_of_valuationRing sX sY f.fromFunctionField
      (f.fromFunctionField_comp_over sX sY) x
  have hgf : g.toRationalMap = f :=
    RationalMap.eq_of_fromFunctionField_eq _ _
      (by rw [RationalMap.fromFunctionField_toRationalMap, hff])
  exact RationalMap.mem_domainOver.mpr ⟨g, hover, hx, hgf⟩

section Normal

variable [IsLocallyNoetherian X] [IsNormalScheme X]

/-- Every codimension-one point of a locally Noetherian normal integral scheme lies in the relative
domain of definition of an `S`-rational map into a universally closed, locally of finite type
`S`-scheme. -/
theorem RationalMap.mem_domainOver_of_coheight_eq_one {x : X} (hx : Order.coheight x = 1) :
    x ∈ f.domainOver sX sY :=
  have := IsNormalScheme.isDiscreteValuationRing_stalk x hx
  f.mem_domainOver_of_valuationRing x

/-- Every point outside `f.domainOver sX sY` on a locally Noetherian normal integral scheme has
codimension at least two. -/
theorem RationalMap.two_le_coheight_of_notMem_domainOver {x : X}
    (hx : x ∉ f.domainOver sX sY) : 2 ≤ Order.coheight x :=
  TauCeti.AlgebraicGeometry.Scheme.two_le_coheight_of_notMem (f.dense_domainOver sX sY).nonempty
    (fun _ h ↦ f.mem_domainOver_of_coheight_eq_one h) hx

/-- On a locally Noetherian normal integral scheme of dimension at most two, every indeterminacy
point outside `f.domainOver sX sY` is a closed point. -/
theorem RationalMap.compl_domainOver_subset_closedPoints (hX : topologicalKrullDim X ≤ 2) :
    ((f.domainOver sX sY : Set X)ᶜ) ⊆ closedPoints X := by
  intro x hx
  exact isClosed_singleton_of_topologicalKrullDim_le_of_le_coheight hX
    (f.two_le_coheight_of_notMem_domainOver hx)

omit [IsLocallyNoetherian X] in
/-- On a Noetherian normal integral surface, the complement of `f.domainOver sX sY` is finite. -/
theorem RationalMap.finite_compl_domainOver [IsNoetherian X] (hX : topologicalKrullDim X ≤ 2) :
    ((f.domainOver sX sY : Set X)ᶜ).Finite :=
  (f.domainOver sX sY).isOpen.isClosed_compl.finite_of_subset_closedPoints
    (f.compl_domainOver_subset_closedPoints hX)

end Normal

end DomainOver

section Domain

variable {X Y S : Scheme.{u}} [IsIntegral X]

/-- Every point whose local ring is a valuation ring lies in `f.domain`. -/
theorem RationalMap.mem_domain_of_valuationRing (sX : X ⟶ S) (sY : Y ⟶ S)
    [UniversallyClosed sY] [LocallyOfFiniteType sY] (f : X ⤏ Y) [f.IsOver sX sY] (x : X)
    [ValuationRing (X.presheaf.stalk x)] :
    x ∈ f.domain :=
  f.domainOver_le_domain sX sY (f.mem_domainOver_of_valuationRing x)

section Normal

variable [IsLocallyNoetherian X] [IsNormalScheme X]

/-- Every codimension-one point of a locally Noetherian normal integral scheme lies in
`f.domain`. -/
theorem RationalMap.mem_domain_of_coheight_eq_one (sX : X ⟶ S) (sY : Y ⟶ S)
    [UniversallyClosed sY] [LocallyOfFiniteType sY] (f : X ⤏ Y) [f.IsOver sX sY] {x : X}
    (hx : Order.coheight x = 1) :
    x ∈ f.domain :=
  f.domainOver_le_domain sX sY (f.mem_domainOver_of_coheight_eq_one hx)

/-- Every point outside `f.domain` on a locally Noetherian normal integral scheme has codimension at
least two. -/
theorem RationalMap.two_le_coheight_of_notMem_domain (sX : X ⟶ S) (sY : Y ⟶ S)
    [UniversallyClosed sY] [LocallyOfFiniteType sY] (f : X ⤏ Y) [f.IsOver sX sY] {x : X}
    (hx : x ∉ f.domain) :
    2 ≤ Order.coheight x :=
  f.two_le_coheight_of_notMem_domainOver fun h ↦ hx (f.domainOver_le_domain sX sY h)

/-- On a locally Noetherian normal integral scheme of dimension at most two, every indeterminacy
point outside `f.domain` is a closed point. -/
theorem RationalMap.compl_domain_subset_closedPoints (sX : X ⟶ S) (sY : Y ⟶ S)
    [UniversallyClosed sY] [LocallyOfFiniteType sY] (f : X ⤏ Y) [f.IsOver sX sY]
    (hX : topologicalKrullDim X ≤ 2) :
    ((f.domain : Set X)ᶜ) ⊆ closedPoints X := fun _ hx ↦
  f.compl_domainOver_subset_closedPoints hX fun h ↦ hx (f.domainOver_le_domain sX sY h)

omit [IsLocallyNoetherian X] in
/-- On a Noetherian normal integral surface, the complement of `f.domain` is finite. -/
theorem RationalMap.finite_compl_domain (sX : X ⟶ S) (sY : Y ⟶ S)
    [UniversallyClosed sY] [LocallyOfFiniteType sY] (f : X ⤏ Y) [f.IsOver sX sY]
    [IsNoetherian X] (hX : topologicalKrullDim X ≤ 2) :
    ((f.domain : Set X)ᶜ).Finite :=
  f.domain.isOpen.isClosed_compl.finite_of_subset_closedPoints
    (f.compl_domain_subset_closedPoints sX sY hX)

end Normal

end Domain

end CodimensionTwo

/-! ### Extending partial isomorphisms and interior isomorphisms -/

section InteriorIso

variable {X' X S : Scheme.{u}} (sX' : X' ⟶ S) (sX : X ⟶ S)

/-- **Extension of an interior isomorphism across codimension two** (Deligne *Théorie de Hodge II*
(3.2.5) (ii); Hacking–Keel Remark 2-2): given an `S`-isomorphism `e : U' ≅ U` between a nonempty
open of `X'` and an open of `X`, with `X'` locally Noetherian normal integral and separated over
`S`, and `X` universally closed, locally of finite type and separated over `S`, `e` extends to an
`S`-morphism `φExt : V' ⟶ X` on an open `V' ≥ U'` whose complement has codimension at least two,
such that `φExt⁻¹(U) = V'.ι⁻¹(U')`, `φExt⁻¹(X \ U) = V' ∩ (X' \ U')`, and `φExt ∣_ U` is an
isomorphism. -/
theorem exists_extension_of_iso_of_nonempty_opens [IsIntegral X'] [IsLocallyNoetherian X']
    [IsNormalScheme X'] [IsSeparated sX'] [UniversallyClosed sX]
    [LocallyOfFiniteType sX] [IsSeparated sX] {U' : X'.Opens}
    (hU' : (U' : Set X').Nonempty) {U : X.Opens}
    (e : U'.toScheme ≅ U.toScheme) (he : e.hom ≫ U.ι ≫ sX = U'.ι ≫ sX') :
    ∃ (V' : X'.Opens) (hU'V' : U' ≤ V') (φExt : V'.toScheme ⟶ X),
      (∀ x : X', x ∉ V' → 2 ≤ Order.coheight x) ∧
      φExt ≫ sX = V'.ι ≫ sX' ∧
      X'.homOfLE hU'V' ≫ φExt = e.hom ≫ U.ι ∧
      φExt ⁻¹ᵁ U = V'.ι ⁻¹ᵁ U' ∧
      φExt.base ⁻¹' (U : Set X)ᶜ = V'.ι.base ⁻¹' (U' : Set X')ᶜ ∧
      IsIso (φExt ∣_ U) := by
  -- Only the source `U'` needs to be dense, so `e` is used as an `S`-partial map `X' ⤏ X`.
  let g : X'.PartialMap X := ⟨U', U'.isOpen.dense hU', e.hom ≫ U.ι⟩
  have : g.IsOver sX' sX := ⟨(Category.assoc _ _ _).trans he⟩
  set P := g.toRationalMap.toPartialMapOver sX' sX
  have hUV : U' ≤ P.domain :=
    (g.le_domainOver_toRationalMap sX' sX).trans_eq
      (g.toRationalMap.toPartialMapOver_domain sX' sX).symm
  have hext : X'.homOfLE hUV ≫ P.hom = e.hom ≫ U.ι :=
    g.homOfLE_comp_toPartialMapOver_hom sX' sX rfl hUV
  have hψ : e.inv ≫ U'.ι ≫ sX' = U.ι ≫ sX := by rw [← he, e.inv_hom_id_assoc]
  have hdom := Opens.isDominant_homOfLE g.dense_domain hUV
  refine ⟨P.domain, hUV, P.hom, fun x hx ↦ ?_, P.over sX' sX, hext,
    preimage_eq_of_comp_eq_id sX' sX hUV hdom hψ e.hom_inv_id (P.over sX' sX) hext,
    preimage_compl_eq_of_comp_eq_id sX' sX hUV hdom hψ e.hom_inv_id (P.over sX' sX) hext,
    isIso_morphismRestrict_of_extends_isIso sX' sX hUV hdom (P.over sX' sX) hext⟩
  exact g.toRationalMap.two_le_coheight_of_notMem_domainOver
    ((g.toRationalMap.toPartialMapOver_domain sX' sX) ▸ hx)

end InteriorIso

end AlgebraicGeometry.Scheme
