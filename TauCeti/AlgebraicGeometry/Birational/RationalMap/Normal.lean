/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.RingTheory.KrullDimension.PID
public import Mathlib.RingTheory.PrincipalIdealDomain
public import TauCeti.AlgebraicGeometry.Birational.PartialIso
public import TauCeti.AlgebraicGeometry.Birational.RationalMap.Over
public import TauCeti.AlgebraicGeometry.Birational.RationalMap.ValuationRing
public import TauCeti.AlgebraicGeometry.Scheme.CodimensionOnePoint
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import TauCeti.AlgebraicGeometry.Birational.RationalMap.PartialIsoOver
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic
import TauCeti.AlgebraicGeometry.Scheme.Stalk.Specializes
import TauCeti.Topology.KrullDimension.Basic
import TauCeti.Topology.NoetherianSpace.ClosedPoints

/-!
# Extension of rational maps and interior isomorphisms across codimension two

Let `X'` and `X` be schemes over a base scheme `S`, with `X'` locally Noetherian, normal, and
integral, and `X` universally closed, locally of finite type, and separated over `S`. By the
valuative criterion of properness, any `S`-rational map `f : X' ⤏ X` extends to a neighbourhood of
every point of `X'` whose local ring is a valuation ring, in particular every point of codimension
one (`AlgebraicGeometry.Scheme.RationalMap.mem_domainOver_of_coheight_eq_one`). Consequently, the
relative maximal representative `f.toPartialMapOver` is defined on an open subscheme
`V' = f.domainOver sX' sX` whose complement has codimension at least two
(`AlgebraicGeometry.Scheme.RationalMap.two_le_coheight_of_notMem_domainOver`), and on a normal
Noetherian surface this indeterminacy locus is a finite set of closed points.

When `f` arises from an `S`-isomorphism `φ : U' ≅ U` between dense opens `U' ⊆ X'` and `U ⊆ X`
and `X'` is also separated over `S`, the inverse `φ⁻¹ : U ⟶ U'` forces the extended morphism
`φExt : V' ⟶ X` to satisfy `φExt⁻¹(U) = U'`, equivalently `φExt⁻¹(X \ U) = V' ∩ (X' \ U')`, and
to restrict to an isomorphism `φExt⁻¹(U) ≅ U` (`exists_extension_of_interiorIso`). This is the
extension lemma used to pull back logarithmic forms between proper normal crossing compactifications
of a common interior (Deligne, *Théorie de Hodge II*, Théorème (3.2.5) (ii); Hacking–Keel,
*Mirror symmetry and cluster algebras*, Remark 2-2).

Finally, the affine example `𝔸¹_k ⤏ 𝔾_{m,k}` over a field `k` confirms that a codimension-one
point (the origin) can lie outside the domain of definition when `UniversallyClosed` is dropped
(`notMem_domain_affineLine_to_gm`).

## Main results

* `AlgebraicGeometry.Scheme.RationalMap.two_le_coheight_of_notMem_domainOver` and
  `AlgebraicGeometry.Scheme.RationalMap.two_le_coheight_of_notMem_domain`: every point outside the
  domain of definition of a rational map from a locally Noetherian normal integral scheme into a
  universally closed, locally of finite type scheme has codimension at least two.
* `AlgebraicGeometry.Scheme.RationalMap.finite_compl_domainOver` and
  `AlgebraicGeometry.Scheme.RationalMap.finite_compl_domain`: on a normal Noetherian surface, the
  indeterminacy locus is finite and consists of closed points.
* `AlgebraicGeometry.Scheme.exists_extension_of_interiorIso`: extension of an interior isomorphism
  `U' ≅ U` to an open `V' ⊆ X'` with codimension-at-least-two complement, preserving the interior
  and its complement.
* `AlgebraicGeometry.Scheme.notMem_domain_affineLine_to_gm`: non-extension counterexample at the
  origin of `𝔸¹_k ⤏ 𝔾_{m,k}`.

## References

* [The Stacks Project, Tag 0BX6](https://stacks.math.columbia.edu/tag/0BX6) (extension from
  valuation rings).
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
@[stacks 0BX6 "relative rational map domain"]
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

/-- Every point outside the extended domain of an `S`-partial isomorphism has codimension at least
two. -/
theorem PartialIso.two_le_coheight_of_notMem_domainOver [IsIntegral X'] [IsLocallyNoetherian X']
    [IsNormalScheme X'] [UniversallyClosed sX] [LocallyOfFiniteType sX]
    (φ : X'.PartialIso X) (hφ : φ.IsOver sX' sX) {x : X'}
    (hx : x ∉ φ.toRationalMap.domainOver sX' sX) :
    2 ≤ Order.coheight x :=
  have := hφ.toRationalMap
  φ.toRationalMap.two_le_coheight_of_notMem_domainOver hx

/-- **Extension of an interior isomorphism across codimension two** (Deligne *Théorie de Hodge II*
(3.2.5) (ii); Hacking–Keel Remark 2-2): given an `S`-isomorphism `e : U' ≅ U` between nonempty
opens of `X'` and `X`, with `X'` locally Noetherian normal integral and separated over `S`, and `X`
universally closed, locally of finite type and separated over `S`, `e` extends to an `S`-morphism
`φExt : V' ⟶ X` on an open `V' ≥ U'` whose complement has codimension at least two, such that
`φExt⁻¹(U) = V'.ι⁻¹(U')`, `φExt⁻¹(X \ U) = V' ∩ (X' \ U')`, and `φExt ∣_ U` is an isomorphism. -/
theorem exists_extension_of_interiorIso [IsIntegral X'] [IsLocallyNoetherian X']
    [IsNormalScheme X'] [IsSeparated sX'] [IrreducibleSpace X] [UniversallyClosed sX]
    [LocallyOfFiniteType sX] [IsSeparated sX] {U' : X'.Opens}
    (hU' : (U' : Set X').Nonempty) {U : X.Opens} (hU : (U : Set X).Nonempty)
    (e : U'.toScheme ≅ U.toScheme) (he : e.hom ≫ U.ι ≫ sX = U'.ι ≫ sX') :
    ∃ (V' : X'.Opens) (hU'V' : U' ≤ V') (φExt : V'.toScheme ⟶ X),
      (∀ x : X', x ∉ V' → 2 ≤ Order.coheight x) ∧
      φExt ≫ sX = V'.ι ≫ sX' ∧
      X'.homOfLE hU'V' ≫ φExt = e.hom ≫ U.ι ∧
      φExt ⁻¹ᵁ U = V'.ι ⁻¹ᵁ U' ∧
      φExt.base ⁻¹' (U : Set X)ᶜ = V'.ι.base ⁻¹' (U' : Set X')ᶜ ∧
      IsIso (φExt ∣_ U) := by
  let φ : X'.PartialIso X :=
    ⟨U', U'.isOpen.dense hU', U, U.isOpen.dense hU, e⟩
  have hφ : φ.IsOver sX' sX := by
    simpa [PartialIso.IsOver, Category.assoc] using he
  have := hφ.toRationalMap
  set P := φ.toRationalMap.toPartialMapOver sX' sX
  have hUV : U' ≤ P.domain := φ.source_le_toPartialMapOver_domain sX' sX hφ
  refine ⟨P.domain, hUV, P.hom, fun x hx ↦ ?_, P.over sX' sX, ?_,
    φ.preimage_target_toPartialMapOver sX' sX hφ,
    φ.preimage_compl_target_toPartialMapOver sX' sX hφ,
    φ.isIso_morphismRestrict_toPartialMapOver sX' sX hφ⟩
  · exact φ.two_le_coheight_of_notMem_domainOver sX' sX hφ
      ((φ.toRationalMap.toPartialMapOver_domain sX' sX) ▸ hx)
  · exact φ.homOfLE_comp_toPartialMapOver_hom sX' sX hφ

end InteriorIso

/-! ### Non-extension counterexample without properness -/

section Counterexample

/-- **Properness cannot be dropped:** on `𝔸¹_k = Spec k[X]` over a field `k`, the origin `(X)`
has codimension one yet lies outside the domain of definition of the rational map `𝔸¹_k ⤏ 𝔾_{m,k}`
induced by the inclusion `D(X) ≅ Spec k[X, X⁻¹]`. -/
theorem notMem_domain_affineLine_to_gm (k : Type u) [Field k] :
    let A := CommRingCat.of (Polynomial k)
    let B := CommRingCat.of (Localization.Away (Polynomial.X : Polynomial k))
    let origin : Spec A :=
      ⟨Ideal.span {Polynomial.X},
        (PrincipalIdealRing.isMaximal_of_irreducible Polynomial.irreducible_X).isPrime⟩
    let U : (Spec A).Opens := PrimeSpectrum.basicOpen (Polynomial.X : Polynomial k)
    let P : (Spec A).PartialMap (Spec B) :=
      ⟨U, U.isOpen.dense ⟨genericPoint (Spec A), by
        rw [genericPoint_eq_bot_of_affine]
        change (⊥ : PrimeSpectrum (Polynomial k)) ∈
          PrimeSpectrum.basicOpen (Polynomial.X : Polynomial k)
        rw [PrimeSpectrum.mem_basicOpen, PrimeSpectrum.asIdeal_bot, Ideal.mem_bot]
        exact Polynomial.X_ne_zero⟩,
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

end Counterexample

end AlgebraicGeometry.Scheme
