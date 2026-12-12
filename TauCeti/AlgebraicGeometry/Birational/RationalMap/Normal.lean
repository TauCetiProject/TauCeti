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
restricts to an isomorphism `φExt⁻¹(U) ≅ U` (`preimage_eq_of_comp_eq_id`,
`isIso_morphismRestrict_of_isIso`, `exists_extension_of_interiorIso`). This is the geometric
extension lemma used to pull back logarithmic forms between proper normal crossing compactifications
of a common interior (Deligne, *Théorie de Hodge II*, Théorème (3.2.5) (ii); Hacking–Keel,
*Mirror symmetry and cluster algebras*, Remark 2-2). When both `X'` and `X` are integral and
separated over `S`, a birational map restricts to an isomorphism between the preimages of the two
maximal domains (`PartialIso.isoOnPreimageDomainOver`).

Finally, the affine example `𝔸¹_k ⤏ 𝔾_{m,k}` over a field `k` confirms that a codimension-one
point (the origin) can lie outside the domain of definition when `UniversallyClosed` is dropped
(`notMem_domain_affineLine_to_gm`).

## Main results

* `AlgebraicGeometry.Scheme.preimage_eq_of_comp_eq_id` and
  `AlgebraicGeometry.Scheme.preimage_compl_eq_of_comp_eq_id`: pure separatedness characterization
  of the preimage of `U` and its complement under an extension `φExt : V' ⟶ X` of a section `φ`
  with a left inverse `ψ : U ⟶ U'`.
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
* `AlgebraicGeometry.Scheme.PartialIso.isoOnPreimageDomainOver`: two-sided open isomorphism of a
  partial isomorphism between integral schemes separated over `S`.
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

/-! ### Preimage of the interior under a separated extension -/

section PreimageInterior

variable {X' X S : Scheme.{u}} (sX' : X' ⟶ S) (sX : X ⟶ S) [IsSeparated sX']

/-- If `φExt : V' ⟶ X` extends `φ : U' ⟶ U` along `U' ≤ V'`, then `V'.ι⁻¹(U') ≤ φExt⁻¹(U)`. -/
theorem le_preimage_of_homOfLE_comp_eq {U' V' : X'.Opens} (hU'V' : U' ≤ V') {U : X.Opens}
    {φ : U'.toScheme ⟶ U.toScheme} {φExt : V'.toScheme ⟶ X}
    (hext : X'.homOfLE hU'V' ≫ φExt = φ ≫ U.ι) :
    V'.ι ⁻¹ᵁ U' ≤ φExt ⁻¹ᵁ U := by
  intro x hx
  let u : U'.toScheme := ⟨V'.ι x, hx⟩
  have hx' : (X'.homOfLE hU'V') u = x := V'.ι.isOpenEmbedding.injective
    ((Scheme.Hom.comp_apply (X'.homOfLE hU'V') V'.ι u).symm.trans (by rw [Scheme.homOfLE_ι]; rfl))
  have hmem : (X'.homOfLE hU'V' ≫ φExt) u ∈ (U : Set X) := by
    rw [hext, Scheme.Hom.comp_apply]; exact (φ u).property
  have hmem' : φExt x ∈ (U : Set X) := by rw [← hx', ← Scheme.Hom.comp_apply]; exact hmem
  exact hmem'

/-- Inclusion from `U'` into `φExt⁻¹(U)` induced by an extension `φExt : V' ⟶ X` of
`φ : U' ⟶ U`. -/
private noncomputable def liftToPreimage {U' V' : X'.Opens} (hU'V' : U' ≤ V') {U : X.Opens}
    {φ : U'.toScheme ⟶ U.toScheme} {φExt : V'.toScheme ⟶ X}
    (hext : X'.homOfLE hU'V' ≫ φExt = φ ≫ U.ι) :
    U'.toScheme ⟶ (φExt ⁻¹ᵁ U).toScheme :=
  IsOpenImmersion.lift (φExt ⁻¹ᵁ U).ι (X'.homOfLE hU'V') fun _ ⟨u, hu⟩ ↦ by
    have hmem : V'.ι ((X'.homOfLE hU'V') u) ∈ (U' : Set X') := by
      have : (X'.homOfLE hU'V' ≫ V'.ι) u = U'.ι u := by rw [Scheme.homOfLE_ι]
      rw [← Scheme.Hom.comp_apply, this]
      exact u.property
    have hle := le_preimage_of_homOfLE_comp_eq hU'V' hext hmem
    rw [← hu]
    exact ⟨⟨(X'.homOfLE hU'V') u, hle⟩, rfl⟩

@[reassoc (attr := simp)]
private theorem liftToPreimage_comp_ι {U' V' : X'.Opens} (hU'V' : U' ≤ V') {U : X.Opens}
    {φ : U'.toScheme ⟶ U.toScheme} {φExt : V'.toScheme ⟶ X}
    (hext : X'.homOfLE hU'V' ≫ φExt = φ ≫ U.ι) :
    liftToPreimage hU'V' hext ≫ (φExt ⁻¹ᵁ U).ι = X'.homOfLE hU'V' :=
  IsOpenImmersion.lift_fac _ _ _

@[reassoc]
private theorem liftToPreimage_comp_morphismRestrict {U' V' : X'.Opens} (hU'V' : U' ≤ V')
    {U : X.Opens} {φ : U'.toScheme ⟶ U.toScheme} {φExt : V'.toScheme ⟶ X}
    (hext : X'.homOfLE hU'V' ≫ φExt = φ ≫ U.ι) :
    liftToPreimage hU'V' hext ≫ (φExt ∣_ U) = φ := by
  rw [← cancel_mono U.ι, Category.assoc, morphismRestrict_ι,
    liftToPreimage_comp_ι_assoc, hext]

private theorem isDominant_liftToPreimage {U' V' : X'.Opens} (hU' : (U' : Set X').Nonempty)
    (hU'V' : U' ≤ V') [IrreducibleSpace V'.toScheme] {U : X.Opens}
    {φ : U'.toScheme ⟶ U.toScheme} {φExt : V'.toScheme ⟶ X}
    (hext : X'.homOfLE hU'V' ≫ φExt = φ ≫ U.ι) :
    IsDominant (liftToPreimage hU'V' hext) := by
  have hirr : PreirreducibleSpace (φExt ⁻¹ᵁ U).toScheme :=
    Subtype.preirreducibleSpace
      (PreirreducibleSpace.isPreirreducible_univ.open_subset
        (φExt ⁻¹ᵁ U).isOpen (Set.subset_univ _))
  have hrange : Set.range (liftToPreimage hU'V' hext).base =
      (φExt ⁻¹ᵁ U).ι.base ⁻¹' Set.range (X'.homOfLE hU'V').base := by
    ext w
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨u, by rw [← Scheme.Hom.comp_apply, liftToPreimage_comp_ι]⟩
    · rintro ⟨u, hu⟩
      refine ⟨u, (φExt ⁻¹ᵁ U).ι.isOpenEmbedding.injective ?_⟩
      rw [← Scheme.Hom.comp_apply, liftToPreimage_comp_ι]
      exact hu
  have hopen : IsOpen (Set.range (liftToPreimage hU'V' hext).base) := by
    rw [hrange]
    exact (X'.homOfLE hU'V').isOpenEmbedding.isOpen_range.preimage
      (φExt ⁻¹ᵁ U).ι.continuous
  obtain ⟨u, hu⟩ := hU'
  have hne : (Set.range (liftToPreimage hU'V' hext).base).Nonempty :=
    ⟨(liftToPreimage hU'V' hext) ⟨u, hu⟩, ⟨⟨u, hu⟩, rfl⟩⟩
  exact ⟨hopen.dense hne⟩

/-- **Left-inverse compatibility on the preimage of `U`:** if `φExt : V' ⟶ X` extends `φ : U' ⟶ U`
and `ψ : U ⟶ U'` is an `S`-morphism satisfying `φ ≫ ψ = 𝟙 U'`, then `(φExt ∣_ U) ≫ ψ ≫ U'.ι`
equals the inclusion `(φExt ⁻¹ᵁ U).ι ≫ V'.ι` into `X'`. -/
theorem morphismRestrict_comp_eq_ι {U' V' : X'.Opens} (hU' : (U' : Set X').Nonempty)
    (hU'V' : U' ≤ V') [IsReduced V'.toScheme] [IrreducibleSpace V'.toScheme] {U : X.Opens}
    {φ : U'.toScheme ⟶ U.toScheme} {ψ : U.toScheme ⟶ U'.toScheme}
    (hψ : ψ ≫ U'.ι ≫ sX' = U.ι ≫ sX) (hφψ : φ ≫ ψ = 𝟙 U'.toScheme)
    {φExt : V'.toScheme ⟶ X} (hφExt : φExt ≫ sX = V'.ι ≫ sX')
    (hext : X'.homOfLE hU'V' ≫ φExt = φ ≫ U.ι) :
    (φExt ∣_ U) ≫ ψ ≫ U'.ι = (φExt ⁻¹ᵁ U).ι ≫ V'.ι := by
  have := isReduced_of_isOpenImmersion (φExt ⁻¹ᵁ U).ι
  have := isDominant_liftToPreimage hU' hU'V' hext
  refine ext_of_isDominant_of_isSeparated sX' ?_ (liftToPreimage hU'V' hext) ?_
  · rw [Category.assoc, Category.assoc, hψ, ← Category.assoc (φExt ∣_ U), morphismRestrict_ι,
      Category.assoc, hφExt, Category.assoc]
  · rw [liftToPreimage_comp_morphismRestrict_assoc, reassoc_of% hφψ,
      liftToPreimage_comp_ι_assoc, Scheme.homOfLE_ι]

/-- **Preimage of the interior under a separated extension:** under the hypotheses of
`morphismRestrict_comp_eq_id`, no point of `V' \ U'` can map into `U`, so
`φExt⁻¹(U) = V'.ι⁻¹(U')`. -/
theorem preimage_eq_of_comp_eq_id {U' V' : X'.Opens} (hU' : (U' : Set X').Nonempty)
    (hU'V' : U' ≤ V') [IsReduced V'.toScheme] [IrreducibleSpace V'.toScheme] {U : X.Opens}
    {φ : U'.toScheme ⟶ U.toScheme} {ψ : U.toScheme ⟶ U'.toScheme}
    (hψ : ψ ≫ U'.ι ≫ sX' = U.ι ≫ sX) (hφψ : φ ≫ ψ = 𝟙 U'.toScheme)
    {φExt : V'.toScheme ⟶ X} (hφExt : φExt ≫ sX = V'.ι ≫ sX')
    (hext : X'.homOfLE hU'V' ≫ φExt = φ ≫ U.ι) :
    φExt ⁻¹ᵁ U = V'.ι ⁻¹ᵁ U' := by
  refine le_antisymm (fun w hw ↦ ?_) (le_preimage_of_homOfLE_comp_eq hU'V' hext)
  let w' : (φExt ⁻¹ᵁ U).toScheme := ⟨w, hw⟩
  have hpt := congrArg (fun f : (φExt ⁻¹ᵁ U).toScheme ⟶ X' ↦ f w')
    (morphismRestrict_comp_eq_ι sX' sX hU' hU'V' hψ hφψ hφExt hext)
  have hmem : V'.ι ((φExt ⁻¹ᵁ U).ι w') ∈ (U' : Set X') := by
    rw [← Scheme.Hom.comp_apply, ← hpt, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
    exact (ψ ((φExt ∣_ U) w')).property
  exact hmem

/-- **Preimage of the boundary under a separated extension:** `φExt⁻¹(X \ U) = V' ∩ (X' \ U')`. -/
theorem preimage_compl_eq_of_comp_eq_id {U' V' : X'.Opens} (hU' : (U' : Set X').Nonempty)
    (hU'V' : U' ≤ V') [IsReduced V'.toScheme] [IrreducibleSpace V'.toScheme] {U : X.Opens}
    {φ : U'.toScheme ⟶ U.toScheme} {ψ : U.toScheme ⟶ U'.toScheme}
    (hψ : ψ ≫ U'.ι ≫ sX' = U.ι ≫ sX) (hφψ : φ ≫ ψ = 𝟙 U'.toScheme)
    {φExt : V'.toScheme ⟶ X} (hφExt : φExt ≫ sX = V'.ι ≫ sX')
    (hext : X'.homOfLE hU'V' ≫ φExt = φ ≫ U.ι) :
    φExt.base ⁻¹' (U : Set X)ᶜ = V'.ι.base ⁻¹' (U' : Set X')ᶜ := by
  rw [Set.preimage_compl, Set.preimage_compl]
  congr 1
  exact congrArg SetLike.coe (preimage_eq_of_comp_eq_id sX' sX hU' hU'V' hψ hφψ hφExt hext)

/-- The canonical isomorphism `U' ≅ φExt⁻¹(U)` induced by `preimage_eq_of_comp_eq_id`. -/
noncomputable def isoPreimageOfCompEqId {U' V' : X'.Opens} (hU' : (U' : Set X').Nonempty)
    (hU'V' : U' ≤ V') [IsReduced V'.toScheme] [IrreducibleSpace V'.toScheme] {U : X.Opens}
    {φ : U'.toScheme ⟶ U.toScheme} {ψ : U.toScheme ⟶ U'.toScheme}
    (hψ : ψ ≫ U'.ι ≫ sX' = U.ι ≫ sX) (hφψ : φ ≫ ψ = 𝟙 U'.toScheme)
    {φExt : V'.toScheme ⟶ X} (hφExt : φExt ≫ sX = V'.ι ≫ sX')
    (hext : X'.homOfLE hU'V' ≫ φExt = φ ≫ U.ι) :
    U'.toScheme ≅ (φExt ⁻¹ᵁ U).toScheme :=
  IsOpenImmersion.isoOfRangeEq (X'.homOfLE hU'V') (φExt ⁻¹ᵁ U).ι (by
    have hpre := preimage_eq_of_comp_eq_id sX' sX hU' hU'V' hψ hφψ hφExt hext
    ext v
    constructor
    · rintro ⟨u, rfl⟩
      have hu : V'.ι ((X'.homOfLE hU'V') u) ∈ (U' : Set X') := by
        have : (X'.homOfLE hU'V' ≫ V'.ι) u = U'.ι u := by rw [Scheme.homOfLE_ι]
        rw [← Scheme.Hom.comp_apply, this]
        exact u.property
      have hv : (X'.homOfLE hU'V') u ∈ V'.ι ⁻¹ᵁ U' := hu
      exact ⟨⟨(X'.homOfLE hU'V') u, hpre ▸ hv⟩, rfl⟩
    · rintro ⟨w, rfl⟩
      have hw : (φExt ⁻¹ᵁ U).ι w ∈ V'.ι ⁻¹ᵁ U' := hpre ▸ w.property
      let u : U'.toScheme := ⟨V'.ι ((φExt ⁻¹ᵁ U).ι w), hw⟩
      refine ⟨u, V'.ι.isOpenEmbedding.injective ?_⟩
      have : (X'.homOfLE hU'V' ≫ V'.ι) u = U'.ι u := by rw [Scheme.homOfLE_ι]
      rw [← Scheme.Hom.comp_apply, this]
      rfl)

@[reassoc (attr := simp)]
theorem isoPreimageOfCompEqId_hom_comp_ι {U' V' : X'.Opens} (hU' : (U' : Set X').Nonempty)
    (hU'V' : U' ≤ V') [IsReduced V'.toScheme] [IrreducibleSpace V'.toScheme] {U : X.Opens}
    {φ : U'.toScheme ⟶ U.toScheme} {ψ : U.toScheme ⟶ U'.toScheme}
    (hψ : ψ ≫ U'.ι ≫ sX' = U.ι ≫ sX) (hφψ : φ ≫ ψ = 𝟙 U'.toScheme)
    {φExt : V'.toScheme ⟶ X} (hφExt : φExt ≫ sX = V'.ι ≫ sX')
    (hext : X'.homOfLE hU'V' ≫ φExt = φ ≫ U.ι) :
    (isoPreimageOfCompEqId sX' sX hU' hU'V' hψ hφψ hφExt hext).hom ≫ (φExt ⁻¹ᵁ U).ι =
      X'.homOfLE hU'V' :=
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

@[reassoc (attr := simp)]
theorem isoPreimageOfCompEqId_hom_comp_morphismRestrict {U' V' : X'.Opens}
    (hU' : (U' : Set X').Nonempty) (hU'V' : U' ≤ V') [IsReduced V'.toScheme]
    [IrreducibleSpace V'.toScheme] {U : X.Opens} {φ : U'.toScheme ⟶ U.toScheme}
    {ψ : U.toScheme ⟶ U'.toScheme} (hψ : ψ ≫ U'.ι ≫ sX' = U.ι ≫ sX)
    (hφψ : φ ≫ ψ = 𝟙 U'.toScheme) {φExt : V'.toScheme ⟶ X} (hφExt : φExt ≫ sX = V'.ι ≫ sX')
    (hext : X'.homOfLE hU'V' ≫ φExt = φ ≫ U.ι) :
    (isoPreimageOfCompEqId sX' sX hU' hU'V' hψ hφψ hφExt hext).hom ≫ (φExt ∣_ U) = φ := by
  rw [← cancel_mono U.ι, Category.assoc, morphismRestrict_ι,
    isoPreimageOfCompEqId_hom_comp_ι_assoc, hext]

/-- If `φ : U' ⟶ U` is an isomorphism, then `φExt ∣_ U : φExt⁻¹(U) ⟶ U` is an isomorphism. -/
theorem isIso_morphismRestrict_of_isIso {U' V' : X'.Opens} (hU' : (U' : Set X').Nonempty)
    (hU'V' : U' ≤ V') [IsReduced V'.toScheme] [IrreducibleSpace V'.toScheme] {U : X.Opens}
    {φ : U'.toScheme ⟶ U.toScheme} [IsIso φ]
    {φExt : V'.toScheme ⟶ X} (hφExt : φExt ≫ sX = V'.ι ≫ sX')
    (hext : X'.homOfLE hU'V' ≫ φExt = φ ≫ U.ι) :
    IsIso (φExt ∣_ U) := by
  have hψ : inv φ ≫ U'.ι ≫ sX' = U.ι ≫ sX := by
    rw [IsIso.inv_comp_eq, ← Category.assoc, ← hext, Category.assoc, hφExt, Scheme.homOfLE_ι_assoc]
  let e := isoPreimageOfCompEqId sX' sX hU' hU'V' hψ (IsIso.hom_inv_id φ) hφExt hext
  have h : φExt ∣_ U = e.inv ≫ φ := by
    rw [← isoPreimageOfCompEqId_hom_comp_morphismRestrict sX' sX hU' hU'V' hψ
      (IsIso.hom_inv_id φ) hφExt hext, Iso.inv_hom_id_assoc]
  rw [h]
  infer_instance

end PreimageInterior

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
    (hx : x ∉ f.domainOver sX sY) : 2 ≤ Order.coheight x := by
  have h0 : Order.coheight x ≠ 0 := by
    intro h
    have he := Scheme.eq_genericPoint_of_isMax (Order.coheight_eq_zero.mp h)
    obtain ⟨g, _, rfl⟩ := f.exists_partialMap_over sX sY
    have hgen := (g.le_domainOver_toRationalMap sX sY) g.genericPoint_mem_domain
    exact hx (he ▸ hgen)
  have h1 : Order.coheight x ≠ 1 := fun h ↦ hx (f.mem_domainOver_of_coheight_eq_one h)
  contrapose! h1
  have hle : Order.coheight x ≤ 1 := Order.le_of_lt_add_one h1
  exact le_antisymm hle (Order.one_le_iff_ne_zero.mpr h0)

/-- On a locally Noetherian normal integral scheme of dimension at most two, every indeterminacy
point outside `f.domainOver sX sY` is a closed point. -/
theorem RationalMap.compl_domainOver_subset_closedPoints (hX : topologicalKrullDim X ≤ 2) :
    ((f.domainOver sX sY : Set X)ᶜ) ⊆ closedPoints X := by
  intro x hx
  have hdim (z : X) : Order.coheight z ≤ (2 : ℕ) :=
    WithBot.coe_le_coe.mp ((coheight_le_topologicalKrullDim z).trans hX)
  exact isClosed_singleton_of_forall_coheight_le_of_coheight_eq hdim
    (le_antisymm (hdim x) (f.two_le_coheight_of_notMem_domainOver hx))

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

/-- The source of an `S`-partial isomorphism is contained in `φ.toRationalMap.domainOver sX' sX`. -/
theorem PartialIso.source_le_domainOver (φ : X'.PartialIso X) (hφ : φ.IsOver sX' sX) :
    φ.source ≤ φ.toRationalMap.domainOver sX' sX :=
  have : φ.toPartialMap.IsOver sX' sX := ⟨(Category.assoc _ _ _).trans hφ⟩
  φ.toPartialMap.le_domainOver_toRationalMap sX' sX

/-- Every point outside the extended domain of an `S`-partial isomorphism has codimension at least
two. -/
theorem PartialIso.two_le_coheight_of_notMem_domainOver [IsIntegral X'] [IsLocallyNoetherian X']
    [IsNormalScheme X'] [UniversallyClosed sX] [LocallyOfFiniteType sX]
    (φ : X'.PartialIso X) (hφ : φ.IsOver sX' sX) {x : X'}
    (hx : x ∉ φ.toRationalMap.domainOver sX' sX) :
    2 ≤ Order.coheight x :=
  have := hφ.toRationalMap
  φ.toRationalMap.two_le_coheight_of_notMem_domainOver hx

/-- The preimage of `φ.target` under the maximal extension of an `S`-partial isomorphism `φ` is
`φ.source`. -/
theorem PartialIso.preimage_target_toPartialMapOver [IsIntegral X'] [IsSeparated sX']
    [IsSeparated sX] (φ : X'.PartialIso X) (hφ : φ.IsOver sX' sX)
    [φ.toRationalMap.IsOver sX' sX] :
    (φ.toRationalMap.toPartialMapOver sX' sX).hom ⁻¹ᵁ φ.target =
      (φ.toRationalMap.toPartialMapOver sX' sX).domain.ι ⁻¹ᵁ φ.source := by
  have : φ.toPartialMap.IsOver sX' sX := ⟨(Category.assoc _ _ _).trans hφ⟩
  set P := φ.toRationalMap.toPartialMapOver sX' sX
  have := isIntegral_of_isOpenImmersion P.domain.ι
  have hUV : φ.source ≤ P.domain :=
    (φ.source_le_domainOver sX' sX hφ).trans_eq
      (φ.toRationalMap.toPartialMapOver_domain sX' sX).symm
  have hext : X'.homOfLE hUV ≫ P.hom = φ.iso.hom ≫ φ.target.ι :=
    (φ.toPartialMap.hom_eq_homOfLE_comp_toPartialMapOver sX' sX rfl hUV).symm
  exact preimage_eq_of_comp_eq_id sX' sX φ.dense_source.nonempty hUV hφ.symm φ.iso.hom_inv_id
    (P.over sX' sX) hext

/-- The preimage of the complement of `φ.target` under the maximal extension of `φ` is the
complement of `φ.source` inside the maximal domain. -/
theorem PartialIso.preimage_compl_target_toPartialMapOver [IsIntegral X'] [IsSeparated sX']
    [IsSeparated sX] (φ : X'.PartialIso X) (hφ : φ.IsOver sX' sX)
    [φ.toRationalMap.IsOver sX' sX] :
    (φ.toRationalMap.toPartialMapOver sX' sX).hom.base ⁻¹' (φ.target : Set X)ᶜ =
      (φ.toRationalMap.toPartialMapOver sX' sX).domain.ι.base ⁻¹' (φ.source : Set X')ᶜ := by
  rw [Set.preimage_compl, Set.preimage_compl]
  congr 1
  exact congrArg SetLike.coe (φ.preimage_target_toPartialMapOver sX' sX hφ)

/-- The maximal extension of an `S`-partial isomorphism `φ` restricts to an isomorphism over
`φ.target`. -/
theorem PartialIso.isIso_morphismRestrict_toPartialMapOver [IsIntegral X'] [IsSeparated sX']
    [IsSeparated sX] (φ : X'.PartialIso X) (hφ : φ.IsOver sX' sX)
    [φ.toRationalMap.IsOver sX' sX] :
    IsIso ((φ.toRationalMap.toPartialMapOver sX' sX).hom ∣_ φ.target) := by
  have : φ.toPartialMap.IsOver sX' sX := ⟨(Category.assoc _ _ _).trans hφ⟩
  set P := φ.toRationalMap.toPartialMapOver sX' sX
  have := isIntegral_of_isOpenImmersion P.domain.ι
  have hUV : φ.source ≤ P.domain :=
    (φ.source_le_domainOver sX' sX hφ).trans_eq
      (φ.toRationalMap.toPartialMapOver_domain sX' sX).symm
  have hext : X'.homOfLE hUV ≫ P.hom = φ.iso.hom ≫ φ.target.ι :=
    (φ.toPartialMap.hom_eq_homOfLE_comp_toPartialMapOver sX' sX rfl hUV).symm
  exact isIso_morphismRestrict_of_isIso sX' sX φ.dense_source.nonempty hUV (P.over sX' sX) hext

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
  have : φ.toPartialMap.IsOver sX' sX := ⟨(Category.assoc _ _ _).trans hφ⟩
  set P := φ.toRationalMap.toPartialMapOver sX' sX
  have hUV : U' ≤ P.domain :=
    (φ.source_le_domainOver sX' sX hφ).trans_eq
      (φ.toRationalMap.toPartialMapOver_domain sX' sX).symm
  refine ⟨P.domain, hUV, P.hom, fun x hx ↦ ?_, P.over sX' sX, ?_,
    φ.preimage_target_toPartialMapOver sX' sX hφ,
    φ.preimage_compl_target_toPartialMapOver sX' sX hφ,
    φ.isIso_morphismRestrict_toPartialMapOver sX' sX hφ⟩
  · exact φ.two_le_coheight_of_notMem_domainOver sX' sX hφ
      ((φ.toRationalMap.toPartialMapOver_domain sX' sX) ▸ hx)
  · exact (φ.toPartialMap.hom_eq_homOfLE_comp_toPartialMapOver sX' sX rfl hUV).symm

end InteriorIso

section TwoSided

variable {X' X S : Scheme.{u}} (sX' : X' ⟶ S) (sX : X ⟶ S)
  [IsIntegral X'] [IsSeparated sX'] [IsIntegral X] [IsSeparated sX]

private theorem restriction_comp_eq_of_partialIso (φ : X'.PartialIso X) (hφ : φ.IsOver sX' sX)
    [φ.toRationalMap.IsOver sX' sX] [φ.symm.toRationalMap.IsOver sX sX'] :
    let P := φ.toRationalMap.toPartialMapOver sX' sX
    let Q := φ.symm.toRationalMap.toPartialMapOver sX sX'
    (P.hom ∣_ Q.domain) ≫ Q.hom = (P.hom ⁻¹ᵁ Q.domain).ι ≫ P.domain.ι := by
  have : φ.toPartialMap.IsOver sX' sX := ⟨(Category.assoc _ _ _).trans hφ⟩
  have : φ.symm.toPartialMap.IsOver sX sX' := ⟨(Category.assoc _ _ _).trans hφ.symm⟩
  set P := φ.toRationalMap.toPartialMapOver sX' sX
  set Q := φ.symm.toRationalMap.toPartialMapOver sX sX'
  have hPdom : φ.source ≤ P.domain :=
    (φ.source_le_domainOver sX' sX hφ).trans_eq
      (φ.toRationalMap.toPartialMapOver_domain sX' sX).symm
  have hQdom : φ.target ≤ Q.domain :=
    (φ.symm.source_le_domainOver sX sX' hφ.symm).trans_eq
      (φ.symm.toRationalMap.toPartialMapOver_domain sX sX').symm
  have hext : X'.homOfLE hPdom ≫ P.hom = φ.iso.hom ≫ φ.target.ι :=
    (φ.toPartialMap.hom_eq_homOfLE_comp_toPartialMapOver sX' sX rfl hPdom).symm
  have hextQ : X'.homOfLE hPdom ≫ P.hom = (φ.iso.hom ≫ X.homOfLE hQdom) ≫ Q.domain.ι := by
    rw [hext, Category.assoc, Scheme.homOfLE_ι]
  let j := liftToPreimage hPdom hextQ
  have := isIntegral_of_isOpenImmersion P.domain.ι
  have := isDominant_liftToPreimage φ.dense_source.nonempty hPdom hextQ
  have := isReduced_of_isOpenImmersion (P.hom ⁻¹ᵁ Q.domain).ι
  refine ext_of_isDominant_of_isSeparated sX' ?_ j ?_
  · rw [Category.assoc, Q.over sX sX', ← Category.assoc (P.hom ∣_ Q.domain), morphismRestrict_ι,
      Category.assoc, P.over sX' sX, Category.assoc]
  · have hjP : j ≫ (P.hom ∣_ Q.domain) = φ.iso.hom ≫ X.homOfLE hQdom := by
      rw [← cancel_mono Q.domain.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc,
        show j ≫ (P.hom ⁻¹ᵁ Q.domain).ι = X'.homOfLE hPdom from liftToPreimage_comp_ι _ _, hextQ]
    have hQext : φ.symm.toPartialMap.hom = X.homOfLE hQdom ≫ Q.hom :=
      φ.symm.toPartialMap.hom_eq_homOfLE_comp_toPartialMapOver sX sX' rfl hQdom
    rw [← Category.assoc, hjP, Category.assoc, ← hQext]
    rw [PartialIso.toPartialMap_hom, PartialIso.symm_iso, Iso.symm_hom]
    exact (Iso.hom_inv_id_assoc φ.iso φ.source.ι).trans
      ((liftToPreimage_comp_ι_assoc _ _ _).trans (Scheme.homOfLE_ι X' hPdom)).symm

/-- **Two-sided open isomorphism of a partial isomorphism between integral separated schemes:**
letting `P` and `Q` be the maximal `S`-extensions of `φ` and `φ⁻¹`, the opens `P.hom ⁻¹ᵁ Q.domain`
and `Q.hom ⁻¹ᵁ P.domain` are canonically isomorphic over `S` via `P.hom` and `Q.hom`. -/
noncomputable def PartialIso.isoOnPreimageDomainOver (φ : X'.PartialIso X) (hφ : φ.IsOver sX' sX)
    [φ.toRationalMap.IsOver sX' sX] [φ.symm.toRationalMap.IsOver sX sX'] :
    ((φ.toRationalMap.toPartialMapOver sX' sX).hom ⁻¹ᵁ
      (φ.symm.toRationalMap.toPartialMapOver sX sX').domain).toScheme ≅
    ((φ.symm.toRationalMap.toPartialMapOver sX sX').hom ⁻¹ᵁ
      (φ.toRationalMap.toPartialMapOver sX' sX).domain).toScheme := by
  set P := φ.toRationalMap.toPartialMapOver sX' sX
  set Q := φ.symm.toRationalMap.toPartialMapOver sX sX'
  have : φ.symm.symm.toRationalMap.IsOver sX' sX := ‹_›
  have hPQ : (P.hom ∣_ Q.domain) ≫ Q.hom = (P.hom ⁻¹ᵁ Q.domain).ι ≫ P.domain.ι :=
    restriction_comp_eq_of_partialIso sX' sX φ hφ
  have hQP : (Q.hom ∣_ P.domain) ≫ P.hom = (Q.hom ⁻¹ᵁ P.domain).ι ≫ Q.domain.ι :=
    restriction_comp_eq_of_partialIso sX sX' φ.symm hφ.symm
  have hrange1 : Set.range (P.hom ∣_ Q.domain) ⊆ Set.range (Q.hom ⁻¹ᵁ P.domain).ι := by
    rintro _ ⟨w, rfl⟩
    have hpt := congrArg (fun f : (P.hom ⁻¹ᵁ Q.domain).toScheme ⟶ X' ↦ f w) hPQ
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at hpt
    have hmem : Q.hom ((P.hom ∣_ Q.domain) w) ∈ (P.domain : Set X') := by
      rw [hpt]; exact ((P.hom ⁻¹ᵁ Q.domain).ι w).property
    exact ⟨⟨(P.hom ∣_ Q.domain) w, hmem⟩, rfl⟩
  have hrange2 : Set.range (Q.hom ∣_ P.domain) ⊆ Set.range (P.hom ⁻¹ᵁ Q.domain).ι := by
    rintro _ ⟨w, rfl⟩
    have hpt := congrArg (fun f : (Q.hom ⁻¹ᵁ P.domain).toScheme ⟶ X ↦ f w) hQP
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at hpt
    have hmem : P.hom ((Q.hom ∣_ P.domain) w) ∈ (Q.domain : Set X) := by
      rw [hpt]; exact ((Q.hom ⁻¹ᵁ P.domain).ι w).property
    exact ⟨⟨(Q.hom ∣_ P.domain) w, hmem⟩, rfl⟩
  let f := IsOpenImmersion.lift (Q.hom ⁻¹ᵁ P.domain).ι (P.hom ∣_ Q.domain) hrange1
  let g := IsOpenImmersion.lift (P.hom ⁻¹ᵁ Q.domain).ι (Q.hom ∣_ P.domain) hrange2
  have hfι : f ≫ (Q.hom ⁻¹ᵁ P.domain).ι = P.hom ∣_ Q.domain := IsOpenImmersion.lift_fac _ _ _
  have hgι : g ≫ (P.hom ⁻¹ᵁ Q.domain).ι = Q.hom ∣_ P.domain := IsOpenImmersion.lift_fac _ _ _
  refine ⟨f, g, ?_, ?_⟩
  · rw [← cancel_mono ((P.hom ⁻¹ᵁ Q.domain).ι ≫ P.domain.ι), Category.id_comp, Category.assoc f g,
      reassoc_of% hgι, morphismRestrict_ι, ← Category.assoc f, hfι, hPQ]
  · rw [← cancel_mono ((Q.hom ⁻¹ᵁ P.domain).ι ≫ Q.domain.ι), Category.id_comp, Category.assoc g f,
      reassoc_of% hfι, morphismRestrict_ι, ← Category.assoc g, hgι, hQP]

end TwoSided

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
        exact show Polynomial.X ∉ (⊥ : PrimeSpectrum (Polynomial k)).asIdeal from
          Polynomial.X_ne_zero⟩,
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
