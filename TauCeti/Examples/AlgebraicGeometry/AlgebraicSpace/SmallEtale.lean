/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.EvenComp
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.EtaleEquivRel.Examples
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.QuotientSheaf.Space
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.SmallEtale.StructureSheaf
import TauCeti.AlgebraicGeometry.Sites.EtaleSepClosed

/-!
# Examples for the small étale site of an algebraic space

* The global sections of the structure sheaf of the algebraic space `h_{Spec R}` are `R`.
* The global sections of the structure sheaf of the affine line with the points `x` and `-x`
  identified for `x ≠ 0` (Stacks, Example 65.14.1 (02Z1)) are the polynomials `k[x²]`, for
  every ring `k` in which `2` is a unit.
* An étale morphism, surjective on points, from an algebraic space to the spectrum of a separably
  closed field has a section.
* The object of the small étale site given by an algebraic space that is not a scheme does not come
  from a scheme.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Spaces AlgSpace
open Polynomial TauCeti.Localization

universe u

-- The global functions on the algebraic space `h_{Spec R}` are `R`.
noncomputable example (R : CommRingCat.{u}) :
    (structureSheaf (ofScheme.obj (Spec R))).obj.obj
      (op ((SmallEtaleScheme.toSmallEtale _).obj
        ((ofEtale (Spec R)).obj (Scheme.Etale.mk (𝟙 (Spec R)))))) ≅ R :=
  structureSheafObjIso _ ≪≫ Scheme.ΓSpecIso R

-- A nonrepresentable algebraic space, as an object of its own small étale site, is not a scheme.
example (F : AlgSpace.{u}) (hF : ¬ F.obj.IsRepresentable) :
    ¬ (SmallEtaleScheme.toSmallEtale F).essImage
      (.mk (𝟙 F) (.id F.property.exists_etaleAtlas)) :=
  fun h ↦ hF (SmallEtaleScheme.essImage_toSmallEtale_iff.1 h)

-- Étale surjections onto the spectrum of a separably closed field have sections.
example (Ω : Type u) [Field Ω] [IsSepClosed Ω] (V : AlgSpace.{u})
    (f : V ⟶ ofScheme.obj (Spec (.of Ω))) (hf : IsEtaleSpace f.hom)
    (hs : SurjectiveOnPoints f.hom) : ∃ s, s ≫ f = 𝟙 _ := by
  obtain ⟨U, a, ha⟩ := V.property.exists_etaleAtlas
  let a' : ofScheme.obj U ⟶ V := ObjectProperty.homMk a
  let g : U ⟶ Spec (.of Ω) := ofScheme.preimage (a' ≫ f)
  have hg : yoneda.map g = a ≫ f.hom := congr($(ofScheme.map_preimage (a' ≫ f)).hom)
  have hge : Etale g :=
    IsEtaleSpace.yoneda_map_iff.1 (hg ▸ (IsEtaleSpace.of_etale ha.etale).comp hf)
  have hgs : Surjective g := SurjectiveOnPoints.yoneda_map_iff.1 <|
    hg ▸ SurjectiveOnPoints.comp_mem _ _ ha.surjectiveOnPoints hs
  have h := Scheme.eq_top_of_mem_etaleTopology_of_isSepClosed Ω _
    (Precoverage.generate_mem_toGrothendieck
      ((Scheme.singleton_mem_precoverage_iff @Etale g).2 ⟨g.surjective, hge⟩))
  obtain ⟨W, s, _, ⟨⟩, hsg⟩ := Sieve.id_mem_iff_eq_top.2 h
  exact ⟨ofScheme.map s ≫ a', by
    rw [Category.assoc, ← ofScheme.map_preimage (a' ≫ f), ← Functor.map_comp, hsg,
      CategoryTheory.Functor.map_id]⟩

namespace TauCeti.AlgebraicGeometry.Spaces.SmallEtaleExample

variable {k : Type u} [CommRing k]

/-- The ring equivalence underlying an isomorphism of commutative rings is the isomorphism. -/
private theorem commRingCatIsoToRingEquiv_apply {R S : CommRingCat.{u}} (e : R ≅ S) (x : R) :
    e.commRingCatIsoToRingEquiv x = e.hom x :=
  RingHom.congr_fun (Iso.commRingCatIsoToRingEquiv_toRingHom e) x

/-- A function on the affine line has the same pullbacks along the two projections of the relation
`Δ ⊔ Γ` exactly when the corresponding polynomial is even. -/
theorem appTop_coprodDesc_gmToAffineLine_eq_iff (f : Γ(Spec (.of k[X]), ⊤)) :
    (coprod.desc (𝟙 _) (gmToAffineLine k)).appTop f =
        (coprod.desc (𝟙 _) (gmNeg k ≫ gmToAffineLine k)).appTop f ↔
      aeval (-X) ((Scheme.ΓSpecIso (.of k[X])).hom f) = (Scheme.ΓSpecIso (.of k[X])).hom f := by
  set P : k[X] := (Scheme.ΓSpecIso (.of k[X])).hom f
  let e := Scheme.ΓSpecIso (.of (Localization.Away (X : k[X])))
  have h₁ : e.hom ((gmToAffineLine k).appTop f) =
      algebraMap k[X] (Localization.Away (X : k[X])) P :=
    ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality _) f
  have h₂ : e.hom ((gmNeg k ≫ gmToAffineLine k).appTop f) =
      algebraMap k[X] (Localization.Away (X : k[X])) (aeval (-X) P) := by
    rw [← negAwayX_algebraMap, ← h₁, Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply]
    exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality _) _
  have hinj : Function.Injective (algebraMap k[X] (Localization.Away (X : k[X]))) :=
    IsLocalization.injective _ (Submonoid.powers_le.2 X_mem_nonZeroDivisors)
  have he : Function.Injective e.hom := (ConcreteCategory.bijective_of_isIso e.hom).injective
  have hinr (g : Spec (.of (Localization.Away (X : k[X]))) ⟶ Spec (.of k[X])) :
      (coprod.inr : _ ⟶ Spec (.of k[X]) ⨿ _).appTop ((coprod.desc (𝟙 _) g).appTop f) =
        g.appTop f := by
    rw [← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop, coprod.inr_desc]
  have hinl (g : Spec (.of (Localization.Away (X : k[X]))) ⟶ Spec (.of k[X])) :
      (coprod.inl : Spec (.of k[X]) ⟶ _ ⨿ _).appTop ((coprod.desc (𝟙 _) g).appTop f) = f := by
    rw [← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop, coprod.inl_desc]
    simp
  rw [← hinj.eq_iff, ← h₁, ← h₂, he.eq_iff, ← hinr, ← hinr]
  refine ⟨fun h ↦ congrArg _ h.symm, fun h ↦ ?_⟩
  -- A function on a disjoint union is determined by its restrictions to the two summands.
  refine (coprodOpenCover.{u, 0} _ _).ext_elem _ _ ?_
  rintro (_ | _)
  · exact (hinl _).trans (hinl _).symm
  · exact h.symm

/-- Let `2` be a unit in `k`, and let `F` be the affine line over `k` with `x` and `-x` identified
for `x ≠ 0` (Stacks, Example 65.14.1 (02Z1)), the quotient of `𝔸¹_k` by the relation `Δ ⊔ Γ`. The
global sections of the structure sheaf of `F` are the polynomials in `X²`. -/
noncomputable def foldedLineGlobalSectionsEquiv (h2 : IsUnit (2 : k)) :
    letI F : AlgSpace.{u} := ⟨_, quotientSpace.isAlgebraicSpace (.coprodDesc_gmToAffineLine h2)⟩
    (structureSheaf F).obj.obj (op (.mk (𝟙 F) (.id F.property.exists_etaleAtlas))) ≃+*
      Algebra.adjoin k {(X ^ 2 : k[X])} :=
  letI F : AlgSpace.{u} := ⟨_, quotientSpace.isAlgebraicSpace (.coprodDesc_gmToAffineLine h2)⟩
  (structureSheafAtlasEquiv (V := .mk (𝟙 F) (.id F.property.exists_etaleAtlas))
    (quotientSpace.etaleAtlas_π (.coprodDesc_gmToAffineLine h2))
    (etaleQuotientTheorem (.coprodDesc_gmToAffineLine h2)).2.2).trans <|
  (Scheme.ΓSpecIso (.of k[X])).commRingCatIsoToRingEquiv.restrict _ _ fun f ↦
    (appTop_coprodDesc_gmToAffineLine_eq_iff f).trans <| by
      rw [← comp_eq_aeval, comp_neg_X_eq_self_iff_mem_adjoin_X_sq h2.mem_nonZeroDivisors,
        commRingCatIsoToRingEquiv_apply]

/-- The polynomial in `X²` corresponding to a global section of the structure sheaf of the folded
line is the pullback of the section to `𝔸¹_k`. -/
@[simp]
theorem coe_foldedLineGlobalSectionsEquiv (h2 : IsUnit (2 : k)) :
    letI F : AlgSpace.{u} := ⟨_, quotientSpace.isAlgebraicSpace (.coprodDesc_gmToAffineLine h2)⟩
    ∀ t : (structureSheaf F).obj.obj (op (.mk (𝟙 F) (.id F.property.exists_etaleAtlas))),
      (foldedLineGlobalSectionsEquiv h2 t : k[X]) =
        (Scheme.ΓSpecIso (.of k[X])).hom (structureSheafPullback
          (SmallEtaleScheme.chartHom (V := .mk (𝟙 F) (.id F.property.exists_etaleAtlas))
            (quotientSpace.π _ _)
            (.of_etale (quotientSpace.etaleAtlas_π (.coprodDesc_gmToAffineLine h2)).etale)) t) :=
  fun t ↦ (commRingCatIsoToRingEquiv_apply _ _).trans <|
    congrArg (Scheme.ΓSpecIso (.of k[X])).hom (coe_structureSheafAtlasEquiv _ _ t)

end TauCeti.AlgebraicGeometry.Spaces.SmallEtaleExample
