/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Mathlib.Algebra.Homology.ShortComplex.FunctorEquivalence
public import TauCeti.Algebra.Homology.DerivedCategory.Plus.ShortExact
import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Plus.Basic

/-!
# The triangle of derived functors of a short exact sequence of functors

Let `F₁ ⟶ F₂ ⟶ F₃` be a complex of additive functors `C ⥤ D` between abelian categories, where `C`
has enough injectives, such that `0 ⟶ F₁(I) ⟶ F₂(I) ⟶ F₃(I) ⟶ 0` is exact for every injective
object `I`. No exactness is assumed at other objects. Then the bounded below right derived functors
form a distinguished triangle

`RF₁(X) ⟶ RF₂(X) ⟶ RF₃(X) ⟶ RF₁(X)⟦1⟧`,

natural in `X ∈ D⁺(C)`. A typical example is the triangle of derived sections with supports, in
which `F₁` is the functor of sections supported in a closed subset, `F₂` that of all sections and
`F₃` that of sections over the complement.

Each `X ∈ D⁺(C)` is represented by a bounded below complex `K` with injective terms, on which `RFᵢ`
is computed by `Fᵢ(K)`, and `0 ⟶ F₁(K) ⟶ F₂(K) ⟶ F₃(K) ⟶ 0` is an exact sequence of complexes. The
connecting morphism is the one of this sequence, and it is natural in `X` because `D⁺(C)` is the
localization of the category of bounded below complexes of injective objects
(`CochainComplex.Plus.isLocalization_mapCochainComplexPlus_injectiveObjectι_comp_Q`).

## Main declarations

* `DerivedCategory.Plus.natTrans_ext_of_injective`: natural transformations of functors on `D⁺(C)`
  are determined by their values on complexes with injective terms;
* `CategoryTheory.ShortComplex.rightDerivedFunctorPlusδ`: the connecting transformation
  `RF₃ ⟶ RF₁⟦1⟧`, described on complexes of injective objects by
  `CategoryTheory.ShortComplex.rightDerivedFunctorPlusUnit_app_comp_rightDerivedFunctorPlusδ_app`
  and natural in the complex of functors by
  `CategoryTheory.ShortComplex.rightDerivedFunctorPlusδ_naturality`;
* `CategoryTheory.ShortComplex.rightDerivedFunctorPlusTriangle`: the triangle
  `RF₁(X) ⟶ RF₂(X) ⟶ RF₃(X) ⟶ RF₁(X)⟦1⟧`, as a functor of `X`;
* `CategoryTheory.ShortComplex.rightDerivedFunctorPlusTriangleMap`: its functoriality in the complex
  of functors;
* `CategoryTheory.ShortComplex.rightDerivedFunctorPlusTriangle_distinguished`: it is distinguished.
-/

public section

open CategoryTheory Category Pretriangulated Limits Functor

noncomputable section

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]

namespace CochainComplex.Plus

/-- The bounded below derived category of a category with enough injectives is the localization of
the category of bounded below complexes of injective objects at the quasi-isomorphisms. -/
instance isLocalization_mapCochainComplexPlus_injectiveObjectι_comp_Q [EnoughInjectives C]
    [HasDerivedCategory C] :
    ((InjectiveObject.ι C).mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q).IsLocalization
      ((quasiIso C).inverseImage (InjectiveObject.ι C).mapCochainComplexPlus) := by
  let J := (InjectiveObject.ι C).mapHomotopyCategoryPlus
  let E := J ⋙ DerivedCategory.Plus.Qh
  have hE (K L : HomotopyCategory.Plus (InjectiveObject C)) :
      Function.Bijective (E.map : (K ⟶ L) → _) := by
    refine (DerivedCategory.Plus.Qh_map_bijective_of_isKInjective _ _ ?_).comp
      ((FullyFaithful.ofFullyFaithful J).map_bijective K L)
    obtain ⟨L, rfl⟩ := HomotopyCategory.Plus.quotient_obj_surjective L
    exact inferInstanceAs (IsKInjective
      (((InjectiveObject.ι C).mapHomologicalComplex (.up ℤ)).obj L.obj))
  have : E.Full := ⟨fun {K L} ↦ (hE K L).2⟩
  have : E.Faithful := ⟨fun {K L} _ _ h ↦ (hE K L).1 h⟩
  have : E.EssSurj := inferInstanceAs
    (((InjectiveObject.ι C).mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).EssSurj)
  have : E.IsEquivalence := { }
  let e : HomotopyCategory.Plus.quotient (InjectiveObject C) ⋙ E ≅
      (InjectiveObject.ι C).mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q :=
    (associator _ _ _).symm ≪≫
      isoWhiskerRight (InjectiveObject.ι C).quotientCompMapHomotopyCategoryPlusIso _ ≪≫
        associator _ _ _ ≪≫ isoWhiskerLeft _ (DerivedCategory.Plus.quotientCompQhIso C)
  exact Functor.IsLocalization.of_iso _ e

end CochainComplex.Plus

namespace DerivedCategory.Plus

/-- Two natural transformations of functors on the bounded below derived category are equal if they
agree on bounded below complexes with injective terms. -/
lemma natTrans_ext_of_injective [EnoughInjectives C] [HasDerivedCategory C]
    {E : Type*} [Category* E] {F G : DerivedCategory.Plus C ⥤ E} {τ τ' : F ⟶ G}
    (h : ∀ K : CochainComplex.Plus C, (∀ n, Injective (K.obj.X n)) →
      τ.app (DerivedCategory.Plus.Q.obj K) = τ'.app (DerivedCategory.Plus.Q.obj K)) : τ = τ' :=
  Localization.natTrans_ext ((InjectiveObject.ι C).mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q)
    ((CochainComplex.Plus.quasiIso C).inverseImage (InjectiveObject.ι C).mapCochainComplexPlus)
    fun K ↦ h _ fun n ↦ (K.obj.X n).property

end DerivedCategory.Plus

namespace CategoryTheory.ShortComplex

variable (S : ShortComplex (C ⥤ D)) [S.X₁.Additive] [S.X₂.Additive] [S.X₃.Additive]

/-- For a complex `F₁ ⟶ F₂ ⟶ F₃` of additive functors, the complex `F₁(K) ⟶ F₂(K) ⟶ F₃(K)` of
bounded below complexes, as a functor of the bounded below complex `K`. -/
@[expose, simps]
def mapCochainComplexPlus : CochainComplex.Plus C ⥤ ShortComplex (CochainComplex.Plus D) where
  obj K := .mk (S.f.mapCochainComplexPlus.app K) (S.g.mapCochainComplexPlus.app K) (by
    ext n
    exact congr_app S.zero (K.obj.X n))
  map φ :=
    { τ₁ := S.X₁.mapCochainComplexPlus.map φ
      τ₂ := S.X₂.mapCochainComplexPlus.map φ
      τ₃ := S.X₃.mapCochainComplexPlus.map φ
      comm₁₂ := S.f.mapCochainComplexPlus.naturality φ
      comm₂₃ := S.g.mapCochainComplexPlus.naturality φ }

variable {S} in
/-- If `0 ⟶ F₁(Kⁿ) ⟶ F₂(Kⁿ) ⟶ F₃(Kⁿ) ⟶ 0` is exact for every term `Kⁿ` of a bounded below complex
`K`, then `0 ⟶ F₁(K) ⟶ F₂(K) ⟶ F₃(K) ⟶ 0` is an exact sequence of complexes. -/
lemma shortExact_mapCochainComplexPlus_obj {K : CochainComplex.Plus C}
    (hK : ∀ n, (S.map ((evaluation C D).obj (K.obj.X n))).ShortExact) :
    ((S.mapCochainComplexPlus.obj K).map (CochainComplex.Plus.ι D)).ShortExact :=
  -- in degree `n` the two short complexes agree by definition
  HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦ hK n

section Complex

variable [HasDerivedCategory D]

/-- The connecting morphism `F₃(K) ⟶ F₁(K)⟦1⟧` in the bounded below derived category of the exact
sequence of complexes `0 ⟶ F₁(K) ⟶ F₂(K) ⟶ F₃(K) ⟶ 0`, for a bounded below complex `K` on whose
terms the complex of functors is short exact. -/
def mapCochainComplexPlusδ (K : CochainComplex.Plus C)
    (hK : ∀ n, (S.map ((evaluation C D).obj (K.obj.X n))).ShortExact) :
    DerivedCategory.Plus.Q.obj (S.X₃.mapCochainComplexPlus.obj K) ⟶
      (DerivedCategory.Plus.Q.obj (S.X₁.mapCochainComplexPlus.obj K))⟦(1 : ℤ)⟧ :=
  DerivedCategory.Plus.triangleOfSESδ (shortExact_mapCochainComplexPlus_obj hK)

lemma mapCochainComplexPlusδ_def (K : CochainComplex.Plus C)
    (hK : ∀ n, (S.map ((evaluation C D).obj (K.obj.X n))).ShortExact) :
    S.mapCochainComplexPlusδ K hK =
      DerivedCategory.Plus.triangleOfSESδ (shortExact_mapCochainComplexPlus_obj hK) :=
  (rfl)

/-- The connecting morphism of `0 ⟶ F₁(K) ⟶ F₂(K) ⟶ F₃(K) ⟶ 0` is natural in the complex `K`. -/
@[reassoc]
lemma mapCochainComplexPlusδ_naturality {K L : CochainComplex.Plus C}
    (hK : ∀ n, (S.map ((evaluation C D).obj (K.obj.X n))).ShortExact)
    (hL : ∀ n, (S.map ((evaluation C D).obj (L.obj.X n))).ShortExact) (φ : K ⟶ L) :
    S.mapCochainComplexPlusδ K hK ≫
        (DerivedCategory.Plus.Q.map (S.X₁.mapCochainComplexPlus.map φ))⟦(1 : ℤ)⟧' =
      DerivedCategory.Plus.Q.map (S.X₃.mapCochainComplexPlus.map φ) ≫
        S.mapCochainComplexPlusδ L hL :=
  DerivedCategory.Plus.triangleOfSESδ_naturality (shortExact_mapCochainComplexPlus_obj hK)
    (shortExact_mapCochainComplexPlus_obj hL) (S.mapCochainComplexPlus.map φ)

variable {S} in
/-- The connecting morphism of `0 ⟶ F₁(K) ⟶ F₂(K) ⟶ F₃(K) ⟶ 0` is natural in the complex of
functors. -/
@[reassoc]
lemma mapCochainComplexPlusδ_naturality_functor {S' : ShortComplex (C ⥤ D)} [S'.X₁.Additive]
    [S'.X₂.Additive] [S'.X₃.Additive] (φ : S ⟶ S') (K : CochainComplex.Plus C)
    (hK : ∀ n, (S.map ((evaluation C D).obj (K.obj.X n))).ShortExact)
    (hK' : ∀ n, (S'.map ((evaluation C D).obj (K.obj.X n))).ShortExact) :
    S.mapCochainComplexPlusδ K hK ≫ (DerivedCategory.Plus.Q.map
        ((NatTrans.mapCochainComplexPlus φ.τ₁).app K))⟦(1 : ℤ)⟧' =
      DerivedCategory.Plus.Q.map ((NatTrans.mapCochainComplexPlus φ.τ₃).app K) ≫
        S'.mapCochainComplexPlusδ K hK' :=
  let ψ : S.mapCochainComplexPlus.obj K ⟶ S'.mapCochainComplexPlus.obj K :=
    { τ₁ := (NatTrans.mapCochainComplexPlus φ.τ₁).app K
      τ₂ := (NatTrans.mapCochainComplexPlus φ.τ₂).app K
      τ₃ := (NatTrans.mapCochainComplexPlus φ.τ₃).app K
      comm₁₂ := by
        ext n
        exact congr_app φ.comm₁₂ (K.obj.X n)
      comm₂₃ := by
        ext n
        exact congr_app φ.comm₂₃ (K.obj.X n) }
  DerivedCategory.Plus.triangleOfSESδ_naturality (shortExact_mapCochainComplexPlus_obj hK)
    (shortExact_mapCochainComplexPlus_obj hK') ψ

end Complex

variable [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
  (hS : ∀ I : C, Injective I → (S.map ((evaluation C D).obj I)).ShortExact)

/-- The connecting morphism on complexes of injective objects. -/
private def injectiveδ :
    ((InjectiveObject.ι C).mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q) ⋙
        S.X₃.rightDerivedFunctorPlus ⟶
      ((InjectiveObject.ι C).mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q) ⋙
        S.X₁.rightDerivedFunctorPlus ⋙ shiftFunctor _ (1 : ℤ) where
  app K := inv (S.X₃.rightDerivedFunctorPlusUnit.app _) ≫
    S.mapCochainComplexPlusδ _ (fun n ↦ hS _ (K.obj.X n).property) ≫
    (S.X₁.rightDerivedFunctorPlusUnit.app _)⟦(1 : ℤ)⟧'
  naturality K L φ := by
    have h₃ := S.X₃.rightDerivedFunctorPlusUnit.naturality
      ((InjectiveObject.ι C).mapCochainComplexPlus.map φ)
    have h₁ := S.X₁.rightDerivedFunctorPlusUnit.naturality
      ((InjectiveObject.ι C).mapCochainComplexPlus.map φ)
    simp only [Functor.comp_map] at h₁ h₃ ⊢
    simp only [assoc, ← Functor.map_comp, ← h₁]
    rw [Functor.map_comp, S.mapCochainComplexPlusδ_naturality_assoc _
      (fun n ↦ hS _ (L.obj.X n).property), IsIso.eq_inv_comp, ← reassoc_of% h₃,
      IsIso.hom_inv_id_assoc]

/-- The connecting transformation `RF₃ ⟶ RF₁⟦1⟧` of bounded below right derived functors, for a
complex `F₁ ⟶ F₂ ⟶ F₃` of additive functors that is short exact on injective objects. It is
determined by its values on complexes with injective terms, given by
`CategoryTheory.ShortComplex.rightDerivedFunctorPlusUnit_app_comp_rightDerivedFunctorPlusδ_app`. -/
def rightDerivedFunctorPlusδ :
    S.X₃.rightDerivedFunctorPlus ⟶ S.X₁.rightDerivedFunctorPlus ⋙ shiftFunctor _ (1 : ℤ) :=
  letI : Localization.Lifting
      ((InjectiveObject.ι C).mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q)
      ((CochainComplex.Plus.quasiIso C).inverseImage (InjectiveObject.ι C).mapCochainComplexPlus)
      (((InjectiveObject.ι C).mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q) ⋙
        S.X₃.rightDerivedFunctorPlus) S.X₃.rightDerivedFunctorPlus := ⟨Iso.refl _⟩
  letI : Localization.Lifting
      ((InjectiveObject.ι C).mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q)
      ((CochainComplex.Plus.quasiIso C).inverseImage (InjectiveObject.ι C).mapCochainComplexPlus)
      (((InjectiveObject.ι C).mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q) ⋙
        S.X₁.rightDerivedFunctorPlus ⋙ shiftFunctor _ (1 : ℤ))
      (S.X₁.rightDerivedFunctorPlus ⋙ shiftFunctor _ (1 : ℤ)) := ⟨Iso.refl _⟩
  Localization.liftNatTrans
    ((InjectiveObject.ι C).mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q)
    ((CochainComplex.Plus.quasiIso C).inverseImage (InjectiveObject.ι C).mapCochainComplexPlus)
    _ _ _ _ (S.injectiveδ hS)

private lemma rightDerivedFunctorPlusδ_app_injectiveObject
    (K : CochainComplex.Plus (InjectiveObject C)) :
    (S.rightDerivedFunctorPlusδ hS).app (DerivedCategory.Plus.Q.obj
        ((InjectiveObject.ι C).mapCochainComplexPlus.obj K)) = (S.injectiveδ hS).app K := by
  refine (Localization.liftNatTrans_app
    ((InjectiveObject.ι C).mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q) _ _ _ _ _ _ K).trans ?_
  exact (id_comp _).trans (comp_id _)

/-- On a bounded below complex `K` with injective terms, the connecting transformation
`RF₃(K) ⟶ RF₁(K)⟦1⟧` is the connecting morphism of the short exact sequence of complexes
`0 ⟶ F₁(K) ⟶ F₂(K) ⟶ F₃(K) ⟶ 0`, through the units `Fᵢ(K) ⟶ RFᵢ(K)`. -/
@[reassoc]
lemma rightDerivedFunctorPlusUnit_app_comp_rightDerivedFunctorPlusδ_app (K : CochainComplex.Plus C)
    [hK : ∀ n, Injective (K.obj.X n)] :
    S.X₃.rightDerivedFunctorPlusUnit.app K ≫
        (S.rightDerivedFunctorPlusδ hS).app (DerivedCategory.Plus.Q.obj K) =
      S.mapCochainComplexPlusδ K (fun n ↦ hS _ (hK n)) ≫
        (S.X₁.rightDerivedFunctorPlusUnit.app K)⟦(1 : ℤ)⟧' := by
  obtain ⟨n, hn⟩ := K.property
  -- `K` is by definition the complex underlying a complex `K'` in the category of injective objects
  let K' : CochainComplex.Plus (InjectiveObject C) :=
    ⟨HomologicalComplex.liftObjectProperty _ K.obj hK, n, by
      rwa [← CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff _ (InjectiveObject.ι _)]⟩
  have h := S.rightDerivedFunctorPlusδ_app_injectiveObject hS K'
  exact (congrArg (S.X₃.rightDerivedFunctorPlusUnit.app K ≫ ·) h).trans
    (IsIso.hom_inv_id_assoc _ _)

variable {S} in
/-- The connecting transformation is natural in the complex of functors. -/
@[reassoc]
lemma rightDerivedFunctorPlusδ_naturality {S' : ShortComplex (C ⥤ D)} [S'.X₁.Additive]
    [S'.X₂.Additive] [S'.X₃.Additive]
    (hS' : ∀ I : C, Injective I → (S'.map ((evaluation C D).obj I)).ShortExact) (φ : S ⟶ S') :
    S.rightDerivedFunctorPlusδ hS ≫
        whiskerRight (NatTrans.rightDerivedFunctorPlus φ.τ₁) (shiftFunctor _ (1 : ℤ)) =
      NatTrans.rightDerivedFunctorPlus φ.τ₃ ≫ S'.rightDerivedFunctorPlusδ hS' := by
  refine DerivedCategory.Plus.natTrans_ext_of_injective fun K hK ↦ ?_
  rw [← cancel_epi (S.X₃.rightDerivedFunctorPlusUnit.app K), NatTrans.comp_app, NatTrans.comp_app,
    S.rightDerivedFunctorPlusUnit_app_comp_rightDerivedFunctorPlusδ_app_assoc hS K,
    whiskerRight_app, NatTrans.rightDerivedFunctorPlus_fac_app_assoc,
    S'.rightDerivedFunctorPlusUnit_app_comp_rightDerivedFunctorPlusδ_app hS' K,
    ← mapCochainComplexPlusδ_naturality_functor_assoc φ K fun n ↦ hS _ (hK n),
    ← Functor.map_comp, ← Functor.map_comp, NatTrans.rightDerivedFunctorPlus_fac_app]

/-- The triangle `RF₁(X) ⟶ RF₂(X) ⟶ RF₃(X) ⟶ RF₁(X)⟦1⟧` of bounded below right derived functors of a
complex `F₁ ⟶ F₂ ⟶ F₃` of additive functors that is short exact on injective objects, as a functor
of `X`. -/
@[expose, simps! obj_obj₁ obj_obj₂ obj_obj₃ obj_mor₁ obj_mor₂ obj_mor₃ map_hom₁ map_hom₂ map_hom₃]
def rightDerivedFunctorPlusTriangle : DerivedCategory.Plus C ⥤ Triangle (DerivedCategory.Plus D) :=
  Triangle.functorMk (NatTrans.rightDerivedFunctorPlus S.f) (NatTrans.rightDerivedFunctorPlus S.g)
    (S.rightDerivedFunctorPlusδ hS)

variable {S} in
/-- The morphism of triangles of derived functors induced by a morphism of complexes of functors
that are short exact on injective objects. -/
@[expose, simps]
def rightDerivedFunctorPlusTriangleMap {S' : ShortComplex (C ⥤ D)} [S'.X₁.Additive]
    [S'.X₂.Additive] [S'.X₃.Additive]
    (hS' : ∀ I : C, Injective I → (S'.map ((evaluation C D).obj I)).ShortExact) (φ : S ⟶ S') :
    S.rightDerivedFunctorPlusTriangle hS ⟶ S'.rightDerivedFunctorPlusTriangle hS' where
  app X :=
    { hom₁ := (NatTrans.rightDerivedFunctorPlus φ.τ₁).app X
      hom₂ := (NatTrans.rightDerivedFunctorPlus φ.τ₂).app X
      hom₃ := (NatTrans.rightDerivedFunctorPlus φ.τ₃).app X
      comm₁ := congr_app ((NatTrans.rightDerivedFunctorPlus_comp S.f φ.τ₂).symm.trans
        ((congrArg (fun τ ↦ NatTrans.rightDerivedFunctorPlus τ) φ.comm₁₂.symm).trans
          (NatTrans.rightDerivedFunctorPlus_comp φ.τ₁ S'.f))) X
      comm₂ := congr_app ((NatTrans.rightDerivedFunctorPlus_comp S.g φ.τ₃).symm.trans
        ((congrArg (fun τ ↦ NatTrans.rightDerivedFunctorPlus τ) φ.comm₂₃.symm).trans
          (NatTrans.rightDerivedFunctorPlus_comp φ.τ₂ S'.g))) X
      comm₃ := congr_app (rightDerivedFunctorPlusδ_naturality hS hS' φ) X }
  naturality X Y f := by
    ext1
    · exact (NatTrans.rightDerivedFunctorPlus φ.τ₁).naturality f
    · exact (NatTrans.rightDerivedFunctorPlus φ.τ₂).naturality f
    · exact (NatTrans.rightDerivedFunctorPlus φ.τ₃).naturality f

/-- **The triangle of derived functors.** If `0 ⟶ F₁(I) ⟶ F₂(I) ⟶ F₃(I) ⟶ 0` is exact for every
injective object `I`, then `RF₁(X) ⟶ RF₂(X) ⟶ RF₃(X) ⟶ RF₁(X)⟦1⟧` is a distinguished triangle for
every `X ∈ D⁺(C)`. -/
theorem rightDerivedFunctorPlusTriangle_distinguished (X : DerivedCategory.Plus C) :
    (S.rightDerivedFunctorPlusTriangle hS).obj X ∈ distTriang (DerivedCategory.Plus D) := by
  have := Localization.essSurj
    ((InjectiveObject.ι C).mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q)
    ((CochainComplex.Plus.quasiIso C).inverseImage (InjectiveObject.ι C).mapCochainComplexPlus)
  let K := (InjectiveObject.ι C).mapCochainComplexPlus.obj (Functor.objPreimage
    ((InjectiveObject.ι C).mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q) X)
  let e : DerivedCategory.Plus.Q.obj K ≅ X := Functor.objObjPreimageIso
    ((InjectiveObject.ι C).mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q) X
  have hK (n : ℤ) : Injective (K.obj.X n) := (Functor.objPreimage
    ((InjectiveObject.ι C).mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q) X |>.obj.X n).property
  let u₁ := asIso (S.X₁.rightDerivedFunctorPlusUnit.app K)
  let u₂ := asIso (S.X₂.rightDerivedFunctorPlusUnit.app K)
  let u₃ := asIso (S.X₃.rightDerivedFunctorPlusUnit.app K)
  refine isomorphic_distinguished _ (DerivedCategory.Plus.triangleOfSES_distinguished
    (S := S.mapCochainComplexPlus.obj K)
    (shortExact_mapCochainComplexPlus_obj fun n ↦ hS _ (hK n))) _
    (((S.rightDerivedFunctorPlusTriangle hS).mapIso e).symm ≪≫ (Triangle.isoMk _ _ u₁ u₂ u₃
      ?_ ?_ ?_).symm)
  · exact (NatTrans.rightDerivedFunctorPlus_fac_app S.f K).symm
  · exact (NatTrans.rightDerivedFunctorPlus_fac_app S.g K).symm
  -- the third map of the triangle of a short exact sequence of complexes is by definition
  -- `mapCochainComplexPlusδ`
  · exact (S.rightDerivedFunctorPlusUnit_app_comp_rightDerivedFunctorPlusδ_app hS K).symm

end CategoryTheory.ShortComplex

end
