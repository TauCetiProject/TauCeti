/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.Algebraic.FiberProduct

/-!
# Deligne-Mumford stacks

A *Deligne-Mumford stack* is an algebraic stack `X` with an *étale atlas*: a scheme `U` with an
étale surjective morphism `U ⟶ X` (Stacks, Definition 94.12.2 (03YO)). As étale morphisms are
smooth, it is enough to ask that the diagonal of `X` is representable by algebraic spaces and that
`X` has an étale atlas
(`isDeligneMumford_iff_isRepresentableBySpaces_diagonal_and_exists_etaleAtlas`).

Étale and surjective are properties of morphisms representable by algebraic spaces
(`RepresentableProperty`), as for the smooth atlases of `IsAlgebraicStack`. Étale atlases of
presheaves on schemes that are representable by schemes are `Spaces.EtaleAtlas`; those of algebraic
spaces induce étale atlases of the associated stacks (`Spaces.EtaleAtlas.etaleAtlas`).

Schemes and algebraic spaces are Deligne-Mumford stacks. Deligne-Mumford stacks are stable under
equivalence and 2-fibre products, and a stack representable by algebraic spaces over a
Deligne-Mumford stack is a Deligne-Mumford stack.

As for algebraic stacks, no separation or quasi-compactness condition is imposed on the diagonal.

## Main declarations

* `TauCeti.AlgebraicGeometry.EtaleAtlas`: étale surjective morphisms from a scheme to a
  pseudofunctor on schemes.
* `TauCeti.AlgebraicGeometry.EtaleAtlas.smoothAtlas`: étale atlases are smooth atlases.
* `TauCeti.AlgebraicGeometry.StackInGroupoids.etaleAtlas_ofSheafMap_iff`,
  `TauCeti.AlgebraicGeometry.StackInGroupoids.etaleAtlas_ofSheafMap_yoneda_map_iff`: the étale
  atlases of an algebraic space and of a scheme.
* `TauCeti.AlgebraicGeometry.IsRepresentableBySpace.exists_etaleAtlas`: a pseudofunctor
  representable by an algebraic space has an étale atlas.
* `TauCeti.AlgebraicGeometry.IsDeligneMumford`: Deligne-Mumford stacks.
* `TauCeti.AlgebraicGeometry.IsDeligneMumford.ofSpace`,
  `TauCeti.AlgebraicGeometry.IsDeligneMumford.ofScheme`: algebraic spaces and schemes are
  Deligne-Mumford stacks.
* `TauCeti.AlgebraicGeometry.IsDeligneMumford.of_equiv`,
  `TauCeti.AlgebraicGeometry.IsDeligneMumford.twoFiberProduct`,
  `TauCeti.AlgebraicGeometry.IsDeligneMumford.of_isRepresentableBySpaces`: stability properties.

## References

* [Stacks Project, Definition 94.12.2](https://stacks.math.columbia.edu/tag/03YO)
-/

public section

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry TauCeti.Stack

universe u

/-! ### Étale atlases -/

/-- A morphism `a : h_U ⟶ X` from the stack of a scheme is an *étale atlas* if it is representable
by algebraic spaces, étale and surjective: for every scheme `T` over `X`, the base change
`T ×_X U ⟶ T` is an étale surjective morphism from an algebraic space to `T`. -/
structure EtaleAtlas {X : SchPseudofunctor.{u}} {U : Scheme.{u}}
    (a : (StackInGroupoids.ofScheme U).toSchPseudofunctor ⟶ X) : Prop where
  /-- The base changes of an étale atlas to schemes are étale morphisms of algebraic spaces. -/
  etale : RepresentableProperty Spaces.IsEtaleSpace a
  /-- The base changes of an étale atlas to schemes are surjective. -/
  surjective : RepresentableProperty Spaces.SurjectiveOnPoints a

section EtaleAtlas

variable {X Y : SchPseudofunctor.{u}} {U : Scheme.{u}}
  {a : (StackInGroupoids.ofScheme U).toSchPseudofunctor ⟶ X}

/-- Étale atlases are the morphisms from schemes with the representable property of being étale and
surjective. -/
theorem etaleAtlas_iff_representableProperty :
    EtaleAtlas a ↔ RepresentableProperty (Spaces.IsEtaleSpace ⊓ Spaces.SurjectiveOnPoints) a :=
  ⟨fun h ↦ representableProperty_inf_iff.2 ⟨h.etale, h.surjective⟩,
    fun h ↦ ⟨(representableProperty_inf_iff.1 h).1, (representableProperty_inf_iff.1 h).2⟩⟩

namespace EtaleAtlas

/-- Étale atlases are smooth atlases. -/
theorem smoothAtlas (ha : EtaleAtlas a) : SmoothAtlas a :=
  ⟨ha.etale.of_le fun _ _ _ h ↦ Spaces.smoothSpace_def ▸ h.smoothSpace, ha.surjective⟩

/-- **Étale atlases on étale charts.** Let `a : U ⟶ X` be an étale atlas, `F` an algebraic space
presenting the base change `T ×_X U` to a scheme `T`, with projection `α : F ⟶ h_T`, and `W ⟶ F` an
étale atlas. Then the morphism of schemes `W ⟶ T` is étale and surjective. -/
theorem etale_and_surjective (ha : EtaleAtlas a) {T : Scheme.{u}}
    (y : (StackInGroupoids.ofScheme T).toSchPseudofunctor ⟶ X)
    {F : Sheaf Scheme.fppfTopology.{u} (Type u)}
    (φ : (StackInGroupoids.ofSheaf F).toSchPseudofunctor ⟶ twoFiberProduct.{u + 1, u} y a)
    [∀ S, (φ.app S).toFunctor.IsEquivalence] {α : F ⟶ Scheme.fppfTopology.yoneda.obj T}
    (hα : φ ≫ twoFiberProduct.fst.{u + 1, u} y a = StackInGroupoids.ofSheafMap α)
    {W : Scheme.{u}} {w : yoneda.obj W ⟶ F.obj} (hw : Spaces.EtaleAtlas w) {h : W ⟶ T}
    (hh : w ≫ α.hom = yoneda.map h) : Etale h ∧ Surjective h :=
  ⟨(Spaces.IsEtaleSpace.iff_of_etaleAtlas hw (Spaces.EtaleAtlas.of_isIso (𝟙 _)).etale
      (by rw [hh, Category.comp_id])).1 (ha.etale.prop y φ α hα),
    (ha.smoothAtlas.smooth_and_surjective y φ hα hw hh).2⟩

/-- The composite of an étale atlas with a fibrewise equivalence is an étale atlas. -/
theorem comp_of_isEquivalence (ha : EtaleAtlas a) (ψ : X ⟶ Y)
    [∀ S, (ψ.app S).toFunctor.IsEquivalence] : EtaleAtlas (a ≫ ψ) :=
  ⟨ha.etale.comp_of_isEquivalence ψ, ha.surjective.comp_of_isEquivalence ψ⟩

end EtaleAtlas

end EtaleAtlas

namespace StackInGroupoids

/-- **Étale atlases of an algebraic space.** Let `F` be an fppf sheaf with an étale atlas, for
instance an algebraic space. A morphism from a scheme to `F` induces an étale atlas of the stack of
`F` exactly when it is étale and surjective as a morphism of algebraic spaces. -/
theorem etaleAtlas_ofSheafMap_iff {F : Sheaf Scheme.fppfTopology.{u} (Type u)}
    (hF : ∃ (V : Scheme.{u}) (b : yoneda.obj V ⟶ F.obj), Spaces.EtaleAtlas b) {U : Scheme.{u}}
    (a : Scheme.fppfTopology.yoneda.obj U ⟶ F) :
    EtaleAtlas (X := (ofSheaf F).toSchPseudofunctor) (U := U) (ofSheafMap a) ↔
      Spaces.IsEtaleSpace a.hom ∧ Spaces.SurjectiveOnPoints a.hom := by
  refine ⟨fun ha ↦ ⟨?_, ((smoothAtlas_ofSheafMap_iff hF a).1 ha.smoothAtlas).2⟩, fun ⟨he, hs⟩ ↦ ?_⟩
  · have he := (representableProperty_ofSheafMap_iff a).1 ha.etale
    rw [Spaces.isEtaleSpace_def] at he ⊢
    exact (Spaces.EtaleLocal.iff_forall_pullback_snd hF).2 fun _ t ↦ (he t).2
  · -- `a` is a smooth atlas, so its base changes to schemes are algebraic spaces.
    have ha := (smoothAtlas_ofSheafMap_iff hF a).2 ⟨Spaces.smoothSpace_def ▸ he.smoothSpace, hs⟩
    exact ⟨(representableProperty_ofSheafMap_iff a).2 fun T t ↦
      ⟨((representableProperty_ofSheafMap_iff a).1 ha.surjective t).1,
        he.pullback_snd ⟨T, 𝟙 _, .of_isIso _⟩ t⟩, ha.surjective⟩

/-- **Étale atlases of a scheme.** A morphism of schemes induces an étale atlas of the stack of its
target exactly when it is étale and surjective. -/
@[simp]
theorem etaleAtlas_ofSheafMap_yoneda_map_iff {U V : Scheme.{u}} (f : U ⟶ V) :
    EtaleAtlas (X := (ofScheme V).toSchPseudofunctor) (U := U)
      (ofSheafMap (Scheme.fppfTopology.yoneda.map f)) ↔ Etale f ∧ Surjective f :=
  (etaleAtlas_ofSheafMap_iff ⟨V, 𝟙 _, .of_isIso _⟩ _).trans
    (and_congr Spaces.IsEtaleSpace.yoneda_map_iff Spaces.SurjectiveOnPoints.yoneda_map_iff)

end StackInGroupoids

/-- An étale atlas of an fppf sheaf, in particular of an algebraic space, induces an étale atlas of
its stack. -/
theorem Spaces.EtaleAtlas.etaleAtlas {F : Sheaf Scheme.fppfTopology.{u} (Type u)} {U : Scheme.{u}}
    {a : Scheme.fppfTopology.yoneda.obj U ⟶ F} (ha : Spaces.EtaleAtlas (U := U) a.hom) :
    AlgebraicGeometry.EtaleAtlas (X := (StackInGroupoids.ofSheaf F).toSchPseudofunctor) (U := U)
      (StackInGroupoids.ofSheafMap a) :=
  (StackInGroupoids.etaleAtlas_ofSheafMap_iff ⟨U, a.hom, ha⟩ a).2
    ha.isEtaleSpace_inf_surjectiveOnPoints

/-- A pseudofunctor representable by an algebraic space has an étale atlas, given by an étale atlas
of the algebraic space. -/
theorem IsRepresentableBySpace.exists_etaleAtlas {P : SchPseudofunctor.{u}}
    (hP : IsRepresentableBySpace P) :
    ∃ (U : Scheme.{u}) (a : (StackInGroupoids.ofScheme U).toSchPseudofunctor ⟶ P),
      EtaleAtlas a := by
  obtain ⟨F, φ, hF, hφ⟩ := (isRepresentableBySpace_iff P).1 hP
  obtain ⟨U, a, ha⟩ := hF.exists_etaleAtlas
  exact ⟨U, _, (Spaces.EtaleAtlas.etaleAtlas (a := ⟨a⟩) ha).comp_of_isEquivalence φ⟩

/-! ### Deligne-Mumford stacks -/

/-- An algebraic stack `X` is a *Deligne-Mumford stack* if it admits an étale atlas, that is, an
étale surjective morphism `U ⟶ X` from a scheme (Stacks, Definition 94.12.2 (03YO)). -/
@[stacks 03YO]
structure IsDeligneMumford (X : StackInGroupoids.{u}) : Prop where
  /-- A Deligne-Mumford stack is an algebraic stack. -/
  isAlgebraic : IsAlgebraicStack X
  /-- A Deligne-Mumford stack admits an étale surjective morphism from a scheme. -/
  atlas : ∃ (U : Scheme.{u}) (a : (StackInGroupoids.ofScheme U).toSchPseudofunctor ⟶
    X.toSchPseudofunctor), EtaleAtlas a

variable {X Y Z : StackInGroupoids.{u}}

/-- A stack in groupoids is a Deligne-Mumford stack exactly when its diagonal is representable by
algebraic spaces and it admits an étale atlas. -/
theorem isDeligneMumford_iff_isRepresentableBySpaces_diagonal_and_exists_etaleAtlas :
    IsDeligneMumford X ↔ IsRepresentableBySpaces (StackInGroupoids.diagonal X) ∧
      ∃ (U : Scheme.{u}) (a : (StackInGroupoids.ofScheme U).toSchPseudofunctor ⟶
        X.toSchPseudofunctor), EtaleAtlas a :=
  ⟨fun h ↦ ⟨h.isAlgebraic.diagonal, h.atlas⟩,
    fun ⟨hd, U, a, ha⟩ ↦ ⟨⟨hd, U, a, ha.smoothAtlas⟩, U, a, ha⟩⟩

namespace IsDeligneMumford

/-- The diagonal of a Deligne-Mumford stack is representable by algebraic spaces. -/
theorem diagonal (hX : IsDeligneMumford X) :
    IsRepresentableBySpaces (StackInGroupoids.diagonal X) :=
  hX.isAlgebraic.diagonal

/-- **Algebraic spaces are Deligne-Mumford stacks.** -/
theorem ofSpace {F : Sheaf Scheme.fppfTopology.{u} (Type u)} (hF : Spaces.IsAlgebraicSpace F.obj) :
    IsDeligneMumford (StackInGroupoids.ofSheaf F) :=
  have ⟨U, a, ha⟩ := hF.exists_etaleAtlas
  ⟨.ofSpace hF, U, _, Spaces.EtaleAtlas.etaleAtlas (a := ⟨a⟩) ha⟩

/-- **Schemes are Deligne-Mumford stacks.** -/
theorem ofScheme (X : Scheme.{u}) : IsDeligneMumford (StackInGroupoids.ofScheme X) :=
  ofSpace (.yoneda_obj X)

/-- **Stacks representable over a Deligne-Mumford stack.** If `f : X ⟶ Y` is representable by
algebraic spaces and `Y` is a Deligne-Mumford stack, then `X` is a Deligne-Mumford stack. -/
theorem of_isRepresentableBySpaces (hY : IsDeligneMumford Y)
    {f : X.toSchPseudofunctor ⟶ Y.toSchPseudofunctor} (hf : IsRepresentableBySpaces f) :
    IsDeligneMumford X where
  isAlgebraic := hY.isAlgebraic.of_isRepresentableBySpaces hf
  atlas := by
    obtain ⟨V, b, hb⟩ := hY.atlas
    simp only [etaleAtlas_iff_representableProperty] at hb ⊢
    exact exists_representableProperty_of_isRepresentableBySpaces
      (fun _ _ _ hw ↦ hw.isEtaleSpace_inf_surjectiveOnPoints) hf hb

/-- **Invariance under equivalence.** A stack in groupoids with a fibrewise equivalence to a
Deligne-Mumford stack is a Deligne-Mumford stack. -/
theorem of_equiv (hY : IsDeligneMumford Y) {f : X.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
    (hf : StackInGroupoids.Hom.IsFiberwiseEquiv f) : IsDeligneMumford X :=
  have (S : LocallyDiscrete Scheme.{u}ᵒᵖ) : (f.app S).toFunctor.IsEquivalence :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff f).1 hf S.as.unop
  hY.of_isRepresentableBySpaces (.of_isEquivalence f)

/-- A stack in groupoids which is representable by an algebraic space is a Deligne-Mumford stack. -/
theorem of_isRepresentableBySpace (hX : IsRepresentableBySpace X.toSchPseudofunctor) :
    IsDeligneMumford X := by
  obtain ⟨F, φ, hF, hφ⟩ := (isRepresentableBySpace_iff _).1 hX
  obtain ⟨e, he, -⟩ := StackInGroupoids.Hom.IsFiberwiseEquiv.exists_inv
    (X := StackInGroupoids.ofSheaf F) (Y := X) (f := φ)
    ((StackInGroupoids.Hom.isFiberwiseEquiv_iff _).2 fun _ ↦ hφ _)
  exact (ofSpace hF).of_equiv he

/-- **2-fibre products of Deligne-Mumford stacks.** For morphisms `f : X ⟶ Z` and `g : Y ⟶ Z` of
stacks in groupoids, where `X` and `Y` are Deligne-Mumford stacks and the diagonal of `Z` is
representable by algebraic spaces, for instance an algebraic stack `Z`, the 2-fibre product
`X ×_Z Y` is a Deligne-Mumford stack. -/
theorem twoFiberProduct (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (hZ : IsRepresentableBySpaces (StackInGroupoids.diagonal Z))
    (f : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (g : Y.toSchPseudofunctor ⟶ Z.toSchPseudofunctor) :
    IsDeligneMumford (StackInGroupoids.twoFiberProduct f g) where
  isAlgebraic := hX.isAlgebraic.twoFiberProduct hY.isAlgebraic hZ f g
  atlas := by
    obtain ⟨U, a, ha⟩ := hX.atlas
    obtain ⟨V, b, hb⟩ := hY.atlas
    simp only [etaleAtlas_iff_representableProperty] at ha hb ⊢
    exact exists_representableProperty_twoFiberProduct
      (fun _ _ _ hw ↦ hw.isEtaleSpace_inf_surjectiveOnPoints) ha hb (hZ.of_diagonal _)

end IsDeligneMumford

/-- Being a Deligne-Mumford stack is invariant under fibrewise equivalence. -/
theorem isDeligneMumford_iff_of_isFiberwiseEquiv
    {f : X.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
    (hf : StackInGroupoids.Hom.IsFiberwiseEquiv f) : IsDeligneMumford X ↔ IsDeligneMumford Y := by
  obtain ⟨e, he, -⟩ := StackInGroupoids.Hom.IsFiberwiseEquiv.exists_inv hf
  exact ⟨fun h ↦ h.of_equiv he, fun h ↦ h.of_equiv hf⟩

end TauCeti.AlgebraicGeometry
