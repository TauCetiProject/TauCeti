/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.CentralCharacter.Relative.FirstOrder.Transport
public import TauCeti.Algebra.Category.ModuleCat.CentralCharacter.Relative.Pullback

/-!
# Reductions of transported families, for lifts over fewer coefficients

Let `M` be a relative equivariant lift of the restriction of the family of character fibers
`(R, p) ↦ C_R(p)` along a functor `K : A' ⥤ A` of coefficient categories. Let `f : R ⟶ S` be a
morphism of `A'`, and let `g : p ⟶ p'` be an arrow of parameters over `K R` whose image under `f` is
an identity. Then a family over `p` and its transport along `g`, by `M`, have isomorphic reductions
along `f`, as for lifts over `A`
(`TauCeti.RelativeEquivariantLift.twistTransportReductionIsoPre`). If `M` is linear, the transport
of a first-order deformation has an extension class
(`TauCeti.RelativeEquivariantLift.transportExtClassPre`).

If `M` is the restriction of a lift `L` along the inclusion of a full subcategory, the canonical
comparison `TauCeti.RelativeEquivariantLift.twistLiftPreHom` of its values with those of `L`
identifies the isomorphisms of the reductions.

## Main definitions

* `TauCeti.RelativeEquivariantLift.twistTransportReductionIsoPre`: transport along arrows with
  trivial image does not change the reduction.
* `TauCeti.RelativeEquivariantLift.transportExtClassPre`: the extension class of the transport of a
  first-order deformation.

## Main results

* `TauCeti.RelativeEquivariantLift.twistTransportReductionIsoPre_comp_hom_app`: compatibility with
  composition.
* `TauCeti.RelativeEquivariantLift.transportExtClassPre_eq_deformationClass_twistLiftPre`: the
  extension class in terms of the twisting action.
* `TauCeti.RelativeEquivariantLift.map_twistLiftPreHom_transportIso_comp_reductionIso`: the
  comparison with the isomorphisms of the reductions of `L`.

## References

* Edward Frenkel, *Langlands Correspondence for Loop Groups* (2007), §1.3 and §10: categories
  attached to local parameters, in families.
-/

public section

open CategoryTheory MonoidalCategory MonoidalLeftAction Bicategory CommAlgCat
open scoped TensorProduct ModuleCat.Algebra

universe w' w v u v₀ u₀ v₁ u₁ u₂ v₃ u₃

namespace TauCeti.RelativeEquivariantLift

variable {k : Type w} [CommRing k] {Λ : Type v} [Ring Λ] [Algebra k Λ] [TopologicalSpace Λ]
  {A : Type u₀} [Category.{v₀} A] {Γ : A ⥤ Cat.{v₁, u₁}} {H : A ⥤ MonCat.{u₂}}
  {F : A ⥤ CommAlgCat.{u} k}
  {χ : ∀ R, Γ.obj R → (Subalgebra.center k Λ →ₐ[k] F.obj R)}
  {a : ∀ R, H.obj R →* RingAut (F.obj R ⊗[k] Λ)}
  {hR : ∀ R h r, a R h (algebraMap (F.obj R) (F.obj R ⊗[k] Λ) r) =
    algebraMap (F.obj R) (F.obj R ⊗[k] Λ) r}
  {ha : ∀ {R S : A} (f : R ⟶ S) (h : H.obj R) (x : F.obj R ⊗[k] Λ),
    Algebra.TensorProduct.map (F.map f).hom (AlgHom.id k Λ) (a R h x) =
      a S ((H.map f).hom h) (Algebra.TensorProduct.map (F.map f).hom (AlgHom.id k Λ) x)}
  {hc : ∀ R h, IsCoefficientwiseContinuous fun l ↦ (a R h).symm ((1 : F.obj R) ⊗ₜ[k] l)}
  {hz : ∀ R h (z : Subalgebra.center k Λ), a R h ((1 : F.obj R) ⊗ₜ[k] (z : Λ)) = 1 ⊗ₜ[k] (z : Λ)}
  {hχ : ∀ {R S : A} (f : R ⟶ S) (p : Γ.obj R),
    (F.map f).hom.comp (χ R p) = χ S ((Γ.map f).toFunctor.obj p)}
  {A' : Type u₃} [Category.{v₃} A'] {K : A' ⥤ A}

section Lift

variable (M : RelativeEquivariantLift ((prescribedParametersPre K).toPseudofunctor.comp
    (prescribedCharacterFamily χ a hR ha hc hz hχ)))
  {R S : A'} (f : R ⟶ S) {p p' p'' : Γ.obj (K.obj R)} {q q' : Γ.obj (K.obj S)}

/-- **Transport does not change the reduction**, for the value over `R` of a lift `M` of the
restricted family: if the image under `K f` of an arrow `g` is an identity, a family over the source
of `g` and its transport along `g` have isomorphic reductions along `K f`. This is
`TauCeti.RelativeEquivariantLift.twistTransportReductionIso` for the restricted data. -/
-- An abbreviation, so that the lemmas on `twistTransportReductionIso` apply to it.
noncomputable abbrev twistTransportReductionIsoPre (h : (Γ.map (K.map f)).toFunctor.obj p = q)
    (h' : (Γ.map (K.map f)).toFunctor.obj p' = q) (g : p ⟶ p')
    (hg : (Γ.map (K.map f)).toFunctor.map g ≫ eqToHom h' = eqToHom h) :
    (M.twistLiftPre R).transport g ⋙
        relativeDiscreteCentralCharacterModulesInclusion.{u} (χ (K.obj R) p') ⋙
          discreteReduction Λ (F.map (K.map f)) ≅
      relativeDiscreteCentralCharacterModulesInclusion (χ (K.obj R) p) ⋙
        discreteReduction Λ (F.map (K.map f)) :=
  twistTransportReductionIso (Γ := K ⋙ Γ) (H := K ⋙ H) (F := K ⋙ F)
    (χ := fun R ↦ χ (K.obj R)) (a := fun R ↦ a (K.obj R)) (hR := fun R ↦ hR (K.obj R))
    (ha := fun f ↦ ha (K.map f)) (hc := fun R ↦ hc (K.obj R)) (hz := fun R ↦ hz (K.obj R))
    (hχ := fun f ↦ hχ (K.map f))
    M.toCharacterFamilyPre (f := f) h h' g hg

/-- The isomorphisms of the reductions are compatible with composition of arrows, as in
`TauCeti.RelativeEquivariantLift.twistTransportReductionIso_comp_hom_app`. -/
theorem twistTransportReductionIsoPre_comp_hom_app
    (h : (Γ.map (K.map f)).toFunctor.obj p = q) (h' : (Γ.map (K.map f)).toFunctor.obj p' = q)
    (g : p ⟶ p') (hg : (Γ.map (K.map f)).toFunctor.map g ≫ eqToHom h' = eqToHom h)
    (g' : p' ⟶ p'') (gg' : p ⟶ p'') (hgg' : g ≫ g' = gg')
    (h₁ : (Γ.map (K.map f)).toFunctor.obj p' = q') (h₁' : (Γ.map (K.map f)).toFunctor.obj p'' = q')
    (hg' : (Γ.map (K.map f)).toFunctor.map g' ≫ eqToHom h₁' = eqToHom h₁)
    (h₂ : (Γ.map (K.map f)).toFunctor.obj p'' = q)
    (hgg : (Γ.map (K.map f)).toFunctor.map gg' ≫ eqToHom h₂ = eqToHom h)
    (N : (relativeDiscreteCentralCharacterModules.{u} (χ (K.obj R) p)).FullSubcategory) :
    (relativeDiscreteCentralCharacterModulesInclusion (χ (K.obj R) p'') ⋙
        discreteReduction Λ (F.map (K.map f))).map
          (((M.twistLiftPre R).transportComp g g' gg' hgg').hom.app N) ≫
        (M.twistTransportReductionIsoPre f h h₂ gg' hgg).hom.app N =
      (M.twistTransportReductionIsoPre f h₁ h₁' g' hg').hom.app
          (((M.twistLiftPre R).transport g).obj N) ≫
        (M.twistTransportReductionIsoPre f h h' g hg).hom.app N :=
  twistTransportReductionIso_comp_hom_app (Γ := K ⋙ Γ) (H := K ⋙ H) (F := K ⋙ F)
    (χ := fun R ↦ χ (K.obj R)) (a := fun R ↦ a (K.obj R)) (hR := fun R ↦ hR (K.obj R))
    (ha := fun f ↦ ha (K.map f)) (hc := fun R ↦ hc (K.obj R)) (hz := fun R ↦ hz (K.obj R))
    (hχ := fun f ↦ hχ (K.map f))
    M.toCharacterFamilyPre (f := f) h h' g hg g' gg' hgg' h₁ h₁' hg' h₂ hgg N

section ExtClass

open Abelian

variable [hL : M.IsLinear fun R ↦ F.obj (K.obj R)]
  (h : (Γ.map (K.map f)).toFunctor.obj p = q) (h' : (Γ.map (K.map f)).toFunctor.obj p' = q)
  (g : p ⟶ p') [hg' : IsIso g] (hg : (Γ.map (K.map f)).toFunctor.map g ≫ eqToHom h' = eqToHom h)
  {e : F.obj (K.obj R)} (hf : IsFirstOrderThickening (F.map (K.map f)) e)
  {N : (relativeDiscreteCentralCharacterModules.{u} (χ (K.obj R) p)).FullSubcategory}
  {N₀ : (discreteModules.{u} Λ).FullSubcategory}
  [HasExt.{w'} (discreteModules.{u} Λ).FullSubcategory]
  (hN : IsFlatToFirstOrder hf.mul_self N.obj)
  (θ : (relativeDiscreteCentralCharacterModulesInclusion (χ (K.obj R) p) ⋙
    discreteReduction Λ (F.map (K.map f))).obj N ≅ N₀)

/-- **The extension class of a transported deformation**, for a linear lift `M` of the restricted
family. This is `TauCeti.RelativeEquivariantLift.transportExtClass` for the restricted data. -/
-- An abbreviation, so that the lemmas on `transportExtClass` apply to it.
noncomputable abbrev transportExtClassPre : Ext.{w'} N₀ N₀ 1 :=
  transportExtClass (Γ := K ⋙ Γ) (H := K ⋙ H) (F := K ⋙ F)
    (χ := fun R ↦ χ (K.obj R)) (a := fun R ↦ a (K.obj R)) (hR := fun R ↦ hR (K.obj R))
    (ha := fun f ↦ ha (K.map f)) (hc := fun R ↦ hc (K.obj R)) (hz := fun R ↦ hz (K.obj R))
    (hχ := fun f ↦ hχ (K.map f))
    M.toCharacterFamilyPre (hL := M.isLinear_toCharacterFamilyPre (hM := hL)) (f := f) h h' g hg
    hf hN θ

/-- The class of a transported deformation is the class of its transport for the twisting action, as
in `TauCeti.RelativeEquivariantLift.transportExtClass_eq_deformationClass_twistLift`. -/
theorem transportExtClassPre_eq_deformationClass_twistLiftPre :
    M.transportExtClassPre f h h' g hg hf hN θ = hf.deformationClass
      (Y := (relativeDiscreteCentralCharacterModulesInclusion (χ (K.obj R) p')).obj
        (((M.twistLiftPre R).transport g).obj N))
      (isFlatToFirstOrder_twistLift_transport_obj_obj (Γ := K ⋙ Γ) (H := K ⋙ H) (F := K ⋙ F)
        (χ := fun R ↦ χ (K.obj R)) (a := fun R ↦ a (K.obj R)) (hR := fun R ↦ hR (K.obj R))
        (ha := fun f ↦ ha (K.map f)) (hc := fun R ↦ hc (K.obj R)) (hz := fun R ↦ hz (K.obj R))
        (hχ := fun f ↦ hχ (K.map f))
        M.toCharacterFamilyPre (hL := M.isLinear_toCharacterFamilyPre (hM := hL)) g hN)
      ((M.twistTransportReductionIsoPre f h h' g hg).app N ≪≫ θ) :=
  transportExtClass_eq_deformationClass_twistLift (Γ := K ⋙ Γ) (H := K ⋙ H) (F := K ⋙ F)
    (χ := fun R ↦ χ (K.obj R)) (a := fun R ↦ a (K.obj R)) (hR := fun R ↦ hR (K.obj R))
    (ha := fun f ↦ ha (K.map f)) (hc := fun R ↦ hc (K.obj R)) (hz := fun R ↦ hz (K.obj R))
    (hχ := fun f ↦ hχ (K.map f))
    M.toCharacterFamilyPre (hL := M.isLinear_toCharacterFamilyPre (hM := hL)) (f := f) h h' g hg
    hf hN θ

end ExtClass

end Lift

/-! ### Restriction to a full subcategory -/

section ObjectProperty

variable (P : ObjectProperty A)
  (L : RelativeEquivariantLift (prescribedCharacterFamily χ a hR ha hc hz hχ))
  {D D' : P.FullSubcategory} (f : D ⟶ D') {p p' : Γ.obj D.obj} {q : Γ.obj D'.obj}

/-- The comparisons of the prescribed base change functors with relative base change agree for the
original and the restricted data. -/
private theorem prescribedBaseChangeCharacterFamilyIso_ι_hom_app
    (h : (Γ.map f.hom).toFunctor.obj p = q)
    (M : (relativeDiscreteCentralCharacterModules.{u} (χ D.obj p)).FullSubcategory) :
    (prescribedBaseChangeCharacterFamilyIso (Γ := P.ι ⋙ Γ) (H := P.ι ⋙ H) (F := P.ι ⋙ F)
      (fun R ↦ χ (P.ι.obj R)) (fun R ↦ a (P.ι.obj R)) (fun R ↦ hR (P.ι.obj R))
      (fun f ↦ ha (P.ι.map f)) (fun R ↦ hc (P.ι.obj R)) (fun R ↦ hz (P.ι.obj R))
      (fun f ↦ hχ (P.ι.map f))
      f h).hom.app M =
      (prescribedBaseChangeCharacterFamilyIso χ a hR ha hc hz hχ f.hom h).hom.app M := by
  refine ObjectProperty.hom_ext _ (twistedBaseChange_hom_ext (a := a)
    (φ := (prescribedTransport f.hom h).hom) fun s m ↦ ?_)
  have h₁ := prescribedBaseChangeCharacterFamilyIso_hom_app_hom_hom_tmul
    (Γ := P.ι ⋙ Γ) (H := P.ι ⋙ H) (F := P.ι ⋙ F)
    (fun R ↦ χ (P.ι.obj R)) (fun R ↦ a (P.ι.obj R)) (fun R ↦ hR (P.ι.obj R))
    (fun f ↦ ha (P.ι.map f)) (fun R ↦ hc (P.ι.obj R)) (fun R ↦ hz (P.ι.obj R))
    (fun f ↦ hχ (P.ι.map f)) f h M s m
  have h₂ := twistedBaseChangeTmul_pre a P.ι
    (prescribedTransport (Γ := P.ι ⋙ Γ) (H := P.ι ⋙ H) f h).hom s (M := M.obj) m
  exact (congrArg _ h₂.symm).trans (h₁.trans
    (prescribedBaseChangeCharacterFamilyIso_hom_app_hom_hom_tmul χ a hR ha hc hz hχ f.hom h M s
      m).symm)

/-- The isomorphisms of the reductions for the restriction of `L`, before passing to the twisting
action, are those of `L`. -/
private theorem transportReductionIso_pullback_ι_hom_app
    (h : (Γ.map f.hom).toFunctor.obj p = q) (h' : (Γ.map f.hom).toFunctor.obj p' = q) (g : p ⟶ p')
    (hg : (Γ.map f.hom).toFunctor.map g ≫ eqToHom h' = eqToHom h)
    (M : (relativeDiscreteCentralCharacterModules.{u} (χ D.obj p)).FullSubcategory) :
    (transportReductionIso (Γ := P.ι ⋙ Γ) (H := P.ι ⋙ H) (F := P.ι ⋙ F)
      (χ := fun R ↦ χ (P.ι.obj R)) (a := fun R ↦ a (P.ι.obj R)) (hR := fun R ↦ hR (P.ι.obj R))
      (ha := fun f ↦ ha (P.ι.map f)) (hc := fun R ↦ hc (P.ι.obj R)) (hz := fun R ↦ hz (P.ι.obj R))
      (hχ := fun f ↦ hχ (P.ι.map f))
      (L.pullback P.ι).toCharacterFamilyPre (f := f) h h' g hg).hom.app M =
      (L.transportReductionIso (f := f.hom) h h' g hg).hom.app M := by
  have h₁ := transportReductionIso_hom_app_hom (Γ := P.ι ⋙ Γ) (H := P.ι ⋙ H) (F := P.ι ⋙ F)
    (χ := fun R ↦ χ (P.ι.obj R)) (a := fun R ↦ a (P.ι.obj R)) (hR := fun R ↦ hR (P.ι.obj R))
    (ha := fun f ↦ ha (P.ι.map f)) (hc := fun R ↦ hc (P.ι.obj R)) (hz := fun R ↦ hz (P.ι.obj R))
    (hχ := fun f ↦ hχ (P.ι.map f))
    (L.pullback P.ι).toCharacterFamilyPre (f := f) h h' g hg M
  have h₂ := L.transportReductionIso_hom_app_hom (f := f.hom) h h' g hg M
  have b := prescribedBaseChangeCharacterFamilyIso_ι_hom_app (hR := hR) (ha := ha) (hc := hc)
    (hz := hz) (hχ := hχ) P f h M
  have b' := congrArg Iso.inv (Iso.ext (prescribedBaseChangeCharacterFamilyIso_ι_hom_app (hR := hR)
    (ha := ha) (hc := hc) (hz := hz) (hχ := hχ) P f h' (((L.lift D.obj).transport g).obj M)) :
      Iso.app _ _ = (prescribedBaseChangeCharacterFamilyIso χ a hR ha hc hz hχ f.hom h').app _)
  have m := ((L.pullback P.ι).toCharacterFamilyPre_transportBaseChangeIsoOfMapEqId_hom_app f h h' g
    hg M).trans (L.pullback_ι_transportBaseChangeIsoOfMapEqId_hom_app P f h h' g hg M)
  -- The categories and functors over `D` and over `D.obj` agree by definition only, so the
  -- equations are composed as terms.
  have t := congrArg (fun φ ↦ (forgetCoefficients Λ (F.obj D'.obj)).map φ.hom)
    (congrArg₂ (· ≫ ·) b' (congrArg₂ (· ≫ ·) m b))
  have e := h₁.trans (t.trans h₂.symm)
  exact InducedCategory.hom_ext e

/-- The transport functors of the twisted lifts are identified with those of the lifts in the same
way for `L` and for its restriction. -/
private theorem twistLiftTransportIso_pullback_ι_hom_app (D : P.FullSubcategory)
    {p p' : Γ.obj D.obj} (g : p ⟶ p')
    (M : (relativeDiscreteCentralCharacterModules.{u} (χ D.obj p)).FullSubcategory) :
    (twistLiftTransportIso (Γ := P.ι ⋙ Γ) (H := P.ι ⋙ H) (F := P.ι ⋙ F)
      (χ := fun R ↦ χ (P.ι.obj R)) (a := fun R ↦ a (P.ι.obj R)) (hR := fun R ↦ hR (P.ι.obj R))
      (ha := fun f ↦ ha (P.ι.map f)) (hc := fun R ↦ hc (P.ι.obj R)) (hz := fun R ↦ hz (P.ι.obj R))
      (hχ := fun f ↦ hχ (P.ι.map f))
      (R := D) (L.pullback P.ι).toCharacterFamilyPre g).hom.app M =
      (L.twistLiftTransportIso g).hom.app M := by
  let τ := prescribedActionCharacterFamilyTrans (Γ := P.ι ⋙ Γ) (H := P.ι ⋙ H) (F := P.ι ⋙ F)
    (fun R ↦ χ (P.ι.obj R)) (fun R ↦ a (P.ι.obj R)) (fun R ↦ hR (P.ι.obj R))
    (fun f ↦ ha (P.ι.map f)) (fun R ↦ hc (P.ι.obj R)) (fun R ↦ hz (P.ι.obj R))
    (fun f ↦ hχ (P.ι.map f)) D
  let τ' := prescribedActionCharacterFamilyTrans χ a hR ha hc hz hχ D.obj
  let e := (L.lift D.obj).fiberEquivalence p
  -- The comparison of the inverse fiber comparisons is characterized by the counits.
  have h₁ := ((L.pullback P.ι).toCharacterFamilyPre.lift D
    ).functor_map_mapActionsInverseFiberIso_hom_app_comp_counit τ
      (fun _ ↦ Functor.isEquivalence_refl) p M
  have h₂ := (L.lift D.obj).functor_map_mapActionsInverseFiberIso_hom_app_comp_counit τ'
    (fun _ ↦ Functor.isEquivalence_refl) p M
  have h := e.functor.map_injective ((cancel_mono (e.counitIso.app M).hom).1 (h₁.trans h₂.symm))
  have h₃ := ((L.pullback P.ι).toCharacterFamilyPre.lift D).mapActionsTransportIso_hom_app τ
    (fun _ ↦ Functor.isEquivalence_refl) g M
  have h₄ := (L.lift D.obj).mapActionsTransportIso_hom_app τ'
    (fun _ ↦ Functor.isEquivalence_refl) g M
  rw [twistLiftTransportIso_eq, twistLiftTransportIso_eq]
  exact h₃.trans ((congrArg (fun t ↦ ((L.lift D.obj).fiberEquivalence p').functor.map
    (((L.lift D.obj).jointMap g).map t)) h).trans h₄.symm)

/-- **The comparison of the values of `L` and of its restriction respects the reductions**: it
identifies the isomorphisms between the reductions of a family and of its transport, for the two
lifts. -/
theorem map_twistLiftPreHom_transportIso_comp_reductionIso
    (h : (Γ.map f.hom).toFunctor.obj p = q) (h' : (Γ.map f.hom).toFunctor.obj p' = q) (g : p ⟶ p')
    (hg : (Γ.map f.hom).toFunctor.map g ≫ eqToHom h' = eqToHom h)
    (M : (relativeDiscreteCentralCharacterModules.{u} (χ D.obj p)).FullSubcategory) :
    (relativeDiscreteCentralCharacterModulesInclusion (χ D.obj p') ⋙
        discreteReduction Λ (F.map f.hom)).map
          (((twistLiftPreHom P L D).transportIso g).hom.app M) ≫
        (L.twistTransportReductionIso (f := f.hom) h h' g hg).hom.app M =
      ((L.pullback P.ι).twistTransportReductionIsoPre f h h' g hg).hom.app M := by
  let Q := relativeDiscreteCentralCharacterModulesInclusion (χ D.obj p') ⋙
    discreteReduction Λ (F.map f.hom)
  have h₁ := twistTransportReductionIso_hom_app (Γ := P.ι ⋙ Γ) (H := P.ι ⋙ H) (F := P.ι ⋙ F)
    (χ := fun R ↦ χ (P.ι.obj R)) (a := fun R ↦ a (P.ι.obj R)) (hR := fun R ↦ hR (P.ι.obj R))
    (ha := fun f ↦ ha (P.ι.map f)) (hc := fun R ↦ hc (P.ι.obj R)) (hz := fun R ↦ hz (P.ι.obj R))
    (hχ := fun f ↦ hχ (P.ι.map f))
    (L.pullback P.ι).toCharacterFamilyPre (f := f) h h' g hg M
  have h₂ := L.twistTransportReductionIso_hom_app (f := f.hom) h h' g hg M
  have a := congrArg Q.map (twistLiftTransportIso_pullback_ι_hom_app P L D g M)
  have b := transportReductionIso_pullback_ι_hom_app P L f h h' g hg M
  have c := (congrArg Q.map (twistLiftPreHom_transportIso_hom_app P L D g M)).trans (Q.map_id _)
  exact ((congrArg (· ≫ _) c).trans (Category.id_comp _)).trans
    (h₂.trans (h₁.trans (congrArg₂ (· ≫ ·) a b)).symm)

end ObjectProperty

end TauCeti.RelativeEquivariantLift
