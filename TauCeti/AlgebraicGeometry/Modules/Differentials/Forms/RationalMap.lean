/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Birational.BirationalMap
public import TauCeti.AlgebraicGeometry.Birational.RationalMap.Composition
public import TauCeti.AlgebraicGeometry.Birational.RationalMap.Normal
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Forms.Pullback
import TauCeti.AlgebraicGeometry.Modules.Reflexive.Extension
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Normal
import TauCeti.AlgebraicGeometry.VectorBundle.GenericFiber.Basic

/-!
# Pullback of regular differential forms along rational maps

A rational map from a smooth integral scheme over a field into a proper scheme over the same
field is defined in codimension one. Pulling a regular form back on this domain gives a section
which extends uniquely to the source by Hartogs' theorem for locally free sheaves. This
construction agrees with ordinary pullback on every partial representative and reverses
composition when the first map is dominant. Birational maps between smooth proper integral
schemes therefore induce linear equivalences on global forms.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Theorem II.8.19
  and Exercise II.8.8.
-/

public section

open CategoryTheory
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme

universe u

noncomputable section

variable (k : Type u) [Field k] {X Y : Scheme.{u}}
  [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]

/-- For a smooth scheme over a field, pulling back regular forms to an open subscheme
whose complement has codimension at least two is bijective. -/
theorem Opens.bijective_differentialFormsPullback_of_two_le_coheight (U : X.Opens)
    [Smooth (X ↘ Spec (.of k))] (hU : ∀ x ∉ U, 2 ≤ Order.coheight x) (p : ℕ) :
    Function.Bijective (differentialFormsPullback k U.ι p) := by
  let F := differentialForms k (X ↘ Spec (.of k)) p
  have : F.IsFiniteType := by
    dsimp only [F]
    rw [← FiniteLocallyFreeSheaf.differentialForms_obj]
    infer_instance
  have : F.IsLocallyFree := by
    dsimp only [F]
    rw [← FiniteLocallyFreeSheaf.differentialForms_obj]
    infer_instance
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  have : IsNormalScheme X := .of_smooth (X ↘ Spec (.of k))
  have h := IsReflexive.isIso_restrictAdjunction_unit_app_of_two_le_coheight F U.ι
    (fun x hx ↦ hU x (by simpa only [Opens.opensRange_ι] using hx))
  have hu := Adjunction.unit_leftAdjointUniq_hom_app (restrictAdjunction U.ι)
    (pullbackPushforwardAdjunction U.ι) F
  have hi : IsIso (differentialFormsToPushforward k U.ι p) := by
    rw [differentialFormsToPushforward_def, Adjunction.homEquiv_unit, ← hu, Category.assoc]
    infer_instance
  have he := funext (differentialFormsToPushforward_app_top k U.ι p)
  rw [← he]
  exact ConcreteCategory.bijective_of_isIso _

/-- On a smooth integral scheme over a field, a regular differential form is determined
by its restriction to any nonempty open subscheme. -/
theorem Opens.injective_differentialFormsPullback (U : X.Opens)
    [IsIntegral X] [Smooth (X ↘ Spec (.of k))] [Nonempty U] (p : ℕ) :
    Function.Injective (differentialFormsPullback k U.ι p) := by
  let F := differentialForms k (X ↘ Spec (.of k)) p
  let E := FiniteLocallyFreeSheaf.differentialForms k X p
  let RestrictsInjectively (M : X.Modules) : Prop :=
    Function.Injective (M.presheaf.map U.leTop.op)
  have hE : RestrictsInjectively E.obj := by
    intro s t h
    apply E.sectionsToGenericFiber_injective ⊤
    simpa only [FiniteLocallyFreeSheaf.sectionsToGenericFiber_restrict] using
      congrArg (E.sectionsToGenericFiber U) h
  have hi : RestrictsInjectively F :=
    (congrArg RestrictsInjectively (FiniteLocallyFreeSheaf.differentialForms_obj k X p)).mp hE
  intro s t h
  rw [differentialFormsPullback_apply, differentialFormsPullback_apply] at h
  have hsec := (ConcreteCategory.bijective_of_isIso
    ((differentialFormsPullbackHom k U.ι p).app ⊤)).1 h
  have hrestrict (v : Γ(F, ⊤)) :
      U.ι.pullbackSectionsLE F U ⊤ (by rw [Opens.ι_preimage_self])
        (F.presheaf.map U.leTop.op v) = U.ι.pullbackSections F ⊤ v := by
    exact (U.ι.pullbackSectionsLE_map F ⊤ ⊤ U.ι.preimage_top.ge U.leTop
      (by rw [Opens.ι_preimage_self]) v).trans
      (U.ι.pullbackSectionsLE_top F v)
  apply hi
  apply (F.bijective_pullbackSectionsLE_ι U ⊤ rfl).1
  exact (hrestrict s).trans (hsec.trans (hrestrict t).symm)

variable [IsIntegral X] [Smooth (X ↘ Spec (.of k))] [IsProper (Y ↘ Spec (.of k))]

private theorem bijective_pullbackOnDomain (f : X ⤏ Y)
    [f.IsOver (X ↘ Spec (.of k)) (Y ↘ Spec (.of k))] (p : ℕ) :
    Function.Bijective (TauCeti.AlgebraicGeometry.differentialFormsPullback k
      (f.toPartialMapOver (X ↘ Spec (.of k)) (Y ↘ Spec (.of k))).domain.ι p) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  have : IsNormalScheme X := .of_smooth (X ↘ Spec (.of k))
  apply Opens.bijective_differentialFormsPullback_of_two_le_coheight
  rw [f.toPartialMapOver_domain (X ↘ Spec (.of k)) (Y ↘ Spec (.of k))]
  exact fun _ hx ↦ f.two_le_coheight_of_notMem_domainOver hx

/-- The pullback on global differential forms along a rational map over a field, from a smooth
integral scheme to a proper scheme. It extends the ordinary pullback on the domain of definition. -/
def RationalMap.differentialFormsPullback (f : X ⤏ Y)
    [f.IsOver (X ↘ Spec (.of k)) (Y ↘ Spec (.of k))] (p : ℕ) :
    Γ(differentialForms k (Y ↘ Spec (.of k)) p, ⊤) →ₗ[k]
      Γ(differentialForms k (X ↘ Spec (.of k)) p, ⊤) := by
  let P := f.toPartialMapOver (X ↘ Spec (.of k)) (Y ↘ Spec (.of k))
  have : P.hom.IsOver (Spec (.of k)) := ⟨P.over _ _⟩
  let e := LinearEquiv.ofBijective _ (bijective_pullbackOnDomain k f p)
  exact e.symm.toLinearMap ∘ₗ TauCeti.AlgebraicGeometry.differentialFormsPullback k P.hom p

namespace RationalMap

variable (f : X ⤏ Y) [f.IsOver (X ↘ Spec (.of k)) (Y ↘ Spec (.of k))]

/-- Restricting the pullback along a rational map to its maximal domain gives the usual
pullback of differential forms there. -/
private theorem differentialFormsPullback_toPartialMapOver (p : ℕ)
    (s : Γ(differentialForms k (Y ↘ Spec (.of k)) p, ⊤)) :
    let P := f.toPartialMapOver (X ↘ Spec (.of k)) (Y ↘ Spec (.of k))
    letI : P.hom.IsOver (Spec (.of k)) := ⟨P.over _ _⟩
    TauCeti.AlgebraicGeometry.differentialFormsPullback k P.domain.ι p
        (f.differentialFormsPullback k p s) =
      TauCeti.AlgebraicGeometry.differentialFormsPullback k P.hom p s := by
  unfold RationalMap.differentialFormsPullback
  let P := f.toPartialMapOver (X ↘ Spec (.of k)) (Y ↘ Spec (.of k))
  exact (LinearEquiv.ofBijective
    (TauCeti.AlgebraicGeometry.differentialFormsPullback k P.domain.ι p)
    (bijective_pullbackOnDomain k f p)).apply_symm_apply _

/-- On any partial map representing a rational map, its pullback of regular differential
forms restricts to ordinary pullback along the representing morphism. -/
theorem differentialFormsPullback_eq_of_toRationalMap_eq (g : X.PartialMap Y)
    [g.IsOver (X ↘ Spec (.of k)) (Y ↘ Spec (.of k))] (hg : g.toRationalMap = f) (p : ℕ)
    (s : Γ(differentialForms k (Y ↘ Spec (.of k)) p, ⊤)) :
    letI : g.hom.IsOver (Spec (.of k)) := ⟨g.over _ _⟩
    TauCeti.AlgebraicGeometry.differentialFormsPullback k g.domain.ι p
        (f.differentialFormsPullback k p s) =
      TauCeti.AlgebraicGeometry.differentialFormsPullback k g.hom p s := by
  let P := f.toPartialMapOver (X ↘ Spec (.of k)) (Y ↘ Spec (.of k))
  have : g.hom.IsOver (Spec (.of k)) := ⟨g.over _ _⟩
  have : P.hom.IsOver (Spec (.of k)) := ⟨P.over _ _⟩
  have hdom : P.domain = f.domainOver (X ↘ Spec (.of k)) (Y ↘ Spec (.of k)) :=
    f.toPartialMapOver_domain _ _
  have h : g.domain ≤ P.domain := by
    rw [hdom, ← hg]
    exact g.le_domainOver_toRationalMap _ _
  let j := X.homOfLE h
  have : j.IsOver (Spec (.of k)) :=
    ⟨by rw [← Scheme.Opens.ι_comp_over, ← Scheme.Opens.ι_comp_over, X.homOfLE_ι_assoc]⟩
  have hj : j ≫ P.domain.ι = g.domain.ι := X.homOfLE_ι h
  have hjg : j ≫ P.hom = g.hom := g.homOfLE_comp_toPartialMapOver_hom _ _ hg h
  have hP := f.differentialFormsPullback_toPartialMapOver k p s
  dsimp only at hP ⊢
  rw [← TauCeti.AlgebraicGeometry.differentialFormsPullback_congr k hj p,
    ← TauCeti.AlgebraicGeometry.differentialFormsPullback_congr k hjg p,
    differentialFormsPullback_comp_apply, differentialFormsPullback_comp_apply, hP]

/-- If the rational map comes from a morphism, its pullback is the ordinary pullback of forms. -/
@[simp]
theorem differentialFormsPullback_hom_toRationalMap (g : X ⟶ Y) [g.IsOver (Spec (.of k))]
    (p : ℕ) :
    g.toRationalMap.differentialFormsPullback k p =
      TauCeti.AlgebraicGeometry.differentialFormsPullback k g p := by
  ext s
  have := Hom.isOver_toPartialMap (comp_over g (Spec (.of k)))
  have h := g.toRationalMap.differentialFormsPullback_eq_of_toRationalMap_eq k g.toPartialMap
    rfl p s
  have : g.toPartialMap.hom.IsOver (Spec (.of k)) := ⟨g.toPartialMap.over _ _⟩
  have he : g.toPartialMap.hom = (⊤ : X.Opens).ι ≫ g :=
    Scheme.Hom.toPartialMap_hom g
  rw [TauCeti.AlgebraicGeometry.differentialFormsPullback_congr k he p,
    differentialFormsPullback_comp_apply] at h
  have htop : Function.Injective (TauCeti.AlgebraicGeometry.differentialFormsPullback k
      (⊤ : X.Opens).ι p) :=
    ((⊤ : X.Opens).bijective_differentialFormsPullback_of_two_le_coheight k
      (fun x hx ↦ (hx (by simp)).elim) p).1
  exact htop h

/-- Pullback reverses composition of rational maps over a field when the first map is
dominant. The middle scheme is smooth and proper, and the final scheme is proper. -/
theorem differentialFormsPullback_comp [f.IsDominant]
    [Smooth (Y ↘ Spec (.of k))] [IsIntegral Y] {Z : Scheme.{u}} [Z.Over (Spec (.of k))]
    [IsProper (Z ↘ Spec (.of k))] (g : Y ⤏ Z)
    [g.IsOver (Y ↘ Spec (.of k)) (Z ↘ Spec (.of k))] (p : ℕ) :
    letI := f.isOver_comp_of_isDominant (sY := Y ↘ Spec (.of k)) (sX := X ↘ Spec (.of k))
      (sZ := Z ↘ Spec (.of k)) g
    (f.comp g).differentialFormsPullback k p =
      f.differentialFormsPullback k p ∘ₗ g.differentialFormsPullback k p := by
  have := f.isOver_comp_of_isDominant (sY := Y ↘ Spec (.of k)) (sX := X ↘ Spec (.of k))
    (sZ := Z ↘ Spec (.of k)) g
  let P := f.toPartialMapOver (X ↘ Spec (.of k)) (Y ↘ Spec (.of k))
  let Q := g.toPartialMapOver (Y ↘ Spec (.of k)) (Z ↘ Spec (.of k))
  have hP : P.toRationalMap = f := f.toRationalMap_toPartialMapOver _ _
  have hQ : Q.toRationalMap = g := g.toRationalMap_toPartialMapOver _ _
  have : IsDominant P.hom := P.isDominant_toRationalMap_iff.mp (hP.symm ▸ ‹f.IsDominant›)
  let C := P.comp Q
  have hC : C.toRationalMap = f.comp g :=
    (RationalMap.toRationalMap_comp P Q).symm.trans (by simp only [hP, hQ])
  have : C.IsOver (X ↘ Spec (.of k)) (Z ↘ Spec (.of k)) :=
    P.isOver_comp (sY := Y ↘ Spec (.of k)) Q
  -- Compare the pullbacks on the preimage of the second domain inside the first.
  let i : C.domain.toScheme ⟶ P.domain.toScheme :=
    (P.domain.ι.isoImage (P.hom ⁻¹ᵁ Q.domain)).inv ≫ (P.hom ⁻¹ᵁ Q.domain).ι
  let j : C.domain.toScheme ⟶ Q.domain.toScheme :=
    (P.domain.ι.isoImage (P.hom ⁻¹ᵁ Q.domain)).inv ≫ P.hom ∣_ Q.domain
  have hi : i ≫ P.domain.ι = C.domain.ι := P.domain.ι.isoImage_inv_ι _
  have hj : j ≫ Q.domain.ι = i ≫ P.hom := by
    simp only [i, j, Category.assoc, morphismRestrict_ι]
  have hCj : C.hom = j ≫ Q.hom :=
    (PartialMap.comp_hom P Q).trans (Category.assoc _ _ _).symm
  have : P.hom.IsOver (Spec (.of k)) := ⟨P.over _ _⟩
  have : Q.hom.IsOver (Spec (.of k)) := ⟨Q.over _ _⟩
  have : C.hom.IsOver (Spec (.of k)) := ⟨C.over _ _⟩
  have : i.IsOver (Spec (.of k)) := ⟨by
    rw [← Opens.ι_comp_over, ← Opens.ι_comp_over (U := C.domain), reassoc_of% hi]⟩
  have : j.IsOver (Spec (.of k)) := ⟨by
    rw [← Opens.ι_comp_over, reassoc_of% hj, HomIsOver.comp_over, HomIsOver.comp_over]⟩
  have : Nonempty C.domain := C.dense_domain.nonempty.to_subtype
  ext s
  apply C.domain.injective_differentialFormsPullback k p
  rw [LinearMap.comp_apply, (f.comp g).differentialFormsPullback_eq_of_toRationalMap_eq k C hC,
    TauCeti.AlgebraicGeometry.differentialFormsPullback_congr k hCj p,
    ← TauCeti.AlgebraicGeometry.differentialFormsPullback_congr k hi p,
    differentialFormsPullback_comp_apply k j Q.hom,
    differentialFormsPullback_comp_apply k i P.domain.ι,
    f.differentialFormsPullback_eq_of_toRationalMap_eq k P hP,
    ← differentialFormsPullback_comp_apply k i P.hom,
    ← TauCeti.AlgebraicGeometry.differentialFormsPullback_congr k hj p,
    differentialFormsPullback_comp_apply k j Q.domain.ι,
    g.differentialFormsPullback_eq_of_toRationalMap_eq k Q hQ]

end RationalMap

namespace BirationalMap

variable [IsProper (X ↘ Spec (.of k))] [IsIntegral Y] [Smooth (Y ↘ Spec (.of k))]
  (f : X.BirationalMap Y) [f.IsOver (X ↘ Spec (.of k)) (Y ↘ Spec (.of k))]

/-- A birational map of smooth proper integral schemes induces a linear equivalence of
global differential forms, with inverse given by pullback along the inverse rational map. -/
def differentialFormsPullbackEquiv (p : ℕ) :
    Γ(differentialForms k (Y ↘ Spec (.of k)) p, ⊤) ≃ₗ[k]
      Γ(differentialForms k (X ↘ Spec (.of k)) p, ⊤) :=
  LinearEquiv.ofLinearMap (f.hom.differentialFormsPullback k p)
    (f.inv.differentialFormsPullback k p)
    ((f.hom.differentialFormsPullback_comp k f.inv p).symm.trans (by
      simp only [f.hom_comp_inv_id, RationalMap.differentialFormsPullback_hom_toRationalMap,
        TauCeti.AlgebraicGeometry.differentialFormsPullback_id]))
    ((f.inv.differentialFormsPullback_comp k f.hom p).symm.trans (by
      simp only [f.inv_comp_hom_id, RationalMap.differentialFormsPullback_hom_toRationalMap,
        TauCeti.AlgebraicGeometry.differentialFormsPullback_id]))

/-- The forward linear map of the equivalence is pullback along the forward rational map. -/
@[simp]
theorem differentialFormsPullbackEquiv_toLinearMap (p : ℕ) :
    (f.differentialFormsPullbackEquiv k p).toLinearMap = f.hom.differentialFormsPullback k p :=
  (rfl)

/-- The inverse linear map of the equivalence is pullback along the inverse rational map. -/
@[simp]
theorem differentialFormsPullbackEquiv_symm_toLinearMap (p : ℕ) :
    (f.differentialFormsPullbackEquiv k p).symm.toLinearMap = f.inv.differentialFormsPullback k p :=
  (rfl)

end BirationalMap

end

end AlgebraicGeometry.Scheme
