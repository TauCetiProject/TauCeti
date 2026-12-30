/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FormalScheme.Thickening

/-!
# A formal scheme as the colimit of its thickenings

A compatible family of maps from the thickenings of a formal scheme to a formal scheme
determines a unique map on the original formal scheme (`isColimitThickeningCocone`).
All the maps have the same underlying continuous map. Pushing forward the limit cone
of the quotient sheaves along this map recovers the map on structure sheaves.
Locality can then be checked on the zeroth thickening.

The equivalence `mapThickeningEquiv` identifies morphisms respecting two chosen ideals
of definition with natural transformations between the thickening diagrams.
`relativeReductionEquiv` restricts this equivalence to morphisms over a base.

## References

* A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique I*, Ch. I,
  10.6.2, 10.6.8 and 10.6.11.
* K. Fujiwara and F. Kato, *Foundations of Rigid Geometry I*, Ch. I, Proposition 1.4.1.
-/

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite

universe u

namespace TauCeti.FormalScheme

variable {X Y : FormalScheme.{u}} {𝒥 : X.IdealSheafData} (h : 𝒥.IsIdealOfDefinition)

/-- On presheafed spaces the inclusion is the identity on the space with the quotient
projection on the structure sheaf. -/
theorem thickeningι_toHom (n : ℕ) :
    (thickeningι h n).hom.toHom = ⟨𝟙 X.carrier, (𝒥 ^ (n + 1)).toQuotient.hom⟩ := by
  rw [thickeningι, IdealSheafData.IsIdealOfDefinition.quotientι_hom]
  rfl

/-- On the common space of the thickenings the transition acts by the canonical
factor map between quotient sheaves. -/
theorem thickeningTransition_toHom {m n : ℕ} (hmn : m ≤ n) :
    (ofScheme.map (thickeningTransition h hmn)).hom.toHom =
      ⟨𝟙 X.carrier, (thickeningSheafTransition 𝒥 hmn).hom⟩ := by
  let t : (thickening h m).toPresheafedSpace ⟶ (thickening h n).toPresheafedSpace :=
    ⟨𝟙 X.carrier, (thickeningSheafTransition 𝒥 hmn).hom⟩
  have ht : t ≫ (thickeningι h n).hom.toHom = (thickeningι h m).hom.toHom := by
    rw [thickeningι_toHom, thickeningι_toHom]
    -- Pushforward along the identity leaves the quotient factor map unchanged.
    exact congrArg (fun c ↦ PresheafedSpace.Hom.mk (X := (thickening h m).toPresheafedSpace)
      (Y := X.toPresheafedSpace) (𝟙 X.carrier) c)
      (congrArg (fun f ↦ f.hom) (toQuotient_thickeningSheafTransition (𝒥 := 𝒥) hmn))
  let g : ofScheme.obj (thickening h m) ⟶ ofScheme.obj (thickening h n) :=
    InducedCategory.homMk ⟨t, fun x ↦
      LocallyRingedSpace.isLocalHom_stalkMap_of_comp_eq_of_surjective t
        (thickeningι h n).hom (thickeningι h m).hom ht x
        ((h.pow (Nat.succ_pos n)).quotientι_stalkMap_surjective _)⟩
  have hg : ofScheme.map (thickeningTransition h hmn) = g := by
    apply (cancel_mono (thickeningι h n)).mp
    rw [thickeningTransition_thickeningι]
    exact InducedCategory.hom_ext (LocallyRingedSpace.Hom.ext' ht.symm)
  exact congrArg (fun f ↦ f.hom.toHom) hg

private theorem thickening_cocone_comp (s : Cocone (thickeningDiagram h ⋙ ofScheme))
    {m n : ℕ} (hmn : m ≤ n) :
    PresheafedSpace.comp (X := (thickening h m).toPresheafedSpace)
      (Y := (thickening h n).toPresheafedSpace) (Z := s.pt.toPresheafedSpace)
      ⟨𝟙 X.carrier, (thickeningSheafTransition 𝒥 hmn).hom⟩ (s.ι.app n).hom.toHom =
        (s.ι.app m).hom.toHom := by
  refine (congrArg (fun t ↦ PresheafedSpace.comp t (s.ι.app n).hom.toHom)
    (thickeningTransition_toHom h hmn).symm).trans ?_
  exact congrArg (fun f ↦ f.hom.toHom) (s.w (homOfLE hmn))

private theorem exists_thickening_maps (s : Cocone (thickeningDiagram h ⋙ ofScheme)) :
    ∃ (b : X.carrier ⟶ s.pt.carrier)
      (c : ∀ n : ℕ, s.pt.presheaf ⟶ b _* (𝒥 ^ (n + 1)).quotient.obj),
      ∀ n, (s.ι.app n).hom.toHom = ⟨b, c n⟩ := by
  let b : X.carrier ⟶ s.pt.carrier := (s.ι.app 0).hom.base
  suffices ∀ n : ℕ, ∃ c : s.pt.presheaf ⟶ b _* (𝒥 ^ (n + 1)).quotient.obj,
      (s.ι.app n).hom.toHom = ⟨b, c⟩ by
    choose c hc using this
    exact ⟨b, c, hc⟩
  intro n
  have e : (s.ι.app n).hom.base = b := by
    exact congrArg PresheafedSpace.Hom.base (thickening_cocone_comp h s (Nat.zero_le n))
  rw [← e]
  exact ⟨(s.ι.app n).hom.c, rfl⟩

private theorem existsUnique_thickening_desc (s : Cocone (thickeningDiagram h ⋙ ofScheme))
    (b : X.carrier ⟶ s.pt.carrier)
    (c : ∀ n : ℕ, s.pt.presheaf ⟶ b _* (𝒥 ^ (n + 1)).quotient.obj)
    (hc : ∀ n, (s.ι.app n).hom.toHom = ⟨b, c n⟩) :
    ∃! d : s.pt.presheaf ⟶ b _* X.presheaf, ∀ n : ℕ,
      d ≫ (TopCat.Presheaf.pushforward _ b).map (𝒥 ^ (n + 1)).toQuotient.hom = c n := by
  let P := sheafToPresheaf (Opens.grothendieckTopology X) CommRingCat.{u} ⋙
    TopCat.Presheaf.pushforward _ b
  have : PreservesLimitsOfShape ℕᵒᵖ (TopCat.Presheaf.pushforward CommRingCat.{u} b) := by
    unfold TopCat.Presheaf.pushforward
    infer_instance
  let L := isLimitOfPreserves P h.isLimitThickeningSheafCone
  have compat {m n : ℕ} (hmn : m ≤ n) :
      c n ≫ (TopCat.Presheaf.pushforward _ b).map (thickeningSheafTransition 𝒥 hmn).hom =
        c m := by
    have w := thickening_cocone_comp h s hmn
    rw [hc, hc] at w
    exact eq_of_heq (PresheafedSpace.Hom.mk.inj w).2
  let t : Cone (thickeningSheafDiagram 𝒥 ⋙ P) :=
    { pt := s.pt.presheaf
      π := { app := fun n ↦ c n.unop
             naturality := fun _ _ f ↦ (Category.id_comp _).trans (compat (leOfHom f.unop)).symm } }
  exact ⟨L.lift t, fun n ↦ L.fac t (op n), fun _ hd ↦ L.uniq t _ fun n ↦ hd n.unop⟩

/-- A formal scheme is the colimit in formal schemes of the ordinary schemes cut out
by the positive powers of any ideal of definition. -/
def isColimitThickeningCocone : IsColimit (thickeningCocone h) := by
  refine IsColimit.ofExistsUnique fun s ↦ ?_
  obtain ⟨b, c, hc⟩ := exists_thickening_maps h s
  obtain ⟨d, hd, hu⟩ := existsUnique_thickening_desc h s b c hc
  let g : X.toPresheafedSpace ⟶ s.pt.toPresheafedSpace := ⟨b, d⟩
  have fac (n : ℕ) : PresheafedSpace.comp (thickeningι h n).hom.toHom g =
      (s.ι.app n).hom.toHom := by
    rw [thickeningι_toHom, hc]
    exact PresheafedSpace.hext _ _ (Category.id_comp b) (heq_of_eq (hd n))
  let f : X ⟶ s.pt := InducedCategory.homMk ⟨g, fun x ↦
    LocallyRingedSpace.isLocalHom_stalkMap_of_comp_eq (thickeningι h 0).hom g
      (s.ι.app 0).hom (fac 0) ((h.pow (Nat.succ_pos 0)).quotientι_base_apply x)⟩
  refine ⟨f, fun n ↦ InducedCategory.hom_ext (LocallyRingedSpace.Hom.ext' (fac n)), ?_⟩
  intro l hl
  have w (n : ℕ) : PresheafedSpace.comp (thickeningι h n).hom.toHom l.hom.toHom =
      (s.ι.app n).hom.toHom := congrArg (fun a ↦ a.hom.toHom) (hl n)
  apply InducedCategory.hom_ext
  apply LocallyRingedSpace.Hom.ext'
  -- Both maps are now maps of presheafed spaces. Fix their common base before
  -- comparing the dependent presheaf components by uniqueness of the limit lift.
  change l.hom.toHom = g
  generalize l.hom.toHom = a at w ⊢
  obtain ⟨b', d'⟩ := a
  have e := w 0
  rw [thickeningι_toHom, hc] at e
  have eb : b' = b := congrArg PresheafedSpace.Hom.base e
  subst b'
  have ed : d' = d := hu d' fun n ↦ by
    have en := w n
    rw [thickeningι_toHom, hc] at en
    exact eq_of_heq (PresheafedSpace.Hom.mk.inj en).2
  subst d'
  rfl

variable {𝒦 : Y.IdealSheafData} (k : 𝒦.IsIdealOfDefinition)

/-- Morphisms respecting the chosen ideals of definition correspond to compatible
families of scheme morphisms on all thickenings. -/
def mapThickeningEquiv :
    { f : X ⟶ Y // 𝒦.extension f ≤ 𝒥 } ≃ (thickeningDiagram h ⟶ thickeningDiagram k) := by
  refine Equiv.ofBijective (fun f ↦ mapThickening h k f.val f.property) ⟨?_, ?_⟩
  · intro f g e
    refine Subtype.ext ((isColimitThickeningCocone h).hom_ext fun n ↦ ?_)
    exact (mapThickening_app_thickeningι h k f.val f.property n).symm.trans
      ((congrArg (fun a ↦ ofScheme.map (a.app n) ≫ thickeningι k n) e).trans
        (mapThickening_app_thickeningι h k g.val g.property n))
  · intro a
    let s := (Cocone.precompose (Functor.whiskerRight a ofScheme)).obj (thickeningCocone k)
    let f : X ⟶ Y := (isColimitThickeningCocone h).desc s
    have hf (n : ℕ) : thickeningι h n ≫ f = ofScheme.map (a.app n) ≫ thickeningι k n :=
      (isColimitThickeningCocone h).fac s n
    have he : 𝒦.extension f ≤ 𝒥 := by
      have h₀ := ((h.pow (Nat.succ_pos 0)).exists_ofScheme_map_comp_quotientι_eq_iff
        (k.pow (Nat.succ_pos 0)) f).mp ⟨a.app 0, (hf 0).symm⟩
      simpa only [pow_one] using h₀
    exact ⟨⟨f, he⟩, ((existsUnique_ofScheme_map_app_comp_thickeningι_eq_iff h k f).mpr he).unique
      (mapThickening_app_thickeningι h k f he) (fun n ↦ (hf n).symm)⟩

/-- Reduction is the existing map on thickenings. Use explicitly to preserve simplification
of an equivalence composed with its inverse. -/
theorem mapThickeningEquiv_apply (f : { f : X ⟶ Y // 𝒦.extension f ≤ 𝒥 }) :
    mapThickeningEquiv h k f = mapThickening h k f.val f.property := (rfl)

/-- The map reconstructed from a compatible family restricts to that family. -/
@[reassoc (attr := simp)]
theorem thickeningι_mapThickeningEquiv_symm (a : thickeningDiagram h ⟶ thickeningDiagram k)
    (n : ℕ) :
    thickeningι h n ≫ ((mapThickeningEquiv h k).symm a).val =
      ofScheme.map (a.app n) ≫ thickeningι k n := by
  have e := (mapThickeningEquiv h k).apply_symm_apply a
  rw [mapThickeningEquiv_apply] at e
  have hf := mapThickening_app_thickeningι h k _ ((mapThickeningEquiv h k).symm a).property n
  exact hf.symm.trans
    (congrArg (fun g ↦ ofScheme.map (g.app n) ≫ thickeningι k n) e)

variable {S : FormalScheme.{u}} {ℒ : S.IdealSheafData} (l : ℒ.IsIdealOfDefinition)
  {p : X ⟶ S} {q : Y ⟶ S}

/-- Relative morphisms correspond to compatible families over the base thickenings.
The target ideal must be the extension of the base ideal. The source ideal may be larger. -/
def relativeReductionEquiv (hp : ℒ.extension p ≤ 𝒥) (hq : ℒ.extension q = 𝒦) :
    { f : X ⟶ Y // f ≫ q = p } ≃
      { a : thickeningDiagram h ⟶ thickeningDiagram k //
        a ≫ mapThickening k l q hq.le = mapThickening h l p hp } := by
  refine (Equiv.subtypeSubtypeEquivSubtype (p := fun f : X ⟶ Y ↦ 𝒦.extension f ≤ 𝒥)
    (q := fun f ↦ f ≫ q = p)
    (fun hf ↦ IdealSheafData.extension_le_of_comp_eq hf hp hq.ge)).symm.trans
      ((mapThickeningEquiv h k).subtypeEquiv fun f ↦ ?_)
  rw [mapThickeningEquiv_apply, mapThickening_comp]
  have he : ℒ.extension (f.val ≫ q) ≤ 𝒥 := by
    rw [IdealSheafData.extension_comp, hq]
    exact f.property
  have e := (mapThickeningEquiv h l).injective.eq_iff (a := ⟨f.val ≫ q, he⟩) (b := ⟨p, hp⟩)
  rw [mapThickeningEquiv_apply, mapThickeningEquiv_apply] at e
  exact (e.trans Subtype.ext_iff).symm

variable (hp : ℒ.extension p ≤ 𝒥) (hq : ℒ.extension q = 𝒦)

@[simp]
theorem relativeReductionEquiv_apply (f : { f : X ⟶ Y // f ≫ q = p }) :
    (relativeReductionEquiv h k l hp hq f).val =
      mapThickening h k f.val (IdealSheafData.extension_le_of_comp_eq f.property hp hq.ge) := (rfl)

/-- Forgetting the base commutes with reconstructing the morphism from its reductions. -/
@[simp]
theorem relativeReductionEquiv_symm_apply
    (a : { a : thickeningDiagram h ⟶ thickeningDiagram k //
      a ≫ mapThickening k l q hq.le = mapThickening h l p hp }) :
    ((relativeReductionEquiv h k l hp hq).symm a).val =
      ((mapThickeningEquiv h k).symm a.val).val := (rfl)

end TauCeti.FormalScheme
