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
Its components agree under restriction (`relativeReductionEquiv_restrict`).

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

private theorem thickening_cocone_comp (s : Cocone (thickeningDiagram h ⋙ ofScheme))
    {m n : ℕ} (hmn : m ≤ n) :
    PresheafedSpace.comp (X := (thickening h m).toPresheafedSpace)
      (Y := (thickening h n).toPresheafedSpace) (Z := s.pt.toPresheafedSpace)
      ⟨𝟙 X.carrier, (thickeningSheafTransition 𝒥 hmn).hom⟩ (s.ι.app n).hom.toHom =
        (s.ι.app m).hom.toHom := by
  refine (congrArg (fun t ↦ PresheafedSpace.comp t (s.ι.app n).hom.toHom)
    (thickeningTransition_toHom h hmn).symm).trans ?_
  exact congrArg (fun f ↦ f.hom.toHom) (s.w (homOfLE hmn))

-- The uses of erw below unfold the presheafed space of each thickening to the pair
-- consisting of X.carrier and the quotient presheaf, as required by PresheafedSpace.comp_id_base.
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
    have w := thickening_cocone_comp h s (Nat.zero_le n)
    erw [PresheafedSpace.comp_id_base] at w
    exact congrArg PresheafedSpace.Hom.base w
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
    erw [hc, hc, PresheafedSpace.comp_id_base] at w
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
    erw [thickeningι_toHom, hc, PresheafedSpace.comp_id_base, hd n]
    rfl
  let f : X ⟶ s.pt := InducedCategory.homMk ⟨g, fun x ↦
    LocallyRingedSpace.isLocalHom_stalkMap_of_comp_eq (thickeningι h 0).hom g
      (s.ι.app 0).hom (fac 0) ((h.pow (Nat.succ_pos 0)).quotientι_base_apply x)⟩
  refine ⟨f, fun n ↦ InducedCategory.hom_ext (LocallyRingedSpace.Hom.ext' (fac n)), ?_⟩
  intro l hl
  have w (n : ℕ) : PresheafedSpace.comp (thickeningι h n).hom.toHom l.hom.toHom =
      (s.ι.app n).hom.toHom := congrArg (fun a ↦ a.hom.toHom) (hl n)
  have key : l.hom.toHom = g := by
    -- Fix the common base before comparing the dependent presheaf components.
    generalize l.hom.toHom = a at w ⊢
    obtain ⟨b', d'⟩ := a
    -- Normalize each leg once for both the base and the presheaf comparisons.
    have eq_mk (n : ℕ) : PresheafedSpace.Hom.mk (X := (thickening h n).toPresheafedSpace)
        (Y := s.pt.toPresheafedSpace) b'
        (d' ≫ (TopCat.Presheaf.pushforward _ b').map (𝒥 ^ (n + 1)).toQuotient.hom) =
          ⟨b, c n⟩ := by
      have e := w n
      erw [thickeningι_toHom, hc, PresheafedSpace.comp_id_base] at e
      exact e
    have eb : b' = b := congrArg PresheafedSpace.Hom.base (eq_mk 0)
    subst b'
    have ed : d' = d := hu d' fun n ↦ by
      exact eq_of_heq (PresheafedSpace.Hom.mk.inj (eq_mk n)).2
    subst d'
    rfl
  exact InducedCategory.hom_ext (LocallyRingedSpace.Hom.ext' key)

/-- The descended map restricts to each leg of the cocone. -/
@[simp]
theorem thickeningι_isColimitThickeningCocone_desc
    (s : Cocone (thickeningDiagram h ⋙ ofScheme)) (n : ℕ) :
    thickeningι h n ≫ (isColimitThickeningCocone h).desc s = s.ι.app n :=
  (isColimitThickeningCocone h).fac s n

-- The reassoc attribute leaves the left side left-associated because the source of
-- desc is (thickeningCocone h).pt, which reduces to X only after unfolding the cocone.
@[simp]
theorem thickeningι_isColimitThickeningCocone_desc_assoc
    (s : Cocone (thickeningDiagram h ⋙ ofScheme)) (n : ℕ) {Z : FormalScheme.{u}} (g : s.pt ⟶ Z) :
    thickeningι h n ≫ (isColimitThickeningCocone h).desc s ≫ g = s.ι.app n ≫ g :=
  (Category.assoc (thickeningι h n) ((isColimitThickeningCocone h).desc s) g).symm.trans
    (congrArg (· ≫ g) (thickeningι_isColimitThickeningCocone_desc h s n))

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
      thickeningι_isColimitThickeningCocone_desc h s n
    have he : 𝒦.extension f ≤ 𝒥 := by
      have h₀ := ((h.pow (Nat.succ_pos 0)).exists_ofScheme_map_comp_quotientι_eq_iff
        (k.pow (Nat.succ_pos 0)) f).mp ⟨a.app 0, (hf 0).symm⟩
      simpa only [pow_one] using h₀
    exact ⟨⟨f, he⟩, ((existsUnique_ofScheme_map_app_comp_thickeningι_eq_iff h k f).mpr he).unique
      (mapThickening_app_thickeningι h k f he) (fun n ↦ (hf n).symm)⟩

/-- Reduction is the existing map on thickenings. -/
@[simp]
theorem mapThickeningEquiv_apply (f : { f : X ⟶ Y // 𝒦.extension f ≤ 𝒥 }) :
    mapThickeningEquiv h k f = mapThickening h k f.val f.property := (rfl)

/-- Reconstructing the reductions of a morphism recovers that morphism. -/
@[simp]
theorem mapThickeningEquiv_symm_mapThickening (f : X ⟶ Y) (hf : 𝒦.extension f ≤ 𝒥) :
    (mapThickeningEquiv h k).symm (mapThickening h k f hf) = ⟨f, hf⟩ :=
  (mapThickeningEquiv h k).symm_apply_apply ⟨f, hf⟩

/-- Reducing the reconstructed morphism recovers the compatible family. -/
@[simp]
theorem mapThickening_mapThickeningEquiv_symm (a : thickeningDiagram h ⟶ thickeningDiagram k)
    (hf : 𝒦.extension ((mapThickeningEquiv h k).symm a).val ≤ 𝒥) :
    mapThickening h k ((mapThickeningEquiv h k).symm a).val hf = a :=
  (mapThickeningEquiv h k).apply_symm_apply a

/-- The map reconstructed from a compatible family restricts to that family. -/
@[reassoc (attr := simp)]
theorem thickeningι_mapThickeningEquiv_symm (a : thickeningDiagram h ⟶ thickeningDiagram k)
    (n : ℕ) :
    thickeningι h n ≫ ((mapThickeningEquiv h k).symm a).val =
      ofScheme.map (a.app n) ≫ thickeningι k n := by
  have e := mapThickening_mapThickeningEquiv_symm h k a ((mapThickeningEquiv h k).symm a).property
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

/-- Restricting a component of the relative reduction gives its lower component. -/
@[simp↓]
theorem relativeReductionEquiv_restrict (f : { f : X ⟶ Y // f ≫ q = p }) {m n : ℕ}
    (hmn : m ≤ n) :
    restrictRelativeThickeningHom h k l hp hq hmn
      ⟨(relativeReductionEquiv h k l hp hq f).val.app n,
        NatTrans.congr_app (relativeReductionEquiv h k l hp hq f).property n⟩ =
      ⟨(relativeReductionEquiv h k l hp hq f).val.app m,
        NatTrans.congr_app (relativeReductionEquiv h k l hp hq f).property m⟩ := by
  apply Subtype.ext
  rw [restrictRelativeThickeningHom_eq_iff]
  -- The diagram maps for homOfLE hmn are the two thickening transitions by definition.
  exact (relativeReductionEquiv h k l hp hq f).val.naturality (homOfLE hmn)

/-- Forgetting the base commutes with reconstructing the morphism from its reductions. -/
@[simp]
theorem relativeReductionEquiv_symm_apply
    (a : { a : thickeningDiagram h ⟶ thickeningDiagram k //
      a ≫ mapThickening k l q hq.le = mapThickening h l p hp }) :
    ((relativeReductionEquiv h k l hp hq).symm a).val =
      ((mapThickeningEquiv h k).symm a.val).val := (rfl)

end TauCeti.FormalScheme
