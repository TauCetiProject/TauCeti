/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.RingedSpace.LocallyRingedSpace
public import Mathlib.RingTheory.Ideal.Maps
import TauCeti.Geometry.RingedSpace.PresheafedSpace.Basic

/-!
# Basic properties of locally ringed spaces and their morphisms

A morphism `f : X ⟶ Y` of locally ringed spaces which is surjective on points and whose maps on
sections `Γ(Y, U) ⟶ Γ(X, f⁻¹ U)` are all monomorphisms is an epimorphism
(`AlgebraicGeometry.LocallyRingedSpace.epi_of_base_surjective_of_c_app_mono`), deduced from the
presheafed-space criterion `AlgebraicGeometry.PresheafedSpace.epi_of_base_surjective_of_c_app_mono`.
We also record left/right cancellation of global-section maps of an isomorphism
(`iso_inv_c_app_top_comp_hom`, `iso_hom_c_app_top_comp_inv`) and stalk locality inherited from a
factorization by its second factor (`isLocalHom_stalkMap_of_comp_eq`), and by its first factor when
the second is surjective on stalks (`isLocalHom_stalkMap_of_comp_eq_of_surjective`). The stalk map
of a composite is computed on germs by `stalkMap_comp_apply`. If the stalk
map of `g` at `f x` is surjective, that of `f ≫ g` at `x` is surjective and every germ killed by the
latter is killed by the former, then the stalk map of `f` at `x` is bijective
(`stalkMap_bijective_of_comp`). In a commutative square `l ≫ f = g ≫ j` in which the stalk maps of
`l` and `j` are isomorphisms, the stalk maps of `f` and `g` are isomorphic as morphisms
(`arrowStalkMapIso`), and if moreover the stalk map of `g` is bijective, so is that of `f`
(`stalkMap_bijective_of_comp_eq_comp`). Generating the maximal ideal by the maximal ideal along a
stalk map passes to composites (`map_maximalIdeal_stalkMap_comp_eq`) and from a composite to its
first factor (`map_maximalIdeal_stalkMap_eq_of_comp`). The range on points of a composite is the
image of the range of the first morphism (`range_comp_base`), so it lies in the range of the second
one (`range_comp_base_subset`). The points of `X` sent into a subset by a composite are described
through the factors (`range_base_subset_preimage_iff`, `base_mem_iff_of_comp_eq`). Descent along
quotient maps is in `TauCeti.Geometry.RingedSpace.LocallyRingedSpace.Descent`.
-/

public section

open CategoryTheory Opposite

namespace AlgebraicGeometry

namespace LocallyRingedSpace

/-- The range on points of a composite `f ≫ g` of morphisms of locally ringed spaces is the image
under `g` of the range of `f`. -/
theorem range_comp_base {X Y Z : LocallyRingedSpace} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Set.range (f ≫ g).base = g.base '' Set.range f.base := by
  rw [comp_base, TopCat.coe_comp, Set.range_comp]

/-- The range on points of a composite `f ≫ g` of morphisms of locally ringed spaces lies in the
range of `g`. -/
theorem range_comp_base_subset {X Y Z : LocallyRingedSpace} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Set.range (f ≫ g).base ⊆ Set.range g.base := by
  rw [range_comp_base]
  exact Set.image_subset_range _ _

/-- The range on points of `f` lies in the preimage under `g` of a subset `W` exactly when the
range of `f ≫ g` lies in `W`. -/
theorem range_base_subset_preimage_iff {X Y Z : LocallyRingedSpace} {f : X ⟶ Y} {g : Y ⟶ Z}
    {W : Set Z} : Set.range f.base ⊆ g.base ⁻¹' W ↔ Set.range (f ≫ g).base ⊆ W := by
  rw [range_comp_base, Set.image_subset_iff]

/-- If `f ≫ g = h`, then `g` sends the image of a point under `f` into `W` exactly when `h` sends
the point into `W`. -/
theorem base_mem_iff_of_comp_eq {X Y Z : LocallyRingedSpace} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z}
    (e : f ≫ g = h) {W : Set Z} {x : X} : g.base (f.base x) ∈ W ↔ h.base x ∈ W := by
  rw [← e, comp_base, ConcreteCategory.comp_apply]

/-- If `f ≫ g = h`, then `g` sends the image of a point under `f` to its image under `h`. -/
theorem base_base_apply_of_comp_eq {X Y Z : LocallyRingedSpace} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z}
    (e : f ≫ g = h) (x : X) : g.base (f.base x) = h.base x := by
  rw [← e, comp_base, ConcreteCategory.comp_apply]

/-- The two ways around a commutative square `f ≫ g = f' ≫ g'` agree on points. -/
theorem base_base_apply_eq_of_comp_eq {X Y Y' Z : LocallyRingedSpace} {f : X ⟶ Y} {g : Y ⟶ Z}
    {f' : X ⟶ Y'} {g' : Y' ⟶ Z} (e : f ≫ g = f' ≫ g') (x : X) :
    g.base (f.base x) = g'.base (f'.base x) :=
  (base_base_apply_of_comp_eq e x).trans (base_base_apply_of_comp_eq rfl x).symm

/-- **A morphism of locally ringed spaces which is surjective on points and a monomorphism on
sections is an epimorphism.** -/
theorem epi_of_base_surjective_of_c_app_mono {X Y : LocallyRingedSpace} (f : X ⟶ Y)
    (h₁ : Function.Surjective f.base) (h₂ : ∀ U, Mono (f.c.app U)) : Epi f := by
  apply Functor.epi_of_epi_map LocallyRingedSpace.forgetToSheafedSpace
  apply Functor.epi_of_epi_map SheafedSpace.forgetToPresheafedSpace
  exact PresheafedSpace.epi_of_base_surjective_of_c_app_mono _ h₁ h₂

/-- Global-section maps of an isomorphism of locally ringed spaces cancel on the left. -/
@[reassoc (attr := simp)]
theorem iso_inv_c_app_top_comp_hom {Y₁ Y₂ : LocallyRingedSpace.{_}} (e : Y₁ ≅ Y₂) :
    (e.inv.c.app (op ⊤) : Y₁.presheaf.obj (op ⊤) ⟶ Y₂.presheaf.obj (op ⊤)) ≫ e.hom.c.app (op ⊤) =
      𝟙 (Y₁.presheaf.obj (op ⊤)) :=
  (LocallyRingedSpace.Γ.map_comp e.inv.op e.hom.op).symm.trans <| by
    rw [← op_comp, e.hom_inv_id, op_id, LocallyRingedSpace.Γ.map_id]; rfl

/-- Global-section maps of an isomorphism of locally ringed spaces cancel on the right. -/
@[reassoc (attr := simp)]
theorem iso_hom_c_app_top_comp_inv {Y₁ Y₂ : LocallyRingedSpace.{_}} (e : Y₁ ≅ Y₂) :
    (e.hom.c.app (op ⊤) : Y₂.presheaf.obj (op ⊤) ⟶ Y₁.presheaf.obj (op ⊤)) ≫ e.inv.c.app (op ⊤) =
      𝟙 (Y₂.presheaf.obj (op ⊤)) := iso_inv_c_app_top_comp_hom e.symm

/-- If `c : X ⟶ Y` and `g : Y.toPresheafedSpace ⟶ Z.toPresheafedSpace` compose to the underlying
morphism of `f : X ⟶ Z` and `c.base x' = x`, then the stalk map of `g` at `x` is local. -/
theorem isLocalHom_stalkMap_of_comp_eq {X Y Z : LocallyRingedSpace.{_}}
    (c : X ⟶ Y) (g : Y.toPresheafedSpace ⟶ Z.toPresheafedSpace) (f : X ⟶ Z)
    (hcomp : c.toHom ≫ g = f.toHom) {x' : X} {x : Y} (hx : c.base x' = x) :
    IsLocalHom (g.stalkMap x).hom := by
  subst hx
  have hloc : IsLocalHom ((c.toHom ≫ g).stalkMap x').hom := by
    rw [PresheafedSpace.stalkMap.congr_hom _ _ hcomp x', CommRingCat.hom_comp]
    have := isLocalHom_of_isIso (eqToHom (hcomp ▸ rfl :
      Z.presheaf.stalk ((c.toHom ≫ g).base x') = Z.presheaf.stalk (f.base x')))
    have := f.prop x'
    exact CommRingCat.isLocalHom_comp _ _
  rw [PresheafedSpace.stalkMap.comp] at hloc
  -- `rw [CommRingCat.hom_comp] at hloc` fails: `g.stalkMap (c.base x')` has domain at
  -- `(c.toHom ≫ g).base x'`, only definitionally equal to `g.base (c.base x')`.
  have : IsLocalHom ((c.toHom.stalkMap x').hom.comp (g.stalkMap (c.base x')).hom) := hloc
  exact isLocalHom_of_comp _ (c.toHom.stalkMap x').hom

/-- If `f : X.toPresheafedSpace ⟶ Y.toPresheafedSpace` and `g : Y ⟶ Z` compose to the underlying
morphism of `h : X ⟶ Z` and the stalk map of `g` at `f x` is surjective, then the stalk map of `f`
at `x` is local. -/
theorem isLocalHom_stalkMap_of_comp_eq_of_surjective {X Y Z : LocallyRingedSpace.{_}}
    (f : X.toPresheafedSpace ⟶ Y.toPresheafedSpace) (g : Y ⟶ Z) (h : X ⟶ Z)
    (hcomp : f ≫ g.toHom = h.toHom) (x : X) (hg : Function.Surjective (g.stalkMap (f.base x))) :
    IsLocalHom (f.stalkMap x).hom := by
  -- the stalk map of `h` is the surjective stalk map of `g` followed by that of `f`
  have hloc : IsLocalHom ((f ≫ g.toHom).stalkMap x).hom := by
    rw [hcomp]
    exact h.prop x
  rw [PresheafedSpace.stalkMap.comp] at hloc
  refine ⟨fun a ha ↦ ?_⟩
  obtain ⟨b, rfl⟩ := hg a
  exact (hloc.map_nonunit b ha).map _

/-- The stalk map of a composite `f ≫ g`, applied to a germ, is the stalk map of `g` followed by
that of `f`. -/
theorem stalkMap_comp_apply {X Y Z : LocallyRingedSpace.{_}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X)
    (b : Z.presheaf.stalk ((f ≫ g).base x)) :
    (f ≫ g).stalkMap x b = f.stalkMap x (g.stalkMap (f.base x) b) := by
  rw [stalkMap_comp]
  exact CommRingCat.comp_apply _ _ b

/-- Let `f : X ⟶ Y` and `g : Y ⟶ Z` be morphisms of locally ringed spaces and `x` a point of `X`.
If the stalk map of `g` at `f x` is surjective, the stalk map of `f ≫ g` at `x` is surjective,
and every germ killed by the stalk map of `f ≫ g` at `x` is killed by that of `g` at `f x`, then
the stalk map of `f` at `x` is bijective. -/
theorem stalkMap_bijective_of_comp {X Y Z : LocallyRingedSpace.{_}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (x : X) (hg : Function.Surjective (g.stalkMap (f.base x)))
    (hfg : Function.Surjective ((f ≫ g).stalkMap x))
    (hker : ∀ b, (f ≫ g).stalkMap x b = 0 → g.stalkMap (f.base x) b = 0) :
    Function.Bijective (f.stalkMap x) := by
  have e (b) : f.stalkMap x (g.stalkMap (f.base x) b) = (f ≫ g).stalkMap x b :=
    (stalkMap_comp_apply f g x b).symm
  refine ⟨(injective_iff_map_eq_zero (f.stalkMap x).hom).mpr fun a ha ↦ ?_, fun c ↦ ?_⟩
  · -- a germ killed by `f` comes from a germ killed by `f ≫ g`, hence killed by `g`
    obtain ⟨b, rfl⟩ := hg a
    exact hker b ((e b).symm.trans ha)
  · obtain ⟨b, rfl⟩ := hfg c
    exact ⟨_, e b⟩

/-- **Stalk maps in a commutative square.** Let `l ≫ f = g ≫ j` be a commutative square of locally
ringed spaces, with `l : W ⟶ X` and `j : Y ⟶ Z`. If the stalk maps of `l` at `w` and of `j` at `g w`
are isomorphisms, for instance if `l` and `j` are open immersions, then the stalk map of `f : X ⟶ Z`
at `l w` is isomorphic, as a morphism, to the stalk map of `g : W ⟶ Y` at `w`. -/
noncomputable def arrowStalkMapIso {W X Y Z : LocallyRingedSpace.{u}} {l : W ⟶ X} {f : X ⟶ Z}
    {g : W ⟶ Y} {j : Y ⟶ Z} (h : l ≫ f = g ≫ j) (w : W) [IsIso (l.stalkMap w)]
    [IsIso (j.stalkMap (g.base w))] :
    Arrow.mk (f.stalkMap (l.base w)) ≅ Arrow.mk (g.stalkMap w) :=
  Arrow.isoMk
    (Z.presheaf.stalkCongr (.of_eq (by
        rw [← ConcreteCategory.comp_apply, ← comp_base, h, comp_base, ConcreteCategory.comp_apply]))
      ≪≫ asIso (j.stalkMap (g.base w)))
    (asIso (l.stalkMap w)) (by
      have := stalkMap_congr_hom _ _ h w
      rw [stalkMap_comp, stalkMap_comp] at this
      simpa using this.symm)

section arrowStalkMapIso

variable {W X Y Z : LocallyRingedSpace.{u}} {l : W ⟶ X} {f : X ⟶ Z} {g : W ⟶ Y} {j : Y ⟶ Z}
  (h : l ≫ f = g ≫ j) (w : W) [IsIso (l.stalkMap w)] [IsIso (j.stalkMap (g.base w))]

/-- On sources, `arrowStalkMapIso` is the identification of the stalks of `Z` at the equal points
`f (l w)` and `j (g w)`, followed by the stalk map of `j`. -/
@[simp]
theorem arrowStalkMapIso_hom_left :
    (arrowStalkMapIso h w).hom.left =
      Z.presheaf.stalkSpecializes (specializes_of_eq (by
        rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← comp_base,
          ← comp_base, h])) ≫ j.stalkMap (g.base w) :=
  (rfl)

/-- On targets, `arrowStalkMapIso` is the stalk map of `l`. -/
@[simp]
theorem arrowStalkMapIso_hom_right : (arrowStalkMapIso h w).hom.right = l.stalkMap w :=
  (rfl)

/-- On sources, the inverse of `arrowStalkMapIso` is the inverse of the stalk map of `j`, followed
by the identification of the stalks of `Z` at the equal points `j (g w)` and `f (l w)`. -/
@[simp]
theorem arrowStalkMapIso_inv_left :
    (arrowStalkMapIso h w).inv.left =
      inv (j.stalkMap (g.base w)) ≫ Z.presheaf.stalkSpecializes (specializes_of_eq (by
        rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← comp_base,
          ← comp_base, h])) :=
  (rfl)

/-- On targets, the inverse of `arrowStalkMapIso` is the inverse of the stalk map of `l`. -/
@[simp]
theorem arrowStalkMapIso_inv_right : (arrowStalkMapIso h w).inv.right = inv (l.stalkMap w) :=
  (rfl)

end arrowStalkMapIso

section Bijective

variable {X Y Z : LocallyRingedSpace.{_}} {f : X ⟶ Y} {g : Y ⟶ Z} {x : X}

/-- If the stalk map of `f` at `x` is bijective, then that of `f ≫ g` at `x` is bijective exactly
when that of `g` at `f x` is. -/
theorem stalkMap_comp_bijective_iff (hf : Function.Bijective (f.stalkMap x).hom) :
    Function.Bijective ((f ≫ g).stalkMap x).hom ↔
      Function.Bijective (g.stalkMap (f.base x)).hom := by
  rw [← Function.Bijective.of_comp_iff' hf]
  exact iff_of_eq (congrArg Function.Bijective (funext (stalkMap_comp_apply f g x)))

/-- In a commutative square `i ≫ h = k ≫ j` of locally ringed spaces, if the stalk maps of `i` and
`k` at `w` and that of `j` at `k w` are bijective, so is that of `h` at `x = i w`. -/
theorem stalkMap_bijective_of_comp_eq_comp {W : LocallyRingedSpace.{_}} {i : W ⟶ X} {h : X ⟶ Z}
    {k : W ⟶ Y} {j : Y ⟶ Z} (e : i ≫ h = k ≫ j) {w : W} (hx : i.base w = x)
    (hi : Function.Bijective (i.stalkMap w).hom) (hk : Function.Bijective (k.stalkMap w).hom)
    (hj : Function.Bijective (j.stalkMap (k.base w)).hom) :
    Function.Bijective (h.stalkMap x).hom := by
  subst hx
  rw [← stalkMap_comp_bijective_iff hi, e]
  exact (stalkMap_comp_bijective_iff hk).mpr hj

end Bijective

section MaximalIdeal

open IsLocalRing

variable {X Y Z : LocallyRingedSpace.{_}} {f : X ⟶ Y} {g : Y ⟶ Z} {x : X}

/-- The extension of an ideal along the stalk map of a composite is computed in two steps. -/
theorem ideal_map_stalkMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) (x : X)
    (J : Ideal (Z.presheaf.stalk (g.base (f.base x)))) :
    Ideal.map ((f ≫ g).stalkMap x).hom J =
      (J.map (g.stalkMap (f.base x)).hom).map (f.stalkMap x).hom := by
  rw [Ideal.map_map]
  exact congrArg (fun φ : Z.presheaf.stalk (g.base (f.base x)) ⟶ X.presheaf.stalk x ↦ J.map φ.hom)
    (stalkMap_comp f g x)

/-- A stalk map sends the maximal ideal into the maximal ideal. -/
theorem map_maximalIdeal_stalkMap_le (f : X ⟶ Y) (x : X) :
    (maximalIdeal (Y.presheaf.stalk (f.base x))).map (f.stalkMap x).hom ≤
      maximalIdeal (X.presheaf.stalk x) :=
  ((local_hom_tfae (f.stalkMap x).hom).out 1 3).mp (f.prop x)

/-- If the maximal ideals generate the maximal ideals along the stalk maps of `f` at `x` and of
`g` at `f x`, they do so along the stalk map of `f ≫ g` at `x`. -/
theorem map_maximalIdeal_stalkMap_comp_eq
    (hf : (maximalIdeal (Y.presheaf.stalk (f.base x))).map (f.stalkMap x).hom =
      maximalIdeal (X.presheaf.stalk x))
    (hg : (maximalIdeal (Z.presheaf.stalk (g.base (f.base x)))).map (g.stalkMap (f.base x)).hom =
      maximalIdeal (Y.presheaf.stalk (f.base x))) :
    (maximalIdeal (Z.presheaf.stalk ((f ≫ g).base x))).map ((f ≫ g).stalkMap x).hom =
      maximalIdeal (X.presheaf.stalk x) :=
  (ideal_map_stalkMap_comp f g x _).trans ((congrArg (Ideal.map (f.stalkMap x).hom) hg).trans hf)

/-- If the maximal ideal generates the maximal ideal along the stalk map of `f ≫ g` at `x`, it does
so along that of `f` at `x`. -/
theorem map_maximalIdeal_stalkMap_eq_of_comp
    (h : (maximalIdeal (Z.presheaf.stalk ((f ≫ g).base x))).map ((f ≫ g).stalkMap x).hom =
      maximalIdeal (X.presheaf.stalk x)) :
    (maximalIdeal (Y.presheaf.stalk (f.base x))).map (f.stalkMap x).hom =
      maximalIdeal (X.presheaf.stalk x) :=
  le_antisymm (map_maximalIdeal_stalkMap_le f x) <| h.symm.trans_le <|
    (ideal_map_stalkMap_comp f g x _).trans_le <|
      Ideal.map_mono (map_maximalIdeal_stalkMap_le g (f.base x))

end MaximalIdeal

end LocallyRingedSpace

end AlgebraicGeometry
