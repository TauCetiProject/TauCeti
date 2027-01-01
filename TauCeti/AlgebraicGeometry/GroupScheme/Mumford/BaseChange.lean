/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange.Monoid
public import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.Class

/-!
# The Mumford correspondence under base change

For a monoid scheme `G` over `S` and a morphism `g : S₁ ⟶ S`, the base change
`G_{S₁} = S₁ ×_S G` carries the monoid structure `baseChangeMonObj`. This file records how the
Mumford class of `G_{S₁}` behaves under the comparison morphisms between base changes: it
commutes with the restriction `G_{S₂} ⟶ G_{S₁}` along `b : S₂ ⟶ S₁`, and its triviality is
preserved by the identification of the base changes along equal morphisms, by the iterated
base change `S₂ ×_{S₁} G_{S₁} ≅ S₂ ×_S G`
(`mumfordClass_pullback_fiberToBaseChange_eq_one_iff_pullback_snd` for the restriction of a class on
`G_{S₁}`), and by the pullback symmetry
`S₁ ×_S G ≅ G ×_S S₁` to the base change `(Over.pullback g).obj G`. The Mumford class of the
restriction to `(Over.pullback g).obj G` of a class on `G` is the pullback of that of the class
(`pullback_map_fst_mumfordClass`).
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonObj
open TauCeti.AlgebraicGeometry

namespace TauCeti.GroupScheme

universe u

attribute [local instance] baseChangeMonObj

variable {S : Scheme.{u}} {G : Over S} [MonObj G]

/-- Restriction to the base change along `b ≫ g` of a line-bundle class on the base change of `G`
along `g` commutes with the Mumford class. -/
theorem pullback_map_mumfordClass_baseChange {S₁ S₂ : Scheme.{u}} (g : S₁ ⟶ S)
    (b : S₂ ⟶ S₁) (c : LineBundleClass (pullback g G.hom)) :
    LineBundleClass.pullback
        (pullback.map (pullback.fst (b ≫ g) G.hom) (pullback.fst (b ≫ g) G.hom)
          (pullback.fst g G.hom) (pullback.fst g G.hom)
          (pullback.map (b ≫ g) G.hom g G.hom b (𝟙 G.left) (𝟙 S) (by simp) (by simp))
          (pullback.map (b ≫ g) G.hom g G.hom b (𝟙 G.left) (𝟙 S) (by simp) (by simp)) b
          (by simp) (by simp))
        (mumfordClass (Over.mk (pullback.fst g G.hom)) c) =
      mumfordClass (Over.mk (pullback.fst (b ≫ g) G.hom))
        (LineBundleClass.pullback
          (pullback.map (b ≫ g) G.hom g G.hom b (𝟙 G.left) (𝟙 S) (by simp) (by simp)) c) :=
  pullback_map_mumfordClass (G := Over.mk (pullback.fst g G.hom))
    (H := Over.mk (pullback.fst (b ≫ g) G.hom)) b _ _
    (baseChangeMonObj_one_left_comp_pullbackMap g b)
    (baseChangeMonObj_mul_left_comp_pullbackMap g b) c

/-- Transporting a line-bundle class along the identification of the base changes of `G` along
two equal morphisms does not change whether its Mumford class is trivial. -/
theorem mumfordClass_pullback_congrHom_eq_one_iff {S' : Scheme.{u}} {g₁ g₂ : S' ⟶ S}
    (h : g₁ = g₂) (c : LineBundleClass (pullback g₂ G.hom)) :
    mumfordClass (Over.mk (pullback.fst g₁ G.hom))
        (LineBundleClass.pullback (pullback.congrHom h rfl).hom c) = 1 ↔
      mumfordClass (Over.mk (pullback.fst g₂ G.hom)) c = 1 :=
  Iff.of_eq (LineBundleClass.apply_pullback_congrHom_hom h
    (fun g c ↦ mumfordClass (Over.mk (pullback.fst g G.hom)) c = 1) c)

/-- The base change along `t` of the base change of `G` along `g` is the base change of `G` along
`t ≫ g`, through `pullbackRightPullbackFstIso`, and this identification preserves triviality of
Mumford classes. -/
theorem mumfordClass_pullback_pullbackRightPullbackFstIso_inv_eq_one_iff
    {S₁ S₂ : Scheme.{u}} (g : S₁ ⟶ S) (t : S₂ ⟶ S₁)
    (x : LineBundleClass (pullback t (Over.mk (pullback.fst g G.hom)).hom)) :
    mumfordClass (Over.mk (pullback.fst (t ≫ g) G.hom))
        (LineBundleClass.pullback (pullbackRightPullbackFstIso g G.hom t).inv x) = 1 ↔
      mumfordClass (Over.mk (pullback.fst t (Over.mk (pullback.fst g G.hom)).hom)) x = 1 := by
  have h := mumfordClass_pullback_eq_one_iff_of_isIso
    (G := Over.mk (pullback.fst (t ≫ g) G.hom))
    (H := Over.mk (pullback.fst t (Over.mk (pullback.fst g G.hom)).hom))
    (pullbackRightPullbackFstIso g G.hom t).hom (by simp)
    ((baseChangeMonObj_one_left_comp_pullbackRightPullbackFstIso_hom g t).trans
      (Category.id_comp _).symm)
    (baseChangeMonObj_mul_left_comp_pullbackRightPullbackFstIso_hom g t)
    (LineBundleClass.pullback (pullbackRightPullbackFstIso g G.hom t).inv x)
  rwa [LineBundleClass.pullback_comp, Iso.hom_inv_id, LineBundleClass.pullback_id, Iff.comm] at h

/-- The restriction to the base change along `b ≫ g` of a line-bundle class on the base change of
`G` along `g` has trivial Mumford class exactly when its pullback to the base change along `b` of
that base change does. -/
theorem mumfordClass_pullback_fiberToBaseChange_eq_one_iff_pullback_snd
    {S₁ S₂ : Scheme.{u}} (g : S₁ ⟶ S) (b : S₂ ⟶ S₁) (c : LineBundleClass (pullback g G.hom)) :
    mumfordClass (Over.mk (pullback.fst (b ≫ g) G.hom))
        (LineBundleClass.pullback (fiberToBaseChange (T := Over.mk g) G.hom b) c) = 1 ↔
      mumfordClass (Over.mk (pullback.fst b (Over.mk (pullback.fst g G.hom)).hom))
        (LineBundleClass.pullback (pullback.snd b (Over.mk (pullback.fst g G.hom)).hom) c) = 1 := by
  have h : fiberToBaseChange (T := Over.mk g) G.hom b =
      (pullbackRightPullbackFstIso g G.hom b).inv ≫
        pullback.snd b (Over.mk (pullback.fst g G.hom)).hom := by
    apply pullback.hom_ext <;> simp [fiberToBaseChange]
  rw [h, ← LineBundleClass.pullback_comp,
    mumfordClass_pullback_pullbackRightPullbackFstIso_inv_eq_one_iff]

section PullbackFunctor

open scoped CategoryTheory.Obj

/-- The pullback symmetry identifies the base change `Over.mk (pullback.fst s G.hom)`, with
`baseChangeMonObj`, and the base change `(Over.pullback s).obj G` of a monoid scheme, compatibly
with the units and multiplications, so it preserves triviality of Mumford classes. -/
theorem mumfordClass_pullback_pullbackSymmetry_hom_eq_one_iff {S' : Scheme.{u}} (s : S' ⟶ S)
    (x : LineBundleClass (pullback G.hom s)) :
    mumfordClass (Over.mk (pullback.fst s G.hom))
        (LineBundleClass.pullback (pullbackSymmetry s G.hom).hom x) = 1 ↔
      mumfordClass ((Over.pullback s).obj G) x = 1 :=
  mumfordClass_pullback_eq_one_iff_of_isIso (G := (Over.pullback s).obj G)
    (H := Over.mk (pullback.fst s G.hom)) (pullbackSymmetry s G.hom).hom (by simp)
    ((baseChangeMonObj_one_left_comp_pullbackSymmetry_hom s).trans (Category.id_comp _).symm)
    (baseChangeMonObj_mul_left_comp_pullbackSymmetry_hom s) x

/-- The Mumford class commutes with the base change `(Over.pullback s).obj G` of a monoid scheme `G`
along `s`, whose projection to `G` is the first projection of `G ×_S S'`. -/
theorem pullback_map_fst_mumfordClass {S' : Scheme.{u}} (s : S' ⟶ S) (c : LineBundleClass G.left) :
    LineBundleClass.pullback
        (pullback.map ((Over.pullback s).obj G).hom ((Over.pullback s).obj G).hom G.hom G.hom
          (pullback.fst G.hom s) (pullback.fst G.hom s) s pullback.condition.symm
          pullback.condition.symm) (mumfordClass G c) =
      mumfordClass ((Over.pullback s).obj G)
        (LineBundleClass.pullback (pullback.fst G.hom s) c) := by
  refine pullback_map_mumfordClass (H := (Over.pullback s).obj G) s _ _ ?_ ?_ c
  · rw [← baseChangeMonObj_one_left_comp_pullbackSymmetry_hom, Category.assoc,
      pullbackSymmetry_hom_comp_fst, baseChangeMonObj_one_left_snd]
  · let σ := (pullbackSymmetry s G.hom).hom
    rw [← cancel_epi (pullback.map (Over.mk (pullback.fst s G.hom)).hom
        (Over.mk (pullback.fst s G.hom)).hom ((Over.pullback s).obj G).hom
        ((Over.pullback s).obj G).hom σ σ (𝟙 S') (by simp [σ]) (by simp [σ])),
      ← Category.assoc, ← baseChangeMonObj_mul_left_comp_pullbackSymmetry_hom, Category.assoc,
      pullbackSymmetry_hom_comp_fst, baseChangeMonObj_mul_left_snd, ← Category.assoc]
    congr 1
    apply pullback.hom_ext <;> simp [σ]

end PullbackFunctor

end TauCeti.GroupScheme
