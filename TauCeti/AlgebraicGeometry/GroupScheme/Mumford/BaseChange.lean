/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange.Monoid
public import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.Class
import TauCeti.CategoryTheory.Comma.Over.Pullback
import TauCeti.CategoryTheory.Monoidal.Cartesian.Over

/-!
# The Mumford correspondence under base change

For a monoid scheme `G` over `S` and a morphism `g : S₁ ⟶ S`, the base change
`G_{S₁} = S₁ ×_S G` carries the monoid structure `baseChangeMonObj`. This file records how the
Mumford class of `G_{S₁}` behaves under the comparison morphisms between base changes: it
commutes with the restriction `G_{S₂} ⟶ G_{S₁}` along `b : S₂ ⟶ S₁`, and its triviality is
preserved by the identification of the base changes along equal morphisms and by the iterated
base change `S₂ ×_{S₁} G_{S₁} ≅ S₂ ×_S G`.

For the base change `(Over.pullback s).obj G = G ×_S S'` along `s : S' ⟶ S`, the Mumford class of
the pullback of `c` is the pullback of the Mumford class of `c` along the canonical morphism
`G_{S'} ×_{S'} G_{S'} ⟶ G ×_S G` (`TauCeti.GroupScheme.mumfordClass_pullback_fst`).
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonObj MonoidalCategory CartesianMonoidalCategory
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

section PullbackFunctor

open scoped CategoryTheory.Obj

/-- **The Mumford class under base change.** For `s : S' ⟶ S`, the Mumford class of the pullback
of `c` to the base change `G_{S'} = (Over.pullback s).obj G` is the pullback of the Mumford class of
`c` along the canonical morphism `G_{S'} ×_{S'} G_{S'} ≅ (G ×_S G)_{S'} ⟶ G ×_S G`. -/
theorem mumfordClass_pullback_fst {S' : Scheme.{u}} (s : S' ⟶ S) (c : LineBundleClass G.left) :
    mumfordClass ((Over.pullback s).obj G) (LineBundleClass.pullback (pullback.fst G.hom s) c) =
      LineBundleClass.pullback
        ((Functor.LaxMonoidal.μ (Over.pullback s) G G).left ≫ pullback.fst (G ⊗ G).hom s)
        (mumfordClass G c) := by
  let H := (Over.pullback s).obj G
  let e := ((Over.mapPullbackAdj s).homEquiv (H ⊗ H) G).symm
  -- The comparison morphism is the transpose of the pair of base-changed projections.
  have hp : ((Over.mapPullbackAdj s).homEquiv _ _).symm
      (Functor.LaxMonoidal.μ (Over.pullback s) G G) = lift (e (fst H H)) (e (snd H H)) := by
    rw [← Category.id_comp (Functor.LaxMonoidal.μ (Over.pullback s) G G), ← lift_fst_snd,
      Over.mapPullbackAdj_homEquiv_symm_lift_comp_μ]
  rw [← Over.mapPullbackAdj_homEquiv_symm_left, hp, mumfordClass_eq_pairing,
    mumfordClass_eq_pairing, LineBundleClass.pullback_pairing, lift_fst, lift_snd,
    LineBundleClass.pairing_pullback_fst]

/-- The two base changes `Over.mk (pullback.fst s G.hom)`, with `baseChangeMonObj`, and
`(Over.pullback s).obj G` of a monoid scheme are identified by `pullbackSymmetry`, compatibly with
the units and multiplications, so they have the same classes with trivial Mumford class. -/
theorem mumfordClass_mk_pullback_snd_eq_one_iff_mumfordClass_pullback_fst_eq_one
    {S' : Scheme.{u}} (s : S' ⟶ S)
    (c : LineBundleClass G.left) :
    mumfordClass (Over.mk (pullback.fst s G.hom))
        (LineBundleClass.pullback (pullback.snd s G.hom) c) = 1 ↔
      mumfordClass ((Over.pullback s).obj G)
        (LineBundleClass.pullback (pullback.fst G.hom s) c) = 1 := by
  have h₁ : (Functor.LaxMonoidal.μ (Over.pullback s) G G).left ≫
      pullback.fst (pullback.fst G.hom G.hom ≫ G.hom) s ≫ pullback.fst G.hom G.hom =
      pullback.fst (pullback.snd G.hom s) (pullback.snd G.hom s) ≫ pullback.fst G.hom s :=
    Over.μ_pullback_left_fst_fst ..
  have h₂ : (Functor.LaxMonoidal.μ (Over.pullback s) G G).left ≫
      pullback.fst (pullback.fst G.hom G.hom ≫ G.hom) s ≫ pullback.snd G.hom G.hom =
      pullback.snd (pullback.snd G.hom s) (pullback.snd G.hom s) ≫ pullback.fst G.hom s :=
    Over.μ_pullback_left_fst_snd ..
  have h₃ : (Functor.LaxMonoidal.μ (Over.pullback s) G G).left ≫
      pullback.snd (pullback.fst G.hom G.hom ≫ G.hom) s =
      pullback.snd (pullback.snd G.hom s) (pullback.snd G.hom s) ≫ pullback.snd G.hom s :=
    Over.μ_pullback_left_snd ..
  have hmul : μ[Over.mk (pullback.fst s G.hom)].left ≫ (pullbackSymmetry s G.hom).hom =
      pullback.map _ _ ((Over.pullback s).obj G).hom ((Over.pullback s).obj G).hom
        (pullbackSymmetry s G.hom).hom (pullbackSymmetry s G.hom).hom (𝟙 S') (by simp)
        (by simp) ≫ μ[(Over.pullback s).obj G].left := by
    apply pullback.hom_ext
    · simp only [Category.assoc, pullbackSymmetry_hom_comp_fst, baseChangeMonObj_mul_left_snd]
      simp only [Over.tensorObj_left, Over.mk_left, Over.mk_hom, Over.pullback_obj_left,
        Over.pullback_obj_hom, Functor.obj.μ_def, Over.comp_left, Over.tensorObj_hom,
        Over.pullback_map_left, Category.assoc, limit.lift_π, PullbackCone.mk_pt,
        PullbackCone.mk_π_app]
      rw [← Category.assoc, ← Category.assoc]
      congr 1
      apply pullback.hom_ext
      · simp [h₁]
      · simp [h₂]
    · simp [h₃, pullback.condition]
  have h := mumfordClass_pullback_eq_one_iff_of_isIso (G := (Over.pullback s).obj G)
    (H := Over.mk (pullback.fst s G.hom)) (pullbackSymmetry s G.hom).hom (by simp)
    (by apply pullback.hom_ext <;> simp) hmul (LineBundleClass.pullback (pullback.fst G.hom s) c)
  rwa [LineBundleClass.pullback_comp, pullbackSymmetry_hom_comp_fst] at h

end PullbackFunctor

end TauCeti.GroupScheme
