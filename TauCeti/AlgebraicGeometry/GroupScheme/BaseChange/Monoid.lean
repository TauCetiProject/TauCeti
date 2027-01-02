/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.BaseChangeSection
import TauCeti.CategoryTheory.Monoidal.Cartesian.Over
import TauCeti.CategoryTheory.Monoidal.Cartesian.Over.Points
import TauCeti.CategoryTheory.Monoidal.Cartesian.Over.MonHom

/-!
# Base change of a monoid scheme with the base as the first factor

The monoid structure on `S' ×_S G` over `S'` is transported from the monoidal pullback functor
through pullback symmetry. Its unit is the base change of the unit section of `G`. The morphisms
`S'' ×_S G ⟶ S' ×_S G` induced by `S'' ⟶ S'` and the iterated base change
`S'' ×_{S'} (S' ×_S G) ≅ S'' ×_S G` are compatible with the units and the multiplications, and
so is the pullback symmetry `S' ×_S G ≅ G ×_S S'` to the base change `(Over.pullback g).obj G`.
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti.AlgebraicGeometry

namespace TauCeti.GroupScheme

universe u

noncomputable section

variable {S S' : Scheme.{u}} {G : Over S} [MonObj G] (g : S' ⟶ S)

/-- The monoid structure on `S' ×_S G` over `S'`, with the base change of the unit
section of `G` as its unit. -/
abbrev baseChangeMonObj : MonObj (Over.mk (pullback.fst g G.hom)) :=
  letI := Functor.monObjObj (F := Over.pullback g) G
  let e : (Over.pullback g).obj G ≅ Over.mk (pullback.fst g G.hom) :=
    (Over.pullbackLeftIso g G.hom).symm
  let m := MonObj.ofIso e
  let one : 𝟙_ (Over S') ⟶ Over.mk (pullback.fst g G.hom) :=
    Over.homMk
      (baseChangeSection G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) (Over.mk g))
      (baseChangeSection_fst ..)
  have h : m.one = one := by
    apply Over.OverMorphism.ext
    -- The transported unit is the base change of `η[G]` followed by `e`. Compare its two pullback
    -- projections.
    rw [MonObj.ofIso_one, Functor.obj.η_def, Category.assoc]
    apply pullback.hom_ext
    · simpa [e, one] using
        (baseChangeSection_fst G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) (Over.mk g)).symm
    · refine Eq.trans ?_ ((Over.baseChange_section_left_fst g η[G]).trans
        (baseChangeSection_snd G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom)
          (Over.mk g)).symm)
      simp only [e, Over.comp_left, Category.assoc, Iso.symm_hom, Over.pullbackLeftIso_inv_left,
        pullbackSymmetry_inv_comp_snd]
  { m with
    one := one
    one_mul := by simpa only [h] using m.one_mul
    mul_one := by simpa only [h] using m.mul_one }

attribute [local instance] baseChangeMonObj

/-- The unit on `S' ×_S G` projects to the base morphism followed by the unit of `G`. -/
@[reassoc (attr := simp)]
theorem baseChangeMonObj_one_left_snd :
    η[Over.mk (pullback.fst g G.hom)].left ≫ pullback.snd g G.hom = g ≫ η[G].left :=
  baseChangeSection_snd G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) (Over.mk g)

/-- The unit on `S' ×_S G` is a section of the projection to `S'`. -/
@[reassoc (attr := simp)]
theorem baseChangeMonObj_one_left_fst :
    η[Over.mk (pullback.fst g G.hom)].left ≫ pullback.fst g G.hom = 𝟙 S' :=
  baseChangeSection_fst G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) (Over.mk g)

/-- The multiplication on `S' ×_S G` lies over `S'`. -/
@[reassoc (attr := simp)]
theorem baseChangeMonObj_mul_left_fst :
    μ[Over.mk (pullback.fst g G.hom)].left ≫ pullback.fst g G.hom =
      pullback.fst (pullback.fst g G.hom) (pullback.fst g G.hom) ≫ pullback.fst g G.hom :=
  Over.w μ[Over.mk (pullback.fst g G.hom)]

section PullbackFunctor

open scoped CategoryTheory.Obj

/-- The pullback symmetry `S' ×_S G ≅ G ×_S S'` carries the unit of `S' ×_S G` to the unit of the
base change `(Over.pullback g).obj G`. -/
@[reassoc]
theorem baseChangeMonObj_one_left_comp_pullbackSymmetry_hom :
    η[Over.mk (pullback.fst g G.hom)].left ≫ (pullbackSymmetry g G.hom).hom =
      η[(Over.pullback g).obj G].left := by
  apply pullback.hom_ext <;> simp

/-- The pullback symmetry `S' ×_S G ≅ G ×_S S'` is compatible with the multiplications of
`S' ×_S G` and of the base change `(Over.pullback g).obj G`; this holds by construction, since
the multiplication of `baseChangeMonObj` is transported along it. -/
@[reassoc]
theorem baseChangeMonObj_mul_left_comp_pullbackSymmetry_hom :
    μ[Over.mk (pullback.fst g G.hom)].left ≫ (pullbackSymmetry g G.hom).hom =
      pullback.map _ _ ((Over.pullback g).obj G).hom ((Over.pullback g).obj G).hom
        (pullbackSymmetry g G.hom).hom (pullbackSymmetry g G.hom).hom (𝟙 S') (by simp)
        (by simp) ≫ μ[(Over.pullback g).obj G].left := by
  let e : (Over.pullback g).obj G ≅ Over.mk (pullback.fst g G.hom) :=
    (Over.pullbackLeftIso g G.hom).symm
  -- The multiplication of `baseChangeMonObj` is the one transported along `e` by
  -- `MonObj.ofIso`, for which `e.inv` is a monoid homomorphism.
  let := MonObj.ofIso e
  have h := Over.mul_hom_left e.inv
  simp only [e, Iso.symm_inv, Over.pullbackLeftIso_hom_left] at h
  exact h

/-- The multiplication on `S' ×_S G` projects to the multiplication on `G`
applied to the projections of both inputs. -/
@[reassoc (attr := simp)]
theorem baseChangeMonObj_mul_left_snd :
    μ[Over.mk (pullback.fst g G.hom)].left ≫ pullback.snd g G.hom =
      pullback.map _ _ _ _ (pullback.snd g G.hom) (pullback.snd g G.hom) g
        pullback.condition pullback.condition ≫ μ[G].left := by
  simpa only [Over.mk_hom, pullbackSymmetry_hom_comp_fst, Category.id_comp] using
    Over.mul_left_comp_paste (G' := (Over.pullback g).obj G)
      (G'' := Over.mk (pullback.fst g G.hom)) pullback.condition
      (Over.mul_left_pullback_fst g G) (by simp)
      (baseChangeMonObj_mul_left_comp_pullbackSymmetry_hom g)

end PullbackFunctor

/-- The point of `G` underlying a product of points of `S' ×_S G` is the product of the
underlying points. -/
@[simp]
theorem _root_.CategoryTheory.Over.homEquivPullbackLeft_mul {T : Over S'}
    (x y : T ⟶ Over.mk (pullback.fst g G.hom)) :
    Over.homEquivPullbackLeft g G.hom T (x * y) =
      HMul.hMul (α := (Over.map g).obj T ⟶ G) (β := (Over.map g).obj T ⟶ G)
        (Over.homEquivPullbackLeft g G.hom T x) (Over.homEquivPullbackLeft g G.hom T y) := by
  simpa only [Over.homMulEquivOfIsPullback_apply] using
    map_mul (Over.homMulEquivOfIsPullback (G := G) (G' := Over.mk (pullback.fst g G.hom))
      (IsPullback.of_hasPullback g G.hom).flip
      (baseChangeMonObj_mul_left_snd g) T) x y

/-- The point of `G` underlying the unit point of `S' ×_S G` is the unit point. -/
@[simp]
theorem _root_.CategoryTheory.Over.homEquivPullbackLeft_one {T : Over S'} :
    Over.homEquivPullbackLeft g G.hom T (1 : T ⟶ Over.mk (pullback.fst g G.hom)) =
      (1 : (Over.map g).obj T ⟶ G) := by
  simpa only [Over.homMulEquivOfIsPullback_apply] using
    map_one (Over.homMulEquivOfIsPullback (G := G) (G' := Over.mk (pullback.fst g G.hom))
      (IsPullback.of_hasPullback g G.hom).flip
      (baseChangeMonObj_mul_left_snd g) T)

/-- Left-ordered base change preserves products of points of a monoid scheme. -/
@[simp]
theorem _root_.CategoryTheory.Over.pullbackLeftHom_mul {T : Over S} (x y : T ⟶ G) :
    Over.pullbackLeftHom g (x * y) = Over.pullbackLeftHom g x * Over.pullbackLeftHom g y := by
  have h (f : T ⟶ G) :
      Over.homEquivPullbackLeft g G.hom _ (Over.pullbackLeftHom g f) =
        Over.homEquivPullbackLeft g T.hom _ (𝟙 _) ≫ f := by
    simpa only [Category.id_comp] using
      Over.homEquivPullbackLeft_comp_pullbackLeftHom g f (𝟙 _)
  apply (Over.homEquivPullbackLeft g G.hom (Over.mk (pullback.fst g T.hom))).injective
  simp only [Over.homEquivPullbackLeft_mul, h, MonObj.comp_mul]

/-- Left-ordered base change preserves the unit point of a monoid scheme. -/
@[simp]
theorem _root_.CategoryTheory.Over.pullbackLeftHom_one {T : Over S} :
    Over.pullbackLeftHom g (1 : T ⟶ G) = 1 := by
  apply (Over.homEquivPullbackLeft g G.hom (Over.mk (pullback.fst g T.hom))).injective
  rw [Over.homEquivPullbackLeft_one]
  simpa only [Category.id_comp, MonObj.comp_one] using
    Over.homEquivPullbackLeft_comp_pullbackLeftHom g (1 : T ⟶ G) (𝟙 _)

/-- The left-ordered base change of a monoid-scheme homomorphism preserves the monoid laws. -/
instance _root_.AlgebraicGeometry.Scheme.Hom.isMonHom_pullbackLeftHom {H : Over S}
    [MonObj H] (f : G ⟶ H) [IsMonHom f] :
    IsMonHom (Over.pullbackLeftHom g f) where
  one_hom := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · simp
    · simp [Category.assoc]
  mul_hom := by
    apply Over.OverMorphism.ext
    rw [Over.comp_left, Over.comp_left, Over.tensorHom_left]
    -- The composite to `H` preserves multiplication by pasting the squares of `G` and `f`.
    have hw : (pullback.snd g G.hom ≫ f.left) ≫ H.hom = pullback.fst g G.hom ≫ g := by
      rw [Category.assoc, Over.w, pullback.condition]
    have hμ : μ[Over.mk (pullback.fst g G.hom)].left ≫ pullback.snd g G.hom ≫ f.left =
        pullback.map _ _ _ _ (pullback.snd g G.hom ≫ f.left) (pullback.snd g G.hom ≫ f.left) g
          hw.symm hw.symm ≫ μ[H].left := by
      simpa only [Over.mk_hom, Category.comp_id] using
        Over.mul_left_comp_paste (G'' := Over.mk (pullback.fst g G.hom)) (by simp)
          (Over.mul_hom_left f) pullback.condition.symm (baseChangeMonObj_mul_left_snd g)
    exact Over.mul_left_comp_of_mul_left_comp_comp (M := H) pullback.condition.symm
      (baseChangeMonObj_mul_left_snd g) (fun h₁ h₂ ↦ pullback.hom_ext h₂ h₁) (by simp)
      (by rw [Over.pullbackLeftHom_left, Over.pullbackLeftMap_snd]) hw hμ

variable {S'' : Scheme.{u}}

/-- The morphism `S'' ×_S G ⟶ S' ×_S G` induced by `b : S'' ⟶ S'` carries the unit of
`S'' ×_S G` to that of `S' ×_S G`. -/
@[reassoc]
theorem baseChangeMonObj_one_left_comp_pullbackMap (b : S'' ⟶ S') :
    η[Over.mk (pullback.fst (b ≫ g) G.hom)].left ≫
        pullback.map (b ≫ g) G.hom g G.hom b (𝟙 G.left) (𝟙 S) (by simp) (by simp) =
      b ≫ η[Over.mk (pullback.fst g G.hom)].left := by
  apply pullback.hom_ext <;> simp

/-- The morphism `S'' ×_S G ⟶ S' ×_S G` induced by `b : S'' ⟶ S'` is compatible with the
multiplications. -/
@[reassoc]
theorem baseChangeMonObj_mul_left_comp_pullbackMap (b : S'' ⟶ S') :
    μ[Over.mk (pullback.fst (b ≫ g) G.hom)].left ≫
        pullback.map (b ≫ g) G.hom g G.hom b (𝟙 G.left) (𝟙 S) (by simp) (by simp) =
      pullback.map (pullback.fst (b ≫ g) G.hom) (pullback.fst (b ≫ g) G.hom)
          (pullback.fst g G.hom) (pullback.fst g G.hom)
          (pullback.map (b ≫ g) G.hom g G.hom b (𝟙 G.left) (𝟙 S) (by simp) (by simp))
          (pullback.map (b ≫ g) G.hom g G.hom b (𝟙 G.left) (𝟙 S) (by simp) (by simp)) b
          (by simp) (by simp) ≫
        μ[Over.mk (pullback.fst g G.hom)].left :=
  Over.mul_left_comp_of_mul_left_comp_comp (M := G) pullback.condition.symm
    (baseChangeMonObj_mul_left_snd g) (fun h₁ h₂ ↦ pullback.hom_ext h₂ h₁)
    (pullback.lift_fst _ _ _) ((pullback.lift_snd _ _ _).trans (Category.comp_id _))
    pullback.condition.symm (baseChangeMonObj_mul_left_snd (b ≫ g))

/-- The iterated base change `S'' ×_{S'} (S' ×_S G) ≅ S'' ×_S G` carries the unit to the
unit. -/
@[reassoc]
theorem baseChangeMonObj_one_left_comp_pullbackRightPullbackFstIso_hom (t : S'' ⟶ S') :
    η[Over.mk (pullback.fst t (Over.mk (pullback.fst g G.hom)).hom)].left ≫
        (pullbackRightPullbackFstIso g G.hom t).hom =
      η[Over.mk (pullback.fst (t ≫ g) G.hom)].left := by
  apply pullback.hom_ext
  · rw [Category.assoc, pullbackRightPullbackFstIso_hom_fst]
    exact (baseChangeMonObj_one_left_fst (G := Over.mk (pullback.fst g G.hom)) t).trans
      (baseChangeMonObj_one_left_fst (t ≫ g)).symm
  · have h := baseChangeMonObj_one_left_snd (G := Over.mk (pullback.fst g G.hom)) t
    dsimp only [Over.mk_hom] at h
    rw [Category.assoc, pullbackRightPullbackFstIso_hom_snd, reassoc_of% h]
    simp

/-- The iterated base change `S'' ×_{S'} (S' ×_S G) ≅ S'' ×_S G` is compatible with the
multiplications. -/
@[reassoc]
theorem baseChangeMonObj_mul_left_comp_pullbackRightPullbackFstIso_hom (t : S'' ⟶ S') :
    μ[Over.mk (pullback.fst t (Over.mk (pullback.fst g G.hom)).hom)].left ≫
        (pullbackRightPullbackFstIso g G.hom t).hom =
      pullback.map (pullback.fst t (pullback.fst g G.hom)) (pullback.fst t (pullback.fst g G.hom))
          (pullback.fst (t ≫ g) G.hom) (pullback.fst (t ≫ g) G.hom)
          (pullbackRightPullbackFstIso g G.hom t).hom (pullbackRightPullbackFstIso g G.hom t).hom
          (𝟙 S'') (by simp) (by simp) ≫
        μ[Over.mk (pullback.fst (t ≫ g) G.hom)].left :=
  Over.mul_left_comp_of_mul_left_comp_comp (M := G) pullback.condition.symm
    (baseChangeMonObj_mul_left_snd (t ≫ g)) (fun h₁ h₂ ↦ pullback.hom_ext h₂ h₁)
    ((pullbackRightPullbackFstIso_hom_fst g G.hom t).trans (Category.comp_id _).symm)
    (pullbackRightPullbackFstIso_hom_snd g G.hom t)
    (by simp only [Over.mk_hom, Category.assoc, pullback.condition, pullback.condition_assoc])
    (Over.mul_left_comp_paste pullback.condition.symm (baseChangeMonObj_mul_left_snd g)
      pullback.condition.symm
      (baseChangeMonObj_mul_left_snd (G := Over.mk (pullback.fst g G.hom)) t))

end

end TauCeti.GroupScheme
