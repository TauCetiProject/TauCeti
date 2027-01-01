/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.BaseChangeSection
public import TauCeti.CategoryTheory.Comma.Over.Pullback
import TauCeti.CategoryTheory.Monoidal.Cartesian.Over.MonHom

/-!
# Base change of a monoid scheme with the base as the first factor

The monoid structure on `S' ×_S G` over `S'` is transported from the monoidal pullback functor
through pullback symmetry. Its unit is the base change of the unit section of `G`. The morphisms
`S'' ×_S G ⟶ S' ×_S G` induced by `S'' ⟶ S'` and the iterated base change
`S'' ×_{S'} (S' ×_S G) ≅ S'' ×_S G` are compatible with the units and the multiplications, and
so is the pullback symmetry `S' ×_S G ≅ G ×_S S'` to the base change `(Over.pullback g).obj G`.
The identifications `S ×_S G ≅ G` and `S'' ×_{S'} (S' ×_S G) ≅ S'' ×_S G` of base changes along an
identity and along a composite are isomorphisms of monoid schemes
(`TauCeti.GroupScheme.baseChangeIdIso`, `TauCeti.GroupScheme.baseChangeCompIso`).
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
    Over.isoMk (pullbackSymmetry _ _) (by simp)
  let m := MonObj.ofIso e
  let one : 𝟙_ (Over S') ⟶ Over.mk (pullback.fst g G.hom) :=
    Over.homMk
      (baseChangeSection G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) (Over.mk g))
      (baseChangeSection_fst ..)
  have h : m.one = one := by
    apply Over.OverMorphism.ext
    have hε : (Functor.LaxMonoidal.ε (Over.pullback g)).left ≫ pullback.snd (𝟙 S) g =
        𝟙 S' := by simp
    have hε' : (Functor.LaxMonoidal.ε (Over.pullback g)).left ≫ pullback.fst (𝟙 S) g = g := by
      calc
        _ = (Functor.LaxMonoidal.ε (Over.pullback g)).left ≫
            (pullback.fst (𝟙 S) g ≫ 𝟙 S) := by simp
        _ = g := by
          rw [pullback.condition, ← Category.assoc, hε]
          simp
    -- Compare the transported unit by its two pullback projections.
    change (Functor.LaxMonoidal.ε (Over.pullback g) ≫ (Over.pullback g).map η[G] ≫ e.hom).left = _
    apply pullback.hom_ext
    · simpa [e, one] using
        (baseChangeSection_fst G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) (Over.mk g)).symm
    · simpa [e, one, hε'] using
        (baseChangeSection_snd G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) (Over.mk g)).symm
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

/-- The multiplication on `S' ×_S G` projects to the multiplication on `G`
applied to the projections of both inputs. -/
@[reassoc (attr := simp)]
theorem baseChangeMonObj_mul_left_snd :
    μ[Over.mk (pullback.fst g G.hom)].left ≫ pullback.snd g G.hom =
      pullback.map _ _ _ _ (pullback.snd g G.hom) (pullback.snd g G.hom) g
        pullback.condition pullback.condition ≫ μ[G].left := by
  let e : (Over.pullback g).obj G ≅ Over.mk (pullback.fst g G.hom) :=
    Over.isoMk (pullbackSymmetry _ _) (by simp)
  -- Expose the multiplication field so the projection lemmas can see the product comparison.
  change ((e.inv ⊗ₘ e.inv) ≫ Functor.LaxMonoidal.μ (Over.pullback g) G G ≫
    (Over.pullback g).map μ[G] ≫ e.hom).left ≫ _ = _
  simp only [Over.comp_left, Category.assoc, e, Over.isoMk_hom_left,
    pullbackSymmetry_hom_comp_snd, Over.pullback_map_left, pullback.lift_fst]
  rw [← Category.assoc, ← Category.assoc]
  congr 1
  apply pullback.hom_ext
  · simp only [Category.assoc, Over.μ_pullback_left_fst_fst, Over.tensorHom_left,
      pullback.map, pullback.lift_fst, pullback.lift_fst_assoc, Over.mk_hom,
      Over.isoMk_inv_left, pullbackSymmetry_inv_comp_fst]
  · simp only [Category.assoc, Over.μ_pullback_left_fst_snd, Over.tensorHom_left,
      pullback.map, pullback.lift_snd, pullback.lift_snd_assoc, Over.mk_hom,
      Over.isoMk_inv_left, pullbackSymmetry_inv_comp_fst]

/-- The point of `G` underlying a product of points of `S' ×_S G` is the product of the
underlying points. -/
@[simp]
theorem baseChangePointToBase_mul {T : Over S'} (x y : T ⟶ Over.mk (pullback.fst g G.hom)) :
    baseChangePointToBase G.hom g (x * y) =
      HMul.hMul (α := (Over.map g).obj T ⟶ G) (β := (Over.map g).obj T ⟶ G)
        (baseChangePointToBase G.hom g x) (baseChangePointToBase G.hom g y) := by
  ext
  simp only [baseChangePointToBase_left, Hom.mul_def, Over.comp_left, Category.assoc,
    baseChangeMonObj_mul_left_snd, Over.lift_left]
  rw [← Category.assoc]
  congr 1
  apply pullback.hom_ext <;> simp

/-- The point of `G` underlying the unit point of `S' ×_S G` is the unit point. -/
@[simp]
theorem baseChangePointToBase_one {T : Over S'} :
    baseChangePointToBase G.hom g (1 : T ⟶ Over.mk (pullback.fst g G.hom)) =
      (1 : (Over.map g).obj T ⟶ G) := by
  ext
  simp only [baseChangePointToBase_left, Hom.one_def, Over.comp_left, Category.assoc,
    baseChangeMonObj_one_left_snd, Over.toUnit_left, Over.map_obj_hom]

/-- Left-ordered base change preserves products of points of a monoid scheme. -/
@[simp]
theorem _root_.CategoryTheory.Over.pullbackLeftHom_mul {T : Over S} (x y : T ⟶ G) :
    Over.pullbackLeftHom g (x * y) = Over.pullbackLeftHom g x * Over.pullbackLeftHom g y := by
  have h (f : T ⟶ G) :
      baseChangePointToBase G.hom g (Over.pullbackLeftHom g f) =
        Over.homMk (pullback.snd g T.hom) pullback.condition.symm ≫ f := by
    apply Over.OverMorphism.ext
    simp
  apply (baseChangePointEquiv G.hom g (Over.mk (pullback.fst g T.hom))).injective
  simp only [baseChangePointEquiv_apply, baseChangePointToBase_mul, h, MonObj.comp_mul]

/-- Left-ordered base change preserves the unit point of a monoid scheme. -/
@[simp]
theorem _root_.CategoryTheory.Over.pullbackLeftHom_one {T : Over S} :
    Over.pullbackLeftHom g (1 : T ⟶ G) = 1 := by
  apply (baseChangePointEquiv G.hom g (Over.mk (pullback.fst g T.hom))).injective
  simp only [baseChangePointEquiv_apply, baseChangePointToBase_one]
  apply Over.OverMorphism.ext
  simp [Hom.one_def, pullback.condition_assoc]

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
    let f' := Over.pullbackLeftHom g f
    let pG := pullback.map _ _ _ _ (pullback.snd g G.hom) (pullback.snd g G.hom) g
      pullback.condition pullback.condition
    let pH := pullback.map _ _ _ _ (pullback.snd g H.hom) (pullback.snd g H.hom) g
      pullback.condition pullback.condition
    have hproducts : pG ≫ (f ⊗ₘ f).left = (f' ⊗ₘ f').left ≫ pH := by
      apply pullback.hom_ext <;> simp [pG, pH, f', Over.tensorHom_left]
    have hm : μ[G].left ≫ f.left = (f ⊗ₘ f).left ≫ μ[H].left := by
      simpa only [Over.tensorHom_left] using Over.mul_hom_left f
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · simp [Over.tensorHom_left]
    · calc
        _ = pG ≫ ((f ⊗ₘ f).left ≫ μ[H].left) := by
          simpa only [Over.comp_left, Category.assoc, Over.pullbackLeftHom_left,
            Over.pullbackLeftMap_snd, baseChangeMonObj_mul_left_snd_assoc, pG] using
            congrArg (pG ≫ ·) hm
        _ = _ := by
          simpa only [Over.comp_left, Category.assoc, baseChangeMonObj_mul_left_snd, pH, f']
            using congrArg (· ≫ μ[H].left) hproducts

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
        μ[Over.mk (pullback.fst g G.hom)].left := by
  apply pullback.hom_ext
  · simp
  · simp only [Category.assoc, pullback.lift_snd, Category.comp_id]
    rw [baseChangeMonObj_mul_left_snd, baseChangeMonObj_mul_left_snd, ← Category.assoc]
    congr 1
    apply pullback.hom_ext <;> simp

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
        μ[Over.mk (pullback.fst (t ≫ g) G.hom)].left := by
  -- The projection lemmas for `S'' ×_{S'} (S' ×_S G)` mention `(Over.mk _).hom`, which `rw`
  -- does not match against the plain projection.
  have h₁ := baseChangeMonObj_mul_left_fst (G := Over.mk (pullback.fst g G.hom)) t
  have h₂ := baseChangeMonObj_mul_left_snd (G := Over.mk (pullback.fst g G.hom)) t
  dsimp only [Over.mk_hom] at h₁ h₂
  apply pullback.hom_ext
  · rw [Category.assoc, pullbackRightPullbackFstIso_hom_fst, Category.assoc,
      baseChangeMonObj_mul_left_fst (t ≫ g), h₁]
    simp
  · rw [Category.assoc, pullbackRightPullbackFstIso_hom_snd, Category.assoc,
      baseChangeMonObj_mul_left_snd (t ≫ g), reassoc_of% h₂, baseChangeMonObj_mul_left_snd,
      ← Category.assoc, ← Category.assoc]
    congr 1
    apply pullback.hom_ext <;> simp

/-- The base change of a scheme `X` over `S` along `𝟙 S` is `X`: the projection `S ×_S X ⟶ X` is an
isomorphism over `S`. -/
def baseChangeIdIso (X : Over S) : Over.mk (pullback.fst (𝟙 S) X.hom) ≅ X :=
  Over.isoMk (asIso (pullback.snd (𝟙 S) X.hom)) (by simp [← pullback.condition])

/-- The identification `S ×_S X ≅ X` is the second projection. -/
@[simp]
theorem baseChangeIdIso_hom_left (X : Over S) :
    (baseChangeIdIso X).hom.left = pullback.snd (𝟙 S) X.hom :=
  (rfl)

/-- The identification `S ×_S G ≅ G` is a homomorphism of monoid schemes. -/
instance isMonHom_baseChangeIdIso_hom : IsMonHom (baseChangeIdIso G).hom where
  one_hom := by
    ext1
    simp
  mul_hom := by
    ext1
    simp [Over.tensorHom_left]

/-- For a scheme `X` over `S` and morphisms `t : S'' ⟶ S'` and `g : S' ⟶ S`, the iterated base
change `S'' ×_{S'} (S' ×_S X)` is isomorphic over `S''` to the base change `S'' ×_S X` along the
composite. -/
def baseChangeCompIso (X : Over S) (g : S' ⟶ S) (t : S'' ⟶ S') :
    Over.mk (pullback.fst t (Over.mk (pullback.fst g X.hom)).hom) ≅
      Over.mk (pullback.fst (t ≫ g) X.hom) :=
  Over.isoMk (pullbackRightPullbackFstIso g X.hom t) (by simp)

/-- The underlying morphism of `baseChangeCompIso` is the pasting isomorphism of pullbacks. -/
@[simp]
theorem baseChangeCompIso_hom_left (X : Over S) (g : S' ⟶ S) (t : S'' ⟶ S') :
    (baseChangeCompIso X g t).hom.left = (pullbackRightPullbackFstIso g X.hom t).hom :=
  (rfl)

/-- The identification `S'' ×_{S'} (S' ×_S G) ≅ S'' ×_S G` is a homomorphism of monoid schemes. -/
instance isMonHom_baseChangeCompIso_hom (t : S'' ⟶ S') :
    IsMonHom (baseChangeCompIso G g t).hom where
  one_hom := by
    ext1
    exact baseChangeMonObj_one_left_comp_pullbackRightPullbackFstIso_hom g t
  mul_hom := by
    ext1
    refine (baseChangeMonObj_mul_left_comp_pullbackRightPullbackFstIso_hom g t).trans ?_
    simp [Over.tensorHom_left]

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
    Over.isoMk (pullbackSymmetry _ _) (by simp)
  -- The inverse of `e` is `(pullbackSymmetry G.hom g).inv`, which is
  -- `(pullbackSymmetry g G.hom).hom`.
  have hsymm : (pullbackSymmetry G.hom g).inv = (pullbackSymmetry g G.hom).hom := by
    apply pullback.hom_ext <;> simp
  -- The multiplication of `baseChangeMonObj` is the one transported along `e` by
  -- `MonObj.ofIso`, for which `e.inv` is a monoid homomorphism.
  let := MonObj.ofIso e
  have h := Over.mul_hom_left e.inv
  simp only [e, Over.isoMk_inv_left, hsymm] at h
  exact h

end PullbackFunctor

end

end TauCeti.GroupScheme
