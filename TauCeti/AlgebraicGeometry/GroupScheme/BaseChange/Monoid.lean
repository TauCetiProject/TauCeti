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
`S'' ×_{S'} (S' ×_S G) ≅ S'' ×_S G` are compatible with the units and the multiplications.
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

omit [MonObj G] in
/-- Reassociation of the left-ordered base changes of a monoid scheme. -/
def baseChangeMonoidCompIso (h : S'' ⟶ S') :
    Over.mk (pullback.fst h (Over.mk (pullback.fst g G.hom)).hom) ≅
      Over.mk (pullback.fst (h ≫ g) G.hom) :=
  Over.isoMk (pullbackRightPullbackFstIso g G.hom h) (by simp)

omit [MonObj G] in
/-- The forward map of the monoid comparison is the pullback associator. -/
@[simp]
theorem baseChangeMonoidCompIso_hom_left (h : S'' ⟶ S') :
    (baseChangeMonoidCompIso (G := G) g h).hom.left =
      (pullbackRightPullbackFstIso g G.hom h).hom :=
  Over.isoMk_hom_left _ _

omit [MonObj G] in
/-- The inverse map of the monoid comparison is inverse reassociation. -/
@[simp]
theorem baseChangeMonoidCompIso_inv_left (h : S'' ⟶ S') :
    (baseChangeMonoidCompIso (G := G) g h).inv.left =
      (pullbackRightPullbackFstIso g G.hom h).inv :=
  Over.isoMk_inv_left _ _

instance isMonHom_baseChangeMonoidCompIso_hom (h : S'' ⟶ S') :
    IsMonHom (baseChangeMonoidCompIso (G := G) g h).hom where
  one_hom := by
    apply Over.OverMorphism.ext
    exact baseChangeMonObj_one_left_comp_pullbackRightPullbackFstIso_hom (G := G) g h
  mul_hom := by
    apply Over.OverMorphism.ext
    rw [Over.comp_left, Over.comp_left, Over.tensorHom_left]
    exact baseChangeMonObj_mul_left_comp_pullbackRightPullbackFstIso_hom (G := G) g h

/-- The left-ordered base change along the identity is canonically the original family. -/
def baseChangeMonoidIdIso (G : Over S) : Over.mk (pullback.fst (𝟙 S) G.hom) ≅ G :=
  Over.isoMk (asIso (pullback.snd (𝟙 S) G.hom)) (by
    rw [asIso_hom, ← pullback.condition, Category.comp_id]
    exact rfl)

/-- The forward map of the identity base-change comparison is the second projection. -/
@[simp]
theorem baseChangeMonoidIdIso_hom_left (G : Over S) :
    (baseChangeMonoidIdIso G).hom.left = pullback.snd (𝟙 S) G.hom := by
  simp [baseChangeMonoidIdIso]

/-- The first projection of the inverse of the identity comparison is the structure map. -/
@[reassoc (attr := simp)]
theorem baseChangeMonoidIdIso_inv_left_fst (G : Over S) :
    (baseChangeMonoidIdIso G).inv.left ≫ pullback.fst (𝟙 S) G.hom = G.hom := by
  simpa only [Over.mk_hom] using (baseChangeMonoidIdIso G).inv.w

/-- The second projection of the inverse of the identity comparison is the identity. -/
@[reassoc (attr := simp)]
theorem baseChangeMonoidIdIso_inv_left_snd (G : Over S) :
    (baseChangeMonoidIdIso G).inv.left ≫ pullback.snd (𝟙 S) G.hom = 𝟙 G.left := by
  rw [← baseChangeMonoidIdIso_hom_left, ← Over.comp_left, Iso.inv_hom_id, Over.id_left]

instance isMonHom_baseChangeMonoidIdIso_hom : IsMonHom (baseChangeMonoidIdIso G).hom where
  one_hom := by
    apply Over.OverMorphism.ext
    simpa only [Over.comp_left, Category.id_comp, baseChangeMonoidIdIso_hom_left] using
      baseChangeMonObj_one_left_snd (G := G) (𝟙 S)
  mul_hom := by
    apply Over.OverMorphism.ext
    simpa only [Over.comp_left, Over.tensorHom_left, baseChangeMonoidIdIso_hom_left,
      Over.mk_hom] using baseChangeMonObj_mul_left_snd (G := G) (𝟙 S)

end

end TauCeti.GroupScheme
