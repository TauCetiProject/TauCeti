/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.CategoryTheory.Monoidal.Cartesian.Over.Action
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Over.Pullback
import TauCeti.Algebra.Category.Grp.Functor

/-!
# Equivariant morphisms between slices

Let `G` and `H` be group objects over `T`. Let the pullback of `G` to `S` act on `P` over `S`, and
the pullback of `H` to `X` act on `Q` over `X`. An equivariant morphism from `Q` to `P` lies over a
morphism `f : X ⟶ S` over `T` and is equivariant along a homomorphism `H ⟶ G`. We compose these
morphisms and compute their maps of total objects.

## Main declarations

* `CategoryTheory.Over.EquivariantHom`: equivariant morphisms over a map of bases.
* `CategoryTheory.Over.EquivariantHom.ext`: they are determined by the map of total objects.
* `CategoryTheory.Over.EquivariantHom.comp`: their composition.
-/

public section

open CategoryTheory Opposite

attribute [local instance] Over.cartesianMonoidalCategory

namespace CategoryTheory.Over

variable {C : Type*} [Category* C] [Limits.HasPullbacks C] {T S X Y : C}
  {s : S ⟶ T} {x : X ⟶ T} {y : Y ⟶ T} {G H L : Grp (Over T)}

/-- A morphism `Q ⟶ P` over `f : X ⟶ S`, where `f` is a morphism over `T`. The pullbacks of
`H` along `x : X ⟶ T` and of `G` along `s : S ⟶ T` act on `Q` and `P`, and the morphism is
equivariant along the homomorphism `ψ : H ⟶ G`. -/
structure EquivariantHom (x : X ⟶ T) (s : S ⟶ T) (Q : Over X) (P : Over S)
    [ModObj ((Over.pullback x).mapGrp.obj H).X Q] [ModObj ((Over.pullback s).mapGrp.obj G).X P]
    (ψ : H ⟶ G) (f : X ⟶ S) where
  /-- The morphism of bases is a morphism over `T`. -/
  base : f ≫ s = x
  /-- The morphism of total objects, over `f`. -/
  hom : (Over.map f).obj Q ⟶ P
  /-- The morphism of total objects is equivariant along `ψ`. -/
  isEquivariantAlong : IsEquivariantAlong
    (G := ((Over.pullback s).mapGrp.obj G).toMon) (H := ((Over.pullback x).mapGrp.obj H).toMon)
    (Functor.whiskerRight (G := yonedaGrp.obj ((Over.pullback x).mapGrp.obj H))
      (H := (Over.map f).op ⋙ yonedaGrp.obj ((Over.pullback s).mapGrp.obj G))
      (pullbackYonedaGrpMap ψ f base) (forget₂ GrpCat MonCat)) hom

namespace EquivariantHom

variable {P : Over S} {Q : Over X} [ModObj ((Over.pullback s).mapGrp.obj G).X P]
  [ModObj ((Over.pullback x).mapGrp.obj H).X Q] {ψ : H ⟶ G} {f : X ⟶ S}
  (φ : EquivariantHom x s Q P ψ f)

/-- The morphism of total objects. -/
abbrev map : Q.left ⟶ P.left :=
  φ.hom.left

/-- The morphism of total objects lies over the morphism of bases. -/
@[reassoc]
theorem w : φ.map ≫ P.hom = Q.hom ≫ f :=
  Over.w φ.hom

/-- An equivariant morphism is determined by the morphism of total objects. -/
@[ext]
theorem ext {φ φ' : EquivariantHom x s Q P ψ f} (h : φ.map = φ'.map) : φ = φ' := by
  have hhom : φ.hom = φ'.hom := Over.OverMorphism.ext h
  cases φ
  cases φ'
  subst hhom
  rfl

/-- The morphism of total objects lies over `T`. -/
@[reassoc]
theorem comp_over : φ.map ≫ P.hom ≫ s = Q.hom ≫ x := by
  rw [φ.w_assoc, φ.base]

variable {O : Over Y} [ModObj ((Over.pullback y).mapGrp.obj L).X O] {ψ' : L ⟶ H} {g : Y ⟶ X}

/-- The composite of equivariant morphisms along `ψ' : L ⟶ H` and `ψ : H ⟶ G` is equivariant
along `ψ' ≫ ψ`. -/
def comp (φ' : EquivariantHom y x O Q ψ' g) (φ : EquivariantHom x s Q P ψ f) :
    EquivariantHom y s O P (ψ' ≫ ψ) (g ≫ f) where
  base := by rw [Category.assoc, φ.base, φ'.base]
  hom := (Over.mapComp g f).hom.app O ≫ (Over.map f).map φ'.hom ≫ φ.hom
  isEquivariantAlong := by
    refine φ.isEquivariantAlong.comp (fun U b ↦ ?_) φ'.isEquivariantAlong
    have wc : (g ≫ f) ≫ s = y := by rw [Category.assoc, φ.base, φ'.base]
    -- For the pulled-back groups `K`, the goal uses the functors `yonedaMon.obj K.toMon`. The lemma
    -- on whiskering is about `yonedaGrp.obj K ⋙ forget₂ GrpCat MonCat`, the one on composition
    -- about `yonedaGrp.obj K`, and the one on precomposition about `yonedaMonObj`. Their values
    -- agree only by definition, so `rw` does not find the lemmas and we compose them with `trans`.
    -- First remove the whiskering from the maps along `ψ` and `ψ'`.
    refine ((TauCeti.GrpCat.whiskerRight_forget₂_app_apply
      (pullbackYonedaGrpMap ψ f φ.base) _ _).trans (congrArg _
        (TauCeti.GrpCat.whiskerRight_forget₂_app_apply
          (pullbackYonedaGrpMap ψ' g φ'.base) _ b))).trans ?_
    -- Replace the two maps by the one along `ψ' ≫ ψ`, composed with `Over.mapComp`.
    refine (pullbackYonedaGrpMap_comp_app_apply ψ' ψ g f φ'.base φ.base b).trans ?_
    -- On the right, `yonedaMon` acts on `Over.mapComp` by precomposition.
    refine .trans ?_ (yonedaMonObj_map_hom_apply _ ((Over.mapComp g f).inv.app U).op _).symm
    -- Restore the whiskering of the map along `ψ' ≫ ψ`.
    exact congrArg ((Over.mapComp g f).inv.app U ≫ ·)
      (TauCeti.GrpCat.whiskerRight_forget₂_app_apply
        (pullbackYonedaGrpMap (ψ' ≫ ψ) (g ≫ f) wc) _ b).symm

/-- Composition acts by composition on total objects. -/
@[simp]
theorem comp_map (φ' : EquivariantHom y x O Q ψ' g) (φ : EquivariantHom x s Q P ψ f) :
    (φ'.comp φ).map = φ'.map ≫ φ.map := by
  simp [comp, map]

end EquivariantHom

end CategoryTheory.Over
