/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.EndoFunctor
public import TauCeti.Algebra.Homology.Endomorphism.FixedPoints
public import TauCeti.Algebra.Homology.HomotopyCategory.MappingCone.Basic

/-!
# Reduction of a complex with an endomorphism modulo an integer

For a complex `M` with an endomorphism `φ` and an integer `m`, the reduction `M/m` is the mapping
cone of multiplication by `m` on `M`, with the endomorphism induced by `φ`. For complexes of
abelian groups or modules and `m ≠ 0`, `M/m` computes the derived tensor product `M ⊗ᴸ_ℤ ℤ/m`,
since `ℤ --m--> ℤ` resolves `ℤ/m`. For `m = pⁿ` this is the reduction modulo `pⁿ` of a
Frobenius module, and the maps `M/(k m) ⟶ M/m` induced by multiplication by `k` on the shifted
summand give the transition maps `M/pⁿ ⟶ M/pⁿ⁻¹`.

More generally, an equivariant map `f : M ⟶ N` has a mapping cone `cone f` with an induced
endomorphism, and `M/m` is the mapping cone of multiplication by `m`. Derived fixed points commute
with mapping cones: the fixed-point complex of `cone f` is isomorphic to the mapping cone of the
map of fixed-point complexes induced by `f`. Both are total complexes of the commuting square
formed by `φ - 1` and `f`, which `CochainComplex.mappingCone.transposeIso` identifies. In the
derived category this gives a distinguished triangle `M^{φ=1} ⟶ N^{φ=1} ⟶ (cone f)^{φ=1} ⟶
M^{φ=1}[1]`. For the reduction it is the distinguished triangle

`M^{φ=1} --m--> M^{φ=1} ⟶ (M/m)^{φ=1} ⟶ M^{φ=1}[1]`.

So for complexes of abelian groups or modules and `m ≠ 0`, `(M/m)^{φ=1}` is the derived reduction
`M^{φ=1} ⊗ᴸ ℤ/m` of the fixed points; no derived tensor product is formalised here.

## Main definitions

* `TauCeti.equivariantCone f`: the mapping cone of an equivariant map, with the induced
  endomorphism; `TauCeti.equivariantCone.map` and `TauCeti.equivariantCone.inr` are the induced
  maps.
* `TauCeti.reduceFunctor m`: the reduction `M ↦ M/m` of complexes with an endomorphism, also
  written `M.reduce m`.
* `TauCeti.reduceTransition k m`: the transition maps `M/(k * m) ⟶ M/m`, and
  `TauCeti.reduceInr m`: the canonical maps `M ⟶ M/m`.
* `TauCeti.equivariantCone.fixedPointsComplexIso`: the isomorphism of complexes
  `(cone f)^{φ=1} ≅ cone(f^{φ=1})`, and `TauCeti.equivariantCone.fixedPointsIso`, its image in the
  derived category.
* `CategoryTheory.Endofunctor.Algebra.fixedPointsComplexReduceIso`: the isomorphism of complexes
  `(M/m)^{φ=1} ≅ cone(m : M^{φ=1} ⟶ M^{φ=1})`, and `fixedPointsReduceIso`, its image in the
  derived category.
* `TauCeti.equivariantCone.fixedPointsTriangle` and
  `CategoryTheory.Endofunctor.Algebra.reduceFixedPointsTriangle`: the triangles
  `M^{φ=1} ⟶ N^{φ=1} ⟶ (cone f)^{φ=1} ⟶ M^{φ=1}[1]` and
  `M^{φ=1} ⟶ M^{φ=1} ⟶ (M/m)^{φ=1} ⟶ M^{φ=1}[1]` in the derived category.

## Main results

* `TauCeti.equivariantCone.fixedPointsComplexIso_hom_naturality`: the isomorphism
  `(cone f)^{φ=1} ≅ cone(f^{φ=1})` is natural in commutative squares of equivariant maps, and
  `TauCeti.equivariantCone.fixedPointsComplexFunctor_map_inr_comp_fixedPointsComplexIso_hom`: it
  is compatible with the inclusions of the targets.
* `CategoryTheory.Endofunctor.Algebra.fixedPointsComplexReduceIso_hom_naturality` and
  `CategoryTheory.Endofunctor.Algebra.fixedPointsComplexReduceIso_hom_transition`: the reduction
  isomorphisms are natural in equivariant maps and compatible with the transition maps, together
  with their derived counterparts.
* `TauCeti.equivariantCone.fixedPointsTriangle_distinguished` and
  `CategoryTheory.Endofunctor.Algebra.reduceFixedPointsTriangle_distinguished`: the triangles are
  distinguished.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, §9, Lemma 9.2.
-/

public section

noncomputable section

universe w v u

open CategoryTheory Limits Pretriangulated CochainComplex

namespace TauCeti

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
  {M N M' N' : Endofunctor.Algebra (𝟭 (CochainComplex C ℤ))}

-- The statements about fixed points of the mapping cone need its carrier to reduce.
/-- The mapping cone of an equivariant map `f : M ⟶ N` of complexes with an endomorphism, with
the endomorphism induced by those of `M` and `N`. -/
@[expose, implicit_reducible]
def equivariantCone (f : M ⟶ N) : Endofunctor.Algebra (𝟭 (CochainComplex C ℤ)) where
  a := mappingCone f.f
  str := mappingCone.map f.f f.f (id (α := M.a ⟶ M.a) M.str) (id (α := N.a ⟶ N.a) N.str) f.h

@[simp]
lemma equivariantCone_a (f : M ⟶ N) : (equivariantCone f).a = mappingCone f.f := (rfl)

@[simp]
lemma equivariantCone_str (f : M ⟶ N) :
    (equivariantCone f).str =
      mappingCone.map f.f f.f (id (α := M.a ⟶ M.a) M.str) (id (α := N.a ⟶ N.a) N.str) f.h :=
  (rfl)

/-- The equivariant map of mapping cones induced by a commutative square of equivariant maps. -/
@[expose]
def equivariantCone.map (f : M ⟶ N) (f' : M' ⟶ N') (x : M ⟶ M') (y : N ⟶ N')
    (w : f ≫ y = x ≫ f') : equivariantCone f ⟶ equivariantCone f' where
  f := mappingCone.map f.f f'.f x.f y.f (by
    rw [← Endofunctor.Algebra.comp_f, w, Endofunctor.Algebra.comp_f])
  h := by
    dsimp only [Functor.id_map, equivariantCone]
    rw [← mappingCone.map_comp, ← mappingCone.map_comp]
    congr 1
    exacts [x.h, y.h]

@[simp]
lemma equivariantCone.map_f (f : M ⟶ N) (f' : M' ⟶ N') (x : M ⟶ M') (y : N ⟶ N')
    (w : f ≫ y = x ≫ f') :
    (equivariantCone.map f f' x y w).f =
      mappingCone.map f.f f'.f x.f y.f (by
        rw [← Endofunctor.Algebra.comp_f, w, Endofunctor.Algebra.comp_f]) := (rfl)

/-- The identity square induces the identity of the mapping cone. -/
@[simp]
lemma equivariantCone.map_id (f : M ⟶ N) :
    equivariantCone.map f f (𝟙 M) (𝟙 N) (by simp) = 𝟙 (equivariantCone f) :=
  Endofunctor.Algebra.Hom.ext (mappingCone.map_id _)

/-- Maps of mapping cones are compatible with the composition of commutative squares. -/
@[reassoc]
lemma equivariantCone.map_comp {M'' N'' : Endofunctor.Algebra (𝟭 (CochainComplex C ℤ))}
    (f : M ⟶ N) (f' : M' ⟶ N') (f'' : M'' ⟶ N'') (x : M ⟶ M') (y : N ⟶ N')
    (w : f ≫ y = x ≫ f') (x' : M' ⟶ M'') (y' : N' ⟶ N'') (w' : f' ≫ y' = x' ≫ f'') :
    equivariantCone.map f f'' (x ≫ x') (y ≫ y') (by rw [reassoc_of% w, w', Category.assoc]) =
      equivariantCone.map f f' x y w ≫ equivariantCone.map f' f'' x' y' w' := by
  ext1
  dsimp only [Endofunctor.Algebra.comp_f, equivariantCone, equivariantCone.map]
  rw [← mappingCone.map_comp]

/-- The inclusion of the target of an equivariant map in its mapping cone, an equivariant map. -/
@[expose]
def equivariantCone.inr (f : M ⟶ N) : N ⟶ equivariantCone f where
  f := mappingCone.inr f.f
  h := (mappingCone.triangleMap f.f f.f _ _ f.h).comm₂

@[simp]
lemma equivariantCone.inr_f (f : M ⟶ N) : (equivariantCone.inr f).f = mappingCone.inr f.f :=
  (rfl)

/-- The reduction `M/m` of complexes with an endomorphism modulo an integer `m`: the mapping cone
of multiplication by `m`, with the endomorphism induced by that of `M`. A morphism acts on both
summands of the mapping cone. -/
-- Implicit arguments typed through `M.reduce m` must unfold to the mapping cone of `m • 𝟙 M`, so
-- that the statements about `TauCeti.equivariantCone` apply to the reduction.
@[expose, implicit_reducible]
def reduceFunctor (m : ℤ) :
    Endofunctor.Algebra (𝟭 (CochainComplex C ℤ)) ⥤ Endofunctor.Algebra (𝟭 (CochainComplex C ℤ))
    where
  obj M := equivariantCone (m • 𝟙 M)
  map f := equivariantCone.map _ _ f f (by simp)
  map_id _ := equivariantCone.map_id _
  map_comp _ _ := equivariantCone.map_comp _ _ _ _ _ _ _ _ _

lemma reduceFunctor_obj (m : ℤ) (M : Endofunctor.Algebra (𝟭 (CochainComplex C ℤ))) :
    (reduceFunctor m).obj M = equivariantCone (m • 𝟙 M) := (rfl)

lemma reduceFunctor_map (m : ℤ) {M N : Endofunctor.Algebra (𝟭 (CochainComplex C ℤ))}
    (f : M ⟶ N) :
    (reduceFunctor m).map f = equivariantCone.map _ _ f f (by simp) := (rfl)

@[simp]
lemma reduceFunctor_obj_a (m : ℤ) (M : Endofunctor.Algebra (𝟭 (CochainComplex C ℤ))) :
    ((reduceFunctor m).obj M).a = mappingCone (m • 𝟙 M.a) := (rfl)

@[simp]
lemma reduceFunctor_obj_str (m : ℤ) (M : Endofunctor.Algebra (𝟭 (CochainComplex C ℤ))) :
    ((reduceFunctor m).obj M).str =
      mappingCone.map _ _ (id (α := M.a ⟶ M.a) M.str) M.str (by simp) := (rfl)

@[simp]
lemma reduceFunctor_map_f (m : ℤ) {M N : Endofunctor.Algebra (𝟭 (CochainComplex C ℤ))}
    (f : M ⟶ N) :
    ((reduceFunctor m).map f).f = mappingCone.map _ _ f.f f.f (by simp) := (rfl)

/-- The transition map `M/(k * m) ⟶ M/m`: multiplication by `k` on the shifted summand and the
identity on the other. For a prime `p`, `k = p` and `m = pⁿ⁻¹`, it is the reduction
`M/pⁿ ⟶ M/pⁿ⁻¹`. -/
def reduceTransition (k m : ℤ) : reduceFunctor (C := C) (k * m) ⟶ reduceFunctor m where
  app M := equivariantCone.map _ _ (k • 𝟙 M) (𝟙 M) (by ext; simp [smul_smul, mul_comm])
  naturality _ _ f := by
    refine Endofunctor.Algebra.Hom.ext ?_
    dsimp only [Endofunctor.Algebra.comp_f, reduceFunctor, equivariantCone, equivariantCone.map]
    rw [← mappingCone.map_comp, ← mappingCone.map_comp]
    congr 1 <;> simp

lemma reduceTransition_app (k m : ℤ) (M : Endofunctor.Algebra (𝟭 (CochainComplex C ℤ))) :
    (reduceTransition k m).app M =
      equivariantCone.map _ _ (k • 𝟙 M) (𝟙 M) (by ext; simp [smul_smul, mul_comm]) := (rfl)

@[simp]
lemma reduceTransition_app_f (k m : ℤ) (M : Endofunctor.Algebra (𝟭 (CochainComplex C ℤ))) :
    ((reduceTransition k m).app M).f =
      mappingCone.map ((k * m) • 𝟙 M.a) (m • 𝟙 M.a) (k • 𝟙 M.a) (𝟙 M.a)
        (by simp [smul_smul, mul_comm]) := (rfl)

/-- The canonical map `M ⟶ M/m`, the inclusion of `M` in the mapping cone of multiplication
by `m`. -/
def reduceInr (m : ℤ) : 𝟭 _ ⟶ reduceFunctor (C := C) m where
  app M := equivariantCone.inr (m • 𝟙 M)
  naturality M N f := by
    refine Endofunctor.Algebra.Hom.ext ?_
    exact (mappingCone.triangleMap (m • 𝟙 M).f (m • 𝟙 N).f f.f f.f (by simp)).comm₂.symm

lemma reduceInr_app (m : ℤ) (M : Endofunctor.Algebra (𝟭 (CochainComplex C ℤ))) :
    (reduceInr m).app M = equivariantCone.inr (m • 𝟙 M) := (rfl)

@[simp]
lemma reduceInr_app_f (m : ℤ) (M : Endofunctor.Algebra (𝟭 (CochainComplex C ℤ))) :
    ((reduceInr m).app M).f = mappingCone.inr (m • 𝟙 M.a) := (rfl)

section FixedPoints

omit [HasBinaryBiproducts C] in
/-- An equivariant map commutes with `φ - 1`. -/
private lemma sub_id_comm (f : M ⟶ N) :
    f.f ≫ (id (α := N.a ⟶ N.a) N.str - 𝟙 N.a) = (id (α := M.a ⟶ M.a) M.str - 𝟙 M.a) ≫ f.f :=
  fixedPointsDifference.naturality f

/-- The map of fixed-point complexes induced by an equivariant map is the shift by `-1` of the map
of mapping cones of `φ - 1` that it induces. -/
private lemma fixedPointsComplexFunctor_map_eq (f : M ⟶ N) :
    fixedPointsComplexFunctor.map f =
      (mappingCone.map (id (α := M.a ⟶ M.a) M.str - 𝟙 M.a) (id (α := N.a ⟶ N.a) N.str - 𝟙 N.a)
        f.f f.f (sub_id_comm f).symm)⟦(-1 : ℤ)⟧' := (rfl)

/-- The endomorphism `φ - 1` of the mapping cone of an equivariant map is the map of mapping cones
induced by `φ - 1`. -/
private lemma equivariantCone_str_sub_id (f : M ⟶ N) :
    id (α := (equivariantCone f).a ⟶ (equivariantCone f).a) (equivariantCone f).str -
        𝟙 (equivariantCone f).a =
      mappingCone.map f.f f.f (id (α := M.a ⟶ M.a) M.str - 𝟙 M.a)
        (id (α := N.a ⟶ N.a) N.str - 𝟙 N.a) (sub_id_comm f) := by
  rw [mappingCone.map_sub _ _ _ _ (by exact f.h) _ _ (by simp), mappingCone.map_id]
  -- The structure map of the mapping cone is by definition the map induced by `φ`.
  rfl

/-- The fixed-point complex of the mapping cone of an equivariant map `f` is the shifted mapping
cone of the map of mapping cones of `f` induced by `φ - 1`: both are total complexes of the
commuting square of `f` and `φ - 1`. -/
private def fixedPointsComplexTotalIso (f : M ⟶ N) :
    (equivariantCone f).fixedPointsComplex ≅
      (mappingCone (mappingCone.map f.f f.f (id (α := M.a ⟶ M.a) M.str - 𝟙 M.a)
        (id (α := N.a ⟶ N.a) N.str - 𝟙 N.a) (sub_id_comm f)))⟦(-1 : ℤ)⟧ :=
  (CategoryTheory.shiftFunctor (CochainComplex C ℤ) (-1 : ℤ)).mapIso
    (mappingCone.mapIso (φ₁ := id (α := (equivariantCone f).a ⟶ (equivariantCone f).a)
        (equivariantCone f).str - 𝟙 (equivariantCone f).a) (Iso.refl _) (Iso.refl _)
      ((Category.comp_id _).trans ((equivariantCone_str_sub_id f).trans
        (Category.id_comp _).symm)))

/-- The square of `f` and `φ - 1` is natural in commutative squares of equivariant maps. -/
private lemma map_sub_id_comp_map (f : M ⟶ N) (f' : M' ⟶ N') (x : M ⟶ M') (y : N ⟶ N')
    (w : f ≫ y = x ≫ f') :
    mappingCone.map f.f f.f (id (α := M.a ⟶ M.a) M.str - 𝟙 M.a)
        (id (α := N.a ⟶ N.a) N.str - 𝟙 N.a) (sub_id_comm f) ≫
        mappingCone.map f.f f'.f x.f y.f (by
          rw [← Endofunctor.Algebra.comp_f, w, Endofunctor.Algebra.comp_f]) =
      mappingCone.map f.f f'.f x.f y.f (by
          rw [← Endofunctor.Algebra.comp_f, w, Endofunctor.Algebra.comp_f]) ≫
        mappingCone.map f'.f f'.f (id (α := M'.a ⟶ M'.a) M'.str - 𝟙 M'.a)
          (id (α := N'.a ⟶ N'.a) N'.str - 𝟙 N'.a) (sub_id_comm f') := by
  rw [← mappingCone.map_comp, ← mappingCone.map_comp]
  congr 1
  exacts [(sub_id_comm x).symm, (sub_id_comm y).symm]

/-- The isomorphism `fixedPointsComplexTotalIso` is the shift of the identification of the
mapping cones of the two descriptions of `φ - 1` on the mapping cone. -/
private lemma fixedPointsComplexTotalIso_hom_eq (f : M ⟶ N) :
    (fixedPointsComplexTotalIso f).hom =
      (mappingCone.map (id (α := (equivariantCone f).a ⟶ (equivariantCone f).a)
          (equivariantCone f).str - 𝟙 (equivariantCone f).a)
        (mappingCone.map f.f f.f (id (α := M.a ⟶ M.a) M.str - 𝟙 M.a)
          (id (α := N.a ⟶ N.a) N.str - 𝟙 N.a) (sub_id_comm f)) (𝟙 _) (𝟙 _)
        ((Category.comp_id _).trans ((equivariantCone_str_sub_id f).trans
          (Category.id_comp _).symm)))⟦(-1 : ℤ)⟧' := (rfl)

/-- `fixedPointsComplexTotalIso` is natural in commutative squares of equivariant maps. -/
@[reassoc]
private lemma fixedPointsComplexTotalIso_hom_naturality (f : M ⟶ N) (f' : M' ⟶ N')
    (x : M ⟶ M') (y : N ⟶ N') (w : f ≫ y = x ≫ f') :
    fixedPointsComplexFunctor.map (equivariantCone.map f f' x y w) ≫
        (fixedPointsComplexTotalIso f').hom =
      (fixedPointsComplexTotalIso f).hom ≫
        (mappingCone.map _ _ _ _ (map_sub_id_comp_map f f' x y w))⟦(-1 : ℤ)⟧' := by
  have c : (id (α := (equivariantCone f).a ⟶ (equivariantCone f).a) (equivariantCone f).str -
      𝟙 (equivariantCone f).a) ≫ (equivariantCone.map f f' x y w).f =
      (equivariantCone.map f f' x y w).f ≫
        (id (α := (equivariantCone f').a ⟶ (equivariantCone f').a) (equivariantCone f').str -
          𝟙 (equivariantCone f').a) :=
    (sub_id_comm (equivariantCone.map f f' x y w)).symm
  rw [fixedPointsComplexFunctor_map_eq, fixedPointsComplexTotalIso_hom_eq,
    fixedPointsComplexTotalIso_hom_eq]
  -- The composites are formed through the fixed-point complexes, which are by definition the
  -- shifted mapping cones.
  exact (Functor.map_comp _ _ _).symm.trans ((congrArg _
    (mappingCone.map_comp_map_id_id _ _ _ _ c _ _ (map_sub_id_comp_map f f' x y w) _ _)).trans
      (Functor.map_comp _ _ _))

/-- The right inclusions of the mapping cones of `f` commute with `φ - 1`. -/
private lemma sub_id_comp_inr (f : M ⟶ N) :
    (id (α := N.a ⟶ N.a) N.str - 𝟙 N.a) ≫ mappingCone.inr f.f =
      mappingCone.inr f.f ≫ mappingCone.map f.f f.f (id (α := M.a ⟶ M.a) M.str - 𝟙 M.a)
        (id (α := N.a ⟶ N.a) N.str - 𝟙 N.a) (sub_id_comm f) :=
  (mappingCone.triangleMap _ _ _ _ (sub_id_comm f)).comm₂.symm

/-- Under `fixedPointsComplexTotalIso`, the map of fixed-point complexes induced by the inclusion
of the target in the mapping cone is induced by the right inclusions. -/
@[reassoc]
private lemma fixedPointsComplexFunctor_map_inr_comp_totalIso_hom (f : M ⟶ N) :
    fixedPointsComplexFunctor.map (equivariantCone.inr f) ≫ (fixedPointsComplexTotalIso f).hom =
      (mappingCone.map (id (α := N.a ⟶ N.a) N.str - 𝟙 N.a)
        (mappingCone.map f.f f.f (id (α := M.a ⟶ M.a) M.str - 𝟙 M.a)
          (id (α := N.a ⟶ N.a) N.str - 𝟙 N.a) (sub_id_comm f))
        (mappingCone.inr f.f) (mappingCone.inr f.f) (sub_id_comp_inr f))⟦(-1 : ℤ)⟧' := by
  have c : (id (α := N.a ⟶ N.a) N.str - 𝟙 N.a) ≫ mappingCone.inr f.f =
      mappingCone.inr f.f ≫ (id (α := (equivariantCone f).a ⟶ (equivariantCone f).a)
        (equivariantCone f).str - 𝟙 (equivariantCone f).a) :=
    (sub_id_comm (equivariantCone.inr f)).symm
  rw [fixedPointsComplexFunctor_map_eq, fixedPointsComplexTotalIso_hom_eq]
  -- As in `fixedPointsComplexTotalIso_hom_naturality`, the composite is formed through the
  -- fixed-point complex.
  exact (Functor.map_comp _ _ _).symm.trans (congrArg _
    ((mappingCone.map_comp _ _ _ _ _ c _ _ _).symm.trans (by
      congr 1 <;> exact Category.comp_id _)))

/-- **Fixed points commute with mapping cones.** The fixed-point complex of the mapping cone of
an equivariant map `f` is isomorphic to the mapping cone of the map of fixed-point complexes
induced by `f`. Both are total complexes of the commuting square of `f` and `φ - 1`, identified
by `CochainComplex.mappingCone.transposeIso`. -/
def equivariantCone.fixedPointsComplexIso (f : M ⟶ N) :
    (equivariantCone f).fixedPointsComplex ≅ mappingCone (fixedPointsComplexFunctor.map f) :=
  fixedPointsComplexTotalIso f ≪≫
    (CategoryTheory.shiftFunctor (CochainComplex C ℤ) (-1 : ℤ)).mapIso
      (mappingCone.transposeIso f.f f.f (id (α := M.a ⟶ M.a) M.str - 𝟙 M.a)
        (id (α := N.a ⟶ N.a) N.str - 𝟙 N.a) (sub_id_comm f)) ≪≫
    mappingCone.shiftIso _ (-1) ≪≫
    mappingCone.mapIso (Iso.refl _) (Iso.refl _)
      ((Category.comp_id _).trans ((fixedPointsComplexFunctor_map_eq f).symm.trans
        (Category.id_comp _).symm))

/-- The isomorphism `equivariantCone.fixedPointsComplexIso` is natural in commutative squares
of equivariant maps. -/
@[reassoc]
theorem equivariantCone.fixedPointsComplexIso_hom_naturality (f : M ⟶ N) (f' : M' ⟶ N')
    (x : M ⟶ M') (y : N ⟶ N') (w : f ≫ y = x ≫ f') :
    fixedPointsComplexFunctor.map (equivariantCone.map f f' x y w) ≫
        (equivariantCone.fixedPointsComplexIso f').hom =
      (equivariantCone.fixedPointsComplexIso f).hom ≫
        mappingCone.map _ _ (fixedPointsComplexFunctor.map x) (fixedPointsComplexFunctor.map y)
          (by rw [← Functor.map_comp, w, Functor.map_comp]) := by
  simp only [equivariantCone.fixedPointsComplexIso, Iso.trans_hom, Functor.mapIso_hom,
    mappingCone.transposeIso_hom, mappingCone.mapIso, Iso.refl_hom, Category.assoc]
  rw [fixedPointsComplexTotalIso_hom_naturality_assoc, ← Functor.map_comp_assoc,
    mappingCone.map_map_comp_transposeHom (hu := (sub_id_comm x).symm)
      (hv := (sub_id_comm y).symm),
    Functor.map_comp_assoc, mappingCone.shiftIso_hom_naturality_assoc]
  congr 3
  refine (mappingCone.map_comp _ _ _ _ _ _ _ _ _).symm.trans
    (Eq.trans ?_ (mappingCone.map_comp _ _ _ _ _ _ _ _ _))
  -- The maps of fixed-point complexes are by definition shifted maps of mapping cones.
  congr 1
  exacts [(Category.comp_id _).trans ((fixedPointsComplexFunctor_map_eq x).symm.trans
      (Category.id_comp _).symm),
    (Category.comp_id _).trans ((fixedPointsComplexFunctor_map_eq y).symm.trans
      (Category.id_comp _).symm)]

/-- Under `equivariantCone.fixedPointsComplexIso`, the map of fixed-point complexes induced by the
inclusion of the target in the mapping cone is the right inclusion of the mapping cone. -/
@[reassoc]
theorem equivariantCone.fixedPointsComplexFunctor_map_inr_comp_fixedPointsComplexIso_hom
    (f : M ⟶ N) :
    fixedPointsComplexFunctor.map (equivariantCone.inr f) ≫
        (equivariantCone.fixedPointsComplexIso f).hom =
      mappingCone.inr (fixedPointsComplexFunctor.map f) := by
  simp only [equivariantCone.fixedPointsComplexIso, Iso.trans_hom, Functor.mapIso_hom,
    mappingCone.transposeIso_hom, mappingCone.mapIso, Iso.refl_hom]
  rw [fixedPointsComplexFunctor_map_inr_comp_totalIso_hom_assoc]
  -- The remaining composite starts at the shifted mapping cone of `φ - 1`, which is by definition
  -- the fixed-point complex.
  refine (Functor.map_comp_assoc _ _ _ _).symm.trans ?_
  rw [mappingCone.map_inr_inr_comp_transposeHom,
    mappingCone.shiftFunctor_map_inr_comp_shiftIso_hom_assoc]
  exact (mappingCone.triangleMap _ _ _ _ ((Category.comp_id _).trans
    ((fixedPointsComplexFunctor_map_eq f).symm.trans (Category.id_comp _).symm))).comm₂.trans
      (Category.id_comp _)

end FixedPoints

end TauCeti

namespace TauCeti

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
  {M N M' N' : Endofunctor.Algebra (𝟭 (CochainComplex C ℤ))}

/-- The derived fixed points of the mapping cone of an equivariant map `f` are the localization of
the mapping cone of the map of fixed-point complexes induced by `f`. -/
def equivariantCone.fixedPointsIso (f : M ⟶ N) :
    (equivariantCone f).fixedPoints ≅
      DerivedCategory.Q.obj (mappingCone (fixedPointsComplexFunctor.map f)) :=
  DerivedCategory.Q.mapIso (equivariantCone.fixedPointsComplexIso f)

/-- The isomorphism `equivariantCone.fixedPointsIso` is natural in commutative squares of
equivariant maps. -/
@[reassoc]
theorem equivariantCone.fixedPointsIso_hom_naturality (f : M ⟶ N) (f' : M' ⟶ N')
    (x : M ⟶ M') (y : N ⟶ N') (w : f ≫ y = x ≫ f') :
    fixedPointsFunctor.map (equivariantCone.map f f' x y w) ≫
        (equivariantCone.fixedPointsIso f').hom =
      (equivariantCone.fixedPointsIso f).hom ≫
        DerivedCategory.Q.map (mappingCone.map _ _ (fixedPointsComplexFunctor.map x)
          (fixedPointsComplexFunctor.map y) (by rw [← Functor.map_comp, w, Functor.map_comp])) := by
  simp only [equivariantCone.fixedPointsIso, Functor.mapIso_hom, fixedPointsFunctor_map,
    ← Functor.map_comp, equivariantCone.fixedPointsComplexIso_hom_naturality]

/-- Under `equivariantCone.fixedPointsIso`, the map of derived fixed points induced by the
inclusion of the target in the mapping cone is the right inclusion of the mapping cone. -/
@[reassoc]
theorem equivariantCone.fixedPointsFunctor_map_inr_comp_fixedPointsIso_hom (f : M ⟶ N) :
    fixedPointsFunctor.map (equivariantCone.inr f) ≫ (equivariantCone.fixedPointsIso f).hom =
      DerivedCategory.Q.map (mappingCone.inr (fixedPointsComplexFunctor.map f)) := by
  simp only [equivariantCone.fixedPointsIso, Functor.mapIso_hom, fixedPointsFunctor_map,
    ← Functor.map_comp,
    equivariantCone.fixedPointsComplexFunctor_map_inr_comp_fixedPointsComplexIso_hom]

-- The characteristic lemmas for the morphisms are typed through the objects, which must reduce.
/-- The triangle `M^{φ=1} ⟶ N^{φ=1} ⟶ (cone f)^{φ=1} ⟶ M^{φ=1}[1]` in the derived category
attached to an equivariant map `f : M ⟶ N`: the image of the mapping cone triangle of the map of
fixed-point complexes induced by `f`, with its third vertex replaced through
`equivariantCone.fixedPointsIso`. -/
@[expose]
def equivariantCone.fixedPointsTriangle (f : M ⟶ N) : Triangle (DerivedCategory C) :=
  Triangle.mk (fixedPointsFunctor.map f) (fixedPointsFunctor.map (equivariantCone.inr f))
    ((equivariantCone.fixedPointsIso f).hom ≫
      DerivedCategory.Q.map (mappingCone.triangle (fixedPointsComplexFunctor.map f)).mor₃ ≫
        (DerivedCategory.Q.commShiftIso (1 : ℤ)).hom.app M.fixedPointsComplex)

@[simp]
lemma equivariantCone.fixedPointsTriangle_obj₁ (f : M ⟶ N) :
    (equivariantCone.fixedPointsTriangle f).obj₁ = M.fixedPoints := (rfl)

@[simp]
lemma equivariantCone.fixedPointsTriangle_obj₂ (f : M ⟶ N) :
    (equivariantCone.fixedPointsTriangle f).obj₂ = N.fixedPoints := (rfl)

@[simp]
lemma equivariantCone.fixedPointsTriangle_obj₃ (f : M ⟶ N) :
    (equivariantCone.fixedPointsTriangle f).obj₃ = (equivariantCone f).fixedPoints := (rfl)

@[simp]
lemma equivariantCone.fixedPointsTriangle_mor₁ (f : M ⟶ N) :
    (equivariantCone.fixedPointsTriangle f).mor₁ = fixedPointsFunctor.map f := (rfl)

@[simp]
lemma equivariantCone.fixedPointsTriangle_mor₂ (f : M ⟶ N) :
    (equivariantCone.fixedPointsTriangle f).mor₂ =
      fixedPointsFunctor.map (equivariantCone.inr f) := (rfl)

@[simp]
lemma equivariantCone.fixedPointsTriangle_mor₃ (f : M ⟶ N) :
    (equivariantCone.fixedPointsTriangle f).mor₃ =
      (equivariantCone.fixedPointsIso f).hom ≫
        DerivedCategory.Q.map (mappingCone.triangle (fixedPointsComplexFunctor.map f)).mor₃ ≫
          (DerivedCategory.Q.commShiftIso (1 : ℤ)).hom.app M.fixedPointsComplex := (rfl)

/-- **Fixed points of a mapping cone.** For an equivariant map `f : M ⟶ N`, the triangle
`M^{φ=1} ⟶ N^{φ=1} ⟶ (cone f)^{φ=1} ⟶ M^{φ=1}[1]` is distinguished. -/
theorem equivariantCone.fixedPointsTriangle_distinguished (f : M ⟶ N) :
    equivariantCone.fixedPointsTriangle f ∈ distTriang (DerivedCategory C) := by
  refine isomorphic_distinguished _
    (DerivedCategory.mappingCone_triangle_distinguished (fixedPointsComplexFunctor.map f)) _ ?_
  refine Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (equivariantCone.fixedPointsIso f)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((equivariantCone.fixedPointsFunctor_map_inr_comp_fixedPointsIso_hom f).trans
      (Category.id_comp _).symm) ?_
  simp [equivariantCone.fixedPointsTriangle]

end TauCeti

namespace CategoryTheory.Endofunctor.Algebra

open TauCeti

variable {C : Type u} [Category.{v} C]

section Preadditive

variable [Preadditive C] [HasBinaryBiproducts C]

/-- The reduction `M/m` of a complex with an endomorphism modulo an integer `m`. -/
abbrev reduce (M : Algebra (𝟭 (CochainComplex C ℤ))) (m : ℤ) : Algebra (𝟭 (CochainComplex C ℤ)) :=
  (reduceFunctor m).obj M

/-- On the mapping cocone of `φ - 1`, the shifted map of mapping cones induced by multiplication by
`m` is multiplication by `m`. -/
private lemma shift_map_zsmul_id_eq (M : Algebra (𝟭 (CochainComplex C ℤ))) (m : ℤ) :
    (mappingCone.map (id (α := M.a ⟶ M.a) M.str - 𝟙 M.a) (id (α := M.a ⟶ M.a) M.str - 𝟙 M.a)
        (m • 𝟙 M.a) (m • 𝟙 M.a) (by simp [smul_sub]))⟦(-1 : ℤ)⟧' =
      m • 𝟙 M.fixedPointsComplex := by
  rw [mappingCone.map_zsmul _ _ _ _ (by simp), mappingCone.map_id, Functor.map_zsmul,
    Functor.map_id]
  -- The fixed-point complex is by definition the shifted mapping cone of `φ - 1`.
  rfl

/-- Multiplication by `m` induces multiplication by `m` on the fixed-point complex. -/
lemma fixedPointsComplexFunctor_map_zsmul_id (M : Algebra (𝟭 (CochainComplex C ℤ))) (m : ℤ) :
    fixedPointsComplexFunctor.map (m • 𝟙 M) = m • 𝟙 M.fixedPointsComplex :=
  (TauCeti.fixedPointsComplexFunctor_map_eq _).trans (shift_map_zsmul_id_eq M m)

/-- **Fixed points commute with reduction.** The fixed-point complex of the reduction `M/m` is
isomorphic to the mapping cone of multiplication by `m` on the fixed-point complex of `M`. This is
`TauCeti.equivariantCone.fixedPointsComplexIso` for multiplication by `m`. -/
def fixedPointsComplexReduceIso (M : Algebra (𝟭 (CochainComplex C ℤ))) (m : ℤ) :
    (M.reduce m).fixedPointsComplex ≅ mappingCone (m • 𝟙 M.fixedPointsComplex) :=
  equivariantCone.fixedPointsComplexIso (m • 𝟙 M) ≪≫
    mappingCone.mapIso (Iso.refl _) (Iso.refl _)
      (by simp only [fixedPointsComplexFunctor_map_zsmul_id, Iso.refl_hom, Category.comp_id,
        Category.id_comp])

/-- The isomorphism `fixedPointsComplexReduceIso` is natural in equivariant maps: the map of
fixed-point complexes induced by the reduction of `f` corresponds to the map of mapping cones
induced by the map of fixed-point complexes of `f`. -/
@[reassoc]
theorem fixedPointsComplexReduceIso_hom_naturality (m : ℤ)
    {M N : Algebra (𝟭 (CochainComplex C ℤ))} (f : M ⟶ N) :
    fixedPointsComplexFunctor.map ((reduceFunctor m).map f) ≫
        (N.fixedPointsComplexReduceIso m).hom =
      (M.fixedPointsComplexReduceIso m).hom ≫
        mappingCone.map _ _ (fixedPointsComplexFunctor.map f) (fixedPointsComplexFunctor.map f)
          (by simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.id_comp,
            Category.comp_id]) := by
  simp only [fixedPointsComplexReduceIso, Iso.trans_hom, mappingCone.mapIso, Iso.refl_hom,
    reduceFunctor_map, equivariantCone.fixedPointsComplexIso_hom_naturality_assoc, Category.assoc]
  rw [mappingCone.map_comp_map_id_id (ψ₁ := m • 𝟙 M.fixedPointsComplex)]

/-- The isomorphisms `fixedPointsComplexReduceIso` are compatible with the transition maps: the
transition map `M/(k * m) ⟶ M/m` corresponds to multiplication by `k` on the shifted summand. -/
@[reassoc]
theorem fixedPointsComplexReduceIso_hom_transition (k m : ℤ)
    (M : Algebra (𝟭 (CochainComplex C ℤ))) :
    fixedPointsComplexFunctor.map ((reduceTransition k m).app M) ≫
        (M.fixedPointsComplexReduceIso m).hom =
      (M.fixedPointsComplexReduceIso (k * m)).hom ≫
        mappingCone.map _ _ (k • 𝟙 _) (𝟙 _) (by simp [smul_smul, mul_comm]) := by
  simp only [fixedPointsComplexReduceIso, Iso.trans_hom, mappingCone.mapIso, Iso.refl_hom,
    reduceTransition_app, equivariantCone.fixedPointsComplexIso_hom_naturality_assoc,
    Category.assoc]
  rw [← mappingCone.map_comp, ← mappingCone.map_comp]
  congr 1
  simp only [fixedPointsComplexFunctor_map_zsmul_id, Functor.map_id, Category.comp_id,
    Category.id_comp]

/-- Under `fixedPointsComplexReduceIso`, the map of fixed-point complexes induced by the canonical
map `M ⟶ M/m` is the right inclusion of the mapping cone. -/
@[reassoc]
theorem fixedPointsComplexFunctor_map_reduceInr_comp_fixedPointsComplexReduceIso_hom (m : ℤ)
    (M : Algebra (𝟭 (CochainComplex C ℤ))) :
    fixedPointsComplexFunctor.map ((reduceInr m).app M) ≫ (M.fixedPointsComplexReduceIso m).hom =
      mappingCone.inr (m • 𝟙 M.fixedPointsComplex) := by
  simp only [fixedPointsComplexReduceIso, Iso.trans_hom, mappingCone.mapIso, Iso.refl_hom,
    reduceInr_app,
    equivariantCone.fixedPointsComplexFunctor_map_inr_comp_fixedPointsComplexIso_hom_assoc]
  exact (mappingCone.triangleMap _ _ _ _ (by
    simp only [fixedPointsComplexFunctor_map_zsmul_id, Category.id_comp]
    exact Category.comp_id _)).comm₂.trans (Category.id_comp _)

end Preadditive

variable [Abelian C] [HasDerivedCategory.{w} C]

/-- The derived fixed points of the reduction `M/m` are the localization of the mapping cone of
multiplication by `m` on the fixed-point complex of `M`. -/
def fixedPointsReduceIso (M : Algebra (𝟭 (CochainComplex C ℤ))) (m : ℤ) :
    (M.reduce m).fixedPoints ≅ DerivedCategory.Q.obj (mappingCone (m • 𝟙 M.fixedPointsComplex)) :=
  DerivedCategory.Q.mapIso (M.fixedPointsComplexReduceIso m)

/-- The isomorphism `fixedPointsReduceIso` is natural in equivariant maps. -/
@[reassoc]
theorem fixedPointsReduceIso_hom_naturality (m : ℤ) {M N : Algebra (𝟭 (CochainComplex C ℤ))}
    (f : M ⟶ N) :
    fixedPointsFunctor.map ((reduceFunctor m).map f) ≫ (N.fixedPointsReduceIso m).hom =
      (M.fixedPointsReduceIso m).hom ≫
        DerivedCategory.Q.map (mappingCone.map _ _ (fixedPointsComplexFunctor.map f)
          (fixedPointsComplexFunctor.map f) (by simp only [Preadditive.zsmul_comp,
            Preadditive.comp_zsmul, Category.id_comp, Category.comp_id])) := by
  simp only [fixedPointsReduceIso, Functor.mapIso_hom, fixedPointsFunctor_map,
    ← Functor.map_comp, fixedPointsComplexReduceIso_hom_naturality]

/-- The isomorphisms `fixedPointsReduceIso` are compatible with the transition maps. -/
@[reassoc]
theorem fixedPointsReduceIso_hom_transition (k m : ℤ) (M : Algebra (𝟭 (CochainComplex C ℤ))) :
    fixedPointsFunctor.map ((reduceTransition k m).app M) ≫ (M.fixedPointsReduceIso m).hom =
      (M.fixedPointsReduceIso (k * m)).hom ≫
        DerivedCategory.Q.map (mappingCone.map _ _ (k • 𝟙 _) (𝟙 _)
          (by simp [smul_smul, mul_comm])) := by
  simp only [fixedPointsReduceIso, Functor.mapIso_hom, fixedPointsFunctor_map,
    ← Functor.map_comp, fixedPointsComplexReduceIso_hom_transition]

/-- Under `fixedPointsReduceIso`, the map of derived fixed points induced by the canonical map
`M ⟶ M/m` is the right inclusion of the mapping cone. -/
@[reassoc]
theorem fixedPointsFunctor_map_reduceInr_comp_fixedPointsReduceIso_hom (m : ℤ)
    (M : Algebra (𝟭 (CochainComplex C ℤ))) :
    fixedPointsFunctor.map ((reduceInr m).app M) ≫ (M.fixedPointsReduceIso m).hom =
      DerivedCategory.Q.map (mappingCone.inr (m • 𝟙 M.fixedPointsComplex)) := by
  simp only [fixedPointsReduceIso, Functor.mapIso_hom, fixedPointsFunctor_map,
    ← Functor.map_comp,
    fixedPointsComplexFunctor_map_reduceInr_comp_fixedPointsComplexReduceIso_hom]

/-- The triangle `M^{φ=1} --m--> M^{φ=1} ⟶ (M/m)^{φ=1} ⟶ M^{φ=1}[1]` in the derived category: its
second map is induced by the canonical map `M ⟶ M/m`, and its third vertex is identified with the
mapping cone of multiplication by `m` through `fixedPointsReduceIso`. -/
-- The characteristic lemmas for the morphisms are typed through the objects, which must reduce.
@[expose]
def reduceFixedPointsTriangle (M : Algebra (𝟭 (CochainComplex C ℤ))) (m : ℤ) :
    Triangle (DerivedCategory C) :=
  Triangle.mk (m • 𝟙 M.fixedPoints) (fixedPointsFunctor.map ((reduceInr m).app M))
    ((M.fixedPointsReduceIso m).hom ≫
      DerivedCategory.Q.map (mappingCone.triangle (m • 𝟙 M.fixedPointsComplex)).mor₃ ≫
        (DerivedCategory.Q.commShiftIso (1 : ℤ)).hom.app M.fixedPointsComplex)

@[simp]
lemma reduceFixedPointsTriangle_obj₁ (M : Algebra (𝟭 (CochainComplex C ℤ))) (m : ℤ) :
    (M.reduceFixedPointsTriangle m).obj₁ = M.fixedPoints := (rfl)

@[simp]
lemma reduceFixedPointsTriangle_obj₂ (M : Algebra (𝟭 (CochainComplex C ℤ))) (m : ℤ) :
    (M.reduceFixedPointsTriangle m).obj₂ = M.fixedPoints := (rfl)

@[simp]
lemma reduceFixedPointsTriangle_obj₃ (M : Algebra (𝟭 (CochainComplex C ℤ))) (m : ℤ) :
    (M.reduceFixedPointsTriangle m).obj₃ = (M.reduce m).fixedPoints := (rfl)

@[simp]
lemma reduceFixedPointsTriangle_mor₁ (M : Algebra (𝟭 (CochainComplex C ℤ))) (m : ℤ) :
    (M.reduceFixedPointsTriangle m).mor₁ = m • 𝟙 M.fixedPoints := (rfl)

@[simp]
lemma reduceFixedPointsTriangle_mor₂ (M : Algebra (𝟭 (CochainComplex C ℤ))) (m : ℤ) :
    (M.reduceFixedPointsTriangle m).mor₂ = fixedPointsFunctor.map ((reduceInr m).app M) := (rfl)

@[simp]
lemma reduceFixedPointsTriangle_mor₃ (M : Algebra (𝟭 (CochainComplex C ℤ))) (m : ℤ) :
    (M.reduceFixedPointsTriangle m).mor₃ =
      (M.fixedPointsReduceIso m).hom ≫
        DerivedCategory.Q.map (mappingCone.triangle (m • 𝟙 M.fixedPointsComplex)).mor₃ ≫
          (DerivedCategory.Q.commShiftIso (1 : ℤ)).hom.app M.fixedPointsComplex := (rfl)

/-- **Reduction triangle for derived fixed points.** The triangle
`M^{φ=1} --m--> M^{φ=1} ⟶ (M/m)^{φ=1} ⟶ M^{φ=1}[1]` is distinguished. -/
theorem reduceFixedPointsTriangle_distinguished (M : Algebra (𝟭 (CochainComplex C ℤ))) (m : ℤ) :
    M.reduceFixedPointsTriangle m ∈ distTriang (DerivedCategory C) := by
  refine isomorphic_distinguished _
    (DerivedCategory.mappingCone_triangle_distinguished (m • 𝟙 M.fixedPointsComplex)) _ ?_
  refine Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (M.fixedPointsReduceIso m) ?_
    ((fixedPointsFunctor_map_reduceInr_comp_fixedPointsReduceIso_hom m M).trans
      (Category.id_comp _).symm) ?_
  all_goals simp [reduceFixedPointsTriangle]

end CategoryTheory.Endofunctor.Algebra
