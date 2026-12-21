/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Endomorphism.FixedPoints
public import TauCeti.Algebra.Homology.HomotopyCategory.MappingCone

/-!
# Reduction of a complex with an endomorphism modulo an integer

For a complex `M` with an endomorphism `φ` and an integer `m`, the reduction `M/m` is the mapping
cone of multiplication by `m` on `M`, with the endomorphism induced by `φ`. For complexes of
abelian groups or modules and `m ≠ 0`, `M/m` computes the derived tensor product `M ⊗ᴸ_ℤ ℤ/m`,
since `ℤ --m--> ℤ` resolves `ℤ/m`. For `m = pⁿ` this is the reduction modulo `pⁿ` of a
Frobenius module, and the maps `M/(k m) ⟶ M/m` induced by multiplication by `k` on the shifted
summand give the transition maps `M/pⁿ ⟶ M/pⁿ⁻¹`.

The main result is that derived fixed points commute with this reduction: the fixed-point
complex of `M/m` is isomorphic to the mapping cone of multiplication by `m` on the fixed-point
complex of `M`. Both are total complexes of the commuting square formed by `φ - 1` and `m`,
which `CochainComplex.mappingCone.transposeIso` identifies. In the derived category this gives
a distinguished triangle

`M^{φ=1} --m--> M^{φ=1} ⟶ (M/m)^{φ=1} ⟶ M^{φ=1}[1]`,

so `(M/m)^{φ=1}` is the derived reduction `M^{φ=1} ⊗ᴸ ℤ/m` of the fixed points.

## Main definitions

* `TauCeti.reduceFunctor m`: the reduction `M ↦ M/m` of complexes with an endomorphism, also
  written `M.reduce m`.
* `TauCeti.reduceTransition k m`: the transition maps `M/(k * m) ⟶ M/m`.
* `CategoryTheory.Endofunctor.Algebra.fixedPointsComplexReduceIso`: the isomorphism of complexes
  `(M/m)^{φ=1} ≅ cone(m : M^{φ=1} ⟶ M^{φ=1})`, and `fixedPointsReduceIso`, its image in the
  derived category.
* `CategoryTheory.Endofunctor.Algebra.reduceFixedPointsTriangle`: the triangle
  `M^{φ=1} ⟶ M^{φ=1} ⟶ (M/m)^{φ=1} ⟶ M^{φ=1}[1]` in the derived category.

## Main results

* `CategoryTheory.Endofunctor.Algebra.fixedPointsComplexReduceIso_hom_naturality` and
  `CategoryTheory.Endofunctor.Algebra.fixedPointsReduceIso_hom_naturality`: these isomorphisms
  are natural in equivariant maps.
* `CategoryTheory.Endofunctor.Algebra.reduceFixedPointsTriangle_distinguished`: the triangle is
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

-- The statements about fixed points of the reduction need its carrier to reduce to the mapping
-- cone of multiplication by `m`.
/-- The reduction `M/m` of complexes with an endomorphism modulo an integer `m`: the mapping cone
of multiplication by `m`, with the endomorphism induced by that of `M`. A morphism acts on both
summands of the mapping cone. -/
@[expose]
def reduceFunctor (m : ℤ) :
    Endofunctor.Algebra (𝟭 (CochainComplex C ℤ)) ⥤ Endofunctor.Algebra (𝟭 (CochainComplex C ℤ))
    where
  obj M :=
    { a := mappingCone (m • 𝟙 M.a)
      str := mappingCone.map _ _ (id (α := M.a ⟶ M.a) M.str) M.str (by simp) }
  map {M N} f :=
    { f := mappingCone.map _ _ f.f f.f (by simp)
      h := by
        dsimp only [Functor.id_map]
        rw [← mappingCone.map_comp, ← mappingCone.map_comp]
        congr 1 <;> exact f.h }
  map_id M := Endofunctor.Algebra.Hom.ext (mappingCone.map_id _)
  map_comp f g := Endofunctor.Algebra.Hom.ext
    (mappingCone.map_comp _ _ _ _ _ (by simp) _ _ (by simp))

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
  app M :=
    { f := mappingCone.map ((k * m) • 𝟙 M.a) (m • 𝟙 M.a) (k • 𝟙 M.a) (𝟙 M.a)
        (by simp [smul_smul, mul_comm])
      h := by
        dsimp only [Functor.id_map, reduceFunctor]
        rw [← mappingCone.map_comp, ← mappingCone.map_comp]
        congr 1 <;> simp }
  naturality M N f := by
    refine Endofunctor.Algebra.Hom.ext ?_
    dsimp only [Endofunctor.Algebra.comp_f, reduceFunctor]
    rw [← mappingCone.map_comp, ← mappingCone.map_comp]
    congr 1 <;> simp

@[simp]
lemma reduceTransition_app_f (k m : ℤ) (M : Endofunctor.Algebra (𝟭 (CochainComplex C ℤ))) :
    ((reduceTransition k m).app M).f =
      mappingCone.map ((k * m) • 𝟙 M.a) (m • 𝟙 M.a) (k • 𝟙 M.a) (𝟙 M.a)
        (by simp [smul_smul, mul_comm]) := (rfl)

end TauCeti

namespace CategoryTheory.Endofunctor.Algebra

open TauCeti

variable {C : Type u} [Category.{v} C]

section Preadditive

variable [Preadditive C] [HasBinaryBiproducts C]

/-- The reduction `M/m` of a complex with an endomorphism modulo an integer `m`. -/
abbrev reduce (M : Algebra (𝟭 (CochainComplex C ℤ))) (m : ℤ) : Algebra (𝟭 (CochainComplex C ℤ)) :=
  (reduceFunctor m).obj M

/-- The endomorphism `φ - 1` of the reduction is the map of mapping cones induced by `φ - 1`. -/
private lemma reduce_str_sub_id (M : Algebra (𝟭 (CochainComplex C ℤ))) (m : ℤ) :
    id (α := (M.reduce m).a ⟶ (M.reduce m).a) (M.reduce m).str - 𝟙 (M.reduce m).a =
      mappingCone.map _ _ (id (α := M.a ⟶ M.a) M.str - 𝟙 M.a)
        (id (α := M.a ⟶ M.a) M.str - 𝟙 M.a) (by simp [smul_sub]) := by
  rw [mappingCone.map_sub _ _ _ _ (by simp) _ _ (by simp), mappingCone.map_id]
  -- The structure map of the reduction is by definition the map of mapping cones induced by `φ`.
  rfl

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

/-- **Fixed points commute with reduction.** The fixed-point complex of the reduction `M/m` is
isomorphic to the mapping cone of multiplication by `m` on the fixed-point complex of `M`. Both
are total complexes of the commuting square of `φ - 1` and `m`, identified by
`CochainComplex.mappingCone.transposeIso`. -/
def fixedPointsComplexReduceIso (M : Algebra (𝟭 (CochainComplex C ℤ))) (m : ℤ) :
    (M.reduce m).fixedPointsComplex ≅ mappingCone (m • 𝟙 M.fixedPointsComplex) :=
  (CategoryTheory.shiftFunctor (CochainComplex C ℤ) (-1 : ℤ)).mapIso
      (mappingCone.mapIso (φ₁ := id (α := (M.reduce m).a ⟶ (M.reduce m).a) (M.reduce m).str -
          𝟙 (M.reduce m).a) (Iso.refl _) (Iso.refl _)
          ((Category.comp_id _).trans ((reduce_str_sub_id M m).trans
            (Category.id_comp _).symm)) ≪≫
        mappingCone.transposeIso (m • 𝟙 M.a) (m • 𝟙 M.a) (id (α := M.a ⟶ M.a) M.str - 𝟙 M.a)
          (id (α := M.a ⟶ M.a) M.str - 𝟙 M.a) (by simp [smul_sub])) ≪≫
    mappingCone.shiftIso _ (-1) ≪≫
    mappingCone.mapIso (Iso.refl _) (Iso.refl _) ((Category.comp_id _).trans
      ((shift_map_zsmul_id_eq M m).trans (Category.id_comp _).symm))

omit [HasBinaryBiproducts C] in
/-- Multiplication by an integer commutes with every morphism of complexes. -/
private lemma zsmul_id_comp_comm {K L : CochainComplex C ℤ} (m : ℤ) (g : K ⟶ L) :
    (m • 𝟙 K) ≫ g = g ≫ (m • 𝟙 L) := by
  simp

/-- The identification of `φ - 1` on the reduction with the map of mapping cones induced by
`φ - 1` is natural in equivariant maps. -/
private lemma reduce_sub_id_naturality (m : ℤ) {M N : Algebra (𝟭 (CochainComplex C ℤ))}
    (f : M ⟶ N)
    (hu : (id (α := M.a ⟶ M.a) M.str - 𝟙 M.a) ≫ f.f = f.f ≫ (id (α := N.a ⟶ N.a) N.str - 𝟙 N.a)) :
    mappingCone.map
        (id (α := (M.reduce m).a ⟶ (M.reduce m).a) (M.reduce m).str - 𝟙 (M.reduce m).a)
        (id (α := (N.reduce m).a ⟶ (N.reduce m).a) (N.reduce m).str - 𝟙 (N.reduce m).a)
        (mappingCone.map (m • 𝟙 M.a) (m • 𝟙 N.a) f.f f.f (by simp))
        (mappingCone.map (m • 𝟙 M.a) (m • 𝟙 N.a) f.f f.f (by simp))
        (fixedPointsDifference.naturality ((reduceFunctor m).map f)).symm ≫
      mappingCone.map
        (id (α := (N.reduce m).a ⟶ (N.reduce m).a) (N.reduce m).str - 𝟙 (N.reduce m).a)
        (mappingCone.map (m • 𝟙 N.a) (m • 𝟙 N.a) (id (α := N.a ⟶ N.a) N.str - 𝟙 N.a)
          (id (α := N.a ⟶ N.a) N.str - 𝟙 N.a) (by simp [smul_sub])) (𝟙 _) (𝟙 _)
        ((Category.comp_id _).trans ((reduce_str_sub_id N m).trans (Category.id_comp _).symm)) =
    mappingCone.map
        (id (α := (M.reduce m).a ⟶ (M.reduce m).a) (M.reduce m).str - 𝟙 (M.reduce m).a)
        (mappingCone.map (m • 𝟙 M.a) (m • 𝟙 M.a) (id (α := M.a ⟶ M.a) M.str - 𝟙 M.a)
          (id (α := M.a ⟶ M.a) M.str - 𝟙 M.a) (by simp [smul_sub])) (𝟙 _) (𝟙 _)
        ((Category.comp_id _).trans ((reduce_str_sub_id M m).trans (Category.id_comp _).symm)) ≫
      mappingCone.map _ _ (mappingCone.map (m • 𝟙 M.a) (m • 𝟙 N.a) f.f f.f (by simp))
        (mappingCone.map (m • 𝟙 M.a) (m • 𝟙 N.a) f.f f.f (by simp))
        (by rw [← mappingCone.map_comp, ← mappingCone.map_comp]; congr 1) := by
  refine (mappingCone.map_comp _ _ _ _ _ _ _ _ _).symm.trans
    (Eq.trans ?_ (mappingCone.map_comp _ _ _ _ _ _ _ _ _))
  congr 1 <;> exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The identification of the shifted multiplication by `m` on the mapping cocone of `φ - 1` is
natural in equivariant maps. -/
private lemma shift_map_zsmul_id_naturality (m : ℤ) {M N : Algebra (𝟭 (CochainComplex C ℤ))}
    (f : M ⟶ N)
    (hu : (id (α := M.a ⟶ M.a) M.str - 𝟙 M.a) ≫ f.f = f.f ≫ (id (α := N.a ⟶ N.a) N.str - 𝟙 N.a)) :
    mappingCone.map
        ((mappingCone.map (id (α := M.a ⟶ M.a) M.str - 𝟙 M.a) (id (α := M.a ⟶ M.a) M.str - 𝟙 M.a)
          (m • 𝟙 M.a) (m • 𝟙 M.a) (by simp [smul_sub]))⟦(-1 : ℤ)⟧')
        ((mappingCone.map (id (α := N.a ⟶ N.a) N.str - 𝟙 N.a) (id (α := N.a ⟶ N.a) N.str - 𝟙 N.a)
          (m • 𝟙 N.a) (m • 𝟙 N.a) (by simp [smul_sub]))⟦(-1 : ℤ)⟧')
        ((mappingCone.map _ _ f.f f.f hu)⟦(-1 : ℤ)⟧') ((mappingCone.map _ _ f.f f.f hu)⟦(-1 : ℤ)⟧')
        (by simp only [← Functor.map_comp, ← mappingCone.map_comp, zsmul_id_comp_comm]) ≫
      mappingCone.map _ (m • 𝟙 N.fixedPointsComplex) (𝟙 _) (𝟙 _)
        ((Category.comp_id _).trans ((shift_map_zsmul_id_eq N m).trans (Category.id_comp _).symm)) =
    mappingCone.map _ (m • 𝟙 M.fixedPointsComplex) (𝟙 _) (𝟙 _)
        ((Category.comp_id _).trans ((shift_map_zsmul_id_eq M m).trans (Category.id_comp _).symm)) ≫
      mappingCone.map (m • 𝟙 M.fixedPointsComplex) (m • 𝟙 N.fixedPointsComplex)
        (mappingCocone.map (id (α := M.a ⟶ M.a) M.str - 𝟙 M.a)
          (id (α := N.a ⟶ N.a) N.str - 𝟙 N.a) f.f f.f hu)
        (mappingCocone.map (id (α := M.a ⟶ M.a) M.str - 𝟙 M.a)
          (id (α := N.a ⟶ N.a) N.str - 𝟙 N.a) f.f f.f hu) (zsmul_id_comp_comm m _) := by
  refine (mappingCone.map_comp _ _ _ _ _ _ _ _ _).symm.trans
    (Eq.trans ?_ (mappingCone.map_comp _ _ _ _ _ _ _ _ _))
  congr 1 <;> exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The naturality square of `fixedPointsComplexReduceIso`, stated for its unfolded components:
the identification of `φ - 1` on the reduction, transposition, the shift isomorphism, and the
identification of the shifted multiplication by `m`. -/
private lemma fixedPointsComplexReduceIso_naturality_aux (m : ℤ)
    {M N : Algebra (𝟭 (CochainComplex C ℤ))} (f : M ⟶ N)
    (hu : (id (α := M.a ⟶ M.a) M.str - 𝟙 M.a) ≫ f.f = f.f ≫ (id (α := N.a ⟶ N.a) N.str - 𝟙 N.a)) :
    (mappingCone.map
        (id (α := (M.reduce m).a ⟶ (M.reduce m).a) (M.reduce m).str - 𝟙 (M.reduce m).a)
        (id (α := (N.reduce m).a ⟶ (N.reduce m).a) (N.reduce m).str - 𝟙 (N.reduce m).a)
        (mappingCone.map (m • 𝟙 M.a) (m • 𝟙 N.a) f.f f.f (by simp))
        (mappingCone.map (m • 𝟙 M.a) (m • 𝟙 N.a) f.f f.f (by simp))
        (fixedPointsDifference.naturality ((reduceFunctor m).map f)).symm ≫
      mappingCone.map
        (id (α := (N.reduce m).a ⟶ (N.reduce m).a) (N.reduce m).str - 𝟙 (N.reduce m).a)
        (mappingCone.map (m • 𝟙 N.a) (m • 𝟙 N.a) (id (α := N.a ⟶ N.a) N.str - 𝟙 N.a)
          (id (α := N.a ⟶ N.a) N.str - 𝟙 N.a) (by simp [smul_sub])) (𝟙 _) (𝟙 _)
        ((Category.comp_id _).trans ((reduce_str_sub_id N m).trans (Category.id_comp _).symm)) ≫
      mappingCone.transposeHom (m • 𝟙 N.a) (m • 𝟙 N.a) (id (α := N.a ⟶ N.a) N.str - 𝟙 N.a)
        (id (α := N.a ⟶ N.a) N.str - 𝟙 N.a) (by simp [smul_sub]))⟦(-1 : ℤ)⟧' ≫
      (mappingCone.shiftIso (mappingCone.map (id (α := N.a ⟶ N.a) N.str - 𝟙 N.a)
        (id (α := N.a ⟶ N.a) N.str - 𝟙 N.a) (m • 𝟙 N.a) (m • 𝟙 N.a) (by simp [smul_sub]))
          (-1)).hom ≫
      mappingCone.map _ (m • 𝟙 N.fixedPointsComplex) (𝟙 _) (𝟙 _)
        ((Category.comp_id _).trans ((shift_map_zsmul_id_eq N m).trans (Category.id_comp _).symm)) =
    ((mappingCone.map
        (id (α := (M.reduce m).a ⟶ (M.reduce m).a) (M.reduce m).str - 𝟙 (M.reduce m).a)
        (mappingCone.map (m • 𝟙 M.a) (m • 𝟙 M.a) (id (α := M.a ⟶ M.a) M.str - 𝟙 M.a)
          (id (α := M.a ⟶ M.a) M.str - 𝟙 M.a) (by simp [smul_sub])) (𝟙 _) (𝟙 _)
        ((Category.comp_id _).trans ((reduce_str_sub_id M m).trans (Category.id_comp _).symm)) ≫
      mappingCone.transposeHom (m • 𝟙 M.a) (m • 𝟙 M.a) (id (α := M.a ⟶ M.a) M.str - 𝟙 M.a)
        (id (α := M.a ⟶ M.a) M.str - 𝟙 M.a) (by simp [smul_sub]))⟦(-1 : ℤ)⟧' ≫
      (mappingCone.shiftIso (mappingCone.map (id (α := M.a ⟶ M.a) M.str - 𝟙 M.a)
        (id (α := M.a ⟶ M.a) M.str - 𝟙 M.a) (m • 𝟙 M.a) (m • 𝟙 M.a) (by simp [smul_sub]))
          (-1)).hom ≫
      mappingCone.map _ (m • 𝟙 M.fixedPointsComplex) (𝟙 _) (𝟙 _)
        ((Category.comp_id _).trans
          ((shift_map_zsmul_id_eq M m).trans (Category.id_comp _).symm))) ≫
      mappingCone.map (m • 𝟙 M.fixedPointsComplex) (m • 𝟙 N.fixedPointsComplex)
        (mappingCocone.map (id (α := M.a ⟶ M.a) M.str - 𝟙 M.a)
          (id (α := N.a ⟶ N.a) N.str - 𝟙 N.a) f.f f.f hu)
        (mappingCocone.map (id (α := M.a ⟶ M.a) M.str - 𝟙 M.a)
          (id (α := N.a ⟶ N.a) N.str - 𝟙 N.a) f.f f.f hu) (zsmul_id_comp_comm m _) := by
  -- Transposition is natural in `f`, viewed as a map of commutative squares.
  have hT := mappingCone.map_map_comp_transposeHom (m • 𝟙 M.a) (m • 𝟙 M.a)
    (id (α := M.a ⟶ M.a) M.str - 𝟙 M.a) (id (α := M.a ⟶ M.a) M.str - 𝟙 M.a) (by simp [smul_sub])
    (m • 𝟙 N.a) (m • 𝟙 N.a) (id (α := N.a ⟶ N.a) N.str - 𝟙 N.a)
    (id (α := N.a ⟶ N.a) N.str - 𝟙 N.a) (by simp [smul_sub]) f.f f.f f.f f.f (by simp) (by simp)
    hu hu
  rw [reassoc_of% reduce_sub_id_naturality m f hu, hT, Functor.map_comp, Functor.map_comp,
    Functor.map_comp, Category.assoc, Category.assoc, Category.assoc,
    mappingCone.shiftIso_hom_naturality_assoc (C := C)]
  -- It remains to compare the identifications of the shifted multiplication by `m`.
  rw [shift_map_zsmul_id_naturality m f hu]
  simp only [Category.assoc]
  -- The two sides differ only in how the objects of the identity maps are written.
  rfl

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
  have h := fixedPointsComplexReduceIso_naturality_aux m f (fixedPointsDifference.naturality f).symm
  rw [← mappingCone.transposeIso_hom, ← mappingCone.transposeIso_hom] at h
  -- Both isomorphisms unfold to the composites of the auxiliary lemma, and the fixed-point map
  -- of the reduction is the shift of a map of mapping cones.
  exact (Functor.map_comp_assoc (CategoryTheory.shiftFunctor (CochainComplex C ℤ) (-1 : ℤ)) _ _
    _).symm.trans h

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

/-- The triangle `M^{φ=1} --m--> M^{φ=1} ⟶ (M/m)^{φ=1} ⟶ M^{φ=1}[1]` in the derived category: the
image of the mapping cone triangle of multiplication by `m` on the fixed-point complex, with its
third vertex replaced through `fixedPointsReduceIso`. -/
-- The characteristic lemmas for the morphisms are typed through the objects, which must reduce.
@[expose]
def reduceFixedPointsTriangle (M : Algebra (𝟭 (CochainComplex C ℤ))) (m : ℤ) :
    Triangle (DerivedCategory C) :=
  Triangle.mk (m • 𝟙 M.fixedPoints)
    (DerivedCategory.Q.map (mappingCone.inr _) ≫ (M.fixedPointsReduceIso m).inv)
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
    (M.reduceFixedPointsTriangle m).mor₂ =
      DerivedCategory.Q.map (mappingCone.inr _) ≫ (M.fixedPointsReduceIso m).inv := (rfl)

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
  refine Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (M.fixedPointsReduceIso m) ?_ ?_ ?_
  all_goals simp [reduceFixedPointsTriangle]

end CategoryTheory.Endofunctor.Algebra
