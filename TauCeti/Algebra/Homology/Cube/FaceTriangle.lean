/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.Triangulated
public import TauCeti.Algebra.Homology.Cube.MappingCone
public import TauCeti.CategoryTheory.Triangulated.SplitVertex

/-!
# The triangle of the faces of a cube, and cancellation in a square of faces

Let `F : Finset (Fin (n + 1)) ⥤ C` be a cube in an additive category and `c` an index. Since the
cube complex of `F` is, up to a shift by one, the mapping cone of the map between its two faces at
`c` (`CategoryTheory.Functor.cubeComplexMappingConeIsoAt`), there is a triangle
`F₀ ⟶ F₁ ⟶ F⟦1⟧ ⟶ F₀⟦1⟧` of cube complexes, distinguished in the homotopy category. This file shows
that the triangle is natural in `F`, and uses it to cancel contractible summands in a square.

A map of cubes `φ : F ⟶ G` and an index `c` give a commutative square of cubes indexed by `Fin n`,
with corners the faces `F₀`, `F₁`, `G₀` and `G₁` at `c`, whose total complex is the mapping cone
of `φ`. The corners `F₁` and `G₀` each have one map entering them, from `F₀`, and one leaving
them, to `G₁`. Suppose that one of these two corners is the middle term of a
split short complex `X₁ ⟶ X₂ ⟶ X₃`, that the map leaving it is invertible on `X₁`, and that the map
entering it is invertible onto `X₃`. Then `X₁` cancels against `G₁` and `X₃` against `F₀`, and the
mapping cone of `φ` is homotopy equivalent to the cube complex of the remaining corner. For the cube
of resolutions of a link diagram, this is the cancellation behind the second Reidemeister move.

## Main definitions

* `CategoryTheory.NatTrans.cubeFaceZeroAt φ c`, `CategoryTheory.NatTrans.cubeFaceOneAt φ c`: the
  maps induced on the two faces by a map of cubes.
* `CategoryTheory.Functor.cubeFaceTriangleAt F c`: the triangle of the faces of a cube, and
  `CategoryTheory.NatTrans.cubeFaceTriangleAt φ c`, the morphism of triangles induced by a map of
  cubes.
* `CategoryTheory.Functor.cubeComplexHomotopyEquivOfMappingCone`: a homotopy equivalence from the
  mapping cone of the map between the faces, read on the cube complex.

## Main results

* `CategoryTheory.NatTrans.mappingCone_map_comp_cubeComplexMappingConeIsoAt_hom`: the cube complex
  is the mapping cone of its faces, naturally in the cube.
* `CategoryTheory.Functor.cubeFaceTriangleAt_distinguished`: the triangle of the faces is
  distinguished in the homotopy category.
* `CategoryTheory.NatTrans.nonempty_homotopyEquiv_mappingCone_of_splitting_cubeFaceZeroAt`,
  `CategoryTheory.NatTrans.nonempty_homotopyEquiv_mappingCone_of_splitting_cubeFaceOneAt`:
  cancellation in a square, when the split corner is `G₀` and when it is `F₁`.

## References

* D. Bar-Natan, *On Khovanov's categorification of the Jones polynomial*, Algebr. Geom. Topol. 2
  (2002), §3.5.
* D. Bar-Natan, *Fast Khovanov homology computations*, J. Knot Theory Ramifications 16 (2007),
  243--255, Lemma 4.2 (Gaussian elimination).
-/

public section

noncomputable section

open CategoryTheory Limits Finset CochainComplex

universe v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] {n : ℕ} {F G : Finset (Fin (n + 1)) ⥤ C}

/-! ### Maps of cubes on the faces -/

namespace NatTrans

/-- The map induced by a map of cubes on the `0`-faces in the direction of the index `c`. -/
abbrev cubeFaceZeroAt (φ : F ⟶ G) (c : Fin (n + 1)) : F.cubeFaceZeroAt c ⟶ G.cubeFaceZeroAt c :=
  Functor.whiskerLeft _ φ

/-- The map induced by a map of cubes on the `1`-faces in the direction of the index `c`. -/
abbrev cubeFaceOneAt (φ : F ⟶ G) (c : Fin (n + 1)) : F.cubeFaceOneAt c ⟶ G.cubeFaceOneAt c :=
  Functor.whiskerLeft _ φ

/-- The edge maps in the direction of `c` are natural in the cube. -/
@[reassoc]
lemma cubeFaceMapAt_naturality (φ : F ⟶ G) (c : Fin (n + 1)) :
    F.cubeFaceMapAt c ≫ φ.cubeFaceOneAt c = φ.cubeFaceZeroAt c ≫ G.cubeFaceMapAt c := by
  ext S
  simp

end NatTrans

variable [Preadditive C] [HasFiniteBiproducts C]

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

/-- **The mapping cone of the faces is natural in the cube**: for a map of cubes `φ : F ⟶ G`, the
isomorphisms `Functor.cubeComplexMappingConeIsoAt` intertwine the map of mapping cones induced by
`φ` on the two faces with the shift of the map induced by `φ` on the cube complexes. -/
@[reassoc]
lemma NatTrans.mappingCone_map_comp_cubeComplexMappingConeIsoAt_hom (φ : F ⟶ G) (c : Fin (n + 1)) :
    mappingCone.map (NatTrans.cubeComplexMap (F.cubeFaceMapAt c))
        (NatTrans.cubeComplexMap (G.cubeFaceMapAt c)) (NatTrans.cubeComplexMap (φ.cubeFaceZeroAt c))
        (NatTrans.cubeComplexMap (φ.cubeFaceOneAt c))
        (by simp only [← NatTrans.cubeComplexMap_comp, NatTrans.cubeFaceMapAt_naturality]) ≫
      (G.cubeComplexMappingConeIsoAt c).hom =
      (F.cubeComplexMappingConeIsoAt c).hom ≫ (NatTrans.cubeComplexMap φ)⟦(1 : ℤ)⟧' := by
  ext p : 1
  rw [mappingCone.ext_from_iff _ (p + 1) p rfl]
  refine ⟨(F.cubeFaceZeroAt c).cubeComplex_hom_ext fun S ↦ ?_,
    (F.cubeFaceOneAt c).cubeComplex_hom_ext fun S ↦ ?_⟩
  · simp
  · simp

/-! ### The triangle of the faces -/

namespace Functor

variable (F) (c : Fin (n + 1))

/-- **The triangle of the faces of a cube** in the direction of the index `c`: the cochain maps
`F₀ ⟶ F₁ ⟶ F⟦1⟧ ⟶ F₀⟦1⟧` between the cube complexes of the `0`-face, of the `1`-face and of the cube
`F` itself, where the first map is induced by the edges in the direction of `c`. It is the standard
triangle of the mapping cone of that map, with the mapping cone replaced by `F⟦1⟧` along
`Functor.cubeComplexMappingConeIsoAt`. -/
@[expose, simps! obj₁ obj₂ obj₃ mor₁ mor₂ mor₃, implicit_reducible]
def cubeFaceTriangleAt : Pretriangulated.Triangle (CochainComplex C ℤ) :=
  Pretriangulated.Triangle.mk (NatTrans.cubeComplexMap (F.cubeFaceMapAt c))
    (mappingCone.inr _ ≫ (F.cubeComplexMappingConeIsoAt c).hom)
    ((F.cubeComplexMappingConeIsoAt c).inv ≫ (mappingCone.triangle _).mor₃)

/-- The triangle of the faces of a cube is isomorphic to the standard triangle of the mapping cone
of the map between the faces. -/
def cubeFaceTriangleAtIso : F.cubeFaceTriangleAt c ≅
    mappingCone.triangle (NatTrans.cubeComplexMap (F.cubeFaceMapAt c)) :=
  Pretriangulated.Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _)
    (F.cubeComplexMappingConeIsoAt c).symm (by simp) (by simp) (by simp)

/-- The triangle of the faces of a cube is distinguished in the homotopy category. -/
theorem cubeFaceTriangleAt_distinguished :
    (HomotopyCategory.quotient C (ComplexShape.up ℤ)).mapTriangle.obj
      (F.cubeFaceTriangleAt c) ∈ distTriang _ :=
  Pretriangulated.isomorphic_distinguished _
    (HomotopyCategory.mappingCone_triangleh_distinguished _) _
    ((HomotopyCategory.quotient _ _).mapTriangle.mapIso (F.cubeFaceTriangleAtIso c))

end Functor

/-- A map of cubes induces a morphism between the triangles of their faces. -/
@[expose, simps]
def NatTrans.cubeFaceTriangleAt (φ : F ⟶ G) (c : Fin (n + 1)) :
    F.cubeFaceTriangleAt c ⟶ G.cubeFaceTriangleAt c where
  hom₁ := NatTrans.cubeComplexMap (φ.cubeFaceZeroAt c)
  hom₂ := NatTrans.cubeComplexMap (φ.cubeFaceOneAt c)
  hom₃ := (NatTrans.cubeComplexMap φ)⟦(1 : ℤ)⟧'
  comm₁ := by
    dsimp
    simp only [← NatTrans.cubeComplexMap_comp, NatTrans.cubeFaceMapAt_naturality]
  comm₂ := by
    dsimp
    rw [Category.assoc, ← φ.mappingCone_map_comp_cubeComplexMappingConeIsoAt_hom,
      mappingCone.inr_comp_map_assoc]
  comm₃ := by
    dsimp
    rw [← cancel_epi (F.cubeComplexMappingConeIsoAt c).hom, Category.assoc, Iso.hom_inv_id_assoc,
      ← φ.mappingCone_map_comp_cubeComplexMappingConeIsoAt_hom_assoc, Iso.hom_inv_id_assoc]
    exact (mappingCone.map_comp_triangle_mor₃ _ _ _ _ _).symm

/-! ### Cancellation in a square face -/

section Cancellation

open HomotopyCategory Pretriangulated

/-- If the cone of the shift of a cochain map is, in the homotopy category, the shift of a complex
`M`, then the cone of the map itself is homotopy equivalent to `M`. -/
private lemma nonempty_homotopyEquiv_mappingCone_of_iso_shift {K L M : CochainComplex C ℤ}
    (f : K ⟶ L) (e : (quotient C (ComplexShape.up ℤ)).obj (mappingCone (f⟦(1 : ℤ)⟧')) ≅
      ((quotient C (ComplexShape.up ℤ)).obj M)⟦(1 : ℤ)⟧) :
    Nonempty (HomotopyEquiv (mappingCone f) M) :=
  ⟨homotopyEquivOfIso ((CategoryTheory.shiftFunctor _ (1 : ℤ)).preimageIso
    (((quotient C (ComplexShape.up ℤ)).commShiftIso (1 : ℤ)).symm.app _ ≪≫
      (quotient C (ComplexShape.up ℤ)).mapIso (mappingCone.shiftIso f 1) ≪≫ e))⟩

variable (φ : F ⟶ G) (c : Fin (n + 1)) {S : ShortComplex (Finset (Fin n) ⥤ C)}
  (σ : S.Splitting)

include σ

/-- **Cancellation in the `0`-face of the target.** Let `φ : F ⟶ G` be a map of cubes and `c` an
index, so that `φ` and the edges in the direction of `c` form a square of cubes, and suppose that
the `0`-face of `G` at `c` is the middle term of a split short complex of cubes `S`. If the edges of
`G` in the direction of `c` are invertible on `S.X₁` and `φ` is invertible from the `0`-face of `F`
onto `S.X₃`, then the mapping cone of `φ` is homotopy equivalent to the cube complex of the
remaining vertex of the square, the `1`-face of `F`. -/
theorem NatTrans.nonempty_homotopyEquiv_mappingCone_of_splitting_cubeFaceZeroAt
    (e : S.X₂ ≅ G.cubeFaceZeroAt c) [IsIso (S.f ≫ e.hom ≫ G.cubeFaceMapAt c)]
    [IsIso (φ.cubeFaceZeroAt c ≫ e.inv ≫ S.g)] :
    Nonempty (HomotopyEquiv (mappingCone (NatTrans.cubeComplexMap φ))
      (F.cubeFaceOneAt c).cubeComplex) := by
  let H := cubeComplexFunctor C (Fin n) ⋙ quotient C (ComplexShape.up ℤ)
  let S' : ShortComplex (Finset (Fin n) ⥤ C) := .mk (S.f ≫ e.hom) (e.inv ≫ S.g) (by simp)
  let σ' : S'.Splitting := σ.ofIso (ShortComplex.isoMk (Iso.refl _) e (Iso.refl _)
    (by simp [S']) (by simp [S']))
  have h₁ : IsIso ((S'.map H).f ≫ (quotient C _).map (G.cubeFaceTriangleAt c).mor₁) := by
    have : IsIso (S'.f ≫ G.cubeFaceMapAt c) := by simpa [S']
    have h : IsIso (H.map (S'.f ≫ G.cubeFaceMapAt c)) := inferInstance
    rwa [H.map_comp] at h
  have h₃ : IsIso ((quotient C _).map (φ.cubeFaceTriangleAt c).hom₁ ≫ (S'.map H).g) := by
    have h : IsIso (H.map (φ.cubeFaceZeroAt c ≫ S'.g)) := inferInstance
    rwa [H.map_comp] at h
  obtain ⟨i⟩ := nonempty_iso_of_splitting_obj₁ (σ'.map H) (F.cubeFaceTriangleAt_distinguished c)
    (G.cubeFaceTriangleAt_distinguished c)
    ((quotient C (ComplexShape.up ℤ)).mapTriangle.map (φ.cubeFaceTriangleAt c)).comm₃
    (mappingCone_triangleh_distinguished ((NatTrans.cubeComplexMap φ)⟦(1 : ℤ)⟧'))
    h₁ h₃
  exact nonempty_homotopyEquiv_mappingCone_of_iso_shift _ i

/-- **Cancellation in the `1`-face of the source.** Let `φ : F ⟶ G` be a map of cubes and `c` an
index, so that `φ` and the edges in the direction of `c` form a square of cubes, and suppose that
the `1`-face of `F` at `c` is the middle term of a split short complex of cubes `S`. If `φ` is
invertible from `S.X₁` to the `1`-face of `G` and the edges of `F` in the direction of `c` are
invertible onto `S.X₃`, then the mapping cone of `φ` is homotopy equivalent to the cube complex of
the remaining vertex of the square, the `0`-face of `G`. -/
theorem NatTrans.nonempty_homotopyEquiv_mappingCone_of_splitting_cubeFaceOneAt
    (e : S.X₂ ≅ F.cubeFaceOneAt c) [IsIso (S.f ≫ e.hom ≫ φ.cubeFaceOneAt c)]
    [IsIso (F.cubeFaceMapAt c ≫ e.inv ≫ S.g)] :
    Nonempty (HomotopyEquiv (mappingCone (NatTrans.cubeComplexMap φ))
      (G.cubeFaceZeroAt c).cubeComplex) := by
  let H := cubeComplexFunctor C (Fin n) ⋙ quotient C (ComplexShape.up ℤ)
  let S' : ShortComplex (Finset (Fin n) ⥤ C) := .mk (S.f ≫ e.hom) (e.inv ≫ S.g) (by simp)
  let σ' : S'.Splitting := σ.ofIso (ShortComplex.isoMk (Iso.refl _) e (Iso.refl _)
    (by simp [S']) (by simp [S']))
  have h₁ : IsIso ((S'.map H).f ≫ (quotient C _).map (φ.cubeFaceTriangleAt c).hom₂) := by
    have : IsIso (S'.f ≫ φ.cubeFaceOneAt c) := by simpa [S']
    have h : IsIso (H.map (S'.f ≫ φ.cubeFaceOneAt c)) := inferInstance
    rwa [H.map_comp] at h
  have h₃ : IsIso ((quotient C _).map (F.cubeFaceTriangleAt c).mor₁ ≫ (S'.map H).g) := by
    have h : IsIso (H.map (F.cubeFaceMapAt c ≫ S'.g)) := inferInstance
    rwa [H.map_comp] at h
  obtain ⟨i⟩ := nonempty_iso_of_splitting_obj₂ (σ'.map H) (F.cubeFaceTriangleAt_distinguished c)
    (G.cubeFaceTriangleAt_distinguished c)
    ((quotient C (ComplexShape.up ℤ)).mapTriangle.map (φ.cubeFaceTriangleAt c)).comm₂
    (mappingCone_triangleh_distinguished ((NatTrans.cubeComplexMap φ)⟦(1 : ℤ)⟧'))
    h₁ h₃
  exact nonempty_homotopyEquiv_mappingCone_of_iso_shift _ i

end Cancellation

/-- If the mapping cone of the map between the two faces of a cube `F` in the direction of an index
is homotopy equivalent to `M`, then the cube complex of `F` is homotopy equivalent to `M⟦-1⟧`. -/
def Functor.cubeComplexHomotopyEquivOfMappingCone (F : Finset (Fin (n + 1)) ⥤ C) (c : Fin (n + 1))
    {M : CochainComplex C ℤ}
    (e : HomotopyEquiv (mappingCone (NatTrans.cubeComplexMap (F.cubeFaceMapAt c))) M) :
    HomotopyEquiv F.cubeComplex (M⟦(-1 : ℤ)⟧) :=
  (HomotopyEquiv.ofIso ((shiftFunctorCompIsoId _ (1 : ℤ) (-1) (by norm_num)).app _).symm).trans
    (((HomotopyEquiv.ofIso (F.cubeComplexMappingConeIsoAt c).symm).trans e).shift (-1))

end CategoryTheory
