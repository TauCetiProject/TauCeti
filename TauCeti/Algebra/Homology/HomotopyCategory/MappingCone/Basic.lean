/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.Acyclic
public import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
public import TauCeti.Algebra.Homology.Additive
public import TauCeti.Algebra.Homology.HomotopyCategory.HomComplex.Basic
public import TauCeti.Algebra.Homology.HomotopyCofiber
public import TauCeti.Algebra.Homology.Homotopy

/-!
# Mapping cones and homotopy equivalences

The standard null-homotopy of `f ≫ mappingCone.inr f` has components given by
`mappingCone.inl f`. This file exposes that homotopy and the component formulas relating
Mathlib's mapping-cone API to its underlying homotopy-cofiber construction.

For Mathlib's `mappingCone.mapOfHomotopy`, the component formulas retain the specified square
homotopy. These maps compose using `Homotopy.compSquare`, and a specified degree-minus-two
cochain whose differential is the difference of two square homotopies induces a homotopy
of the cone maps (`mapOfHomotopyHomotopy`). This uses Joël Riou's `mappingCone.descHomotopy`.

A morphism of cochain complexes `f : K ⟶ L` sits in the distinguished triangle
`K ⟶ L ⟶ cone f ⟶ K⟦1⟧` of the homotopy category. In a pretriangulated category the third
object of a distinguished triangle is zero exactly when its first morphism is an isomorphism, so
the mapping cone of `f` is zero in the homotopy category exactly when `f` becomes an isomorphism
there, in particular when `f` is a homotopy equivalence. Being zero in the homotopy category means
that the identity is null-homotopic, which is the form in which this file records the statement.
In an abelian category the same triangle shows that `f` is a quasi-isomorphism exactly when its
mapping cone is acyclic, since the quasi-isomorphisms of the homotopy category are the morphisms
whose cones are acyclic.

## Main results

* `CochainComplex.mappingCone.inl_v_fst_v_apply`, `inl_v_snd_v_apply`, `inr_f_fst_v_apply` and
  `inr_f_snd_v_apply`: the composites of the inclusions and the projections, on elements.
* `CochainComplex.mappingCone.inrCompHomotopy`: the standard null-homotopy of the composite of
  `f` with the right inclusion into its mapping cone; as a cochain it is `mappingCone.inl f`
  (`CochainComplex.mappingCone.ofHomotopy_inrCompHomotopy`).
* `CochainComplex.mappingCone.desc_inl_inr`: the morphism from the mapping cone given by this
  null-homotopy is the identity.
* `CochainComplex.mappingCone.lift_comp_triangle_mor₃`: the composite of a lift into a mapping cone
  with the third morphism of its triangle.
* `CochainComplex.homotopyEquivalences_iff_isZero_quotient_obj_mappingCone`: a morphism is a
  homotopy equivalence exactly when its mapping cone is zero in the homotopy category.
* `CochainComplex.mappingCone.nonempty_homotopy_id_zero_of_isIso_quotient_map`: the mapping cone
  of a morphism inverted by the homotopy category is contractible.
* `CochainComplex.mappingCone.isIso_quotient_map_of_cone_contraction`: a contraction of the
  mapping cone makes the image of the map invertible in the homotopy category.
* `CochainComplex.mappingCone.nonempty_homotopy_id_zero_of_homotopyEquiv`: the mapping cone of a
  homotopy equivalence is contractible.
* `CochainComplex.quasiIso_iff_acyclic_mappingCone`: in an abelian category, a morphism is a
  quasi-isomorphism exactly when its mapping cone is acyclic.
* `CategoryTheory.ObjectProperty.IsStableUnderMappingCone`: the class of properties of cochain
  complexes stable under mapping cones.
* `CochainComplex.mappingCone.isIso_inr_of_isZero` and
  `CochainComplex.mappingCone.isIso_triangle_mor₃_of_isZero`: the mapping cone of `0 ⟶ L` is `L`,
  and the mapping cone of `K ⟶ 0` is `K⟦1⟧`. Degreewise, `CochainComplex.mappingCone.inr f` is an
  isomorphism in degree `n` with inverse `(CochainComplex.mappingCone.snd f).v n n _` when `K`
  vanishes in degree `n + 1` (`CochainComplex.mappingCone.isIso_inr_f_of_isZero`,
  `CochainComplex.mappingCone.snd_v_inr_f_of_isZero`).
* `CochainComplex.mappingCone.isIso_map_f`: the map of mapping cones induced by a commutative
  square is an isomorphism in each degree where the vertical maps are.
* `CochainComplex.mappingCone.map_sub` and `CochainComplex.mappingCone.map_zsmul`: the map of
  mapping cones is additive in the commutative square.
* `CochainComplex.mappingCone.map_comp_map_id_id`: maps of mapping cones induced by commutative
  squares commute with the identifications of mapping cones of equal maps.
* `CochainComplex.mappingCone.inr_comp_map`, `CochainComplex.mappingCone.map_comp_triangle_mor₃`:
  the map of mapping cones is compatible with the inclusions and with the third morphisms of the
  mapping cone triangles.
* `CochainComplex.mappingCone.mapHomotopy`: homotopies of the vertical maps of a commutative
  square, compatible with its horizontal maps, induce a homotopy of the maps of mapping cones.
* `CategoryTheory.ShortComplex.Splitting.mappingConeGHomotopyEquiv`: for a short complex of
  cochain complexes split by chain maps, the mapping cone of the split epimorphism `S.g` is
  homotopy equivalent to `S.X₁⟦1⟧`.
* `Homotopy.shift_hom`: the components of the shift of a homotopy of cochain maps.
* `HomotopyEquiv.shift`: the shift of a homotopy equivalence of cochain complexes.

## Mapping cones of natural transformations and shifts

Mathlib's `CochainComplex.mappingCone.shiftIso φ n : (mappingCone φ)⟦n⟧ ≅ mappingCone (φ⟦n⟧')`
multiplies the first component by `(-1)^n`. This file proves that it is natural in commutative
squares and compatible with the isomorphisms `shiftFunctorZero` and `shiftFunctorAdd`. For a
natural transformation `τ : F ⟶ G` of functors `D ⥤ CochainComplex C ℤ`, the mapping cones
`X ↦ mappingCone (τ.app X)` form a functor `NatTrans.mappingConeFunctor τ`. When `F`, `G` and
`τ` commute with the shifts of `D` and of cochain complexes, so does this functor: its
commutation isomorphism at `X` is the map of mapping cones induced by those of `F` and `G`,
followed by the inverse of `shiftIso`. For instance, the homotopy limit `Cone(δ)[-1]` of a
complex of towers of modules is built from such a functor.

* `CochainComplex.mappingCone.shiftFunctor_map_inr_comp_shiftIso_hom`: `shiftIso` is compatible
  with the right inclusions.
* `CochainComplex.mappingCone.shiftIso_hom_naturality`,
  `CochainComplex.mappingCone.shiftFunctorZero_inv_app_shiftIso_hom` and
  `CochainComplex.mappingCone.shiftFunctorAdd_inv_app_shiftIso_hom`: naturality and coherence
  of `shiftIso`.
* `CochainComplex.mappingCone.mapIso`: the isomorphism of mapping cones induced by an
  isomorphism of arrows.
* `NatTrans.mappingConeFunctor`: the mapping cone of a natural transformation, as a functor, which
  commutes with the shifts when `τ` does.
* `NatTrans.mappingConeFunctorMap`: the map of mapping cone functors induced by a commutative
  square of natural transformations.
* `NatTrans.mappingConeFunctorMapIso`: the isomorphism of mapping cone functors induced by a
  commutative square of natural transformations whose vertical maps are isomorphisms.

## Mapping cones of maps of mapping cones

A commutative square `a ≫ v = u ≫ b` of cochain complexes, with `a : X₁ ⟶ X₂`, `b : Y₁ ⟶ Y₂`,
`u : X₁ ⟶ Y₁` and `v : X₂ ⟶ Y₂`, induces maps of mapping cones `cone a ⟶ cone b` and
`cone u ⟶ cone v`. Their mapping cones are isomorphic: in degree `n` both are
`X₁ⁿ⁺² ⊕ X₂ⁿ⁺¹ ⊕ Y₁ⁿ⁺¹ ⊕ Y₂ⁿ`, and the isomorphism changes the sign of the first summand. It is
compatible with the right inclusions of `cone v` and with the third morphisms of the mapping cone
triangles. It is built with Joël Riou's `mappingCone.lift` and `mappingCone.descCocycle`.

For a natural transformation `α : F ⟶ G` of additive functors, the mapping cone of the induced
natural transformation of functors on cochain complexes, evaluated at the mapping cone of `φ`,
is such a mapping cone of a map of mapping cones, after Mathlib's identification
`mappingCone.mapHomologicalComplexIso` of `F (cone φ)` with `cone (F φ)`. Hence the functor
`NatTrans.mappingConeFunctor` sends mapping cone triangles to mapping cone triangles, compatibly
with its commutation with the shifts, as Mathlib's `CochainComplex.mappingCone.mapTriangleIso`
does for a single additive functor.

* `CochainComplex.mappingCone.transposeIso`: the isomorphism between the mapping cones of
  `cone a ⟶ cone b` and of `cone u ⟶ cone v`.
* `CochainComplex.mappingCone.map_map_comp_transposeHom`: its naturality in maps of commutative
  squares.
* `CochainComplex.mappingCone.map_inr_inr_comp_transposeHom` and
  `CochainComplex.mappingCone.map_triangle_mor₃_comp_shiftIso_inv`: its compatibility with the
  mapping cone triangles.
* `CochainComplex.mappingCone.mapHomologicalComplexIso_hom_naturality`: naturality of
  `mapHomologicalComplexIso` in the additive functor.
* `CochainComplex.mappingCone.mapHomologicalComplexIso_hom_map`: naturality of the same
  isomorphism in commutative squares of complexes.
* `NatTrans.mappingConeFunctorCompMapHomologicalComplexIso`: the resulting natural
  isomorphism for the mapping cone of a natural transformation.
* `NatTrans.mapHomologicalComplexCompMappingConeFunctorIso`: precomposing the mapping cone functor
  of a natural transformation with a functor gives the mapping cone functor of the whiskered
  transformation, for functors preserving zero morphisms.
* `CochainComplex.mappingCone.mapArrowHom_eq_map`: the cofiber arrow map and the standard
  cochain mapping cone map agree.
* `NatTrans.mappingConeFunctorMapTriangleIso`: the image of a mapping cone triangle by the mapping
  cone functor of a natural transformation of additive functors.

The lemmas `CochainComplex.mappingCone.mapArrowHom_eq_map` and
`CochainComplex.mappingCone.mapHomologicalComplexIso_hom_map` are adapted from
[HodgeConjecture's mapping-cone naturality file](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/Algebra/Homology/DerivedCategory/MappingConeMapNaturality.lean).

-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated HomologicalComplex

universe v u

namespace CochainComplex.mappingCone

-- The composites of the inclusions and the projections, on elements of a concrete category.
attribute [elementwise (attr := simp)] inl_v_fst_v inl_v_snd_v inr_f_fst_v inr_f_snd_v

variable {C : Type u} [Category.{v} C] [Preadditive C] {K L : CochainComplex C ℤ} (f : K ⟶ L)

section HasHomotopyCofiber

variable [HasHomotopyCofiber f]

/-- The components of `mappingCone.inl` are the left inclusions of the underlying homotopy
cofiber. -/
lemma inl_v_eq_inlX (i j : ℤ) (hij : j + 1 = i) :
    (inl f).v i j (by omega) = homotopyCofiber.inlX f i j hij :=
  rfl

/-- The standard null-homotopy of `f ≫ mappingCone.inr f`, whose components are those of
`mappingCone.inl f`. -/
noncomputable def inrCompHomotopy : Homotopy (f ≫ inr f) 0 :=
  homotopyCofiber.inrCompHomotopy f fun j ↦ ⟨j - 1, by simp⟩

/-- The components of the standard null-homotopy of `f ≫ mappingCone.inr f`. -/
lemma inrCompHomotopy_hom (i j : ℤ) (hij : j + 1 = i) :
    (inrCompHomotopy f).hom i j = (inl f).v i j (by omega) := by
  rw [inl_v_eq_inlX f i j hij]
  exact homotopyCofiber.inrCompHomotopy_hom f _ i j hij

/-- As a cochain, the standard null-homotopy of `f ≫ mappingCone.inr f` is `mappingCone.inl f`. -/
@[simp]
lemma ofHomotopy_inrCompHomotopy : HomComplex.Cochain.ofHomotopy (inrCompHomotopy f) = inl f :=
  HomComplex.Cochain.ext _ _ fun p q hpq ↦ inrCompHomotopy_hom f p q (by omega)

/-- The morphism from the mapping cone of `f` given by the standard null-homotopy
`mappingCone.inl f` of `f ≫ mappingCone.inr f` is the identity. -/
@[simp]
lemma desc_inl_inr : desc f (inl f) (inr f) (δ_inl f) = 𝟙 _ := by
  ext n
  apply ext_from f (n + 1) n rfl <;> simp

/-- A variant of `inl_v_fst_v` with an arbitrary target degree. -/
@[reassoc]
lemma inl_v_fst_v' (p q r : ℤ) (h₁ : p + -1 = q) (h₂ : q + 1 = r) :
    (inl f).v p q h₁ ≫ (fst f).val.v q r h₂ = (K.XIsoOfEq (show p = r by lia)).hom := by
  obtain rfl : r = p := by lia
  simp

/-- A variant of `inl_v_snd_v` with an arbitrary target degree. -/
@[reassoc]
lemma inl_v_snd_v' (p q r : ℤ) (h₁ : p + -1 = q) (h₂ : q + 0 = r) :
    (inl f).v p q h₁ ≫ (snd f).v q r h₂ = 0 := by
  obtain rfl : r = q := by lia
  simp

/-- A variant of `inr_f_snd_v` with an arbitrary target degree. -/
@[reassoc]
lemma inr_f_snd_v' (p q : ℤ) (h : p + 0 = q) :
    (inr f).f p ≫ (snd f).v p q h = (L.XIsoOfEq (show p = q by lia)).hom := by
  obtain rfl : q = p := by lia
  simp

/-- The inclusion `mappingCone.inr f` of `L` into the mapping cone of `f : K ⟶ L` is a
monomorphism: it is the inclusion `homotopyCofiber.inr f`. -/
instance mono_inr : Mono (inr f) :=
  inferInstanceAs (Mono (homotopyCofiber.inr f))

/-- In a degree `n` where the source of `f` vanishes in degree `n + 1`, the second projection of
the mapping cone followed by the right inclusion is the identity. -/
@[reassoc]
lemma snd_v_inr_f_of_isZero (n : ℤ) (hK : IsZero (K.X (n + 1))) :
    (snd f).v n n (add_zero n) ≫ (inr f).f n = 𝟙 _ := by
  apply ext_from f (n + 1) n rfl
  · exact hK.eq_of_src _ _
  · simp

/-- The right inclusion of the mapping cone is an isomorphism in each degree `n` where the source
of `f` vanishes in degree `n + 1`. -/
lemma isIso_inr_f_of_isZero (n : ℤ) (hK : IsZero (K.X (n + 1))) : IsIso ((inr f).f n) :=
  ⟨(snd f).v n n (add_zero n), by simp, snd_v_inr_f_of_isZero f n hK⟩

/-- The mapping cone of a morphism from a zero complex is its target, through the right
inclusion. -/
lemma isIso_inr_of_isZero (hK : IsZero K) : IsIso (inr f) := by
  have (n : ℤ) : IsIso ((inr f).f n) :=
    isIso_inr_f_of_isZero f n ((HomologicalComplex.eval _ _ (n + 1)).map_isZero hK)
  exact HomologicalComplex.Hom.isIso_of_components _

end HasHomotopyCofiber

variable [HasBinaryBiproducts C]

/-- The mapping cone of a morphism to a zero complex is the shift of its source, through the third
morphism of the mapping cone triangle. -/
lemma isIso_triangle_mor₃_of_isZero (hL : IsZero L) : IsIso (triangle f).mor₃ := by
  have (n : ℤ) : IsIso ((triangle f).mor₃.f n) := by
    refine ⟨-(K.shiftFunctorObjXIso 1 n (n + 1) rfl).hom ≫ (inl f).v (n + 1) n (by lia), ?_, ?_⟩
    · apply ext_from f (n + 1) n rfl
      · rw [inl_v_triangle_mor₃_f_assoc]
        simp
      · exact ((HomologicalComplex.eval _ _ n).map_isZero hL).eq_of_src _ _
    · rw [Preadditive.neg_comp, Category.assoc, inl_v_triangle_mor₃_f, Preadditive.comp_neg,
        neg_neg, Iso.hom_inv_id]
  exact HomologicalComplex.Hom.isIso_of_components _

open HomComplex in
/-- The left inclusion of the mapping cone followed by the third morphism of the mapping cone
triangle is minus the degree `-1` cochain from `K` to `K⟦1⟧` given by the identity. -/
lemma inl_comp_triangle_mor₃ :
    (inl f).comp (Cochain.ofHom (triangle f).mor₃) (add_zero (-1)) =
      -(Cochain.ofHom (𝟙 K)).rightShift 1 (-1) (by lia) := by
  ext p q hpq
  rw [Cochain.comp_zero_cochain_v, Cochain.ofHom_v, inl_v_triangle_mor₃_f, Cochain.neg_v,
    Cochain.rightShift_v _ 1 (-1) _ p q hpq p (add_zero p)]
  simp

open HomComplex in
/-- Composing a lift into a mapping cone with the third morphism of its triangle gives the
shifted morphism corresponding to the negative of the lift's degree-one cocycle. -/
theorem lift_comp_triangle_mor₃ {M : CochainComplex C ℤ}
    (α : Cocycle M K 1) (β : Cochain M L 0)
    (h : δ 0 1 β + α.val.comp (Cochain.ofHom f) (add_zero 1) = 0) :
    lift f α β h ≫ (triangle f).mor₃ = Cocycle.equivHomShift.symm (-α) := by
  -- The third morphism of `triangle f` is represented by the negative of the first projection.
  change _ ≫ Cocycle.equivHomShift.symm (-fst f) = _
  rw [← Cocycle.equivHomShift_symm_precomp]
  apply congrArg Cocycle.equivHomShift.symm
  apply Cocycle.ext
  simp only [Cocycle.precomp_coe, Cocycle.coe_neg, Cochain.comp_neg, lift_fst]

section

variable [HasZeroObject C]

/-- A morphism of cochain complexes is a homotopy equivalence if and only if its mapping cone is
zero in the homotopy category. -/
theorem _root_.CochainComplex.homotopyEquivalences_iff_isZero_quotient_obj_mappingCone :
    homotopyEquivalences _ _ f ↔ IsZero ((HomotopyCategory.quotient C _).obj (mappingCone f)) := by
  rw [← isIso_quotient_map_iff_homotopyEquivalences]
  exact (Triangle.isZero₃_iff_isIso₁ _
    (HomotopyCategory.mappingCone_triangleh_distinguished f)).symm

/-- The mapping cone of a morphism which becomes an isomorphism in the homotopy category is
contractible. -/
theorem nonempty_homotopy_id_zero_of_isIso_quotient_map
    [IsIso ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map f)] :
    Nonempty (Homotopy (𝟙 (mappingCone f)) 0) :=
  (HomotopyCategory.isZero_quotient_obj_iff _).1
    ((homotopyEquivalences_iff_isZero_quotient_obj_mappingCone f).1
      ((isIso_quotient_map_iff_homotopyEquivalences f).1 inferInstance))

/-- If the mapping cone of a cochain map is contractible, its image in the homotopy
category is invertible. -/
theorem isIso_quotient_map_of_cone_contraction (g : K ⟶ L)
    (h : Homotopy (𝟙 (mappingCone g)) 0) :
    IsIso ((_root_.HomotopyCategory.quotient C (.up ℤ)).map g) :=
  (Pretriangulated.Triangle.isZero₃_iff_isIso₁ _
    (_root_.HomotopyCategory.mappingCone_triangleh_distinguished g)).1
      ((_root_.HomotopyCategory.isZero_quotient_obj_iff (mappingCone g)).2 ⟨h⟩)

/-- The mapping cone of a homotopy equivalence is contractible. -/
theorem nonempty_homotopy_id_zero_of_homotopyEquiv (e : HomotopyEquiv K L) :
    Nonempty (Homotopy (𝟙 (mappingCone e.hom)) 0) :=
  have : IsIso ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map e.hom) :=
    inferInstanceAs (IsIso (HomotopyCategory.isoOfHomotopyEquiv e).hom)
  nonempty_homotopy_id_zero_of_isIso_quotient_map e.hom

end

section DescHomotopy

open HomComplex

variable {M : CochainComplex C ℤ} (f₁ f₂ : mappingCone f ⟶ M) (γ₁ : Cochain K M (-2))
  (γ₂ : Cochain L M (-1))

/-- The components of `descHomotopy f f₁ f₂ γ₁ γ₂ h₁ h₂` are those of the cochain
`descCochain f γ₁ γ₂`. -/
lemma descHomotopy_hom
    (h₁ : (inl f).comp (Cochain.ofHom f₁) (add_zero (-1)) =
      δ (-2) (-1) γ₁ + (Cochain.ofHom f).comp γ₂ (zero_add (-1)) +
      (inl f).comp (Cochain.ofHom f₂) (add_zero (-1)))
    (h₂ : Cochain.ofHom (inr f ≫ f₁) = δ (-1) 0 γ₂ + Cochain.ofHom (inr f ≫ f₂))
    (p q : ℤ) (hpq : p + -1 = q) :
    (descHomotopy f f₁ f₂ γ₁ γ₂ h₁ h₂).hom p q = (descCochain f γ₁ γ₂ (by simp)).v p q hpq := by
  -- Mathlib defines `descHomotopy` through the inverse of `Cochain.equivHomotopy`, whose
  -- components are those of the cochain in degrees `p + -1 = q` and zero otherwise.
  simp only [descHomotopy, Cochain.equivHomotopy, Equiv.coe_fn_symm_mk, hpq, ↓reduceDIte]

end DescHomotopy

section HomotopySquares

open HomComplex

variable {K₁ L₁ K₂ L₂ K₃ L₃ : CochainComplex C ℤ}
  {φ₁ : K₁ ⟶ L₁} {φ₂ : K₂ ⟶ L₂} {φ₃ : K₃ ⟶ L₃}
  {a : K₁ ⟶ K₂} {b : L₁ ⟶ L₂}
  (H : Homotopy (φ₁ ≫ b) (a ≫ φ₂))

/-- A cone map from a specified square homotopy acts on the shifted source by the source map
and the chosen homotopy. -/
@[reassoc (attr := simp)]
lemma inl_v_mapOfHomotopy_f (p q : ℤ) (hpq : p + -1 = q) :
    (inl φ₁).v p q hpq ≫ (mapOfHomotopy H).f q =
      a.f p ≫ (inl φ₂).v p q hpq + H.hom p q ≫ (inr φ₂).f q := by
  simp [mapOfHomotopy, Cochain.equivHomotopy, Cochain.ofHomotopy]

/-- A cone map from a specified square homotopy acts on the target by the target map. -/
@[reassoc (attr := simp)]
lemma inr_f_mapOfHomotopy_f (p : ℤ) :
    (inr φ₁).f p ≫ (mapOfHomotopy H).f p = b.f p ≫ (inr φ₂).f p :=
  HomologicalComplex.congr_hom (triangleMapOfHomotopy_comm₂ H) p

/-- The first projection of a cone map does not depend on the square homotopy. -/
@[reassoc (attr := simp)]
lemma mapOfHomotopy_f_fst_v (p q : ℤ) (hpq : p + 1 = q) :
    (mapOfHomotopy H).f p ≫ (fst φ₂).val.v p q hpq =
      (fst φ₁).val.v p q hpq ≫ a.f q := by
  apply ext_from φ₁ q p hpq <;> simp

/-- The second projection retains the specified square homotopy. -/
@[reassoc (attr := simp)]
lemma mapOfHomotopy_f_snd_v (p q : ℤ) (hpq : p + 1 = q) :
    (mapOfHomotopy H).f p ≫ (snd φ₂).v p p (add_zero p) =
      (fst φ₁).val.v p q hpq ≫ H.hom q p +
        (snd φ₁).v p p (add_zero p) ≫ b.f p := by
  apply ext_from φ₁ q p hpq <;> simp

variable {a' : K₂ ⟶ K₃} {b' : L₂ ⟶ L₃}
  (H' : Homotopy (φ₂ ≫ b') (a' ≫ φ₃))

/-- Cone maps compose with the composed square homotopy, not with an independently chosen
homotopy for the outer square. -/
@[reassoc]
lemma mapOfHomotopy_comp :
    mapOfHomotopy (H.compSquare H') = mapOfHomotopy H ≫ mapOfHomotopy H' := by
  ext p
  apply ext_from φ₁ (p + 1) p rfl <;>
    simp [Preadditive.add_comp, Preadditive.comp_add, add_assoc, add_comm]

/-- A specified second homotopy between square homotopies gives a homotopy of their cone maps.
No independence from an arbitrary choice of square homotopy is asserted. -/
noncomputable def mapOfHomotopyHomotopy
    (H₂ : Homotopy (φ₁ ≫ b) (a ≫ φ₂)) (s : Cochain K₁ L₂ (-2))
    (hs : δ (-2) (-1) s = Cochain.ofHomotopy H - Cochain.ofHomotopy H₂) :
    Homotopy (mapOfHomotopy H) (mapOfHomotopy H₂) :=
  descHomotopy φ₁ _ _ (s.comp (Cochain.ofHom (inr φ₂)) (add_zero _)) 0
    (by
      rw [δ_comp_zero_cochain _ _ (-1) (by omega), δ_ofHom, Cochain.comp_zero,
        zero_add, hs, Cochain.sub_comp]
      simp only [mapOfHomotopy, inl_desc, Cochain.comp_zero, add_zero]
      ext p q hpq
      simp only [Cochain.add_v, Cochain.sub_v, Cochain.zero_cochain_comp_v,
        Cochain.ofHom_v, Cochain.comp_zero_cochain_v]
      simp [Cochain.equivHomotopy, Cochain.ofHomotopy]
      abel)
    (by simp [mapOfHomotopy])

/-- The second homotopy of cone maps factors through the first projection of the source
and the right inclusion of the target. -/
@[simp]
lemma mapOfHomotopyHomotopy_hom
    (H₂ : Homotopy (φ₁ ≫ b) (a ≫ φ₂)) (s : Cochain K₁ L₂ (-2))
    (hs : δ (-2) (-1) s = Cochain.ofHomotopy H - Cochain.ofHomotopy H₂)
    (p q : ℤ) (hpq : p + -1 = q) :
    (mapOfHomotopyHomotopy H H₂ s hs).hom p q =
      (fst φ₁ : Cochain _ _ 1).v p (p + 1) rfl ≫
        s.v (p + 1) q (by omega) ≫ (inr φ₂).f q := by
  rw [mapOfHomotopyHomotopy, descHomotopy_hom _ _ _ _ _ _ _ p q hpq]
  simp only [descCochain, Cochain.comp_zero, add_zero]
  rw [Cochain.comp_v _ _ _ p (p + 1) q rfl (by omega),
    Cochain.comp_zero_cochain_v, Cochain.ofHom_v]

end HomotopySquares

section Shift

open HomComplex

variable {K₁ L₁ K₂ L₂ : CochainComplex C ℤ} (φ₁ : K₁ ⟶ L₁) (φ₂ : K₂ ⟶ L₂)
  (a : K₁ ⟶ K₂) (b : L₁ ⟶ L₂) (comm : φ₁ ≫ b = a ≫ φ₂)

/-- The components of `mappingCone.map` on the left inclusion. -/
@[reassoc (attr := simp)]
lemma inl_v_map_f (p q : ℤ) (hpq : p + -1 = q) :
    (inl φ₁).v p q hpq ≫ (map φ₁ φ₂ a b comm).f q = a.f p ≫ (inl φ₂).v p q hpq := by
  simp [map]

@[reassoc (attr := simp)]
lemma inr_f_map_f (p : ℤ) : (inr φ₁).f p ≫ (map φ₁ φ₂ a b comm).f p = b.f p ≫ (inr φ₂).f p := by
  simp [map]

/-- The standard mapping-cone map agrees with the map of homotopy cofibers induced by
the same commutative square. -/
lemma mapArrowHom_eq_map :
    homotopyCofiber.mapArrowHom φ₁ φ₂
      (fun j ↦ ⟨j - 1, ComplexShape.up_mk _ _ (by omega)⟩)
      (Arrow.homMk a b comm.symm) = map φ₁ φ₂ a b comm := by
  ext n
  apply ext_from φ₁ (n + 1) n rfl
  · exact (homotopyCofiber.inlX_mapArrowHom_f φ₁ φ₂
      (fun j ↦ ⟨j - 1, ComplexShape.up_mk _ _ (by omega)⟩)
      (Arrow.homMk a b comm.symm) (n + 1) n rfl).trans
      (inl_v_map_f φ₁ φ₂ a b comm (n + 1) n (by omega)).symm
  · exact (homotopyCofiber.inrX_mapArrowHom_f φ₁ φ₂
      (fun j ↦ ⟨j - 1, ComplexShape.up_mk _ _ (by omega)⟩)
      (Arrow.homMk a b comm.symm) n).trans (inr_f_map_f φ₁ φ₂ a b comm n).symm

@[reassoc (attr := simp)]
lemma map_f_fst_v (p q : ℤ) (hpq : p + 1 = q) :
    (map φ₁ φ₂ a b comm).f p ≫ (fst φ₂).val.v p q hpq = (fst φ₁).val.v p q hpq ≫ a.f q := by
  apply ext_from φ₁ q p hpq <;> simp

@[reassoc (attr := simp)]
lemma map_f_snd_v (p : ℤ) :
    (map φ₁ φ₂ a b comm).f p ≫ (snd φ₂).v p p (add_zero p) =
      (snd φ₁).v p p (add_zero p) ≫ b.f p := by
  apply ext_from φ₁ (p + 1) p rfl <;> simp

/-- The isomorphism of mapping cones induced by an isomorphism of arrows. -/
@[expose, simps]
noncomputable def mapIso {φ₁ : K₁ ⟶ L₁} {φ₂ : K₂ ⟶ L₂} (e₁ : K₁ ≅ K₂) (e₂ : L₁ ≅ L₂)
    (comm : φ₁ ≫ e₂.hom = e₁.hom ≫ φ₂) :
    mappingCone φ₁ ≅ mappingCone φ₂ where
  hom := map φ₁ φ₂ e₁.hom e₂.hom comm
  inv := map φ₂ φ₁ e₁.inv e₂.inv (by simp [Iso.comp_inv_eq, comm])
  hom_inv_id := by rw [← map_comp]; simp [map_id]
  inv_hom_id := by rw [← map_comp]; simp [map_id]

section MapHomotopy

/-- **Homotopic squares induce homotopic maps of mapping cones.** Homotopies `ha` from `a` to `a'`
and `hb` from `b` to `b'` which commute with `φ₁` and `φ₂`, in the sense that
`φ₁ ≫ hb = ha ≫ φ₂` in every pair of degrees, induce a homotopy from the map of mapping cones of
the square `(a, b)` to that of the square `(a', b')`. On the shifted source it is `-ha` followed
by the left inclusion, and on the target it is `hb` followed by the right inclusion
(`inl_v_mapHomotopy_hom`, `inr_f_mapHomotopy_hom`). -/
noncomputable def mapHomotopy {a' : K₁ ⟶ K₂} {b' : L₁ ⟶ L₂} (comm' : φ₁ ≫ b' = a' ≫ φ₂)
    (ha : Homotopy a a') (hb : Homotopy b b')
    (h : ∀ p q, φ₁.f p ≫ hb.hom p q = ha.hom p q ≫ φ₂.f q) :
    Homotopy (map φ₁ φ₂ a b comm) (map φ₁ φ₂ a' b' comm') :=
  descHomotopy φ₁ _ _ (-(Cochain.ofHomotopy ha).comp (inl φ₂) (by lia))
    ((Cochain.ofHomotopy hb).comp (Cochain.ofHom (inr φ₂)) (add_zero _))
    (by
      have hc : (Cochain.ofHom φ₁).comp (Cochain.ofHomotopy hb) (zero_add _) =
          (Cochain.ofHomotopy ha).comp (Cochain.ofHom φ₂) (add_zero _) := by
        ext p q hpq
        simp [Cochain.ofHomotopy, h]
      rw [δ_neg, δ_comp _ _ _ 0 0 (-1) (by lia) (by lia) (by lia), δ_inl, δ_ofHomotopy,
        ← Cochain.comp_assoc_of_first_is_zero_cochain, hc]
      simp only [map, inl_desc, Int.reduceNeg, Int.negOnePow_neg, Int.negOnePow_one,
        Units.neg_smul, one_smul, Cochain.sub_comp, neg_add_rev, neg_neg, Cochain.ofHom_comp]
      rw [Cochain.comp_assoc _ _ _ (add_zero _) (add_zero _) (by lia)]
      abel)
    (by
      rw [δ_comp_zero_cochain _ _ _ (by lia), δ_ofHom, Cochain.comp_zero, zero_add,
        δ_ofHomotopy, Cochain.sub_comp]
      simp [map])

variable {a' : K₁ ⟶ K₂} {b' : L₁ ⟶ L₂} (comm' : φ₁ ≫ b' = a' ≫ φ₂)
  (ha : Homotopy a a') (hb : Homotopy b b')
  (h : ∀ p q, φ₁.f p ≫ hb.hom p q = ha.hom p q ≫ φ₂.f q)

/-- On the shifted source, the homotopy of maps of mapping cones is `-ha` followed by the left
inclusion. -/
@[reassoc (attr := simp)]
lemma inl_v_mapHomotopy_hom (p q r : ℤ) (hpq : p + -1 = q) (hqr : q + -1 = r) :
    (inl φ₁).v p q hpq ≫ (mapHomotopy φ₁ φ₂ a b comm comm' ha hb h).hom q r =
      -(ha.hom p q ≫ (inl φ₂).v q r hqr) := by
  rw [mapHomotopy, descHomotopy_hom _ _ _ _ _ _ _ q r hqr, inl_v_descCochain_v]
  simp [Cochain.comp_v _ _ _ p q r hpq hqr, Cochain.ofHomotopy]

/-- On the target, the homotopy of maps of mapping cones is `hb` followed by the right
inclusion. -/
@[reassoc (attr := simp)]
lemma inr_f_mapHomotopy_hom (p q : ℤ) :
    (inr φ₁).f p ≫ (mapHomotopy φ₁ φ₂ a b comm comm' ha hb h).hom p q =
      hb.hom p q ≫ (inr φ₂).f q := by
  by_cases hpq : p + -1 = q
  · rw [mapHomotopy, descHomotopy_hom _ _ _ _ _ _ _ p q hpq, inr_f_descCochain_v]
    simp [Cochain.ofHomotopy]
  · rw [Homotopy.zero _ p q (by simp; lia), hb.zero p q (by simp; lia), comp_zero, zero_comp]

end MapHomotopy

/-- The first component of `mappingCone.shiftIso` carries the sign `(-1)^n`. -/
@[reassoc (attr := simp)]
lemma shiftIso_hom_f_fst_v (n p q : ℤ) (hpq : p + 1 = q) :
    (shiftIso f n).hom.f p ≫ (fst (f⟦n⟧')).val.v p q hpq =
      n.negOnePow • (fst f).val.v (p + n) (q + n) (by lia) := by
  simp [shiftIso, Cochain.shift_v']

@[reassoc (attr := simp)]
lemma shiftIso_hom_f_snd_v (n p : ℤ) :
    (shiftIso f n).hom.f p ≫ (snd (f⟦n⟧')).v p p (add_zero p) =
      (snd f).v (p + n) (p + n) (add_zero _) := by
  simp [shiftIso, Cochain.shift_v']

/-- The inverse of `mappingCone.shiftIso` also carries the sign `(-1)^n` on the first component. -/
@[reassoc (attr := simp)]
lemma shiftIso_inv_f_fst_v (n p q : ℤ) (hpq : p + 1 = q) :
    (shiftIso f n).inv.f p ≫ (fst f).val.v (p + n) (q + n) (by lia) =
      n.negOnePow • (fst (f⟦n⟧')).val.v p q hpq := by
  rw [← cancel_epi ((shiftIso f n).hom.f p)]
  simp [← HomologicalComplex.comp_f_assoc, smul_smul]

/-- The shift of the right inclusion of a mapping cone, followed by `shiftIso`, is the right
inclusion of the mapping cone of the shifted map. -/
@[reassoc (attr := simp)]
lemma shiftFunctor_map_inr_comp_shiftIso_hom (n : ℤ) :
    (inr f)⟦n⟧' ≫ (shiftIso f n).hom = inr (f⟦n⟧') := by
  ext p
  rw [ext_to_iff _ p (p + 1) rfl]
  constructor <;> simp

/-- `shiftIso` is natural in commutative squares. -/
@[reassoc]
lemma shiftIso_hom_naturality (n : ℤ) :
    (map φ₁ φ₂ a b comm)⟦n⟧' ≫ (shiftIso φ₂ n).hom =
      (shiftIso φ₁ n).hom ≫ map (φ₁⟦n⟧') (φ₂⟦n⟧') (a⟦n⟧') (b⟦n⟧')
        (by simp only [← Functor.map_comp, comm]) := by
  ext p
  rw [ext_to_iff _ p (p + 1) rfl]
  constructor <;> simp

/-- `shiftIso` for the shift by `0` is induced by `shiftFunctorZero`. -/
@[reassoc]
lemma shiftFunctorZero_inv_app_shiftIso_hom :
    (shiftFunctorZero _ ℤ).inv.app (mappingCone f) ≫ (shiftIso f 0).hom =
      map f (f⟦0⟧') ((shiftFunctorZero _ ℤ).inv.app K) ((shiftFunctorZero _ ℤ).inv.app L)
        ((shiftFunctorZero _ ℤ).inv.naturality f) := by
  ext p
  rw [ext_to_iff _ p (p + 1) rfl]
  constructor <;> apply ext_from f (p + 1) p rfl <;>
    simp [shiftFunctorZero_inv_app_f, Cochain.XIsoOfEq_hom_comp_v, inl_v_snd_v', inr_f_snd_v',
      inl_v_fst_v']

/-- `shiftIso` for the shift by `a + b` is obtained from those for `a` and `b`, through
`shiftFunctorAdd`. -/
@[reassoc]
lemma shiftFunctorAdd_inv_app_shiftIso_hom (a b : ℤ) :
    (shiftFunctorAdd _ a b).inv.app (mappingCone f) ≫ (shiftIso f (a + b)).hom =
      (shiftIso f a).hom⟦b⟧' ≫ (shiftIso (f⟦a⟧') b).hom ≫
        map (f⟦a⟧'⟦b⟧') (f⟦a + b⟧') ((shiftFunctorAdd _ a b).inv.app K)
          ((shiftFunctorAdd _ a b).inv.app L) ((shiftFunctorAdd _ a b).inv.naturality f) := by
  ext p
  rw [ext_to_iff _ p (p + 1) rfl]
  constructor <;> apply ext_from f (p + b + a + 1) (p + b + a) rfl <;>
    simp [shiftFunctorAdd_inv_app_f, Cochain.XIsoOfEq_hom_comp_v, inl_v_snd_v', inr_f_snd_v',
      inl_v_fst_v', inl_v_fst_v'_assoc, Int.negOnePow_add, smul_smul, mul_comm]

end Shift

/-- Two composites of maps of mapping cones agree when the composites of the vertical maps of the
underlying commutative squares do. -/
lemma map_comp_map_eq_map_comp_map {K₁ L₁ K₂ L₂ K₂' L₂' K₃ L₃ : CochainComplex C ℤ}
    {φ₁ : K₁ ⟶ L₁} {φ₂ : K₂ ⟶ L₂} {φ₂' : K₂' ⟶ L₂'} {φ₃ : K₃ ⟶ L₃} {a : K₁ ⟶ K₂} {b : L₁ ⟶ L₂}
    {a' : K₂ ⟶ K₃} {b' : L₂ ⟶ L₃} {c : K₁ ⟶ K₂'} {d : L₁ ⟶ L₂'} {c' : K₂' ⟶ K₃}
    {d' : L₂' ⟶ L₃} (hab : φ₁ ≫ b = a ≫ φ₂) (hab' : φ₂ ≫ b' = a' ≫ φ₃)
    (hcd : φ₁ ≫ d = c ≫ φ₂') (hcd' : φ₂' ≫ d' = c' ≫ φ₃) (hac : a ≫ a' = c ≫ c')
    (hbd : b ≫ b' = d ≫ d') :
    map φ₁ φ₂ a b hab ≫ map φ₂ φ₃ a' b' hab' = map φ₁ φ₂' c d hcd ≫ map φ₂' φ₃ c' d' hcd' := by
  rw [← map_comp, ← map_comp]
  congr 1

section Transpose

open HomComplex

variable {X₁ X₂ Y₁ Y₂ : CochainComplex C ℤ} (a : X₁ ⟶ X₂) (b : Y₁ ⟶ Y₂) (u : X₁ ⟶ Y₁)
  (v : X₂ ⟶ Y₂) (comm : a ≫ v = u ≫ b)

/-- For a commutative square `a ≫ v = u ≫ b` of cochain complexes, the comparison morphism
between the mapping cones of the maps `cone a ⟶ cone b` and `cone u ⟶ cone v` induced by the
square. In degree `n` both mapping cones are `X₁ⁿ⁺² ⊕ X₂ⁿ⁺¹ ⊕ Y₁ⁿ⁺¹ ⊕ Y₂ⁿ`, and the comparison
is the identity on these summands except for the sign `-1` on `X₁ⁿ⁺²`. It is an isomorphism,
`mappingCone.transposeIso`, whose inverse is the comparison for the transposed square. -/
noncomputable def transposeHom :
    mappingCone (map a b u v comm) ⟶ mappingCone (map u v a b comm.symm) :=
  lift _ (descCocycle _ (-(fst a).val.comp (inl u) (add_neg_cancel 1))
      (Cocycle.mk ((fst b).val.comp (Cochain.ofHom (inr u)) (add_zero 1)) 2 (by lia) (by
        simp [δ_comp_zero_cochain])) (zero_add 1) (by
        rw [δ_neg, δ_comp (fst a).val (inl u) _ 2 0 1 (by lia) rfl (by lia)]
        ext p q hpq
        simp))
    (descCochain _ ((snd a).comp (inl v) (zero_add _))
      ((snd b).comp (Cochain.ofHom (inr v)) (zero_add 0)) (neg_add_cancel 1)) (by
      ext p _ rfl
      simp [ext_from_iff _ (p + 1) p rfl, ext_from_iff _ (p + 2) (p + 1) (by lia),
        inl_v_d_assoc _ (p + 1) p (p + 2) (by lia) (by lia),
        inl_v_d _ (p + 1) p (p + 2) (by lia) (by lia),
        inl_v_d_assoc _ (p + 2) (p + 1) (p + 3) (by lia) (by lia),
        Cochain.comp_v _ _ (add_neg_cancel 1) (p + 1) (p + 2) (p + 1) (by lia) (by lia)])

/-- The comparison for the transposed square is inverse to `mappingCone.transposeHom`. -/
@[reassoc (attr := simp)]
lemma transposeHom_comp_transposeHom :
    transposeHom a b u v comm ≫ transposeHom u v a b comm.symm = 𝟙 _ := by
  ext n
  simp [transposeHom, lift_f _ _ _ _ n (n + 1) rfl, ext_from_iff _ (n + 1) n rfl,
    Cochain.comp_v _ _ (add_neg_cancel 1) (n + 1) (n + 2) (n + 1) (by lia) (by lia),
    ext_from_iff _ (n + 2) (n + 1) (by lia)]

/-- The mapping cone of the map `cone a ⟶ cone b` of mapping cones induced by a commutative
square `a ≫ v = u ≫ b` is isomorphic to the mapping cone of the map `cone u ⟶ cone v`. -/
noncomputable def transposeIso :
    mappingCone (map a b u v comm) ≅ mappingCone (map u v a b comm.symm) where
  hom := transposeHom a b u v comm
  inv := transposeHom u v a b comm.symm
  hom_inv_id := transposeHom_comp_transposeHom a b u v comm
  inv_hom_id := transposeHom_comp_transposeHom u v a b comm.symm

@[simp]
lemma transposeIso_hom : (transposeIso a b u v comm).hom = transposeHom a b u v comm :=
  (rfl)

@[simp]
lemma transposeIso_inv : (transposeIso a b u v comm).inv = transposeHom u v a b comm.symm :=
  (rfl)

/-- Under `mappingCone.transposeHom`, the map `cone v ⟶ cone (cone a ⟶ cone b)` induced by the
right inclusions becomes the right inclusion of `cone v` in the mapping cone of
`cone u ⟶ cone v`. -/
@[reassoc (attr := simp)]
lemma map_inr_inr_comp_transposeHom :
    map v (map a b u v comm) (inr a) (inr b) (by ext; simp) ≫
        transposeHom a b u v comm =
      inr (map u v a b comm.symm) := by
  ext n
  simp [transposeHom, ext_from_iff _ (n + 1) n rfl, ext_to_iff _ n (n + 1) rfl,
    Cochain.comp_v _ _ (add_neg_cancel 1) (n + 1) (n + 2) (n + 1) (by lia) (by lia)]

/-- Under `mappingCone.transposeHom`, the map `cone (cone a ⟶ cone b) ⟶ cone (u⟦1⟧')` induced
by the third morphisms of the mapping cone triangles of `a` and `b`, followed by
`mappingCone.shiftIso`, becomes the third morphism of the mapping cone triangle of
`cone u ⟶ cone v`. -/
@[reassoc]
lemma map_triangle_mor₃_comp_shiftIso_inv :
    map (map a b u v comm) (u⟦(1 : ℤ)⟧') (triangle a).mor₃ (triangle b).mor₃
        (by ext n; simp [ext_from_iff _ (n + 1) n rfl]) ≫ (shiftIso u 1).inv =
      transposeHom a b u v comm ≫ (triangle (map u v a b comm.symm)).mor₃ := by
  ext n
  simp [transposeHom, lift_f _ _ _ _ n (n + 1) rfl, ext_from_iff _ (n + 1) n rfl,
    ext_to_iff _ (n + 1) (n + 2) (by lia), shiftIso, Cochain.shift_v',
    ext_from_iff _ (n + 2) (n + 1) (by lia),
    inl_v_fst_v' u (n + 1 + 1) (n + 1) (n + 2) (by lia) (by lia),
    Cochain.comp_v _ _ (add_neg_cancel 1) (n + 1) (n + 2) (n + 1) (by lia) (by lia)]

variable {X₁' X₂' Y₁' Y₂' : CochainComplex C ℤ} (a' : X₁' ⟶ X₂') (b' : Y₁' ⟶ Y₂')
  (u' : X₁' ⟶ Y₁') (v' : X₂' ⟶ Y₂') (comm' : a' ≫ v' = u' ≫ b')
  (x₁ : X₁ ⟶ X₁') (x₂ : X₂ ⟶ X₂') (y₁ : Y₁ ⟶ Y₁') (y₂ : Y₂ ⟶ Y₂')
  (ha : a ≫ x₂ = x₁ ≫ a') (hb : b ≫ y₂ = y₁ ≫ b') (hu : u ≫ y₁ = x₁ ≫ u')
  (hv : v ≫ y₂ = x₂ ≫ v')

/-- `mappingCone.transposeHom` is natural in maps of commutative squares: maps of the four
corners compatible with all four sides induce the same map before and after transposition. -/
@[reassoc]
lemma map_map_comp_transposeHom :
    map (map a b u v comm) (map a' b' u' v' comm') (map a a' x₁ x₂ ha) (map b b' y₁ y₂ hb)
        (map_comp_map_eq_map_comp_map comm hb ha comm' hu hv) ≫ transposeHom a' b' u' v' comm' =
      transposeHom a b u v comm ≫
        map (map u v a b comm.symm) (map u' v' a' b' comm'.symm) (map u u' x₁ y₁ hu)
          (map v v' x₂ y₂ hv)
          (map_comp_map_eq_map_comp_map comm.symm hv hu comm'.symm ha hb) := by
  ext n
  simp [transposeHom, lift_f _ _ _ _ n (n + 1) rfl, ext_from_iff _ (n + 1) n rfl,
    Cochain.comp_v _ _ (add_neg_cancel 1) (n + 1) (n + 2) (n + 1) (by lia) (by lia)]

end Transpose

section Map

/-! ### Components of the map of mapping cones induced by a commutative square -/

variable {K₁ L₁ K₂ L₂ : CochainComplex C ℤ} (φ₁ : K₁ ⟶ L₁) (φ₂ : K₂ ⟶ L₂) (a : K₁ ⟶ K₂)
  (b : L₁ ⟶ L₂) (comm : φ₁ ≫ b = a ≫ φ₂)

/-- The map of mapping cones induced by a commutative square is an isomorphism in degree `p` when
the vertical maps are isomorphisms in degrees `p + 1` (on the sources) and `p` (on the
targets). -/
lemma isIso_map_f (p q : ℤ) (hpq : p + 1 = q) [IsIso (a.f q)] [IsIso (b.f p)] :
    IsIso ((map φ₁ φ₂ a b comm).f p) := by
  refine ⟨(fst φ₂).val.v p q hpq ≫ inv (a.f q) ≫ (inl φ₁).v q p (by lia) +
      (snd φ₂).v p p (add_zero p) ≫ inv (b.f p) ≫ (inr φ₁).f p, ?_, ?_⟩
  · apply ext_from φ₁ q p (by lia) <;> simp
  · simp only [Preadditive.add_comp, Category.assoc, inl_v_map_f, inr_f_map_f,
      IsIso.inv_hom_id_assoc]
    exact id_X φ₂ p q hpq

/-- The map of mapping cones is additive in the commutative square: the difference of two
squares between the same horizontal maps induces the difference of their maps. -/
protected lemma map_sub (a' : K₁ ⟶ K₂) (b' : L₁ ⟶ L₂) (comm' : φ₁ ≫ b' = a' ≫ φ₂) :
    map φ₁ φ₂ (a - a') (b - b') (by rw [Preadditive.comp_sub, Preadditive.sub_comp, comm, comm'])
      = map φ₁ φ₂ a b comm - map φ₁ φ₂ a' b' comm' := by
  ext n
  apply ext_from φ₁ (n + 1) n rfl <;> simp [Preadditive.comp_sub]

/-- The map of mapping cones commutes with integer multiples of the commutative square. -/
protected lemma map_zsmul (m : ℤ) :
    map φ₁ φ₂ (m • a) (m • b) (by rw [Preadditive.comp_zsmul, Preadditive.zsmul_comp, comm])
      = m • map φ₁ φ₂ a b comm := by
  ext n
  apply ext_from φ₁ (n + 1) n rfl <;> simp

/-- The map of mapping cones induced by a commutative square commutes with the identifications,
induced by identity maps, of the mapping cones of equal horizontal maps. -/
@[reassoc]
lemma map_comp_map_id_id (ψ₁ : K₁ ⟶ L₁) (ψ₂ : K₂ ⟶ L₂) (comm' : ψ₁ ≫ b = a ≫ ψ₂)
    (e₁ : φ₁ ≫ 𝟙 L₁ = 𝟙 K₁ ≫ ψ₁) (e₂ : φ₂ ≫ 𝟙 L₂ = 𝟙 K₂ ≫ ψ₂) :
    map φ₁ φ₂ a b comm ≫ map φ₂ ψ₂ (𝟙 K₂) (𝟙 L₂) e₂ =
      map φ₁ ψ₁ (𝟙 K₁) (𝟙 L₁) e₁ ≫ map ψ₁ ψ₂ a b comm' :=
  map_comp_map_eq_map_comp_map comm e₂ e₁ comm' (by simp) (by simp)

/-- The map of mapping cones induced by a commutative square is compatible with the inclusions of
the targets. -/
@[reassoc]
lemma inr_comp_map : inr φ₁ ≫ map φ₁ φ₂ a b comm = b ≫ inr φ₂ :=
  (triangleMap φ₁ φ₂ a b comm).comm₂

/-- The map of mapping cones induced by a commutative square is compatible with the third morphisms
of the mapping cone triangles. -/
@[reassoc]
lemma map_comp_triangle_mor₃ :
    map φ₁ φ₂ a b comm ≫ (triangle φ₂).mor₃ = (triangle φ₁).mor₃ ≫ a⟦(1 : ℤ)⟧' :=
  (triangleMap φ₁ φ₂ a b comm).comm₃.symm

end Map

section MapHomologicalComplex

variable {D : Type*} [Category* D] [Preadditive D] [HasBinaryBiproducts D] {F G : C ⥤ D}
  [F.Additive] [G.Additive] (α : F ⟶ G)

/-- The identification `mappingCone.mapHomologicalComplexIso` of the image of a mapping cone by
an additive functor with the mapping cone of the image is natural in the additive functor. -/
@[reassoc]
lemma mapHomologicalComplexIso_hom_naturality :
    (NatTrans.mapHomologicalComplex α _).app (mappingCone f) ≫
        (mapHomologicalComplexIso f G).hom =
      (mapHomologicalComplexIso f F).hom ≫
        map _ _ ((NatTrans.mapHomologicalComplex α _).app K)
          ((NatTrans.mapHomologicalComplex α _).app L)
          ((NatTrans.mapHomologicalComplex α _).naturality f) := by
  ext n
  simp [mapHomologicalComplexIso, mapHomologicalComplexXIso_eq f _ n (n + 1) rfl]


/-- For a fixed additive functor, the canonical comparison of its image of a mapping cone
with the mapping cone of the image is natural in commutative squares. -/
@[reassoc]
lemma mapHomologicalComplexIso_hom_map {K' L' : CochainComplex C ℤ} (g : K' ⟶ L')
    (a : K ⟶ K') (b : L ⟶ L') (comm : f ≫ b = a ≫ g) :
    (F.mapHomologicalComplex (.up ℤ)).map (map f g a b comm) ≫
      (mapHomologicalComplexIso g F).hom =
    (mapHomologicalComplexIso f F).hom ≫
      map ((F.mapHomologicalComplex (.up ℤ)).map f)
        ((F.mapHomologicalComplex (.up ℤ)).map g)
        ((F.mapHomologicalComplex (.up ℤ)).map a)
        ((F.mapHomologicalComplex (.up ℤ)).map b)
        (by rw [← Functor.map_comp, comm, Functor.map_comp]) := by
  ext n
  simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f]
  rw [ext_to_iff _ n (n + 1) rfl]
  constructor <;>
    simp [mapHomologicalComplexIso, mapHomologicalComplexXIso_eq _ F n (n + 1) rfl,
      ← Functor.map_comp]

end MapHomologicalComplex

end CochainComplex.mappingCone

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- A morphism of cochain complexes in an abelian category is a quasi-isomorphism exactly when its
mapping cone is acyclic. -/
theorem quasiIso_iff_acyclic_mappingCone {K L : CochainComplex C ℤ} (φ : K ⟶ L) :
    QuasiIso φ ↔ (mappingCone φ).Acyclic := by
  rw [← HomologicalComplex.mem_quasiIso_iff, ← HomotopyCategory.quotient_map_mem_quasiIso_iff,
    HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic,
    ← HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_acyclic]
  exact ObjectProperty.trW_iff_of_distinguished _ _
    (HomotopyCategory.mappingCone_triangleh_distinguished φ)

end CochainComplex

namespace CategoryTheory.ObjectProperty

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
  (P Q : ObjectProperty (CochainComplex C ℤ))

/-- A property of cochain complexes is stable under mapping cones if it holds for the mapping cone
of every morphism between complexes satisfying it. -/
class IsStableUnderMappingCone : Prop where
  /-- The mapping cone of a morphism between complexes satisfying `P` satisfies `P`. -/
  prop_mappingCone {K L : CochainComplex C ℤ} (f : K ⟶ L) (hK : P K) (hL : P L) :
    P (CochainComplex.mappingCone f)

/-- The mapping cone of a morphism between complexes satisfying a property stable under mapping
cones satisfies it. -/
theorem prop_mappingCone [P.IsStableUnderMappingCone] {K L : CochainComplex C ℤ} (f : K ⟶ L)
    (hK : P K) (hL : P L) : P (CochainComplex.mappingCone f) :=
  IsStableUnderMappingCone.prop_mappingCone f hK hL

instance [P.IsStableUnderMappingCone] [Q.IsStableUnderMappingCone] :
    (P ⊓ Q).IsStableUnderMappingCone where
  prop_mappingCone f hK hL :=
    ⟨P.prop_mappingCone f hK.1 hL.1, Q.prop_mappingCone f hK.2 hL.2⟩

end CategoryTheory.ObjectProperty

namespace CategoryTheory.NatTrans

open CategoryTheory CochainComplex CochainComplex.mappingCone

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
  {D : Type*} [Category* D] {F G : D ⥤ CochainComplex C ℤ} (τ : F ⟶ G)

/-- The mapping cone of a natural transformation `τ : F ⟶ G` of functors with values in
cochain complexes, as the functor `X ↦ mappingCone (τ.app X)`. -/
@[expose, simps]
noncomputable def mappingConeFunctor : D ⥤ CochainComplex C ℤ where
  obj X := mappingCone (τ.app X)
  map f := map _ _ (F.map f) (G.map f) (τ.naturality f).symm
  map_id X := by
    rw [← map_id (τ.app X)]
    congr 1 <;> simp
  map_comp f g := by
    rw [← map_comp]
    congr 1 <;> simp

section Map

variable {F' G' F'' G'' : D ⥤ CochainComplex C ℤ} {τ} {τ' : F' ⟶ G'} {τ'' : F'' ⟶ G''}

/-- The map of mapping cone functors induced by a commutative square `τ ≫ b = a ≫ τ'` of natural
transformations: objectwise, the map of mapping cones `CochainComplex.mappingCone.map`. -/
@[expose, simps]
noncomputable def mappingConeFunctorMap (a : F ⟶ F') (b : G ⟶ G') (comm : τ ≫ b = a ≫ τ') :
    mappingConeFunctor τ ⟶ mappingConeFunctor τ' where
  app X := map _ _ (a.app X) (b.app X) (congr_app comm X)
  naturality X Y f := map_comp_map_eq_map_comp_map (τ.naturality f).symm (congr_app comm Y)
    (congr_app comm X) (τ'.naturality f).symm (a.naturality f) (b.naturality f)

/-- The identity square induces the identity of the mapping cone functor. -/
@[simp]
lemma mappingConeFunctorMap_id (comm : τ ≫ 𝟙 G = 𝟙 F ≫ τ) :
    mappingConeFunctorMap (𝟙 F) (𝟙 G) comm = 𝟙 (mappingConeFunctor τ) := by
  ext X : 2
  exact map_id (τ.app X)

/-- Maps of mapping cone functors compose. -/
@[reassoc (attr := simp)]
lemma mappingConeFunctorMap_comp (a : F ⟶ F') (b : G ⟶ G') (comm : τ ≫ b = a ≫ τ')
    (a' : F' ⟶ F'') (b' : G' ⟶ G'') (comm' : τ' ≫ b' = a' ≫ τ'') :
    mappingConeFunctorMap a b comm ≫ mappingConeFunctorMap a' b' comm' =
      mappingConeFunctorMap (a ≫ a') (b ≫ b')
        (by rw [← Category.assoc, comm, Category.assoc, comm', Category.assoc]) := by
  ext X : 2
  exact (map_comp _ _ _ _ _ (congr_app comm X) _ _ (congr_app comm' X)).symm

/-- The isomorphism of mapping cone functors induced by a commutative square
`τ ≫ e₂.hom = e₁.hom ≫ τ'` of natural transformations whose vertical maps are isomorphisms. -/
@[expose, simps]
noncomputable def mappingConeFunctorMapIso (e₁ : F ≅ F') (e₂ : G ≅ G')
    (comm : τ ≫ e₂.hom = e₁.hom ≫ τ') : mappingConeFunctor τ ≅ mappingConeFunctor τ' where
  hom := mappingConeFunctorMap e₁.hom e₂.hom comm
  inv := mappingConeFunctorMap e₁.inv e₂.inv
    (by rw [Iso.comp_inv_eq, Category.assoc, comm, Iso.inv_hom_id_assoc])
  hom_inv_id := by simp
  inv_hom_id := by simp

end Map

/-- Taking the mapping cone of a natural transformation commutes with applying an
additive functor termwise to the complexes. -/
noncomputable def mappingConeFunctorCompMapHomologicalComplexIso
    {E : Type*} [Category* E] [Preadditive E] [HasBinaryBiproducts E]
    (H : C ⥤ E) [H.Additive] :
    τ.mappingConeFunctor ⋙ H.mapHomologicalComplex (.up ℤ) ≅
      (Functor.whiskerRight τ (H.mapHomologicalComplex (.up ℤ))).mappingConeFunctor :=
  NatIso.ofComponents (fun X ↦ mapHomologicalComplexIso (τ.app X) H)
    (fun f ↦ mapHomologicalComplexIso_hom_map (τ.app _) (τ.app _) (F.map f) (G.map f)
      (τ.naturality f).symm)


/-- The comparison for a natural transformation is the canonical mapping cone comparison
at each object. -/
@[simp]
lemma mappingConeFunctorCompMapHomologicalComplexIso_hom_app
    {E : Type*} [Category* E] [Preadditive E] [HasBinaryBiproducts E]
    (H : C ⥤ E) [H.Additive] (X : D) :
    (τ.mappingConeFunctorCompMapHomologicalComplexIso H).hom.app X =
      (mapHomologicalComplexIso (τ.app X) H).hom := by
  rw [mappingConeFunctorCompMapHomologicalComplexIso]
  exact NatIso.ofComponents_hom_app _ _ _

/-- The inverse comparison at an object is the inverse canonical mapping cone comparison. -/
@[simp]
lemma mappingConeFunctorCompMapHomologicalComplexIso_inv_app
    {E : Type*} [Category* E] [Preadditive E] [HasBinaryBiproducts E]
    (H : C ⥤ E) [H.Additive] (X : D) :
    (τ.mappingConeFunctorCompMapHomologicalComplexIso H).inv.app X =
      (mapHomologicalComplexIso (τ.app X) H).inv := by
  rw [mappingConeFunctorCompMapHomologicalComplexIso]
  exact NatIso.ofComponents_inv_app _ _ _

variable [HasShift D ℤ] [F.CommShift ℤ] [G.CommShift ℤ] [NatTrans.CommShift τ ℤ]

/-- The isomorphism `mappingCone (τ.app (X⟦a⟧)) ≅ (mappingCone (τ.app X))⟦a⟧`: the map of
mapping cones induced by the commutation isomorphisms of `F` and `G`, followed by the inverse
of `CochainComplex.mappingCone.shiftIso`. -/
noncomputable def mappingConeFunctorShiftIso (a : ℤ) (X : D) :
    mappingCone (τ.app (X⟦a⟧)) ≅ (mappingCone (τ.app X))⟦a⟧ :=
  mapIso ((F.commShiftIso a).app X) ((G.commShiftIso a).app X)
    (NatTrans.shift_app_comm τ a X).symm ≪≫ (shiftIso (τ.app X) a).symm

lemma mappingConeFunctorShiftIso_hom (a : ℤ) (X : D) :
    (mappingConeFunctorShiftIso τ a X).hom =
      map _ _ ((F.commShiftIso a).hom.app X) ((G.commShiftIso a).hom.app X)
        (NatTrans.shift_app_comm τ a X).symm ≫ (shiftIso (τ.app X) a).inv :=
  (rfl)

/-- Followed by `shiftIso`, `NatTrans.mappingConeFunctorShiftIso` is the map of mapping cones
induced by the commutation isomorphisms of `F` and `G`. -/
@[reassoc (attr := simp)]
lemma mappingConeFunctorShiftIso_hom_comp_shiftIso_hom (a : ℤ) (X : D) :
    (mappingConeFunctorShiftIso τ a X).hom ≫ (shiftIso (τ.app X) a).hom =
      map _ _ ((F.commShiftIso a).hom.app X) ((G.commShiftIso a).hom.app X)
        (NatTrans.shift_app_comm τ a X).symm := by
  simp [mappingConeFunctorShiftIso]

/-- The isomorphisms `NatTrans.mappingConeFunctorShiftIso` are natural. -/
lemma mappingConeFunctorShiftIso_hom_naturality (a : ℤ) {X Y : D} (f : X ⟶ Y) :
    map _ _ (F.map (f⟦a⟧')) (G.map (f⟦a⟧')) (τ.naturality _).symm ≫
        (mappingConeFunctorShiftIso τ a Y).hom =
      (mappingConeFunctorShiftIso τ a X).hom ≫
        (map _ _ (F.map f) (G.map f) (τ.naturality f).symm)⟦a⟧' := by
  rw [← cancel_mono (shiftIso (τ.app Y) a).hom]
  simp only [Category.assoc, mappingConeFunctorShiftIso_hom_comp_shiftIso_hom,
    shiftIso_hom_naturality, mappingConeFunctorShiftIso_hom_comp_shiftIso_hom_assoc, ← map_comp]
  congr 1 <;> simp

private lemma mappingConeFunctorShiftIso_zero (X : D) :
    (mappingConeFunctorShiftIso τ 0 X).hom =
      map (τ.app (X⟦0⟧)) (τ.app X) (F.map ((shiftFunctorZero D ℤ).hom.app X))
        (G.map ((shiftFunctorZero D ℤ).hom.app X)) (τ.naturality _).symm ≫
          (shiftFunctorZero _ ℤ).inv.app (mappingCone (τ.app X)) := by
  rw [← cancel_mono (shiftIso (τ.app X) 0).hom]
  simp only [Category.assoc, mappingConeFunctorShiftIso_hom_comp_shiftIso_hom,
    shiftFunctorZero_inv_app_shiftIso_hom, ← map_comp]
  congr 1 <;> simp [Functor.commShiftIso_zero]

private lemma mappingConeFunctorShiftIso_add (a b : ℤ) (X : D) :
    (mappingConeFunctorShiftIso τ (a + b) X).hom =
      map (τ.app (X⟦a + b⟧)) (τ.app (X⟦a⟧⟦b⟧)) (F.map ((shiftFunctorAdd D a b).hom.app X))
        (G.map ((shiftFunctorAdd D a b).hom.app X)) (τ.naturality _).symm ≫
          (mappingConeFunctorShiftIso τ b (X⟦a⟧)).hom ≫
            (mappingConeFunctorShiftIso τ a X).hom⟦b⟧' ≫
              (shiftFunctorAdd _ a b).inv.app (mappingCone (τ.app X)) := by
  rw [← cancel_mono (shiftIso (τ.app X) (a + b)).hom]
  simp only [Category.assoc, mappingConeFunctorShiftIso_hom_comp_shiftIso_hom,
    shiftFunctorAdd_inv_app_shiftIso_hom, ← Functor.map_comp_assoc,
    shiftIso_hom_naturality_assoc, mappingConeFunctorShiftIso_hom_comp_shiftIso_hom_assoc,
    ← map_comp]
  congr 1 <;> simp [Functor.commShiftIso_add]

/-- The mapping cone of a natural transformation compatible with the shifts commutes with the
shifts, through `NatTrans.mappingConeFunctorShiftIso`. -/
noncomputable instance : (mappingConeFunctor τ).CommShift ℤ where
  commShiftIso a := NatIso.ofComponents (mappingConeFunctorShiftIso τ a)
    (fun f ↦ mappingConeFunctorShiftIso_hom_naturality τ a f)
  commShiftIso_zero := by
    refine Iso.ext (NatTrans.ext (funext fun X ↦ ?_))
    simp only [Functor.CommShift.isoZero_hom_app]
    exact mappingConeFunctorShiftIso_zero τ X
  commShiftIso_add a b := by
    refine Iso.ext (NatTrans.ext (funext fun X ↦ ?_))
    simp only [Functor.CommShift.isoAdd_hom_app]
    exact mappingConeFunctorShiftIso_add τ a b X

lemma mappingConeFunctor_commShiftIso_hom_app (a : ℤ) (X : D) :
    ((mappingConeFunctor τ).commShiftIso a).hom.app X = (mappingConeFunctorShiftIso τ a X).hom :=
  (rfl)

end CategoryTheory.NatTrans

namespace CategoryTheory.NatTrans

open CategoryTheory CochainComplex CochainComplex.mappingCone

section Precomp

variable {C₀ C₁ : Type*} [Category* C₀] [Category* C₁] [HasZeroMorphisms C₀]
  [HasZeroMorphisms C₁] {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
  {H : C₀ ⥤ C₁} {F G : C₁ ⥤ C} {F' G' : C₀ ⥤ C} [H.PreservesZeroMorphisms]
  [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] [F'.PreservesZeroMorphisms]
  [G'.PreservesZeroMorphisms] {τ : F ⟶ G} {τ' : F' ⟶ G'} (e₁ : H ⋙ F ≅ F') (e₂ : H ⋙ G ≅ G')
  (comm : Functor.whiskerLeft H τ ≫ e₂.hom = e₁.hom ≫ τ')

/-- Precomposing the mapping cone functor of `τ : F ⟶ G` on complexes with a functor `H` that
preserves zero morphisms gives the mapping cone functor of any `τ' : F' ⟶ G'` identified by
`e₁ : H ⋙ F ≅ F'` and `e₂ : H ⋙ G ≅ G'` with the whiskering of `τ` by `H`. -/
noncomputable def mapHomologicalComplexCompMappingConeFunctorIso :
    H.mapHomologicalComplex (.up ℤ) ⋙ mappingConeFunctor (τ.mapHomologicalComplex (.up ℤ)) ≅
      mappingConeFunctor (τ'.mapHomologicalComplex (.up ℤ)) :=
  mappingConeFunctorMapIso (τ := Functor.whiskerLeft (H.mapHomologicalComplex (.up ℤ))
      (τ.mapHomologicalComplex (.up ℤ)))
    (Functor.mapHomologicalComplexCompIso e₁ (.up ℤ))
    (Functor.mapHomologicalComplexCompIso e₂ (.up ℤ))
    (by
      ext K : 2
      exact mapHomologicalComplex_app_comp_mapHomologicalComplexCompIso_hom_app e₁ e₂ comm _ K)

/-- At a complex, `mapHomologicalComplexCompMappingConeFunctorIso` is the map of mapping cones
induced by the identifications of `H ⋙ F` and `H ⋙ G`. -/
@[simp]
lemma mapHomologicalComplexCompMappingConeFunctorIso_hom_app (K : CochainComplex C₀ ℤ) :
    (mapHomologicalComplexCompMappingConeFunctorIso e₁ e₂ comm).hom.app K =
      map _ _ ((Functor.mapHomologicalComplexCompIso e₁ (.up ℤ)).hom.app K)
        ((Functor.mapHomologicalComplexCompIso e₂ (.up ℤ)).hom.app K)
        (mapHomologicalComplex_app_comp_mapHomologicalComplexCompIso_hom_app e₁ e₂ comm _ K) := by
  simp only [mapHomologicalComplexCompMappingConeFunctorIso, mappingConeFunctorMapIso_hom,
    mappingConeFunctorMap_app, Functor.whiskerLeft_app]
  -- `simp` does not rewrite the components of the whiskered transformation inside the instance
  -- arguments of `CochainComplex.mappingCone.map`; they agree by unfolding `Functor.whiskerLeft`.
  rfl

/-- At a complex, the inverse of `mapHomologicalComplexCompMappingConeFunctorIso` is the map of
mapping cones induced by the inverse identifications of `H ⋙ F` and `H ⋙ G`. -/
@[simp]
lemma mapHomologicalComplexCompMappingConeFunctorIso_inv_app (K : CochainComplex C₀ ℤ) :
    (mapHomologicalComplexCompMappingConeFunctorIso e₁ e₂ comm).inv.app K =
      map _ _ ((Functor.mapHomologicalComplexCompIso e₁ (.up ℤ)).inv.app K)
        ((Functor.mapHomologicalComplexCompIso e₂ (.up ℤ)).inv.app K)
        (by
          rw [← cancel_epi ((Functor.mapHomologicalComplexCompIso e₁ (.up ℤ)).hom.app K),
            Iso.hom_inv_id_app_assoc,
            ← mapHomologicalComplex_app_comp_mapHomologicalComplexCompIso_hom_app_assoc
              e₁ e₂ comm, Iso.hom_inv_id_app]
          exact Category.comp_id _) := by
  simp only [mapHomologicalComplexCompMappingConeFunctorIso, mappingConeFunctorMapIso_inv,
    mappingConeFunctorMap_app, Functor.whiskerLeft_app]
  -- `simp` does not rewrite the components of the whiskered transformation inside the instance
  -- arguments of `CochainComplex.mappingCone.map`; they agree by unfolding `Functor.whiskerLeft`.
  rfl

end Precomp

variable {A : Type*} [Category* A] [Preadditive A] [HasBinaryBiproducts A]
  {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C] {F G : A ⥤ C}
  [F.Additive] [G.Additive] (α : F ⟶ G) {K L : CochainComplex A ℤ} (φ : K ⟶ L)

private lemma mappingConeFunctorMapTriangleIso_comm₂ :
    map _ _ ((F.mapHomologicalComplex _).map (inr φ)) ((G.mapHomologicalComplex _).map (inr φ))
        ((NatTrans.mapHomologicalComplex α _).naturality (inr φ)).symm ≫
      map _ _ (mapHomologicalComplexIso φ F).hom (mapHomologicalComplexIso φ G).hom
        (mapHomologicalComplexIso_hom_naturality φ α) ≫
      transposeHom _ _ _ _ ((NatTrans.mapHomologicalComplex α _).naturality φ) =
    inr (map _ _ ((F.mapHomologicalComplex _).map φ) ((G.mapHomologicalComplex _).map φ)
      ((NatTrans.mapHomologicalComplex α _).naturality φ).symm) := by
  rw [← Category.assoc, ← map_comp]
  simp only [map_inr, map_inr_inr_comp_transposeHom]

private lemma mappingConeFunctorMapTriangleIso_comm₃ :
    map _ _ ((F.mapHomologicalComplex _).map (triangle φ).mor₃)
        ((G.mapHomologicalComplex _).map (triangle φ).mor₃)
        ((NatTrans.mapHomologicalComplex α _).naturality _).symm ≫
      map _ _ (((F.mapHomologicalComplex _).commShiftIso (1 : ℤ)).hom.app K)
        (((G.mapHomologicalComplex _).commShiftIso (1 : ℤ)).hom.app K)
        (NatTrans.shift_app_comm (NatTrans.mapHomologicalComplex α _) 1 K).symm ≫
      (shiftIso ((NatTrans.mapHomologicalComplex α _).app K) 1).inv =
    (map _ _ (mapHomologicalComplexIso φ F).hom (mapHomologicalComplexIso φ G).hom
        (mapHomologicalComplexIso_hom_naturality φ α) ≫
      transposeHom _ _ _ _ ((NatTrans.mapHomologicalComplex α _).naturality φ)) ≫
      (triangle (map _ _ ((F.mapHomologicalComplex _).map φ) ((G.mapHomologicalComplex _).map φ)
        ((NatTrans.mapHomologicalComplex α _).naturality φ).symm)).mor₃ := by
  rw [Category.assoc, ← map_triangle_mor₃_comp_shiftIso_inv, ← Category.assoc,
    ← Category.assoc, ← map_comp, ← map_comp]
  simp only [map_δ]
  -- The two sides differ only by `(triangle φ).obj₃ = mappingCone φ`, which holds by definition.
  rfl

/-- For a natural transformation `α : F ⟶ G` of additive functors, the mapping cone functor
`K ↦ mappingCone (α.app K)` of the induced natural transformation of functors on cochain
complexes sends the mapping cone triangle of `φ` to the mapping cone triangle of its image,
compatibly with its commutation with the shifts. This extends Mathlib's
`CochainComplex.mappingCone.mapTriangleIso`, the case of a single additive functor. -/
noncomputable def mappingConeFunctorMapTriangleIso :
    (mappingConeFunctor (NatTrans.mapHomologicalComplex α (ComplexShape.up ℤ))).mapTriangle.obj
        (triangle φ) ≅
      triangle
        ((mappingConeFunctor (NatTrans.mapHomologicalComplex α (ComplexShape.up ℤ))).map φ) :=
  Pretriangulated.Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _)
    (mapIso (mapHomologicalComplexIso φ F) (mapHomologicalComplexIso φ G)
        (mapHomologicalComplexIso_hom_naturality φ α) ≪≫
      transposeIso _ _ _ _ ((NatTrans.mapHomologicalComplex α _).naturality φ))
    (by dsimp; exact (Category.comp_id _).trans (Category.id_comp _).symm)
    (by
      dsimp
      exact (mappingConeFunctorMapTriangleIso_comm₂ α φ).trans (Category.id_comp _).symm)
    (by dsimp; exact (Category.comp_id _).trans (mappingConeFunctorMapTriangleIso_comm₃ α φ))

@[simp]
lemma mappingConeFunctorMapTriangleIso_hom_hom₁ :
    (mappingConeFunctorMapTriangleIso α φ).hom.hom₁ = 𝟙 _ :=
  (rfl)

@[simp]
lemma mappingConeFunctorMapTriangleIso_hom_hom₂ :
    (mappingConeFunctorMapTriangleIso α φ).hom.hom₂ = 𝟙 _ :=
  (rfl)

@[simp]
lemma mappingConeFunctorMapTriangleIso_hom_hom₃ :
    (mappingConeFunctorMapTriangleIso α φ).hom.hom₃ =
      map _ _ (mapHomologicalComplexIso φ F).hom (mapHomologicalComplexIso φ G).hom
          (mapHomologicalComplexIso_hom_naturality φ α) ≫
        transposeHom _ _ _ _ ((NatTrans.mapHomologicalComplex α _).naturality φ) :=
  (rfl)

@[simp]
lemma mappingConeFunctorMapTriangleIso_inv_hom₁ :
    (mappingConeFunctorMapTriangleIso α φ).inv.hom₁ = 𝟙 _ :=
  (rfl)

@[simp]
lemma mappingConeFunctorMapTriangleIso_inv_hom₂ :
    (mappingConeFunctorMapTriangleIso α φ).inv.hom₂ = 𝟙 _ :=
  (rfl)

@[simp]
lemma mappingConeFunctorMapTriangleIso_inv_hom₃ :
    (mappingConeFunctorMapTriangleIso α φ).inv.hom₃ =
      transposeHom _ _ _ _ ((NatTrans.mapHomologicalComplex α _).naturality φ).symm ≫
        (mapIso (mapHomologicalComplexIso φ F) (mapHomologicalComplexIso φ G)
          (mapHomologicalComplexIso_hom_naturality φ α)).inv :=
  (rfl)

end CategoryTheory.NatTrans

namespace Homotopy

variable {C : Type u} [Category.{v} C] [Preadditive C] {K L : CochainComplex C ℤ}

/-- The shift by `n` of a homotopy between cochain maps has the components of the homotopy, with the
sign `(-1)^n`. -/
@[simp]
lemma shift_hom {φ₁ φ₂ : K ⟶ L} (h : Homotopy φ₁ φ₂) (n p q : ℤ) :
    (h.shift n).hom p q = n.negOnePow • h.hom (p + n) (q + n) :=
  (rfl)

end Homotopy

namespace HomotopyEquiv

variable {C : Type u} [Category.{v} C] [Preadditive C] {K L : CochainComplex C ℤ}

/-- The shift `K⟦n⟧ ≃ L⟦n⟧` of a homotopy equivalence `K ≃ L` of cochain complexes, with the
homotopies shifted by Mathlib's `Homotopy.shift`. -/
noncomputable def shift (e : HomotopyEquiv K L) (n : ℤ) : HomotopyEquiv (K⟦n⟧) (L⟦n⟧) where
  hom := e.hom⟦n⟧'
  inv := e.inv⟦n⟧'
  homotopyHomInvId := (Homotopy.ofEq (CategoryTheory.Functor.map_comp _ _ _).symm).trans
    ((e.homotopyHomInvId.shift n).trans (Homotopy.ofEq (CategoryTheory.Functor.map_id _ _)))
  homotopyInvHomId := (Homotopy.ofEq (CategoryTheory.Functor.map_comp _ _ _).symm).trans
    ((e.homotopyInvHomId.shift n).trans (Homotopy.ofEq (CategoryTheory.Functor.map_id _ _)))

/-- The map of the shift of a homotopy equivalence is the shifted map. -/
@[simp]
theorem shift_hom (e : HomotopyEquiv K L) (n : ℤ) : (e.shift n).hom = e.hom⟦n⟧' :=
  (rfl)

/-- The homotopy inverse of the shift of a homotopy equivalence is the shifted homotopy
inverse. -/
@[simp]
theorem shift_inv (e : HomotopyEquiv K L) (n : ℤ) : (e.shift n).inv = e.inv⟦n⟧' :=
  (rfl)

end HomotopyEquiv

namespace CategoryTheory.ShortComplex.Splitting

open CochainComplex HomComplex CochainComplex.mappingCone

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
  {S : ShortComplex (CochainComplex C ℤ)} (σ : S.Splitting)

/-- For a short complex of cochain complexes `S` split by chain maps, the mapping cone of the split
epimorphism `S.g` is homotopy equivalent to `S.X₁⟦1⟧`. This is dual to
`CategoryTheory.ShortComplex.Splitting.homotopyCofiberHomotopyEquiv`, which identifies the mapping
cone of `S.f` with `S.X₃`. The map from the cone is the third morphism of the mapping cone triangle
followed by the shifted retraction, and its homotopy inverse is `S.f` shifted into the first
summand of the cone. One composite is the identity, and the other is homotopic to the identity
through the homotopy which sends the `S.X₃`-summand of the cone to its `S.X₂`-summand by `-σ.s`. -/
noncomputable def mappingConeGHomotopyEquiv :
    _root_.HomotopyEquiv (mappingCone S.g) (S.X₁⟦(1 : ℤ)⟧) where
  hom := (mappingCone.triangle S.g).mor₃ ≫ σ.r⟦(1 : ℤ)⟧'
  inv := lift S.g ((Cocycle.ofHom S.f).leftShift 1 1 (zero_add 1)) 0
    (by simp [← Cochain.leftShift_comp_zero_cochain, ← Cochain.ofHom_comp])
  homotopyInvHomId := _root_.Homotopy.ofEq (by
    have hfr (k : ℤ) : S.f.f k ≫ σ.r.f k = 𝟙 _ := by
      rw [← HomologicalComplex.comp_f, σ.f_r, HomologicalComplex.id_f]
    ext n
    simp [lift_f _ _ _ _ _ (n + 1) rfl,
      (Cochain.ofHom S.f).leftShift_v 1 1 (zero_add 1) n (n + 1) rfl (n + 1) (by lia), hfr])
  homotopyHomInvId := (Cochain.equivHomotopy _ _).symm
    ⟨-(snd S.g).comp ((Cochain.ofHom σ.s).comp (inl S.g) (zero_add (-1))) (zero_add (-1)), by
      have hrf (k : ℤ) : σ.r.f k ≫ S.f.f k = 𝟙 _ - S.g.f k ≫ σ.s.f k := by
        rw [← HomologicalComplex.comp_f, σ.r_f, HomologicalComplex.sub_f_apply,
          HomologicalComplex.id_f, HomologicalComplex.comp_f]
      have hsg (k : ℤ) : σ.s.f k ≫ S.g.f k = 𝟙 _ := by
        rw [← HomologicalComplex.comp_f, σ.s_g, HomologicalComplex.id_f]
      ext n
      simp [ext_to_iff _ _ (n + 1) rfl, ext_from_iff _ (n + 1) _ rfl,
        (Cochain.ofHom S.f).leftShift_v 1 1 (zero_add 1) n (n + 1) rfl (n + 1) (by lia),
        Cochain.comp_v _ _ (add_neg_cancel 1) n (n + 1) n rfl (by lia),
        δ_zero_cochain_comp _ _ _ (neg_add_cancel 1), hrf, hsg]⟩

/-- The map from the mapping cone in `mappingConeGHomotopyEquiv` is the third morphism of the
mapping cone triangle followed by the shifted retraction. -/
@[simp]
theorem mappingConeGHomotopyEquiv_hom :
    (σ.mappingConeGHomotopyEquiv).hom = (mappingCone.triangle S.g).mor₃ ≫ σ.r⟦(1 : ℤ)⟧' :=
  (rfl)

/-- The homotopy inverse in `mappingConeGHomotopyEquiv` is `S.f` shifted into the first summand of
the mapping cone. -/
@[simp]
theorem mappingConeGHomotopyEquiv_inv :
    (σ.mappingConeGHomotopyEquiv).inv =
      lift S.g ((Cocycle.ofHom S.f).leftShift 1 1 (zero_add 1)) 0
        (by simp [← Cochain.leftShift_comp_zero_cochain, ← Cochain.ofHom_comp]) :=
  (rfl)

end CategoryTheory.ShortComplex.Splitting
