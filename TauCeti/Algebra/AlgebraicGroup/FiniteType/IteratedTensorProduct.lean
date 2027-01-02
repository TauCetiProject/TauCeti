/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.FiniteType.Product
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.IteratedTensorProduct
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# Finite tensor coproducts of finite-type commutative Hopf algebras

Finite generation is preserved by finite tensor products over any commutative ring.
The full subcategory therefore inherits the coproduct, coordinate inclusions, and point formulas
from `CommHopfAlgCat.iteratedTensorProduct`.

For a finite family of affine groups of finite type, `iteratedTensorProduct` is the coordinate Hopf
algebra of their product. A morphism from this algebra is uniquely determined by its restrictions
to the factors. Over every coefficient algebra, product points are tuples of factor points.
Restriction along `includeFactor` reads the corresponding coordinate in either direction of
`iteratedTensorProductPointsMulEquiv`. The empty family represents the trivial group. A property
that holds for the trivial group and passes to binary products passes to finite products
(`iteratedTensorProduct_induction`).
-/

public section

open CategoryTheory TensorProduct WithConv

namespace TauCeti.FiniteTypeCommHopfAlgCat

universe u v w v'

/-- A tensor coproduct of any finite family of finite-type factors is again of finite type. -/
theorem _root_.CommHopfAlgCat.finiteType_iteratedTensorProduct (R : Type u) [CommRing R]
    {ι : Type*} [Finite ι] (H : ι → _root_.CommHopfAlgCat.{max u w} R)
    (h : ∀ i, Algebra.FiniteType R (H i)) :
    Algebra.FiniteType R (_root_.CommHopfAlgCat.iteratedTensorProduct R H) := by
  refine _root_.CommHopfAlgCat.iteratedTensorProduct_induction R H
    (P := fun X => Algebra.FiniteType R X) ?_ ?_ h
  · intro X e
    exact (inferInstance : Algebra.FiniteType R R).equiv e.symm
  · intro X Y hX hY
    let _ := hX
    let _ := hY
    exact tensorProduct_finiteType X Y

/-- A finite product of affine groups of finite type is of finite type. -/
instance _root_.CommHopfAlgCat.instFiniteTypeIteratedTensorProduct (R : Type u) [CommRing R]
    {ι : Type*} [Finite ι] (H : ι → _root_.CommHopfAlgCat.{max u w} R)
    [h : ∀ i, Algebra.FiniteType R (H i)] :
    Algebra.FiniteType R (_root_.CommHopfAlgCat.iteratedTensorProduct R H) :=
  _root_.CommHopfAlgCat.finiteType_iteratedTensorProduct R H h

variable (R : Type u) [CommRing R] {ι : Type*} [Finite ι]

/-- The finite tensor product of coordinate Hopf algebras represents the product of their groups. -/
noncomputable def iteratedTensorProduct
    (H : ι → FiniteTypeCommHopfAlgCat.{u, max u w} R) :
    FiniteTypeCommHopfAlgCat.{u, max u w} R :=
  ⟨_root_.CommHopfAlgCat.iteratedTensorProduct R (fun i => (H i).obj),
    _root_.CommHopfAlgCat.finiteType_iteratedTensorProduct R _ (fun i => (H i).property)⟩

/-- Forgetting the finite-type witness recovers the coproduct of the underlying algebras. -/
theorem iteratedTensorProduct_obj (H : ι → FiniteTypeCommHopfAlgCat.{u, max u w} R) :
    (iteratedTensorProduct R H).obj =
      _root_.CommHopfAlgCat.iteratedTensorProduct R (fun i => (H i).obj) :=
  (rfl)

variable {R} in
/-- **Induction on a finite tensor product.** A property of affine groups of finite type that holds
for the trivial group and passes to binary products holds for a finite product if it holds for every
factor. -/
theorem iteratedTensorProduct_induction {H : ι → FiniteTypeCommHopfAlgCat.{u, max u w} R}
    {P : FiniteTypeCommHopfAlgCat.{u, max u w} R → Prop} (hzero : ∀ X, (X.obj ≃ₐ[R] R) → P X)
    (htensor : ∀ X Y, P X → P Y → P (X.tensorProduct Y)) (hH : ∀ i, P (H i)) :
    P (iteratedTensorProduct R H) := by
  obtain ⟨h, hP⟩ := _root_.CommHopfAlgCat.iteratedTensorProduct_induction R (fun i ↦ (H i).obj)
    (P := fun X ↦ ∃ h, P ⟨X, h⟩)
    (fun X e ↦ ⟨(finiteTypeCommHopfAlgProperty_iff X).2 (.equiv inferInstance e.symm),
      hzero ⟨X, _⟩ e⟩)
    (fun X Y ⟨hX, hPX⟩ ⟨hY, hPY⟩ ↦ ⟨_, htensor ⟨X, hX⟩ ⟨Y, hY⟩ hPX hPY⟩)
    fun i ↦ ⟨(H i).property, hH i⟩
  rwa [show iteratedTensorProduct R H = ⟨_, h⟩ from
    ObjectProperty.FullSubcategory.ext (iteratedTensorProduct_obj R H)]

/-- The coordinate inclusion of one factor into a finite tensor product. -/
noncomputable def includeFactor (H : ι → FiniteTypeCommHopfAlgCat.{u, max u w} R) :
    (i : ι) → H i ⟶ iteratedTensorProduct R H :=
  fun i => ObjectProperty.homMk (_root_.CommHopfAlgCat.includeFactor R (fun j => (H j).obj) i)

/-- Forgetting the finite-type condition gives the underlying factor inclusion,
transported to the underlying algebra of the finite-type product. -/
theorem toBialgHom_includeFactor
    (H : ι → FiniteTypeCommHopfAlgCat.{u, max u w} R) (i : ι) :
    toBialgHom (includeFactor R H i) =
      (_root_.CommHopfAlgCat.includeFactor R (fun j => (H j).obj) i ≫
        eqToHom (iteratedTensorProduct_obj R H).symm).hom :=
  (rfl)

/-- The map out of a finite tensor product determined by the maps on its factors. -/
noncomputable def iteratedTensorProductDesc (H : ι → FiniteTypeCommHopfAlgCat.{u, max u w} R)
    {L : FiniteTypeCommHopfAlgCat.{u, max u w} R} (f : ∀ i, H i ⟶ L) :
    iteratedTensorProduct R H ⟶ L :=
  ObjectProperty.homMk (_root_.CommHopfAlgCat.iteratedTensorProductDesc R
    (fun i => (H i).obj) (fun i => (f i).hom))

/-- Restricting the induced morphism to a factor recovers the prescribed morphism. -/
@[reassoc (attr := simp)] theorem includeFactor_iteratedTensorProductDesc
    (H : ι → FiniteTypeCommHopfAlgCat.{u, max u w} R)
    {L : FiniteTypeCommHopfAlgCat.{u, max u w} R} (f : ∀ i, H i ⟶ L) (i : ι) :
    includeFactor R H i ≫ iteratedTensorProductDesc R H f = f i := by
  apply ObjectProperty.hom_ext
  exact _root_.CommHopfAlgCat.includeFactor_iteratedTensorProductDesc R
    (fun j => (H j).obj) (fun j => (f j).hom) i

/-- Two maps out of a finite tensor product agree if they agree on every factor. -/
@[ext] theorem iteratedTensorProduct_hom_ext (H : ι → FiniteTypeCommHopfAlgCat.{u, max u w} R)
    {L : FiniteTypeCommHopfAlgCat.{u, max u w} R} {f g : iteratedTensorProduct R H ⟶ L}
    (h : ∀ i, includeFactor R H i ≫ f = includeFactor R H i ≫ g) : f = g := by
  apply ObjectProperty.hom_ext
  exact _root_.CommHopfAlgCat.iteratedTensorProduct_hom_ext R (fun i => (H i).obj)
    (fun i => congrArg InducedCategory.Hom.hom (h i))

/-- For any finite family, the maps from its factors form a coproduct cocone.
For an empty family this exhibits the group algebra of `PUnit` as an initial object. -/
noncomputable def iteratedTensorProductIsColimit
    (H : ι → FiniteTypeCommHopfAlgCat.{u, max u w} R) :
    Limits.IsColimit (Limits.Cofan.mk (iteratedTensorProduct R H) (includeFactor R H)) :=
  Limits.isColimitOfReflects (finiteTypeCommHopfAlgProperty R).ι
    ((Limits.isColimitMapCoconeCofanMkEquiv (finiteTypeCommHopfAlgProperty R).ι H
      (includeFactor R H)).symm
      (_root_.CommHopfAlgCat.iteratedTensorProductIsColimit R (fun i ↦ (H i).obj)))

/-- Evaluating a point of the represented product gives a tuple of points of its factors. -/
noncomputable def iteratedTensorProductPointsMulEquiv (A : CommAlgCat.{v} R)
    (H : ι → FiniteTypeCommHopfAlgCat.{u, max u w} R) :
    HopfAlgebra.points (R := R) (H := iteratedTensorProduct R H) A ≃*
      (∀ i, HopfAlgebra.points (R := R) (H := H i) A) :=
  _root_.CommHopfAlgCat.iteratedTensorProductPointsMulEquiv R A (fun i => (H i).obj)

/-- The coordinate `i` of a point of a finite product of affine groups is its image under the
projection to the factor `i`. -/
@[simp]
theorem iteratedTensorProductPointsMulEquiv_apply_eq_mapDomain (A : CommAlgCat.{v} R)
    (H : ι → FiniteTypeCommHopfAlgCat.{u, max u w} R)
    (p : HopfAlgebra.points (R := R) (H := iteratedTensorProduct R H) A) (i : ι) :
    iteratedTensorProductPointsMulEquiv R A H p i =
      BialgHom.mapDomain (toBialgHom (includeFactor R H i)) p := by
  rw [toBialgHom_includeFactor]
  -- The finite-type equivalence uses the ambient equivalence on the underlying algebras.
  exact _root_.CommHopfAlgCat.iteratedTensorProductPointsMulEquiv_apply_eq_mapDomain R A
    (fun j ↦ (H j).obj) p i

/-- Evaluating the tuple at one factor is restriction along the corresponding coordinate
inclusion. -/
theorem iteratedTensorProductPointsMulEquiv_apply (A : CommAlgCat.{v} R)
    (H : ι → FiniteTypeCommHopfAlgCat.{u, max u w} R)
    (p : HopfAlgebra.points (R := R) (H := iteratedTensorProduct R H) A) (i : ι) :
    iteratedTensorProductPointsMulEquiv R A H p i =
      ((pointsFunctor (R := R)).map (includeFactor R H i).op).app A p := by
  rw [← mapDomain_eq_pointsFunctor_map, iteratedTensorProductPointsMulEquiv_apply_eq_mapDomain]

/-- Changing the coefficient algebra of a product point changes each of its coordinates
by the same algebra map. -/
theorem iteratedTensorProductPointsMulEquiv_mapValue
    (H : ι → FiniteTypeCommHopfAlgCat.{u, max u w} R)
    {A : Type v} {B : Type v'} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (φ : A →ₐ[R] B)
    (p : HopfAlgebra.points (R := R) (H := iteratedTensorProduct R H) (CommAlgCat.of R A))
    (i : ι) :
    iteratedTensorProductPointsMulEquiv R (CommAlgCat.of R B) H
        (AlgHom.mapValue (H := iteratedTensorProduct R H) φ p) i =
      AlgHom.mapValue (H := H i) φ
        (iteratedTensorProductPointsMulEquiv R (CommAlgCat.of R A) H p i) := by
  -- Both equivalences act on the underlying Hopf algebras, independently of the witnesses.
  unfold iteratedTensorProductPointsMulEquiv
  exact _root_.CommHopfAlgCat.iteratedTensorProductPointsMulEquiv_mapValue R
    (fun j ↦ (H j).obj) φ p i

/-- Restricting the product point built from a tuple recovers the chosen entry. -/
@[simp↓] theorem includeFactor_iteratedTensorProductPointsMulEquiv_symm (A : CommAlgCat.{v} R)
    (H : ι → FiniteTypeCommHopfAlgCat.{u, max u w} R)
    (p : ∀ i, HopfAlgebra.points (R := R) (H := H i) A) (i : ι) :
    ((pointsFunctor (R := R)).map (includeFactor R H i).op).app A
      ((iteratedTensorProductPointsMulEquiv R A H).symm p) = p i := by
  rw [← iteratedTensorProductPointsMulEquiv_apply, MulEquiv.apply_symm_apply]

/-- Precomposition of a tuple point with a coordinate inclusion reads that factor. -/
@[simp↓] theorem mapDomain_iteratedTensorProductPointsMulEquiv_symm (A : CommAlgCat.{v} R)
    (H : ι → FiniteTypeCommHopfAlgCat.{u, max u w} R)
    (p : ∀ i, HopfAlgebra.points (R := R) (H := H i) A) (i : ι) :
    BialgHom.mapDomain (toBialgHom (includeFactor R H i))
      ((iteratedTensorProductPointsMulEquiv R A H).symm p) = p i := by
  refine Eq.trans ?_ (includeFactor_iteratedTensorProductPointsMulEquiv_symm R A H p i)
  exact mapDomain_eq_pointsFunctor_map _ _ _

end TauCeti.FiniteTypeCommHopfAlgCat
