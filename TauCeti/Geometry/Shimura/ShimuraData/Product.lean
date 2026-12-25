/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Reductive.Product
public import TauCeti.Geometry.Shimura.ShimuraData.SpecialPair
import TauCeti.Algebra.AlgebraicGroup.Center.Product
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Injective
import TauCeti.Algebra.AlgebraicGroup.Product.Quotient
import TauCeti.Algebra.AlgebraicGroup.Semisimple.Basic
import TauCeti.Algebra.AlgebraicGroup.Semisimple.Center.ReductiveQuotient
import TauCeti.Algebra.AlgebraicGroup.Semisimple.CommutativeImage
import TauCeti.Algebra.AlgebraicGroup.Torus.Product

/-!
# Products of pure Shimura data

The product of the pure Shimura data `(G₁, X₁)` and `(G₂, X₂)` is `(G₁ × G₂, X₁ × X₂)`. A
homomorphism from the Deligne torus to `G₁ × G₂` is a pair of homomorphisms, and it belongs to the
product class exactly when its components belong to `X₁` and `X₂`. The product is the categorical
product in the category of pure Shimura data, and its points are pairs of points.

The axioms SV1 and SV2 can be checked on components, since the Lie algebra, the center quotient and
inner conjugation are compatible with products. SV3 needs an argument: both factors can map onto the
same rational quotient, where the two components of a homomorphism could cancel. This does not
happen here, because the center quotients of the groups are semisimple and so have no nontrivial
homomorphism to a commutative group.

## Main declarations

* `TauCeti.Shimura.IsNontrivialOnRationalQuotients.tensorProduct`: SV3 for a product follows from
  SV3 for the components if one factor has no nontrivial homomorphism to a commutative group.
* `TauCeti.Shimura.PureDatum.prod`: the product of two pure Shimura data.
* `TauCeti.Shimura.PureDatum.prodFst`, `TauCeti.Shimura.PureDatum.prodSnd`,
  `TauCeti.Shimura.PureDatum.prodLift`: the projections and the universal morphism.
* `TauCeti.Shimura.PureDatum.prodIsLimit`: the product is a categorical product.
* `TauCeti.Shimura.PureDatum.prodMap`: the product of two morphisms.
* `TauCeti.Shimura.PureDatum.prodPointEquiv`: a point of the product is a pair of points.
* `TauCeti.Shimura.PureDatum.isSpecial_prod_iff`: a point of the product is special exactly when
  both components are.

## References

* J. S. Milne, *Introduction to Shimura Varieties*, Definitions 5.5, 5.15 and 12.5.
-/

public section

open CategoryTheory TensorProduct

namespace TauCeti.Shimura

noncomputable section

local notation "S₀" => CommHopfAlgCat.of ℝ DeligneTorus.S

local notation "Fℝ" => CommHopfAlgCat.baseChangeFunctor (k := ℚ) (K := ℝ)

/-- The conjugation action on homomorphisms into a real scalar extension. This local instance
lets instance search find the existing action when the point type reduces to a tensor product. -/
local instance {A : Type} [CommRing A] [HopfAlgebra ℚ A] {B : CommHopfAlgCat ℝ} :
    MulAction (HopfAlgebra.points (R := ℝ) (H := ℝ ⊗[ℚ] A) (CommAlgCat.of ℝ ℝ))
      (CommHopfAlgCat.baseChange (K := ℝ) (CommHopfAlgCat.of ℚ A) ⟶ B) :=
  CommHopfAlgCat.instMulActionHom
    (H := CommHopfAlgCat.baseChange (K := ℝ) (CommHopfAlgCat.of ℚ A)) (L := B)

section Axioms

section

variable {A B : CommHopfAlgCat.{0} ℚ}

/-- Let `h` be a homomorphism from the Deligne torus to the real extension of `G₁ × G₂`. Assume that
every homomorphism from `G₂` to a commutative group is trivial, as for `G₂` semisimple. If both
components of `h` are nontrivial on every nontrivial rational quotient, then so is `h`. Some
condition on the factors is necessary: for commutative groups the product of the two components can
be trivial. -/
theorem IsNontrivialOnRationalQuotients.tensorProduct
    (hB : ∀ (C : CommHopfAlgCat.{0} ℚ) [Coalgebra.IsCocomm ℚ C] (r : C ⟶ B),
      r = CommHopfAlgCat.ofHom
        ((Bialgebra.unitBialgHom ℚ B).comp (Bialgebra.counitBialgHom ℚ C)))
    {h : CommHopfAlgCat.baseChange (K := ℝ) (CommHopfAlgCat.of ℚ (A ⊗[ℚ] B)) ⟶ S₀}
    (h₁ : IsNontrivialOnRationalQuotients
      (CommHopfAlgCat.baseChangeMap (CommHopfAlgCat.includeLeft A B) ≫ h))
    (h₂ : IsNontrivialOnRationalQuotients
      (CommHopfAlgCat.baseChangeMap (CommHopfAlgCat.includeRight A B) ≫ h)) :
    IsNontrivialOnRationalQuotients h := by
  refine ⟨fun Q f hf hQ ht ↦ ?_⟩
  obtain ⟨g, hg, hgf⟩ | ⟨P, i, g, hP, hg, hgf⟩ :=
    FiniteTypeCommHopfAlgCat.exists_comp_includeLeft_eq_or_exists_comp_includeRight_eq hB f
      hf.injective
  · refine h₁.comp_ne g (g.faithfullyFlat_of_injective hg) hQ ?_
    simpa only [↓Functor.map_comp, Category.assoc, CommHopfAlgCat.baseChangeFunctor_map] using
      (congrArg (fun f ↦ (Fℝ).map f ≫ h) hgf).trans ht
  · refine h₂.comp_ne g (g.faithfullyFlat_of_injective hg) hP ?_
    have hgf' := congrArg (fun f ↦ (Fℝ).map f ≫ h) hgf
    simp only [↓Functor.map_comp, Category.assoc] at hgf'
    rw [hgf', ht]
    apply CommHopfAlgCat.hom_ext
    ext x
    simp

end

variable {A B : FiniteTypeCommHopfAlgCat.{0, 0} ℚ}

/-- The center-quotient projection commutes with the left projection of a product, after real
extension and up to the comparison of center quotients. -/
private theorem includeLeft_comp_centerQuotient
    (h : CommHopfAlgCat.baseChange (K := ℝ) (FiniteTypeCommHopfAlgCat.tensorProduct A B).obj ⟶
      S₀) :
    CommHopfAlgCat.baseChangeMap
        (CommHopfAlgCat.includeLeft A.centerQuotient.obj B.centerQuotient.obj) ≫
      CommHopfAlgCat.baseChangeMap (A.centerQuotientTensorProductIso B).hom ≫
        CommHopfAlgCat.baseChangeMap
          (FiniteTypeCommHopfAlgCat.tensorProduct A B).centerQuotientι ≫ h =
      CommHopfAlgCat.baseChangeMap A.centerQuotientι ≫
        CommHopfAlgCat.baseChangeMap (CommHopfAlgCat.includeLeft A.obj B.obj) ≫ h := by
  simpa only [↓Functor.map_comp, Category.assoc, CommHopfAlgCat.baseChangeFunctor_map] using
    congrArg (fun f ↦ (Fℝ).map f ≫ h)
      (A.includeLeft_comp_centerQuotientTensorProductIso_hom_comp_centerQuotientι B)

/-- The center-quotient projection commutes with the right projection of a product, after real
extension and up to the comparison of center quotients. -/
private theorem includeRight_comp_centerQuotient
    (h : CommHopfAlgCat.baseChange (K := ℝ) (FiniteTypeCommHopfAlgCat.tensorProduct A B).obj ⟶
      S₀) :
    CommHopfAlgCat.baseChangeMap
        (CommHopfAlgCat.includeRight A.centerQuotient.obj B.centerQuotient.obj) ≫
      CommHopfAlgCat.baseChangeMap (A.centerQuotientTensorProductIso B).hom ≫
        CommHopfAlgCat.baseChangeMap
          (FiniteTypeCommHopfAlgCat.tensorProduct A B).centerQuotientι ≫ h =
      CommHopfAlgCat.baseChangeMap B.centerQuotientι ≫
        CommHopfAlgCat.baseChangeMap (CommHopfAlgCat.includeRight A.obj B.obj) ≫ h := by
  simpa only [↓Functor.map_comp, Category.assoc, CommHopfAlgCat.baseChangeFunctor_map] using
    congrArg (fun f ↦ (Fℝ).map f ≫ h)
      (A.includeRight_comp_centerQuotientTensorProductIso_hom_comp_centerQuotientι B)

end Axioms

namespace PureDatum

variable (D E : PureDatum)

/-- Membership in the class of the product datum, stated before the datum itself: the axioms in the
definition of `prod` need it. The public version is `mem_orbit_prod_X_iff`. -/
private theorem mem_orbit_prodX_iff
    {h : CommHopfAlgCat.baseChange (K := ℝ)
      (FiniteTypeCommHopfAlgCat.tensorProduct D.G.obj E.G.obj).obj ⟶ S₀} :
    h ∈ ((D.X.prod E.X).map
        (CommHopfAlgCat.baseChangeTensorProductIso ℝ D.G.obj.obj E.G.obj.obj).hom).orbit ↔
      CommHopfAlgCat.baseChangeMap (CommHopfAlgCat.includeLeft D.G.obj.obj E.G.obj.obj) ≫ h ∈
          D.X.orbit ∧
        CommHopfAlgCat.baseChangeMap (CommHopfAlgCat.includeRight D.G.obj.obj E.G.obj.obj) ≫ h ∈
          E.X.orbit := by
  rw [ShimuraData.ConjugacyClass.mem_orbit_map_iso_hom_iff,
    ShimuraData.ConjugacyClass.mem_orbit_prod_iff,
    CommHopfAlgCat.includeLeft_comp_baseChangeTensorProductIso_inv_assoc,
    CommHopfAlgCat.includeRight_comp_baseChangeTensorProductIso_inv_assoc]

/-- **The product of two pure Shimura data.** Its group is the product of the groups, and a
homomorphism from the Deligne torus belongs to its class exactly when both components belong to
the classes of the factors (`mem_orbit_prod_X_iff`). -/
-- The coordinate algebra of the product must reduce to the tensor product, since morphisms to and
-- from the product are stated on coordinate algebras.
@[expose]
def prod : PureDatum where
  G := ⟨FiniteTypeCommHopfAlgCat.tensorProduct D.G.obj E.G.obj,
    reductiveCommHopfAlgProperty.tensorProduct _ _ D.G.property E.G.property⟩
  X := (D.X.prod E.X).map
    (CommHopfAlgCat.baseChangeTensorProductIso ℝ D.G.obj.obj E.G.obj.obj).hom
  sv1 h := by
    obtain ⟨h₁, h₂⟩ := (mem_orbit_prodX_iff D E).mp h.property
    exact DeligneTorus.hasShimuraAdjointHodgeTypes_baseChange_tensorProduct_iff.mpr
      ⟨D.sv1 ⟨_, h₁⟩, E.sv1 ⟨_, h₂⟩⟩
  sv2 h := by
    obtain ⟨h₁, h₂⟩ := (mem_orbit_prodX_iff D E).mp h.property
    let e := (Fℝ).mapIso (D.G.obj.centerQuotientTensorProductIso E.G.obj)
    refine (DeligneTorus.IsCartanInvolutionAtI.iso_hom_comp_iff (e := e)).mp ?_
    rw [Functor.mapIso_hom, CommHopfAlgCat.baseChangeFunctor_map,
      DeligneTorus.isCartanInvolutionAtI_baseChange_tensorProduct_iff,
      includeLeft_comp_centerQuotient, includeRight_comp_centerQuotient]
    exact ⟨D.sv2 ⟨_, h₁⟩, E.sv2 ⟨_, h₂⟩⟩
  sv3 h := by
    obtain ⟨h₁, h₂⟩ := (mem_orbit_prodX_iff D E).mp h.property
    refine (IsNontrivialOnRationalQuotients.baseChangeMap_iso_hom_comp_iff
      (D.G.obj.centerQuotientTensorProductIso E.G.obj)).mp ?_
    refine .tensorProduct
      (fun _ _ r ↦ E.G.property.semisimple_centerQuotient.hom_eq_unit_comp_counit r) ?_ ?_
    · rw [includeLeft_comp_centerQuotient]
      exact D.sv3 ⟨_, h₁⟩
    · rw [includeRight_comp_centerQuotient]
      exact E.sv3 ⟨_, h₂⟩

/-- The group of the product datum is the product of the groups. -/
@[simp]
theorem prod_G_obj : (prod D E).G.obj = FiniteTypeCommHopfAlgCat.tensorProduct D.G.obj E.G.obj :=
  (rfl)

/-- The class of the product datum is the product of the classes, transported along the comparison
of the real extension of the product with the product of the real extensions. -/
theorem prod_X : (prod D E).X = (D.X.prod E.X).map
    (CommHopfAlgCat.baseChangeTensorProductIso ℝ D.G.obj.obj E.G.obj.obj).hom :=
  (rfl)

/-- A homomorphism from the Deligne torus belongs to the class of a product datum exactly when its
two components belong to the classes of the factors. -/
@[simp]
theorem mem_orbit_prod_X_iff {h : (Fℝ).obj (prod D E).G.obj.obj ⟶ S₀} :
    h ∈ (prod D E).X.orbit ↔
      CommHopfAlgCat.baseChangeMap (CommHopfAlgCat.includeLeft D.G.obj.obj E.G.obj.obj) ≫ h ∈
          D.X.orbit ∧
        CommHopfAlgCat.baseChangeMap (CommHopfAlgCat.includeRight D.G.obj.obj E.G.obj.obj) ≫ h ∈
          E.X.orbit := by
  rw [prod_X]
  -- The coordinate algebra of `prod D E` reduces to the tensor product.
  exact mem_orbit_prodX_iff D E

/-- The projection of a product of pure Shimura data to the first factor. -/
def prodFst : prod D E ⟶ D where
  comap := CommHopfAlgCat.includeLeft D.G.obj.obj E.G.obj.obj
  map_X := (ShimuraData.ConjugacyClass.mapsTo_iff _ _ _).mp fun _ h ↦ by
    rw [CommHopfAlgCat.baseChangeFunctor_map]
    exact ((mem_orbit_prod_X_iff D E).mp h).1

/-- The projection of a product of pure Shimura data to the second factor. -/
def prodSnd : prod D E ⟶ E where
  comap := CommHopfAlgCat.includeRight D.G.obj.obj E.G.obj.obj
  map_X := (ShimuraData.ConjugacyClass.mapsTo_iff _ _ _).mp fun _ h ↦ by
    rw [CommHopfAlgCat.baseChangeFunctor_map]
    exact ((mem_orbit_prod_X_iff D E).mp h).2

/-- The coordinate map of the first projection is the inclusion of the left tensor factor. -/
@[simp]
theorem prodFst_comap : (prodFst D E).comap = CommHopfAlgCat.includeLeft D.G.obj.obj E.G.obj.obj :=
  (rfl)

/-- The coordinate map of the second projection is the inclusion of the right tensor factor. -/
@[simp]
theorem prodSnd_comap : (prodSnd D E).comap = CommHopfAlgCat.includeRight D.G.obj.obj E.G.obj.obj :=
  (rfl)

variable {D E} {F : PureDatum}

/-- Two morphisms to a product of pure Shimura data agree if their components agree. -/
-- The priority is above that of `hom_ext`, which would pass to coordinate algebras.
@[ext 1100]
theorem prod_hom_ext {f g : F ⟶ prod D E} (h₁ : f ≫ prodFst D E = g ≫ prodFst D E)
    (h₂ : f ≫ prodSnd D E = g ≫ prodSnd D E) : f = g := by
  have h₁' := congrArg Hom.comap h₁
  have h₂' := congrArg Hom.comap h₂
  rw [comp_comap, comp_comap, prodFst_comap] at h₁'
  rw [comp_comap, comp_comap, prodSnd_comap] at h₂'
  -- The coordinate algebra of `prod D E` reduces to the tensor product.
  exact hom_ext (CommHopfAlgCat.tensorProduct_hom_ext h₁' h₂')

/-- The morphism to a product of pure Shimura data with given components. -/
def prodLift (f : F ⟶ D) (g : F ⟶ E) : F ⟶ prod D E where
  comap := CommHopfAlgCat.tensorProductDesc f.comap g.comap
  map_X := by
    refine (ShimuraData.ConjugacyClass.mapsTo_iff _ _ _).mp fun h hh ↦ ?_
    rw [mem_orbit_prod_X_iff, ← CommHopfAlgCat.baseChangeFunctor_map,
      ← CommHopfAlgCat.baseChangeFunctor_map]
    refine ⟨?_, ?_⟩
    -- The coordinate algebra of `prod D E` reduces to the tensor product.
    · change (Fℝ).map (CommHopfAlgCat.includeLeft _ _) ≫
        (Fℝ).map (CommHopfAlgCat.tensorProductDesc f.comap g.comap) ≫ h ∈ _
      rw [← Functor.map_comp_assoc, CommHopfAlgCat.includeLeft_tensorProductDesc,
        ← Hom.coe_mapPoint f ⟨h, hh⟩]
      exact (f.mapPoint ⟨h, hh⟩).property
    · change (Fℝ).map (CommHopfAlgCat.includeRight _ _) ≫
        (Fℝ).map (CommHopfAlgCat.tensorProductDesc f.comap g.comap) ≫ h ∈ _
      rw [← Functor.map_comp_assoc, CommHopfAlgCat.includeRight_tensorProductDesc,
        ← Hom.coe_mapPoint g ⟨h, hh⟩]
      exact (g.mapPoint ⟨h, hh⟩).property

/-- The coordinate map of `prodLift f g` is the map out of the tensor product with components the
coordinate maps of `f` and `g`. -/
@[simp]
theorem prodLift_comap (f : F ⟶ D) (g : F ⟶ E) :
    (prodLift f g).comap = CommHopfAlgCat.tensorProductDesc f.comap g.comap :=
  (rfl)

/-- The first component of `prodLift f g` is `f`. -/
@[reassoc (attr := simp)]
theorem prodLift_prodFst (f : F ⟶ D) (g : F ⟶ E) : prodLift f g ≫ prodFst D E = f := by
  apply hom_ext
  rw [comp_comap, prodLift_comap, prodFst_comap]
  -- The coordinate algebra of `prod D E` reduces to the tensor product.
  exact CommHopfAlgCat.includeLeft_tensorProductDesc f.comap g.comap

/-- The second component of `prodLift f g` is `g`. -/
@[reassoc (attr := simp)]
theorem prodLift_prodSnd (f : F ⟶ D) (g : F ⟶ E) : prodLift f g ≫ prodSnd D E = g := by
  apply hom_ext
  rw [comp_comap, prodLift_comap, prodSnd_comap]
  -- The coordinate algebra of `prod D E` reduces to the tensor product.
  exact CommHopfAlgCat.includeRight_tensorProductDesc f.comap g.comap

/-- Composing with a morphism to a product composes with both components. -/
@[reassoc (attr := simp)]
theorem comp_prodLift {F' : PureDatum} (k : F' ⟶ F) (f : F ⟶ D) (g : F ⟶ E) :
    k ≫ prodLift f g = prodLift (k ≫ f) (k ≫ g) := by
  apply prod_hom_ext <;> simp

/-- A morphism to a product is the lift of its components. -/
@[simp]
theorem prodLift_comp_prodFst_prodSnd (f : F ⟶ prod D E) :
    prodLift (f ≫ prodFst D E) (f ≫ prodSnd D E) = f :=
  prod_hom_ext (prodLift_prodFst _ _) (prodLift_prodSnd _ _)

variable (D E) in
/-- The morphism whose components are the two projections is the identity. -/
@[simp]
theorem prodLift_prodFst_prodSnd : prodLift (prodFst D E) (prodSnd D E) = 𝟙 (prod D E) := by
  apply prod_hom_ext <;> simp

section Map

variable {D' E' D'' E'' : PureDatum}

/-- The product of two morphisms of pure Shimura data. -/
def prodMap (f : D ⟶ D') (g : E ⟶ E') : prod D E ⟶ prod D' E' :=
  prodLift (prodFst D E ≫ f) (prodSnd D E ≫ g)

/-- The coordinate map of `prodMap f g` is the map out of the tensor product whose components are
the coordinate maps of `f` and `g`, followed by the inclusions of the factors. -/
@[simp]
theorem prodMap_comap (f : D ⟶ D') (g : E ⟶ E') :
    (prodMap f g).comap = CommHopfAlgCat.tensorProductDesc
      (f.comap ≫ CommHopfAlgCat.includeLeft D.G.obj.obj E.G.obj.obj)
      (g.comap ≫ CommHopfAlgCat.includeRight D.G.obj.obj E.G.obj.obj) := by
  rw [prodMap, prodLift_comap, comp_comap, comp_comap, prodFst_comap, prodSnd_comap]
  -- The coordinate algebra of `prod D E` reduces to the tensor product.
  rfl

/-- The first component of `prodMap f g` is `f` on the first factor. -/
@[reassoc (attr := simp)]
theorem prodMap_prodFst (f : D ⟶ D') (g : E ⟶ E') :
    prodMap f g ≫ prodFst D' E' = prodFst D E ≫ f :=
  prodLift_prodFst _ _

/-- The second component of `prodMap f g` is `g` on the second factor. -/
@[reassoc (attr := simp)]
theorem prodMap_prodSnd (f : D ⟶ D') (g : E ⟶ E') :
    prodMap f g ≫ prodSnd D' E' = prodSnd D E ≫ g :=
  prodLift_prodSnd _ _

/-- Composing with a product of morphisms composes each component. -/
@[reassoc (attr := simp)]
theorem prodLift_prodMap (f : F ⟶ D) (g : F ⟶ E) (f' : D ⟶ D') (g' : E ⟶ E') :
    prodLift f g ≫ prodMap f' g' = prodLift (f ≫ f') (g ≫ g') := by
  apply prod_hom_ext <;> simp

variable (D E) in
/-- The product of two identity morphisms is the identity. -/
@[simp]
theorem prodMap_id : prodMap (𝟙 D) (𝟙 E) = 𝟙 (prod D E) := by
  apply prod_hom_ext <;> simp

/-- The product of morphisms respects composition. -/
@[reassoc (attr := simp)]
theorem prodMap_comp_prodMap (f : D ⟶ D') (g : E ⟶ E') (f' : D' ⟶ D'') (g' : E' ⟶ E'') :
    prodMap f g ≫ prodMap f' g' = prodMap (f ≫ f') (g ≫ g') := by
  apply prod_hom_ext <;> simp

end Map

variable (D E) in
/-- The product of pure Shimura data is a product in the category of pure Shimura data. -/
def prodIsLimit : Limits.IsLimit (Limits.BinaryFan.mk (prodFst D E) (prodSnd D E)) :=
  Limits.BinaryFan.IsLimit.mk _ prodLift prodLift_prodFst prodLift_prodSnd fun f g _ h₁ h₂ ↦
    prod_hom_ext (h₁.trans (prodLift_prodFst f g).symm) (h₂.trans (prodLift_prodSnd f g).symm)

/-- Any two pure Shimura data have a product. -/
instance : Limits.HasBinaryProducts PureDatum :=
  have (D E : PureDatum) : Limits.HasLimit (Limits.pair D E) := ⟨⟨_, prodIsLimit D E⟩⟩
  Limits.hasBinaryProducts_of_hasLimit_pair _

/-- Two points of a product agree if their components agree. -/
@[ext 1100]
theorem prod_point_ext {x y : (prod D E).Point}
    (h₁ : (prodFst D E).mapPoint x = (prodFst D E).mapPoint y)
    (h₂ : (prodSnd D E).mapPoint x = (prodSnd D E).mapPoint y) : x = y := by
  have h₁' := congrArg Subtype.val h₁
  have h₂' := congrArg Subtype.val h₂
  rw [Hom.coe_mapPoint, Hom.coe_mapPoint, prodFst_comap, CommHopfAlgCat.baseChangeFunctor_map]
    at h₁'
  rw [Hom.coe_mapPoint, Hom.coe_mapPoint, prodSnd_comap, CommHopfAlgCat.baseChangeFunctor_map]
    at h₂'
  -- The coordinate algebra of `prod D E` reduces to the tensor product.
  exact Subtype.ext (CommHopfAlgCat.baseChange_tensorProduct_hom_ext h₁' h₂')

/-- The point of a product of pure Shimura data with given components. -/
-- The coordinate algebra of `prod D E` reduces to the tensor product. Hence the lemmas on morphisms
-- out of the base change of a tensor product apply here and in the next two proofs.
private def pairPoint (x : D.Point) (y : E.Point) : (prod D E).Point :=
  ⟨CommHopfAlgCat.baseChangeTensorProductDesc x.val y.val, (mem_orbit_prod_X_iff D E).mpr
    ⟨Set.mem_of_eq_of_mem
        (CommHopfAlgCat.baseChangeMap_includeLeft_comp_baseChangeTensorProductDesc _ _) x.property,
      Set.mem_of_eq_of_mem
        (CommHopfAlgCat.baseChangeMap_includeRight_comp_baseChangeTensorProductDesc _ _)
        y.property⟩⟩

private theorem prodFst_mapPoint_pairPoint (x : D.Point) (y : E.Point) :
    (prodFst D E).mapPoint (pairPoint x y) = x := by
  apply Subtype.ext
  rw [Hom.coe_mapPoint, prodFst_comap, CommHopfAlgCat.baseChangeFunctor_map]
  exact CommHopfAlgCat.baseChangeMap_includeLeft_comp_baseChangeTensorProductDesc _ _

private theorem prodSnd_mapPoint_pairPoint (x : D.Point) (y : E.Point) :
    (prodSnd D E).mapPoint (pairPoint x y) = y := by
  apply Subtype.ext
  rw [Hom.coe_mapPoint, prodSnd_comap, CommHopfAlgCat.baseChangeFunctor_map]
  exact CommHopfAlgCat.baseChangeMap_includeRight_comp_baseChangeTensorProductDesc _ _

/-- Points of a product of pure Shimura data are pairs of points. -/
def prodPointEquiv : (prod D E).Point ≃ D.Point × E.Point where
  toFun x := ((prodFst D E).mapPoint x, (prodSnd D E).mapPoint x)
  invFun x := pairPoint x.1 x.2
  left_inv _ := prod_point_ext (prodFst_mapPoint_pairPoint _ _) (prodSnd_mapPoint_pairPoint _ _)
  right_inv x := Prod.ext (prodFst_mapPoint_pairPoint x.1 x.2) (prodSnd_mapPoint_pairPoint x.1 x.2)

/-- The components of a point of a product are its images under the projections. -/
-- Not a simp lemma, so that `Equiv.symm_apply_apply` applies to `prodPointEquiv`.
theorem prodPointEquiv_apply (x : (prod D E).Point) :
    prodPointEquiv x = ((prodFst D E).mapPoint x, (prodSnd D E).mapPoint x) :=
  (rfl)

/-- The homomorphism underlying the point of a product with given components is the one determined
by the homomorphisms underlying the components. -/
@[simp]
theorem coe_prodPointEquiv_symm (x : D.Point × E.Point) :
    (prodPointEquiv.symm x).val = CommHopfAlgCat.baseChangeTensorProductDesc x.1.val x.2.val :=
  (rfl)

/-- The first component of the point of a product with given components. -/
@[simp]
theorem prodFst_mapPoint_prodPointEquiv_symm (x : D.Point × E.Point) :
    (prodFst D E).mapPoint (prodPointEquiv.symm x) = x.1 :=
  congrArg Prod.fst (prodPointEquiv.apply_symm_apply x)

/-- The second component of the point of a product with given components. -/
@[simp]
theorem prodSnd_mapPoint_prodPointEquiv_symm (x : D.Point × E.Point) :
    (prodSnd D E).mapPoint (prodPointEquiv.symm x) = x.2 :=
  congrArg Prod.snd (prodPointEquiv.apply_symm_apply x)

/-- The point map of `prodLift f g` is the pair of the point maps of `f` and `g`. -/
@[simp]
theorem prodLift_mapPoint (f : F ⟶ D) (g : F ⟶ E) (x : F.Point) :
    (prodLift f g).mapPoint x = prodPointEquiv.symm (f.mapPoint x, g.mapPoint x) := by
  rw [Equiv.eq_symm_apply, prodPointEquiv_apply, ← comp_mapPoint, ← comp_mapPoint, prodLift_prodFst,
    prodLift_prodSnd]

/-- The point map of `prodMap f g` acts on the components by the point maps of `f` and `g`. -/
@[simp]
theorem prodMap_mapPoint {D' E' : PureDatum} (f : D ⟶ D') (g : E ⟶ E') (x : (prod D E).Point) :
    (prodMap f g).mapPoint x = prodPointEquiv.symm
      (f.mapPoint ((prodFst D E).mapPoint x), g.mapPoint ((prodSnd D E).mapPoint x)) := by
  rw [prodMap, prodLift_mapPoint, comp_mapPoint, comp_mapPoint]

/-- A point of a product of pure Shimura data is special exactly when both of its components are. -/
theorem isSpecial_prod_iff {x : (prod D E).Point} :
    IsSpecial x ↔ IsSpecial ((prodFst D E).mapPoint x) ∧ IsSpecial ((prodSnd D E).mapPoint x) := by
  refine ⟨fun hx ↦ ⟨hx.mapPoint _, hx.mapPoint _⟩, ?_⟩
  rintro ⟨h₁, h₂⟩
  obtain ⟨P, hP⟩ := (isSpecial_def _).mp h₁
  obtain ⟨Q, hQ⟩ := (isSpecial_def _).mp h₂
  -- The product of the two rational subtori is a rational subtorus of the product.
  let T : TorusCommHopfAlgCat ℚ :=
    ⟨FiniteTypeCommHopfAlgCat.tensorProduct P.torus.obj Q.torus.obj,
      torusCommHopfAlgProperty.tensorProduct _ _ _ P.torus.property Q.torus.property⟩
  -- The coordinate algebra of `T` reduces to the tensor product of those of `P` and `Q`.
  let h : (Fℝ).obj T.obj.obj ⟶ S₀ := CommHopfAlgCat.baseChangeTensorProductDesc P.lift Q.lift
  let p : ofTorus T h ⟶ P.datum := ofTorus.map _
    (CommHopfAlgCat.baseChangeMap_includeLeft_comp_baseChangeTensorProductDesc P.lift Q.lift)
  let q : ofTorus T h ⟶ Q.datum := ofTorus.map _
    (CommHopfAlgCat.baseChangeMap_includeRight_comp_baseChangeTensorProductDesc P.lift Q.lift)
  have hx : (prodLift (p ≫ P.inclusion) (q ≫ Q.inclusion)).mapPoint (ofTorus.point T h) = x := by
    apply prodPointEquiv.injective
    rw [prodLift_mapPoint, Equiv.apply_symm_apply, comp_mapPoint, comp_mapPoint,
      SpecialPair.inclusion_mapPoint, SpecialPair.inclusion_mapPoint, hP, hQ, prodPointEquiv_apply]
  exact hx ▸ (isSpecial_ofTorus _).mapPoint _

/-- The point of a product with given components is special exactly when both components are. -/
@[simp]
theorem isSpecial_prodPointEquiv_symm_iff {p : D.Point × E.Point} :
    IsSpecial (prodPointEquiv.symm p) ↔ IsSpecial p.1 ∧ IsSpecial p.2 := by
  rw [isSpecial_prod_iff, prodFst_mapPoint_prodPointEquiv_symm,
    prodSnd_mapPoint_prodPointEquiv_symm]

end PureDatum

end

end TauCeti.Shimura
