/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Reductive.Product
public import TauCeti.Algebra.AlgebraicGroup.Semisimple.Basic
public import TauCeti.Geometry.Shimura.ShimuraData.SpecialPair
import TauCeti.Algebra.AlgebraicGroup.Center.Product
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Injective
import TauCeti.Algebra.AlgebraicGroup.Product.Quotient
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
inner conjugation are compatible with products. SV3 needs an argument, because a rational quotient
of a product of groups need not be a product of quotients of the factors. The center quotients of
the groups are semisimple, so that a quotient on which both components are trivial is itself
trivial.

## Main declarations

* `TauCeti.Shimura.IsNontrivialOnRationalQuotients.of_tensorProduct`: SV3 for a product with a
  semisimple factor follows from SV3 for the components.
* `TauCeti.Shimura.PureDatum.prod`: the product of two pure Shimura data.
* `TauCeti.Shimura.PureDatum.prodFst`, `TauCeti.Shimura.PureDatum.prodSnd`,
  `TauCeti.Shimura.PureDatum.prodLift`: the projections and the universal morphism.
* `TauCeti.Shimura.PureDatum.prodIsLimit`: the product is a categorical product.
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

variable {A B : FiniteTypeCommHopfAlgCat.{0, 0} ℚ}

/-- A tensor product of finite-type algebras has finite type. This is a local instance because the
intermediate algebra of the transitivity argument is not determined by the goal. -/
local instance {k : Type} [Field k] {H K : Type} [CommRing H] [CommRing K] [Algebra k H]
    [Algebra k K] [Algebra.FiniteType k H] [Algebra.FiniteType k K] :
    Algebra.FiniteType k (H ⊗[k] K) :=
  FiniteTypeCommHopfAlgCat.tensorProduct_finiteType H K

/-- Let `h` be a homomorphism from the Deligne torus to the real extension of `G₁ × G₂`, with `G₂`
semisimple. If both components of `h` are nontrivial on every nontrivial rational quotient, then so
is `h`. Some condition on the factors is necessary: for commutative groups the product of the two
components can be trivial. -/
theorem IsNontrivialOnRationalQuotients.of_tensorProduct (hB : semisimpleCommHopfAlgProperty ℚ B)
    {h : CommHopfAlgCat.baseChange (K := ℝ) (FiniteTypeCommHopfAlgCat.tensorProduct A B).obj ⟶ S₀}
    (h₁ : IsNontrivialOnRationalQuotients
      (CommHopfAlgCat.baseChangeMap (CommHopfAlgCat.includeLeft A.obj B.obj) ≫ h))
    (h₂ : IsNontrivialOnRationalQuotients
      (CommHopfAlgCat.baseChangeMap (CommHopfAlgCat.includeRight A.obj B.obj) ≫ h)) :
    IsNontrivialOnRationalQuotients h := by
  refine ⟨fun Q f hf hQ ht ↦ ?_⟩
  obtain ⟨g, hg, hgf⟩ | ⟨P, i, g, hP, hg, hgf⟩ :=
    FiniteTypeCommHopfAlgCat.exists_hom_of_injective_tensorProduct
      (fun _ _ r ↦ hB.hom_eq_unit_comp_counit r) f hf.injective
  · refine h₁.comp_ne g (g.faithfullyFlat_of_injective hg) hQ ?_
    refine ((Fℝ).map_comp_assoc g (CommHopfAlgCat.includeLeft A.obj B.obj) h).symm.trans ?_
    rw [hgf]
    exact ht
  · refine h₂.comp_ne g (g.faithfullyFlat_of_injective hg) hP ?_
    refine ((Fℝ).map_comp_assoc g (CommHopfAlgCat.includeRight A.obj B.obj) h).symm.trans ?_
    rw [hgf]
    refine ((Fℝ).map_comp_assoc i f h).trans ((congrArg ((Fℝ).map i ≫ ·) ht).trans ?_)
    apply CommHopfAlgCat.hom_ext
    ext x
    simp

/-- The real extension of a product is the product of the real extensions. -/
private def realTensorIso (A B : FiniteTypeCommHopfAlgCat.{0, 0} ℚ) :
    CommHopfAlgCat.baseChange (K := ℝ) (FiniteTypeCommHopfAlgCat.tensorProduct A B).obj ≅
      CommHopfAlgCat.of ℝ (CommHopfAlgCat.baseChange (K := ℝ) A.obj ⊗[ℝ]
        CommHopfAlgCat.baseChange (K := ℝ) B.obj) :=
  (finiteTypeCommHopfAlgProperty ℝ).ι.mapIso
    (FiniteTypeCommHopfAlgCat.baseChangeTensorProductIso ℝ A B)

private theorem includeLeft_comp_realTensorIso_inv :
    CommHopfAlgCat.includeLeft (CommHopfAlgCat.baseChange (K := ℝ) A.obj)
        (CommHopfAlgCat.baseChange (K := ℝ) B.obj) ≫ (realTensorIso A B).inv =
      CommHopfAlgCat.baseChangeMap (CommHopfAlgCat.includeLeft A.obj B.obj) :=
  (Iso.comp_inv_eq _).mpr (congrArg (·.hom)
    (FiniteTypeCommHopfAlgCat.baseChangeMap_includeLeft_comp_baseChangeTensorProductIso_hom
      ℝ A B)).symm

private theorem includeRight_comp_realTensorIso_inv :
    CommHopfAlgCat.includeRight (CommHopfAlgCat.baseChange (K := ℝ) A.obj)
        (CommHopfAlgCat.baseChange (K := ℝ) B.obj) ≫ (realTensorIso A B).inv =
      CommHopfAlgCat.baseChangeMap (CommHopfAlgCat.includeRight A.obj B.obj) :=
  (Iso.comp_inv_eq _).mpr (congrArg (·.hom)
    (FiniteTypeCommHopfAlgCat.baseChangeMap_includeRight_comp_baseChangeTensorProductIso_hom
      ℝ A B)).symm

/-- A homomorphism to the real extension of a product is determined by its two components. -/
private theorem baseChange_tensorProduct_hom_ext
    {h h' : CommHopfAlgCat.baseChange (K := ℝ)
      (FiniteTypeCommHopfAlgCat.tensorProduct A B).obj ⟶ S₀}
    (h₁ : CommHopfAlgCat.baseChangeMap (CommHopfAlgCat.includeLeft A.obj B.obj) ≫ h =
      CommHopfAlgCat.baseChangeMap (CommHopfAlgCat.includeLeft A.obj B.obj) ≫ h')
    (h₂ : CommHopfAlgCat.baseChangeMap (CommHopfAlgCat.includeRight A.obj B.obj) ≫ h =
      CommHopfAlgCat.baseChangeMap (CommHopfAlgCat.includeRight A.obj B.obj) ≫ h') : h = h' := by
  apply (cancel_epi (realTensorIso A B).inv).mp
  rw [← includeLeft_comp_realTensorIso_inv, Category.assoc, Category.assoc] at h₁
  rw [← includeRight_comp_realTensorIso_inv, Category.assoc, Category.assoc] at h₂
  exact CommHopfAlgCat.tensorProduct_hom_ext h₁ h₂

/-- The left component of the homomorphism to a product with given components. -/
private theorem baseChangeMap_includeLeft_comp_desc
    (a : CommHopfAlgCat.baseChange (K := ℝ) A.obj ⟶ S₀)
    (b : CommHopfAlgCat.baseChange (K := ℝ) B.obj ⟶ S₀) :
    CommHopfAlgCat.baseChangeMap (CommHopfAlgCat.includeLeft A.obj B.obj) ≫
      (realTensorIso A B).hom ≫ CommHopfAlgCat.tensorProductDesc a b = a := by
  rw [← includeLeft_comp_realTensorIso_inv, Category.assoc, Iso.inv_hom_id_assoc,
    CommHopfAlgCat.includeLeft_tensorProductDesc]

/-- The right component of the homomorphism to a product with given components. -/
private theorem baseChangeMap_includeRight_comp_desc
    (a : CommHopfAlgCat.baseChange (K := ℝ) A.obj ⟶ S₀)
    (b : CommHopfAlgCat.baseChange (K := ℝ) B.obj ⟶ S₀) :
    CommHopfAlgCat.baseChangeMap (CommHopfAlgCat.includeRight A.obj B.obj) ≫
      (realTensorIso A B).hom ≫ CommHopfAlgCat.tensorProductDesc a b = b := by
  rw [← includeRight_comp_realTensorIso_inv, Category.assoc, Iso.inv_hom_id_assoc,
    CommHopfAlgCat.includeRight_tensorProductDesc]

/-- SV1 for a homomorphism to the real extension of a product of rational groups can be checked on
the two components. -/
theorem hasShimuraAdjointHodgeTypes_baseChange_tensorProduct_iff
    {h : CommHopfAlgCat.baseChange (K := ℝ) (FiniteTypeCommHopfAlgCat.tensorProduct A B).obj ⟶
      S₀} :
    DeligneTorus.HasShimuraAdjointHodgeTypes h ↔
      DeligneTorus.HasShimuraAdjointHodgeTypes
          (CommHopfAlgCat.baseChangeMap (CommHopfAlgCat.includeLeft A.obj B.obj) ≫ h) ∧
        DeligneTorus.HasShimuraAdjointHodgeTypes
          (CommHopfAlgCat.baseChangeMap (CommHopfAlgCat.includeRight A.obj B.obj) ≫ h) := by
  rw [← includeLeft_comp_realTensorIso_inv, ← includeRight_comp_realTensorIso_inv, Category.assoc,
    Category.assoc, ← DeligneTorus.hasShimuraAdjointHodgeTypes_tensorProduct_iff]
  exact (DeligneTorus.HasShimuraAdjointHodgeTypes.iso_hom_comp_iff (realTensorIso A B).symm).symm

/-- SV2 for a homomorphism to the real extension of a product of rational groups can be checked on
the two components. -/
theorem isCartanInvolutionAtI_baseChange_tensorProduct_iff
    {h : CommHopfAlgCat.baseChange (K := ℝ) (FiniteTypeCommHopfAlgCat.tensorProduct A B).obj ⟶
      S₀} :
    DeligneTorus.IsCartanInvolutionAtI h ↔
      DeligneTorus.IsCartanInvolutionAtI
          (CommHopfAlgCat.baseChangeMap (CommHopfAlgCat.includeLeft A.obj B.obj) ≫ h) ∧
        DeligneTorus.IsCartanInvolutionAtI
          (CommHopfAlgCat.baseChangeMap (CommHopfAlgCat.includeRight A.obj B.obj) ≫ h) := by
  rw [← includeLeft_comp_realTensorIso_inv, ← includeRight_comp_realTensorIso_inv, Category.assoc,
    Category.assoc, ← DeligneTorus.isCartanInvolutionAtI_tensorProduct_iff]
  exact (DeligneTorus.IsCartanInvolutionAtI.iso_hom_comp_iff
    (e := (realTensorIso A B).symm)).symm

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
  refine (congrArg ((Fℝ).map (CommHopfAlgCat.includeLeft A.centerQuotient.obj
    B.centerQuotient.obj) ≫ ·) ((Fℝ).map_comp_assoc (A.centerQuotientTensorProductIso B).hom
      (FiniteTypeCommHopfAlgCat.tensorProduct A B).centerQuotientι h).symm).trans ?_
  refine ((Fℝ).map_comp_assoc _ _ h).symm.trans ?_
  rw [A.includeLeft_comp_centerQuotientTensorProductIso_hom_comp_centerQuotientι B]
  exact (Fℝ).map_comp_assoc A.centerQuotientι (CommHopfAlgCat.includeLeft A.obj B.obj) h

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
  refine (congrArg ((Fℝ).map (CommHopfAlgCat.includeRight A.centerQuotient.obj
    B.centerQuotient.obj) ≫ ·) ((Fℝ).map_comp_assoc (A.centerQuotientTensorProductIso B).hom
      (FiniteTypeCommHopfAlgCat.tensorProduct A B).centerQuotientι h).symm).trans ?_
  refine ((Fℝ).map_comp_assoc _ _ h).symm.trans ?_
  rw [A.includeRight_comp_centerQuotientTensorProductIso_hom_comp_centerQuotientι B]
  exact (Fℝ).map_comp_assoc B.centerQuotientι (CommHopfAlgCat.includeRight A.obj B.obj) h

end Axioms

namespace PureDatum

variable (D E : PureDatum)

private theorem mem_orbit_prodX_iff
    {h : CommHopfAlgCat.baseChange (K := ℝ)
      (FiniteTypeCommHopfAlgCat.tensorProduct D.G.obj E.G.obj).obj ⟶ S₀} :
    h ∈ ((D.X.prod E.X).map (realTensorIso D.G.obj E.G.obj).hom).orbit ↔
      CommHopfAlgCat.baseChangeMap (CommHopfAlgCat.includeLeft D.G.obj.obj E.G.obj.obj) ≫ h ∈
          D.X.orbit ∧
        CommHopfAlgCat.baseChangeMap (CommHopfAlgCat.includeRight D.G.obj.obj E.G.obj.obj) ≫ h ∈
          E.X.orbit := by
  rw [ShimuraData.ConjugacyClass.mem_orbit_map_iso_hom_iff,
    ShimuraData.ConjugacyClass.mem_orbit_prod_iff, ← Category.assoc, ← Category.assoc,
    includeLeft_comp_realTensorIso_inv, includeRight_comp_realTensorIso_inv]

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
    (FiniteTypeCommHopfAlgCat.baseChangeTensorProductIso ℝ D.G.obj E.G.obj).hom.hom
  sv1 h := by
    obtain ⟨h₁, h₂⟩ := (mem_orbit_prodX_iff D E).mp h.property
    exact hasShimuraAdjointHodgeTypes_baseChange_tensorProduct_iff.mpr
      ⟨D.sv1 ⟨_, h₁⟩, E.sv1 ⟨_, h₂⟩⟩
  sv2 h := by
    obtain ⟨h₁, h₂⟩ := (mem_orbit_prodX_iff D E).mp h.property
    let e := (Fℝ).mapIso (D.G.obj.centerQuotientTensorProductIso E.G.obj)
    refine (DeligneTorus.IsCartanInvolutionAtI.iso_hom_comp_iff (e := e)).mp ?_
    refine isCartanInvolutionAtI_baseChange_tensorProduct_iff.mpr ⟨?_, ?_⟩
    · exact (includeLeft_comp_centerQuotient h.val).symm ▸ D.sv2 ⟨_, h₁⟩
    · exact (includeRight_comp_centerQuotient h.val).symm ▸ E.sv2 ⟨_, h₂⟩
  sv3 h := by
    obtain ⟨h₁, h₂⟩ := (mem_orbit_prodX_iff D E).mp h.property
    refine (IsNontrivialOnRationalQuotients.baseChangeMap_iso_hom_comp_iff
      (D.G.obj.centerQuotientTensorProductIso E.G.obj)).mp ?_
    refine .of_tensorProduct E.G.property.semisimple_centerQuotient ?_ ?_
    · exact (includeLeft_comp_centerQuotient h.val).symm ▸ D.sv3 ⟨_, h₁⟩
    · exact (includeRight_comp_centerQuotient h.val).symm ▸ E.sv3 ⟨_, h₂⟩

/-- The group of the product datum is the product of the groups. -/
@[simp]
theorem prod_G_obj : (prod D E).G.obj = FiniteTypeCommHopfAlgCat.tensorProduct D.G.obj E.G.obj :=
  (rfl)

/-- A homomorphism from the Deligne torus belongs to the class of a product datum exactly when its
two components belong to the classes of the factors. -/
theorem mem_orbit_prod_X_iff {h : (Fℝ).obj (prod D E).G.obj.obj ⟶ S₀} :
    h ∈ (prod D E).X.orbit ↔
      (Fℝ).map (CommHopfAlgCat.includeLeft D.G.obj.obj E.G.obj.obj) ≫ h ∈ D.X.orbit ∧
        (Fℝ).map (CommHopfAlgCat.includeRight D.G.obj.obj E.G.obj.obj) ≫ h ∈ E.X.orbit :=
  mem_orbit_prodX_iff D E

/-- The projection of a product of pure Shimura data to the first factor. -/
def prodFst : prod D E ⟶ D where
  comap := CommHopfAlgCat.includeLeft D.G.obj.obj E.G.obj.obj
  map_X := (ShimuraData.ConjugacyClass.mapsTo_iff _ _ _).mp fun _ h ↦
    ((mem_orbit_prod_X_iff D E).mp h).1

/-- The projection of a product of pure Shimura data to the second factor. -/
def prodSnd : prod D E ⟶ E where
  comap := CommHopfAlgCat.includeRight D.G.obj.obj E.G.obj.obj
  map_X := (ShimuraData.ConjugacyClass.mapsTo_iff _ _ _).mp fun _ h ↦
    ((mem_orbit_prod_X_iff D E).mp h).2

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
theorem prod_hom_ext {f g : F ⟶ prod D E} (h₁ : f ≫ prodFst D E = g ≫ prodFst D E)
    (h₂ : f ≫ prodSnd D E = g ≫ prodSnd D E) : f = g :=
  hom_ext (CommHopfAlgCat.tensorProduct_hom_ext (congrArg Hom.comap h₁) (congrArg Hom.comap h₂))

/-- The morphism to a product of pure Shimura data with given components. -/
def prodLift (f : F ⟶ D) (g : F ⟶ E) : F ⟶ prod D E where
  comap := CommHopfAlgCat.tensorProductDesc f.comap g.comap
  map_X := by
    refine (ShimuraData.ConjugacyClass.mapsTo_iff _ _ _).mp fun h hh ↦ ?_
    refine (mem_orbit_prod_X_iff D E).mpr ⟨?_, ?_⟩
    · refine Set.mem_of_eq_of_mem (((Fℝ).map_comp_assoc _ _ h).symm.trans ?_)
        (f.mapPoint ⟨h, hh⟩).property
      rw [CommHopfAlgCat.includeLeft_tensorProductDesc, Hom.coe_mapPoint]
    · refine Set.mem_of_eq_of_mem (((Fℝ).map_comp_assoc _ _ h).symm.trans ?_)
        (g.mapPoint ⟨h, hh⟩).property
      rw [CommHopfAlgCat.includeRight_tensorProductDesc, Hom.coe_mapPoint]

/-- The coordinate map of `prodLift f g` is the map out of the tensor product with components the
coordinate maps of `f` and `g`. -/
@[simp]
theorem prodLift_comap (f : F ⟶ D) (g : F ⟶ E) :
    (prodLift f g).comap = CommHopfAlgCat.tensorProductDesc f.comap g.comap :=
  (rfl)

/-- The first component of `prodLift f g` is `f`. -/
@[reassoc (attr := simp)]
theorem prodLift_prodFst (f : F ⟶ D) (g : F ⟶ E) : prodLift f g ≫ prodFst D E = f :=
  hom_ext (CommHopfAlgCat.includeLeft_tensorProductDesc f.comap g.comap)

/-- The second component of `prodLift f g` is `g`. -/
@[reassoc (attr := simp)]
theorem prodLift_prodSnd (f : F ⟶ D) (g : F ⟶ E) : prodLift f g ≫ prodSnd D E = g :=
  hom_ext (CommHopfAlgCat.includeRight_tensorProductDesc f.comap g.comap)

/-- A morphism to a product is the lift of its components. -/
@[simp]
theorem prodLift_comp_prodFst_prodSnd (f : F ⟶ prod D E) :
    prodLift (f ≫ prodFst D E) (f ≫ prodSnd D E) = f :=
  prod_hom_ext (prodLift_prodFst _ _) (prodLift_prodSnd _ _)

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
theorem prod_point_ext {x y : (prod D E).Point}
    (h₁ : (prodFst D E).mapPoint x = (prodFst D E).mapPoint y)
    (h₂ : (prodSnd D E).mapPoint x = (prodSnd D E).mapPoint y) : x = y := by
  have h₁' := congrArg Subtype.val h₁
  have h₂' := congrArg Subtype.val h₂
  rw [Hom.coe_mapPoint, Hom.coe_mapPoint] at h₁' h₂'
  exact Subtype.ext (baseChange_tensorProduct_hom_ext (A := D.G.obj) (B := E.G.obj) h₁' h₂')

/-- The point of a product of pure Shimura data with given components. -/
private def pairPoint (x : D.Point) (y : E.Point) : (prod D E).Point :=
  ⟨(realTensorIso D.G.obj E.G.obj).hom ≫ CommHopfAlgCat.tensorProductDesc x.val y.val,
    (mem_orbit_prod_X_iff D E).mpr
      ⟨Set.mem_of_eq_of_mem (baseChangeMap_includeLeft_comp_desc _ _) x.property,
        Set.mem_of_eq_of_mem (baseChangeMap_includeRight_comp_desc _ _) y.property⟩⟩

private theorem prodFst_mapPoint_pairPoint (x : D.Point) (y : E.Point) :
    (prodFst D E).mapPoint (pairPoint x y) = x :=
  Subtype.ext ((Hom.coe_mapPoint _ _).trans (baseChangeMap_includeLeft_comp_desc _ _))

private theorem prodSnd_mapPoint_pairPoint (x : D.Point) (y : E.Point) :
    (prodSnd D E).mapPoint (pairPoint x y) = y :=
  Subtype.ext ((Hom.coe_mapPoint _ _).trans (baseChangeMap_includeRight_comp_desc _ _))

/-- Points of a product of pure Shimura data are pairs of points. -/
def prodPointEquiv : (prod D E).Point ≃ D.Point × E.Point where
  toFun x := ((prodFst D E).mapPoint x, (prodSnd D E).mapPoint x)
  invFun x := pairPoint x.1 x.2
  left_inv _ := prod_point_ext (prodFst_mapPoint_pairPoint _ _) (prodSnd_mapPoint_pairPoint _ _)
  right_inv x := Prod.ext (prodFst_mapPoint_pairPoint x.1 x.2) (prodSnd_mapPoint_pairPoint x.1 x.2)

/-- The components of a point of a product are its images under the projections. -/
@[simp]
theorem prodPointEquiv_apply (x : (prod D E).Point) :
    prodPointEquiv x = ((prodFst D E).mapPoint x, (prodSnd D E).mapPoint x) :=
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

/-- A point of a product of pure Shimura data is special exactly when both of its components are:
the product of two rational subtori is a rational subtorus of the product. -/
theorem isSpecial_prod_iff {x : (prod D E).Point} :
    IsSpecial x ↔ IsSpecial ((prodFst D E).mapPoint x) ∧ IsSpecial ((prodSnd D E).mapPoint x) := by
  refine ⟨fun hx ↦ ⟨hx.mapPoint _, hx.mapPoint _⟩, ?_⟩
  rintro ⟨h₁, h₂⟩
  obtain ⟨P, hP⟩ := (isSpecial_def _).mp h₁
  obtain ⟨Q, hQ⟩ := (isSpecial_def _).mp h₂
  let T : TorusCommHopfAlgCat ℚ :=
    ⟨FiniteTypeCommHopfAlgCat.tensorProduct P.torus.obj Q.torus.obj,
      torusCommHopfAlgProperty.tensorProduct _ _ _ P.torus.property Q.torus.property⟩
  let h : (Fℝ).obj T.obj.obj ⟶ S₀ :=
    (realTensorIso P.torus.obj Q.torus.obj).hom ≫ CommHopfAlgCat.tensorProductDesc P.lift Q.lift
  let p : ofTorus T h ⟶ P.datum :=
    { comap := CommHopfAlgCat.includeLeft P.torus.obj.obj Q.torus.obj.obj
      map_X := (ShimuraData.ConjugacyClass.map_eq_iff_mem_orbit _ (ofTorus.point T h)).mpr <|
        Set.mem_of_eq_of_mem ((congrArg ((Fℝ).map _ ≫ ·) (coe_point_ofTorus T h _)).trans
          ((baseChangeMap_includeLeft_comp_desc P.lift Q.lift).trans
            (coe_point_ofTorus _ _ (ofTorus.point P.torus P.lift)).symm))
          (ofTorus.point P.torus P.lift).property }
  let q : ofTorus T h ⟶ Q.datum :=
    { comap := CommHopfAlgCat.includeRight P.torus.obj.obj Q.torus.obj.obj
      map_X := (ShimuraData.ConjugacyClass.map_eq_iff_mem_orbit _ (ofTorus.point T h)).mpr <|
        Set.mem_of_eq_of_mem ((congrArg ((Fℝ).map _ ≫ ·) (coe_point_ofTorus T h _)).trans
          ((baseChangeMap_includeRight_comp_desc P.lift Q.lift).trans
            (coe_point_ofTorus _ _ (ofTorus.point Q.torus Q.lift)).symm))
          (ofTorus.point Q.torus Q.lift).property }
  have hx : (prodLift (p ≫ P.inclusion) (q ≫ Q.inclusion)).mapPoint (ofTorus.point T h) = x := by
    apply prodPointEquiv.injective
    rw [prodLift_mapPoint, Equiv.apply_symm_apply, comp_mapPoint, comp_mapPoint,
      SpecialPair.inclusion_mapPoint, SpecialPair.inclusion_mapPoint, hP, hQ, prodPointEquiv_apply]
  exact hx ▸ (isSpecial_ofTorus _).mapPoint _

end PureDatum

end

end TauCeti.Shimura
