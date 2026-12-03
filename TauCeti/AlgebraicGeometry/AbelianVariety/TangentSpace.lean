/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
public import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
public import TauCeti.AlgebraicGeometry.TangentSpace.Basic
public import TauCeti.RingTheory.Ideal.Cotangent.LocalRing

/-!
# The tangent space of an abelian variety at the identity

The identity of an abelian variety `A/K` is a section `Spec K ⟶ A` of its structure morphism, so
the residue field `κ(0)` at the identity point is canonically the ground field; that
identification is `AbelianVariety.zeroResidueFieldRingEquiv`, built in
`TauCeti.AlgebraicGeometry.AbelianVariety.Basic`. It must be made explicit, because `κ(0)` and `K`
are not definitionally equal.

This file uses it to regard the Zariski tangent space at the identity as a vector space over the
ground field, and computes its dimension: it is the dimension of the abelian variety. Indeed `A`
is smooth over `K`, so its local ring at the identity is regular and its cotangent space
`𝔪₀ / 𝔪₀²` has dimension the Krull dimension of that local ring; and since the identity is a closed
point of the integral scheme `A`, locally of finite type over `K`, that local ring has the
dimension of `A`.

## Main declarations

* `AbelianVariety.TangentSpace A` is `T₀A`, the Zariski tangent space at the identity together
  with its `K`-vector-space structure;
* `AbelianVariety.finrank_tangentSpace_eq_finrank_cotangentSpace` computes its dimension as the
  dimension of `𝔪₀ / 𝔪₀²` over `κ(0)`;
* `AbelianVariety.finrank_tangentSpace_eq_dim`: `dim_K T₀A = dim A`;
* `AbelianVariety.tangentSpaceMap` dualizes the local ring `IsLocalRing.cotangentSpaceMap`
  for a homomorphism of abelian varieties, with identity and composition laws
  `AbelianVariety.tangentSpaceMap_id` and `AbelianVariety.tangentSpaceMap_comp`.

For an *affine* group scheme the same tangent space is described in Hopf-algebra terms elsewhere
in the library: `TauCeti.Bialgebra.CotangentSpace` in
`TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent` is the augmentation ideal modulo its square,
and `TauCeti.Algebra.AlgebraicGroup.Tangent.Basic` describes the tangent space at the identity by
counit-valued derivations. The construction here is the scheme-level Zariski tangent space at a
point, which applies to an abelian variety, and no comparison between the two is made.

-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti

namespace AlgebraicGeometry

universe u

namespace AbelianVariety

variable {K : Type u} [Field K]

noncomputable section

/-- The residue field at the identity has dimension one over the ground field, since the
structure map of the `K`-algebra `κ(0)` is the bijection `zeroResidueFieldRingEquiv.symm`. -/
@[simp]
lemma finrank_residueField_stalk_zeroPoint (A : AbelianVariety K) :
    Module.finrank K (IsLocalRing.ResidueField (A.toScheme.presheaf.stalk A.zeroPoint)) = 1 :=
  Module.finrank_of_bijective_algebraMap <| by
    rw [RingHom.algebraMap_toAlgebra]
    exact A.zeroResidueFieldRingEquiv.symm.bijective

/-- The residue field at the identity is a finite-dimensional `K`-vector space. -/
instance finiteDimensional_residueField_stalk_zeroPoint (A : AbelianVariety K) :
    FiniteDimensional K (IsLocalRing.ResidueField (A.toScheme.presheaf.stalk A.zeroPoint)) :=
  .of_finrank_eq_succ (n := 0) A.finrank_residueField_stalk_zeroPoint

/-- The tangent space `T₀A` of an abelian variety at its identity: the Zariski tangent space of
the underlying scheme at `zeroPoint`, carrying the `K`-vector-space structure transported along
`zeroResidueFieldRingEquiv`.

This is a type synonym rather than an abbreviation, so that the residue-field action, the
ground-field action and their scalar tower are declared together on one type — the arrangement
Mathlib recommends, and the reason `Module.compHom` is registered here rather than on the
underlying `Module.Dual`. The equivalence `tangentSpaceLinearEquiv` is the public interface to
the underlying Zariski tangent space. -/
def TangentSpace (A : AbelianVariety K) : Type u :=
  ZariskiTangentSpace A.toScheme A.zeroPoint

instance tangentSpaceAddCommGroup (A : AbelianVariety K) : AddCommGroup A.TangentSpace :=
  inferInstanceAs (AddCommGroup (ZariskiTangentSpace A.toScheme A.zeroPoint))

instance tangentSpaceModuleResidueField (A : AbelianVariety K) :
    Module (IsLocalRing.ResidueField (A.toScheme.presheaf.stalk A.zeroPoint)) A.TangentSpace :=
  inferInstanceAs (Module (IsLocalRing.ResidueField (A.toScheme.presheaf.stalk A.zeroPoint))
    (ZariskiTangentSpace A.toScheme A.zeroPoint))

/-- The canonical residue-field-linear identification of `T₀A` with the underlying Zariski
tangent space. -/
noncomputable def tangentSpaceLinearEquiv (A : AbelianVariety K) :
    A.TangentSpace ≃ₗ[IsLocalRing.ResidueField (A.toScheme.presheaf.stalk A.zeroPoint)]
      ZariskiTangentSpace A.toScheme A.zeroPoint where
  toFun := fun v ↦ v
  invFun := fun v ↦ v
  left_inv := fun _ ↦ rfl
  right_inv := fun _ ↦ rfl
  map_add' := fun _ _ ↦ rfl
  map_smul' := fun _ _ ↦ rfl

/-- The canonical equivalence sends a tangent vector to its underlying Zariski tangent vector. -/
@[simp]
lemma tangentSpaceLinearEquiv_apply (A : AbelianVariety K) (v : A.TangentSpace) :
    HEq (A.tangentSpaceLinearEquiv v) v := by
  unfold tangentSpaceLinearEquiv TangentSpace
  rfl

/-- Evaluate a tangent vector in `T₀A` on a Zariski cotangent vector through the canonical
identification `tangentSpaceLinearEquiv`. -/
noncomputable def tangentSpaceEval (A : AbelianVariety K) (v : A.TangentSpace)
    (m : ZariskiCotangentSpace A.toScheme A.zeroPoint) :
    IsLocalRing.ResidueField (A.toScheme.presheaf.stalk A.zeroPoint) :=
  A.tangentSpaceLinearEquiv v m

/-- Evaluation in `T₀A` is application of the underlying Zariski tangent vector. -/
@[simp]
lemma tangentSpaceEval_apply (A : AbelianVariety K) (v : A.TangentSpace)
    (m : ZariskiCotangentSpace A.toScheme A.zeroPoint) :
    A.tangentSpaceEval v m = A.tangentSpaceLinearEquiv v m :=
  by rw [tangentSpaceEval]

/-- Restrict scalars on `T₀A` from `κ(0)` to `K` along the canonical residue-field
equivalence. -/
instance tangentSpaceModule (A : AbelianVariety K) : Module K A.TangentSpace :=
  Module.compHom A.TangentSpace A.zeroResidueFieldRingEquiv.symm.toRingHom

/-- The ground-field action, the residue-field action, and the tangent-space action form the
expected scalar tower. -/
instance isScalarTower_tangentSpace (A : AbelianVariety K) : IsScalarTower K
    (IsLocalRing.ResidueField (A.toScheme.presheaf.stalk A.zeroPoint)) A.TangentSpace :=
  IsScalarTower.of_compHom K _ _

/-- Ground-field scalar multiplication on `T₀A` is restriction of the residue-field action.

Not a simp lemma: with `algebraMap_zeroResidueField` the right-hand side is the ground-field
scalar `algebraMap K κ(0) k • v`, which Mathlib's `algebraMap_smul` rewrites back to the left-hand
side. -/
lemma tangentSpace_smul_def (A : AbelianVariety K) (k : K) (v : A.TangentSpace) :
    k • v = A.zeroResidueFieldRingEquiv.symm k • v :=
  (rfl)

/-- The tangent space is finite-dimensional over the residue field, since the underlying Zariski
tangent space is. -/
instance finiteDimensional_tangentSpace_residueField (A : AbelianVariety K) :
    FiniteDimensional (IsLocalRing.ResidueField (A.toScheme.presheaf.stalk A.zeroPoint))
      A.TangentSpace :=
  Module.Finite.equiv A.tangentSpaceLinearEquiv.symm

/-- The tangent space of an abelian variety is finite-dimensional over the ground field. -/
instance finiteDimensional_tangentSpace (A : AbelianVariety K) :
    FiniteDimensional K A.TangentSpace :=
  Module.Finite.trans
    (IsLocalRing.ResidueField (A.toScheme.presheaf.stalk A.zeroPoint)) A.TangentSpace

/-- The residue-field dimension of `T₀A` is that of the underlying Zariski tangent space: the
type synonym carries exactly the residue-field structure of the latter. -/
lemma finrank_residueField_tangentSpace (A : AbelianVariety K) :
    Module.finrank (IsLocalRing.ResidueField (A.toScheme.presheaf.stalk A.zeroPoint))
        A.TangentSpace =
      Module.finrank (IsLocalRing.ResidueField (A.toScheme.presheaf.stalk A.zeroPoint))
        (ZariskiTangentSpace A.toScheme A.zeroPoint) :=
  A.tangentSpaceLinearEquiv.finrank_eq

/-- Computing the dimension of `T₀A` over `K` is the same as computing it over the canonically
identified residue field `κ(0)`. -/
lemma finrank_tangentSpace_eq_finrank_residueField_tangentSpace (A : AbelianVariety K) :
    Module.finrank K A.TangentSpace =
      Module.finrank (IsLocalRing.ResidueField (A.toScheme.presheaf.stalk A.zeroPoint))
        A.TangentSpace := by
  have h := Module.finrank_mul_finrank K
    (IsLocalRing.ResidueField (A.toScheme.presheaf.stalk A.zeroPoint)) A.TangentSpace
  simpa only [finrank_residueField_stalk_zeroPoint A, Nat.one_mul] using h.symm

/-- The dimension of the tangent space of an abelian variety over `K` is the dimension of the
cotangent space `𝔪₀ / 𝔪₀²` over `κ(0)`. -/
lemma finrank_tangentSpace_eq_finrank_cotangentSpace (A : AbelianVariety K) :
    Module.finrank K A.TangentSpace =
      Module.finrank (IsLocalRing.ResidueField (A.toScheme.presheaf.stalk A.zeroPoint))
        (ZariskiCotangentSpace A.toScheme A.zeroPoint) := by
  rw [finrank_tangentSpace_eq_finrank_residueField_tangentSpace,
    finrank_residueField_tangentSpace, Subspace.dual_finrank_eq]

/-- The tangent space of an abelian variety at the identity has dimension the dimension of the
abelian variety. -/
@[simp]
theorem finrank_tangentSpace_eq_dim (A : AbelianVariety K) :
    (Module.finrank K A.TangentSpace : WithBot ℕ∞) = A.dim := by
  have := isRegularLocalRing_stalk_of_smooth A.toOver.hom A.zeroPoint
  rw [finrank_tangentSpace_eq_finrank_cotangentSpace,
    (IsRegularLocalRing.iff_finrank_cotangentSpace _).mp this,
    ringKrullDim_stalk_eq_topologicalKrullDim_of_isClosed A.toOver.hom
      A.isClosed_singleton_zeroPoint]

end

/-- A homomorphism of abelian varieties sends the identity point to the identity point. -/
@[simp]
lemma Hom.toSchemeHom_zeroPoint {A B : AbelianVariety K} (f : A ⟶ B) :
    (Hom.toSchemeHom f) A.zeroPoint = B.zeroPoint := by
  have h : A.zeroSection ≫ (Hom.toSchemeHom f) = B.zeroSection :=
    congrArg Over.Hom.left (Hom.one_hom f)
  rw [A.zeroPoint_def, B.zeroPoint_def]
  exact (Scheme.Hom.comp_apply A.zeroSection (Hom.toSchemeHom f)
    (IsLocalRing.closedPoint K)).symm.trans (congrArg
      (fun s : Spec (.of K) ⟶ B.toScheme ↦ s (IsLocalRing.closedPoint K)) h)

/-- Pull back germs at the identity along an abelian variety homomorphism `f`. -/
noncomputable def Hom.stalkMapZeroPoint {A B : AbelianVariety K} (f : A ⟶ B) :
    B.toScheme.presheaf.stalk B.zeroPoint ⟶ A.toScheme.presheaf.stalk A.zeroPoint :=
  (B.toScheme.presheaf.stalkCongr (.of_eq (Hom.toSchemeHom_zeroPoint f).symm)).hom ≫
    (Hom.toSchemeHom f).stalkMap A.zeroPoint

/-- `stalkMapZeroPoint` is the pullback on stalks after identifying the image of the identity.
This is not a simp rule, so that the identity and composition rules can simplify pullbacks
without exposing the point transport. -/
lemma Hom.stalkMapZeroPoint_eq_stalkCongr_comp {A B : AbelianVariety K} (f : A ⟶ B) :
    Hom.stalkMapZeroPoint f =
      (B.toScheme.presheaf.stalkCongr (.of_eq (Hom.toSchemeHom_zeroPoint f).symm)).hom ≫
        (Hom.toSchemeHom f).stalkMap A.zeroPoint := by
  rw [Hom.stalkMapZeroPoint]

/-- Pullback at the identity is a local ring homomorphism. -/
instance Hom.isLocalHom_stalkMapZeroPoint {A B : AbelianVariety K} (f : A ⟶ B) :
    IsLocalHom (Hom.stalkMapZeroPoint f).hom := by
  rw [Hom.stalkMapZeroPoint_eq_stalkCongr_comp]
  infer_instance

/-- Pullback along the identity leaves germs at the identity unchanged. -/
@[simp]
lemma Hom.stalkMapZeroPoint_id (A : AbelianVariety K) : Hom.stalkMapZeroPoint (𝟙 A) = 𝟙 _ := by
  rw [Hom.stalkMapZeroPoint_eq_stalkCongr_comp,
    Scheme.Hom.stalkMap_congr_hom _ _ (Hom.toSchemeHom_id A),
    Scheme.Hom.stalkMap_id]
  simp only [TopCat.Presheaf.stalkCongr_hom]
  exact (TopCat.Presheaf.stalkSpecializes_comp_assoc _ _ _ _).trans
    ((congrArg (fun k ↦ k ≫ 𝟙 _) (TopCat.Presheaf.stalkSpecializes_refl _ _)).trans
      (Category.id_comp _))

/-- Pullback on the stalks at the identity reverses composition. -/
@[simp]
lemma Hom.stalkMapZeroPoint_comp {A B C : AbelianVariety K} (f : A ⟶ B) (g : B ⟶ C) :
    Hom.stalkMapZeroPoint (f ≫ g) = Hom.stalkMapZeroPoint g ≫ (Hom.stalkMapZeroPoint f) := by
  simp only [Hom.stalkMapZeroPoint_eq_stalkCongr_comp]
  rw [Scheme.Hom.stalkMap_congr_hom _ _ (Hom.toSchemeHom_comp f g), Scheme.Hom.stalkMap_comp]
  simp only [TopCat.Presheaf.stalkCongr_hom, Category.assoc]
  rw [← Scheme.Hom.stalkSpecializes_stalkMap_assoc (Hom.toSchemeHom g) _ _
    (Hom.toSchemeHom_zeroPoint f).ge]
  exact (TopCat.Presheaf.stalkSpecializes_comp_assoc _ _ _ _).trans
    (TopCat.Presheaf.stalkSpecializes_comp_assoc _ _ _ _).symm

/-- `stalkMapZeroPoint f` followed by evaluation along the source zero section is evaluation
along the target zero section, with the stalks identified by `zeroPoint_def`. -/
lemma Hom.stalkMapZeroPoint_stalkClosedPointTo {A B : AbelianVariety K} (f : A ⟶ B) :
    Hom.stalkMapZeroPoint f ≫
        (A.toScheme.presheaf.stalkCongr (.of_eq A.zeroPoint_def)).hom ≫
        Scheme.stalkClosedPointTo A.zeroSection =
      (B.toScheme.presheaf.stalkCongr (.of_eq B.zeroPoint_def)).hom ≫
        Scheme.stalkClosedPointTo B.zeroSection := by
  have h : B.zeroSection = A.zeroSection ≫ (Hom.toSchemeHom f) :=
    (congrArg Over.Hom.left (Hom.one_hom f)).symm
  simp only [Hom.stalkMapZeroPoint_eq_stalkCongr_comp, Scheme.stalkClosedPointTo]
  let p : Spec (CommRingCat.of K) := IsLocalRing.closedPoint (CommRingCat.of K)
  rw [Scheme.Hom.stalkMap_congr_hom _ _ h p, Scheme.Hom.stalkMap_comp]
  simp only [Category.assoc]
  rw [Scheme.Hom.stalkMap_congr_assoc _ _ rfl A.zeroPoint (A.zeroSection p) A.zeroPoint_def]
  simp only [TopCat.Presheaf.stalkCongr_hom]
  exact (TopCat.Presheaf.stalkSpecializes_comp_assoc _ _ _ _).trans
    (TopCat.Presheaf.stalkSpecializes_comp_assoc _ _ _ _).symm

/-- The residue of a stalk element at the zero point evaluates along the zero section. -/
lemma zeroResidueFieldRingEquiv_residue (D : AbelianVariety K)
    (a : D.toScheme.presheaf.stalk D.zeroPoint) :
    D.zeroResidueFieldRingEquiv (IsLocalRing.residue _ a) =
      ((D.toScheme.presheaf.stalkCongr (.of_eq D.zeroPoint_def)).hom ≫
        Scheme.stalkClosedPointTo D.zeroSection) a := by
  have transport {x y : D.toScheme} (h : x = y) (b : D.toScheme.presheaf.stalk x) :
      (h ▸ IsLocalRing.residue (D.toScheme.presheaf.stalk x) b) =
        IsLocalRing.residue (D.toScheme.presheaf.stalk y)
          ((D.toScheme.presheaf.stalkCongr (.of_eq h)).hom b) := by
    subst y
    simp
  rw [zeroResidueFieldRingEquiv_apply]
  refine (congrArg (fun z ↦ D.toScheme.descResidueField
    (Scheme.stalkClosedPointTo D.zeroSection) z) (transport D.zeroPoint_def a)).trans ?_
  exact congrArg (fun F ↦ F ((D.toScheme.presheaf.stalkCongr (.of_eq D.zeroPoint_def)).hom a))
    (Scheme.residue_descResidueField (Scheme.stalkClosedPointTo D.zeroSection))

/-- Under `zeroResidueFieldRingEquiv`, the residue field map induced by `stalkMapZeroPoint f`
is the identity on the ground field `K`. -/
lemma Hom.zeroResidueFieldRingEquiv_map {A B : AbelianVariety K} (f : A ⟶ B)
    (r : IsLocalRing.ResidueField (B.toScheme.presheaf.stalk B.zeroPoint)) :
    A.zeroResidueFieldRingEquiv (IsLocalRing.ResidueField.map (Hom.stalkMapZeroPoint f).hom r) =
      B.zeroResidueFieldRingEquiv r := by
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective r
  rw [IsLocalRing.ResidueField.map_residue]
  rw [zeroResidueFieldRingEquiv_residue, zeroResidueFieldRingEquiv_residue]
  simpa only [ConcreteCategory.comp_apply] using
    congrArg (fun (F : _ ⟶ CommRingCat.of K) ↦ F x) (Hom.stalkMapZeroPoint_stalkClosedPointTo f)

/-- The differential on `TangentSpace` of an abelian variety homomorphism at the identity.
It is dual to `IsLocalRing.cotangentSpaceMap` for `Hom.stalkMapZeroPoint f`, with the residue
fields identified with `K` by `zeroResidueFieldRingEquiv`. -/
noncomputable def tangentSpaceMap {A B : AbelianVariety K} (f : A ⟶ B) :
    A.TangentSpace →ₗ[K] B.TangentSpace where
  toFun v := B.tangentSpaceLinearEquiv.symm
    { toFun := fun m ↦ B.zeroResidueFieldRingEquiv.symm
        (A.zeroResidueFieldRingEquiv (A.tangentSpaceEval v
          (IsLocalRing.cotangentSpaceMap (Hom.stalkMapZeroPoint f).hom m)))
      map_add' := fun x y ↦ by simp only [tangentSpaceEval_apply, map_add]
      map_smul' := fun r m ↦ by
        simp only [tangentSpaceEval_apply, LinearMap.map_smulₛₗ, smul_eq_mul,
          RingHom.id_apply, map_mul, Hom.zeroResidueFieldRingEquiv_map f,
          RingEquiv.symm_apply_apply] }
  map_add' := fun v w ↦ by
    apply B.tangentSpaceLinearEquiv.injective
    refine LinearMap.ext fun m ↦ ?_
    simp only [LinearEquiv.apply_symm_apply, map_add, LinearMap.add_apply, LinearMap.coe_mk,
      AddHom.coe_mk, tangentSpaceEval_apply]
  map_smul' := fun k v ↦ by
    apply B.tangentSpaceLinearEquiv.injective
    refine LinearMap.ext fun m ↦ ?_
    simp only [tangentSpace_smul_def, LinearEquiv.apply_symm_apply, LinearEquiv.map_smul,
      LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, tangentSpaceEval_apply,
      smul_eq_mul, map_mul, RingEquiv.apply_symm_apply, RingHom.id_apply]

/-- Evaluate the differential by pulling back the cotangent vector and identifying both
residue fields with `K`. -/
@[simp]
lemma tangentSpaceMap_apply {A B : AbelianVariety K} (f : A ⟶ B)
    (v : A.TangentSpace) (m : ZariskiCotangentSpace B.toScheme B.zeroPoint) :
    B.tangentSpaceLinearEquiv (tangentSpaceMap f v) m =
      B.zeroResidueFieldRingEquiv.symm (A.zeroResidueFieldRingEquiv
        (A.tangentSpaceLinearEquiv v
          (IsLocalRing.cotangentSpaceMap (Hom.stalkMapZeroPoint f).hom m))) := by
  exact congrArg (fun w : ZariskiTangentSpace B.toScheme B.zeroPoint ↦ w m)
    (B.tangentSpaceLinearEquiv.apply_symm_apply _)

/-- The differential of the identity is the identity on the tangent space. -/
@[simp]
lemma tangentSpaceMap_id (A : AbelianVariety K) : tangentSpaceMap (𝟙 A) = LinearMap.id := by
  refine LinearMap.ext fun v ↦ A.tangentSpaceLinearEquiv.injective (LinearMap.ext fun m ↦ ?_)
  simp only [LinearMap.id_apply, tangentSpaceMap_apply,
    RingEquiv.symm_apply_apply]
  congr 1
  exact (IsLocalRing.cotangentSpaceMap_congr_apply
    (congrArg CommRingCat.Hom.hom (Hom.stalkMapZeroPoint_id A)) m).trans
    (IsLocalRing.cotangentSpaceMap_id_apply m)

/-- The differential of a composite is the composite of the differentials. -/
@[simp]
lemma tangentSpaceMap_comp {A B C : AbelianVariety K} (f : A ⟶ B) (g : B ⟶ C) :
    tangentSpaceMap (f ≫ g) = (tangentSpaceMap g).comp (tangentSpaceMap f) := by
  refine LinearMap.ext fun v ↦ C.tangentSpaceLinearEquiv.injective (LinearMap.ext fun m ↦ ?_)
  simp only [LinearMap.comp_apply, tangentSpaceMap_apply,
    RingEquiv.apply_symm_apply]
  have h : IsLocalRing.cotangentSpaceMap (Hom.stalkMapZeroPoint (f ≫ g)).hom m =
      IsLocalRing.cotangentSpaceMap (Hom.stalkMapZeroPoint f).hom
        (IsLocalRing.cotangentSpaceMap (Hom.stalkMapZeroPoint g).hom m) :=
    (IsLocalRing.cotangentSpaceMap_congr_apply
      (congrArg CommRingCat.Hom.hom (Hom.stalkMapZeroPoint_comp f g)) m).trans
      (IsLocalRing.cotangentSpaceMap_comp_apply
        (Hom.stalkMapZeroPoint f).hom (Hom.stalkMapZeroPoint g).hom m)
  rw [h]

end AbelianVariety

end AlgebraicGeometry

end TauCeti
