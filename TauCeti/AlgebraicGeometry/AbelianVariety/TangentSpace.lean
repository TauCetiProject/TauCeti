/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
public import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
public import TauCeti.AlgebraicGeometry.TangentSpace.Map
import TauCeti.AlgebraicGeometry.RationalPoint.ResidueField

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
* `AbelianVariety.tangentSpaceEquivDual`: `T₀A` is the `K`-dual of `𝔪₀ / 𝔪₀²`;
* `AbelianVariety.tangentSpaceMap` is the tangent map `Scheme.Hom.tangentMap` at the identity
  for a homomorphism of abelian varieties, with identity and composition laws
  `AbelianVariety.tangentSpaceMap_id` and `AbelianVariety.tangentSpaceMap_comp`;
* `AbelianVariety.tangentSpaceMap_injective`: a homomorphism that is surjective on stalks, such as
  a closed immersion, has injective differential.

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

/-- The structure map of `κ(0)` as a `K`-algebra, for the abelian variety `A` as a scheme over
`Spec K`, is the inverse of `zeroResidueFieldRingEquiv`. -/
@[simp]
lemma algebraMap_zeroResidueField (A : AbelianVariety K) (k : K) :
    algebraMap K (IsLocalRing.ResidueField (A.toScheme.presheaf.stalk A.zeroPoint)) k =
      A.zeroResidueFieldRingEquiv.symm k := by
  have h (y : A.toScheme) (e : A.zeroPoint = y) :
      (e ▸ algebraMap K (IsLocalRing.ResidueField (A.toScheme.presheaf.stalk A.zeroPoint)) k :
        IsLocalRing.ResidueField (A.toScheme.presheaf.stalk y)) = algebraMap K _ k := by
    subst e
    rfl
  rw [RingEquiv.eq_symm_apply, zeroResidueFieldRingEquiv_apply]
  refine (congrArg _ (h _ A.zeroPoint_def)).trans ?_
  rw [← residueFieldRingEquivOfSection_apply A.zeroSection_comp_toOver_hom]
  exact (RingEquiv.eq_symm_apply _).mp
    (Scheme.algebraMap_residueField_eq_residueFieldRingEquivOfSection_symm
      A.zeroSection_comp_toOver_hom k)

/-- The structure map `K → κ(0)` is bijective: the residue field at the identity is `K`. -/
lemma algebraMap_zeroResidueField_bijective (A : AbelianVariety K) : Function.Bijective
    (algebraMap K (IsLocalRing.ResidueField (A.toScheme.presheaf.stalk A.zeroPoint))) :=
  ⟨(algebraMap K _).injective, (Scheme.algebraMap_residueField_surjective_iff K _ _).mp
    (Scheme.algebraMap_residueField_bijective_of_section A.zeroSection_comp_toOver_hom
      A.zeroPoint_def.symm).surjective⟩

/-- The residue field at the identity has dimension one over the ground field, since the
structure map of the `K`-algebra `κ(0)` is bijective. -/
@[simp]
lemma finrank_residueField_stalk_zeroPoint (A : AbelianVariety K) :
    Module.finrank K (IsLocalRing.ResidueField (A.toScheme.presheaf.stalk A.zeroPoint)) = 1 :=
  Module.finrank_of_bijective_algebraMap A.algebraMap_zeroResidueField_bijective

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

/-- Restrict scalars on `T₀A` from `κ(0)` to `K`. -/
instance tangentSpaceModule (A : AbelianVariety K) : Module K A.TangentSpace :=
  Module.compHom A.TangentSpace
    (algebraMap K (IsLocalRing.ResidueField (A.toScheme.presheaf.stalk A.zeroPoint)))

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
    k • v = A.zeroResidueFieldRingEquiv.symm k • v := by
  rw [← algebraMap_zeroResidueField, algebraMap_smul]

/-- The tangent space `T₀A` is the `K`-dual of the cotangent space at the identity, because the
residue field there is `K`. -/
def tangentSpaceEquivDual (A : AbelianVariety K) :
    A.TangentSpace ≃ₗ[K] Module.Dual K (ZariskiCotangentSpace A.toScheme A.zeroPoint) :=
  A.tangentSpaceLinearEquiv.restrictScalars K ≪≫ₗ
    zariskiTangentSpaceEquivDual A.algebraMap_zeroResidueField_bijective.surjective

/-- The functional over `K` of a tangent vector is its functional over `κ(0)`, with values
identified with `K` by `zeroResidueFieldRingEquiv`. -/
@[simp]
lemma tangentSpaceEquivDual_apply (A : AbelianVariety K) (v : A.TangentSpace)
    (m : ZariskiCotangentSpace A.toScheme A.zeroPoint) :
    A.tangentSpaceEquivDual v m = A.zeroResidueFieldRingEquiv (A.tangentSpaceLinearEquiv v m) := by
  rw [← RingEquiv.symm_apply_eq, ← algebraMap_zeroResidueField, tangentSpaceEquivDual,
    LinearEquiv.trans_apply, algebraMap_zariskiTangentSpaceEquivDual_apply,
    LinearEquiv.restrictScalars_apply]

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

/-- The dimension of an abelian variety is nonnegative. -/
theorem dim_nonneg (A : AbelianVariety K) : 0 ≤ A.dim := by
  rw [← finrank_tangentSpace_eq_dim]
  exact_mod_cast Nat.zero_le _

end

/-- The differential on `TangentSpace` of an abelian variety homomorphism at the identity: the
tangent map `Scheme.Hom.tangentMap` of the underlying morphism over `Spec K`, with the tangent
spaces identified with the `K`-duals of the cotangent spaces by `tangentSpaceEquivDual`. -/
noncomputable def tangentSpaceMap {A B : AbelianVariety K} (f : A ⟶ B) :
    A.TangentSpace →ₗ[K] B.TangentSpace :=
  B.tangentSpaceEquivDual.symm ∘ₗ
    (Hom.toSchemeHom f).tangentMap K (toSchemeHom_zeroPoint f) ∘ₗ A.tangentSpaceEquivDual

/-- Under `tangentSpaceEquivDual`, the differential is the tangent map of schemes over `Spec K`. -/
lemma tangentSpaceEquivDual_tangentSpaceMap {A B : AbelianVariety K} (f : A ⟶ B)
    (v : A.TangentSpace) :
    B.tangentSpaceEquivDual (tangentSpaceMap f v) =
      (Hom.toSchemeHom f).tangentMap K (toSchemeHom_zeroPoint f) (A.tangentSpaceEquivDual v) := by
  simp only [tangentSpaceMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply]

/-- Evaluate the differential by pulling back the cotangent vector and identifying both
residue fields with `K`. -/
@[simp]
lemma tangentSpaceMap_apply {A B : AbelianVariety K} (f : A ⟶ B)
    (v : A.TangentSpace) (m : ZariskiCotangentSpace B.toScheme B.zeroPoint) :
    B.tangentSpaceLinearEquiv (tangentSpaceMap f v) m =
      B.zeroResidueFieldRingEquiv.symm (A.zeroResidueFieldRingEquiv
        (A.tangentSpaceLinearEquiv v
          (IsLocalRing.cotangentSpaceMap (stalkMapZeroPoint f).hom m))) := by
  rw [RingEquiv.eq_symm_apply, ← tangentSpaceEquivDual_apply, tangentSpaceEquivDual_tangentSpaceMap,
    Scheme.Hom.tangentMap_eq_dualMap, LinearMap.dualMap_apply, tangentSpaceEquivDual_apply,
    AlgHom.coe_cotangentSpaceMap]
  congr 2
  refine IsLocalRing.cotangentSpaceMap_congr_apply ?_ m
  rw [Scheme.Hom.toRingHom_stalkAlgHom, stalkMapZeroPoint_eq_stalkCongr_comp,
    TopCat.Presheaf.stalkCongr_hom]

/-- The differential of the identity is the identity on the tangent space. -/
@[simp]
lemma tangentSpaceMap_id (A : AbelianVariety K) : tangentSpaceMap (𝟙 A) = LinearMap.id := by
  refine LinearMap.ext fun v ↦ A.tangentSpaceEquivDual.injective ?_
  simp only [tangentSpaceEquivDual_tangentSpaceMap, Hom.toSchemeHom_id, Scheme.Hom.tangentMap_id,
    LinearMap.id_apply]

/-- The differential of a composite is the composite of the differentials. -/
@[simp]
lemma tangentSpaceMap_comp {A B C : AbelianVariety K} (f : A ⟶ B) (g : B ⟶ C) :
    tangentSpaceMap (f ≫ g) = (tangentSpaceMap g).comp (tangentSpaceMap f) := by
  refine LinearMap.ext fun v ↦ C.tangentSpaceEquivDual.injective ?_
  simp only [LinearMap.comp_apply, tangentSpaceEquivDual_tangentSpaceMap, Hom.toSchemeHom_comp,
    Scheme.Hom.tangentMap_comp K _ _ (toSchemeHom_zeroPoint f) (toSchemeHom_zeroPoint g)]

/-- The differential of a composite, applied to a tangent vector. -/
lemma tangentSpaceMap_comp_apply {A B C : AbelianVariety K} (f : A ⟶ B) (g : B ⟶ C)
    (v : A.TangentSpace) : tangentSpaceMap (f ≫ g) v = tangentSpaceMap g (tangentSpaceMap f v) := by
  rw [tangentSpaceMap_comp, LinearMap.comp_apply]

/-- A homomorphism that is surjective on stalks, such as a closed immersion, has injective
differential at the identity. -/
theorem tangentSpaceMap_injective {A B : AbelianVariety K} (f : A ⟶ B)
    [SurjectiveOnStalks (Hom.toSchemeHom f)] : Function.Injective (tangentSpaceMap f) := by
  refine .of_comp (f := B.tangentSpaceEquivDual) ?_
  rw [show B.tangentSpaceEquivDual ∘ tangentSpaceMap f = _ from
    funext (tangentSpaceEquivDual_tangentSpaceMap f)]
  exact ((Hom.toSchemeHom f).tangentMap_injective K (toSchemeHom_zeroPoint f)
    ((Hom.toSchemeHom f).stalkMap_surjective A.zeroPoint)).comp A.tangentSpaceEquivDual.injective

end AbelianVariety

end AlgebraicGeometry

end TauCeti
