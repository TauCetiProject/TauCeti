/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.PointsFunctor
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Cotangent
public import TauCeti.LinearAlgebra.BilinearForm.BaseChange
public import TauCeti.LinearAlgebra.SesquilinearForm.IsometryGroup
public import TauCeti.RepresentationTheory.InvariantForm
public import Mathlib.Algebra.Lie.Killing
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Basic
import Mathlib.RingTheory.LocalProperties.Basic

/-!
# Points preserving a bilinear form on the Lie algebra

Let `G` be an affine group over a commutative ring `R` with coordinate Hopf algebra `H` and finite
projective cotangent space, let `𝔤` be its Lie algebra and let `Φ` be a bilinear form on `𝔤`. For
a commutative `R`-algebra `B`, the points `g ∈ G(B)` whose adjoint action on `B ⊗[R] 𝔤` preserves
the `B`-bilinear extension of `Φ` form a subgroup of `G(B)`
(`Derivation.adjointFormStabilizer`), the preimage of the isometry group
`LinearMap.isometryGroup` of that form. It is functorial in `B`
(`Derivation.adjointFormStabilizerMap`, `Derivation.adjointFormStabilizerFunctor`), and membership
can be checked over a larger ring
(`Derivation.mapValue_mem_adjointFormStabilizer_iff_of_injective`) and over the localizations of `B`
at its maximal ideals (`Derivation.mem_adjointFormStabilizer_of_localization_maximal`).

The condition is not implied by invariance of `Φ` under the Lie algebra: that says nothing about
a disconnected group. The Killing form is invariant under all points
(`Derivation.isInvariantForm_killingForm`).
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace Derivation

open TauCeti

variable {R H : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]
  [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]
  {B : Type*} [CommRing B] [Algebra R B]
  {Φ Ψ : LinearMap.BilinForm R (Module.Dual R (Bialgebra.CotangentSpace R H))}

variable (R H B) in
omit [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)] in
/-- The Killing form of the Lie algebra of an affine group, with values in an algebra `B`, is
invariant under the adjoint action of the `B`-valued points. -/
theorem isInvariantForm_killingForm :
    Representation.IsInvariantForm (adjointRepresentation R H B)
      (killingForm B (Derivation R H (Bialgebra.CounitAlgebra R H B))) :=
  Representation.isInvariantForm_iff.mpr fun g x y ↦ by
    rw [← adDerivationLieEquiv_pointInCounitAlgebra, ← adDerivationLieEquiv_pointInCounitAlgebra,
      LieAlgebra.killingForm_of_equiv_apply]

variable (B Φ) in
/-- The points `g ∈ G(B)` whose adjoint action preserves the `B`-bilinear extension of a bilinear
form `Φ` on the Lie algebra of `G`. -/
noncomputable def adjointFormStabilizer : Subgroup (WithConv (H →ₐ[R] B)) :=
  (LinearMap.isometryGroup (Φ.baseChange B)).comap
    (LieEquiv.toLinearEquivMonoidHom.comp (adjointLieAut R H B))

/-- Membership in `Derivation.adjointFormStabilizer`. -/
@[simp]
theorem mem_adjointFormStabilizer_iff {g : WithConv (H →ₐ[R] B)} :
    g ∈ adjointFormStabilizer B Φ ↔ (Φ.baseChange B).IsOrthogonal (adjointLieAut R H B g) := by
  simp [adjointFormStabilizer, LinearMap.IsOrthogonal]

/-- A point preserving `Φ` preserves every multiple of `Φ`. -/
theorem adjointFormStabilizer_le_of_eq_smul {k : R} (h : Ψ = k • Φ) :
    adjointFormStabilizer B Φ ≤ adjointFormStabilizer B Ψ := by
  rw [h, adjointFormStabilizer, adjointFormStabilizer, LinearMap.BilinForm.baseChange_smul]
  exact Subgroup.comap_mono (LinearMap.isometryGroup_le_isometryGroup_smul _ _)

/-- A point preserves `-Φ` exactly when it preserves `Φ`. -/
@[simp]
theorem adjointFormStabilizer_neg :
    adjointFormStabilizer B (-Φ) = adjointFormStabilizer B Φ := by
  simp only [adjointFormStabilizer, LinearMap.BilinForm.baseChange_neg, LinearMap.isometryGroup_neg]

/-- For a commutative group every point preserves every form. -/
@[simp]
theorem adjointFormStabilizer_eq_top_of_isCocomm [Coalgebra.IsCocomm R H] :
    adjointFormStabilizer B Φ = ⊤ :=
  (Subgroup.eq_top_iff' _).2 fun g ↦ mem_adjointFormStabilizer_iff.2 fun u v ↦ by
    rw [adjointLieAut_eq_one_of_isCocomm, one_apply_eq_self, one_apply_eq_self]

/-- **Naturality in the coefficients** of the values of `Φ` after the adjoint action of a point `g`:
the value for the images of `g`, `u` and `v` under `φ` is the image under `φ` of the value for `g`,
`u` and `v`. -/
theorem baseChange_adjointLieAut_mapValue_rTensor {C : Type*} [CommRing C] [Algebra R C]
    (φ : B →ₐ[R] C) (g : WithConv (H →ₐ[R] B))
    (u v : B ⊗[R] Module.Dual R (Bialgebra.CotangentSpace R H)) :
    Φ.baseChange C (adjointLieAut R H C (AlgHom.mapValue φ g) (φ.toLinearMap.rTensor _ u))
        (adjointLieAut R H C (AlgHom.mapValue φ g) (φ.toLinearMap.rTensor _ v)) =
      φ (Φ.baseChange B (adjointLieAut R H B g u) (adjointLieAut R H B g v)) := by
  rw [← rTensor_adjointLieAut, ← rTensor_adjointLieAut,
    LinearMap.BilinForm.baseChange_rTensor_rTensor]

/-- **Change of coefficients** carries points preserving `Φ` to points preserving `Φ`. -/
theorem mapValue_mem_adjointFormStabilizer {C : Type*} [CommRing C] [Algebra R C]
    (φ : B →ₐ[R] C) {g : WithConv (H →ₐ[R] B)} (hg : g ∈ adjointFormStabilizer B Φ) :
    AlgHom.mapValue φ g ∈ adjointFormStabilizer C Φ := by
  rw [mem_adjointFormStabilizer_iff] at hg ⊢
  -- The action on `C ⊗[R] 𝔤` is the `C`-linear extension of its restriction to `1 ⊗ 𝔤`, which is
  -- the image of the action of `g` on `B ⊗[R] 𝔤`.
  let f := (adjointLieAut R H C (AlgHom.mapValue φ g)).toLinearMap.restrictScalars R ∘ₗ
    TensorProduct.mk R C (Module.Dual R (Bialgebra.CotangentSpace R H)) 1
  have hf z : f.liftBaseChange C z = adjointLieAut R H C (AlgHom.mapValue φ g) z :=
    LinearMap.congr_fun (g := (adjointLieAut R H C (AlgHom.mapValue φ g)).toLinearMap)
      (by ext; simp [f]) z
  have key x y : Φ.baseChange C (f x) (f y) = algebraMap R C (Φ x y) := by
    have h z : f z = adjointLieAut R H C (AlgHom.mapValue φ g)
        (φ.toLinearMap.rTensor _ (1 ⊗ₜ z)) := by
      simp [f]
    rw [h, h, baseChange_adjointLieAut_mapValue_rTensor, hg,
      LinearMap.BilinForm.baseChange_one_tmul_one_tmul, AlgHom.commutes]
  intro u v
  simpa only [hf] using Φ.liftBaseChange (Φ.baseChange C) key u v

/-- **Preserving a form descends along injective maps of coefficients**: a point over `B` preserves
`Φ` exactly when its image over a larger ring does. -/
theorem mapValue_mem_adjointFormStabilizer_iff_of_injective {C : Type*} [CommRing C] [Algebra R C]
    {φ : B →ₐ[R] C} (hφ : Function.Injective φ) {g : WithConv (H →ₐ[R] B)} :
    AlgHom.mapValue φ g ∈ adjointFormStabilizer C Φ ↔ g ∈ adjointFormStabilizer B Φ := by
  refine ⟨fun hg ↦ mem_adjointFormStabilizer_iff.2 fun u v ↦ hφ ?_,
    mapValue_mem_adjointFormStabilizer φ⟩
  have h := mem_adjointFormStabilizer_iff.1 hg (φ.toLinearMap.rTensor _ u)
    (φ.toLinearMap.rTensor _ v)
  rwa [baseChange_adjointLieAut_mapValue_rTensor,
    LinearMap.BilinForm.baseChange_rTensor_rTensor] at h

/-- **Preserving a form is a local condition on the coefficients**: a point over `B` preserves `Φ`
if its images over the localizations of `B` at all maximal ideals do. -/
theorem mem_adjointFormStabilizer_of_localization_maximal {g : WithConv (H →ₐ[R] B)}
    (hg : ∀ (J : Ideal B) [J.IsMaximal], AlgHom.mapValue
      (IsScalarTower.toAlgHom R B (Localization.AtPrime J)) g ∈
        adjointFormStabilizer (Localization.AtPrime J) Φ) :
    g ∈ adjointFormStabilizer B Φ := by
  refine mem_adjointFormStabilizer_iff.2 fun u v ↦ sub_eq_zero.1 <|
    eq_zero_of_localization _ fun J _ ↦ ?_
  let φ := IsScalarTower.toAlgHom R B (Localization.AtPrime J)
  have h := mem_adjointFormStabilizer_iff.1 (hg J) (φ.toLinearMap.rTensor _ u)
    (φ.toLinearMap.rTensor _ v)
  rw [baseChange_adjointLieAut_mapValue_rTensor,
    LinearMap.BilinForm.baseChange_rTensor_rTensor] at h
  rw [map_sub, sub_eq_zero]
  exact h

variable (Φ) in
/-- **Change of coefficients** on the points preserving `Φ`, as a group homomorphism. -/
noncomputable def adjointFormStabilizerMap {C : Type*} [CommRing C] [Algebra R C] (φ : B →ₐ[R] C) :
    adjointFormStabilizer B Φ →* adjointFormStabilizer C Φ :=
  ((AlgHom.mapValue φ).comp (adjointFormStabilizer B Φ).subtype).codRestrict _
    fun g ↦ mapValue_mem_adjointFormStabilizer φ g.property

/-- Change of coefficients on the points preserving `Φ` is composition with the algebra map. -/
@[simp]
theorem coe_adjointFormStabilizerMap {C : Type*} [CommRing C] [Algebra R C] (φ : B →ₐ[R] C)
    (g : adjointFormStabilizer B Φ) :
    (adjointFormStabilizerMap Φ φ g : WithConv (H →ₐ[R] C)) = AlgHom.mapValue φ g :=
  (rfl)

/-- The identity of the coefficients induces the identity on the points preserving `Φ`. -/
@[simp]
theorem adjointFormStabilizerMap_id :
    adjointFormStabilizerMap Φ (AlgHom.id R B) = MonoidHom.id (adjointFormStabilizer B Φ) :=
  MonoidHom.ext fun g ↦ Subtype.ext <| by
    rw [coe_adjointFormStabilizerMap, AlgHom.mapValue_id, MonoidHom.id_apply, MonoidHom.id_apply]

/-- Change of coefficients along a composite is the composite of the changes of coefficients. -/
theorem adjointFormStabilizerMap_comp {C D : Type*} [CommRing C] [Algebra R C] [CommRing D]
    [Algebra R D] (ψ : C →ₐ[R] D) (φ : B →ₐ[R] C) :
    adjointFormStabilizerMap Φ (ψ.comp φ) =
      (adjointFormStabilizerMap Φ ψ).comp (adjointFormStabilizerMap Φ φ) :=
  MonoidHom.ext fun g ↦ Subtype.ext <| by
    simp only [coe_adjointFormStabilizerMap, AlgHom.mapValue_comp, MonoidHom.comp_apply]

variable (Φ) in
/-- The group functor of the points preserving `Φ`, on commutative `R`-algebras. -/
-- The body is exposed so that elements of its values unfold to points.
@[expose]
noncomputable def adjointFormStabilizerFunctor : CommAlgCat R ⥤ GrpCat :=
  HopfAlgebra.subgroupFunctor (H := H) (fun B ↦ adjointFormStabilizer B Φ)
    fun f _ hg ↦ mapValue_mem_adjointFormStabilizer f.hom hg

@[simp]
theorem adjointFormStabilizerFunctor_obj (B : CommAlgCat R) :
    (adjointFormStabilizerFunctor Φ).obj B = GrpCat.of (adjointFormStabilizer B Φ) :=
  rfl

/-- The functor of the points preserving `Φ` acts on arrows by change of coefficients. -/
@[simp]
theorem adjointFormStabilizerFunctor_map {B C : CommAlgCat R} (f : B ⟶ C) :
    (adjointFormStabilizerFunctor Φ).map f = GrpCat.ofHom (adjointFormStabilizerMap Φ f.hom) :=
  -- Both sides restrict `AlgHom.mapValue f.hom` to the points preserving `Φ`, by definition; for
  -- the left side this is `HopfAlgebra.subgroupFunctor_map`.
  (rfl)

end Derivation
