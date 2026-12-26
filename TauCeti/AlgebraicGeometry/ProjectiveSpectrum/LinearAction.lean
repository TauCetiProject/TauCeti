/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.BaseChange
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra.Basic
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Semilinear
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.Topology.Algebra.ConstMulAction
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Rescaling

/-!
# Linear actions on the projective spectrum of a symmetric algebra

A semilinear equivalence `V ≃ₛₗ[σ] W` induces a contravariant isomorphism of projective spectra
`LinearEquiv.symmetricAlgebraMapIsoₛₗ` over `Spec σ`
(`LinearEquiv.symmetricAlgebraMapIsoₛₗ_hom_toSpecCoeff`). More generally, any semilinear map whose
graded map covers the irrelevant ideal induces a morphism over `Spec σ`
(`LinearMap.map_symmetricAlgebraGradedMapₛₗ_toSpecCoeff`).
It uses `Proj.mapIso` with the maps `LinearMap.symmetricAlgebraGradedMapₛₗ` of the equivalence and
its inverse. The linear isomorphism `symmetricAlgebraMapIso` is the case where `σ` is the
identity.

Applying the linear construction to inverse equivalences gives a homomorphism into scheme
automorphisms and hence, for any linear group action, an action by continuous translations.
These are the translations used in studying projective orbits and homogeneous spaces.
A unit scalar acts trivially, as a scheme automorphism and not merely on points
(`Proj.symmetricAlgebraAut_smulOfUnit`).

The convention here is `Proj(Sym M)`: `M` is the module of linear homogeneous coordinates.
For the projective space of lines in a finite locally free module `V`, take `M = V∨`
and the contragredient representation. No finite generation or freeness is needed here.
The point action is selected explicitly, since a scheme can admit many linear actions.
This file constructs individual scheme automorphisms; it does not construct a morphism
from a product of schemes representing a family of translations.

## References

* J. S. Milne, *Algebraic Groups* (2017), §§7.d–7.f, projective representations and orbits.
-/

public section

open CategoryTheory
open TauCeti.SymmetricAlgebra

namespace AlgebraicGeometry.Proj

universe u v

variable (R : Type u) [CommRing R]
variable {M N P : Type u} [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P]

section Semilinear

variable {A B : Type u} [CommRing A] [CommRing B]
  {V W : Type u} [AddCommMonoid V] [Module A V] [AddCommMonoid W] [Module B W]
  {σ : A →+* B} {τ : B →+* A} [RingHomInvPair σ τ] [RingHomInvPair τ σ]
  (e : V ≃ₛₗ[σ] W)

/-- The projective morphism induced by a semilinear map whose graded map covers the irrelevant
ideal lies over the map of spectra induced by the scalar homomorphism. -/
@[reassoc]
theorem _root_.LinearMap.map_symmetricAlgebraGradedMapₛₗ_toSpecCoeff (f : V →ₛₗ[σ] W)
    (hf : HomogeneousIdeal.irrelevant (homogeneousSubmodule B W) ≤
      (HomogeneousIdeal.irrelevant (homogeneousSubmodule A V)).map f.symmetricAlgebraGradedMapₛₗ) :
    map f.symmetricAlgebraGradedMapₛₗ hf ≫ toSpecCoeff (homogeneousSubmodule A V) =
      toSpecCoeff (homogeneousSubmodule B W) ≫ Spec.map (CommRingCat.ofHom σ) := by
  simp only [toSpecCoeff_def, map_toSpecZero_assoc, Category.assoc, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, f.symmetricAlgebraGradedMapₛₗ_gradedZeroRingHom_comp_algebraMap]

/-- The graded map of a semilinear equivalence covers the irrelevant ideal. -/
theorem _root_.LinearEquiv.irrelevant_le_map_symmetricAlgebraGradedMapₛₗ :
    HomogeneousIdeal.irrelevant (homogeneousSubmodule B W) ≤
      (HomogeneousIdeal.irrelevant (homogeneousSubmodule A V)).map
        e.toLinearMap.symmetricAlgebraGradedMapₛₗ :=
  HomogeneousIdeal.irrelevant_le_map_of_surjective _
    e.symmetricAlgebraGradedMapₛₗ_symm_rightInverse.surjective

/-- A semilinear equivalence induces an isomorphism of projective spectra over the
corresponding change of scalars. -/
noncomputable def _root_.LinearEquiv.symmetricAlgebraMapIsoₛₗ :
    Proj (homogeneousSubmodule B W) ≅ Proj (homogeneousSubmodule A V) :=
  mapIso e.toLinearMap.symmetricAlgebraGradedMapₛₗ e.symm.toLinearMap.symmetricAlgebraGradedMapₛₗ
    e.symmetricAlgebraGradedMapₛₗ_symm_rightInverse e.symmetricAlgebraGradedMapₛₗ_symm_leftInverse

/-- The projective map is induced by the graded map of the semilinear equivalence. -/
@[simp] theorem _root_.LinearEquiv.symmetricAlgebraMapIsoₛₗ_hom :
    e.symmetricAlgebraMapIsoₛₗ.hom = map e.toLinearMap.symmetricAlgebraGradedMapₛₗ
      e.irrelevant_le_map_symmetricAlgebraGradedMapₛₗ := by
  rw [LinearEquiv.symmetricAlgebraMapIsoₛₗ, mapIso_hom]

/-- The inverse projective map is induced by the inverse semilinear equivalence. -/
@[simp] theorem _root_.LinearEquiv.symmetricAlgebraMapIsoₛₗ_inv :
    e.symmetricAlgebraMapIsoₛₗ.inv = map e.symm.toLinearMap.symmetricAlgebraGradedMapₛₗ
      e.symm.irrelevant_le_map_symmetricAlgebraGradedMapₛₗ := by
  rw [LinearEquiv.symmetricAlgebraMapIsoₛₗ, mapIso_inv]

/-- The projective map lies over the map of spectra induced by the scalar homomorphism. -/
-- Preserve the coefficient square before simplifying the isomorphism to `Proj.map`.
@[reassoc (attr := simp↓)]
theorem _root_.LinearEquiv.symmetricAlgebraMapIsoₛₗ_hom_toSpecCoeff :
    e.symmetricAlgebraMapIsoₛₗ.hom ≫ toSpecCoeff (homogeneousSubmodule A V) =
      toSpecCoeff (homogeneousSubmodule B W) ≫ Spec.map (CommRingCat.ofHom σ) := by
  rw [LinearEquiv.symmetricAlgebraMapIsoₛₗ_hom]
  exact e.toLinearMap.map_symmetricAlgebraGradedMapₛₗ_toSpecCoeff _

end Semilinear

/-- A linear equivalence induces a contravariant isomorphism of projective spectra of
symmetric algebras. -/
noncomputable def symmetricAlgebraMapIso (e : M ≃ₗ[R] N) :
    Proj (homogeneousSubmodule R N) ≅ Proj (homogeneousSubmodule R M) :=
  e.symmetricAlgebraMapIsoₛₗ

/-- The forward projective map pulls coordinates back by the given linear equivalence. -/
@[simp]
theorem symmetricAlgebraMapIso_hom (e : M ≃ₗ[R] N) :
    (symmetricAlgebraMapIso R e).hom =
      map (SymmetricAlgebra.gradedMap R e.toLinearMap)
        (HomogeneousIdeal.irrelevant_le_map_of_surjective _
          (SymmetricAlgebra.gradedMap_surjective R e.toLinearMap e.surjective)) := by
  simp only [symmetricAlgebraMapIso, LinearEquiv.symmetricAlgebraMapIsoₛₗ_hom,
    LinearMap.symmetricAlgebraGradedMapₛₗ_eq_gradedMap]

/-- The inverse projective map pulls coordinates back by the inverse linear equivalence. -/
@[simp]
theorem symmetricAlgebraMapIso_inv (e : M ≃ₗ[R] N) :
    (symmetricAlgebraMapIso R e).inv =
      map (SymmetricAlgebra.gradedMap R e.symm.toLinearMap)
        (HomogeneousIdeal.irrelevant_le_map_of_surjective _
          (SymmetricAlgebra.gradedMap_surjective R e.symm.toLinearMap e.symm.surjective)) := by
  simp only [symmetricAlgebraMapIso, LinearEquiv.symmetricAlgebraMapIsoₛₗ_inv,
    LinearMap.symmetricAlgebraGradedMapₛₗ_eq_gradedMap]

/-- A projective linear automorphism fixes the degree-zero structural morphism. -/
-- Preserve this square before simplifying the isomorphism to `Proj.map`.
@[reassoc (attr := simp↓)]
theorem symmetricAlgebraMapIso_hom_toSpecZero (e : M ≃ₗ[R] M) :
    (symmetricAlgebraMapIso R e).hom ≫ toSpecZero (homogeneousSubmodule R M) =
      toSpecZero (homogeneousSubmodule R M) := by
  rw [symmetricAlgebraMapIso_hom, map_toSpecZero]
  simp

/-- The projective isomorphism induced by a linear equivalence lies over the coefficient ring:
it commutes with the structure morphisms `TauCeti.SymmetricAlgebra.projToSpec`. -/
-- Preserve this square before simplifying the isomorphism to `Proj.map`.
@[reassoc (attr := simp↓)]
theorem symmetricAlgebraMapIso_hom_projToSpec (e : M ≃ₗ[R] N) :
    (symmetricAlgebraMapIso R e).hom ≫ projToSpec R M = projToSpec R N := by
  rw [symmetricAlgebraMapIso_hom, map_gradedMap_projToSpec]

/-- Inverting a linear equivalence inverts its projective isomorphism. -/
@[simp]
theorem symmetricAlgebraMapIso_symm (e : M ≃ₗ[R] N) :
    symmetricAlgebraMapIso R e.symm = (symmetricAlgebraMapIso R e).symm := by
  apply Iso.ext
  simp

/-- The identity equivalence induces the identity projective isomorphism. -/
@[simp]
theorem symmetricAlgebraMapIso_refl :
    symmetricAlgebraMapIso R (LinearEquiv.refl R M) = Iso.refl _ := by
  apply Iso.ext
  simp [map_id]

/-- Projective pullback reverses composition of linear equivalences. -/
@[simp]
theorem symmetricAlgebraMapIso_trans (e : M ≃ₗ[R] N) (d : N ≃ₗ[R] P) :
    symmetricAlgebraMapIso R (e.trans d) =
      (symmetricAlgebraMapIso R d).trans (symmetricAlgebraMapIso R e) := by
  apply Iso.ext
  simp only [symmetricAlgebraMapIso_hom, Iso.trans_hom]
  rw [← map_comp]
  congr 1
  simp only [SymmetricAlgebra.gradedMap_comp, LinearEquiv.coe_trans]

/-- Inverse pullback turns linear coordinate automorphisms into scheme automorphisms,
with the usual (function-composition) multiplication on both groups. -/
noncomputable def symmetricAlgebraAut :
    (M ≃ₗ[R] M) →* Aut (Proj (homogeneousSubmodule R M)) where
  toFun e := .of (symmetricAlgebraMapIso R e.symm)
  map_one' := Aut.ext (symmetricAlgebraMapIso_refl R)
  map_mul' e d := by
    -- Multiplication of linear equivalences and of categorical automorphisms both
    -- reverses the order of `trans`; inverse pullback compensates for contravariance.
    exact Aut.ext (symmetricAlgebraMapIso_trans R e.symm d.symm)

/-- The automorphism attached to `e` is projective pullback by `e⁻¹`. -/
@[simp]
theorem symmetricAlgebraAut_apply (e : M ≃ₗ[R] M) :
    (symmetricAlgebraAut R e).asIso = symmetricAlgebraMapIso R e.symm := (rfl)

/-- For a linear representation, the scheme automorphism of `g` is projective pullback by
the representation of `g⁻¹`. -/
theorem symmetricAlgebraAut_apply_representation {G : Type v} [Group G]
    (ρ : G →* (M ≃ₗ[R] M)) (g : G) :
    (symmetricAlgebraAut R (ρ g)).asIso = symmetricAlgebraMapIso R (ρ g⁻¹) := by
  rw [symmetricAlgebraAut_apply, map_inv]
  exact congrArg _ (DFunLike.ext _ _ fun m ↦ by rw [LinearEquiv.coe_inv])

/-- The automorphism attached to a linear automorphism lies over the coefficient ring: it commutes
with the structure morphism `TauCeti.SymmetricAlgebra.projToSpec`. -/
-- Preserve this square before simplifying the automorphism to `Proj.map`.
@[reassoc (attr := simp↓)]
theorem symmetricAlgebraAut_hom_projToSpec (e : M ≃ₗ[R] M) :
    (symmetricAlgebraAut R e).asIso.hom ≫ projToSpec R M = projToSpec R M := by
  rw [symmetricAlgebraAut_apply, symmetricAlgebraMapIso_hom_projToSpec]

/-- A unit scalar induces the identity projective scheme isomorphism. -/
@[simp]
theorem symmetricAlgebraMapIso_smulOfUnit (c : Rˣ) :
    symmetricAlgebraMapIso R (LinearEquiv.smulOfUnit (M := M) c) = Iso.refl _ := by
  apply Iso.ext
  rw [symmetricAlgebraMapIso_hom, Iso.refl_hom, ← map_id (𝒜 := homogeneousSubmodule R M)]
  symm
  apply map_eq_of_rescaling _ _ (algebraMap R (_root_.SymmetricAlgebra R M) c ^ ·)
  intro n a ha
  simpa only [_root_.SymmetricAlgebra.gradedMap_apply, GradedRingHom.id_apply,
    AlgHom.id_apply] using
    AlgHom.apply_eq_pow_mul_of_forall_ι_eq (AlgHom.id R _)
    (_root_.SymmetricAlgebra.map R (LinearEquiv.smulOfUnit (M := M) c).toLinearMap)
    (algebraMap R _ c) (fun m ↦ by
      simp [LinearEquiv.smulOfUnit, Units.smul_def, Algebra.smul_def]) ha

/-- Scalar linear automorphisms lie in the kernel of the projective scheme action. -/
@[simp]
theorem symmetricAlgebraAut_smulOfUnit (c : Rˣ) :
    symmetricAlgebraAut R (LinearEquiv.smulOfUnit (M := M) c) = 1 := by
  apply Aut.ext
  simp only [symmetricAlgebraAut_apply, symmetricAlgebraMapIso_symm,
    symmetricAlgebraMapIso_smulOfUnit, Iso.refl_symm, Aut.one_asIso]

variable {G : Type v} [Monoid G]

/-- A linear group action gives an action on `Proj(Sym M)` by scheme automorphisms.
Install this definition as a local instance to select the action. -/
@[instance_reducible]
noncomputable def symmetricAlgebraMulAction (ρ : G →* (M ≃ₗ[R] M)) :
    MulAction G (Proj (homogeneousSubmodule R M)) where
  smul g x := (symmetricAlgebraMapIso R (ρ g).symm).hom x
  one_smul x := by
    -- Expose the action field being constructed; its computation lemma is not yet available.
    change (symmetricAlgebraMapIso R (ρ 1).symm).hom x = x
    rw [map_one, LinearEquiv.one_eq_refl, LinearEquiv.refl_symm,
      symmetricAlgebraMapIso_refl]
    rfl
  mul_smul g h x := by
    -- Expose the action field being constructed before using projective functoriality.
    change (symmetricAlgebraMapIso R (ρ (g * h)).symm).hom x =
      (symmetricAlgebraMapIso R (ρ g).symm).hom
        ((symmetricAlgebraMapIso R (ρ h).symm).hom x)
    rw [map_mul, LinearEquiv.mul_eq_trans, LinearEquiv.trans_symm]
    exact congrArg (fun e => e.hom x)
      (symmetricAlgebraMapIso_trans R (ρ g).symm (ρ h).symm)

variable (ρ : G →* (M ≃ₗ[R] M))

/-- The selected point action is the underlying map of the projective scheme automorphism. -/
theorem symmetricAlgebra_smul_def (g : G) (x : Proj (homogeneousSubmodule R M)) :
    letI := symmetricAlgebraMulAction R ρ
    g • x = (symmetricAlgebraMapIso R (ρ g).symm).hom x := (rfl)

/-- Every translation of the selected projective action is continuous in the Zariski topology. -/
theorem symmetricAlgebraMulAction_continuousConstSMul :
    letI := symmetricAlgebraMulAction R ρ
    ContinuousConstSMul G (Proj (homogeneousSubmodule R M)) := by
  let := symmetricAlgebraMulAction R ρ
  exact ⟨fun g => (symmetricAlgebraMapIso R (ρ g).symm).hom.continuous⟩

end AlgebraicGeometry.Proj
