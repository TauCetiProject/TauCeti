/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.BaseChange
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra.Basic
public import TauCeti.LinearAlgebra.SymmetricAlgebra.BaseChange

public import TauCeti.LinearAlgebra.TensorProduct.Pi.BaseChange
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.LinearAction
import TauCeti.AlgebraicGeometry.Geometrically.Integral

/-!
# Projective spectra of scalar-extended symmetric algebras

The graded equivalence between `S ⊗[R] Sym(M)` and `Sym(S ⊗[R] M)` induces an isomorphism
of their projective spectra, contravariantly. This compares the two graded presentations
and is an input to constructing algebraic families of projective linear transformations.

The convention is `Proj(Sym M)`: `M` is the module of linear homogeneous coordinates.
For the projective space of lines in a finite locally free module `V`, take `M = V∨`.
No finite generation or freeness is needed for the comparison of projective spectra.

One side is `Proj` of the scalar-extended graded ring. Composing with `Proj.baseChangeIso`
gives `Proj.symmetricAlgebraBaseChangeIso`, identifying the scheme fiber product over
`Spec R` for arbitrary coefficient extensions, with lemmas for both projections.
Its projection to `Proj(Sym M)` is natural in linear equivalences of coordinate modules
(`Proj.symmetricAlgebraMapIso_baseChange_projection`).
Stated with the structure morphisms `TauCeti.SymmetricAlgebra.projToSpec`, this says that
`Proj(Sym(S ⊗[R] M))` is the base change of `Proj(Sym M)` along `Spec S ⟶ Spec R`
(`Proj.isPullback_symmetricAlgebra_baseChange`).
Hence `Proj(Sym M)` is geometrically integral over `Spec R` for a free module `M` that is
nonzero whenever `R` is (`TauCeti.SymmetricAlgebra.geometricallyIntegral_proj`), in particular
for a nonzero free module (`TauCeti.SymmetricAlgebra.instGeometricallyIntegralOver`).
For finite free coordinate modules presented as `ι → R`, the result also admits a
reindexed coordinate presentation via `Proj.symmetricAlgebraPiBaseChangeMap`
(`Proj.isPullback_symmetricAlgebraPiBaseChangeMap`).
The construction combines `Proj.mapIso` with the graded symmetric-algebra base-change maps.
The comparison commutes with `Proj.toSpecZero`, and the degree-zero comparison preserves
the scalar copy of `S` in both presentations.

## References

* J. S. Milne, *Algebraic Groups* (2017), §§7.d–7.f, projective actions and homogeneous spaces.
-/

public section

open CategoryTheory CategoryTheory.Limits TauCeti.SymmetricAlgebra
open scoped TensorProduct

namespace AlgebraicGeometry.Proj

universe u v

variable (R S M : Type u) [CommRing R] [CommRing S] [Algebra R S]
  [AddCommMonoid M] [Module R M]

/-- The canonical graded symmetric-algebra base-change equivalence induces an isomorphism of
projective spectra. The tensor-product grading places `S` in degree zero. -/
noncomputable def symmetricAlgebraScalarTensorIso :
    Proj (homogeneousSubmodule S (S ⊗[R] M)) ≅
      Proj (fun n ↦ (homogeneousSubmodule R M n).baseChange S) :=
  mapIso scalarTensorGradedAlgHom.toGradedRingHom
    scalarTensorGradedAlgHomSymm.toGradedRingHom
    scalarTensorGradedAlgHom_rightInverse
    scalarTensorGradedAlgHom_leftInverse

/-- The forward projective morphism pulls back coordinates by the scalar-extension
equivalence. -/
@[simp]
theorem symmetricAlgebraScalarTensorIso_hom :
    (symmetricAlgebraScalarTensorIso R S M).hom =
      map scalarTensorGradedAlgHom.toGradedRingHom
        (HomogeneousIdeal.irrelevant_le_map_of_surjective _
          scalarTensorGradedAlgHom_rightInverse.surjective) := by
  rw [symmetricAlgebraScalarTensorIso, mapIso_hom]

/-- The inverse projective morphism pulls back coordinates by the inverse scalar-extension
equivalence. -/
@[simp]
theorem symmetricAlgebraScalarTensorIso_inv :
    (symmetricAlgebraScalarTensorIso R S M).inv =
      map scalarTensorGradedAlgHomSymm.toGradedRingHom
        (HomogeneousIdeal.irrelevant_le_map_of_surjective _
          scalarTensorGradedAlgHom_leftInverse.surjective) := by
  rw [symmetricAlgebraScalarTensorIso, mapIso_inv]

/-- The projective comparison lies over the induced comparison of degree-zero rings. -/
-- Use the comparison square before simplifying the isomorphism into `Proj.map`.
@[reassoc (attr := simp↓)]
theorem symmetricAlgebraScalarTensorIso_hom_toSpecZero :
    (symmetricAlgebraScalarTensorIso R S M).hom ≫
        toSpecZero (fun n ↦ (homogeneousSubmodule R M n).baseChange S) =
      toSpecZero (homogeneousSubmodule S (S ⊗[R] M)) ≫
        Spec.map (CommRingCat.ofHom
          scalarTensorGradedAlgHom.toGradedRingHom.gradedZeroRingHom) := by
  rw [symmetricAlgebraScalarTensorIso_hom, map_toSpecZero]

open TauCeti.GradedAlgebra HomogeneousIdeal in
/-- In symmetric-algebra coordinates, the projective base-change projection is induced by
extension of coefficients followed by the graded scalar-tensor comparison. -/
theorem symmetricAlgebraScalarTensorIso_hom_comp_baseChangeProjection :
    (symmetricAlgebraScalarTensorIso R S M).hom ≫
      baseChangeProjection (homogeneousSubmodule R M) S =
    map (scalarTensorGradedAlgHom.toGradedRingHom.comp (baseChangeMap S
      (homogeneousSubmodule R M)))
      (irrelevant_le_map_comp (irrelevant_le_map_baseChangeMap S (homogeneousSubmodule R M))
        (irrelevant_le_map_of_surjective _ scalarTensorGradedAlgHom_rightInverse.surjective)) := by
  rw [symmetricAlgebraScalarTensorIso_hom, baseChangeProjection_def, map_comp]

/-- The scalar-extended symmetric-algebra presentation identifies projective space with
its scheme fiber product after arbitrary extension of coefficients. -/
noncomputable def symmetricAlgebraBaseChangeIso :
    Proj (homogeneousSubmodule S (S ⊗[R] M)) ≅
      pullback (toSpecCoeff (homogeneousSubmodule R M))
        (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
  symmetricAlgebraScalarTensorIso R S M ≪≫ baseChangeIso (homogeneousSubmodule R M) S

/-- The projective projection of the comparison is the scalar-tensor comparison followed
by the projective coefficient projection. -/
@[reassoc (attr := simp)]
theorem symmetricAlgebraBaseChangeIso_hom_fst :
    (symmetricAlgebraBaseChangeIso R S M).hom ≫ pullback.fst _ _ =
      (symmetricAlgebraScalarTensorIso R S M).hom ≫
        baseChangeProjection (homogeneousSubmodule R M) S := by
  simp [symmetricAlgebraBaseChangeIso]

/-- Projective pullback along a scalar-extended linear equivalence commutes with projection
to the original projective space. -/
@[reassoc]
theorem symmetricAlgebraMapIso_baseChange_projection
    {N : Type u} [AddCommMonoid N] [Module R N] (e : M ≃ₗ[R] N) :
    (symmetricAlgebraMapIso S (e.baseChange R S)).hom ≫
        (symmetricAlgebraBaseChangeIso R S M).hom ≫ pullback.fst _ _ =
      (symmetricAlgebraBaseChangeIso R S N).hom ≫ pullback.fst _ _ ≫
        (symmetricAlgebraMapIso R e).hom := by
  -- The reduction to graded maps follows `Proj.symmetricAlgebraParameterMap_baseChangeProjection`
  -- in `SymmetricAlgebra/ParameterMap.lean`; the graded identity is the naturality theorem
  -- `LinearMap.scalarTensorBialgEquiv_comp_map`.
  rw [symmetricAlgebraBaseChangeIso_hom_fst,
    symmetricAlgebraBaseChangeIso_hom_fst_assoc]
  simp only [← Category.assoc, symmetricAlgebraScalarTensorIso_hom_comp_baseChangeProjection]
  rw [symmetricAlgebraMapIso_hom, symmetricAlgebraMapIso_hom, ← map_comp, ← map_comp]
  apply map_congr
  apply GradedRingHom.ext
  intro x
  simpa [TauCeti.GradedAlgebra.baseChangeMap_apply] using
    (AlgHom.congr_fun (e.toLinearMap.scalarTensorBialgEquiv_comp_map (S := S))
      (1 ⊗ₜ[R] x)).symm

/-- The parameter projection of the comparison is the coefficient structure morphism. -/
@[reassoc (attr := simp)]
theorem symmetricAlgebraBaseChangeIso_hom_snd :
    (symmetricAlgebraBaseChangeIso R S M).hom ≫ pullback.snd _ _ =
      toSpecCoeff (homogeneousSubmodule S (S ⊗[R] M)) := by
  simp only [symmetricAlgebraBaseChangeIso, Iso.trans_hom, Category.assoc,
    baseChangeIso_hom_snd, toSpecCoeff_def,
    symmetricAlgebraScalarTensorIso_hom_toSpecZero_assoc, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp,
    scalarTensorGradedAlgHom_gradedZeroRingHom_comp_algebraMap]

/-- The inverse comparison preserves the parameter projection. -/
@[reassoc (attr := simp)]
theorem symmetricAlgebraBaseChangeIso_inv_toSpecCoeff :
    (symmetricAlgebraBaseChangeIso R S M).inv ≫
        toSpecCoeff (homogeneousSubmodule S (S ⊗[R] M)) = pullback.snd _ _ := by
  rw [← symmetricAlgebraBaseChangeIso_hom_snd R S M, Iso.inv_hom_id_assoc]

/-- The coefficient structure map of the projective spectrum of a symmetric algebra is
`TauCeti.SymmetricAlgebra.projToSpec`. -/
theorem toSpecCoeff_homogeneousSubmodule :
    toSpecCoeff (homogeneousSubmodule R M) = projToSpec R M := by
  rw [toSpecCoeff_def, projToSpec_def]

/-- The structure morphism of the projective spectrum of a symmetric algebra is its
coefficient projection. -/
theorem over_eq_toSpecCoeff_homogeneousSubmodule :
    Proj (homogeneousSubmodule R M) ↘ Spec (.of R) =
      toSpecCoeff (homogeneousSubmodule R M) :=
  (over_eq_projToSpec R M).trans (toSpecCoeff_homogeneousSubmodule R M).symm

/-- The projective space `Proj(Sym(S ⊗[R] M))` is the base change of `Proj(Sym M)` along
`Spec S ⟶ Spec R`: the square formed by the coefficient projection and the structure morphisms
`TauCeti.SymmetricAlgebra.projToSpec` is cartesian. -/
theorem isPullback_symmetricAlgebra_baseChange :
    IsPullback ((symmetricAlgebraScalarTensorIso R S M).hom ≫
        baseChangeProjection (homogeneousSubmodule R M) S)
      (projToSpec S (S ⊗[R] M)) (projToSpec R M)
      (Spec.map (CommRingCat.ofHom (algebraMap R S))) := by
  rw [← toSpecCoeff_homogeneousSubmodule, ← toSpecCoeff_homogeneousSubmodule]
  refine IsPullback.of_iso_pullback ⟨?_⟩ (symmetricAlgebraBaseChangeIso R S M)
    (by simp) (by simp)
  rw [Category.assoc, ← symmetricAlgebraBaseChangeIso_hom_fst_assoc,
    ← symmetricAlgebraBaseChangeIso_hom_snd_assoc, pullback.condition]

/-- The projective spectrum of the symmetric algebra of a free module that is nonzero over every
nonzero coefficient ring is geometrically integral over the coefficient ring: its base change to
a field `K` is the projective spectrum of the symmetric algebra of the nonzero vector space
`K ⊗[R] M`. The hypothesis covers the zero coefficient ring, where `M` is zero. -/
theorem _root_.TauCeti.SymmetricAlgebra.geometricallyIntegral_proj [Module.Free R M]
    (h : Nontrivial R → Nontrivial M) :
    GeometricallyIntegral (Proj (homogeneousSubmodule R M) ↘ Spec (.of R)) where
  geometrically_isIntegral := by
    rw [geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms, over_eq_projToSpec]
    intro K _ _
    have : Nontrivial M := h (algebraMap R K).domain_nontrivial
    have : Nontrivial (K ⊗[R] M) :=
      ((Module.Free.chooseBasis R M).baseChange K).repr.toEquiv.nontrivial
    exact IsIntegral.of_isIso (isPullback_symmetricAlgebra_baseChange R K M).isoPullback.hom

/-- The projective spectrum of the symmetric algebra of a nonzero free module is geometrically
integral over the coefficient ring
(`TauCeti.SymmetricAlgebra.geometricallyIntegral_proj`). -/
instance _root_.TauCeti.SymmetricAlgebra.instGeometricallyIntegralOver [Module.Free R M]
    [Nontrivial M] : GeometricallyIntegral (Proj (homogeneousSubmodule R M) ↘ Spec (.of R)) :=
  TauCeti.SymmetricAlgebra.geometricallyIntegral_proj R M fun _ ↦ inferInstance

/-- The morphism of projective spaces induced by coefficient change and reindexing. -/
noncomputable def symmetricAlgebraPiBaseChangeMap (R₀ R₁ : Type (max u v))
    [CommRing R₀] [CommRing R₁] [Algebra R₀ R₁] (ι κ : Type v) [Finite ι] (e : ι ≃ κ) :
    Proj (homogeneousSubmodule R₁ (κ → R₁)) ⟶ Proj (homogeneousSubmodule R₀ (ι → R₀)) := by
  let iso := symmetricAlgebraMapIso R₁
    (TensorProduct.piBaseChangeEquiv (R₀ := R₀) (R₁ := R₁) ι κ e)
  exact iso.hom ≫ (symmetricAlgebraScalarTensorIso R₀ R₁ (ι → R₀)).hom ≫
    baseChangeProjection (homogeneousSubmodule R₀ (ι → R₀)) R₁

/-- The projective coordinate map factors through the reindexing isomorphism, the
symmetric algebra base change isomorphism and the projection. -/
theorem symmetricAlgebraPiBaseChangeMap_def (R₀ R₁ : Type (max u v))
    [CommRing R₀] [CommRing R₁] [Algebra R₀ R₁] (ι κ : Type v) [Finite ι] (e : ι ≃ κ) :
    symmetricAlgebraPiBaseChangeMap R₀ R₁ ι κ e =
      (symmetricAlgebraMapIso R₁
        (TensorProduct.piBaseChangeEquiv (R₀ := R₀) (R₁ := R₁) ι κ e)).hom ≫
        (symmetricAlgebraScalarTensorIso R₀ R₁ (ι → R₀)).hom ≫
          baseChangeProjection (homogeneousSubmodule R₀ (ι → R₀)) R₁ := (rfl)

/-- With unchanged coordinates the projection uses the usual scalar extension equivalence. -/
theorem symmetricAlgebraPiBaseChangeMap_refl (R S : Type (max u v))
    [CommRing R] [CommRing S] [Algebra R S] (ι : Type v) [Fintype ι] [DecidableEq ι] :
    symmetricAlgebraPiBaseChangeMap R S ι ι (Equiv.refl _) =
      (symmetricAlgebraMapIso S (TensorProduct.piScalarRight R S S ι)).hom ≫
        (symmetricAlgebraScalarTensorIso R S (ι → R)).hom ≫
          baseChangeProjection (homogeneousSubmodule R (ι → R)) S := by
  simp only [symmetricAlgebraPiBaseChangeMap_def, TensorProduct.piBaseChangeEquiv_refl]

/-- Projective space with finitely many coordinates commutes with coefficient change. -/
theorem isPullback_symmetricAlgebraPiBaseChangeMap (R₀ R₁ : Type (max u v))
    [CommRing R₀] [CommRing R₁] [Algebra R₀ R₁] (ι κ : Type v) [Finite ι] (e : ι ≃ κ) :
    IsPullback (symmetricAlgebraPiBaseChangeMap R₀ R₁ ι κ e)
      (projToSpec R₁ (κ → R₁)) (projToSpec R₀ (ι → R₀))
      (Spec.map (CommRingCat.ofHom (algebraMap R₀ R₁))) := by
  let iso := symmetricAlgebraMapIso R₁
    (TensorProduct.piBaseChangeEquiv (R₀ := R₀) (R₁ := R₁) ι κ e)
  have hbc := isPullback_symmetricAlgebra_baseChange R₀ R₁ (ι → R₀)
  rw [symmetricAlgebraPiBaseChangeMap_def]
  exact hbc.of_iso iso.symm (.refl _) (.refl _) (.refl _)
    (by simp only [iso, Iso.symm_hom, Iso.inv_hom_id_assoc, Iso.refl_hom, Category.comp_id])
    (by simp [iso]) (by simp) rfl

end AlgebraicGeometry.Proj
