/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.BaseChange
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricBaseChange
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.BaseChange
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.LinearAction
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.CoordinateMap
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Naturality
public import TauCeti.LinearAlgebra.Unimodular
public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
import TauCeti.AlgebraicGeometry.Pullback.Carrier
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.FiniteType

/-!
# Scalar extension of projective orbit morphisms

Extending the coefficient Hopf algebra and its comodule along `R → S` preserves the
projective orbit morphism of a unimodular vector. The comparison uses the canonical
identification of the scalar-extended dual with the dual of the scalar-extended module.
The result compares scheme morphisms, including their structure-sheaf maps, and applies
to nonreduced groups and value rings. It is the compatibility needed to transport
projective realizations of homogeneous spaces across extensions of the base field.

The coordinate calculation uses `Comodule.matrixCoefficient_baseChange_tmul`.
The projective comparison uses `TauCeti.Module.Dual.baseChangeEvaluationEquiv`,
`Proj.symmetricAlgebraScalarTensorIso`, and `Proj.baseChangeProjection`.

The scalar-extended orbit morphism is moreover the base change of the original one: the square
it forms with the projection of projective spaces is cartesian, because projective space is
compatible with base change (`Proj.isPullback_symmetricAlgebra_baseChange`). So its image is the
preimage of the original image, and a closed orbit stays closed after extension of scalars.
Finally, if the matrix coefficients at `m` detect the cosets of a closed subgroup, then those at
`1 ⊗ m` detect the cosets of its base change. Together these transport a projective orbit that
represents a homogeneous quotient `G/N` to one that represents `G_K/N_K`.

## Main declarations

* `AlgebraicGeometry.Proj.isPullback_symmetricAlgebraDualBaseChangeProjection`: the projective
  space of the dual of `S ⊗[R] M` is the base change of that of the dual of `M`.
* `TauCeti.Comodule.projectiveOrbitMap_baseChange`: the scalar-extended orbit morphism lies over
  the original one.
* `TauCeti.Comodule.isPullback_projectiveOrbitMap_baseChange`: it is the base change of the
  original orbit morphism.
* `TauCeti.Comodule.isClosed_range_projectiveOrbitMap_baseChange`: closed orbits stay closed.
* `TauCeti.Comodule.coset_baseChangeHopfIdeal_eq_iff_exists_units_matrixCoefficient`: the coset
  criterion of a vector survives extension of scalars.

## References

* J. S. Milne, *Algebraic Groups* (2017), §§7.d–7.f, projective orbits and homogeneous spaces.
-/

public section

universe u v w x

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

namespace AlgebraicGeometry.Proj

section DualBaseChange

open TauCeti

variable (R S M : Type u) [CommRing R] [CommRing S] [Algebra R S]
  [AddCommMonoid M] [Module R M] [Module.Finite R M] [Module.Projective R M]

/-- The projection of the projective space of the dual of `S ⊗[R] M` onto the projective space
of the dual of `M`. It is the map along which
`TauCeti.Comodule.projectiveOrbitMap_baseChange` compares the two orbit morphisms. -/
noncomputable def symmetricAlgebraDualBaseChangeProjection :
    Proj (SymmetricAlgebra.homogeneousSubmodule S (Module.Dual S (S ⊗[R] M))) ⟶
      Proj (SymmetricAlgebra.homogeneousSubmodule R (Module.Dual R M)) :=
  (symmetricAlgebraMapIso S
      (Module.Dual.baseChangeEvaluationEquiv (R := R) (A := S) (M := M))).hom ≫
    (symmetricAlgebraScalarTensorIso R S (Module.Dual R M)).hom ≫
    baseChangeProjection (SymmetricAlgebra.homogeneousSubmodule R (Module.Dual R M)) S

/-- `symmetricAlgebraDualBaseChangeProjection` is the dual comparison, followed by the
scalar-tensor comparison and the base-change projection of projective spaces. -/
theorem symmetricAlgebraDualBaseChangeProjection_def :
    symmetricAlgebraDualBaseChangeProjection R S M =
      (symmetricAlgebraMapIso S
          (Module.Dual.baseChangeEvaluationEquiv (R := R) (A := S) (M := M))).hom ≫
        (symmetricAlgebraScalarTensorIso R S (Module.Dual R M)).hom ≫
        baseChangeProjection (SymmetricAlgebra.homogeneousSubmodule R (Module.Dual R M)) S :=
  (rfl)

/-- The projective space of the dual of `S ⊗[R] M` is the base change of the projective space of
the dual of `M` along `Spec S ⟶ Spec R`. -/
theorem isPullback_symmetricAlgebraDualBaseChangeProjection :
    IsPullback (SymmetricAlgebra.projToSpec S (Module.Dual S (S ⊗[R] M)))
      (symmetricAlgebraDualBaseChangeProjection R S M)
      (Spec.map (CommRingCat.ofHom (algebraMap R S)))
      (SymmetricAlgebra.projToSpec R (Module.Dual R M)) := by
  have hiso : IsPullback (SymmetricAlgebra.projToSpec S (Module.Dual S (S ⊗[R] M)))
      (symmetricAlgebraMapIso S
        (Module.Dual.baseChangeEvaluationEquiv (R := R) (A := S) (M := M))).hom
      (𝟙 _) (SymmetricAlgebra.projToSpec S (S ⊗[R] Module.Dual R M)) :=
    IsPullback.of_vert_isIso ⟨by simp⟩
  simpa only [Category.id_comp, symmetricAlgebraDualBaseChangeProjection_def] using
    hiso.paste_vert (isPullback_symmetricAlgebra_baseChange R S _).flip

end DualBaseChange

end AlgebraicGeometry.Proj

namespace TauCeti.Comodule

section Coordinates

variable {R : Type u} {S : Type v} {H : Type w} {M : Type x}
  [CommSemiring R] [CommSemiring S] [Algebra R S] [CommSemiring H] [Bialgebra R H]
  [AddCommMonoid M] [Module R M] [Comodule R H M]

/-- After the canonical symmetric-algebra and dual comparisons, orbit coordinates are
exactly the scalar extension of the original coordinate map. -/
@[simp]
theorem orbitCoordinates_baseChange (m : M) :
    letI := Comodule.baseChange (R := R) (H := H) (M := M) S
    ((orbitCoordinates (H := S ⊗[R] H) (1 ⊗ₜ[R] m)).comp
      (SymmetricAlgebra.map S (Module.Dual.baseChangeEvaluation (R := R) (M := M)))).comp
        (SymmetricAlgebra.scalarTensorBialgEquiv (k := R) (K := S)).toAlgEquiv.toAlgHom =
      Algebra.TensorProduct.map (AlgHom.id S S) (orbitCoordinates (H := H) m) := by
  let := Comodule.baseChange (R := R) (H := H) (M := M) S
  apply Algebra.TensorProduct.ext
  · ext
  · ext φ
    simp [orbitCoordinates_ι]

end Coordinates

section Scheme

variable {R S H M : Type u} [CommRing R] [CommRing S] [Algebra R S]
  [CommRing H] [HopfAlgebra R H] [AddCommMonoid M] [Module R M] [Comodule R H M]
  [Module.Finite R M] [Module.Projective R M]

/-- Projection of the scalar-extended projective orbit morphism to the original projective
space is the original orbit morphism pulled back along the group coefficient projection.
No flatness assumption on `S` is needed for this equality. -/
@[reassoc]
theorem projectiveOrbitMap_baseChange (m : M) (hm : Module.IsUnimodular R m) :
    letI := Comodule.baseChange (R := R) (H := H) (M := M) S
    projectiveOrbitMap (H := S ⊗[R] H) (1 ⊗ₜ[R] m) hm.one_tmul ≫
      Proj.symmetricAlgebraDualBaseChangeProjection R S M =
    Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom) ≫
      projectiveOrbitMap (H := H) m hm := by
  let := Comodule.baseChange (R := R) (H := H) (M := M) S
  simp only [Proj.symmetricAlgebraDualBaseChangeProjection_def, Proj.symmetricAlgebraMapIso_hom,
    Proj.symmetricAlgebraScalarTensorIso_hom,
    Proj.baseChangeProjection_def, projectiveOrbitMap_def]
  simp only [← Category.assoc, Proj.fromOfGlobalSections_map,
    Proj.fromOfGlobalSections_naturality]
  congr 1
  apply RingHom.ext
  intro s
  have hnat := congrArg CommRingCat.Hom.hom
    (Scheme.ΓSpecIso_inv_naturality
      (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := R) (A := S) (B := H)).toRingHom))
  have hcoord := AlgHom.congr_fun (orbitCoordinates_baseChange (S := S) (H := H) m)
    (1 ⊗ₜ[R] s)
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] at hnat ⊢
  simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply] at hcoord
  have h := DFunLike.congr_fun hnat (orbitCoordinates (H := H) m s)
  simp only [RingHom.comp_apply] at h
  rw [← h]
  congr 1
  -- Convert the dual equivalence to its characteristic evaluation map before
  -- identifying the underlying functions of the bundled graded maps.
  have he : (Module.Dual.baseChangeEvaluationEquiv (R := R) (A := S) (M := M)).toLinearMap =
      Module.Dual.baseChangeEvaluation := by
    ext x
    simp
  simp only [GradedRingHom.coe_toRingHom, SymmetricAlgebra.gradedMap_apply,
    TauCeti.GradedAlgebra.baseChangeMap_apply, he]
  erw [TensorProduct.scalarTensorGradedAlgHom_apply]
  exact hcoord

/-- **The scalar-extended orbit morphism is a base change.** The projective orbit morphism of
`1 ⊗ m` for the scalar-extended group is the base change of the projective orbit morphism of `m`
along the projection `Proj.symmetricAlgebraDualBaseChangeProjection` of projective spaces. -/
theorem isPullback_projectiveOrbitMap_baseChange (m : M) (hm : Module.IsUnimodular R m) :
    letI := Comodule.baseChange (R := R) (H := H) (M := M) S
    IsPullback (projectiveOrbitMap (H := S ⊗[R] H) (1 ⊗ₜ[R] m) hm.one_tmul)
      (Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom))
      (Proj.symmetricAlgebraDualBaseChangeProjection R S M)
      (projectiveOrbitMap (H := H) m hm) := by
  let := Comodule.baseChange (R := R) (H := H) (M := M) S
  refine IsPullback.of_right ?_ (projectiveOrbitMap_baseChange m hm)
    (Proj.isPullback_symmetricAlgebraDualBaseChangeProjection R S M)
  rw [projectiveOrbitMap_projToSpec, projectiveOrbitMap_projToSpec]
  exact isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct R S H)

/-- The image of the scalar-extended orbit morphism is the preimage of the image of the original
orbit morphism under the projection of projective spaces. -/
theorem range_projectiveOrbitMap_baseChange (m : M) (hm : Module.IsUnimodular R m) :
    letI := Comodule.baseChange (R := R) (H := H) (M := M) S
    Set.range (projectiveOrbitMap (H := S ⊗[R] H) (1 ⊗ₜ[R] m) hm.one_tmul) =
      Proj.symmetricAlgebraDualBaseChangeProjection R S M ⁻¹'
        Set.range (projectiveOrbitMap (H := H) m hm) := by
  let := Comodule.baseChange (R := R) (H := H) (M := M) S
  exact Scheme.Pullback.range_fst_of_isPullback
    (isPullback_projectiveOrbitMap_baseChange (S := S) (H := H) m hm)

/-- If the orbit of `m` is closed in projective space, so is the orbit of `1 ⊗ m` after any
extension of scalars. -/
theorem isClosed_range_projectiveOrbitMap_baseChange (m : M) (hm : Module.IsUnimodular R m)
    (hclosed : IsClosed (Set.range (projectiveOrbitMap (H := H) m hm))) :
    letI := Comodule.baseChange (R := R) (H := H) (M := M) S
    IsClosed (Set.range
      (projectiveOrbitMap (H := S ⊗[R] H) ((1 : S) ⊗ₜ[R] m) hm.one_tmul)) := by
  rw [range_projectiveOrbitMap_baseChange (H := H)]
  exact hclosed.preimage
    (Proj.symmetricAlgebraDualBaseChangeProjection R S M).continuous

end Scheme

section Coset

variable {k K M : Type u} [CommRing k] [CommRing K] [Algebra k K]
  {H : _root_.CommHopfAlgCat.{u} k} [AddCommMonoid M] [Module k M] [Comodule k H M]
  [Module.Finite k M] [Module.Projective k M]

/-- **Scalar extension preserves the coset criterion of a vector.** If the matrix coefficients
at `m` detect the left cosets of the closed subgroup `N` cut out by `I`, on the points with values
in every `k`-algebra, then the matrix coefficients at `1 ⊗ m` detect the left cosets of the
scalar-extended subgroup `N_K` on the points of `G_K` with values in every `K`-algebra. -/
theorem coset_baseChangeHopfIdeal_eq_iff_exists_units_matrixCoefficient (I : HopfIdeal k H) (m : M)
    (hcoset : ∀ (A : CommAlgCat.{u} k) (g h : HopfAlgebra.points (R := k) (H := H) A),
      (QuotientGroup.mk g : HopfAlgebra.points (R := k) (H := H) A ⧸
          CommHopfAlgCat.quotientPointsSubgroup H I A) = QuotientGroup.mk h ↔
        ∃ c : Aˣ, ∀ φ : Module.Dual k M,
          h.ofConv (matrixCoefficient (C := H) φ m) =
            c * g.ofConv (matrixCoefficient (C := H) φ m))
    (A : CommAlgCat.{u} K)
    (g h : HopfAlgebra.points (R := K) (H := CommHopfAlgCat.baseChange (K := K) H) A) :
    letI := Comodule.baseChange (R := k) (H := H) (M := M) K
    (QuotientGroup.mk g :
        HopfAlgebra.points (R := K) (H := CommHopfAlgCat.baseChange (K := K) H) A ⧸
          CommHopfAlgCat.quotientPointsSubgroup (CommHopfAlgCat.baseChange (K := K) H)
            (CommHopfAlgCat.baseChangeHopfIdeal (K := K) I) A) = QuotientGroup.mk h ↔
      ∃ c : Aˣ, ∀ φ : Module.Dual K (K ⊗[k] M),
        h.ofConv (matrixCoefficient (C := K ⊗[k] H) φ (1 ⊗ₜ[k] m)) =
          c * g.ofConv (matrixCoefficient (C := K ⊗[k] H) φ (1 ⊗ₜ[k] m)) := by
  let := Comodule.baseChange (R := k) (H := H) (M := M) K
  rw [QuotientGroup.eq, CommHopfAlgCat.mem_quotientPointsSubgroup_baseChangeHopfIdeal_iff,
    map_mul, map_inv, ← QuotientGroup.eq, hcoset]
  -- A matrix coefficient at `1 ⊗ m` of a functional `a ⊗ φ` is `a ⊗` that of `φ` at `m`.
  have hcoeff (a : K) (φ : Module.Dual k M) :
      matrixCoefficient (C := K ⊗[k] H)
          (Module.Dual.baseChangeEvaluation (a ⊗ₜ[k] φ)) (1 ⊗ₜ[k] m) =
        a • (1 ⊗ₜ[k] matrixCoefficient (C := H) φ m : K ⊗[k] H) := by
    rw [matrixCoefficient_baseChange_tmul, mul_one, TensorProduct.smul_tmul', smul_eq_mul,
      mul_one]
  have he (f : HopfAlgebra.points (R := K) (H := CommHopfAlgCat.baseChange (K := K) H) A)
      (φ : Module.Dual k M) :
      (CommHopfAlgCat.baseChangePointsMulEquiv (K := K) A H f).ofConv
          (matrixCoefficient (C := H) φ m) =
        f.ofConv (1 ⊗ₜ[k] matrixCoefficient (C := H) φ m) :=
    CommHopfAlgCat.baseChangePointsMulEquiv_apply_apply A H f _
  refine exists_congr fun c ↦ ⟨fun hc φ' ↦ ?_, fun hc φ ↦ ?_⟩
  · simp only [he] at hc
    obtain ⟨t, rfl⟩ :=
      (Module.Dual.baseChangeEvaluationEquiv (R := k) (A := K) (M := M)).surjective φ'
    rw [Module.Dual.baseChangeEvaluationEquiv_apply]
    induction t using TensorProduct.inductionOn with
    | tmul a φ =>
      rw [hcoeff, map_smul, map_smul, hc φ, mul_smul_comm]
    | add x y hx hy =>
      simp only [map_add, ← matrixCoefficientBilinear_apply_apply, LinearMap.add_apply,
        mul_add] at hx hy ⊢
      rw [hx, hy]
  · rw [he, he]
    simpa only [hcoeff, one_smul] using hc (Module.Dual.baseChangeEvaluation (1 ⊗ₜ[k] φ))

end Coset

end TauCeti.Comodule
