/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Points
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.LinearAction
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Coordinate.Map
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.GlobalCoordinates
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.LocalEquality
import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Center.Basic

/-!
# The action of `PGL₂` on the projective line

A linear automorphism `e` of `R²`, the module of linear forms of `ℙ¹_R = Proj (Sym R²)`, induces
an automorphism of `ℙ¹_R` over `Spec R` (`AlgebraicGeometry.Proj.symmetricAlgebraAut`). This file
computes the kernel of this action over any commutative ring `R`: `e` acts trivially exactly when
it is a unit scalar. Scalars act trivially because their action on forms of degree `n` is by the
`n`th power of a unit, which does not change the morphism to `Proj`. Conversely, the
contravariant pullback `Proj.symmetricAlgebraMapIso R e` sends the chart `D₊(X₁)`, the morphism
`Spec R[X] ⟶ ℙ¹_R` with homogeneous coordinates `[X : 1]`, to the morphism with coordinates
`[a₁ + a₀ X : b₁ + b₀ X]`, where `a = e (1, 0)` and `b = e (0, 1)`. If this is the chart again,
the two coordinate vectors are proportional by a unit locally on `Spec R[X]`, so
`a₁ + a₀ X = (b₁ + b₀ X) X` in `R[X]`, which forces `e` to be the scalar `a₀`. The covariant
automorphism `Proj.symmetricAlgebraAut R e` is this pullback for `e.symm`, which is a unit scalar
exactly when `e` is.

Through matrices, this gives a faithful action of `PGL₂(R) = GL₂(R) / Z` on `ℙ¹_R` over `Spec R`.

## Main declarations

In the namespace `TauCeti.AlgebraicGeometry.projectiveLine`:

* `symmetricAlgebraAut_eq_one_iff`: a linear automorphism of `R²` acts trivially on `ℙ¹_R`
  exactly when it is a unit scalar.
* `generalLinearAut`: the action of `GL₂(R)` on `ℙ¹_R`, with kernel the centre
  (`generalLinearAut_eq_one_iff`).
* `projGenLinAut`: the induced action of `PGL₂(R)`, which is faithful (`projGenLinAut_injective`)
  and lies over `Spec R` (`projGenLinAut_hom_over`).
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.AlgebraicGeometry.projectiveLine

open _root_.AlgebraicGeometry

universe u

variable (R : Type u) [CommRing R]

local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)

/-- **The pullback of a chart point along a linear automorphism.** The point
`polynomialPoint R f i a` of `ℙ¹_R`, with homogeneous coordinates the evaluation
`pointCoordinates R f i a`, followed by the projective isomorphism
`Proj.symmetricAlgebraMapIso R e` induced by a linear automorphism `e` of `R²`, is the morphism
defined by the coordinates `pointCoordinates R f i a ∘ Sym e`. For the chart `[X : 1]` of
`Spec R[X]` these are `[a₁ + a₀ X : b₁ + b₀ X]`, where `a = e (1, 0)` and `b = e (0, 1)`. -/
theorem polynomialPoint_comp_symmetricAlgebraMapIso_hom {A : Type u} [CommRing A] (f : R →+* A)
    (i : Fin 2) (a : A) (e : (Fin 2 → R) ≃ₗ[R] (Fin 2 → R)) :
    polynomialPoint R f i a ≫ (Proj.symmetricAlgebraMapIso R e).hom =
      Proj.fromOfGlobalSections 𝒜
        (((Scheme.ΓSpecIso (.of A)).inv.hom.comp (pointCoordinates R f i a)).comp
          (_root_.SymmetricAlgebra.gradedMap R e.toLinearMap).toRingHom) (by
        have h0 : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map
            ((Scheme.ΓSpecIso (.of A)).inv.hom.comp (pointCoordinates R f i a)) = ⊤ := by
          rw [← Ideal.map_map, pointCoordinates_irrelevant, Ideal.map_top]
        have hF := HomogeneousIdeal.irrelevant_le_map_of_surjective _
          (_root_.SymmetricAlgebra.gradedMap_surjective R e.toLinearMap e.surjective)
        refine top_unique (h0.symm.le.trans ?_)
        rw [← Ideal.map_map (_root_.SymmetricAlgebra.gradedMap R e.toLinearMap).toRingHom]
        exact Ideal.map_mono ((SetLike.coe_subset_coe).mpr hF)) := by
  rw [Proj.symmetricAlgebraMapIso_hom, polynomialPoint_eq_fromGlobalSections,
    Proj.fromOfGlobalSections_map]

/-- **Scalars act trivially on the projective line**: the projective automorphism induced by a
linear automorphism of `R²` acting as a unit scalar is the identity. -/
theorem symmetricAlgebraMapIso_hom_eq_id_of_forall_eq_smul
    (e : (Fin 2 → R) ≃ₗ[R] (Fin 2 → R)) (u : Rˣ) (he : ∀ m, e m = u • m) :
    (Proj.symmetricAlgebraMapIso R e).hom = 𝟙 (projectiveLine R) := by
  apply ext_of_isSchemeTheoreticallyDominant (polynomialChartι R 1)
    (projectiveLine R ↘ Spec (.of R))
  · simpa only [Category.id_comp, SymmetricAlgebra.over_eq_projToSpec] using
      Proj.symmetricAlgebraMapIso_hom_projToSpec R e
  · rw [Category.comp_id, ← polynomialPoint_X, polynomialPoint_comp_symmetricAlgebraMapIso_hom,
      polynomialPoint_eq_fromGlobalSections]
    exact TauCeti.ProjectiveSpectrum.fromOfGlobalSections_eq_of_unit_rescaling _ _ _
      (Units.map ((Scheme.ΓSpecIso (.of (Polynomial R))).inv.hom.comp
        Polynomial.C).toMonoidHom u) (fun n x hx ↦ by
        simp only [RingHom.comp_apply, Units.coe_map, GradedRingHom.coe_toRingHom,
          _root_.SymmetricAlgebra.gradedMap_apply]
        rw [AlgHom.apply_eq_pow_mul_of_forall_ι_eq (AlgHom.id R _)
          (_root_.SymmetricAlgebra.map R e.toLinearMap) (algebraMap R _ u)
          (fun m ↦ by simp [he, Units.smul_def, ← Algebra.smul_def]) hx, AlgHom.id_apply, map_mul,
          map_mul, map_pow, map_pow, pointCoordinates_algebraMap]
        simp only [RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, RingHom.coe_comp,
          Function.comp_apply]) _

/-- A linear automorphism `e` of `R²` with `a = e (1, 0)` and `b = e (0, 1)` satisfying
`a₁ + a₀ X = (b₁ + b₀ X) X` in `R[X]` is a unit scalar. -/
private theorem exists_forall_eq_smul_of_sub_mul_X_eq_zero (e : (Fin 2 → R) ≃ₗ[R] (Fin 2 → R))
    (h : Polynomial.C (e (Pi.single 0 1) 1) + Polynomial.C (e (Pi.single 0 1) 0) * Polynomial.X -
      (Polynomial.C (e (Pi.single 1 1) 1) + Polynomial.C (e (Pi.single 1 1) 0) * Polynomial.X) *
        Polynomial.X = 0) :
    ∃ u : Rˣ, ∀ m, e m = u • m := by
  set a := e (Pi.single 0 1)
  set b := e (Pi.single 1 1)
  have hcoeff (k : ℕ) := congrArg (fun p : _root_.Polynomial R ↦ p.coeff k) h
  have ha1 : a 1 = 0 := by simpa using hcoeff 0
  have hab : a 0 = b 1 := by simpa [sub_eq_zero] using hcoeff 1
  have hb0 : b 0 = 0 := by simpa using hcoeff 2
  have he (m : Fin 2 → R) : e m = a 0 • m := by
    have hm : m = m 0 • Pi.single 0 1 + m 1 • Pi.single 1 1 := by
      ext j; fin_cases j <;> simp
    rw [hm, map_add, map_smul, map_smul]
    ext j; fin_cases j <;> simp [a, b, ha1, hb0, ← hab] <;> ring
  have hu : IsUnit (a 0) := by
    have h := congrFun ((he (e.symm (Pi.single 0 1))).symm.trans
      (e.apply_symm_apply (Pi.single 0 1))) 0
    simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_same] at h
    exact IsUnit.of_mul_eq_one _ h
  exact ⟨hu.unit, fun m ↦ (he m).trans (by rw [Units.smul_def, IsUnit.unit_spec])⟩

/-- **Only scalars act trivially on the projective line.** If the projective automorphism induced
by a linear automorphism `e` of `R²` is the identity, then `e` acts as a unit scalar, over any
commutative ring. -/
theorem exists_forall_eq_smul_of_symmetricAlgebraMapIso_hom_eq_id
    (e : (Fin 2 → R) ≃ₗ[R] (Fin 2 → R))
    (h : (Proj.symmetricAlgebraMapIso R e).hom = 𝟙 (projectiveLine R)) :
    ∃ u : Rˣ, ∀ m, e m = u • m := by
  classical
  have h1 := congrArg (polynomialChartι R 1 ≫ ·) h
  simp only [Category.comp_id] at h1
  rw [← polynomialPoint_X, polynomialPoint_comp_symmetricAlgebraMapIso_hom,
    polynomialPoint_eq_fromGlobalSections] at h1
  set Γi := (Scheme.ΓSpecIso (.of (Polynomial R))).inv.hom
  set P := pointCoordinates R Polynomial.C 1 Polynomial.X
  have hspan : Ideal.span ((Γi.comp P) '' (𝒜 1 : Set _)) = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    refine Ideal.subset_span ⟨coord R 1, coord_mem R 1, ?_⟩
    simp [P, Γi]
  obtain ⟨𝒰, -, hc⟩ :=
    (Proj.fromOfGlobalSections_eq_iff_exists_affineOpenCover_unit_rescaling 𝒜 _ _ _ _ hspan).1
      h1.symm
  -- The images `a = e e₀` and `b = e e₁` of the standard basis satisfy
  -- `a₁ + a₀ X = (b₁ + b₀ X) X` on every member of the cover.
  set a := e (Pi.single 0 1)
  set b := e (Pi.single 1 1)
  have hzero : Γi (P (_root_.SymmetricAlgebra.ι R _ a) -
      P (_root_.SymmetricAlgebra.ι R _ b) * Polynomial.X) = 0 := by
    refine Scheme.zero_of_zero_cover _ 𝒰 fun i ↦ ?_
    obtain ⟨c, hc⟩ := hc i
    have h0 := hc 1 _ (SymmetricAlgebra.ι_mem_homogeneousSubmodule R _ (Pi.single 0 1))
    have h1 := hc 1 _ (SymmetricAlgebra.ι_mem_homogeneousSubmodule R _ (Pi.single 1 1))
    simp only [RingHom.comp_apply, GradedRingHom.coe_toRingHom, pow_one,
      _root_.SymmetricAlgebra.gradedMap_apply, _root_.SymmetricAlgebra.map_apply_ι,
      LinearEquiv.coe_toLinearMap] at h0 h1
    -- `zero_of_zero_cover` asks for `(𝒰.f i).app ⊤`, which is `(𝒰.f i).appTop` by definition
    -- (the preimage of `⊤` is `⊤`); `hc` is stated with `appTop`.
    change (𝒰.f i).appTop _ = 0
    have hP0 : P (_root_.SymmetricAlgebra.ι R _ (Pi.single 0 1)) = Polynomial.X := by
      simp [P]
    have hP1 : P (_root_.SymmetricAlgebra.ι R _ (Pi.single 1 1)) = 1 := by
      simp [P]
    rw [map_sub, map_mul, map_sub, map_mul, h0, h1, hP0, hP1, map_one, map_one]
    ring
  have hpoly : P (_root_.SymmetricAlgebra.ι R _ a) -
      P (_root_.SymmetricAlgebra.ι R _ b) * Polynomial.X = 0 :=
    (map_eq_zero_iff Γi (Scheme.ΓSpecIso _).commRingCatIsoToRingEquiv.symm.injective).1 hzero
  simp only [P, pointCoordinates_ι] at hpoly
  exact exists_forall_eq_smul_of_sub_mul_X_eq_zero R e hpoly

/-- **The kernel of the linear action on the projective line**: a linear automorphism `e` of
`R²` acts trivially on `ℙ¹_R` exactly when it is a unit scalar. -/
theorem symmetricAlgebraAut_eq_one_iff (e : (Fin 2 → R) ≃ₗ[R] (Fin 2 → R)) :
    Proj.symmetricAlgebraAut R e = 1 ↔ ∃ u : Rˣ, ∀ m, e m = u • m := by
  constructor
  · intro h
    have h' := congr(($h).asIso.hom)
    rw [Proj.symmetricAlgebraAut_apply] at h'
    obtain ⟨u, hu⟩ := exists_forall_eq_smul_of_symmetricAlgebraMapIso_hom_eq_id R e.symm h'
    refine ⟨u⁻¹, fun m ↦ eq_inv_smul_iff.2 ?_⟩
    rw [← hu, e.symm_apply_apply]
  · rintro ⟨u, hu⟩
    refine Aut.ext (Iso.ext ((congrArg Iso.hom (Proj.symmetricAlgebraAut_apply R e)).trans
      (symmetricAlgebraMapIso_hom_eq_id_of_forall_eq_smul R e.symm u⁻¹ fun m ↦ ?_)))
    rw [← smul_left_cancel_iff u, smul_inv_smul, ← hu, LinearEquiv.apply_symm_apply]

/-- The action of `GL₂(R)` on `ℙ¹_R = Proj (Sym R²)` through its action on the linear forms
`R²`. -/
noncomputable def generalLinearAut : GL (Fin 2) R →* Aut (projectiveLine R) :=
  (Proj.symmetricAlgebraAut R).comp
    ((LinearMap.GeneralLinearGroup.generalLinearEquiv R (Fin 2 → R)).toMonoidHom.comp
      Matrix.GeneralLinearGroup.toLin.toMonoidHom)

/-- `generalLinearAut` is the linear action of `Proj.symmetricAlgebraAut` on the linear
automorphism of `R²` given by the matrix. -/
@[simp]
theorem generalLinearAut_apply (g : GL (Fin 2) R) :
    generalLinearAut R g = Proj.symmetricAlgebraAut R
      (LinearMap.GeneralLinearGroup.generalLinearEquiv R _ (Matrix.GeneralLinearGroup.toLin g)) :=
  (rfl)

/-- **The kernel of the action of `GL₂(R)` on `ℙ¹_R` is the centre, the unit scalars.** -/
theorem generalLinearAut_eq_one_iff (g : GL (Fin 2) R) :
    generalLinearAut R g = 1 ↔ g ∈ Subgroup.center (GL (Fin 2) R) := by
  rw [Matrix.GeneralLinearGroup.mem_center_iff_exists_forall_mulVec_eq_smul, generalLinearAut_apply,
    symmetricAlgebraAut_eq_one_iff]
  simp only [LinearMap.GeneralLinearGroup.coeFn_generalLinearEquiv,
    Matrix.GeneralLinearGroup.coe_toLin, Matrix.mulVecBilin_apply]

/-- The action of `PGL₂(R) = GL₂(R) / Z` on `ℙ¹_R`. -/
noncomputable def projGenLinAut : Matrix.ProjGenLinGroup (Fin 2) R →* Aut (projectiveLine R) :=
  Matrix.ProjGenLinGroup.lift (generalLinearAut R) <| MonoidHom.ext fun u ↦
    (generalLinearAut_eq_one_iff R _).2 <| by
      rw [Matrix.GeneralLinearGroup.center_eq_range_scalar]
      exact ⟨u, rfl⟩

/-- `projGenLinAut` is induced by the action of `GL₂(R)`. -/
@[simp]
theorem projGenLinAut_mk (g : GL (Fin 2) R) :
    projGenLinAut R (Matrix.ProjGenLinGroup.mk g) = generalLinearAut R g :=
  Matrix.ProjGenLinGroup.lift_mk _ g

/-- **`PGL₂(R)` acts faithfully on `ℙ¹_R`**, over every commutative ring `R`. -/
theorem projGenLinAut_injective : Function.Injective (projGenLinAut R) := by
  refine (injective_iff_map_eq_one _).2 fun g hg ↦ ?_
  induction g using Matrix.ProjGenLinGroup.induction_on with
  | mk g =>
    rw [projGenLinAut_mk, generalLinearAut_eq_one_iff] at hg
    exact Matrix.ProjGenLinGroup.mk_eq_one.2 hg

/-- The automorphisms of `ℙ¹_R` given by `PGL₂(R)` lie over `Spec R`. -/
@[simp, reassoc]
theorem projGenLinAut_hom_over (g : Matrix.ProjGenLinGroup (Fin 2) R) :
    (projGenLinAut R g).asIso.hom ≫ (projectiveLine R ↘ Spec (.of R)) =
      (projectiveLine R ↘ Spec (.of R)) := by
  induction g using Matrix.ProjGenLinGroup.induction_on with
  | mk g =>
    rw [projGenLinAut_mk, generalLinearAut_apply, SymmetricAlgebra.over_eq_projToSpec]
    exact Proj.symmetricAlgebraAut_hom_projToSpec R _

end TauCeti.AlgebraicGeometry.projectiveLine
