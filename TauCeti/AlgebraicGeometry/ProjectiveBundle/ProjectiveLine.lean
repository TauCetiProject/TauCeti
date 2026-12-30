/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
import TauCeti.AlgebraicGeometry.Modules.Pullback.Factorization
import TauCeti.AlgebraicGeometry.ProjectiveBundle.Chart
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.TwistingSheaf.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.Free.OpenSections

/-!
# Projective bundles and the projective line

* `AlgebraicGeometry.Scheme.Modules.exists_isPullback_projectiveLine_twistingSheaf` identifies
  a projective bundle with the projective line over an affine open where the module of sections
  has a two-element basis.
* `TauCeti.AlgebraicGeometry.projectiveLine.exists_iso_projectiveBundle_of_basis` identifies the
  projective line over a ring `R` with the projective bundle of a quasi-coherent module on `Spec R`
  whose global sections have a two-element basis.
* `TauCeti.AlgebraicGeometry.projectiveLine.exists_iso_projectiveBundle` identifies the projective
  line over a ring with the projective bundle of the free sheaf of rank two on its spectrum.

These comparisons respect every integer twist.
-/

public section

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.ProjectiveBundles

universe u

namespace TauCeti.AlgebraicGeometry

variable {S : Scheme.{u}}

/-- Let `E` be quasi-coherent. Over an affine open where its sections have a two-element basis,
`ℙ(E)` is a projective line and `𝒪(n)` restricts to `𝒪(n)` for every integer `n`.

The chart construction extends Richard Eager’s unpublished formalization
`Grassmannians.exists_projectiveLineChart` from twist one to all integer twists. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.exists_isPullback_projectiveLine_twistingSheaf
    (E : S.Modules) [E.IsQuasicoherent] {U : S.Opens}
    (hU : IsAffineOpen U) (b : Module.Basis (Fin 2) Γ(S, U) Γ(E, U)) :
    ∃ t : projectiveLine Γ(S, U) ⟶ projectiveBundle S E,
      IsPullback t (projectiveLine Γ(S, U) ↘ Spec (.of Γ(S, U)))
        (projectiveBundle.projection S E) hU.fromSpec ∧
      ∀ n : ℤ,
        Nonempty ((Scheme.Modules.pullback t).obj (projectiveBundle.twistingSheaf S E n).obj ≅
          Proj.twistingSheaf (SymmetricAlgebra.homogeneousSubmodule Γ(S, U) (Fin 2 → Γ(S, U))) n)
      := by
  let e : (sectionsFunctor U).obj E ≃ₗ[Γ(S, U)] (Fin 2 → Γ(S, U)) := b.equivFun
  let i := Proj.symmetricAlgebraMapIso Γ(S, U) e
  have hi : IsPullback i.hom (projectiveLine Γ(S, U) ↘ Spec (.of Γ(S, U)))
      (SymmetricAlgebra.projToSpec Γ(S, U) ((sectionsFunctor U).obj E)) (𝟙 _) := by
    rw [SymmetricAlgebra.over_eq_projToSpec]
    exact .of_horiz_isIso ⟨(Proj.symmetricAlgebraMapIso_hom_projToSpec _ e).trans
      (Category.comp_id _).symm⟩
  refine ⟨i.hom ≫ projectiveBundle.projectionChart hU, ?_, fun n ↦ ⟨?_⟩⟩
  · simpa only [Category.id_comp] using
      hi.paste_horiz (projectiveBundle.isPullback_projectionChart hU)
  · exact Scheme.Modules.pullbackObjIsoOfEqComp
      (congrArg (· ≫ projectiveBundle.projectionChart hU)
        (Proj.symmetricAlgebraMapIso_hom _ e))
      (projectiveBundle.pullbackProjectionChartTwistingSheafIso hU n)
      (asIso (Proj.pullbackTwistingSheafMap
        (SymmetricAlgebra.gradedMap Γ(S, U) e.toLinearMap) _ n))

/-- **Projective bundles of free sheaves of rank two over an affine scheme.** If the global sections
of a quasi-coherent module `E` on `Spec R` have a two-element basis, then the projective line over
`R` is the projective bundle of `E`, with the same twisting sheaves. -/
theorem projectiveLine.exists_iso_projectiveBundle_of_basis {R : Type u} [CommRing R]
    (E : (Spec (.of R)).Modules) [E.IsQuasicoherent]
    (b : Module.Basis (Fin 2) Γ(Spec (.of R), ⊤) Γ(E, ⊤)) :
    ∃ e : projectiveLine R ≅ projectiveBundle (Spec (.of R)) E,
      e.hom ≫ projectiveBundle.projection _ E = projectiveLine R ↘ Spec (.of R) ∧
      ∀ n : ℤ, Nonempty ((Scheme.Modules.pullback e.hom).obj
          (projectiveBundle.twistingSheaf _ E n).obj ≅
        Proj.twistingSheaf (SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) n) := by
  let hU := isAffineOpen_top (Spec (.of R))
  obtain ⟨t, ht, htw⟩ := exists_isPullback_projectiveLine_twistingSheaf E hU b
  let φ : Spec (.of Γ(Spec (.of R), ⊤)) ⟶ Spec (.of R) := hU.fromSpec
  let := (Spec.preimage φ).hom.toAlgebra
  have hφ : IsIso hU.fromSpec := by
    rw [IsAffineOpen.fromSpec_top]
    infer_instance
  have hj := (projectiveLine.isPullback_baseChangeProjection_of_spec R φ).flip
  have := hj.isIso_fst_of_isIso hφ
  have := ht.isIso_fst_of_isIso hφ
  let j := asIso (projectiveLine.baseChangeProjection R Γ(Spec (.of R), ⊤))
  refine ⟨j.symm ≪≫ asIso t, ?_, fun n ↦ ⟨?_⟩⟩
  · simp [j, φ, ht.w, ← hj.w]
  · exact (Scheme.Modules.pullbackComp _ _).symm.app _ ≪≫
      (Scheme.Modules.pullback j.inv).mapIso ((htw n).some ≪≫
        (projectiveLine.pullbackBaseChangeProjectionTwistingSheafIso _ _ n).symm) ≪≫
      (Scheme.Modules.pullbackCompIsoId j.inv_hom_id).app _

/-- The projective line over `R` is the projective bundle of a free sheaf of rank two on `Spec R`,
with the same twisting sheaves. -/
theorem projectiveLine.exists_iso_projectiveBundle (R : Type u) [CommRing R] :
    ∃ e : projectiveLine R ≅ projectiveBundle (Spec (.of R))
        (FiniteLocallyFreeSheaf.free (X := Spec (.of R)) (ULift.{u} (Fin 2))).obj,
      e.hom ≫ projectiveBundle.projection _
          (FiniteLocallyFreeSheaf.free (X := Spec (.of R)) (ULift.{u} (Fin 2))).obj =
        projectiveLine R ↘ Spec (.of R) ∧
      ∀ n : ℤ, Nonempty ((Scheme.Modules.pullback e.hom).obj
          (projectiveBundle.twistingSheaf _
            (FiniteLocallyFreeSheaf.free (X := Spec (.of R)) (ULift.{u} (Fin 2))).obj n).obj ≅
        Proj.twistingSheaf (SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) n) :=
  exists_iso_projectiveBundle_of_basis _ <| (Module.Basis.ofEquivFun
    (FiniteLocallyFreeSheaf.freeSectionsLinearEquiv (ULift.{u} (Fin 2)) ⊤)).reindex Equiv.ulift

end TauCeti.AlgebraicGeometry
