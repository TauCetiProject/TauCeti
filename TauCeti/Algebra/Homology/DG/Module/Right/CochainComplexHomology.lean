/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Module.Right.QuasiIso
public import TauCeti.Algebra.Homology.DG.Twisted.SpectralSequence.Splitting
import TauCeti.Algebra.Homology.ModuleCat.QuasiIso

/-!
# The homology of the cochain complex of a DG right module

A DG right module `(ℳ, dM)` over a DG algebra has a cohomology `H(ℳ)`, cycles modulo boundaries
of the differential `dM` on the whole module, with its homogeneous pieces
(`TauCeti.IsDGRightModule.cohomologyGrading`). Its graded pieces also form a cochain complex of
modules over the ground ring (`TauCeti.DGRightModuleCat.toCochainComplex`). This file identifies the
homology of this complex in degree `k` with the piece of `H(ℳ)` of degree `k`. It is the case
`p = 0` of `TauCeti.shiftedModuleComplexHomologyEquiv`, without the shift of the degrees and the
universe lift in the terms of `TauCeti.shiftedModuleComplex`.

## Main definitions

* `TauCeti.IsDGRightModule.toCochainComplexHomologyEquiv`: the homology in degree `k` of the
  cochain complex of a DG right module is the piece of degree `k` of its cohomology.

## Main results

* `TauCeti.IsDGRightModule.toCochainComplexHomologyEquiv_homologyπ`: the identification sends
  the class of a cycle to the class of the same element.
* `TauCeti.IsDGRightModule.toCochainComplexHomologyEquiv_homologyMap`: it is natural in
  morphisms of DG right modules.
* `TauCeti.IsDGRightModule.op_smul_toCochainComplexHomologyEquiv`: through it, the class of a cycle
  of the algebra whose action on the module has degree zero acts by the induced homology map.
* `TauCeti.DGRightModuleCat.quasiIsoAt_toCochainMap_iff`: the cochain map of a morphism of DG right
  modules is a quasi-isomorphism in degree `k` exactly when the morphism is bijective on cohomology
  in degree `k`.
* `TauCeti.DGRightModuleCat.quasiIso_toCochainMap_iff`: a morphism of DG right modules is a
  quasi-isomorphism exactly when its cochain map is one.

## References

* B. Keller, *Deriving DG categories*, Sections 1 and 2.
-/

public section

noncomputable section

open CategoryTheory

namespace TauCeti.IsDGRightModule

universe uR uA uM

variable {R : Type uR} {A : Type uA} {M : Type uM} [CommRing R] [Ring A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {h : IsDGAlgebra 𝒜 d}
  {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ] {dM : M →ₗ[R] M}
  (hM : IsDGRightModule h ℳ dM)

/-- The cochain complex of a DG right module is its shifted complex for the shift by zero. -/
private def isoShiftedModuleComplex :
    (DGRightModuleCat.of hM).toCochainComplex ≅ shiftedModuleComplex.{uR, uA, uM, 0} hM 0 :=
  HomologicalComplex.Hom.isoOfComponents
    (fun k ↦ (gradedCochainComplexXEquiv k ≪≫ₗ LinearEquiv.ofEq _ _ (by rw [add_zero]) ≪≫ₗ
      (shiftedModuleComplexXEquiv hM 0 k).symm).toModuleIso) <| by
    rintro k _ rfl
    ext x
    refine (shiftedModuleComplexXEquiv hM 0 (k + 1)).injective (Subtype.ext ?_)
    simp only [LinearEquiv.toModuleIso_hom, ModuleCat.hom_comp, LinearMap.comp_apply,
      ModuleCat.hom_ofHom, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
      shiftedModuleComplexXEquiv_d, LinearEquiv.apply_symm_apply, LinearEquiv.coe_ofEq_apply,
      gradedCochainComplexXEquiv_d]

private theorem coe_shiftedModuleComplexXEquiv_isoShiftedModuleComplex_hom (k : ℤ)
    (x : (DGRightModuleCat.of hM).toCochainComplex.X k) :
    (shiftedModuleComplexXEquiv hM 0 k ((hM.isoShiftedModuleComplex.hom.f k).hom x) : M) =
      gradedCochainComplexXEquiv k x := by
  simp [isoShiftedModuleComplex]

/-- **The homology of the cochain complex of a DG right module is its cohomology**: in degree `k`
it is the piece of degree `k` of the cohomology `H(ℳ)`. The class of a cycle goes to the class of
the same element (`TauCeti.IsDGRightModule.toCochainComplexHomologyEquiv_homologyπ`). -/
def toCochainComplexHomologyEquiv (k : ℤ) :
    (DGRightModuleCat.of hM).toCochainComplex.homology k ≃ₗ[R] hM.cohomologyGrading k :=
  (HomologicalComplex.homologyMapIso hM.isoShiftedModuleComplex k).toLinearEquiv ≪≫ₗ
    shiftedModuleComplexHomologyEquiv hM 0 k ≪≫ₗ LinearEquiv.ofEq _ _ (by rw [add_zero])

/-- The identification `TauCeti.IsDGRightModule.toCochainComplexHomologyEquiv` sends the class
of a cycle of the cochain complex to the class of the same element of `ℳ`. -/
@[simp]
theorem toCochainComplexHomologyEquiv_homologyπ (k : ℤ)
    (z : (DGRightModuleCat.of hM).toCochainComplex.cycles k) :
    (hM.toCochainComplexHomologyEquiv k ((DGRightModuleCat.of hM).toCochainComplex.homologyπ k z) :
        hM.Cohomology) =
      Submodule.Quotient.mk ⟨gradedCochainComplexXEquiv k
          ((DGRightModuleCat.of hM).toCochainComplex.iCycles k z),
        hM.mem_cycles.2 ((gradedCochainComplex_d_eq_zero_iff rfl _).1
          (HomologicalComplex.moduleCat_d_iCycles_apply _ k _ z))⟩ := by
  rw [toCochainComplexHomologyEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    Iso.toLinearEquiv_apply, HomologicalComplex.homologyMapIso_hom,
    ← HomologicalComplex.moduleCatKerHomologyClass_moduleCatCyclesToKer _
      (m := k + 1) (by simp) z,
    HomologicalComplex.homologyMap_moduleCatKerHomologyClass,
    HomologicalComplex.moduleCatKerHomologyClass_apply, LinearEquiv.coe_ofEq_apply]
  refine (shiftedModuleComplexHomologyEquiv_homologyπ hM 0 k (k + 1) (by simp) _ _).trans ?_
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  simp only [HomologicalComplex.coe_moduleCatCyclesToKer]
  exact hM.coe_shiftedModuleComplexXEquiv_isoShiftedModuleComplex_hom k _

/-- The inverse takes a homogeneous cycle class to its class in the cochain complex. -/
@[simp]
theorem toCochainComplexHomologyEquiv_symm_mk (k : ℤ) (z : hM.cycles) (hz : (z : M) ∈ ℳ k) :
    (hM.toCochainComplexHomologyEquiv k).symm
        ⟨Submodule.Quotient.mk z, hM.quotientMk_mem_cohomologyGrading hz⟩ =
      (DGRightModuleCat.of hM).toCochainComplex.homologyπ k
        ((DGRightModuleCat.of hM).toCochainComplex.moduleCatCyclesMk
          ((gradedCochainComplexXEquiv k).symm ⟨z, hz⟩) (k + 1) (by simp) (by
            rw [gradedCochainComplex_d_eq_zero_iff rfl, LinearEquiv.apply_symm_apply]
            exact hM.mem_cycles.mp z.property)) := by
  rw [LinearEquiv.symm_apply_eq]
  apply Subtype.ext
  rw [toCochainComplexHomologyEquiv_homologyπ]
  exact congrArg Submodule.Quotient.mk (Subtype.ext (by simp))

variable {N : Type uM} [AddCommGroup N] [Module R N] [Module Aᵐᵒᵖ N] [IsScalarTower R Aᵐᵒᵖ N]
  {𝒩 : ℤ → Submodule R N} [DirectSum.Decomposition 𝒩]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece 𝒩] {dN : N →ₗ[R] N}
  {hN : IsDGRightModule h 𝒩 dN}

/-- A cochain map sends the class of a cycle to the class of its degreewise image. -/
private theorem toCochainComplexHomologyEquiv_homologyMap_homologyπ
    (φ : (DGRightModuleCat.of hM).toCochainComplex ⟶ (DGRightModuleCat.of hN).toCochainComplex)
    (k : ℤ) (z : (DGRightModuleCat.of hM).toCochainComplex.cycles k) {w : hN.cycles}
    (hw : (w : N) = gradedCochainComplexXEquiv k
      (φ.f k ((DGRightModuleCat.of hM).toCochainComplex.iCycles k z))) :
    (hN.toCochainComplexHomologyEquiv k (HomologicalComplex.homologyMap φ k
        ((DGRightModuleCat.of hM).toCochainComplex.homologyπ k z)) : hN.Cohomology) =
      Submodule.Quotient.mk w := by
  rw [HomologicalComplex.moduleCat_homologyMap_homologyπ, toCochainComplexHomologyEquiv_homologyπ]
  refine congrArg Submodule.Quotient.mk (Subtype.ext (Eq.trans ?_ hw.symm))
  exact congrArg (fun y : (DGRightModuleCat.of hN).toCochainComplex.X k ↦
      (gradedCochainComplexXEquiv k y : N))
    (HomologicalComplex.moduleCat_iCycles_cyclesMap_apply _ _ _ z)

/-- **Naturality of the identification with the cohomology**: the map induced on homology by the
cochain map of a morphism `f` of DG right modules is the map induced by `f` on cohomology. -/
@[simp]
theorem toCochainComplexHomologyEquiv_homologyMap (f : DGRightModuleHom hM hN) (k : ℤ)
    (x : (DGRightModuleCat.of hM).toCochainComplex.homology k) :
    hN.toCochainComplexHomologyEquiv k (HomologicalComplex.homologyMap
        (DGRightModuleCat.toCochainMap (M := .of hM) (N := .of hN) f) k x) =
      f.cohomologyGradingMap k (hM.toCochainComplexHomologyEquiv k x) := by
  obtain ⟨z, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ k x
  apply Subtype.ext
  rw [DGRightModuleHom.coe_cohomologyGradingMap_apply,
    toCochainComplexHomologyEquiv_homologyπ, DGRightModuleHom.cohomologyMap_mk]
  refine hM.toCochainComplexHomologyEquiv_homologyMap_homologyπ _ k z ?_
  rw [DGRightModuleHom.cyclesMap_apply_coe]
  exact (DGRightModuleCat.toCochainMap_f_apply (M := .of hM) (N := .of hN) f k _).symm

/-- **The action of a cycle of the algebra on the cohomology.** If the action of a cycle `a` of the
algebra on `ℳ` is a linear map `g` of degree zero, the class of `a` acts on the cohomology of `ℳ`
as the map induced by `g` on the homology of the cochain complex. -/
theorem op_smul_toCochainComplexHomologyEquiv (a : h.cycles) (g : M →ₗ[R] M)
    (hg : LinearMap.IsHomogeneous g ℳ ℳ 0) (hga : ∀ x, MulOpposite.op (a : A) • x = g x) (k : ℤ)
    (x : (DGRightModuleCat.of hM).toCochainComplex.homology k) :
    MulOpposite.op a • (hM.toCochainComplexHomologyEquiv k x : hM.Cohomology) =
      hM.toCochainComplexHomologyEquiv k (HomologicalComplex.homologyMap
        (gradedCochainComplexHom g hg fun _ x ↦ by
          rw [← hga, ← hga, hM.leibniz_of_map_eq_zero _ (h.mem_cycles.1 a.property)]) k x) := by
  obtain ⟨z, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ k x
  rw [toCochainComplexHomologyEquiv_homologyπ, ← Submodule.Quotient.mk_smul]
  refine (hM.toCochainComplexHomologyEquiv_homologyMap_homologyπ _ k z ?_).symm
  rw [gradedCochainComplexXEquiv_gradedCochainComplexHom_f_apply]
  rw [← hga, Submodule.coe_smul_of_tower, IsDGAlgebra.cycles_op_smul_def]

end TauCeti.IsDGRightModule

namespace TauCeti.DGRightModuleCat

universe uR uA uM

variable {R : Type uR} {A : Type uA} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {h : IsDGAlgebra 𝒜 d}
  {M N : DGRightModuleCat.{uR, uA, uM} h}

/-- The cochain map of a morphism of DG right modules is a quasi-isomorphism in degree `k` exactly
when the morphism is bijective on cohomology in degree `k`. -/
theorem quasiIsoAt_toCochainMap_iff (f : M ⟶ N) (k : ℤ) :
    QuasiIsoAt (toCochainMap f) k ↔
      Function.Bijective (DGRightModuleHom.cohomologyGradingMap f k) := by
  rw [quasiIsoAt_iff_isIso_homologyMap, ConcreteCategory.isIso_iff_bijective,
    ← (M.isDGRightModule.toCochainComplexHomologyEquiv k).bijective.of_comp_iff,
    ← (N.isDGRightModule.toCochainComplexHomologyEquiv k).bijective.of_comp_iff']
  exact iff_of_eq (congrArg _ (funext fun x ↦
    IsDGRightModule.toCochainComplexHomologyEquiv_homologyMap _ f k x))

/-- **Quasi-isomorphisms of DG right modules are detected on the underlying cochain complexes.**
Both sides say that every relative cycle of the morphism is a relative boundary. -/
theorem quasiIso_toCochainMap_iff (f : M ⟶ N) : QuasiIso (toCochainMap f) ↔ IsQuasiIso f := by
  rw [toCochainMap_eq_gradedCochainComplexHom]
  exact (quasiIso_gradedCochainComplexHom_iff_forall_exists _ _ _).trans
    (DGRightModuleHom.isQuasiIso_iff_forall_exists f).symm

end TauCeti.DGRightModuleCat
