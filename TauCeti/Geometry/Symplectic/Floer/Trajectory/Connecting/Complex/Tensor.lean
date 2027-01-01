/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.Kunneth
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Complex

import Mathlib.Algebra.Field.ZMod

/-!
# The Floer complex with coefficients is a tensor product

The Floer matrix, when it squares to zero, defines a twisting cocycle
`TauCeti.SymplecticForm.floerTwistingCocycle` over an arbitrary differential graded algebra `𝒜` over
`ZMod 2`. Its entries are the mod-two counts of connecting trajectories, as scalars of degree zero
of `𝒜`. Its twisted complex with coefficients in a differential graded right `𝒜`-module `M` is the
Floer complex with coefficients in `M`. This file proves that it is the tensor product of `M` with
the Floer complex `TauCeti.SymplecticForm.floerComplex` over `ZMod 2`
(`TauCeti.SymplecticForm.tensorFloerComplexIso`), by the isomorphism sending `α ⊗ x` to `α ⊗ x`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §3.
-/

public section

noncomputable section

open CategoryTheory Function Matrix Module MonoidalCategory MulOpposite Set
open scoped TensorProduct

namespace TauCeti.SymplecticForm

universe uA

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {H : ℝ → V → ℝ} {J : ℝ → V → AlmostComplexStructure V} {K : Set V}
  {hH : ContDiff ℝ 2 (uncurry H)} [Fintype (ω.periodicOrbitsIn H K)]
  {A : Type uA} [Ring A] [Algebra (ZMod 2) A] {𝒜 : ℤ → Submodule (ZMod 2) A} [GradedAlgebra 𝒜]
  {d : A →ₗ[ZMod 2] A} {h : IsDGAlgebra 𝒜 d}
  (hDD : ω.floerMatrix J K hH * ω.floerMatrix J K hH = 0)
  {M : Type} [AddCommGroup M] [Module (ZMod 2) M] [Module Aᵐᵒᵖ M] [IsScalarTower (ZMod 2) Aᵐᵒᵖ M]
  {ℳ : ℤ → Submodule (ZMod 2) M} [DirectSum.Decomposition ℳ]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ]
  {dM : M →ₗ[ZMod 2] M} (hM : IsDGRightModule h ℳ dM)

/-- **The Floer complex with coefficients is a tensor product.** For a differential graded right
module `M` over `𝒜`, the twisted complex of the Floer twisting cocycle with coefficients in `M` is
the tensor product of the underlying complex of `M` with the Floer complex over `ZMod 2`. It sends
`α ⊗ x` to `α ⊗ x`
(`twistedCochainComplexXEquiv_tensorFloerComplexIso_hom_f_ιTensorObj_tmul_basis`), and so does its
inverse (`tensorFloerComplexIso_inv_f_twistedCochainComplexXEquiv_symm_single`). The space `V` and
the module `M` live in the universe of `ZMod 2`, where the monoidal category of complexes is
formed. -/
def tensorFloerComplexIso :
    gradedCochainComplex ℳ dM hM.isHomogeneous (fun _ x ↦ hM.sq_zero x) ⊗ floerComplex hDD ≅
      (floerTwistingCocycle (𝒜 := 𝒜) hDD h.map_one_eq_zero).twistedCochainComplex dM hM :=
  whiskerLeftIso _ (floerComplexIsoGradedMatrixComplex hDD ≪≫
      gradedMatrixComplexIsoOfEquiv (Equiv.refl _) (fun _ ↦ by rw [Equiv.refl_apply, neg_neg])
        (by rw [Equiv.coe_refl, submatrix_id_id])) ≪≫
    TwistingCocycle.twistedCochainComplexMatrixTensorIso hM
      (floerTwistingCocycle (𝒜 := 𝒜) hDD h.map_one_eq_zero) (ω.floerMatrix J K hH)
      (fun x y hxy ↦ by
        rw [neg_neg, neg_neg, floerDegree_eq_add_one_of_floerMatrix_ne_zero hxy]) hDD
      (op_floerTwistingCocycle_m_smul hDD h.map_one_eq_zero)

/-- The isomorphism `TauCeti.SymplecticForm.tensorFloerComplexIso` sends `α ⊗ x`, for an element `α`
of degree `p` of the coefficients and an orbit `x` of degree `q`, to `α ⊗ x`. -/
@[simp]
theorem twistedCochainComplexXEquiv_tensorFloerComplexIso_hom_f_ιTensorObj_tmul_basis
    [DecidableEq (ω.periodicOrbitsIn H K)] (p q n : ℤ) (hpq : p + q = n)
    (α : (gradedCochainComplex ℳ dM hM.isHomogeneous (fun _ x ↦ hM.sq_zero x)).X p)
    (x : {x : ω.periodicOrbitsIn H K // floerDegree hH x = q}) :
    (twistedCochainComplexXEquiv (floerTwistingCocycle (𝒜 := 𝒜) hDD h.map_one_eq_zero).mem_graded
        (floerTwistingCocycle (𝒜 := 𝒜) hDD h.map_one_eq_zero).twisting hM n
        (((tensorFloerComplexIso hDD hM).hom.f n).hom
          ((HomologicalComplex.ιTensorObj
            (gradedCochainComplex ℳ dM hM.isHomogeneous (fun _ x ↦ hM.sq_zero x))
            (floerComplex hDD) p q n hpq).hom
              (α ⊗ₜ floerComplexBasis hDD q x))) : ω.periodicOrbitsIn H K → M) =
      Pi.single x.val (gradedCochainComplexXEquiv p α : M) := by
  rw [tensorFloerComplexIso, Iso.trans_hom, HomologicalComplex.comp_f, ModuleCat.hom_comp,
    LinearMap.comp_apply]
  rw [whiskerLeftIso_hom, HomologicalComplex.whiskerLeft_f_ιTensorObj_tmul, Iso.trans_hom,
    HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    floerComplexIsoGradedMatrixComplex_hom_f_floerComplexBasis,
    gradedMatrixComplexIsoOfEquiv_hom_f_basis]
  open TwistingCocycle in
  exact twistedCochainComplexXEquiv_twistedCochainComplexMatrixTensorIso_hom_f_ιTensorObj_tmul_basis
    hM _ _ _ hDD _ p q n hpq α _

/-- The inverse of `TauCeti.SymplecticForm.tensorFloerComplexIso` sends `α ⊗ x` to `α ⊗ x`: the
family `Pi.single x α`, for an orbit `x` and an element `α` of degree `n - floerDegree hH x` of the
coefficients, goes to the tensor product of `α` with the orbit `x` of degree `floerDegree hH x`. -/
@[simp]
theorem tensorFloerComplexIso_inv_f_twistedCochainComplexXEquiv_symm_single
    [DecidableEq (ω.periodicOrbitsIn H K)] (n : ℤ) (x : ω.periodicOrbitsIn H K)
    (α : (gradedCochainComplex ℳ dM hM.isHomogeneous (fun _ x ↦ hM.sq_zero x)).X
      (n + -floerDegree hH x))
    (hα : Pi.single x (gradedCochainComplexXEquiv (n + -floerDegree hH x) α : M) ∈
      twistedTotalGrading ℳ (fun x ↦ -floerDegree hH x) n) :
    ((tensorFloerComplexIso hDD hM).inv.f n).hom
        ((twistedCochainComplexXEquiv
          (floerTwistingCocycle (𝒜 := 𝒜) hDD h.map_one_eq_zero).mem_graded
          (floerTwistingCocycle (𝒜 := 𝒜) hDD h.map_one_eq_zero).twisting hM n).symm
            ⟨Pi.single x (gradedCochainComplexXEquiv (n + -floerDegree hH x) α : M), hα⟩) =
      (HomologicalComplex.ιTensorObj
        (gradedCochainComplex ℳ dM hM.isHomogeneous (fun _ x ↦ hM.sq_zero x))
        (floerComplex hDD) (n + -floerDegree hH x) (floerDegree hH x) n (by ring)).hom
          (α ⊗ₜ floerComplexBasis hDD (floerDegree hH x) ⟨x, rfl⟩) := by
  have hsingle : (twistedCochainComplexXEquiv
      (floerTwistingCocycle (𝒜 := 𝒜) hDD h.map_one_eq_zero).mem_graded
      (floerTwistingCocycle (𝒜 := 𝒜) hDD h.map_one_eq_zero).twisting hM n).symm
        ⟨Pi.single x (gradedCochainComplexXEquiv (n + -floerDegree hH x) α : M), hα⟩ =
      ((tensorFloerComplexIso hDD hM).hom.f n).hom
        ((HomologicalComplex.ιTensorObj
          (gradedCochainComplex ℳ dM hM.isHomogeneous (fun _ x ↦ hM.sq_zero x))
          (floerComplex hDD) (n + -floerDegree hH x) (floerDegree hH x) n (by ring)).hom
            (α ⊗ₜ floerComplexBasis hDD (floerDegree hH x) ⟨x, rfl⟩)) :=
    (twistedCochainComplexXEquiv _ _ hM n).symm_apply_eq.2 <| Subtype.ext
      (twistedCochainComplexXEquiv_tensorFloerComplexIso_hom_f_ιTensorObj_tmul_basis hDD hM
        _ _ n _ α ⟨x, rfl⟩).symm
  rw [hsingle, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← HomologicalComplex.comp_f,
    Iso.hom_inv_id, HomologicalComplex.id_f]
  exact ModuleCat.id_apply _ _

end TauCeti.SymplecticForm
