/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.Coordinates
public import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.MulSemiringAction
public import TauCeti.Analysis.Meromorphic.Ramification

/-!
# Power-basis coordinates of ramified meromorphic modules

Power-basis coordinates reconstruct the scalar extension of any germ module.
In the Galois case, invariant vectors descend uniquely.
-/

public section

open CategoryTheory Module TensorProduct
open scoped ModuleCat.RestrictedAction ChangeOfRings
namespace TauCeti.meromorphicGerms

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] (d : ℕ+)
local notation "K" => meromorphicGerms 𝕜 0
local notation "πd" => (pullbackPow (𝕜 := 𝕜) d : K →+* K)

private theorem ramified_smul (b z : K) :
    (Ramified.ringEquivGerm 𝕜 d).symm (πd b • z) = b • (Ramified.ringEquivGerm 𝕜 d).symm z := by
  apply (Ramified.ringEquivGerm 𝕜 d).injective
  rw [RingEquiv.apply_symm_apply, smul_eq_mul, Algebra.smul_def, map_mul,
    Ramified.ringEquivGerm_algebraMap, RingEquiv.apply_symm_apply,
    AlgHom.coe_toRingHom]

/-- The ramified field as the module obtained by restricting scalars along substitution. -/
noncomputable def ramifiedLinearEquivRestrictScalars :
    Ramified 𝕜 d ≃ₗ[K] ((ModuleCat.restrictScalars πd).obj (ModuleCat.of K K)) :=
  (RingHom.restrictScalarsIsoOfAddEquiv πd (Z := .of K K) (W := .of K (Ramified 𝕜 d))
    (Ramified.ringEquivGerm 𝕜 d).symm.toAddEquiv (ramified_smul d)).symm.toLinearEquiv

/-- The forward map reads a ramified element as a germ. -/
@[simp] theorem ramifiedLinearEquivRestrictScalars_apply (x : Ramified 𝕜 d) :
    (ramifiedLinearEquivRestrictScalars d x : K) = Ramified.ringEquivGerm 𝕜 d x :=
  RingHom.restrictScalarsIsoOfAddEquiv_inv_apply πd (Z := .of K K) (W := .of K (Ramified 𝕜 d))
    (Ramified.ringEquivGerm 𝕜 d).symm.toAddEquiv (ramified_smul d) _

/-- The inverse views a germ as a ramified element. -/
@[simp] theorem ramifiedLinearEquivRestrictScalars_symm_apply (s : K) :
    (ramifiedLinearEquivRestrictScalars d).symm s = (Ramified.ringEquivGerm 𝕜 d).symm s :=
  RingHom.restrictScalarsIsoOfAddEquiv_hom_apply πd (Z := .of K K) (W := .of K (Ramified 𝕜 d))
    (Ramified.ringEquivGerm 𝕜 d).symm.toAddEquiv (ramified_smul d) _

variable [CompleteSpace 𝕜]

/-- Powers of the coordinate form a basis over the germ field in its `d`th power. -/
noncomputable def pullbackPowBasis :
    Basis (Fin d) K ((ModuleCat.restrictScalars πd).obj (ModuleCat.of K K)) :=
  (Ramified.basis 𝕜 d).map (ramifiedLinearEquivRestrictScalars d)

/-- The basis element indexed by `i` is the corresponding power of the coordinate. -/
@[simp] theorem pullbackPowBasis_apply (i : Fin d) : (pullbackPowBasis (𝕜 := 𝕜) d i : K) =
    coordinate 0 ^ i.val := by
  rw [pullbackPowBasis, Basis.map_apply, Ramified.basis_apply,
    ramifiedLinearEquivRestrictScalars_apply]
  exact (map_pow (Ramified.ringEquivGerm 𝕜 d) _ _).trans
    (congrArg (· ^ i.val) (Ramified.ringEquivGerm_parameter 𝕜 d))

/-- Coordinate `i` collects the Laurent coefficients in residue class `i` modulo `d`. -/
@[simp] theorem pullbackPowBasis_repr_apply (s : K) (i : Fin d) :
    (pullbackPowBasis d).repr s i = contract d s i := by
  -- The germ field here carries the scalar action restricted along power substitution.
  erw [pullbackPowBasis, Basis.map_repr, LinearEquiv.trans_apply, Ramified.basis_repr_apply]
  erw [ramifiedLinearEquivRestrictScalars_symm_apply, RingEquiv.apply_symm_apply]

open ModuleCat.ExtendScalars

/-- The inverse coordinate map sums the monomials with the given coefficients. -/
theorem basisCoordinates_pullbackPowBasis_symm_apply
    (M : ModuleCat (meromorphicGerms 𝕜 0)) (x : Fin d → M) :
    (basisCoordinates πd M (pullbackPowBasis d)).symm x =
      ∑ i, coordinate (0 : 𝕜) ^ (i : Fin d).val •
        oneTmul πd M (x i) := by
  rw [basisCoordinates_symm_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  -- The tensor product is viewed in the underlying module of the scalar extension.
  erw [oneTmul_apply, ModuleCat.ExtendScalars.smul_one_tmul]
  exact congrArg (fun z : K ↦ z ⊗ₜ[K, πd] x i) (pullbackPowBasis_apply d i)

variable [HasEnoughRootsOfUnity 𝕜 (d : ℕ)]

/-- A vector invariant under the deck transformations comes from a unique vector
before ramification. -/
theorem mem_galoisFixed_pullbackPow_iff (M : ModuleCat (meromorphicGerms 𝕜 0))
    (y : (ModuleCat.extendScalars πd).obj M) :
    y ∈ galoisFixed πd M ↔ ∃! x : M, oneTmul πd M x = y :=
  mem_galoisFixed_iff_existsUnique_oneTmul_eq _ _
    (Ramified.ringEquivGerm 𝕜 d) (Ramified.ringEquivGerm_algebraMap 𝕜 d) y

end TauCeti.meromorphicGerms
