/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.Matrix.InvariantLattice
public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.DiscreteValuationRing
public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Rescale
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map

/-!
# Regular singular q-difference modules

A meromorphic q-difference module is regular singular at zero if it has a full holomorphic
lattice stable under its Frobenius and its inverse. In coordinates, this is equivalent to
the existence of a meromorphic gauge whose transformed system matrix is holomorphically
invertible at zero. This supplies the holomorphic representatives used in constant
reduction. The invariant-lattice criterion also gives closure under direct sums, tensor
products, duals, difference submodules and quotients. The constant systems
`TauCeti.MatrixDifferenceSystem.ofConstant q C` with `C ∈ GLₙ(ℂ)` are regular singular.

For the holomorphically invertible representatives, see Jacques Sauloy,
*Systèmes aux q-différences singuliers réguliers*, §1.1.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits Function Matrix MonoidalCategory
open scoped Manifold

namespace TauCeti

namespace FrobeniusModuleCat

/-- A local q-difference module is regular singular at zero when its semilinear automorphism
and inverse preserve a full lattice over the holomorphic germs. -/
abbrev IsRegularSingular {q : ℂˣ}
    (M : FrobeniusModuleCat (meromorphicGerms.rescale q).toRingEquiv.toRingHom) : Prop :=
  M.HasInvariantLattice (τ := (meromorphicGerms.rescale q).toRingEquiv)
    ((holomorphicStructureSheaf 𝓘(ℂ) ℂ).presheaf.stalk (0 : ℂ))

open holomorphicStructureSheaf

variable {q : ℂˣ} {M N : FrobeniusModuleCat (meromorphicGerms.rescale q).toRingEquiv.toRingHom}

/-- The direct sum of two regular singular q-difference modules is regular singular. -/
theorem IsRegularSingular.biprod (hM : M.IsRegularSingular) (hN : N.IsRegularSingular) :
    (M ⊞ N).IsRegularSingular :=
  HasInvariantLattice.biprod (ρ := (holomorphicStructureSheaf.rescale q).toRingEquiv)
    (toMeromorphicGerms_rescale q) hM hN

/-- The tensor unit of local q-difference modules is regular singular. -/
theorem IsRegularSingular.tensorUnit :
    IsRegularSingular
      (𝟙_ (FrobeniusModuleCat (meromorphicGerms.rescale q).toRingEquiv.toRingHom)) :=
  HasInvariantLattice.tensorUnit (ρ := (holomorphicStructureSheaf.rescale q).toRingEquiv)
    (toMeromorphicGerms_rescale q)

/-- The tensor product of two regular singular q-difference modules is regular singular. -/
theorem IsRegularSingular.tensor (hM : M.IsRegularSingular) (hN : N.IsRegularSingular) :
    (M ⊗ N).IsRegularSingular :=
  HasInvariantLattice.tensor (ρ := (holomorphicStructureSheaf.rescale q).toRingEquiv)
    (toMeromorphicGerms_rescale q) hM hN

/-- The dual of a regular singular q-difference module is regular singular. -/
theorem IsRegularSingular.dual (hM : M.IsRegularSingular) :
    letI := HasInvariantLattice.finiteDimensional hM
    M.dual.IsRegularSingular :=
  HasInvariantLattice.dual (τ := (meromorphicGerms.rescale q).toRingEquiv)
    (ρ := (holomorphicStructureSheaf.rescale q).toRingEquiv)
    (toMeromorphicGerms_rescale q) hM

/-- A difference submodule of a regular singular q-difference module is regular singular. -/
theorem IsRegularSingular.of_injective (hN : N.IsRegularSingular) (f : M ⟶ N)
    (hf : Injective f.hom.f) : M.IsRegularSingular :=
  HasInvariantLattice.of_injective hN f hf

/-- A quotient of a regular singular q-difference module is regular singular. -/
theorem IsRegularSingular.of_surjective (hM : M.IsRegularSingular) (f : M ⟶ N)
    (hf : Surjective f.hom.f) : N.IsRegularSingular :=
  HasInvariantLattice.of_surjective hM f hf

/-- Regular singularity is invariant under isomorphism of q-difference modules. -/
theorem isRegularSingular_iff_of_iso (e : M ≅ N) : M.IsRegularSingular ↔ N.IsRegularSingular :=
  hasInvariantLattice_iff_of_iso e

end FrobeniusModuleCat

namespace MatrixDifferenceSystem

open holomorphicStructureSheaf

variable {q : ℂˣ}

/-- A meromorphic q-difference system is regular singular exactly when some meromorphic
gauge makes every entry of its coefficient matrix and its inverse holomorphic at zero. -/
theorem isRegularSingular_toFrobeniusModule_iff
    (A : MatrixDifferenceSystem (meromorphicGerms.rescale q).toRingEquiv.toRingHom) :
    A.toFrobeniusModule.IsRegularSingular ↔
      ∃ G : GL (Fin A.size) (meromorphicGerms ℂ 0),
        (∀ i j, (A.gauge G).matrix.val i j ∈ (toMeromorphicGerms 0).range) ∧
        ∀ i j, ((A.gauge G).matrix⁻¹).val i j ∈ (toMeromorphicGerms 0).range :=
  (A.hasInvariantLattice_toFrobeniusModule_iff (τ := (meromorphicGerms.rescale q).toRingEquiv)
    (ρ := (holomorphicStructureSheaf.rescale q).toRingEquiv)
    (toMeromorphicGerms_rescale q)).trans
      (exists_congr fun G ↦ (exists_congr fun _ ↦ eq_comm).trans
        (GeneralLinearGroup.mem_range_map_iff_of_injective (g := (A.gauge G).matrix)
          (toMeromorphicGerms_injective 0)))

-- Expose the size so that the matrix projection and gauge comparisons use `Fin n` directly.
/-- The constant `q`-difference system with coefficient matrix `C ∈ GLₙ(ℂ)` over `ℂ({z})`. -/
@[expose] def ofConstant (q : ℂˣ) {n : ℕ} (C : GL (Fin n) ℂ) :
    MatrixDifferenceSystem (meromorphicGerms.rescale q).toRingEquiv.toRingHom :=
  ⟨n, GeneralLinearGroup.map (algebraMap ℂ (meromorphicGerms ℂ 0)) C⟩

@[simp] theorem ofConstant_size (q : ℂˣ) {n : ℕ} (C : GL (Fin n) ℂ) :
    (ofConstant q C).size = n := (rfl)

@[simp] theorem ofConstant_matrix (q : ℂˣ) {n : ℕ} (C : GL (Fin n) ℂ) :
    (ofConstant q C).matrix = GeneralLinearGroup.map (algebraMap ℂ (meromorphicGerms ℂ 0)) C :=
  (rfl)

/-- A gauge equivalence to a constant system gives the corresponding matrix equation. -/
theorem map_mul_mul_inv_eq_of_gauge_eq_ofConstant {q : ℂˣ} {n : ℕ}
    {B G : GL (Fin n) (meromorphicGerms ℂ 0)} {C : GL (Fin n) ℂ}
    (h : (MatrixDifferenceSystem.mk (σ := (meromorphicGerms.rescale q).toRingEquiv.toRingHom)
      n B).gauge G = MatrixDifferenceSystem.ofConstant q C) :
    GeneralLinearGroup.map (meromorphicGerms.rescale q).toRingEquiv.toRingHom G * B * G⁻¹ =
      GeneralLinearGroup.map (algebraMap ℂ (meromorphicGerms ℂ 0)) C := by
  have hm := congrArg
    (fun S : MatrixDifferenceSystem (meromorphicGerms.rescale q).toRingEquiv.toRingHom ↦
      (⟨S.size, S.matrix⟩ : Σ k, GL (Fin k) (meromorphicGerms ℂ 0))) h
  simp only [MatrixDifferenceSystem.gauge_matrix, MatrixDifferenceSystem.ofConstant_matrix] at hm
  rw [GeneralLinearGroup.map_eq_unitsMap (meromorphicGerms.rescale q).toRingEquiv.toRingHom]
  exact eq_of_heq (Sigma.mk.inj hm).2

/-- Every constant `q`-difference system is regular singular at zero. -/
theorem isRegularSingular_ofConstant (q : ℂˣ) {n : ℕ} (C : GL (Fin n) ℂ) :
    (ofConstant q C).toFrobeniusModule.IsRegularSingular := by
  refine FrobeniusModuleCat.hasInvariantLattice_of_systemMatrix_eq_map
    (ρ := (holomorphicStructureSheaf.rescale q).toRingEquiv) (toMeromorphicGerms_rescale q)
    (Pi.basisFun (meromorphicGerms ℂ 0) (Fin n))
    (GeneralLinearGroup.map (algebraMap ℂ _) C) ?_
  have hsys := (ofConstant q C).systemMatrix_toFrobeniusModule
  dsimp only [ofConstant] at hsys ⊢
  refine hsys.trans ?_
  ext i j
  simp [GeneralLinearGroup.map_apply]

end MatrixDifferenceSystem

namespace FrobeniusModuleCat

/-- A `q`-difference module over `ℂ({z})` isomorphic to the realization of a constant system is
regular singular. -/
theorem isRegularSingular_of_iso_ofConstant {q : ℂˣ}
    {M : FrobeniusModuleCat (meromorphicGerms.rescale q).toRingEquiv.toRingHom} {n : ℕ}
    {C : GL (Fin n) ℂ} (e : M ≅ (MatrixDifferenceSystem.ofConstant q C).toFrobeniusModule) :
    M.IsRegularSingular :=
  (isRegularSingular_iff_of_iso e).mpr (MatrixDifferenceSystem.isRegularSingular_ofConstant q C)

end FrobeniusModuleCat

end TauCeti
