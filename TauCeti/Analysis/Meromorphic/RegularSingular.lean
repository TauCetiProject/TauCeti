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
products, duals, difference submodules and quotients.

For the holomorphically invertible representatives, see Jacques Sauloy,
*Systèmes aux q-différences singuliers réguliers*, §1.1.
-/

public noncomputable section

open Matrix
open scoped Manifold

namespace TauCeti

namespace FrobeniusModuleCat

/-- A local q-difference module is regular singular at zero when its semilinear automorphism
and inverse preserve a full lattice over the holomorphic germs. -/
abbrev IsRegularSingular {q : ℂˣ}
    (M : FrobeniusModuleCat (meromorphicGerms.rescale q).toRingEquiv.toRingHom) : Prop :=
  M.HasInvariantLattice (τ := (meromorphicGerms.rescale q).toRingEquiv)
    ((holomorphicStructureSheaf 𝓘(ℂ) ℂ).presheaf.stalk (0 : ℂ))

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
    (ρ := holomorphicStructureSheaf.rescale q)
    (toMeromorphicGerms_rescale q)).trans
      (exists_congr fun G ↦ (exists_congr fun _ ↦ eq_comm).trans
        (GeneralLinearGroup.mem_range_map_iff_of_injective (g := (A.gauge G).matrix)
          (toMeromorphicGerms_injective 0)))

end MatrixDifferenceSystem

end TauCeti
