/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra.Hypersurface
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra.KrullDimension
import TauCeti.Topology.KrullDimension.Finite

/-!
# Hypersurface sections of the projective line

On the projective line `ℙ¹ = Proj (Sym k²)` over a field `k`, a hypersurface `V₊(f)` of positive
degree meets every irreducible closed subset `Z` of positive dimension that it does not contain in
a nonempty finite set: the section has dimension `dim Z - 1 ≤ 0`. For `Z = ℙ¹` these are the roots
of the binary form `f`.
-/

public section

open AlgebraicGeometry

namespace TauCeti.Examples.ProjectiveLineHypersurface

universe u

variable {k : Type u} [Field k] {f : SymmetricAlgebra k (Fin 2 → k)} {m : ℕ}

/-- On the projective line, the hypersurface `V₊(f)` of a homogeneous `f` of positive degree meets
an irreducible closed subset `Z` of positive dimension with `Z ⊄ V₊(f)` in a nonempty finite set. -/
theorem nonempty_and_finite_inter_compl_basicOpen
    (hf : f ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin 2 → k) m) (hm : 0 < m)
    {Z : Set (Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin 2 → k)))}
    (hZ : IsIrreducible Z) (hZc : IsClosed Z) (hZd : 1 ≤ topologicalKrullDim Z)
    (hZf : ¬ Z ⊆ (Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin 2 → k))
      f : Set _)ᶜ) :
    (Z ∩ (Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin 2 → k))
        f : Set _)ᶜ).Nonempty ∧
      (Z ∩ (Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin 2 → k))
        f : Set _)ᶜ).Finite := by
  refine ⟨TauCeti.SymmetricAlgebra.nonempty_inter_compl_basicOpen hf hm hZc hZd, ?_⟩
  -- The section has dimension `dim Z - 1`, and `dim Z ≤ dim ℙ¹ ≤ 1`.
  have hP := TauCeti.SymmetricAlgebra.topologicalKrullDim_proj_le_of_finrank_eq_succ
    (k := k) (M := Fin 2 → k) (n := 1) (by simp)
  have hle : topologicalKrullDim ↥(Z ∩ (Proj.basicOpen
      (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin 2 → k)) f : Set _)ᶜ) + 1 ≤
        (0 : ℕ) + 1 := by
    rw [TauCeti.SymmetricAlgebra.topologicalKrullDim_inter_compl_basicOpen_add_one_of_isIrreducible
      hf hm hZ hZc hZd hZf]
    simpa using (topologicalKrullDim_subspace_le _ Z).trans hP
  exact Set.finite_coe_iff.mp (TauCeti.finite_of_topologicalKrullDim_le_zero
    (by exact_mod_cast (ENat.WithBot.add_le_add_natCast_right_iff (c := 1)).mp hle))

end TauCeti.Examples.ProjectiveLineHypersurface
