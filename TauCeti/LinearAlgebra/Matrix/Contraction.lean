/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Instances.Matrix
import TauCeti.LinearAlgebra.Charpoly.Nilpotent

/-!
# Matrices that contract under conjugation

If the identity lies in the closure of the conjugates of a matrix,
the difference from the identity is nilpotent. In particular, elements
of a contracting horospherical subgroup act by unipotent matrices.
-/

public section

open Set Polynomial

namespace Matrix

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [TopologicalSpace R]
  [IsTopologicalRing R] [T2Space R]

/-- A matrix whose conjugates approach the identity is unipotent. -/
theorem isNilpotent_sub_one_of_one_mem_closure_conj {A : Matrix ι ι R}
    (h : (1 : Matrix ι ι R) ∈ closure (range fun g : (Matrix ι ι R)ˣ ↦
      (g : Matrix ι ι R) * A * (↑(g⁻¹) : Matrix ι ι R))) :
    IsNilpotent (A - 1) := by
  have hc := (isClosed_setOf_charpoly_eq (n := ι) (A - 1).charpoly).preimage
    (continuous_id.sub (continuous_const (y := (1 : Matrix ι ι R))))
  have he : ((1 : Matrix ι ι R) - 1).charpoly = (A - 1).charpoly := by
    refine closure_minimal ?_ hc h
    rintro _ ⟨g, rfl⟩
    -- Expand membership in the preimage to compare the two characteristic polynomials.
    change ((g : Matrix ι ι R) * A * (↑(g⁻¹) : Matrix ι ι R) - 1).charpoly = (A - 1).charpoly
    rw [← charpoly_units_conj g (A - 1)]
    simp [mul_sub, sub_mul]
  rw [sub_self, charpoly_zero] at he
  exact ⟨Fintype.card ι, Matrix.pow_eq_zero_of_charpoly_eq_X_pow he.symm⟩

end Matrix
