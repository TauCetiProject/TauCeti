/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Coinvariants
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.RepresentationTheory.Semisimple

import TauCeti.RepresentationTheory.Coinvariants
import TauCeti.RepresentationTheory.Invariants
import TauCeti.RepresentationTheory.Subrepresentation

/-!
# Fixed vectors and coinvariants of semisimple representations

Let `ρ` be a representation of a group `G` on a vector space `V` over a field `k`. Its coinvariant
kernel `Representation.Coinvariants.ker ρ` is the subspace spanned by the vectors `ρ g v - v`. When
`ρ` is semisimple, `V` is spanned by the fixed vectors and the coinvariant kernel
(`Representation.invariants_sup_coinvariantsKer_eq_top`): the coinvariant kernel is a
subrepresentation, and each vector `v` of an invariant complement of it is fixed, because
`ρ g v - v` lies both in the complement and in the kernel. The sum is direct
(`Representation.isCompl_invariants_coinvariantsKer`): the vectors `ρ g v - v` lie in every
invariant complement of the fixed vectors.

For a representation preserving a form, the vectors `ρ g v - v` are orthogonal to the fixed vectors,
so this splitting is what decomposes a stable subspace along the fixed vectors, as for the fixed
vectors of a symplectic representation
(`TauCeti.SymplecticForm.inf_invariants_sup_inf_orthogonal_invariants_eq`).
-/

public section

namespace Representation

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
  (ρ : Representation k G V)

/-- **Fixed vectors and the coinvariant kernel span a semisimple representation.** Every vector of
a semisimple representation is a fixed vector plus an element of the coinvariant kernel, the span
of the vectors `ρ g v - v`. -/
theorem invariants_sup_coinvariantsKer_eq_top [ρ.IsSemisimpleRepresentation] :
    ρ.invariants ⊔ Coinvariants.ker ρ = ⊤ := by
  obtain ⟨D, hD⟩ := exists_isCompl ρ.coinvariantsKerSubrepresentation
  have hD' := Subrepresentation.isCompl_toSubmodule.2 hD
  rw [toSubmodule_coinvariantsKerSubrepresentation] at hD'
  have hDinv : D.toSubmodule ≤ ρ.invariants := fun v hv g ↦ by
    have h : ρ g v - v = 0 := Submodule.disjoint_def.1 hD'.disjoint _
      (Coinvariants.sub_mem_ker g v) (sub_mem (D.apply_mem_toSubmodule g hv) hv)
    exact sub_eq_zero.1 h
  rw [eq_top_iff, ← hD'.sup_eq_top, sup_comm]
  exact sup_le_sup_right hDinv _

/-- **A semisimple representation is the direct sum of its fixed vectors and its coinvariant
kernel.** -/
theorem isCompl_invariants_coinvariantsKer [ρ.IsSemisimpleRepresentation] :
    IsCompl ρ.invariants (Coinvariants.ker ρ) := by
  refine ⟨?_, codisjoint_iff.mpr ρ.invariants_sup_coinvariantsKer_eq_top⟩
  obtain ⟨D, hD⟩ := exists_isCompl ρ.invariantsSubrepresentation
  have hD' := Subrepresentation.isCompl_toSubmodule.2 hD
  rw [toSubmodule_invariantsSubrepresentation] at hD'
  -- The coinvariant kernel lies in the invariant complement `D` of the fixed vectors.
  refine hD'.disjoint.mono_right (Submodule.span_le.mpr ?_)
  rintro _ ⟨⟨g, v⟩, rfl⟩
  obtain ⟨a, ha, d, hd, rfl⟩ := Submodule.mem_sup.mp (hD'.sup_eq_top ▸ Submodule.mem_top (x := v))
  have ha' : ρ g a = a := (mem_invariants ρ a).mp ha g
  simpa [ha'] using sub_mem (D.apply_mem_toSubmodule g hd) hd

end Representation
