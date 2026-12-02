/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Coinvariants
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.RepresentationTheory.Semisimple

import TauCeti.RepresentationTheory.Subrepresentation

/-!
# Fixed vectors and coinvariants of semisimple representations

Let `ρ` be a representation of a group `G` on a vector space `V` over a field `k`. Its coinvariant
kernel `Representation.Coinvariants.ker ρ` is the subspace spanned by the vectors `ρ g v - v`. When
`ρ` is semisimple, `V` is spanned by the fixed vectors and the coinvariant kernel
(`Representation.invariants_sup_coinvariantsKer_eq_top`): the coinvariant kernel is a
subrepresentation, and each vector `v` of an invariant complement of it is fixed, because
`ρ g v - v` lies both in the complement and in the kernel.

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
  let A : Subrepresentation ρ :=
    ⟨Coinvariants.ker ρ, fun g v hv ↦ by
      induction hv using Submodule.span_induction with
      | mem _ hv =>
        obtain ⟨⟨g', w⟩, rfl⟩ := hv
        have h : ρ g (ρ g' w - w) = (ρ (g * g') w - w) - (ρ g w - w) := by
          rw [map_mul, mul_apply_eq_comp, map_sub]
          abel
        rw [h]
        exact sub_mem (Coinvariants.sub_mem_ker _ _) (Coinvariants.sub_mem_ker _ _)
      | zero => simp
      | add _ _ _ _ hx hy => simpa only [map_add] using add_mem hx hy
      | smul a _ _ hx => simpa only [map_smul] using Submodule.smul_mem _ a hx⟩
  obtain ⟨D, hD⟩ := exists_isCompl A
  have hD' := Subrepresentation.isCompl_toSubmodule.2 hD
  have hDinv : D.toSubmodule ≤ ρ.invariants := fun v hv g ↦ by
    have h : ρ g v - v = 0 := Submodule.disjoint_def.1 hD'.disjoint _
      (Coinvariants.sub_mem_ker g v) (sub_mem (D.apply_mem_toSubmodule g hv) hv)
    exact sub_eq_zero.1 h
  rw [eq_top_iff, ← hD'.sup_eq_top, sup_comm]
  exact sup_le_sup_right hDinv _

end Representation
