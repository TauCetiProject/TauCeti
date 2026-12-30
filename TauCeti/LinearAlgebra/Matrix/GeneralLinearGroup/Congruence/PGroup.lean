/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.PGroup
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.RingTheory.Noetherian.Nilpotent
import TauCeti.GroupTheory.PGroup.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.IdealEntries

/-!
# The kernel of reduction on `GL_n` is a `p`-group

Let `f : R →+* S` be a homomorphism of commutative rings whose kernel consists of nilpotent
elements, and let `p` be nilpotent in `R`; examples are the reductions `ℤ/pᵃ → ℤ/pᵇ` with
`1 ≤ b ≤ a`, and the reduction of an Artinian local ring to its residue field of characteristic
`p`. Then the kernel of `GL_n(R) → GL_n(S)` is a `p`-group
(`Matrix.GeneralLinearGroup.isPGroup_ker_map`). So an element of `GL_n(S)` of order prime to `p` in
the image of a subgroup of `GL_n(R)` lifts to an element of that subgroup of the same order.
-/

public section

namespace Matrix.GeneralLinearGroup

variable {n R S : Type*} [Fintype n] [DecidableEq n] [CommRing R] [CommRing S]

/-- If `p` is nilpotent in `R` and the kernel of `f : R →+* S` consists of nilpotent elements, then
the kernel of `GL_n(R) → GL_n(S)` is a `p`-group. -/
theorem isPGroup_ker_map {p : ℕ} (f : R →+* S) (hf : RingHom.ker f ≤ nilradical R)
    (hp : IsNilpotent (p : R)) : IsPGroup p (map f : GL n R →* GL n S).ker := by
  rw [map_eq_unitsMap]
  have hpM : IsNilpotent (p : Matrix n n R) := by
    simpa only [map_natCast] using hp.map (algebraMap R (Matrix n n R))
  refine RingHom.isPGroup_ker_unitsMap (f.mapMatrix (m := n)) (fun M hM ↦ ?_) hpM
  -- The entries of `M` generate a finitely generated ideal of nilpotents.
  have hI : IsNilpotent (Ideal.span (Set.range fun ij : n × n ↦ M ij.1 ij.2)) := by
    rw [Ideal.FG.isNilpotent_iff_le_nilradical (Submodule.fg_span (Set.finite_range _)),
      Ideal.span_le]
    rintro _ ⟨ij, rfl⟩
    refine hf (RingHom.mem_ker.2 ?_)
    rw [← map_apply (f := f), ← RingHom.mapMatrix_apply, hM, Matrix.zero_apply]
  exact isNilpotent_of_forall_apply_mem hI fun i k ↦ Ideal.subset_span ⟨(i, k), rfl⟩

end Matrix.GeneralLinearGroup
