/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Sl2.EigenspaceMap
public import TauCeti.Algebra.Lie.Sl2.TripleOrZero.Basic
public import TauCeti.LinearAlgebra.Eigenspace.ZeroEndomorphism

/-!
# The spectrum of the neutral element of a zero-inclusive triple

Let `t : TauCeti.IsSl2TripleOrZero h e f` be a zero-inclusive `sl₂` triple in a Lie algebra `L`
over a field `K` of characteristic zero and `M` a finite-dimensional `L`-module. For an `sl₂`
triple, `TauCeti/Algebra/Lie/Sl2/Spectrum.lean` shows that the eigenvalues of `h` on `M` are
integers and that `M` is the internal direct sum of the eigenspaces of `h` at the integers, and
`TauCeti/Algebra/Lie/Sl2/EigenspaceMap.lean` that the kernel of `e` is spanned by its vectors of
weight in `ℕ`. This file extends these statements to zero-inclusive triples. For the zero triple
they hold because `h = e = 0`: then `M` is the eigenspace of `h` at `0`, every other eigenspace
vanishes, and the kernel of `e` is all of `M`.

These are the facts about the grading of a module by a zero-inclusive triple on which its weight
filtration (`TauCeti.weightFiltration`) rests: the eigenspaces at the integers exhaust the module,
and `e` and `f` shift them by `2` and `-2`.

## Main results

* `TauCeti.IsSl2TripleOrZero.lie_mem_eigenspace_add_two` and
  `TauCeti.IsSl2TripleOrZero.lie_mem_eigenspace_sub_two`: `e` and `f` shift the eigenvalue of `h`
  by `2` and `-2`.
* `TauCeti.IsSl2TripleOrZero.exists_int_of_hasEigenvalue` and
  `TauCeti.IsSl2TripleOrZero.eigenspace_toEnd_eq_bot_of_forall_ne_intCast`: the eigenvalues of `h`
  are integers.
* `TauCeti.IsSl2TripleOrZero.iSup_eigenspace_toEnd_intCast_eq_top` and
  `TauCeti.IsSl2TripleOrZero.isInternal_eigenspace_toEnd_intCast`: a finite-dimensional module is
  the internal direct sum of the eigenspaces of `h` at the integers.
* `TauCeti.IsSl2TripleOrZero.ker_toEnd_e_eq_iSup_inf_eigenspace` and
  `TauCeti.IsSl2TripleOrZero.ker_toEnd_f_eq_iSup_inf_eigenspace`: the kernel of `e` is spanned by
  its vectors of weight `n : ℕ`, and the kernel of `f` by its vectors of weight `-n`.

## References

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, §7.2.
* D. Ciubotaru and M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, §2.1, for the zero-inclusive convention.
-/

public section

open LieModule Module

namespace TauCeti

namespace IsSl2TripleOrZero

/-! ### The raising and lowering operators shift eigenvalues -/

section Ladder

variable {K L M : Type*} [CommRing K] [LieRing L] [LieAlgebra K L] [AddCommGroup M] [Module K M]
  [LieRingModule L M] [LieModule K L M] {h e f : L} {v : M} {μ : K}

/-- The raising operator moves the `μ`-eigenspace of the neutral element into the
`μ + 2`-eigenspace. -/
theorem lie_mem_eigenspace_add_two (t : IsSl2TripleOrZero h e f)
    (hv : v ∈ (toEnd K L M h).eigenspace μ) :
    ⁅e, v⁆ ∈ (toEnd K L M h).eigenspace (μ + 2) := by
  rw [End.mem_eigenspace_iff, toEnd_apply_apply] at hv ⊢
  rw [leibniz_lie h e v, t.lie_h_e_smul K, hv, smul_lie, lie_smul, add_smul]
  abel

/-- The lowering operator moves the `μ`-eigenspace of the neutral element into the
`μ - 2`-eigenspace. -/
theorem lie_mem_eigenspace_sub_two (t : IsSl2TripleOrZero h e f)
    (hv : v ∈ (toEnd K L M h).eigenspace μ) :
    ⁅f, v⁆ ∈ (toEnd K L M h).eigenspace (μ - 2) := by
  rw [End.mem_eigenspace_iff, toEnd_apply_apply] at hv ⊢
  rw [leibniz_lie h f v, t.lie_lie_smul_f K, hv, neg_lie, smul_lie, lie_smul, sub_smul]
  abel

end Ladder

/-! ### Integrality of the eigenvalues -/

section Domain

variable {K L M : Type*} [CommRing K] [IsDomain K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
  [IsNoetherian K M] [IsTorsionFree K M] {h e f : L} {μ : K}

/-- **The eigenvalues of the neutral element are integers.** For the zero triple the only
eigenvalue is `0`. -/
theorem exists_int_of_hasEigenvalue (t : IsSl2TripleOrZero h e f)
    (hμ : (toEnd K L M h).HasEigenvalue μ) : ∃ z : ℤ, μ = (z : K) := by
  rcases eq_or_ne h 0 with rfl | hh
  · refine ⟨0, by_contra fun hne ↦ End.hasEigenvalue_iff.1 hμ ?_⟩
    rw [map_zero, End.zero_eigenspace_eq_bot (by simpa using hne)]
  · exact TauCeti.exists_int_of_hasEigenvalue (t.isSl2Triple hh) hμ

/-- **No eigenvalues off the integers.** The eigenspace of the neutral element at a scalar that is
not an integer is trivial. -/
theorem eigenspace_toEnd_eq_bot_of_forall_ne_intCast (t : IsSl2TripleOrZero h e f)
    (hμ : ∀ z : ℤ, μ ≠ (z : K)) : (toEnd K L M h).eigenspace μ = ⊥ := by
  by_contra hbot
  obtain ⟨z, hz⟩ := t.exists_int_of_hasEigenvalue (End.hasEigenvalue_iff.2 hbot)
  exact hμ z hz

end Domain

/-! ### The integral weight decomposition -/

section Field

variable {K L M : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M] [FiniteDimensional K M]
  {h e f : L}

/-- **The eigenspaces at the integers span.** A finite-dimensional module over a field of
characteristic zero is spanned by the eigenspaces of the neutral element of a zero-inclusive triple
at the integers. For the zero triple the eigenspace at `0` is already everything. -/
theorem iSup_eigenspace_toEnd_intCast_eq_top (t : IsSl2TripleOrZero h e f) :
    ⨆ z : ℤ, (toEnd K L M h).eigenspace (z : K) = ⊤ := by
  rcases eq_or_ne h 0 with rfl | hh
  · refine top_unique (le_iSup_of_le 0 ?_)
    simp
  · exact TauCeti.iSup_eigenspace_toEnd_intCast_eq_top (t.isSl2Triple hh)

/-- **The eigenspace decomposition at the integers.** The internal direct sum form of
`TauCeti.IsSl2TripleOrZero.iSup_eigenspace_toEnd_intCast_eq_top`. -/
theorem isInternal_eigenspace_toEnd_intCast (t : IsSl2TripleOrZero h e f) :
    DirectSum.IsInternal fun z : ℤ ↦ (toEnd K L M h).eigenspace (z : K) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    ((toEnd K L M h).eigenspaces_iSupIndep.comp (f := fun z : ℤ ↦ (z : K)) Int.cast_injective)
    t.iSup_eigenspace_toEnd_intCast_eq_top

/-- **The kernel of the lowering operator is graded by `-ℕ`.** The kernel of `f` is spanned by
the vectors it contains of weight `-n` for `h`, `n : ℕ`. For the zero triple the kernel is
everything and is the eigenspace at `0`. -/
theorem ker_toEnd_f_eq_iSup_inf_eigenspace (t : IsSl2TripleOrZero h e f) :
    LinearMap.ker (toEnd K L M f) =
      ⨆ n : ℕ, LinearMap.ker (toEnd K L M f) ⊓ (toEnd K L M h).eigenspace (-(n : K)) := by
  have := HasUniqueDiv.of_isTorsionFree K L
  rcases eq_or_ne h 0 with rfl | hh
  · refine le_antisymm (le_iSup_of_le 0 ?_) (iSup_le fun _ ↦ inf_le_left)
    simp [t.f_eq_zero_iff.mpr rfl]
  · exact (t.isSl2Triple hh).ker_toEnd_f_eq_iSup_inf_eigenspace

/-- **The kernel of the raising operator is graded by `ℕ`.** The kernel of `e` is spanned by the
vectors it contains of weight `n` for `h`, `n : ℕ`; it is
`TauCeti.IsSl2TripleOrZero.ker_toEnd_f_eq_iSup_inf_eigenspace` for the triple `(-h, f, e)`. -/
theorem ker_toEnd_e_eq_iSup_inf_eigenspace (t : IsSl2TripleOrZero h e f) :
    LinearMap.ker (toEnd K L M e) =
      ⨆ n : ℕ, LinearMap.ker (toEnd K L M e) ⊓ (toEnd K L M h).eigenspace (n : K) := by
  simpa using t.symm.ker_toEnd_f_eq_iSup_inf_eigenspace (K := K) (M := M)

end Field

end IsSl2TripleOrZero

end TauCeti
