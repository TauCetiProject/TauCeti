/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Sl2.Spectrum
public import TauCeti.Algebra.Lie.Sl2.TripleOrZero.Basic
public import TauCeti.LinearAlgebra.Eigenspace.ZeroEndomorphism

/-!
# The spectrum of the neutral element of a zero-inclusive triple

Let `t : TauCeti.IsSl2TripleOrZero h e f` be a zero-inclusive `sl₂` triple in a Lie algebra `L`
over a field `K` of characteristic zero and `M` a finite-dimensional `L`-module. For an `sl₂`
triple, `TauCeti/Algebra/Lie/Sl2/Spectrum.lean` shows that the eigenvalues of `h` on `M` are
integers and that `M` is spanned by the eigenspaces of `h` at the integers. This file extends these
statements to zero-inclusive triples. For the zero triple they hold because `h = 0`: then `M` is the
eigenspace of `h` at `0` and every other eigenspace vanishes.

These are the facts about the grading of a module by a zero-inclusive triple on which its weight
filtration (`TauCeti.weightFiltration`) rests: the eigenspaces at the integers exhaust the module.
That `e` and `f` shift them by `2` and `-2` is
`TauCeti.IsSl2TripleOrZero.lie_mem_eigenspace_add_two` and
`TauCeti.IsSl2TripleOrZero.lie_mem_eigenspace_sub_two`, in `TauCeti/Algebra/Lie/Sl2/Spectrum.lean`.

## Main results

* `TauCeti.IsSl2TripleOrZero.exists_int_of_hasEigenvalue` and
  `TauCeti.IsSl2TripleOrZero.eigenspace_toEnd_eq_bot_of_forall_ne_intCast`: the eigenvalues of `h`
  are integers.
* `TauCeti.IsSl2TripleOrZero.iSup_eigenspace_toEnd_intCast_eq_top`: a finite-dimensional module is
  spanned by the eigenspaces of `h` at the integers.

## References

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, §7.2.
* D. Ciubotaru and M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, §2.1, for the zero-inclusive convention.
-/

public section

open LieModule Module

namespace TauCeti

namespace IsSl2TripleOrZero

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

end Field

end IsSl2TripleOrZero

end TauCeti
