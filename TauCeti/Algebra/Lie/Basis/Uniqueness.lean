/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Basis.Basic
public import Mathlib.Algebra.Lie.Killing
import Mathlib.Algebra.Lie.Basis.Base
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.Algebra.Lie.AdjointAction.CartanConjugacy
import TauCeti.Algebra.Lie.Basis.Map
import TauCeti.Algebra.Lie.Killing.BaseChange
import TauCeti.Algebra.Lie.Killing.Basic
import TauCeti.LinearAlgebra.RootSystem.Weyl.Bases

/-!
# The Cartan matrix of a split semisimple Lie algebra is unique

Let `L` be a Lie algebra with nondegenerate Killing form over a field of characteristic zero. This
file proves that any two Lie algebra bases of `L` (`LieAlgebra.Basis`), whose Cartan subalgebras may
be different, have the same Cartan matrix up to a renumbering of the nodes. So the Cartan matrix is
an invariant of the Lie algebra.

## Outline of the proof

Extend the scalars to an algebraic closure. This does not change the Cartan matrix of a basis. Over
an algebraically closed field the two Cartan subalgebras are conjugate
(`LieSubalgebra.exists_map_intLieAlgebraLieEquiv_eq`), so we can assume that they are equal. Then
the two bases give two bases of one root system, and an element of the Weyl group carries one to the
other.

## Main results

* `LieAlgebra.Basis.exists_equiv_A_eq`: the Cartan matrix of a Lie algebra basis does not depend on
  the basis.

## References

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, §16.
* N. Bourbaki, *Lie Groups and Lie Algebras*, Chapters 7–9, Chapter VIII, §4.
-/

public section

open scoped TensorProduct

namespace LieAlgebra.Basis

variable {ι ι' K L : Type*} [Finite ι] [Finite ι'] [Field K] [CharZero K] [LieRing L]
  [LieAlgebra K L] [IsKilling K L] {H H' : LieSubalgebra K L}

/-- Over an algebraically closed field, two bases with the same Cartan subalgebra have the same
Cartan matrix. -/
private theorem exists_equiv_A_eq_of_isAlgClosed [IsAlgClosed K] (b : Basis ι H)
    (b' : Basis ι' H) : ∃ σ : ι ≃ ι', ∀ i j, b'.A (σ i) (σ j) = b.A i j := by
  have : FiniteDimensional K L := TauCeti.finite_of_isKilling
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite ι'
  have := b.isCartanSubalgebra
  obtain ⟨τ, hτ⟩ := b.base.exists_supportEquiv_cartanMatrix_eq b'.base
  refine ⟨(b.baseSupportEquiv.trans τ).trans b'.baseSupportEquiv.symm, fun i j ↦ ?_⟩
  have h := hτ (b.baseSupportEquiv i) (b.baseSupportEquiv j)
  rw [b.cartanMatrix_base_eq, b'.cartanMatrix_base_eq] at h
  simpa using h

/-- **The Cartan matrix of a split semisimple Lie algebra is unique.** Over a field of
characteristic zero, two bases of a Lie algebra with nondegenerate Killing form have the same Cartan
matrix, up to a renumbering of the nodes. Their Cartan subalgebras may be different. -/
theorem exists_equiv_A_eq (b : Basis ι H) (b' : Basis ι' H') :
    ∃ σ : ι ≃ ι', ∀ i j, b'.A (σ i) (σ j) = b.A i j := by
  have : FiniteDimensional K L := TauCeti.finite_of_isKilling
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite ι'
  let F := AlgebraicClosure K
  have : IsKilling F (F ⊗[K] L) := (TauCeti.isKilling_baseChange_iff K F L).2 inferInstance
  have := (b.baseChange F).isCartanSubalgebra
  have := (b'.baseChange F).isCartanSubalgebra
  let : LieAlgebra ℚ (F ⊗[K] L) := LieAlgebra.RestrictScalars.lieAlgebra ℚ F (F ⊗[K] L)
  obtain ⟨g, hg⟩ := (H.baseChange F).exists_map_intLieAlgebraLieEquiv_eq (H'.baseChange F)
  obtain ⟨c, hc⟩ : ∃ c : Basis ι' ((H.baseChange F).map (TauCeti.intLieAlgebraLieEquiv g).toLieHom),
      c.A = b'.A := hg ▸ ⟨b'.baseChange F, b'.baseChange_A F⟩
  simpa [hc] using ((b.baseChange F).map _).exists_equiv_A_eq_of_isAlgClosed c

end LieAlgebra.Basis
