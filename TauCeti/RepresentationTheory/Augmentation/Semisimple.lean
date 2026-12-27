/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Semisimple
public import TauCeti.RepresentationTheory.Augmentation.Basic
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.RepresentationTheory.OfMulAction

/-!
# An obstruction to semisimplicity of transitive permutation representations

For a nonempty transitive `G`-set `X`, the permutation representation `k[X]` over a field `k`
is not semisimple if `(Nat.card X : k) = 0`
(`Representation.not_isSemisimpleRepresentation_ofMulAction`). This covers finite orbits whose
size vanishes in `k` and infinite orbits in every characteristic.

An invariant complement of the augmentation subrepresentation would be fixed pointwise: for
each vector `c` in the complement, `g • c - c` lies in both subrepresentations. By transitivity
the coefficients of `c` have a common value `a`, so its augmentation is `(Nat.card X : k) * a`.
For infinite `X`, finite support forces `a = 0`. In either case the complement would lie in the
augmentation subrepresentation, yet a basis vector has augmentation `1`.

Taking `X = G` gives `Representation.not_isSemisimpleRepresentation_leftRegular`, the converse
of Maschke's theorem for the regular representation. For finite `X`, compare
`TauCeti.isCompl_invariantLine_augmentationSubrepresentation_iff`, which tests whether the
invariant line itself complements the augmentation subrepresentation.
-/

public section

namespace Representation

open TauCeti

variable {k G : Type*} [Field k] [Group G]

/-- If `G` acts transitively on a nonempty set `X` and `(Nat.card X : k) = 0`, the permutation
representation `k[X]` is not semisimple. This includes every infinite transitive `G`-set. -/
theorem not_isSemisimpleRepresentation_ofMulAction {X : Type*} [MulAction G X]
    [MulAction.IsPretransitive G X] [Nonempty X] (hX : (Nat.card X : k) = 0) :
    ¬ (ofMulAction k G X).IsSemisimpleRepresentation := by
  intro
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨C, hC⟩ := exists_isCompl (augmentationSubrepresentation k G X)
  have haug : C ≤ augmentationSubrepresentation k G X := fun c hc ↦ by
    have hinv (g : G) : ofMulAction k G X g c = c :=
      Subrepresentation.apply_eq_self_of_disjoint hC.disjoint hc (by
        rw [mem_augmentationSubrepresentation_iff, map_sub, sumCoords_basis_ofMulAction, sub_self])
    have hcoeff (x : X) : c.coeff x = c.coeff x₀ := by
      obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G x₀ x
      exact coeff_smul_of_forall_ofMulAction_eq hinv g x₀
    simp only [mem_augmentationSubrepresentation_iff, Module.Basis.coe_sumCoords_eq_finsum,
      Module.Basis.coord_apply, MonoidAlgebra.basis_repr]
    rw [finsum_congr hcoeff, finsum_const, nsmul_eq_mul, hX, zero_mul]
  have htop := hC.sup_eq_top
  rw [sup_eq_left.2 haug] at htop
  have h1 : MonoidAlgebra.single x₀ (1 : k) ∈ augmentationSubrepresentation k G X :=
    htop ▸ Subrepresentation.mem_top
  simp at h1

/-- The left regular representation of `G` over `k` is not semisimple if `G` is infinite or
its finite order is zero in `k`. -/
theorem not_isSemisimpleRepresentation_leftRegular (hG : (Nat.card G : k) = 0) :
    ¬ (leftRegular k G).IsSemisimpleRepresentation :=
  not_isSemisimpleRepresentation_ofMulAction hG

end Representation
