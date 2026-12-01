/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.InvariantForm
public import TauCeti.Algebra.AlgebraicGroup.Solvable.LieKolchin
import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Subcomodule
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Invariant Lagrangians for connected solvable groups

A finite-dimensional symplectic representation of a reduced connected solvable affine
group over an algebraically closed field has an invariant Lagrangian, in every
characteristic. More generally, an invariant alternating form, even a degenerate one,
admits a subrepresentation equal to its orthogonal complement.

Choose a maximal invariant isotropic subspace `W`. Its orthogonal complement is invariant.
If `W` is smaller than `Wᗮ`, Lie--Kolchin gives an eigenline in `Wᗮ/W`; its inverse image
is a larger invariant isotropic subspace, a contradiction. For a nondegenerate form the
resulting subspace has half the dimension of the representation.

An invariant Lagrangian allows ordinary Lie--Kolchin triangularization inside it. This
is the isotropic-subspace step in constructing complete invariant isotropic flags and
conjugating solvable subgroups of symplectic groups into flag stabilizers.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §10.5 and §11.
* J. S. Milne, *Algebraic Groups* (2017), §16 and §24.6.
-/

public section

open TauCeti
open scoped TensorProduct

namespace LinearMap.BilinForm

open LinearMap (BilinForm)

variable {k H M : Type*} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [IsReduced H] [ConnectedSpace (PrimeSpectrum H)]
  [Group.IsSolvable (WithConv (H →ₐ[k] k))]
  [AddCommGroup M] [Module k M] [Comodule k H M] [FiniteDimensional k M]

private theorem exists_isotropic_extension {B : BilinForm k M} (hB : B.IsAlt)
    (hinv : TauCeti.Representation.IsInvariantForm
      (Comodule.basePointsRepresentation (H := H) M) B)
    (N : Subcomodule k H M) (hN : N.toSubmodule ≤ B.orthogonal N.toSubmodule)
    (heq : N.toSubmodule ≠ B.orthogonal N.toSubmodule) :
    ∃ U : Subcomodule k H M, N.toSubmodule < U.toSubmodule ∧
      U.toSubmodule ≤ B.orthogonal U.toSubmodule := by
  let O := N.orthogonal B hinv
  have hO : O.toSubmodule = B.orthogonal N.toSubmodule :=
    Subcomodule.orthogonal_toSubmodule N B hinv
  -- Lie--Kolchin on `Nᗮ / N` gives a vector moved to a multiple of itself modulo `N`.
  obtain ⟨v, hvO, hvN, c, -, hv⟩ :=
    Comodule.exists_weightVector_mod_of_isSolvable N O (hO ▸ lt_of_le_of_ne hN heq)
  refine ⟨Subcomodule.ofBasePointsStable _
    (Comodule.basePointsRepresentation_mem_sup_span_singleton N hv), ?_, ?_⟩ <;>
    rw [Subcomodule.ofBasePointsStable_toSubmodule]
  · exact Submodule.lt_sup_iff_notMem.mpr hvN
  · exact hB.sup_span_singleton_le_orthogonal hN (hO ▸ hvO)

/-- An invariant alternating form on a representation of a connected solvable affine group
admits a subrepresentation equal to its orthogonal complement. The form may be degenerate. -/
theorem IsAlt.exists_subcomodule_eq_orthogonal_of_isSolvable {B : BilinForm k M} (hB : B.IsAlt)
    (hinv : TauCeti.Representation.IsInvariantForm
      (Comodule.basePointsRepresentation (H := H) M) B) :
    ∃ N : Subcomodule k H M, N.toSubmodule = B.orthogonal N.toSubmodule := by
  classical
  let S : Set (Submodule k M) := {W | ∃ N : Subcomodule k H M,
    N.toSubmodule = W ∧ W ≤ B.orthogonal W}
  obtain ⟨W, hW, hmax⟩ := WellFoundedGT.exists_maximal
    (inferInstance : WellFoundedGT (Submodule k M)) S
    ⟨⊥, ⊥, Subcomodule.bot_toSubmodule, bot_le⟩
  obtain ⟨N, rfl, hN⟩ := hW
  refine ⟨N, ?_⟩
  by_contra heq
  obtain ⟨U, hNU, hU⟩ := exists_isotropic_extension hB hinv N hN heq
  exact hNU.not_ge (hmax ⟨U, rfl, hU⟩ hNU.le)

/-- A symplectic representation of a reduced connected solvable affine group has an invariant
Lagrangian: a self-orthogonal subrepresentation of half the ambient dimension. This includes
characteristic two and the zero-dimensional representation. -/
theorem IsAlt.exists_lagrangian_subcomodule_of_isSolvable {B : BilinForm k M} (hB : B.IsAlt)
    (hnd : B.Nondegenerate)
    (hinv : TauCeti.Representation.IsInvariantForm
      (Comodule.basePointsRepresentation (H := H) M) B) :
    ∃ N : Subcomodule k H M, N.toSubmodule = B.orthogonal N.toSubmodule ∧
      2 * Module.finrank k N.toSubmodule = Module.finrank k M := by
  obtain ⟨N, hN⟩ := hB.exists_subcomodule_eq_orthogonal_of_isSolvable hinv
  refine ⟨N, hN, ?_⟩
  have hrank := B.finrank_add_finrank_orthogonal hB.isRefl N.toSubmodule
  rw [B.orthogonal_top_eq_bot hnd, inf_bot_eq, finrank_bot, add_zero, ← hN] at hrank
  omega

end LinearMap.BilinForm
