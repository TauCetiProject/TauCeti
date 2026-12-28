/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Tangent
public import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace

/-!
# Weights of the Lie algebra of a closed subgroup

Let a diagonalizable group `D(M)` map to a closed subgroup `K` of an affine group `G`. The adjoint
action of `D(M)` on `Lie G` preserves `Lie K`, so `Lie K` is the sum of its intersections with the
weight spaces of `Lie G`.

## Main declarations

* `TauCeti.HopfIdeal.lieSubalgebra_toSubmodule_eq_iSup_inf_adjointWeightSpace`: the weight
  decomposition of the Lie algebra of a closed subgroup.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapters 10 and 12.
-/

public section

open Module

namespace TauCeti.HopfIdeal

universe u

variable {k H M : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [CommGroup M]

/-- **The Lie algebra of a closed subgroup is the sum of its intersections with the adjoint weight
spaces** of a diagonalizable group mapping to it. The ideal `I` cuts out the closed subgroup, and
`hπ` says that `π : D(M) → G` factors through it. -/
theorem lieSubalgebra_toSubmodule_eq_iSup_inf_adjointWeightSpace (I : HopfIdeal k H)
    (π : H →ₐc[k] MonoidAlgebra k M) (hπ : ∀ x ∈ I, π x = 0) :
    (I.lieSubalgebra (B := k)).toSubmodule =
      ⨆ α : M, (I.lieSubalgebra (B := k)).toSubmodule ⊓
        (Derivation.adjointWeightSpace π α).map
          (Derivation.cotangentLinearEquiv (R := k) (A := H) (B := k) :
            Dual k (Bialgebra.CotangentSpace k H) →ₗ[k]
              Derivation k H (Bialgebra.CounitAlgebra k H k)) := by
  classical
  refine le_antisymm ?_ (iSup_le fun _ ↦ inf_le_left)
  let q := Bialgebra.Quotient.mkBialgHom (R := k) I.toIdeal
  let π' : H ⧸ I.toIdeal →ₐc[k] MonoidAlgebra k M :=
    Bialgebra.Quotient.liftBialgHom I.toIdeal π fun x hx ↦ hπ x hx
  have hπ' : π'.comp q = π := Bialgebra.Quotient.liftBialgHom_comp_mkBialgHom I.toIdeal π _
  intro d hd
  obtain ⟨d', rfl⟩ := (LieHom.mem_range _ _).mp (I.lieSubalgebra_eq_range (B := k) ▸ hd)
  obtain ⟨y, rfl⟩ := (Derivation.cotangentLinearEquiv (R := k) (B := k)).surjective d'
  have hy : y ∈ ⨆ α, Derivation.adjointWeightSpace π' α := by
    rw [(Derivation.isInternal_adjointWeightSpace π').submodule_iSup_eq_top]
    exact Submodule.mem_top
  let F := (I.quotientLieHom (B := k)).toLinearMap ∘ₗ
    (Derivation.cotangentLinearEquiv (R := k) (A := H ⧸ I.toIdeal) (B := k)).toLinearMap
  suffices h : (⨆ α, Derivation.adjointWeightSpace π' α).map F ≤ _ from h ⟨y, hy, rfl⟩
  rw [Submodule.map_iSup]
  refine iSup_mono fun α ↦ ?_
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨I.lieSubalgebra_eq_range (B := k) ▸ LieHom.mem_range_self _ _,
    Derivation.dualCotangentMap q z, ?_, ?_⟩
  · rw [← hπ']
    exact BialgHom.dualCotangentMap_mem_adjointWeightSpace q π' α hz
  · exact (Derivation.cotangentLinearEquiv_dualCotangentMap q z).trans
      (I.quotientLieHom_apply _).symm

end TauCeti.HopfIdeal
