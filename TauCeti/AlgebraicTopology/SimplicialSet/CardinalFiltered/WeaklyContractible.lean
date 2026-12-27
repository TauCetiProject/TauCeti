/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import TauCeti.AlgebraicTopology.SimplicialSet.CardinalFiltered
public import TauCeti.AlgebraicTopology.SimplicialSet.WeaklyContractible
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.FiniteFactorization
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.Join

/-!
# Filtered simplicial sets are weakly contractible

Let `K` be a simplicial set such that every map `Y ⟶ K` from a finite simplicial set `Y` extends to
the cone `Y ⋆ Δ[0]`. Then `K` is weakly contractible
(`SSet.isWeaklyContractible_of_exists_join_extension`): every map from a finite simplicial set to
`K` factors through a cone, and cones are weakly contractible. In particular this holds when `K` is
`κ`-filtered for an infinite cardinal `κ` (`SSet.IsCardinalFiltered.isWeaklyContractible`). It is
not assumed that `K` is a quasicategory.

The cardinal has to be infinite: every nonempty simplicial set is `1`-filtered, since only the
empty simplicial set has fewer than one nondegenerate simplex.

## Main results

* `SSet.isWeaklyContractible_of_exists_join_extension`: a simplicial set in which every finite
  diagram has a cocone is weakly contractible.
* `SSet.IsCardinalFiltered.isWeaklyContractible`: a `κ`-filtered simplicial set is weakly
  contractible if `κ` is infinite.
* `SSet.isWeaklyContractible_nerve_iff_nonempty`: the nerve of a directed preorder is weakly
  contractible exactly when the preorder is nonempty.
* `SSet.not_isCardinalFiltered_boundary_two`: the boundary `∂Δ[2]` is not `κ`-filtered for infinite
  `κ`, although it is nonempty and connected.

## References

* J. Lurie, *Higher Topos Theory*, Lemma 5.3.1.20.
* J. Lurie, *Kerodon*, Proposition 9.1.1.17 (tag 02PH).
-/

public section

universe w u

open CategoryTheory Simplicial

namespace SSet

variable {K : SSet.{u}} {κ : Cardinal.{w}}

/-- A simplicial set `K` is weakly contractible if every map to `K` from a finite simplicial set `Y`
extends to the cone `Y ⋆ Δ[0]`, along the inclusion of `Y`. -/
theorem isWeaklyContractible_of_exists_join_extension
    (hK : ∀ ⦃Y : SSet.{u}⦄ [Y.Finite] (f : Y ⟶ K),
      ∃ F : join Y Δ[0] ⟶ K, join.inl Y Δ[0] ≫ F = f) : IsWeaklyContractible K :=
  isWeaklyContractible_iff_forall_finite_exists_comp_eq.2 fun Y _ f ↦
    let ⟨F, hF⟩ := hK f
    ⟨join Y Δ[0], inferInstance, join.inl Y Δ[0], F, hF⟩

/-- A `κ`-filtered simplicial set is weakly contractible if `κ` is infinite. -/
theorem IsCardinalFiltered.isWeaklyContractible [K.IsCardinalFiltered κ]
    (hκ : Cardinal.aleph0 ≤ κ) : IsWeaklyContractible K :=
  isWeaklyContractible_of_exists_join_extension fun _ _ f ↦
    exists_join_extension (hasCardinalLT_of_finite _ κ hκ) f

/-- The boundary `∂Δ[2]` is not `κ`-filtered for infinite `κ`, since it is not weakly
contractible. -/
theorem not_isCardinalFiltered_boundary_two (hκ : Cardinal.aleph0 ≤ κ) :
    ¬ (∂Δ[2] : SSet.{u}).IsCardinalFiltered κ := fun _ ↦
  not_isWeaklyContractible_boundary_two (IsCardinalFiltered.isWeaklyContractible hκ)

/-- The nerve of a directed preorder `P` is weakly contractible exactly when `P` is nonempty. -/
theorem isWeaklyContractible_nerve_iff_nonempty {P : Type u} [Preorder P] [IsDirectedOrder P] :
    IsWeaklyContractible (nerve P) ↔ Nonempty P := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
  · obtain ⟨x⟩ := IsWeaklyContractible.nonempty (K := nerve P)
    exact ⟨nerveEquiv x⟩
  · have : (nerve P).IsCardinalFiltered Cardinal.aleph0.{u} :=
      isCardinalFiltered_nerve_iff.2 fun s hs ↦
        have := (hasCardinalLT_aleph0_iff s).1 hs
        s.toFinite.bddAbove
    exact IsCardinalFiltered.isWeaklyContractible le_rfl

end SSet
