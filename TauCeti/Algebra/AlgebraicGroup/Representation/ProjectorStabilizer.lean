/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.DefiningSubcomodule
public import TauCeti.Algebra.AlgebraicGroup.Representation.VectorStabilizer
public import TauCeti.Algebra.Coalgebra.Comodule.LinearHom.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# Linearly reductive closed subgroups as projector stabilizers

In a finite-dimensional regular subcomodule containing generators of the defining ideal, an
equivariant projector onto the vanishing subspace has the closed subgroup as its stabilizer
in the conjugation representation on endomorphisms. The Hom comodule identifies this vector
with a tensor in the dual of the finite regular subcomodule tensored with itself.

## Main results

* `HopfIdeal.stabilizerHopfIdeal_eq_of_isProj` identifies the stabilizer Hopf ideal of a given
  equivariant projector with the defining ideal.
* `HopfIdeal.exists_finite_subcomodule_projector_stabilizer` obtains such a projector when the
  defining ideal is finitely generated and the subgroup is linearly reductive.

## References

* P. Deligne, *Hodge cycles on abelian varieties*, Proposition 3.1(b–c), pp. 22–23,
  <https://jmilne.org/math/Documents/Deligne82.pdf>. We use the projection onto the defining
  subspace directly in the endomorphism representation.
-/

public section

namespace TauCeti.HopfIdeal

universe u v

variable {k : Type u} [Field k] {H : _root_.CommHopfAlgCat.{v} k}

/-- A projector onto the defining subspace of a finite regular subcomodule `V` containing
generators of `I` has stabilizer Hopf ideal `I` if it is equivariant for the subgroup action
obtained by restricting the regular representation to the subgroup. -/
theorem stabilizerHopfIdeal_eq_of_isProj (I : HopfIdeal k H) (V : Subcomodule k H H)
    [Module.Finite k V] (hgen : I.toIdeal ≤ Ideal.span ((V : Set H) ∩ (I : Set H))) :
    letI : Comodule k (H ⧸ I.toIdeal) V :=
      Comodule.Corestrict (CommHopfAlgCat.mkQuotient H I).hom.toCoalgHom
    ∀ (p : Comodule.Hom k (H ⧸ I.toIdeal) V V),
      LinearMap.IsProj (I.definingSubspace V) p.toLinearMap →
      letI : Comodule k H (Module.End k V) := Comodule.linearHom
      Comodule.stabilizerHopfIdeal k H p.toLinearMap = I := by
  let : Comodule k (H ⧸ I.toIdeal) V :=
    Comodule.Corestrict (CommHopfAlgCat.mkQuotient H I).hom.toCoalgHom
  let : Comodule k H (Module.End k V) := Comodule.linearHom
  intro p hp
  refine eq_of_forall_quotientPointsSubgroup_eq fun A ↦ ?_
  ext g
  rw [Comodule.mem_quotientPointsSubgroup_stabilizerHopfIdeal_iff_endOfPoint,
    Comodule.endOfPoint_linearHom_one_tmul_eq_iff]
  constructor
  · intro hcomm
    apply I.mem_quotientPointsSubgroup_of_mapsTo_definingSubspace V hgen A g
    -- Commuting with the scalar-extended projector preserves its image.
    intro x hx
    rw [← hp.range, ← LinearMap.range_baseChange] at hx ⊢
    obtain ⟨y, rfl⟩ := hx
    exact ⟨Comodule.endOfPoint V g.ofConv y, LinearMap.congr_fun hcomm y⟩
  · intro hg
    -- The subgroup is the range of the underlying monoid hom, with the same point map.
    change g ∈ Set.range (CommHopfAlgCat.quotientPointsHom H I A) at hg
    obtain ⟨q, rfl⟩ := hg
    rw [CommHopfAlgCat.quotientPointsHom_apply, WithConv.ofConv_toConv]
    simpa only [Comodule.endOfPoint_corestrict] using
      Comodule.baseChange_comp_endOfPoint p q.ofConv

/-- A linearly reductive closed subgroup with finitely generated defining ideal `I` is the
scheme-theoretic stabilizer of a projector in the conjugation representation on the
endomorphisms of a finite regular subcomodule `V`. The projector has image the functions in
`V` vanishing on the subgroup. This characterization holds over every commutative value algebra. -/
theorem exists_finite_subcomodule_projector_stabilizer (I : HopfIdeal k H) (hI : I.toIdeal.FG)
    (hred : Coalgebra.IsLinearlyReductive.{u, v, u} k (H ⧸ I.toIdeal)) :
    ∃ (V : Subcomodule k H H) (hV : Module.Finite k V),
      letI : Module.Finite k V := hV
      letI : Comodule k H (Module.End k V) := Comodule.linearHom
      ∃ p : Module.End k V, LinearMap.IsProj (I.definingSubspace V) p ∧
        Comodule.stabilizerHopfIdeal k H p = I := by
  obtain ⟨V, hFinite, hgen⟩ := I.exists_finite_subcomodule_generating hI
  -- The subcomodule and its underlying submodule have the same carrier and module structure.
  have hV : Module.Finite k V := hFinite
  let : Comodule k (H ⧸ I.toIdeal) V :=
    Comodule.Corestrict (CommHopfAlgCat.mkQuotient H I).hom.toCoalgHom
  obtain ⟨p, hp⟩ := Comodule.isCompletelyReducible_iff_forall_exists_hom.mp
    hred.isCompletelyReducible (I.definingSubcomodule V)
  rw [I.definingSubcomodule_toSubmodule] at hp
  exact ⟨V, hV, p.toLinearMap, hp, I.stabilizerHopfIdeal_eq_of_isProj V hgen p hp⟩

end TauCeti.HopfIdeal
