/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.DefiningSubcomodule
public import TauCeti.Algebra.AlgebraicGroup.Representation.VectorStabilizer
public import TauCeti.Algebra.Coalgebra.Comodule.LinearHom
public import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# Linearly reductive closed subgroups as projector stabilizers

A closed subgroup with finitely generated defining ideal is the stabilizer of the vanishing
subspace in a finite-dimensional piece of the regular representation. If the subgroup is
linearly reductive, that subspace admits an equivariant projection. In the conjugation
representation on endomorphisms this projector is a vector whose stabilizer is the original
closed subgroup, as an equality of defining Hopf ideals. The Hom comodule identifies this
vector with a tensor in the dual of the finite regular subcomodule tensored with itself.

## References

* P. Deligne, *Hodge cycles on abelian varieties*, Proposition 3.1(b–c), pp. 22–23,
  <https://jmilne.org/math/Documents/Deligne82.pdf>. We use the projection onto the defining
  subspace directly in the endomorphism representation.
-/

public section

namespace TauCeti.HopfIdeal

universe u v

variable {k : Type u} [Field k] {H : _root_.CommHopfAlgCat.{v} k}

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
  have hV : Module.Finite k V := hFinite
  let : Module.Finite k V := hV
  let : Comodule k (H ⧸ I.toIdeal) V :=
    Comodule.Corestrict (CommHopfAlgCat.mkQuotient H I).hom.toCoalgHom
  let : Comodule k H (Module.End k V) := Comodule.linearHom
  obtain ⟨p, hp⟩ := Comodule.isCompletelyReducible_iff_forall_exists_hom.mp
    hred.isCompletelyReducible (I.definingSubcomodule V)
  rw [I.definingSubcomodule_toSubmodule] at hp
  refine ⟨V, hV, p.toLinearMap, hp, eq_of_forall_quotientPointsSubgroup_eq fun A ↦ ?_⟩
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
    obtain ⟨q, hq⟩ := hg
    have hpoint : CommHopfAlgCat.quotientPointsHom H I A q = g := hq
    rw [← hpoint, CommHopfAlgCat.quotientPointsHom_apply, WithConv.ofConv_toConv]
    simpa only [Comodule.endOfPoint_corestrict] using
      Comodule.baseChange_comp_endOfPoint p q.ofConv

end TauCeti.HopfIdeal
