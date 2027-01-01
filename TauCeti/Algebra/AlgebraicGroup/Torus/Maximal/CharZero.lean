/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Tangent
public import TauCeti.Algebra.AlgebraicGroup.Representation.Differential
public import TauCeti.Algebra.AlgebraicGroup.Representation.Faithful.Basic
public import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Basic
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Smooth.LieAlgebra
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Tangent.BaseChange
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Tangent.Hull.Commutative
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Differential
import TauCeti.Algebra.AlgebraicGroup.Representation.JordanDecomposition.Tangent
import TauCeti.Algebra.AlgebraicGroup.Representation.Kernel
import TauCeti.Algebra.AlgebraicGroup.Tangent.Representation.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Torus.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Torus.Existence
import TauCeti.Algebra.AlgebraicGroup.Torus.SmoothConnected
import TauCeti.Algebra.Lie.AdjointAction.JordanChevalley
import TauCeti.Algebra.Lie.BaseChange.Toral

/-!
# Maximal tori in characteristic zero

Let `G` be an affine group of finite type over a field `k` of characteristic zero, and let `T` be a
maximal torus of `G`, that is, a torus defined over `k` which is not contained in a larger torus
defined over `k`. This file proves that `T_K` is a maximal torus of `G_K` for every field extension
`K` of `k`. In particular `G` has a torus over `k` that is a maximal torus over an algebraic closure
of `k`. Neither smoothness, nor connectedness, nor reductivity of `G` is needed.

Over an algebraically closed field the first statement is
`TauCeti.HopfIdeal.IsMaximalTorus.baseChange`, in every characteristic. Over other fields it goes
back to Grothendieck's theorem that a smooth affine group over any field has a torus over that field
which is a maximal torus over an algebraic closure (SGA 3, Exposé XIV, Théorème 1.1). The proof here
uses the Lie algebra, and it is special to characteristic zero.

The main step is over `k`. A tangent vector `d` of `G` at the identity that commutes with `Lie T`
and acts semisimply on a faithful representation lies in `Lie T`: the smallest closed subgroup whose
Lie algebra contains `Lie T` and `d` is a torus, and it contains `T`. By the Jordan decomposition
of tangent vectors, every tangent vector that commutes with `Lie T` is then the sum of an element of
`Lie T` and a nilpotent one. By `LieSubalgebra.mem_baseChange_of_isSemisimple_toEnd`, every
semisimple element of `K ⊗ Lie G = Lie G_K` that commutes with `Lie T` therefore lies in
`K ⊗ Lie T = Lie T_K`. If `S` is a torus of `G_K` that contains `T_K`, then `Lie S` is commutative
and consists of semisimple elements, so it lies in `Lie T_K`. In characteristic zero this implies
`S = T_K`.

## Main results

* `TauCeti.HopfIdeal.IsMaximalTorus.mem_lieSubalgebra_of_isSemisimple_differential`: a semisimple
  tangent vector that commutes with the Lie algebra of a maximal torus is tangent to the torus.
* `TauCeti.HopfIdeal.IsMaximalTorus.baseChange_of_charZero`: a maximal torus stays maximal after
  every field extension.
* `TauCeti.HopfIdeal.exists_forall_isMaximalTorus_baseChangeHopfIdeal`: there is a torus over `k`
  that is a maximal torus after every field extension.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §§7 and 18.2.
* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XIV, §1.
* J. S. Milne, *Algebraic Groups* (2017), §17.
-/

public section

open CategoryTheory
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.HopfIdeal

universe u

variable {k : Type u} [Field k] [CharZero k] {H : _root_.CommHopfAlgCat.{u} k}
  [Algebra.FiniteType k H] {I : HopfIdeal k H}

/-- **A semisimple tangent vector that commutes with a maximal torus is tangent to it.** Let `T` be
a maximal torus of an affine group of finite type over a field of characteristic zero, not
necessarily algebraically closed. If a tangent vector `d` at the identity commutes with `Lie T` and
acts semisimply on a faithful representation, then `d` lies in `Lie T`. -/
theorem IsMaximalTorus.mem_lieSubalgebra_of_isSemisimple_differential
    (hI : IsMaximalTorus k H I) {M : Type u} [AddCommGroup M] [Module k M] [Comodule k H M]
    (hM : Comodule.IsFaithful (k := k) (H := H) (V := M))
    {d : Derivation k H (Bialgebra.CounitAlgebra k H k)}
    (hd : ∀ e ∈ I.lieSubalgebra (B := k), ⁅e, d⁆ = 0)
    (hs : (Comodule.differential (R := k) (H := H) (M := M) d).IsSemisimple) :
    d ∈ I.lieSubalgebra (B := k) := by
  have hT := hI.torus
  have hcocomm : Coalgebra.IsCocomm k (H ⧸ I.toIdeal) := hT.isCocomm k _
  -- The hull of `Lie T` and `d` is a torus containing `T`.
  let S : Set (Derivation k H (Bialgebra.CounitAlgebra k H k)) :=
    insert d (I.lieSubalgebra (B := k))
  have hS : ∀ x ∈ S, ∀ y ∈ S, ⁅x, y⁆ = 0 := by
    rintro x (rfl | hx) y (rfl | hy)
    · exact lie_self _
    · rw [← lie_skew, hd y hy, neg_zero]
    · exact hd x hx
    · exact lie_eq_zero_of_mem_lieSubalgebra hx hy
  have hJ := torusCommHopfAlgProperty_quotient_algebraicHullHopfIdeal (H := .of k H) hS hM <| by
    rintro x (rfl | hx)
    · exact hs
    · exact (hT.multiplicativeType k _).isSemisimple_differential_of_mem_lieSubalgebra
        (G := .of k H) hx
  have hSJ : S ⊆ S.algebraicHullHopfIdeal.lieSubalgebra (B := k) :=
    S.subset_lieSubalgebra_algebraicHullHopfIdeal
  have hJI : S.algebraicHullHopfIdeal ≤ I :=
    le_of_lieSubalgebra_le_of_geometricallyConnected (hT.geometricallyConnected k _)
      fun x hx ↦ hSJ (Set.mem_insert_of_mem d hx)
  -- So it is `T`, by maximality.
  exact lieSubalgebra_antitone (((isMaximalTorus_iff _ _ _).mp hI).2 _ hJ hJI)
    (hSJ (Set.mem_insert d _))

/-- Up to an element that acts nilpotently, a tangent vector that commutes with `T` is tangent
to `T`. -/
private theorem IsMaximalTorus.exists_mem_isNilpotent_differential_sub
    (hI : IsMaximalTorus k H I) {M : Type u} [AddCommGroup M] [Module k M] [Comodule k H M]
    (hM : Comodule.IsFaithful (k := k) (H := H) (V := M))
    {x : Derivation k H (Bialgebra.CounitAlgebra k H k)}
    (hx : ∀ y ∈ I.lieSubalgebra (B := k), ⁅y, x⁆ = 0) :
    ∃ s ∈ I.lieSubalgebra (B := k),
      IsNilpotent (Comodule.differential (R := k) (H := H) (M := M) (x - s)) := by
  let _ := Comodule.differentialLieRingModule k H M
  have _ := Comodule.differentialLieModule k H M
  have := hM.isFaithful_differentialLieModule
  have := hM.finite
  obtain ⟨n, s, rfl, hns, h⟩ := x.exists_isNilpotent_isSemisimple_differential
  obtain ⟨m, hm⟩ : IsNilpotent (Comodule.differential (R := k) (H := H) (M := M) (n + s - s)) := by
    rw [add_sub_cancel_right]
    exact (h M).1
  have hsx : ⁅s, n + s⁆ = 0 := by rw [lie_add, lie_self, add_zero, ← lie_skew, hns, neg_zero]
  refine ⟨s, hI.mem_lieSubalgebra_of_isSemisimple_differential hM (fun y hy ↦ ?_) (h M).2,
    ⟨m, hm⟩⟩
  refine LieModule.lie_eq_zero_of_locallyNilpotent_toEnd_sub (K := k) M ?_ (fun v ↦ ⟨m, ?_⟩) hsx
    (hx y hy)
  · rw [Comodule.toEnd_eq_differential]
    exact (h M).2
  · rw [Comodule.toEnd_eq_differential, hm, LinearMap.zero_apply]

section BaseChange

variable (K : Type u) [Field K] [Algebra k K]

/-- **Maximal tori stay maximal after a field extension, in characteristic zero.** If `I` cuts out a
maximal torus `T` of an affine group `G` of finite type over a field `k` of characteristic zero,
then for every field extension `K` of `k` the base change of `I` cuts out a maximal torus of `G_K`.
Here `T` is only assumed to be maximal among the tori of `G` that are defined over `k`.

For algebraically closed `k`, in any characteristic, this is
`TauCeti.HopfIdeal.IsMaximalTorus.baseChange`. -/
theorem IsMaximalTorus.baseChange_of_charZero (hI : IsMaximalTorus k H I) :
    IsMaximalTorus K (CommHopfAlgCat.baseChange (K := K) H)
      (CommHopfAlgCat.baseChangeHopfIdeal (K := K) I) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have hTK := torusCommHopfAlgProperty.quotient_baseChangeHopfIdeal (H := .of k H) K hI.torus
  refine (isMaximalTorus_iff _ _ _).mpr ⟨hTK, fun J hJ hJI ↦ ?_⟩
  refine le_of_lieSubalgebra_le_of_geometricallyConnected (hJ.geometricallyConnected K _)
    fun d hd ↦ ?_
  obtain ⟨M, hM⟩ := Comodule.exists_isFaithful (k := k) (H := H)
  let _ : AddCommGroup M := Module.addCommMonoidToAddCommGroup k
  let _ := Comodule.differentialLieRingModule k H M
  have _ := Comodule.differentialLieModule k H M
  have := hM.isFaithful_differentialLieModule
  let _ := Comodule.baseChange (R := k) (H := H) (M := M) K
  have hcocomm : Coalgebra.IsCocomm K ((K ⊗[k] H) ⧸ J.toIdeal) := hJ.isCocomm K _
  let e := Derivation.tangentBaseChangeScalarLieEquiv k K H
  obtain ⟨x, rfl⟩ := e.surjective d
  have ht {s : Derivation k H (Bialgebra.CounitAlgebra k H k)} (hs : s ∈ I.lieSubalgebra (B := k)) :
      e (1 ⊗ₜ s) ∈ (CommHopfAlgCat.baseChangeHopfIdeal (K := K) I).lieSubalgebra (B := K) :=
    (CommHopfAlgCat.tangentBaseChangeScalarLieEquiv_mem_lieSubalgebra_baseChangeHopfIdeal_iff
      I _).mpr (LieSubalgebra.tmul_mem_baseChange 1 hs)
  refine (CommHopfAlgCat.tangentBaseChangeScalarLieEquiv_mem_lieSubalgebra_baseChangeHopfIdeal_iff
    I x).mpr <| LieSubalgebra.mem_baseChange_of_isSemisimple_toEnd (V := M) (fun s hs ↦ ?_)
      (fun y hy ↦ ?_) (fun y hy ↦ e.injective ?_) ?_
  · rw [← Comodule.differential_tangentBaseChangeScalarLieEquiv]
    exact (hTK.multiplicativeType K _).isSemisimple_differential_of_mem_lieSubalgebra (ht hs)
  · simpa only [Comodule.toEnd_eq_differential] using
      hI.exists_mem_isNilpotent_differential_sub hM hy
  · exact (LieEquiv.map_lie e _ x).trans <|
      (lie_eq_zero_of_mem_lieSubalgebra (lieSubalgebra_antitone hJI (ht hy)) hd).trans
        (map_zero e).symm
  · rw [← Comodule.differential_tangentBaseChangeScalarLieEquiv]
    exact (hJ.multiplicativeType K _).isSemisimple_differential_of_mem_lieSubalgebra hd

variable (k H) in
/-- **Existence of geometrically maximal tori in characteristic zero.** An affine group of finite
type over a field `k` of characteristic zero has a torus over `k` which is a maximal torus after
every field extension, for example over an algebraic closure of `k`. -/
theorem exists_forall_isMaximalTorus_baseChangeHopfIdeal :
    ∃ I : HopfIdeal k H, ∀ (K : Type u) [Field K] [Algebra k K],
      IsMaximalTorus K (CommHopfAlgCat.baseChange (K := K) H)
        (CommHopfAlgCat.baseChangeHopfIdeal (K := K) I) :=
  have ⟨I, hI⟩ := exists_isMaximalTorus (k := k) (H := .of k H)
  ⟨I, fun K _ _ ↦ hI.baseChange_of_charZero K⟩

end BaseChange

end TauCeti.HopfIdeal
