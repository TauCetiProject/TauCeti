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
import TauCeti.Algebra.AlgebraicGroup.Representation.Faithful.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Representation.JordanDecomposition.Tangent
import TauCeti.Algebra.AlgebraicGroup.Representation.Kernel
import TauCeti.Algebra.AlgebraicGroup.Tangent.Representation.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Torus.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Torus.Differential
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
`Lie T` and a nilpotent one. This property of `Lie T` passes to `K ⊗ Lie T = Lie T_K` by
`LieSubalgebra.mem_baseChange_of_isSemisimple_toEnd`. If `S` is a torus of `G_K` that contains
`T_K`, then `Lie S` is commutative and consists of semisimple elements, so it lies in `Lie T_K`. In
characteristic zero this implies `S = T_K`.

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
    · exact isSemisimple_differential_of_mem_lieSubalgebra (G := .of k H) hT hx
  have hSJ : S ⊆ S.algebraicHullHopfIdeal.lieSubalgebra (B := k) :=
    S.subset_lieSubalgebra_algebraicHullHopfIdeal
  have hJI : S.algebraicHullHopfIdeal ≤ I :=
    le_of_lieSubalgebra_le_of_geometricallyConnected (hT.geometricallyConnected k _)
      fun x hx ↦ hSJ (Set.mem_insert_of_mem d hx)
  -- So it is `T`, by maximality.
  exact lieSubalgebra_antitone (((isMaximalTorus_iff _ _ _).mp hI).2 _ hJ hJI)
    (hSJ (Set.mem_insert d _))

section LieModule

omit [CharZero k] [Algebra.FiniteType k H]

/-- A representation of an affine group, as a module over its Lie algebra. -/
private noncomputable abbrev lieRingModule (M : Type u) [AddCommGroup M] [Module k M]
    [Comodule k H M] :
    LieRingModule (Module.Dual k (Bialgebra.CotangentSpace k H)) M :=
  .compLieHom M ((Comodule.differential (R := k) (H := H) (M := M)).comp
    Derivation.cotangentDualLieEquiv.toLieHom)

private theorem lieModule (M : Type u) [AddCommGroup M] [Module k M] [Comodule k H M] :
    letI := lieRingModule (H := H) M
    LieModule k (Module.Dual k (Bialgebra.CotangentSpace k H)) M :=
  .compLieHom M ((Comodule.differential (R := k) (H := H) (M := M)).comp
    Derivation.cotangentDualLieEquiv.toLieHom)

/-- This holds by the definition of `LieRingModule.compLieHom`. -/
private theorem toEnd_eq_differential {M : Type u} [AddCommGroup M] [Module k M] [Comodule k H M]
    (x : Module.Dual k (Bialgebra.CotangentSpace k H)) :
    letI := lieRingModule (H := H) M
    haveI := lieModule (H := H) M
    LieModule.toEnd k (Module.Dual k (Bialgebra.CotangentSpace k H)) M x =
      Comodule.differential (R := k) (H := H) (M := M) (Derivation.cotangentDualLieEquiv x) :=
  rfl

private theorem isFaithful {M : Type u} [AddCommGroup M] [Module k M] [Comodule k H M]
    (hM : Comodule.IsFaithful (k := k) (H := H) (V := M)) :
    letI := lieRingModule (H := H) M
    haveI := lieModule (H := H) M
    LieModule.IsFaithful k (Module.Dual k (Bialgebra.CotangentSpace k H)) M :=
  letI := lieRingModule (H := H) M
  haveI := lieModule (H := H) M
  ⟨fun x y h ↦ Derivation.cotangentDualLieEquiv.injective <| hM.differential_injective <|
    (toEnd_eq_differential x).symm.trans (h.trans (toEnd_eq_differential y))⟩

/-- The Lie algebra of a closed subgroup, as a subalgebra of the dual of the cotangent space. -/
private noncomputable abbrev lieDual (I : HopfIdeal k H) :
    LieSubalgebra k (Module.Dual k (Bialgebra.CotangentSpace k H)) :=
  (I.lieSubalgebra (B := k)).comap Derivation.cotangentDualLieEquiv.toLieHom

end LieModule

/-- Up to an element that acts nilpotently, a tangent vector that commutes with `T` is tangent
to `T`. -/
private theorem IsMaximalTorus.exists_mem_isNilpotent_toEnd_sub
    (hI : IsMaximalTorus k H I) {M : Type u} [AddCommGroup M] [Module k M] [Comodule k H M]
    (hM : Comodule.IsFaithful (k := k) (H := H) (V := M))
    {x : Module.Dual k (Bialgebra.CotangentSpace k H)} (hx : ∀ y ∈ lieDual I, ⁅y, x⁆ = 0) :
    letI := lieRingModule (H := H) M
    haveI := lieModule (H := H) M
    ∃ s ∈ lieDual I, IsNilpotent
      (LieModule.toEnd k (Module.Dual k (Bialgebra.CotangentSpace k H)) M (x - s)) := by
  let _ := lieRingModule (H := H) M
  have _ := lieModule (H := H) M
  have := hM.finite
  have := isFaithful hM
  let e := Derivation.cotangentDualLieEquiv (R := k) (H := H)
  obtain ⟨n, s, hxns, hns, h⟩ := (e x).exists_isNilpotent_isSemisimple_differential
  obtain ⟨n, rfl⟩ := e.surjective n
  obtain ⟨s, rfl⟩ := e.surjective s
  obtain rfl : x = n + s := e.injective (hxns.trans (map_add e n s).symm)
  have hn : IsNilpotent
      (LieModule.toEnd k (Module.Dual k (Bialgebra.CotangentSpace k H)) M (n + s - s)) := by
    rw [add_sub_cancel_right, toEnd_eq_differential]
    exact (h M).1
  have hs :
      (LieModule.toEnd k (Module.Dual k (Bialgebra.CotangentSpace k H)) M s).IsSemisimple := by
    rw [toEnd_eq_differential]
    exact (h M).2
  have hns' : ⁅n, s⁆ = 0 :=
    e.injective ((LieEquiv.map_lie e n s).trans (hns.trans (map_zero e).symm))
  have hsx : ⁅s, n + s⁆ = 0 := by rw [lie_add, lie_self, add_zero, ← lie_skew, hns', neg_zero]
  refine ⟨s, hI.mem_lieSubalgebra_of_isSemisimple_differential hM (fun y hy ↦ ?_) (h M).2, hn⟩
  obtain ⟨y, rfl⟩ := e.surjective y
  exact (LieEquiv.map_lie e y s).symm.trans <| (congrArg e <|
    LieModule.lie_eq_zero_of_isNilpotent_toEnd_sub M hs hn hsx (hx y hy)).trans (map_zero e)

section BaseChange

variable (K : Type u) [Field K] [Algebra k K]

omit [CharZero k] in
/-- The Lie algebra of `G_K`, as an extension of scalars. -/
private noncomputable def lieEquiv : K ⊗[k] Module.Dual k (Bialgebra.CotangentSpace k H) ≃ₗ⁅K⁆
    Derivation K (K ⊗[k] H) (Bialgebra.CounitAlgebra K (K ⊗[k] H) K) :=
  Derivation.tangentScalarExtensionLieEquiv.trans tangentBaseChangeLieEquiv

omit [CharZero k] in
private theorem lieEquiv_tmul (a : K) (x : Module.Dual k (Bialgebra.CotangentSpace k H)) :
    lieEquiv (H := H) K (a ⊗ₜ x) = a • tangentBaseChangeLieEquiv
      (Derivation.mapValue (Algebra.ofId k K) (Derivation.cotangentDualLieEquiv x)) := by
  rw [lieEquiv, LieEquiv.trans_apply, Derivation.tangentScalarExtensionLieEquiv_apply,
    Derivation.tangentScalarExtensionEquiv_tmul, map_smul, Derivation.cotangentDualLieEquiv_apply]

omit [CharZero k] in
private theorem lieEquiv_mem_iff (I : HopfIdeal k H)
    (x : K ⊗[k] Module.Dual k (Bialgebra.CotangentSpace k H)) :
    lieEquiv K x ∈ (CommHopfAlgCat.baseChangeHopfIdeal (K := K) I).lieSubalgebra (B := K) ↔
      x ∈ (lieDual I).baseChange K := by
  rw [lieEquiv, LieEquiv.trans_apply, Derivation.tangentScalarExtensionLieEquiv_apply,
    CommHopfAlgCat.tangentBaseChangeLieEquiv_mem_lieSubalgebra_baseChangeHopfIdeal_iff,
    tangentScalarExtensionEquiv_mem_lieSubalgebra_iff, LieSubalgebra.mem_baseChange_iff]
  have h : (I.lieSubalgebra (B := k)).toSubmodule.comap
      (Derivation.cotangentLinearEquiv (R := k) (A := H) (B := k)).toLinearMap =
      (lieDual I).toSubmodule := by
    ext y
    simp
  rw [h]

omit [CharZero k] in
/-- Under `lieEquiv`, the action of the Lie algebra of `G_K` on `K ⊗ M` is the extension of scalars
of the action of the Lie algebra of `G` on `M`. -/
private theorem toEnd_eq_differential_lieEquiv {M : Type u} [AddCommGroup M] [Module k M]
    [Comodule k H M] (x : K ⊗[k] Module.Dual k (Bialgebra.CotangentSpace k H)) :
    letI := lieRingModule (H := H) M
    haveI := lieModule (H := H) M
    letI := Comodule.baseChange (R := k) (H := H) (M := M) K
    LieModule.toEnd K (K ⊗[k] Module.Dual k (Bialgebra.CotangentSpace k H)) (K ⊗[k] M) x =
      Comodule.differential (R := K) (H := K ⊗[k] H) (M := K ⊗[k] M) (lieEquiv K x) := by
  let _ := lieRingModule (H := H) M
  have _ := lieModule (H := H) M
  let _ := Comodule.baseChange (R := k) (H := H) (M := M) K
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | tmul a x =>
    rw [lieEquiv_tmul, map_smul, Comodule.differential_tangentBaseChangeLieEquiv_mapValue,
      ← toEnd_eq_differential, ← LieModule.toEnd_baseChange, ← map_smul, TensorProduct.smul_tmul',
      smul_eq_mul, mul_one]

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
  have := hM.finite
  let _ := lieRingModule (H := H) M
  have _ := lieModule (H := H) M
  have := isFaithful hM
  let _ := Comodule.baseChange (R := k) (H := H) (M := M) K
  have hcocomm : Coalgebra.IsCocomm K ((K ⊗[k] H) ⧸ J.toIdeal) := hJ.isCocomm K _
  let e := lieEquiv (H := H) K
  obtain ⟨x, hx⟩ := e.surjective d
  have hxJ : e x ∈ J.lieSubalgebra (B := K) := hx ▸ hd
  have ht {s : Module.Dual k (Bialgebra.CotangentSpace k H)} (hs : s ∈ lieDual I) :
      e (1 ⊗ₜ s) ∈ (CommHopfAlgCat.baseChangeHopfIdeal (K := K) I).lieSubalgebra (B := K) :=
    (lieEquiv_mem_iff K I _).mpr (LieSubalgebra.tmul_mem_baseChange 1 hs)
  rw [← hx]
  refine (lieEquiv_mem_iff K I x).mpr <| LieSubalgebra.mem_baseChange_of_isSemisimple_toEnd
    (V := M) (fun s hs ↦ ?_) (fun y hy ↦ hI.exists_mem_isNilpotent_toEnd_sub hM hy)
    (fun y hy ↦ e.injective ?_) ?_
  · rw [toEnd_eq_differential_lieEquiv]
    exact isSemisimple_differential_of_mem_lieSubalgebra hTK (ht hs)
  · exact (LieEquiv.map_lie e _ x).trans <|
      (lie_eq_zero_of_mem_lieSubalgebra (lieSubalgebra_antitone hJI (ht hy)) hxJ).trans
        (map_zero e).symm
  · rw [toEnd_eq_differential_lieEquiv]
    exact isSemisimple_differential_of_mem_lieSubalgebra hJ hxJ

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
