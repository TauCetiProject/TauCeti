/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.Isomorphism
public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.Basic
import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.Existence
import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.IsomorphismTheorem

/-!
# The dual group in characteristic zero

Let `G` be a reductive group over a field `k`, with an absolute root datum `(X, Φ, Y, Φ^∨)` and a
base `Δ`. Its **dual group** over a field `K` of characteristic zero, for example over `ℂ`, is the
split reductive group over `K` with a pinning whose based root datum is `(Y, Φ^∨, X, Φ)` with
the base `Δ^∨`. In particular `Y` is the character lattice of its maximal torus.

The dual group exists by the existence theorem for pinned reductive groups
(`RootPairing.Base.exists_pinning_rootModel`), from which it is chosen. By the isomorphism theorem
it is unique up to a unique isomorphism which matches the pinnings and the identifications of the
based root data. The field `K` is not related to `k`, which can have any characteristic.
This is the dual group over the field `K` only, and not the split reductive group scheme over `ℤ`
with the same based root datum.

## Main definitions

* `TauCeti.AbsoluteRootData.dualGroup`: the dual group, as a coordinate Hopf algebra.
* `TauCeti.AbsoluteRootData.dualPinning`: its pinning.
* `TauCeti.AbsoluteRootData.dualRootModel`: the identification of the based root datum of the
  pinning with the dual of the based root datum of `G`.

## Main results

* `TauCeti.AbsoluteRootData.existsUnique_dualGroup_isPinnedIso`: the uniqueness of the dual group.

## References

* A. Borel, *Automorphic L-functions*, §2.
* K. Buzzard, T. Gee, *The conjectural connections between automorphic representations and Galois
  representations*, §2.1.
* B. Conrad, *Reductive Group Schemes* (2014), Theorems 6.1.16 and 6.1.17.
-/

public section

noncomputable section

open Module

namespace TauCeti.AbsoluteRootData

universe u v

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}
  {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : AbsoluteRootData H ι X Y)
  (K : Type v) [Field K] [CharZero K]

/-- The existence theorem for the dual based root datum. -/
private theorem exists_dualGroup :
    ∃ (L : CommHopfAlgCat.{v} K) (_ : Algebra.FiniteType K L) (_ : Algebra.Smooth K L)
      (p : Pinning K L (finrank ℤ Y)), Nonempty (p.torus.RootModel p.borel D.base.flip) := by
  have := D.finite_index
  have := TorusCommHopfAlgCat.cocharacterLattice_module_finite D.torusObj
  have : Module.Finite ℤ Y := .equiv D.cocharacterEquiv.symm
  exact D.base.flip.exists_pinning_rootModel K

/-- **The dual group** over a field `K` of characteristic zero of a reductive group with an absolute
root datum `D`, as a coordinate Hopf algebra. It is the group with a pinning `D.dualPinning K` whose
based root datum is dual to that of `D` (`TauCeti.AbsoluteRootData.dualRootModel`). -/
def dualGroup : CommHopfAlgCat.{v} K :=
  (D.exists_dualGroup K).choose

/-- The dual group is of finite type. -/
instance finiteType_dualGroup : Algebra.FiniteType K (D.dualGroup K) :=
  (D.exists_dualGroup K).choose_spec.choose

/-- The dual group is smooth. -/
instance smooth_dualGroup : Algebra.Smooth K (D.dualGroup K) :=
  (D.exists_dualGroup K).choose_spec.choose_spec.choose

/-- **The pinning of the dual group**: a split maximal torus, a Borel subgroup containing it, and
root vectors for the simple roots. It contains the proof that the dual group is reductive
(`TauCeti.Pinning.reductive`). -/
def dualPinning : Pinning K (D.dualGroup K) (finrank ℤ Y) :=
  (D.exists_dualGroup K).choose_spec.choose_spec.choose_spec.choose

/-- **The based root datum of the dual group** is the dual of the based root datum of `D`. The
characters of the maximal torus of the dual group are the coweights `Y` of `D`, its roots are the
coroots of `D`, and its simple roots are the simple coroots. -/
def dualRootModel : (D.dualPinning K).torus.RootModel (D.dualPinning K).borel D.base.flip :=
  (D.exists_dualGroup K).choose_spec.choose_spec.choose_spec.choose_spec.some

/-- **Uniqueness of the dual group.** A pinned group whose based root datum is identified with the
dual of that of `D` is isomorphic to the dual group, by exactly one isomorphism which matches the
pinnings and the identifications of the based root data. -/
theorem existsUnique_dualGroup_isPinnedIso {L : CommHopfAlgCat.{v} K} [Algebra.FiniteType K L]
    [Algebra.Smooth K L] {q : Pinning K L (finrank ℤ Y)}
    (N : q.torus.RootModel q.borel D.base.flip) :
    ∃! f : D.dualGroup K ≅ L,
      (D.dualRootModel K).IsPinnedIso N (RootPairing.Equiv.id D.rootDatum.flip) f := by
  obtain ⟨f, hf, -⟩ :=
    (D.dualRootModel K).existsUnique_pinning_comapOfIso_eq_reindex N _ D.base.flip.map_id
  have hf' : (D.dualRootModel K).IsPinnedIso N (RootPairing.Equiv.id D.rootDatum.flip) f :=
    SplitMaximalTorus.RootModel.isPinnedIso_iff.mpr <| hf.trans <|
      congrArg (D.dualPinning K).reindex <|
        AddEquiv.ext <| (D.dualRootModel K).characterEquiv.surjective.forall.mpr fun y ↦ by simp
  exact ⟨f, hf', fun _ h ↦ h.eq hf'⟩

end TauCeti.AbsoluteRootData
