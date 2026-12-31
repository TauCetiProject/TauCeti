/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import TauCeti.GroupTheory.GroupAction.ConjAct
import TauCeti.Algebra.GroupAction.OrbitRelQuotient.Map

/-!
# Conjugation-invariant sets of homomorphisms and their conjugacy classes

Let `S` be a set of homomorphisms `Γ →* G` invariant under conjugation by `G`, given as a
`SubMulAction (ConjAct G) (Γ →* G)`. Its orbit space maps injectively to the space
`Hom(Γ, G) / G` of all conjugacy classes of homomorphisms, and the image consists of the classes of
the elements of `S`. The topological counterpart, that this map is an open embedding when `S` is
open, is `SubMulAction.isOpenEmbedding_toConjugacyClass` in
`TauCeti.Topology.Algebra.PointwiseTopology.ConjugacyClass`.

## Main definitions

* `SubMulAction.toConjugacyClass`: the map from the orbit space of `S` to the conjugacy classes.

## Main results

* `SubMulAction.toConjugacyClass_injective`: the map is injective.
* `SubMulAction.conjugacyClass_mem_range_toConjugacyClass_iff`: the class of `ρ` is in the image
  exactly when `ρ ∈ S`.
-/

public section

noncomputable section

open MulAction Set

namespace SubMulAction

variable {Γ G : Type*} [Monoid Γ] [Group G] (S : SubMulAction (ConjAct G) (Γ →* G))

/-- The map from the orbit space of a conjugation-invariant set `S` of homomorphisms `Γ →* G` to
the space of all conjugacy classes of homomorphisms. -/
def toConjugacyClass : orbitRel.Quotient (ConjAct G) S → MonoidHom.ConjugacyClass Γ G :=
  S.subtype.orbitRelQuotientMap

/-- The map to the conjugacy classes sends the orbit of `ρ` to the conjugacy class of `ρ`. -/
@[simp]
theorem toConjugacyClass_mk (ρ : S) :
    S.toConjugacyClass (Quotient.mk _ ρ) = ρ.val.conjugacyClass :=
  (S.subtype.orbitRelQuotientMap_mk ρ).trans (MonoidHom.quotient_mk_eq_conjugacyClass _)

/-- Elements of `S` with the same conjugacy class are the same point of the orbit space of `S`. -/
theorem toConjugacyClass_injective : Function.Injective S.toConjugacyClass :=
  S.subtype.orbitRelQuotientMap_injective Subtype.val_injective Function.surjective_id

variable {S} in
/-- **The conjugacy class of `ρ` comes from `S` exactly when `ρ` is in `S`.** The simp priority is
above that of `Set.mem_range`, which would leave an existential statement. -/
@[simp high]
theorem conjugacyClass_mem_range_toConjugacyClass_iff {ρ : Γ →* G} :
    ρ.conjugacyClass ∈ range S.toConjugacyClass ↔ ρ ∈ S := by
  refine ⟨?_, fun h ↦ ⟨Quotient.mk _ ⟨ρ, h⟩, S.toConjugacyClass_mk _⟩⟩
  rintro ⟨c, hσ⟩
  induction c using Quotient.ind with | _ σ =>
  rw [toConjugacyClass_mk] at hσ
  obtain ⟨k, hk⟩ := MonoidHom.conjugacyClass_eq_iff.1 hσ.symm
  rw [hk, ← ConjAct.ofConjAct_toConjAct k, ← MonoidHom.conjAct_smul_def]
  exact S.smul_mem _ σ.property

end SubMulAction
