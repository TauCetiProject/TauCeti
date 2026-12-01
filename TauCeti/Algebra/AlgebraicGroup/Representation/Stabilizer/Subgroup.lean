/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.Stabilizer.BaseChange
public import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive

/-!
# Subrepresentations under closed subgroups

Let `M` be a representation of an affine group `G = Spec H` over a field `k`. A subspace `W ≤ M`
is a subrepresentation exactly when its stabilizer Hopf ideal is `⊥`
(`Submodule.stabilizerHopfIdeal_eq_bot_iff`). For the closed subgroup cut out by a Hopf ideal
`I`, the subspaces stable under the subgroup are therefore those whose stabilizer Hopf ideal lies
below `I`. So `M`, as a representation of the subgroup, is completely reducible exactly when every
such subspace has a complement of the same kind
(`TauCeti.Comodule.isCompletelyReducible_corestrict_mkQuotient_iff`). This is the form in which
the semisimplicity of a representation is checked through the stabilizers of subspaces, as for
the Mumford–Tate group of a polarizable Hodge structure.

## Main declarations

* `Submodule.stabilizerHopfIdeal_le_iff_exists_subcomodule_corestrict`:
  `W.stabilizerHopfIdeal H ≤ J` iff `W` is an `(H ⧸ J.toIdeal)`-subcomodule under corestriction.
* `TauCeti.Comodule.isCompletelyReducible_corestrict_mkQuotient_iff`: complete reducibility under
  a closed subgroup via stabilizer Hopf ideals.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapters 4 and 10.
-/

public section

namespace Submodule

open TauCeti

universe u v w

variable {k : Type u} {H : Type v} {M : Type w} [Field k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup M] [Module k M] [Comodule k H M]

/-- A subspace `W` of an `H`-comodule `M` has stabilizer Hopf ideal at most `J` if and only if `W`
is the underlying submodule of an `(H ⧸ J.toIdeal)`-subcomodule under corestriction. -/
theorem stabilizerHopfIdeal_le_iff_exists_subcomodule_corestrict
    (W : Submodule k M) (J : HopfIdeal k H) :
    W.stabilizerHopfIdeal H ≤ J ↔
      (letI : Comodule k (H ⧸ J.toIdeal) M :=
        Comodule.Corestrict
          (CommHopfAlgCat.mkQuotient (_root_.CommHopfAlgCat.of k H) J).hom.toCoalgHom
       ∃ N : Subcomodule k (H ⧸ J.toIdeal) M, N.toSubmodule = W) := by
  let _ : Comodule k (H ⧸ J.toIdeal) M :=
    Comodule.Corestrict (CommHopfAlgCat.mkQuotient (_root_.CommHopfAlgCat.of k H) J).hom.toCoalgHom
  have hbot : W.stabilizerHopfIdeal H ≤ J ↔ W.stabilizerHopfIdeal (H ⧸ J.toIdeal) = ⊥ := by
    rw [Submodule.stabilizerHopfIdeal_corestrict_eq_bot_iff, ← HopfIdeal.toIdeal_le_toIdeal]
    exact Iff.of_eq (congrArg ((W.stabilizerHopfIdeal H).toIdeal ≤ ·)
      (_root_.CommHopfAlgCat.mkQuotient_ker (_root_.CommHopfAlgCat.of k H) J)).symm
  rw [hbot, Submodule.stabilizerHopfIdeal_eq_bot_iff]
  exact ⟨fun h ↦ ⟨Subcomodule.ofSubmodule W h, rfl⟩,
    by rintro ⟨N, rfl⟩ w hw; exact N.coact_mem hw⟩

end Submodule

namespace TauCeti.Comodule

variable {k : Type*} [Field k] {H : _root_.CommHopfAlgCat k} {M : Type*} [AddCommGroup M]
  [Module k M] [Comodule k H M]

/-- **Complete reducibility under a closed subgroup.** Regard a representation `M` of `G` as a
representation of the closed subgroup cut out by a Hopf ideal `I`. It is completely reducible
exactly when every subspace stable under the subgroup (its stabilizer Hopf ideal lies below `I`)
has a complement stable under the subgroup. -/
theorem isCompletelyReducible_corestrict_mkQuotient_iff (I : HopfIdeal k H) :
    letI := Comodule.Corestrict (M := M) (_root_.CommHopfAlgCat.mkQuotient H I).hom.toCoalgHom
    IsCompletelyReducible k (_root_.CommHopfAlgCat.quotient H I) M ↔
      ∀ W : Submodule k M, W.stabilizerHopfIdeal H ≤ I →
        ∃ W' : Submodule k M, IsCompl W W' ∧ W'.stabilizerHopfIdeal H ≤ I := by
  let _ := Comodule.Corestrict (M := M) (_root_.CommHopfAlgCat.mkQuotient H I).hom.toCoalgHom
  constructor
  · intro h W hW
    obtain ⟨N, rfl⟩ := (W.stabilizerHopfIdeal_le_iff_exists_subcomodule_corestrict I).mp hW
    obtain ⟨Q, hQ⟩ := h.exists_isCompl N
    exact ⟨Q.toSubmodule, hQ,
      (Q.toSubmodule.stabilizerHopfIdeal_le_iff_exists_subcomodule_corestrict I).mpr ⟨Q, rfl⟩⟩
  · intro h
    refine IsCompletelyReducible.of_exists_isCompl fun W ↦ ?_
    obtain ⟨W', hW', hW'I⟩ := h W.toSubmodule
      ((W.toSubmodule.stabilizerHopfIdeal_le_iff_exists_subcomodule_corestrict I).mpr ⟨W, rfl⟩)
    obtain ⟨N', rfl⟩ := (W'.stabilizerHopfIdeal_le_iff_exists_subcomodule_corestrict I).mp hW'I
    exact ⟨N', hW'⟩

end TauCeti.Comodule
