/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Vanishing
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.Stabilizer.BaseChange
public import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive
public import Mathlib.RepresentationTheory.Semisimple
import TauCeti.RepresentationTheory.Subrepresentation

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

A subspace is stable under a group `Γ` of rational points exactly when it is stable under the
Zariski closure of `Γ`. Hence `Γ` acts semisimply on `M` exactly when `M` is completely reducible as
a representation of the closure
(`TauCeti.Comodule.isCompletelyReducible_corestrict_vanishingIdeal_iff`).

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapters 4 and 10.
-/

public section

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
  have key (W : Submodule k M) :
      W.stabilizerHopfIdeal (_root_.CommHopfAlgCat.quotient H I) = ⊥ ↔
        W.stabilizerHopfIdeal H ≤ I := by
    rw [Submodule.stabilizerHopfIdeal_corestrict_eq_bot_iff, ← HopfIdeal.toIdeal_le_toIdeal]
    exact Iff.of_eq (congrArg _ (_root_.CommHopfAlgCat.mkQuotient_ker H I))
  constructor
  · intro h W hW
    obtain ⟨Q, hQ⟩ := h.exists_isCompl
      (Subcomodule.ofSubmodule W ((Submodule.stabilizerHopfIdeal_eq_bot_iff W).mp
        ((key W).mpr hW)))
    refine ⟨Q.toSubmodule, hQ, (key _).mp ?_⟩
    exact (Submodule.stabilizerHopfIdeal_eq_bot_iff _).mpr fun m hm ↦ Q.coact_mem hm
  · intro h
    refine IsCompletelyReducible.of_exists_isCompl fun W ↦ ?_
    obtain ⟨W', hW', hW'I⟩ := h W.toSubmodule ((key _).mp
      ((Submodule.stabilizerHopfIdeal_eq_bot_iff _).mpr fun m hm ↦ W.coact_mem hm))
    exact ⟨Subcomodule.ofSubmodule W' ((Submodule.stabilizerHopfIdeal_eq_bot_iff W').mp
      ((key W').mpr hW'I)), hW'⟩

/-- A subspace is stable under the Zariski closure of a group `Γ` of rational points exactly when it
is stable under `Γ`. -/
theorem _root_.Submodule.stabilizerHopfIdeal_le_vanishingIdeal_iff (W : Submodule k M)
    (Γ : Subgroup (WithConv (H →ₐ[k] k))) :
    W.stabilizerHopfIdeal H ≤ HopfIdeal.vanishingIdeal Γ ↔
      ∀ g ∈ Γ, ∀ w ∈ W, basePointsRepresentation (R := k) (H := H) M g w ∈ W := by
  rw [HopfIdeal.le_vanishingIdeal_iff]
  refine ⟨fun h g hg w hw ↦ ?_, fun h g hg ↦ ?_⟩
  · rw [← (W.mem_quotientPointsSubgroup_stabilizerHopfIdeal_iff g).mp (h hg)]
    exact Submodule.mem_map_of_mem hw
  · refine (W.mem_quotientPointsSubgroup_stabilizerHopfIdeal_iff g).mpr
      (le_antisymm (Submodule.map_le_iff_le_comap.mpr (h g hg)) fun w hw ↦ ?_)
    exact ⟨_, h g⁻¹ (inv_mem hg) w hw, Representation.self_inv_apply _ g w⟩

/-- **Semisimplicity and Zariski closures.** A group `Γ` of rational points acts semisimply on a
representation `M` exactly when `M` is completely reducible as a representation of the Zariski
closure of `Γ`. -/
theorem isCompletelyReducible_corestrict_vanishingIdeal_iff
    (Γ : Subgroup (WithConv (H →ₐ[k] k))) :
    letI := Comodule.Corestrict (M := M)
      (_root_.CommHopfAlgCat.mkQuotient H (HopfIdeal.vanishingIdeal Γ)).hom.toCoalgHom
    IsCompletelyReducible k (_root_.CommHopfAlgCat.quotient H (HopfIdeal.vanishingIdeal Γ)) M ↔
      Representation.IsSemisimpleRepresentation
        ((basePointsRepresentation (R := k) (H := H) M).comp Γ.subtype) := by
  rw [isCompletelyReducible_corestrict_mkQuotient_iff]
  simp only [Submodule.stabilizerHopfIdeal_le_vanishingIdeal_iff]
  refine ⟨fun h ↦ ⟨fun S ↦ ?_⟩, fun h W hW ↦ ?_⟩
  · obtain ⟨W', hc, hW'⟩ := h S.toSubmodule fun g hg _ hw ↦ S.apply_mem_toSubmodule ⟨g, hg⟩ hw
    exact ⟨⟨W', fun g _ hw ↦ hW' g g.property _ hw⟩, Subrepresentation.isCompl_toSubmodule.1 hc⟩
  · obtain ⟨S, hS⟩ := h.exists_isCompl ⟨W, fun g _ hw ↦ hW g g.property _ hw⟩
    exact ⟨S.toSubmodule, Subrepresentation.isCompl_toSubmodule.2 hS,
      fun g hg _ hw ↦ S.apply_mem_toSubmodule ⟨g, hg⟩ hw⟩

end TauCeti.Comodule
