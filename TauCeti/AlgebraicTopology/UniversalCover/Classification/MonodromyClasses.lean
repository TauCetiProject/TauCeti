/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.UniversalCover.Classification.Pullback
public import TauCeti.AlgebraicTopology.FundamentalGroup.Homeomorph.Path
-- The transitivity comparison uses the defining equation of the permutation representation.
import all TauCeti.Algebra.GroupAction.PermutationRepresentation
import TauCeti.Topology.Covering.Monodromy.Connected
public import TauCeti.GroupTheory.GroupAction.ConjAct

/-!
# Monodromy of unnumbered finite connected covers

Numbering the fibre gives a permutation representation. Relabelling conjugates that
representation, so the conjugacy class is an invariant of the unnumbered cover.
-/

public section

open Equiv

namespace TauCeti

universe u

variable {X : TopCat.{u}} {x : X} {n : ℕ}

/-- The permutation representation obtained by reading monodromy through the fibre numbering. -/
noncomputable def ConnectedFiberNumberedCover.monodromyRepresentation
    (c : ConnectedFiberNumberedCover x n) :
    FundamentalGroup X x →* Perm (Fin n) :=
  c.ν.permCongrHom.toMonoidHom.comp (c.cover.isCoveringMap_proj.monodromyPerm x)

/-- Relabelling the fibre conjugates the numbered monodromy by the relabelling permutation. -/
theorem ConnectedFiberNumberedCover.monodromyRepresentation_smul
    (τ : Perm (Fin n)) (c : ConnectedFiberNumberedCover x n) :
    (τ • c).monodromyRepresentation =
      (MulAut.conj τ).toMonoidHom.comp c.monodromyRepresentation := by
  refine MonoidHom.ext fun γ => Equiv.ext fun i => ?_
  simp [monodromyRepresentation, ConnectedFiberNumberedCover.smul_ν, permCongr_apply,
    Perm.mul_apply, Perm.inv_def]

/-- Connectedness makes the numbered monodromy transitive. -/
theorem ConnectedFiberNumberedCover.monodromyRepresentation_isPretransitive
    [LocallyPathConnectedSpace X] (c : ConnectedFiberNumberedCover x n) :
    MulAction.IsPretransitive c.monodromyRepresentation.range (Fin n) := by
  let := c.cover.isCoveringMap_proj.fundamentalGroupMulAction x
  rw [monodromyRepresentation, ← c.cover.isCoveringMap_proj.toPermHom_eq_monodromyPerm,
    ← Equiv.permutationRepresentation.eq_def]
  exact (Equiv.isPretransitive_range_permutationRepresentation_iff c.ν).mpr
    (c.cover.isPretransitive_fiberAction x)

namespace ConnectedFiberNumberedCoverClass

/-- Numbered monodromy descends to isomorphism classes of fibre-numbered covers. -/
noncomputable def monodromyRepresentation : ConnectedFiberNumberedCoverClass x n →
    (FundamentalGroup X x →* Perm (Fin n)) :=
  lift ConnectedFiberNumberedCover.monodromyRepresentation fun _ _ h =>
    h.permCongrHom_comp_monodromyPerm_eq

@[simp]
theorem monodromyRepresentation_mk (c : ConnectedFiberNumberedCover x n) :
    (mk c).monodromyRepresentation = c.monodromyRepresentation :=
  lift_mk _ _ _

@[simp]
theorem monodromyRepresentation_smul (τ : Perm (Fin n)) (C : ConnectedFiberNumberedCoverClass x n) :
    (τ • C).monodromyRepresentation =
      (MulAut.conj τ).toMonoidHom.comp C.monodromyRepresentation := by
  obtain ⟨c, rfl⟩ := mk_surjective C
  simpa only [smul_mk, monodromyRepresentation_mk] using c.monodromyRepresentation_smul τ

end ConnectedFiberNumberedCoverClass

namespace ConnectedCoverClass

/-- The conjugacy class of the monodromy representation obtained using any fibre numbering. -/
noncomputable def monodromyClass (C : ConnectedCoverClass x n) :
    MonoidHom.ConjugacyClass (FundamentalGroup X x) (Perm (Fin n)) :=
  (ConnectedFiberNumberedCoverClass.forgetNumbering_surjective C).choose.monodromyRepresentation
    |>.conjugacyClass

@[simp]
theorem monodromyClass_forgetNumbering (C : ConnectedFiberNumberedCoverClass x n) :
    C.forgetNumbering.monodromyClass = C.monodromyRepresentation.conjugacyClass := by
  let N := ConnectedFiberNumberedCoverClass.forgetNumbering_surjective C.forgetNumbering
  obtain ⟨τ, hτ⟩ := ConnectedFiberNumberedCoverClass.forgetNumbering_eq_forgetNumbering_iff.mp
    N.choose_spec
  exact MonoidHom.conjugacyClass_eq_iff.mpr ⟨τ, by rw [← hτ, C.monodromyRepresentation_smul]⟩

/-- Numbering a representative computes the monodromy class of its underlying cover. -/
@[simp]
theorem monodromyClass_mk (c : ConnectedFiberNumberedCover x n) :
    (mk c.forgetNumbering).monodromyClass = c.monodromyRepresentation.conjugacyClass := by
  rw [← ConnectedFiberNumberedCoverClass.forgetNumbering_mk, monodromyClass_forgetNumbering,
    ConnectedFiberNumberedCoverClass.monodromyRepresentation_mk]

/-- Over a path-connected and locally path-connected base, monodromy up to conjugacy determines
the isomorphism class of a connected finite cover. -/
theorem monodromyClass_injective [PathConnectedSpace X] [LocallyPathConnectedSpace X] :
    Function.Injective (monodromyClass (x := x) (n := n)) := by
  intro C D h
  obtain ⟨N, rfl⟩ := ConnectedFiberNumberedCoverClass.forgetNumbering_surjective C
  obtain ⟨M, rfl⟩ := ConnectedFiberNumberedCoverClass.forgetNumbering_surjective D
  obtain ⟨c, rfl⟩ := ConnectedFiberNumberedCoverClass.mk_surjective N
  obtain ⟨d, rfl⟩ := ConnectedFiberNumberedCoverClass.mk_surjective M
  simp only [monodromyClass_forgetNumbering,
    ConnectedFiberNumberedCoverClass.monodromyRepresentation_mk] at h
  obtain ⟨τ, hτ⟩ := MonoidHom.conjugacyClass_eq_iff.mp h
  have hIso := ConnectedFiberNumberedCoverIso.of_permCongrHom_comp_monodromyPerm_eq
    (hτ.trans (d.monodromyRepresentation_smul τ).symm)
  apply ConnectedFiberNumberedCoverClass.forgetNumbering_eq_forgetNumbering_iff.mpr
  exact ⟨τ, (ConnectedFiberNumberedCoverClass.smul_mk τ d).trans
    (ConnectedFiberNumberedCoverClass.mk_eq_mk_iff.mpr hIso.symm)⟩

/-- The image consists of classes of transitive permutation representations of positive degree. -/
theorem mem_range_monodromyClass_iff [LocallyPathConnectedSpace X]
    [SemilocallySimplyConnectedSpace X] [PreconnectedSpace X]
    (r : MonoidHom.ConjugacyClass (FundamentalGroup X x) (Perm (Fin n))) :
    r ∈ Set.range monodromyClass ↔ n ≠ 0 ∧
      ∃ ρ : FundamentalGroup X x →* Perm (Fin n),
        ρ.conjugacyClass = r ∧ MulAction.IsPretransitive ρ.range (Fin n) := by
  constructor
  · rintro ⟨C, rfl⟩
    obtain ⟨N, rfl⟩ := ConnectedFiberNumberedCoverClass.forgetNumbering_surjective C
    obtain ⟨c, rfl⟩ := ConnectedFiberNumberedCoverClass.mk_surjective N
    exact ⟨c.forgetNumbering.ne_zero, c.monodromyRepresentation, by simp,
      c.monodromyRepresentation_isPretransitive⟩
  · rintro ⟨hn, ρ, hr, hρ⟩
    obtain ⟨c, hc⟩ := ConnectedFiberNumberedCover.exists_permCongrHom_comp_monodromyPerm_eq ρ hn hρ
    exact ⟨mk c.forgetNumbering, (monodromyClass_mk c).trans (congrArg _ hc |>.trans hr)⟩


/-- Postcomposing a cover projection by the inverse of `f` precomposes its monodromy by the
automorphism induced by `f`, read using any path to the image of the basepoint. -/
theorem monodromyClass_pullbackSelf {Y : Type u} [TopologicalSpace Y] {y : Y}
    (C : ConnectedCoverClass (X := TopCat.of Y) y n) (f : Y ≃ₜ Y)
    (γ : Path y (f y)) (h : f y ∈ connectedComponent y)
    (c : ConnectedFiberNumberedCover (X := TopCat.of Y) y n)
    (hc : mk c.forgetNumbering = C) :
    (C.pullbackSelf f h).monodromyClass =
      (c.monodromyRepresentation.comp (f.homeomorphMulAutOfPath γ).toMonoidHom).conjugacyClass := by
  rw [← hc, pullbackSelf_mk, ← c.forgetNumbering_basepointChange γ h,
    ← ConnectedFiberNumberedCover.forgetNumbering_pullback, monodromyClass_mk]
  apply congrArg MonoidHom.conjugacyClass
  rw [ConnectedFiberNumberedCover.monodromyRepresentation,
    ConnectedFiberNumberedCover.permCongrHom_comp_monodromyPerm_pullback,
    ConnectedFiberNumberedCover.permCongrHom_comp_monodromyPerm_basepointChange]
  refine MonoidHom.ext fun g => ?_
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    Homeomorph.homeomorphMulAutOfPath_apply, FundamentalGroup.homeomorphMulEquivOfEq_apply,
    FundamentalGroup.mapOfEq_rfl, ConnectedFiberNumberedCover.monodromyRepresentation]

end ConnectedCoverClass

end TauCeti
