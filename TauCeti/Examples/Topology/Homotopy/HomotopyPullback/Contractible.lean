/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.HomotopyPullback.Contractible
public import TauCeti.Topology.UnitInterval.Contractible
import TauCeti.Topology.Homotopy.Contractible

/-!
# Homotopy-cartesian squares over contractible spaces: checks

* Over a one-point corner `B'`, the map `H.toMappingPathFiber K` of the contractible-corner
  criterion is, up to homotopy, the comparison map `E' → HomotopyPullback p h` read in the homotopy
  fibre of `p` through `TauCeti.HomotopyPullback.uniqueRightHomeomorph`. So the criterion is then
  the definition of homotopy-cartesian squares, up to that homeomorphism.
* For the identities of `[0, 1]`, the homotopy pullback is homotopy equivalent to `[0, 1] × [0, 1]`
  and contractible, while the strict pullback is the diagonal. Both are contractible, so the
  comparison from the strict pullback to the homotopy pullback is a weak homotopy equivalence.
-/

open ContinuousMap TauCeti unitInterval

section PointCorner

variable {E B E' B' : Type*} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace E']
  [TopologicalSpace B'] [Unique B'] {α : C(E', E)} {p : C(E, B)} {p' : C(E', B')} {h : C(B', B)}

/-- Over a one-point corner, a square is homotopy-cartesian exactly when the comparison map, read
in the homotopy fibre of `p` over the image of the point, is a weak homotopy equivalence. -/
example (H : (p.comp α).Homotopy (h.comp p')) :
    H.IsHomotopyCartesian ↔ ((HomotopyPullback.uniqueRightHomeomorph p h).toContinuousMap.comp
      (HomotopyPullback.lift α p' H)).IsWeakHomotopyEquivalence := by
  rw [Homotopy.isHomotopyCartesian_iff]
  exact (Homeomorph.isWeakHomotopyEquivalence _).postcomp_iff.symm

/-- Over a one-point corner, the map of the contractible-corner criterion is homotopic to that
comparison map: it differs from it by appending to each path a path in the image of the point. -/
example (H : (p.comp α).Homotopy (h.comp p')) (K : p'.Homotopy (const E' default)) :
    (H.toMappingPathFiber K).Homotopic
      ((HomotopyPullback.uniqueRightHomeomorph p h).toContinuousMap.comp
        (HomotopyPullback.lift α p' H)) := by
  have heq : H.toMappingPathFiber K = (MappingPathFiber.transport p (Path.refl _)).comp
      ((HomotopyPullback.uniqueRightHomeomorph p h).toContinuousMap.comp
        (HomotopyPullback.lift α p' H)) := by
    ext e' : 1
    refine MappingPathFiber.ext _ _ (by simp) fun t ↦ ?_
    simp only [MappingPathFiber.coe_toPath, Homotopy.toMappingPathFiber_val_snd_apply,
      ContinuousMap.comp_apply, MappingPathFiber.toPath_transport_apply, Path.trans_apply,
      Homotopy.trans_apply]
    split_ifs
    · simp
    · simp [Subsingleton.elim (K _) default]
  rw [heq]
  simpa using ContinuousMap.Homotopic.comp ((MappingPathFiber.transport_refl_homotopicWith p _).map
    HomotopyWith.toHomotopy) (.refl _)

end PointCorner

section UnitInterval

/-- The homotopy pullback of the identities of `[0, 1]` is homotopy equivalent to
`[0, 1] × [0, 1]`. -/
example : Nonempty (HomotopyPullback (.id I) (.id I) ≃ₕ I × I) :=
  ⟨HomotopyPullback.prodHomotopyEquiv (homotopic_of_contractibleSpace _ _).some⟩

/-- The homotopy pullback of the identities of `[0, 1]` is contractible. -/
example : ContractibleSpace (HomotopyPullback (.id I) (.id I)) :=
  inferInstance

/-- The strict pullback of the identities of `[0, 1]` is the diagonal, a copy of `[0, 1]`, and the
comparison from it to the homotopy pullback is a weak homotopy equivalence. -/
example : Nonempty ((⇑(ContinuousMap.id I)).Pullback ⇑(ContinuousMap.id I) ≃ₜ I) ∧
    (HomotopyPullback.ofPullback (.id I) (.id I)).IsWeakHomotopyEquivalence := by
  let e : (⇑(ContinuousMap.id I)).Pullback ⇑(ContinuousMap.id I) ≃ₜ I :=
    { toFun x := x.val.1
      invFun t := ⟨(t, t), rfl⟩
      left_inv x := Subtype.ext (Prod.ext rfl x.property)
      right_inv _ := rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have : ContractibleSpace ((⇑(ContinuousMap.id I)).Pullback ⇑(ContinuousMap.id I)) :=
    e.contractibleSpace
  exact ⟨⟨e⟩, isWeakHomotopyEquivalence_of_contractibleSpace _⟩

end UnitInterval
