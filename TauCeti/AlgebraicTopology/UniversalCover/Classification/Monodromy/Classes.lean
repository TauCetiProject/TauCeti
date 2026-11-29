/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.UniversalCover.Classification.NumberedFiber
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient
public import TauCeti.GroupTheory.GroupAction.ConjAct

/-!
# Monodromy of unnumbered finite connected covers

Numbering the fibre of a connected cover of degree `n` gives a permutation representation
`π₁(X, x) →* Equiv.Perm (Fin n)` (`TauCeti.ConnectedFiberNumberedCover.monodromyRepresentation`).
Relabelling the fibre conjugates that representation
(`TauCeti.ConnectedFiberNumberedCoverClass.monodromyRepresentation_smul`), and the isomorphism
classes of unnumbered covers are the relabelling orbits of the numbered classes
(`TauCeti.ConnectedFiberNumberedCoverClass.orbitRelQuotientEquiv`). The numbered monodromy
therefore descends to a map from isomorphism classes of unnumbered covers to conjugacy classes of
representations, `TauCeti.ConnectedCoverClass.monodromyClass`.

Over a path-connected, locally path-connected base this map is injective, because a numbered cover
is determined by its numbered monodromy
(`TauCeti.ConnectedFiberNumberedCoverClass.monodromyRepresentation_injective`). Over a
locally path-connected base every class in its image is that of a pretransitive representation,
and over a preconnected base the degree is positive. Conversely, over a locally path-connected,
semilocally simply connected base every transitive representation of positive degree is realised
(`TauCeti.ConnectedFiberNumberedCover.exists_monodromyRepresentation_eq`). Moving the basepoint
along a path pulls the monodromy class back along the induced isomorphism of fundamental groups.

## Main declarations

* `TauCeti.ConnectedFiberNumberedCoverClass.monodromyRepresentationMulActionHom`: numbered
  monodromy, intertwining relabelling with conjugation.
* `TauCeti.ConnectedCoverClass.monodromyClass`: the monodromy of an unnumbered cover, up to
  conjugacy, with `monodromyClass_forgetNumbering` and `monodromyClass_eq_conjugacyClass_iff`
  computing it on numbered representatives.
* `TauCeti.ConnectedCoverClass.monodromyClass_injective`: monodromy up to conjugacy classifies
  connected covers of degree `n`.
* `TauCeti.ConnectedCoverClass.conjugacyClass_mem_range_monodromyClass_iff` and
  `TauCeti.ConnectedCoverClass.mem_range_monodromyClass_iff`: its image consists of the classes
  of transitive representations of positive degree.
* `TauCeti.ConnectedCoverClass.monodromyClass_basepointChange`: moving the basepoint along a path.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, §1.3 (the classification of
  connected covers by the action of the fundamental group on a fibre).
* E. Girondo and G. González-Diez, *Introduction to Compact Riemann Surfaces and Dessins
  d'Enfants*, London Mathematical Society Student Texts 79, Cambridge University Press, 2012,
  §2.7 (the monodromy of a cover is well defined up to the numbering of the fibre).
-/

public section

open Equiv

namespace TauCeti

universe u

variable {X : TopCat.{u}} {x : X} {n : ℕ}

namespace ConnectedFiberNumberedCoverClass

/-- Numbered monodromy as an equivariant map: relabelling a numbered class by `τ` conjugates its
numbered monodromy by `τ`. -/
noncomputable def monodromyRepresentationMulActionHom :
    ConnectedFiberNumberedCoverClass x n →ₑ[@ConjAct.toConjAct (Perm (Fin n)) _]
      (FundamentalGroup X x →* Perm (Fin n)) where
  toFun := monodromyRepresentation
  map_smul' τ C := by
    rw [monodromyRepresentation_smul, MonoidHom.conjAct_smul_def, ConjAct.ofConjAct_toConjAct]

@[simp]
theorem monodromyRepresentationMulActionHom_apply (C : ConnectedFiberNumberedCoverClass x n) :
    monodromyRepresentationMulActionHom C = C.monodromyRepresentation :=
  (rfl)

end ConnectedFiberNumberedCoverClass

namespace ConnectedCoverClass

open ConnectedFiberNumberedCoverClass

/-- The monodromy of a connected cover of degree `n` up to conjugacy: the conjugacy class of the
numbered monodromy for any numbering of the fibre. -/
noncomputable def monodromyClass (C : ConnectedCoverClass x n) :
    MonoidHom.ConjugacyClass (FundamentalGroup X x) (Perm (Fin n)) :=
  monodromyRepresentationMulActionHom.orbitRelQuotientMap (orbitRelQuotientEquiv.symm C)

/-- Forgetting the numbering of a numbered class gives a cover whose monodromy class is the
conjugacy class of the numbered monodromy. -/
@[simp]
theorem monodromyClass_forgetNumbering (C : ConnectedFiberNumberedCoverClass x n) :
    C.forgetNumbering.monodromyClass = C.monodromyRepresentation.conjugacyClass := by
  unfold monodromyClass
  rw [orbitRelQuotientEquiv_symm_forgetNumbering, MulActionHom.orbitRelQuotientMap_mk,
    monodromyRepresentationMulActionHom_apply, MonoidHom.quotient_mk_eq_conjugacyClass]

/-- The monodromy class of the underlying cover of a numbered cover is the conjugacy class of its
numbered monodromy. -/
@[simp]
theorem monodromyClass_mk_forgetNumbering (c : ConnectedFiberNumberedCover x n) :
    (mk c.forgetNumbering).monodromyClass = c.monodromyRepresentation.conjugacyClass := by
  rw [← ConnectedFiberNumberedCoverClass.forgetNumbering_mk, monodromyClass_forgetNumbering,
    ConnectedFiberNumberedCoverClass.monodromyRepresentation_mk]

/-- A representation represents the monodromy class of a cover exactly when it is the numbered
monodromy of some numbering of that cover. -/
theorem monodromyClass_eq_conjugacyClass_iff {C : ConnectedCoverClass x n}
    {ρ : FundamentalGroup X x →* Perm (Fin n)} :
    C.monodromyClass = ρ.conjugacyClass ↔
      ∃ c : ConnectedFiberNumberedCover x n,
        mk c.forgetNumbering = C ∧ c.monodromyRepresentation = ρ := by
  refine ⟨fun h => ?_, fun ⟨c, hc, hρ⟩ => hc ▸ hρ ▸ monodromyClass_mk_forgetNumbering c⟩
  obtain ⟨N, rfl⟩ := forgetNumbering_surjective C
  obtain ⟨c, rfl⟩ := ConnectedFiberNumberedCoverClass.mk_surjective N
  rw [ConnectedFiberNumberedCoverClass.forgetNumbering_mk, monodromyClass_mk_forgetNumbering,
    MonoidHom.conjugacyClass_eq_iff] at h
  obtain ⟨k, hk⟩ := h
  refine ⟨k⁻¹ • c, by rw [ConnectedFiberNumberedCover.forgetNumbering_smul,
    ConnectedFiberNumberedCoverClass.forgetNumbering_mk], ?_⟩
  rw [ConnectedFiberNumberedCover.monodromyRepresentation_smul, hk]
  ext g : 1
  simp [mul_assoc]

/-- **Monodromy up to conjugacy classifies connected covers.** Over a path-connected, locally
path-connected base, two connected covers of degree `n` with conjugate monodromy representations
are isomorphic. -/
theorem monodromyClass_injective [PathConnectedSpace X] [LocallyPathConnectedSpace X] :
    Function.Injective (monodromyClass (x := x) (n := n)) := by
  unfold monodromyClass
  exact (MulActionHom.orbitRelQuotientMap_injective monodromyRepresentationMulActionHom
    monodromyRepresentation_injective ConjAct.toConjAct.surjective).comp
    orbitRelQuotientEquiv.symm.injective

/-- Over a locally path-connected base, a representation whose conjugacy class is the monodromy
class of a cover acts pretransitively. -/
theorem isPretransitive_range_of_conjugacyClass_mem_range_monodromyClass
    [LocallyPathConnectedSpace X] {ρ : FundamentalGroup X x →* Perm (Fin n)}
    (h : ρ.conjugacyClass ∈ Set.range monodromyClass) :
    MulAction.IsPretransitive ρ.range (Fin n) := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨c, -, rfl⟩ := monodromyClass_eq_conjugacyClass_iff.1 hC
  exact c.isPretransitive_range_monodromyRepresentation

/-- Over a preconnected base, a cover of degree `n` exists only when `n` is positive. -/
theorem ne_zero_of_mem_range_monodromyClass [PreconnectedSpace X]
    {r : MonoidHom.ConjugacyClass (FundamentalGroup X x) (Perm (Fin n))}
    (h : r ∈ Set.range monodromyClass) : n ≠ 0 := by
  obtain ⟨C, -⟩ := h
  obtain ⟨c, -⟩ := mk_surjective C
  exact c.ne_zero

/-- Over a locally path-connected, semilocally simply connected base, the conjugacy class of a
transitive representation of positive degree is the monodromy class of a cover. -/
theorem conjugacyClass_mem_range_monodromyClass [LocallyPathConnectedSpace X]
    [SemilocallySimplyConnectedSpace X] {ρ : FundamentalGroup X x →* Perm (Fin n)} (hn : n ≠ 0)
    (hρ : MulAction.IsPretransitive ρ.range (Fin n)) :
    ρ.conjugacyClass ∈ Set.range monodromyClass := by
  obtain ⟨c, rfl⟩ := ConnectedFiberNumberedCover.exists_monodromyRepresentation_eq ρ hn hρ
  exact ⟨mk c.forgetNumbering, monodromyClass_mk_forgetNumbering c⟩

/-- Over a preconnected, locally path-connected, semilocally simply connected base, the conjugacy
class of a representation is a monodromy class exactly when the degree is positive and the
representation is transitive. -/
theorem conjugacyClass_mem_range_monodromyClass_iff [LocallyPathConnectedSpace X]
    [SemilocallySimplyConnectedSpace X] [PreconnectedSpace X]
    (ρ : FundamentalGroup X x →* Perm (Fin n)) :
    ρ.conjugacyClass ∈ Set.range monodromyClass ↔
      n ≠ 0 ∧ MulAction.IsPretransitive ρ.range (Fin n) :=
  ⟨fun h => ⟨ne_zero_of_mem_range_monodromyClass h,
    isPretransitive_range_of_conjugacyClass_mem_range_monodromyClass h⟩,
    fun ⟨hn, hρ⟩ => conjugacyClass_mem_range_monodromyClass hn hρ⟩

/-- **The image of the monodromy class map.** Over a preconnected, locally path-connected,
semilocally simply connected base, the monodromy classes of connected covers of degree `n` are the
conjugacy classes of transitive permutation representations of positive degree. -/
theorem mem_range_monodromyClass_iff [LocallyPathConnectedSpace X]
    [SemilocallySimplyConnectedSpace X] [PreconnectedSpace X]
    (r : MonoidHom.ConjugacyClass (FundamentalGroup X x) (Perm (Fin n))) :
    r ∈ Set.range monodromyClass ↔ n ≠ 0 ∧
      ∃ ρ : FundamentalGroup X x →* Perm (Fin n),
        ρ.conjugacyClass = r ∧ MulAction.IsPretransitive ρ.range (Fin n) := by
  refine ⟨fun h => ⟨ne_zero_of_mem_range_monodromyClass h, Quotient.out r,
    MonoidHom.ConjugacyClass.out_conjugacyClass r, ?_⟩, ?_⟩
  · rw [← MonoidHom.ConjugacyClass.out_conjugacyClass r] at h
    exact isPretransitive_range_of_conjugacyClass_mem_range_monodromyClass h
  · rintro ⟨hn, ρ, rfl, hρ⟩
    exact conjugacyClass_mem_range_monodromyClass hn hρ

/-- **Moving the basepoint along a path pulls the monodromy class back** along the basepoint-change
isomorphism `π₁(X, x₁) ≃* π₁(X, x₀)`. The connected-component membership needed to move the
basepoint of an unnumbered cover comes from `γ` via `pathComponent_subset_component`. The
numbered form of this result is
`TauCeti.ConnectedFiberNumberedCover.monodromyRepresentation_basepointChange`. -/
theorem monodromyClass_basepointChange {x₀ x₁ : X} (C : ConnectedCoverClass x₀ n)
    (γ : Path x₀ x₁) :
    (C.basepointChange
        (pathComponent_subset_component x₀ (mem_pathComponent_iff.2 ⟨γ⟩))).monodromyClass =
      MonoidHom.ConjugacyClass.pullback
        (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).symm.toMonoidHom C.monodromyClass := by
  obtain ⟨N, rfl⟩ := forgetNumbering_surjective C
  obtain ⟨c, rfl⟩ := ConnectedFiberNumberedCoverClass.mk_surjective N
  rw [ConnectedFiberNumberedCoverClass.forgetNumbering_mk, basepointChange_mk,
    ← c.forgetNumbering_basepointChange γ, monodromyClass_mk_forgetNumbering,
    monodromyClass_mk_forgetNumbering,
    MonoidHom.ConjugacyClass.pullback_conjugacyClass,
    ConnectedFiberNumberedCover.monodromyRepresentation_basepointChange]

end ConnectedCoverClass

end TauCeti
