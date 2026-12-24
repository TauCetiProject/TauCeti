/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.Relative.HomotopyFiber
public import TauCeti.AlgebraicTopology.Homotopy.Relative.SerreFibration
public import TauCeti.Topology.Homotopy.Quasifibration.Basic

/-!
# Quasifibrations and relative homotopy groups

Dold and Thom define a quasifibration to be a surjective map `p : E → B` such that
`π_n(E, p⁻¹(b), e) → π_n(B, b)` is bijective for all `n`, all `b` and all `e ∈ p⁻¹(b)`. This file
relates this condition to the comparison of the fibres of `p` with its homotopy fibres, which is
the definition used in `TauCeti.Topology.Homotopy.Quasifibration.Basic`.

The relative groups start at `π₁`, so path components need a separate clause: every point of `E`
over the path component of `b` is joined to a point of `p⁻¹(b)`. It cannot be dropped. For the map
`[0, 1/2] ⊔ [1/2, 1] → [0, 1]` all the relative groups at all the fibres are trivial, as are those
of the target, but the points of one interval are not joined to the fibre over an end of the other,
and the map is not a quasifibration.

## Main declarations

* `TauCeti.TopCat.isWeakHomotopyEquivalence_ofFiber_iff_relHomotopyGroup`: the fibre over one point
  is the homotopy fibre exactly when the relative homotopy groups of `(E, p⁻¹(b))` are those of
  `(B, b)`.
* `TauCeti.TopCat.isQuasifibration_iff_relHomotopyGroup`,
  `TauCeti.TopCat.isQuasifibration_iff_relHomotopyGroup_of_pathConnectedSpace`: the
  characterisation of quasifibrations by relative homotopy groups, over any base and over a
  path-connected one.
* `TauCeti.TopCat.isHomotopyCartesian_restrictPreimage_iff_relHomotopyGroup`: the same for the
  preimage of any subspace of `B`.
* `ContinuousMap.IsQuasifibration.bijective_relHomotopyGroupMap`: the bijection
  `π_{n+1}(E, p⁻¹(b), e) → π_{n+1}(B, b)` for a quasifibration, for any finite index type.

## References

* A. Dold and R. Thom, *Quasifaserungen und unendliche symmetrische Produkte*, Annals of
  Mathematics **67** (1958), 239–281.
* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 4.K.
-/

public section

noncomputable section

universe u v

open CategoryTheory Set

namespace TauCeti.TopCat

variable {E B : _root_.TopCat.{u}} {p : E ⟶ B}

/-- The square of the restriction `p⁻¹(A) → A` of `p : E → B`, and the square of `p` as a map of
pairs `(E, p⁻¹(A)) → (B, A)`, are the same up to exchanging rows and columns. -/
theorem isHomotopyCartesian_restrictPreimage_iff_ofSubsetMap (A : Set B) :
    IsHomotopyCartesian (ContinuousMap.comp_subtypeVal_restrictPreimage p.hom A) ↔
      (CommSq.mk (TopPair.Hom.w
        (TopPair.ofSubsetMap p (Set.mapsTo_preimage p A)))).IsHomotopyCartesian := by
  have key {α : C(p ⁻¹' A, A)} {k : C(A, B)} {h : C(E, B)} {k' : C(p ⁻¹' A, E)}
      (hα : α = p.hom.restrictPreimage A) (hk : k = .subtypeVal A) (hh : h = p.hom)
      (hk' : k' = .subtypeVal (p ⁻¹' A)) (hcomm : k.comp α = h.comp k') :
      IsHomotopyCartesian (ContinuousMap.comp_subtypeVal_restrictPreimage p.hom A) ↔
        IsHomotopyCartesian hcomm := by
    subst hα hk hh hk'
    exact (isHomotopyCartesian_symm_iff _).symm
  refine Iff.trans ?_ (CommSq.isHomotopyCartesian_iff _).symm
  exact key (ContinuousMap.ext fun x ↦ Subtype.ext (TopPair.ofSubsetMap_snd_apply p _ x))
    (congrArg TopCat.Hom.hom (TopPair.ofSubset_map A))
    (congrArg TopCat.Hom.hom (TopPair.ofSubsetMap_fst p _))
    (congrArg TopCat.Hom.hom (TopPair.ofSubset_map _)) _

/-- The map of pairs `(E, p⁻¹(A)) → (B, A)` and the map of based pairs
`TauCeti.TopCat.preimageBasedPairHom` induce bijections of relative homotopy sets
simultaneously. -/
theorem bijective_relHomotopyGroupMap_ofSubsetMap_iff (A : Set B) (e : p ⁻¹' A) {N : Type v} :
    Function.Bijective (RelHomotopyGroup.map (N := N)
      (TopPair.Hom.toBased (TopPair.ofSubsetMap p (Set.mapsTo_preimage p A)) e)) ↔
      Function.Bijective (RelHomotopyGroup.map (N := N) (preimageBasedPairHom p A e)) := by
  have : (preimageBasedPairHom p A e).toTopPairHom =
      TopPair.ofSubsetMap p (Set.mapsTo_preimage p A) :=
    TopPair.hom_ext_of_fst _ <| TopCat.ext fun x ↦
      (preimageBasedPairHom_fst_apply A e x).trans (TopPair.ofSubsetMap_fst_apply p _ x).symm
  rw [← this]
  exact TopPair.Hom.bijective_relHomotopyGroupMap_toBased_iff _

/-- **Relative homotopy groups and preimages.** Let `p : E → B` be a continuous map and `A ⊆ B`.
Then `p⁻¹(A)` is the homotopy pullback of `p` along the inclusion of `A` if and only if every point
of `E` whose image is joined to a point of `A` is joined to a point of `p⁻¹(A)`, and `p` induces
bijections `π_{n+1}(E, p⁻¹(A), e) → π_{n+1}(B, A, p e)` for all `n` and all `e ∈ p⁻¹(A)`. -/
theorem isHomotopyCartesian_restrictPreimage_iff_relHomotopyGroup (A : Set B) :
    IsHomotopyCartesian (ContinuousMap.comp_subtypeVal_restrictPreimage p.hom A) ↔
      (∀ e : E, ∀ a ∈ A, Joined a (p e) → ∃ e' ∈ p ⁻¹' A, Joined e' e) ∧
      ∀ (n : ℕ) (e : p ⁻¹' A),
        Function.Bijective (RelHomotopyGroup.map (N := Fin n) (preimageBasedPairHom p A e)) := by
  rw [isHomotopyCartesian_restrictPreimage_iff_ofSubsetMap,
    TopPair.isHomotopyCartesian_iff_bijective_relHomotopyGroupMap]
  have hfst (e : E) := TopPair.ofSubsetMap_fst_apply p (Set.mapsTo_preimage p A) e
  refine and_congr ⟨fun h e a ha he ↦ ?_, fun h e a he ↦ ?_⟩
    (forall₂_congr fun n e ↦ bijective_relHomotopyGroupMap_ofSubsetMap_iff A e)
  · obtain ⟨e', he'⟩ := h e ⟨a, ha⟩ ((hfst e).symm ▸ he)
    exact ⟨e'.val, e'.property, he'⟩
  · obtain ⟨e', he', hj⟩ := h e a.val a.property (hfst e ▸ he)
    exact ⟨⟨e', he'⟩, hj⟩

/-- **The fibre is the homotopy fibre when the relative homotopy groups agree.** The inclusion of
`p⁻¹(b)` in the homotopy fibre of `p : E → B` over `b` is a weak homotopy equivalence if and only if
every point of `E` whose image is joined to `b` is joined to a point of `p⁻¹(b)`, and `p` induces
bijections `π_{n+1}(E, p⁻¹(b), e) → π_{n+1}(B, b)` for all `n` and all `e ∈ p⁻¹(b)`. -/
theorem isWeakHomotopyEquivalence_ofFiber_iff_relHomotopyGroup (b : B) :
    (MappingPathFiber.ofFiber p.hom b).IsWeakHomotopyEquivalence ↔
      (∀ e : E, Joined b (p e) → ∃ e' ∈ p ⁻¹' {b}, Joined e' e) ∧
      ∀ (n : ℕ) (e : p ⁻¹' {b}),
        Function.Bijective (RelHomotopyGroup.map (N := Fin n) (preimageBasedPairHom p {b} e)) := by
  rw [← ContinuousMap.isHomotopyCartesian_restrictPreimage_singleton_iff,
    isHomotopyCartesian_restrictPreimage_iff_relHomotopyGroup]
  simp

variable (p) in
/-- **Quasifibrations through relative homotopy groups.** A map `p : E → B` is a quasifibration if
and only if, for every `b`, every point of `E` whose image is joined to `b` is joined to a point of
`p⁻¹(b)`, and for every `e : E` and `n` it induces a bijection
`π_{n+1}(E, p⁻¹(p e), e) → π_{n+1}(B, p e)`. -/
theorem isQuasifibration_iff_relHomotopyGroup :
    p.hom.IsQuasifibration ↔
      (∀ (b : B) (e : E), Joined b (p e) → ∃ e' ∈ p ⁻¹' {b}, Joined e' e) ∧
      ∀ (b : B) (n : ℕ) (e : p ⁻¹' {b}),
        Function.Bijective (RelHomotopyGroup.map (N := Fin n) (preimageBasedPairHom p {b} e)) :=
  ContinuousMap.isQuasifibration_iff.trans <|
    (forall_congr' isWeakHomotopyEquivalence_ofFiber_iff_relHomotopyGroup).trans forall_and

variable (p) in
/-- **Quasifibrations over a path-connected base.** Over a path-connected base, `p : E → B` is a
quasifibration if and only if every point of `E` is joined to a point of every fibre, and `p`
induces bijections `π_{n+1}(E, p⁻¹(b), e) → π_{n+1}(B, b)` for all `n`, all `b` and all
`e ∈ p⁻¹(b)`. -/
theorem isQuasifibration_iff_relHomotopyGroup_of_pathConnectedSpace [PathConnectedSpace B] :
    p.hom.IsQuasifibration ↔
      (∀ (b : B) (e : E), ∃ e' ∈ p ⁻¹' {b}, Joined e' e) ∧
      ∀ (b : B) (n : ℕ) (e : p ⁻¹' {b}),
        Function.Bijective (RelHomotopyGroup.map (N := Fin n) (preimageBasedPairHom p {b} e)) := by
  simp [isQuasifibration_iff_relHomotopyGroup, PathConnectedSpace.joined]

end TauCeti.TopCat

namespace ContinuousMap.IsQuasifibration

open TauCeti TauCeti.TopCat

variable {E B : _root_.TopCat.{u}} {p : E ⟶ B}

/-- A quasifibration induces bijections `π_{n+1}(E, p⁻¹(b), e) → π_{n+1}(B, b)`, where `n` is the
cardinality of `N`. -/
theorem bijective_relHomotopyGroupMap (hp : p.hom.IsQuasifibration) {b : B} (e : p ⁻¹' {b})
    (N : Type v) [Finite N] :
    Function.Bijective (RelHomotopyGroup.map (N := N) (preimageBasedPairHom p {b} e)) :=
  (bijective_relHomotopyGroupMap_ofSubsetMap_iff {b} e).1 <|
    TopPair.bijective_relHomotopyGroupMap_of_isHomotopyCartesian
      ((isHomotopyCartesian_restrictPreimage_iff_ofSubsetMap {b}).1 <|
        (isHomotopyCartesian_restrictPreimage_singleton_iff p.hom b).2
          (hp.isWeakHomotopyEquivalence_ofFiber b)) e N

/-- For a quasifibration `p`, a point of `E` whose image is joined to `b` is joined to a point of
`p⁻¹(b)`. -/
theorem exists_joined_fiber (hp : p.hom.IsQuasifibration) {b : B} {e : E} (he : Joined b (p e)) :
    ∃ e' ∈ p ⁻¹' {b}, Joined e' e :=
  ((isWeakHomotopyEquivalence_ofFiber_iff_relHomotopyGroup b).1
    (hp.isWeakHomotopyEquivalence_ofFiber b)).1 e he

/-- A quasifibration over a path-connected space, with nonempty total space, is surjective. -/
theorem surjective [PathConnectedSpace B] [Nonempty E] (hp : p.hom.IsQuasifibration) :
    Function.Surjective p := fun b ↦
  have ⟨e, he, _⟩ := hp.exists_joined_fiber
    (PathConnectedSpace.joined b (p (Classical.arbitrary E)))
  ⟨e, he⟩

end ContinuousMap.IsQuasifibration
