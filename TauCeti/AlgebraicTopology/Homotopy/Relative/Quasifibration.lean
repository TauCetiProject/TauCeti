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
the definition used in `TauCeti.Topology.Homotopy.Quasifibration.Basic`. That definition does not
require `p` to be surjective: for example, the map `∅ → B` is a quasifibration here. Surjectivity
is automatic when `E` is nonempty and `B` is path-connected
(`ContinuousMap.IsQuasifibration.surjective`).

The relative groups start at `π₁`, so path components need a separate clause: every point of `E`
over the path component of `b` is joined to a point of `p⁻¹(b)`. It cannot be dropped. For the map
`[0, 1/2] ⊔ [1/2, 1] → [0, 1]` all the relative groups at all the fibres are trivial, as are those
of the target, but the points of one interval are not joined to the fibre over an end of the other,
and the map is not a quasifibration.

## Main declarations

In the namespace `TauCeti.TopCat`:

* `isWeakHomotopyEquivalence_ofFiber_iff_exists_joined_and_bijective_relHomotopyGroupMap`: the
  fibre over `b` is the homotopy fibre exactly when every point of `E` over the path component of
  `b` is joined to a point of `p⁻¹(b)` and the relative homotopy groups of `(E, p⁻¹(b))` are those
  of `(B, b)`.
* `isHomotopyCartesian_restrictPreimage_iff_exists_joined_and_bijective_relHomotopyGroupMap`:
  the corresponding criterion for the preimage of any subspace of `B` to be its homotopy pullback.

In the namespace `TopCat.Hom`:

* `isQuasifibration_iff_exists_joined_and_bijective_relHomotopyGroupMap`,
  `isQuasifibration_iff_exists_joined_and_bijective_relHomotopyGroupMap_of_pathConnectedSpace`:
  the characterisation of quasifibrations by these two conditions at every `b`, over any base and
  over a path-connected one.

In the namespace `ContinuousMap.IsQuasifibration`:

* `bijective_relHomotopyGroupMap`: the bijection `π_{n+1}(E, p⁻¹(b), e) → π_{n+1}(B, b)` for a
  quasifibration, for any finite index type.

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

/-- The square of the restriction `p⁻¹(A) → A` of `p : E → B` is homotopy-cartesian if and only if
the square of `p` as a map of pairs `(E, p⁻¹(A)) → (B, A)` is: the two differ by exchanging rows and
columns. -/
theorem isHomotopyCartesian_restrictPreimage_iff_isHomotopyCartesian_ofSubsetMap (A : Set B) :
    IsHomotopyCartesian
        (ContinuousMap.comp_subtypeVal_eq_subtypeVal_comp_restrictPreimage p.hom A) ↔
      (CommSq.mk (TopPair.Hom.w
        (TopPair.ofSubsetMap p (Set.mapsTo_preimage p A)))).IsHomotopyCartesian := by
  have key {α : C(p ⁻¹' A, A)} {k : C(A, B)} {h : C(E, B)} {k' : C(p ⁻¹' A, E)}
      (hα : α = p.hom.restrictPreimage A) (hk : k = .subtypeVal A) (hh : h = p.hom)
      (hk' : k' = .subtypeVal (p ⁻¹' A)) (hcomm : k.comp α = h.comp k') :
      IsHomotopyCartesian
          (ContinuousMap.comp_subtypeVal_eq_subtypeVal_comp_restrictPreimage p.hom A) ↔
        IsHomotopyCartesian hcomm := by
    subst hα hk hh hk'
    exact (isHomotopyCartesian_symm_iff _).symm
  refine Iff.trans ?_ (CommSq.isHomotopyCartesian_iff _).symm
  exact key (ContinuousMap.ext fun x ↦ Subtype.ext (TopPair.ofSubsetMap_snd_apply p _ x))
    (congrArg TopCat.Hom.hom (TopPair.ofSubset_map A))
    (congrArg TopCat.Hom.hom (TopPair.ofSubsetMap_fst p _))
    (congrArg TopCat.Hom.hom (TopPair.ofSubset_map _)) _

/-- **Relative homotopy groups and preimages.** Let `p : E → B` be a continuous map and `A ⊆ B`.
Then `p⁻¹(A)` is the homotopy pullback of `p` along the inclusion of `A` if and only if every point
of `E` whose image is joined to a point of `A` is joined to a point of `p⁻¹(A)`, and `p` induces
bijections `π_{n+1}(E, p⁻¹(A), e) → π_{n+1}(B, A, p e)` for all `n` and all `e ∈ p⁻¹(A)`. -/
theorem isHomotopyCartesian_restrictPreimage_iff_exists_joined_and_bijective_relHomotopyGroupMap
    (A : Set B) :
    IsHomotopyCartesian
        (ContinuousMap.comp_subtypeVal_eq_subtypeVal_comp_restrictPreimage p.hom A) ↔
      (∀ e : E, ∀ a ∈ A, Joined a (p e) → ∃ e' ∈ p ⁻¹' A, Joined e' e) ∧
      ∀ (n : ℕ) (e : p ⁻¹' A),
        Function.Bijective (RelHomotopyGroup.map (N := Fin n) (preimageBasedPairHom p A e)) := by
  rw [isHomotopyCartesian_restrictPreimage_iff_isHomotopyCartesian_ofSubsetMap,
    TopPair.isHomotopyCartesian_iff_exists_joined_and_bijective_relHomotopyGroupMap]
  have hfst (e : E) := TopPair.ofSubsetMap_fst_apply p (Set.mapsTo_preimage p A) e
  refine and_congr ⟨fun h e a ha he ↦ ?_, fun h e a he ↦ ?_⟩
    (forall₂_congr fun n e ↦ bijective_relHomotopyGroupMap_ofSubsetMap_iff A e)
  · obtain ⟨e', he'⟩ := h e ⟨a, ha⟩ ((hfst e).symm ▸ he)
    exact ⟨e'.val, e'.property, he'⟩
  · obtain ⟨e', he', hj⟩ := h e a.val a.property (hfst e ▸ he)
    exact ⟨⟨e', he'⟩, hj⟩

/-- **Fibres and homotopy fibres through relative homotopy groups.** The inclusion of `p⁻¹(b)` in
the homotopy fibre of `p : E → B` over `b` is a weak homotopy equivalence if and only if every point
of `E` whose image is joined to `b` is joined to a point of `p⁻¹(b)`, and `p` induces bijections
`π_{n+1}(E, p⁻¹(b), e) → π_{n+1}(B, b)` for all `n` and all `e ∈ p⁻¹(b)`. -/
theorem isWeakHomotopyEquivalence_ofFiber_iff_exists_joined_and_bijective_relHomotopyGroupMap
    (b : B) :
    (MappingPathFiber.ofFiber p.hom b).IsWeakHomotopyEquivalence ↔
      (∀ e : E, Joined b (p e) → ∃ e' ∈ p ⁻¹' {b}, Joined e' e) ∧
      ∀ (n : ℕ) (e : p ⁻¹' {b}),
        Function.Bijective (RelHomotopyGroup.map (N := Fin n) (preimageBasedPairHom p {b} e)) := by
  rw [← ContinuousMap.isHomotopyCartesian_restrictPreimage_singleton_iff,
    isHomotopyCartesian_restrictPreimage_iff_exists_joined_and_bijective_relHomotopyGroupMap]
  simp

end TauCeti.TopCat

namespace TopCat.Hom

open TauCeti TauCeti.TopCat

variable {E B : _root_.TopCat.{u}} (p : E ⟶ B)

/-- **Quasifibrations through relative homotopy groups.** A map `p : E → B` is a quasifibration if
and only if, for every `b`, every point of `E` whose image is joined to `b` is joined to a point of
`p⁻¹(b)`, and for every `e : E` and `n` it induces a bijection
`π_{n+1}(E, p⁻¹(p e), e) → π_{n+1}(B, p e)`. -/
theorem isQuasifibration_iff_exists_joined_and_bijective_relHomotopyGroupMap :
    p.hom.IsQuasifibration ↔
      (∀ (b : B) (e : E), Joined b (p e) → ∃ e' ∈ p ⁻¹' {b}, Joined e' e) ∧
      ∀ (b : B) (n : ℕ) (e : p ⁻¹' {b}),
        Function.Bijective (RelHomotopyGroup.map (N := Fin n) (preimageBasedPairHom p {b} e)) :=
  ContinuousMap.isQuasifibration_iff.trans <|
    (forall_congr'
      isWeakHomotopyEquivalence_ofFiber_iff_exists_joined_and_bijective_relHomotopyGroupMap).trans
      forall_and

/-- **Quasifibrations over a path-connected base.** Over a path-connected base, `p : E → B` is a
quasifibration if and only if every point of `E` is joined to a point of every fibre, and `p`
induces bijections `π_{n+1}(E, p⁻¹(b), e) → π_{n+1}(B, b)` for all `n`, all `b` and all
`e ∈ p⁻¹(b)`. -/
theorem isQuasifibration_iff_exists_joined_and_bijective_relHomotopyGroupMap_of_pathConnectedSpace
    [PathConnectedSpace B] :
    p.hom.IsQuasifibration ↔
      (∀ (b : B) (e : E), ∃ e' ∈ p ⁻¹' {b}, Joined e' e) ∧
      ∀ (b : B) (n : ℕ) (e : p ⁻¹' {b}),
        Function.Bijective (RelHomotopyGroup.map (N := Fin n) (preimageBasedPairHom p {b} e)) := by
  simp [isQuasifibration_iff_exists_joined_and_bijective_relHomotopyGroupMap,
    PathConnectedSpace.joined]

end TopCat.Hom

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
      ((isHomotopyCartesian_restrictPreimage_iff_isHomotopyCartesian_ofSubsetMap {b}).1 <|
        (isHomotopyCartesian_restrictPreimage_singleton_iff p.hom b).2
          (hp.isWeakHomotopyEquivalence_ofFiber b)) e N

end ContinuousMap.IsQuasifibration
