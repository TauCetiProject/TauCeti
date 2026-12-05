/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.FingerMove.Left
public import TauCeti.LowDimTopology.Heegaard.Summand

/-!
# Finger moves, the classes `ε(x, y)` and the relative grading

A finger move (`TauCeti.HeegaardRegionSystem.fingerMove`) is an isotopy of an attaching curve, so
it does not change the Heegaard Floer data attached to the old generators: their spin^c structures,
read on the incidence data through the classes `ε(x, y)`
(`TauCeti.HeegaardRegionSystem.epsilon`), and their relative Maslov grading
(`TauCeti.HeegaardRegionSystem.relativeGrading`). This file proves both.

**Curve homology.** The finger cuts the `α`-arc starting at `a = P.alphaStart` into three arcs,
through the new points `Sum.inr 0` and `Sum.inr 1`, and likewise the `β`-arc starting at
`b = P.betaStart`. Subdividing a `1`-chain on `α ∪ β`, with the coefficient of each cut arc on its
three pieces (`TauCeti.HeegaardRegionSystem.FingerPath.subdivideChain`), keeps its boundary away
from the new points and creates none at them. It carries cycles to cycles, combinations of whole
curves to combinations of whole curves, and boundaries of domains to boundaries of their transports
(`TauCeti.HeegaardRegionSystem.domainBoundary_fingerMove_fingerMoveDomain`). Conversely a
subdivided chain is a relation of the new diagram only if the chain is a relation of the old one,
because a domain of the new diagram whose boundary has no corner at the new points is a
transported domain (`TauCeti.HeegaardRegionSystem.eq_fingerMoveDomain_of_arcBoundary`). So
subdivision induces an injective homomorphism of the groups in which the classes `ε` live
(`TauCeti.HeegaardRegionSystem.fingerMoveCurveHomology`), and it carries `ε(x, y)` to the class of
the same generators in the new diagram
(`TauCeti.HeegaardRegionSystem.epsilon_fingerMoveGenerator`): a chain connecting `x` to `y`
subdivides to a chain connecting them in the new diagram.

**`ε`-classes.** Hence two old generators lie in the same `ε`-class of the new diagram exactly when
they do in the old one (`TauCeti.HeegaardRegionSystem.epsilonClass_fingerMoveGenerator_eq_iff`),
and the `ε`-classes of the old diagram embed into those of the new one
(`TauCeti.HeegaardRegionSystem.fingerMoveEpsilonClassEmbedding`). Geometrically the embedding
need not be onto, since a generator using a new point may represent a spin^c structure that no old
generator represents: disjoint parallel curves on a torus have no generators at all, and a finger of
the `α`-curve across the `β`-curve creates two.

**Relative grading.** A domain of the new diagram between old generators is a transported domain
(`TauCeti.HeegaardRegionSystem.isDomainBetween_fingerMove_iff`), with the Maslov index of the old
one (`TauCeti.HeegaardRegionSystem.maslovIndex_fingerMove_fingerMoveDomain`) and the same
multiplicities at the basepoints, which lie in old regions. So the relative grading of two old
generators is unchanged modulo the periodic Maslov indices
(`TauCeti.HeegaardRegionSystem.coe_relativeGrading_fingerMove`), and is unchanged as a rational
number when the periodic domains have Maslov index zero at the source
(`TauCeti.HeegaardRegionSystem.relativeGrading_fingerMove`). Only the normalization of the domains
from a generator to itself in the old diagram is assumed.

**Fingers across a `β`-arc having them on their left.** The move
`TauCeti.HeegaardRegionSystem.leftFingerMove` has the same description of the domains between old
generators (`TauCeti.HeegaardRegionSystem.isDomainBetween_leftFingerMove_iff`) and of their Maslov
indices, so it also preserves and reflects the `ε`-classes of old generators
(`TauCeti.HeegaardRegionSystem.epsilonClass_leftFingerMoveGenerator_eq_iff`) and their relative
grading (`TauCeti.HeegaardRegionSystem.coe_relativeGrading_leftFingerMove`,
`TauCeti.HeegaardRegionSystem.relativeGrading_leftFingerMove`). Its subdivision of chains is not
treated here.

## Main definitions

* `TauCeti.HeegaardRegionSystem.FingerPath.subdivideChain`: the subdivision of `1`-chains on
  `α ∪ β`.
* `TauCeti.HeegaardRegionSystem.fingerMoveCurveHomology`: the induced homomorphism of curve
  homology groups.
* `TauCeti.HeegaardRegionSystem.fingerMoveEpsilonClassEmbedding` and
  `TauCeti.HeegaardRegionSystem.leftFingerMoveEpsilonClassEmbedding`: the embeddings of
  `ε`-classes.

## Main results

* `TauCeti.HeegaardRegionSystem.fingerMoveCurveHomology_injective`: the homomorphism of curve
  homology groups is injective.
* `TauCeti.HeegaardRegionSystem.epsilon_fingerMoveGenerator`: it carries `ε(x, y)` to `ε(x, y)`.
* `TauCeti.HeegaardRegionSystem.epsilonClass_fingerMoveGenerator_eq_iff` and
  `TauCeti.HeegaardRegionSystem.epsilonClass_leftFingerMoveGenerator_eq_iff`: finger moves
  preserve and reflect lying in the same `ε`-class.
* `TauCeti.HeegaardRegionSystem.coe_relativeGrading_fingerMove`,
  `TauCeti.HeegaardRegionSystem.relativeGrading_fingerMove`,
  `TauCeti.HeegaardRegionSystem.coe_relativeGrading_leftFingerMove` and
  `TauCeti.HeegaardRegionSystem.relativeGrading_leftFingerMove`: the relative grading of old
  generators is unchanged.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §2.4 (the classes `ε(x, y)` and the
  relative grading) and §7.3 (isotopy invariance).
-/

public section

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  (H : HeegaardRegionSystem n Point Region Basepoint)

open Function

section Chain

variable (P : FingerPath Point)

/-- **The subdivision of `1`-chains along a finger move.** A `1`-chain on `α ∪ β`, given by its
coefficients on the `α`-arcs and on the `β`-arcs indexed by their starting points, becomes the
chain with the same coefficients on the old arcs and, on the two new arcs starting at the new
points, the coefficient of the old arc that the finger cuts: the `α`-arc starting at
`P.alphaStart` on the new `α`-arcs and the `β`-arc starting at `P.betaStart` on the new
`β`-arcs. -/
def FingerPath.subdivideChain :
    (Point → ℤ) × (Point → ℤ) →+ (Point ⊕ Fin 2 → ℤ) × (Point ⊕ Fin 2 → ℤ) where
  toFun c := (Sum.elim c.1 fun _ => c.1 P.alphaStart, Sum.elim c.2 fun _ => c.2 P.betaStart)
  map_zero' := by
    ext (q | k) <;> rfl
  map_add' c d := by
    ext (q | k) <;> rfl

@[simp]
theorem FingerPath.subdivideChain_fst (c : (Point → ℤ) × (Point → ℤ)) :
    (P.subdivideChain c).1 = Sum.elim c.1 fun _ => c.1 P.alphaStart :=
  (rfl)

@[simp]
theorem FingerPath.subdivideChain_snd (c : (Point → ℤ) × (Point → ℤ)) :
    (P.subdivideChain c).2 = Sum.elim c.2 fun _ => c.2 P.betaStart :=
  (rfl)

theorem FingerPath.subdivideChain_injective : Injective P.subdivideChain := fun _ _ h =>
  Prod.ext (funext fun q => congrFun (congrArg Prod.fst h) (Sum.inl q))
    (funext fun q => congrFun (congrArg Prod.snd h) (Sum.inl q))

variable [DecidableEq Point] {P} (hP : H.IsFingerPath P)

/-- The boundary of a subdivided chain is the old boundary, with no coefficient at the new
points. -/
theorem arcBoundary_fingerMove_subdivideChain (c : (Point → ℤ) × (Point → ℤ)) :
    (H.fingerMove hP).arcBoundary (P.subdivideChain c) = Sum.elim (H.arcBoundary c) 0 := by
  ext (q | k) <;>
    simp [H.alphaArcBoundary_fingerMove_sumElim hP, H.betaArcBoundary_fingerMove_sumElim hP]

variable {hP} in
/-- A subdivided chain is a cycle exactly when the chain is. -/
theorem subdivideChain_mem_arcCycles_fingerMove_iff {c : (Point → ℤ) × (Point → ℤ)} :
    P.subdivideChain c ∈ (H.fingerMove hP).arcCycles ↔ c ∈ H.arcCycles := by
  rw [mem_arcCycles_iff, mem_arcCycles_iff, ← arcBoundary_apply, ← arcBoundary_apply,
    H.arcBoundary_fingerMove_subdivideChain hP, ← Sum.elim_zero_zero, Sum.elim_eq_iff]
  simp

variable {hP} in
/-- A subdivided chain is a combination of whole curves exactly when the chain is. -/
theorem subdivideChain_mem_curveCycles_fingerMove_iff {c : (Point → ℤ) × (Point → ℤ)} :
    P.subdivideChain c ∈ (H.fingerMove hP).curveCycles ↔ c ∈ H.curveCycles := by
  rw [mem_curveCycles_iff, mem_curveCycles_iff, FingerPath.subdivideChain_fst,
    FingerPath.subdivideChain_snd, H.alphaArcBoundary_fingerMove_sumElim hP,
    H.betaArcBoundary_fingerMove_sumElim hP, ← Sum.elim_zero_zero, Sum.elim_eq_iff,
    Sum.elim_eq_iff]
  simp

/-- The boundary of a transported domain is the subdivided boundary of the domain. -/
theorem domainBoundary_fingerMove_fingerMoveDomain (D : Region → ℤ) :
    (H.fingerMove hP).domainBoundary (H.fingerMoveDomain P D) =
      P.subdivideChain (H.domainBoundary D) := by
  rw [domainBoundary_apply, alphaBoundary_fingerMove_fingerMoveDomain,
    betaBoundary_fingerMove_fingerMoveDomain]
  refine Prod.ext ?_ ?_ <;> simp

variable {hP} in
/-- A subdivided chain is a relation of the new diagram exactly when the chain is a relation of
the old one. A domain of the new diagram whose boundary differs from a subdivided chain by whole
curves has no corner at the new points, so it is the transport of a domain of the old diagram. -/
@[simp]
theorem subdivideChain_mem_arcRelations_fingerMove_iff {c : (Point → ℤ) × (Point → ℤ)} :
    P.subdivideChain c ∈ (H.fingerMove hP).arcRelations ↔ c ∈ H.arcRelations := by
  simp only [mem_arcRelations_iff]
  constructor
  · rintro ⟨D, hD⟩
    obtain ⟨hDα, hDβ⟩ := mem_curveCycles_iff.mp hD
    -- The boundary of `D` has no corner at the new points, since the subdivided chain has none.
    have hα : (H.fingerMove hP).alphaArcBoundary ((H.fingerMove hP).alphaBoundary D)
        (Sum.inr 1) = 0 := by
      have h := congrFun hDα (Sum.inr 1)
      simp at h ⊢
      linarith
    have hβ : (H.fingerMove hP).betaArcBoundary ((H.fingerMove hP).betaBoundary D)
        (Sum.inr 0) = 0 := by
      have h := congrFun hDβ (Sum.inr 0)
      simp at h ⊢
      linarith
    rw [H.eq_fingerMoveDomain_of_arcBoundary hP hα hβ,
      H.domainBoundary_fingerMove_fingerMoveDomain hP, ← map_sub,
      subdivideChain_mem_curveCycles_fingerMove_iff] at hD
    exact ⟨_, hD⟩
  · rintro ⟨D, hD⟩
    refine ⟨H.fingerMoveDomain P D, ?_⟩
    rwa [H.domainBoundary_fingerMove_fingerMoveDomain hP, ← map_sub,
      subdivideChain_mem_curveCycles_fingerMove_iff]

end Chain

section CurveHomology

variable [DecidableEq Point] {P : FingerPath Point} (hP : H.IsFingerPath P)

/-- **Curve homology under a finger move.** Subdividing cycles
(`TauCeti.HeegaardRegionSystem.FingerPath.subdivideChain`) induces a homomorphism from the group
of the old diagram in which the classes `ε` live to that of the new diagram. -/
def fingerMoveCurveHomology : H.CurveHomology →+ (H.fingerMove hP).CurveHomology :=
  CurveHomology.lift H ((CurveHomology.mk (H.fingerMove hP)).comp
    ((P.subdivideChain.comp H.arcCycles.subtype).codRestrict _ fun c =>
      (H.subdivideChain_mem_arcCycles_fingerMove_iff).mpr c.property)) fun c hc => by
    simpa using hc

/-- The homomorphism sends the class of a cycle to the class of its subdivision. -/
@[simp]
theorem fingerMoveCurveHomology_mk (c : H.arcCycles) :
    H.fingerMoveCurveHomology hP (CurveHomology.mk H c) =
      CurveHomology.mk (H.fingerMove hP)
        ⟨P.subdivideChain c, (H.subdivideChain_mem_arcCycles_fingerMove_iff).mpr c.property⟩ :=
  CurveHomology.lift_mk _ _ _ c

/-- **Subdivision is injective on curve homology**: a cycle whose subdivision is a relation of the
new diagram is a relation of the old one. -/
theorem fingerMoveCurveHomology_injective : Injective (H.fingerMoveCurveHomology hP) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨c, rfl⟩ := CurveHomology.mk_surjective H a
  rw [fingerMoveCurveHomology_mk, CurveHomology.mk_eq_zero_iff,
    subdivideChain_mem_arcRelations_fingerMove_iff] at ha
  exact (CurveHomology.mk_eq_zero_iff H).mpr ha

variable {hP} in
/-- A chain connecting two old generators subdivides to a chain connecting them in the new
diagram. -/
theorem IsConnectingChain.fingerMove {x y : H.Generator} {c : (Point → ℤ) × (Point → ℤ)}
    (hc : H.IsConnectingChain x y c) :
    (H.fingerMove hP).IsConnectingChain (H.fingerMoveGenerator hP x)
      (H.fingerMoveGenerator hP y) (P.subdivideChain c) := by
  obtain ⟨hα, hβ⟩ := isConnectingChain_iff.mp hc
  rw [isConnectingChain_iff, FingerPath.subdivideChain_fst, FingerPath.subdivideChain_snd,
    H.alphaArcBoundary_fingerMove_sumElim hP, H.betaArcBoundary_fingerMove_sumElim hP,
    generatorChain_fingerMoveGenerator, generatorChain_fingerMoveGenerator, hα, hβ]
  constructor <;> ext (q | k) <;> simp

/-- **The finger move transports the classes `ε`**: the class `ε(x, y)` of two old generators in
the new diagram is the image of their class in the old diagram. -/
@[simp]
theorem epsilon_fingerMoveGenerator (x y : H.Generator) :
    (H.fingerMove hP).epsilon (H.fingerMoveGenerator hP x) (H.fingerMoveGenerator hP y) =
      H.fingerMoveCurveHomology hP (H.epsilon x y) := by
  obtain ⟨c, hc⟩ := H.exists_isConnectingChain x y
  rw [hc.epsilon_eq, hc.fingerMove.epsilon_eq, fingerMoveCurveHomology_mk]

end CurveHomology

section EpsilonClass

variable [DecidableEq Point] {P : FingerPath Point} (hP : H.IsFingerPath P)

/-- A finger move does not change the `ε`-classes of the old generators: two of them lie in the
same class of the new diagram exactly when they lie in the same class of the old one. -/
@[simp]
theorem epsilonClass_fingerMoveGenerator_eq_iff {x y : H.Generator} :
    (H.fingerMove hP).epsilonClass (H.fingerMoveGenerator hP x) =
        (H.fingerMove hP).epsilonClass (H.fingerMoveGenerator hP y) ↔
      H.epsilonClass x = H.epsilonClass y := by
  rw [epsilonClass_eq_epsilonClass_iff, epsilonClass_eq_epsilonClass_iff,
    epsilon_fingerMoveGenerator, map_eq_zero_iff _ (H.fingerMoveCurveHomology_injective hP)]

/-- The embedding of the `ε`-classes of a diagram into those of the diagram after a finger move,
sending the class of `x` to the class of `x` in the new diagram. -/
def fingerMoveEpsilonClassEmbedding : H.EpsilonClass ↪ (H.fingerMove hP).EpsilonClass :=
  EpsilonClass.embedding (H.fingerMoveGenerator hP) fun _ _ =>
    H.epsilonClass_fingerMoveGenerator_eq_iff hP

/-- The embedding sends the class of `x` to the class of `x` in the new diagram. -/
@[simp]
theorem fingerMoveEpsilonClassEmbedding_epsilonClass (x : H.Generator) :
    H.fingerMoveEpsilonClassEmbedding hP (H.epsilonClass x) =
      (H.fingerMove hP).epsilonClass (H.fingerMoveGenerator hP x) :=
  EpsilonClass.embedding_epsilonClass _ _ x

variable (hP' : H.reverseBeta.IsFingerPath P)

/-- The finger move across a `β`-arc having the finger on its left does not change the
`ε`-classes of the old generators either: a domain of the new diagram between old generators
restricts to a domain of the old one, and a domain of the old diagram is transported. -/
@[simp]
theorem epsilonClass_leftFingerMoveGenerator_eq_iff {x y : H.Generator} :
    (H.leftFingerMove hP').epsilonClass (H.leftFingerMoveGenerator hP' x) =
        (H.leftFingerMove hP').epsilonClass (H.leftFingerMoveGenerator hP' y) ↔
      H.epsilonClass x = H.epsilonClass y := by
  rw [epsilonClass_eq_epsilonClass_iff_exists_isDomainBetween,
    epsilonClass_eq_epsilonClass_iff_exists_isDomainBetween]
  exact ⟨fun ⟨_, hD⟩ => ⟨_, (H.isDomainBetween_leftFingerMove_iff.mp hD).2⟩,
    fun ⟨_, hD⟩ => ⟨_, H.isDomainBetween_leftFingerMove_fingerMoveDomain_iff.mpr hD⟩⟩

/-- The embedding of the `ε`-classes of a diagram into those of the diagram after a finger move
across a `β`-arc having the finger on its left. -/
def leftFingerMoveEpsilonClassEmbedding : H.EpsilonClass ↪ (H.leftFingerMove hP').EpsilonClass :=
  EpsilonClass.embedding (H.leftFingerMoveGenerator hP') fun _ _ =>
    H.epsilonClass_leftFingerMoveGenerator_eq_iff hP'

/-- The embedding sends the class of `x` to the class of `x` in the new diagram. -/
@[simp]
theorem leftFingerMoveEpsilonClassEmbedding_epsilonClass (x : H.Generator) :
    H.leftFingerMoveEpsilonClassEmbedding hP' (H.epsilonClass x) =
      (H.leftFingerMove hP').epsilonClass (H.leftFingerMoveGenerator hP' x) :=
  EpsilonClass.embedding_epsilonClass _ _ x

end EpsilonClass

section RelativeGrading

variable [DecidableEq Point] [DecidableEq Region] [Fintype Point] [Fintype Region]
  [Fintype Basepoint] {P : FingerPath Point} (hP : H.IsFingerPath P) {χ : Region → ℤ} {e : ℤ}

/-- Under the normalization of
`TauCeti.HeegaardRegionSystem.IsDomainBetween.coe_relativeGrading_eq` in the old diagram, a finger
move does not change the relative grading of two old generators, modulo the periodic Maslov
indices at the source. -/
theorem coe_relativeGrading_fingerMove
    (hself : ∀ (x : H.Generator) (E : Region → ℤ), H.IsDomainBetween x x E →
      H.maslovIndex χ x x E - 2 * ∑ z, (E (H.basepoint z) : ℚ) ∈ H.periodicMaslovIndices χ x)
    (x y : H.Generator) :
    ((H.fingerMove hP).relativeGrading (H.fingerMoveEuler P χ e) (H.fingerMoveGenerator hP x)
        (H.fingerMoveGenerator hP y) : ℚ ⧸ H.periodicMaslovIndices χ x) =
      H.relativeGrading χ x y := by
  by_cases h : ∃ D, H.IsDomainBetween x y D
  · obtain ⟨D, hD⟩ := h
    -- The new grading is computed from a domain of the new diagram, which is a transport.
    obtain ⟨D', hD', hgr⟩ := (H.fingerMove hP).exists_isDomainBetween_relativeGrading_eq
      (χ := H.fingerMoveEuler P χ e) ⟨_, H.isDomainBetween_fingerMove_fingerMoveDomain_iff.mpr hD⟩
    obtain ⟨hD'eq, hD'old⟩ := H.isDomainBetween_fingerMove_iff.mp hD'
    rw [hgr, hD'eq, H.maslovIndex_fingerMove_fingerMoveDomain hP,
      hD'old.coe_relativeGrading_eq hself]
    simp
  · simp only [not_exists] at h
    rw [relativeGrading_of_forall_not_isDomainBetween h,
      relativeGrading_of_forall_not_isDomainBetween fun D hD =>
        h _ (H.isDomainBetween_fingerMove_iff.mp hD).2]

/-- Under the normalization of
`TauCeti.HeegaardRegionSystem.IsDomainBetween.relativeGrading_eq` in the old diagram, a finger
move does not change the relative grading of two old generators. -/
theorem relativeGrading_fingerMove
    (hself : ∀ (x : H.Generator) (E : Region → ℤ), H.IsDomainBetween x x E →
      H.maslovIndex χ x x E - 2 * ∑ z, (E (H.basepoint z) : ℚ) ∈ H.periodicMaslovIndices χ x)
    {x : H.Generator} (hper : ∀ Q ∈ H.periodicDomains, H.maslovIndex χ x x Q = 0)
    (y : H.Generator) :
    (H.fingerMove hP).relativeGrading (H.fingerMoveEuler P χ e) (H.fingerMoveGenerator hP x)
      (H.fingerMoveGenerator hP y) = H.relativeGrading χ x y := by
  have h := QuotientAddGroup.eq_iff_sub_mem.mp
    (H.coe_relativeGrading_fingerMove hP (e := e) hself x y)
  rwa [periodicMaslovIndices_eq_bot_iff.mpr hper, AddSubgroup.mem_bot, sub_eq_zero] at h

variable (hP' : H.reverseBeta.IsFingerPath P)

/-- Under the normalization of
`TauCeti.HeegaardRegionSystem.IsDomainBetween.coe_relativeGrading_eq` in the old diagram, a finger
move across a `β`-arc having the finger on its left does not change the relative grading of two
old generators, modulo the periodic Maslov indices at the source. -/
theorem coe_relativeGrading_leftFingerMove
    (hself : ∀ (x : H.Generator) (E : Region → ℤ), H.IsDomainBetween x x E →
      H.maslovIndex χ x x E - 2 * ∑ z, (E (H.basepoint z) : ℚ) ∈ H.periodicMaslovIndices χ x)
    (x y : H.Generator) :
    ((H.leftFingerMove hP').relativeGrading (H.fingerMoveEuler P χ e)
        (H.leftFingerMoveGenerator hP' x) (H.leftFingerMoveGenerator hP' y) :
          ℚ ⧸ H.periodicMaslovIndices χ x) =
      H.relativeGrading χ x y := by
  by_cases h : ∃ D, H.IsDomainBetween x y D
  · obtain ⟨D, hD⟩ := h
    -- The new grading is computed from a domain of the new diagram, which is a transport.
    obtain ⟨D', hD', hgr⟩ := (H.leftFingerMove hP').exists_isDomainBetween_relativeGrading_eq
      (χ := H.fingerMoveEuler P χ e)
      ⟨_, H.isDomainBetween_leftFingerMove_fingerMoveDomain_iff.mpr hD⟩
    obtain ⟨hD'eq, hD'old⟩ := H.isDomainBetween_leftFingerMove_iff.mp hD'
    rw [hgr, hD'eq, H.maslovIndex_leftFingerMove_fingerMoveDomain hP',
      hD'old.coe_relativeGrading_eq hself]
    simp
  · simp only [not_exists] at h
    rw [relativeGrading_of_forall_not_isDomainBetween h,
      relativeGrading_of_forall_not_isDomainBetween fun D hD =>
        h _ (H.isDomainBetween_leftFingerMove_iff.mp hD).2]

/-- Under the normalization of
`TauCeti.HeegaardRegionSystem.IsDomainBetween.relativeGrading_eq` in the old diagram, a finger
move across a `β`-arc having the finger on its left does not change the relative grading of two
old generators. -/
theorem relativeGrading_leftFingerMove
    (hself : ∀ (x : H.Generator) (E : Region → ℤ), H.IsDomainBetween x x E →
      H.maslovIndex χ x x E - 2 * ∑ z, (E (H.basepoint z) : ℚ) ∈ H.periodicMaslovIndices χ x)
    {x : H.Generator} (hper : ∀ Q ∈ H.periodicDomains, H.maslovIndex χ x x Q = 0)
    (y : H.Generator) :
    (H.leftFingerMove hP').relativeGrading (H.fingerMoveEuler P χ e)
      (H.leftFingerMoveGenerator hP' x) (H.leftFingerMoveGenerator hP' y) =
        H.relativeGrading χ x y := by
  have h := QuotientAddGroup.eq_iff_sub_mem.mp
    (H.coe_relativeGrading_leftFingerMove hP' (e := e) hself x y)
  rwa [periodicMaslovIndices_eq_bot_iff.mpr hper, AddSubgroup.mem_bot, sub_eq_zero] at h

end RelativeGrading

end HeegaardRegionSystem

end TauCeti
