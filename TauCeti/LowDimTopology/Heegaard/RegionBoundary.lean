/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.FingerMove.Left
public import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# The boundary walks of the regions of a Heegaard diagram

The boundary of a region of a Heegaard diagram is made of sides of `α`- and `β`-arcs, which meet at
the corners of the region. Walking along the boundary with the region on the left, one follows an
arc having the region on its left forwards and an arc having it on its right backwards, and turns
at each crossing onto an arc of the other family. This file constructs these walks on the incidence
data `TauCeti.HeegaardRegionSystem`, as a permutation of the sides of the arcs
(`TauCeti.HeegaardRegionSystem.boundaryNext`), and singles out the diagrams in which, for some signs
of the crossings compatible with the labels, the boundary of every region is a single closed walk
(`TauCeti.HeegaardRegionSystem.HasConnectedRegionBoundaries`).

**Signs.** Which side follows at a crossing depends on the local orientation of the crossing. The
incidence data only record the labels of the four corners, which allow both orientations when some
of these labels coincide, so the walk is defined for a choice of signs of the crossings
(`TauCeti.HeegaardRegionSystem.IsCrossingSign`). Every diagram has one
(`TauCeti.HeegaardRegionSystem.exists_isCrossingSign`), and a geometric diagram determines it.

**Connected boundaries.** A disc region has connected boundary, and so do the regions of every
diagram whose curves cut the surface into discs. An annular region, such as the one between two
parallel curves, does not: its boundary consists of two closed walks. The predicate
`TauCeti.HeegaardRegionSystem.HasConnectedRegionBoundaries` asks for connected boundaries for some
compatible signs, so it holds when the regions are discs, and fails for a diagram with an annular
region when the labels determine the signs. When they do not, it can hold for signs other than the
geometric ones, even if some region is annular: it is a condition on the incidence data, which is
all that the constructions on these data use. Connectedness is what makes a
finger pushed through a region from one arc on its boundary to another one cut the region into two
pieces, as the finger moves of `TauCeti.LowDimTopology.Heegaard.FingerMove` require. It does not
depend on the orientations of the curves
(`TauCeti.HeegaardRegionSystem.HasConnectedRegionBoundaries.reverseBeta`,
`TauCeti.HeegaardRegionSystem.HasConnectedRegionBoundaries.reverseAlpha`), nor on which family is
called `α` (`TauCeti.HeegaardRegionSystem.HasConnectedRegionBoundaries.swap`). The same holds for
`TauCeti.HeegaardRegionSystem.IsConnectedCrossingSign`, which fixes the signs and only asks about
the regions without basepoints, when the signs are changed accordingly.

## Main definitions

* `TauCeti.HeegaardRegionSystem.ArcSide`: the sides of the arcs of a diagram.
* `TauCeti.HeegaardRegionSystem.sideRegion`: the region on a side of an arc.
* `TauCeti.HeegaardRegionSystem.IsCrossingSign`: a choice of signs of the crossings compatible with
  the labels of the regions.
* `TauCeti.HeegaardRegionSystem.boundaryNext`: the next side along the boundary of a region.
* `TauCeti.HeegaardRegionSystem.HasConnectedRegionBoundaries`: for some compatible signs of the
  crossings, the boundary of every region is a single closed walk.
* `TauCeti.HeegaardRegionSystem.IsConnectedCrossingSign`: the boundary of every region without
  basepoints is a single closed walk, for given signs of the crossings.

## Main results

* `TauCeti.HeegaardRegionSystem.IsCrossingSign.sideRegion_boundaryNext`: the walk stays on the
  boundary of one region.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §2.4 (the regions of a diagram and
  their corners).
-/

public section

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

/-- A side of an arc of a Heegaard diagram, the arc being given by its starting point. -/
inductive ArcSide (Point : Type u) : Type u
  /-- The left side of the `α`-arc starting at a point. -/
  | alphaLeft (p : Point)
  /-- The right side of the `α`-arc starting at a point. -/
  | alphaRight (p : Point)
  /-- The left side of the `β`-arc starting at a point. -/
  | betaLeft (p : Point)
  /-- The right side of the `β`-arc starting at a point. -/
  | betaRight (p : Point)

instance {Point : Type u} [Finite Point] : Finite (ArcSide Point) :=
  Finite.of_surjective
    (Sum.elim (Sum.elim ArcSide.alphaLeft ArcSide.alphaRight)
      (Sum.elim ArcSide.betaLeft ArcSide.betaRight))
    fun
      | .alphaLeft p => ⟨.inl (.inl p), rfl⟩
      | .alphaRight p => ⟨.inl (.inr p), rfl⟩
      | .betaLeft p => ⟨.inr (.inl p), rfl⟩
      | .betaRight p => ⟨.inr (.inr p), rfl⟩

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  (H : HeegaardRegionSystem n Point Region Basepoint)

/-- The region on a side of an arc. -/
def sideRegion : ArcSide Point → Region
  | .alphaLeft p => H.alphaLeft p
  | .alphaRight p => H.alphaRight p
  | .betaLeft p => H.betaLeft p
  | .betaRight p => H.betaRight p

@[simp]
theorem sideRegion_alphaLeft (p : Point) : H.sideRegion (.alphaLeft p) = H.alphaLeft p :=
  (rfl)

@[simp]
theorem sideRegion_alphaRight (p : Point) : H.sideRegion (.alphaRight p) = H.alphaRight p :=
  (rfl)

@[simp]
theorem sideRegion_betaLeft (p : Point) : H.sideRegion (.betaLeft p) = H.betaLeft p :=
  (rfl)

@[simp]
theorem sideRegion_betaRight (p : Point) : H.sideRegion (.betaRight p) = H.betaRight p :=
  (rfl)

/-- A choice `σ` of signs of the crossings is compatible with the labels of the regions when every
crossing of sign `true` is positive, and every crossing of sign `false` is positive after the
orientations of the `β`-curves are reversed. -/
def IsCrossingSign (σ : Point → Bool) : Prop :=
  ∀ p, if σ p then H.IsPositiveCrossing p else H.reverseBeta.IsPositiveCrossing p

theorem isCrossingSign_iff {σ : Point → Bool} :
    H.IsCrossingSign σ ↔
      ∀ p, if σ p then H.IsPositiveCrossing p else H.reverseBeta.IsPositiveCrossing p :=
  Iff.rfl

/-- Every diagram has a compatible choice of signs of its crossings. -/
theorem exists_isCrossingSign : ∃ σ : Point → Bool, H.IsCrossingSign σ := by
  classical
  refine ⟨fun p => decide (H.IsPositiveCrossing p), fun p => ?_⟩
  by_cases hp : H.IsPositiveCrossing p
  · simp [hp]
  · simpa [hp] using (H.isPositiveCrossing_or_reverseBeta p).resolve_left hp

/-- **The boundary walk.** The side following a given one along the boundary of a region, walked
with the region on the left, for the signs `σ` of the crossings. The left side of an arc is walked
forwards and its right side backwards; at the crossing `q` reached there the walk turns left, onto
the arc of the other family starting or ending at `q`. -/
def boundaryNext (σ : Point → Bool) : Equiv.Perm (ArcSide Point) where
  toFun
    | .alphaLeft p => bif σ (H.alphaNext p) then .betaLeft (H.alphaNext p)
        else .betaRight (H.betaNext.symm (H.alphaNext p))
    | .alphaRight p => bif σ p then .betaRight (H.betaNext.symm p) else .betaLeft p
    | .betaLeft p => bif σ (H.betaNext p) then .alphaRight (H.alphaNext.symm (H.betaNext p))
        else .alphaLeft (H.betaNext p)
    | .betaRight p => bif σ p then .alphaLeft p else .alphaRight (H.alphaNext.symm p)
  invFun
    | .alphaLeft p => bif σ p then .betaRight p else .betaLeft (H.betaNext.symm p)
    | .alphaRight p => bif σ (H.alphaNext p) then .betaLeft (H.betaNext.symm (H.alphaNext p))
        else .betaRight (H.alphaNext p)
    | .betaLeft p => bif σ p then .alphaLeft (H.alphaNext.symm p) else .alphaRight p
    | .betaRight p => bif σ (H.betaNext p) then .alphaRight (H.betaNext p)
        else .alphaLeft (H.alphaNext.symm (H.betaNext p))
  left_inv := by
    rintro (p | p | p | p)
    · cases h : σ (H.alphaNext p) <;> simp [h]
    · cases h : σ p <;> simp [h]
    · cases h : σ (H.betaNext p) <;> simp [h]
    · cases h : σ p <;> simp [h]
  right_inv := by
    rintro (p | p | p | p)
    · cases h : σ p <;> simp [h]
    · cases h : σ (H.alphaNext p) <;> simp [h]
    · cases h : σ p <;> simp [h]
    · cases h : σ (H.betaNext p) <;> simp [h]

variable (σ : Point → Bool)

@[simp]
theorem boundaryNext_alphaLeft (p : Point) :
    H.boundaryNext σ (.alphaLeft p) = bif σ (H.alphaNext p) then .betaLeft (H.alphaNext p)
      else .betaRight (H.betaNext.symm (H.alphaNext p)) :=
  (rfl)

@[simp]
theorem boundaryNext_alphaRight (p : Point) :
    H.boundaryNext σ (.alphaRight p) =
      bif σ p then .betaRight (H.betaNext.symm p) else .betaLeft p :=
  (rfl)

@[simp]
theorem boundaryNext_betaLeft (p : Point) :
    H.boundaryNext σ (.betaLeft p) = bif σ (H.betaNext p) then
      .alphaRight (H.alphaNext.symm (H.betaNext p)) else .alphaLeft (H.betaNext p) :=
  (rfl)

@[simp]
theorem boundaryNext_betaRight (p : Point) :
    H.boundaryNext σ (.betaRight p) =
      bif σ p then .alphaLeft p else .alphaRight (H.alphaNext.symm p) :=
  (rfl)

@[simp]
theorem boundaryNext_symm_alphaLeft (p : Point) :
    (H.boundaryNext σ).symm (.alphaLeft p) =
      bif σ p then .betaRight p else .betaLeft (H.betaNext.symm p) :=
  (rfl)

@[simp]
theorem boundaryNext_symm_alphaRight (p : Point) :
    (H.boundaryNext σ).symm (.alphaRight p) = bif σ (H.alphaNext p) then
      .betaLeft (H.betaNext.symm (H.alphaNext p)) else .betaRight (H.alphaNext p) :=
  (rfl)

@[simp]
theorem boundaryNext_symm_betaLeft (p : Point) :
    (H.boundaryNext σ).symm (.betaLeft p) =
      bif σ p then .alphaLeft (H.alphaNext.symm p) else .alphaRight p :=
  (rfl)

@[simp]
theorem boundaryNext_symm_betaRight (p : Point) :
    (H.boundaryNext σ).symm (.betaRight p) = bif σ (H.betaNext p) then
      .alphaRight (H.betaNext p) else .alphaLeft (H.alphaNext.symm (H.betaNext p)) :=
  (rfl)

variable {H σ}

/-- **The boundary walk stays on the boundary of one region.** -/
theorem IsCrossingSign.sideRegion_boundaryNext (hσ : H.IsCrossingSign σ) (s : ArcSide Point) :
    H.sideRegion (H.boundaryNext σ s) = H.sideRegion s := by
  have key (q : Point) := H.isCrossingSign_iff.1 hσ q
  simp only [isPositiveCrossing_iff] at key
  rcases s with p | p | p | p
  · have := key (H.alphaNext p)
    cases h : σ (H.alphaNext p) <;> simp_all
  · have := key p
    cases h : σ p <;> simp_all
  · have := key (H.betaNext p)
    cases h : σ (H.betaNext p) <;> simp_all
  · have := key p
    cases h : σ p <;> simp_all

variable (H) in
/-- **The boundary of every region is a single closed walk, for some signs of the crossings** that
are compatible with the labels: any two sides of arcs on the same region are joined by the boundary
walk. This holds when the regions are discs. When the labels determine the signs of the crossings,
it fails for an annular region, whose boundary consists of two closed walks. When some labels at a
crossing coincide, `σ` need not consist of the geometric signs, and the predicate can hold for a
diagram with an annular region: it is a condition on the incidence data, not a characterization of
the regions with connected boundary on the surface. -/
def HasConnectedRegionBoundaries : Prop :=
  ∃ σ : Point → Bool, H.IsCrossingSign σ ∧
    ∀ s t, H.sideRegion s = H.sideRegion t → (H.boundaryNext σ).SameCycle s t

theorem hasConnectedRegionBoundaries_iff :
    H.HasConnectedRegionBoundaries ↔ ∃ σ : Point → Bool, H.IsCrossingSign σ ∧
      ∀ s t, H.sideRegion s = H.sideRegion t → (H.boundaryNext σ).SameCycle s t :=
  Iff.rfl

variable (H) in
/-- Signs `σ` of the crossings, compatible with the labels, for which the boundary of every region
*without basepoints* is a single closed walk. The regions of a nice diagram without basepoints are
discs, so the geometric signs of a nice diagram on a surface have this property, whatever the
regions containing basepoints are. The incidence data do not imply it, since the Euler
characteristics of the regions are supplied separately. -/
def IsConnectedCrossingSign (σ : Point → Bool) : Prop :=
  H.IsCrossingSign σ ∧ ∀ s t, (∀ z, H.basepoint z ≠ H.sideRegion s) →
    H.sideRegion s = H.sideRegion t → (H.boundaryNext σ).SameCycle s t

theorem isConnectedCrossingSign_iff :
    H.IsConnectedCrossingSign σ ↔ H.IsCrossingSign σ ∧
      ∀ s t, (∀ z, H.basepoint z ≠ H.sideRegion s) →
        H.sideRegion s = H.sideRegion t → (H.boundaryNext σ).SameCycle s t :=
  Iff.rfl

theorem IsConnectedCrossingSign.isCrossingSign (h : H.IsConnectedCrossingSign σ) :
    H.IsCrossingSign σ :=
  h.1

/-- Two sides of arcs on the same region without basepoints are joined by the boundary walk. -/
theorem IsConnectedCrossingSign.sameCycle (h : H.IsConnectedCrossingSign σ) {s t : ArcSide Point}
    (hs : ∀ z, H.basepoint z ≠ H.sideRegion s) (hst : H.sideRegion s = H.sideRegion t) :
    (H.boundaryNext σ).SameCycle s t :=
  h.2 s t hs hst

/-- When the boundaries of all regions are connected, so are those of the regions without
basepoints. -/
theorem HasConnectedRegionBoundaries.exists_isConnectedCrossingSign
    (h : H.HasConnectedRegionBoundaries) : ∃ σ, H.IsConnectedCrossingSign σ :=
  have ⟨σ, hσ, hc⟩ := h
  ⟨σ, hσ, fun s t _ => hc s t⟩

/-- Connectedness of the boundaries of the regions satisfying `P` can be checked in a diagram whose
sides and walks correspond to those of the given one. -/
private theorem sameCycle_of_exists_equiv {H' : HeegaardRegionSystem n Point Region Basepoint}
    {σ' : Point → Bool} {P : Region → Prop}
    (he : ∃ e : ArcSide Point ≃ ArcSide Point, (∀ s, H'.sideRegion (e s) = H.sideRegion s) ∧
      ∀ s, H'.boundaryNext σ' (e s) = e (H.boundaryNext σ s))
    (h : ∀ s t, P (H.sideRegion s) → H.sideRegion s = H.sideRegion t →
      (H.boundaryNext σ).SameCycle s t) (s t : ArcSide Point) (hs : P (H'.sideRegion s))
    (hst : H'.sideRegion s = H'.sideRegion t) : (H'.boundaryNext σ').SameCycle s t := by
  obtain ⟨e, hr, he⟩ := he
  have hconj : H'.boundaryNext σ' = e * H.boundaryNext σ * e⁻¹ :=
    Equiv.ext fun s => by simpa using he (e.symm s)
  have hr' (s : ArcSide Point) : H.sideRegion (e⁻¹ s) = H'.sideRegion s := by
    rw [← hr]
    simp
  rw [hconj, Equiv.Perm.sameCycle_conj]
  exact h _ _ (by rwa [hr']) (by rwa [hr', hr'])

/-- Reversing the orientations of the `β`-curves reverses the signs of the crossings. -/
theorem IsCrossingSign.reverseBeta (hσ : H.IsCrossingSign σ) :
    H.reverseBeta.IsCrossingSign (fun p => !σ p) := by
  intro p
  have := H.isCrossingSign_iff.1 hσ p
  cases h : σ p <;> simp_all

variable (H σ) in
/-- The sides of the arcs, and the boundary walks, after the change of
`TauCeti.HeegaardRegionSystem.IsCrossingSign.reverseBeta`. -/
private theorem exists_equiv_reverseBeta :
    ∃ e : ArcSide Point ≃ ArcSide Point,
      (∀ s', H.reverseBeta.sideRegion (e s') = H.sideRegion s') ∧
      ∀ s', H.reverseBeta.boundaryNext (fun p => !σ p) (e s') =
        e (H.boundaryNext σ s') := by
  refine ⟨
    { toFun
        | .alphaLeft p => .alphaLeft p
        | .alphaRight p => .alphaRight p
        | .betaLeft p => .betaRight (H.betaNext p)
        | .betaRight p => .betaLeft (H.betaNext p)
      invFun
        | .alphaLeft p => .alphaLeft p
        | .alphaRight p => .alphaRight p
        | .betaLeft p => .betaRight (H.betaNext.symm p)
        | .betaRight p => .betaLeft (H.betaNext.symm p)
      left_inv := by rintro (p | p | p | p) <;> simp
      right_inv := by rintro (p | p | p | p) <;> simp }, ?_, ?_⟩
  · rintro (p | p | p | p) <;> simp
  · rintro (p | p | p | p)
    · cases h : σ (H.alphaNext p) <;> simp [h]
    · cases h : σ p <;> simp [h]
    · cases h : σ (H.betaNext p) <;> simp [h]
    · cases h : σ p <;> simp [h]

/-- Connectedness of the boundaries of the regions does not depend on the orientations of the
`β`-curves. -/
theorem HasConnectedRegionBoundaries.reverseBeta (h : H.HasConnectedRegionBoundaries) :
    H.reverseBeta.HasConnectedRegionBoundaries :=
  have ⟨σ, hσ, hc⟩ := h
  ⟨_, hσ.reverseBeta, fun s₁ s₂ => sameCycle_of_exists_equiv (P := fun _ => True)
    (H.exists_equiv_reverseBeta σ) (fun s₁ s₂ _ => hc s₁ s₂) s₁ s₂ trivial⟩

/-- Connectedness of the boundaries of the regions without basepoints does not depend on the
orientations of the `β`-curves, when the signs are changed accordingly. -/
theorem IsConnectedCrossingSign.reverseBeta (h : H.IsConnectedCrossingSign σ) :
    H.reverseBeta.IsConnectedCrossingSign (fun p => !σ p) :=
  ⟨h.isCrossingSign.reverseBeta, fun s₁ s₂ hs =>
    sameCycle_of_exists_equiv (P := fun r => ∀ z, H.basepoint z ≠ r) (H.exists_equiv_reverseBeta σ)
      (fun _ _ => h.sameCycle) s₁ s₂ fun z => by simpa only [reverseBeta_basepoint] using hs z⟩

@[simp]
theorem hasConnectedRegionBoundaries_reverseBeta_iff :
    H.reverseBeta.HasConnectedRegionBoundaries ↔ H.HasConnectedRegionBoundaries :=
  ⟨fun h => by simpa using h.reverseBeta, fun h => h.reverseBeta⟩

/-- Reversing the orientations of some `α`-curves reverses the signs of the crossings on them. -/
theorem IsCrossingSign.reverseAlpha (hσ : H.IsCrossingSign σ) (s : Finset (Fin n)) :
    (H.reverseAlpha s).IsCrossingSign (fun p => if H.alpha p ∈ s then !σ p else σ p) := by
  intro p
  have := H.isCrossingSign_iff.1 hσ p
  simp only [isPositiveCrossing_iff] at this ⊢
  by_cases hp : H.alpha p ∈ s <;> cases h : σ p <;> simp_all

variable (H σ) in
/-- The sides of the arcs, and the boundary walks, after the change of
`TauCeti.HeegaardRegionSystem.IsCrossingSign.reverseAlpha`. -/
private theorem exists_equiv_reverseAlpha (s : Finset (Fin n)) :
    ∃ e : ArcSide Point ≃ ArcSide Point,
      (∀ s', (H.reverseAlpha s).sideRegion (e s') = H.sideRegion s') ∧
      ∀ s', (H.reverseAlpha s).boundaryNext (fun p => if H.alpha p ∈ s then !σ p else σ p) (e s') =
        e (H.boundaryNext σ s') := by
  refine ⟨
    { toFun
        | .alphaLeft p => if H.alpha p ∈ s then .alphaRight (H.alphaNext p) else .alphaLeft p
        | .alphaRight p => if H.alpha p ∈ s then .alphaLeft (H.alphaNext p) else .alphaRight p
        | .betaLeft p => .betaLeft p
        | .betaRight p => .betaRight p
      invFun
        | .alphaLeft p => if H.alpha p ∈ s then .alphaRight (H.alphaNext.symm p) else .alphaLeft p
        | .alphaRight p => if H.alpha p ∈ s then .alphaLeft (H.alphaNext.symm p) else .alphaRight p
        | .betaLeft p => .betaLeft p
        | .betaRight p => .betaRight p
      left_inv := by rintro (p | p | p | p) <;> by_cases hp : H.alpha p ∈ s <;> simp [hp]
      right_inv := by
        rintro (p | p | p | p) <;> by_cases hp : H.alpha p ∈ s <;> simp [hp] }, ?_, ?_⟩
  · rintro (p | p | p | p) <;> by_cases hp : H.alpha p ∈ s <;> simp [hp]
  · rintro (p | p | p | p)
    · by_cases hp : H.alpha p ∈ s <;> cases h : σ (H.alphaNext p) <;> simp [h, hp]
    · by_cases hp : H.alpha p ∈ s <;> cases h : σ p <;> simp [h, hp]
    · by_cases hp : H.alpha (H.betaNext p) ∈ s <;> cases h : σ (H.betaNext p) <;> simp [h, hp]
    · by_cases hp : H.alpha p ∈ s <;> cases h : σ p <;> simp [h, hp]

/-- Connectedness of the boundaries of the regions does not depend on the orientations of the
`α`-curves. -/
theorem HasConnectedRegionBoundaries.reverseAlpha (h : H.HasConnectedRegionBoundaries)
    (s : Finset (Fin n)) : (H.reverseAlpha s).HasConnectedRegionBoundaries :=
  have ⟨σ, hσ, hc⟩ := h
  ⟨_, hσ.reverseAlpha s, fun s₁ s₂ => sameCycle_of_exists_equiv (P := fun _ => True)
    (H.exists_equiv_reverseAlpha σ s) (fun s₁ s₂ _ => hc s₁ s₂) s₁ s₂ trivial⟩

/-- Connectedness of the boundaries of the regions without basepoints does not depend on the
orientations of the `α`-curves, when the signs are changed accordingly. -/
theorem IsConnectedCrossingSign.reverseAlpha (h : H.IsConnectedCrossingSign σ)
    (s : Finset (Fin n)) : (H.reverseAlpha s).IsConnectedCrossingSign
      (fun p => if H.alpha p ∈ s then !σ p else σ p) :=
  ⟨h.isCrossingSign.reverseAlpha s, fun s₁ s₂ hs =>
    sameCycle_of_exists_equiv (P := fun r => ∀ z, H.basepoint z ≠ r)
      (H.exists_equiv_reverseAlpha σ s) (fun _ _ => h.sameCycle) s₁ s₂
      fun z => by simpa only [reverseAlpha_basepoint] using hs z⟩

@[simp]
theorem hasConnectedRegionBoundaries_reverseAlpha_iff {s : Finset (Fin n)} :
    (H.reverseAlpha s).HasConnectedRegionBoundaries ↔ H.HasConnectedRegionBoundaries :=
  ⟨fun h => by simpa using h.reverseAlpha s, fun h => h.reverseAlpha s⟩

/-- Exchanging the two families of curves reverses the signs of the crossings. -/
theorem IsCrossingSign.swap (hσ : H.IsCrossingSign σ) :
    H.swap.IsCrossingSign (fun p => !σ p) := by
  intro p
  have := H.isCrossingSign_iff.1 hσ p
  simp only [isPositiveCrossing_iff] at this ⊢
  cases h : σ p <;> simp_all

variable (H σ) in
/-- The sides of the arcs, and the boundary walks, after the change of
`TauCeti.HeegaardRegionSystem.IsCrossingSign.swap`. -/
private theorem exists_equiv_swap :
    ∃ e : ArcSide Point ≃ ArcSide Point,
      (∀ s', H.swap.sideRegion (e s') = H.sideRegion s') ∧
      ∀ s', H.swap.boundaryNext (fun p => !σ p) (e s') =
        e (H.boundaryNext σ s') := by
  refine ⟨
    { toFun
        | .alphaLeft p => .betaLeft p
        | .alphaRight p => .betaRight p
        | .betaLeft p => .alphaLeft p
        | .betaRight p => .alphaRight p
      invFun
        | .alphaLeft p => .betaLeft p
        | .alphaRight p => .betaRight p
        | .betaLeft p => .alphaLeft p
        | .betaRight p => .alphaRight p
      left_inv := by rintro (p | p | p | p) <;> rfl
      right_inv := by rintro (p | p | p | p) <;> rfl }, ?_, ?_⟩
  · rintro (p | p | p | p) <;> simp
  · rintro (p | p | p | p)
    · cases h : σ (H.alphaNext p) <;> simp [h]
    · cases h : σ p <;> simp [h]
    · cases h : σ (H.betaNext p) <;> simp [h]
    · cases h : σ p <;> simp [h]

/-- Connectedness of the boundaries of the regions does not depend on which of the two families of
curves is called `α`. -/
theorem HasConnectedRegionBoundaries.swap (h : H.HasConnectedRegionBoundaries) :
    H.swap.HasConnectedRegionBoundaries :=
  have ⟨σ, hσ, hc⟩ := h
  ⟨_, hσ.swap, fun s₁ s₂ => sameCycle_of_exists_equiv (P := fun _ => True)
    (H.exists_equiv_swap σ) (fun s₁ s₂ _ => hc s₁ s₂) s₁ s₂ trivial⟩

/-- Connectedness of the boundaries of the regions without basepoints does not depend on which
of the two families of curves is called `α`, when the signs are changed accordingly. -/
theorem IsConnectedCrossingSign.swap (h : H.IsConnectedCrossingSign σ) :
    H.swap.IsConnectedCrossingSign (fun p => !σ p) :=
  ⟨h.isCrossingSign.swap, fun s₁ s₂ hs =>
    sameCycle_of_exists_equiv (P := fun r => ∀ z, H.basepoint z ≠ r) (H.exists_equiv_swap σ)
      (fun _ _ => h.sameCycle) s₁ s₂ fun z => by simpa only [swap_basepoint] using hs z⟩

@[simp]
theorem hasConnectedRegionBoundaries_swap_iff :
    H.swap.HasConnectedRegionBoundaries ↔ H.HasConnectedRegionBoundaries :=
  ⟨fun h => by simpa using h.swap, fun h => h.swap⟩

end HeegaardRegionSystem

end TauCeti
