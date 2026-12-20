/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.UniversalCover.Action
public import TauCeti.Topology.Covering.LocalSection

/-!
# Local sections of the universal cover and their deck transitions

Let `X` be a path-connected, locally path-connected and semilocally simply connected space, such
as a connected manifold, with universal cover `proj : UniversalCover x₀ → X`. Every point `b` of
`X` lies in an open set `localSectionSet x₀ b` over which the universal cover has a continuous
section `localSection x₀ b` (`TauCeti.UniversalCover.continuousOn_localSection`,
`TauCeti.UniversalCover.proj_localSection`), as every covering map has
(`IsCoveringMap.exists_continuousOn_section`).

Over a point `y` of the overlap of two of these sets, the two sections differ by a unique deck
transformation: the element `deckTransition x₀ i j y` of the fundamental group with
`deckTransition x₀ i j y • localSection x₀ i y = localSection x₀ j y`
(`TauCeti.UniversalCover.deckTransition_smul_localSection`). These elements satisfy the cocycle
condition `δ j k * δ i j = δ i k` on triple overlaps
(`TauCeti.UniversalCover.deckTransition_mul_deckTransition`), and they are locally constant on
the overlaps (`TauCeti.UniversalCover.eventually_deckTransition_eq`), since two continuous lifts
of the same map which agree at a point agree near it. They are the transition functions of the
universal cover, read as a principal bundle for its discrete group of deck transformations, and
pushing them forward along a homomorphism `ρ` of the fundamental group gives the transition
functions of the flat bundle of `ρ`.

The deck transformation relating two points of a fibre is
`TauCeti.UniversalCover.fiberShift` for the identity homomorphism, read in the fundamental group.

## Main definitions

* `TauCeti.UniversalCover.localSectionSet`, `TauCeti.UniversalCover.localSection`: a continuous
  local section of the universal cover around each point.
* `TauCeti.UniversalCover.deckTransition`: the deck transformations relating these sections.

## Main results

* `TauCeti.UniversalCover.deckTransition_smul_localSection`: the deck transition carries one
  local section to the other.
* `TauCeti.UniversalCover.deckTransition_mul_deckTransition`: the cocycle condition.
* `TauCeti.UniversalCover.eventually_deckTransition_eq`: the deck transitions are locally
  constant.

## References

* Allen Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 1.3 (deck
  transformations of the universal cover).
-/

public section
noncomputable section

open Set Topology

namespace TauCeti.UniversalCover

variable {X : Type*} [TopologicalSpace X] {x₀ : X}

/-! ### Deck transformations within a fibre -/

/-- Two points over the same point of `X` are related by the deck transformation read off from
their fibre shift: `g • q = p` for `g` the fibre shift from `q` to `p`, read in the fundamental
group. -/
theorem toMul_fiberShift_smul {p q : UniversalCover x₀} (h : p.proj = q.proj) :
    Additive.toMul (fiberShift (AddMonoidHom.id _) p q) • q = p := by
  obtain ⟨g, rfl⟩ := proj_eq_iff_mem_orbit.mp h
  rw [fiberShift_smul_self, AddMonoidHom.id_apply, toMul_ofMul]

/-- The deck transformation relating `g • q` to `q` is `g`. -/
theorem toMul_fiberShift_smul_self (g : FundamentalGroup X x₀) (q : UniversalCover x₀) :
    Additive.toMul (fiberShift (AddMonoidHom.id _) (g • q) q) = g := by
  rw [fiberShift_smul_self, AddMonoidHom.id_apply, toMul_ofMul]

/-! ### Local sections -/

variable [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X] [PathConnectedSpace X]

variable (x₀) in
/-- Every point `b` lies in an open set over which the universal cover has a continuous section
(`IsCoveringMap.exists_continuousOn_section`). -/
private theorem exists_continuousOn_section (b : X) :
    ∃ U : Set X, IsOpen U ∧ b ∈ U ∧ ∃ s : X → UniversalCover x₀, ContinuousOn s U ∧
      ∀ y ∈ U, (s y).proj = y := by
  obtain ⟨e, rfl⟩ := proj_surjective (x₀ := x₀) b
  obtain ⟨U, hU, heU, s, hs, hps, -⟩ :=
    IsCoveringMap.exists_continuousOn_section (isCoveringMap x₀) e
  exact ⟨U, hU, heU, s, hs, hps⟩

variable (x₀) in
/-- The open set `localSectionSet x₀ b ∋ b` over which `TauCeti.UniversalCover.localSection x₀ b`
is a continuous section of the universal cover. -/
def localSectionSet (b : X) : Set X :=
  (exists_continuousOn_section x₀ b).choose

variable (x₀) in
/-- A continuous section of the universal cover over the open set
`TauCeti.UniversalCover.localSectionSet x₀ b` around `b`. Its values off that set carry no
meaning. -/
def localSection (b : X) : X → UniversalCover x₀ :=
  (exists_continuousOn_section x₀ b).choose_spec.2.2.choose

variable (x₀) in
/-- The set `TauCeti.UniversalCover.localSectionSet x₀ b` is open. -/
theorem isOpen_localSectionSet (b : X) : IsOpen (localSectionSet x₀ b) :=
  (exists_continuousOn_section x₀ b).choose_spec.1

variable (x₀) in
/-- The point `b` lies in `TauCeti.UniversalCover.localSectionSet x₀ b`. -/
theorem mem_localSectionSet (b : X) : b ∈ localSectionSet x₀ b :=
  (exists_continuousOn_section x₀ b).choose_spec.2.1

variable (x₀) in
/-- The local section at `b` is continuous on its set. -/
theorem continuousOn_localSection (b : X) :
    ContinuousOn (localSection x₀ b) (localSectionSet x₀ b) :=
  (exists_continuousOn_section x₀ b).choose_spec.2.2.choose_spec.1

/-- The local section at `b` is a section of the universal cover over its set. -/
@[simp]
theorem proj_localSection {b y : X} (hy : y ∈ localSectionSet x₀ b) :
    (localSection x₀ b y).proj = y :=
  (exists_continuousOn_section x₀ b).choose_spec.2.2.choose_spec.2 y hy

/-! ### Deck transitions -/

variable (x₀) in
/-- The **deck transition** between the local sections at `i` and `j` over `y`: the element of
the fundamental group carrying `localSection x₀ i y` to `localSection x₀ j y` when `y` lies in both
of their sets (`TauCeti.UniversalCover.deckTransition_smul_localSection`). -/
def deckTransition (i j y : X) : FundamentalGroup X x₀ :=
  Additive.toMul (fiberShift (AddMonoidHom.id _) (localSection x₀ j y) (localSection x₀ i y))

/-- **The deck transition carries one local section to the other.** -/
theorem deckTransition_smul_localSection {i j y : X} (hi : y ∈ localSectionSet x₀ i)
    (hj : y ∈ localSectionSet x₀ j) :
    deckTransition x₀ i j y • localSection x₀ i y = localSection x₀ j y :=
  toMul_fiberShift_smul (by rw [proj_localSection hi, proj_localSection hj])

/-- The deck transition is the unique element of the fundamental group carrying one local section
to the other. -/
theorem deckTransition_eq_iff {i j y : X} (hi : y ∈ localSectionSet x₀ i)
    (hj : y ∈ localSectionSet x₀ j) {g : FundamentalGroup X x₀} :
    deckTransition x₀ i j y = g ↔ g • localSection x₀ i y = localSection x₀ j y := by
  refine ⟨fun h ↦ h ▸ deckTransition_smul_localSection hi hj, fun h ↦ ?_⟩
  rw [deckTransition, ← h, toMul_fiberShift_smul_self]

/-- The deck transition from a local section to itself is trivial. -/
@[simp]
theorem deckTransition_self (i y : X) : deckTransition x₀ i i y = 1 := by
  rw [deckTransition, fiberShift_self, toMul_zero]

/-- **The cocycle condition**: on a triple overlap, the deck transition from `i` to `k` is the
composite of those from `i` to `j` and from `j` to `k`. -/
theorem deckTransition_mul_deckTransition {i j k y : X}
    (hy : y ∈ localSectionSet x₀ i ∩ localSectionSet x₀ j ∩ localSectionSet x₀ k) :
    deckTransition x₀ j k y * deckTransition x₀ i j y = deckTransition x₀ i k y := by
  refine ((deckTransition_eq_iff hy.1.1 hy.2).2 ?_).symm
  rw [mul_smul, deckTransition_smul_localSection hy.1.1 hy.1.2,
    deckTransition_smul_localSection hy.1.2 hy.2]

/-- The deck transition from `j` to `i` is the inverse of that from `i` to `j`. -/
theorem deckTransition_swap {i j y : X} (hi : y ∈ localSectionSet x₀ i)
    (hj : y ∈ localSectionSet x₀ j) :
    deckTransition x₀ j i y = (deckTransition x₀ i j y)⁻¹ :=
  eq_inv_of_mul_eq_one_left <| by
    rw [deckTransition_mul_deckTransition ⟨⟨hi, hj⟩, hi⟩, deckTransition_self]

/-- **The deck transitions are locally constant** on the overlaps of the sets of the local
sections, since the two local sections are continuous lifts of the identity. -/
theorem eventually_deckTransition_eq {i j y : X} (hi : y ∈ localSectionSet x₀ i)
    (hj : y ∈ localSectionSet x₀ j) :
    ∀ᶠ y' in 𝓝 y, deckTransition x₀ i j y' = deckTransition x₀ i j y := by
  have hij : localSectionSet x₀ i ∩ localSectionSet x₀ j ∈ 𝓝 y :=
    ((isOpen_localSectionSet x₀ i).inter (isOpen_localSectionSet x₀ j)).mem_nhds ⟨hi, hj⟩
  have h := eventually_fiberShift_eq (AddMonoidHom.id _)
    ((continuousOn_localSection x₀ j).continuousAt ((isOpen_localSectionSet x₀ j).mem_nhds hj))
    ((continuousOn_localSection x₀ i).continuousAt ((isOpen_localSectionSet x₀ i).mem_nhds hi))
    (Filter.mem_of_superset hij fun y' hy' ↦
      (proj_localSection hy'.2).trans (proj_localSection hy'.1).symm)
  filter_upwards [h] with y' hy'
  rw [deckTransition, deckTransition, hy']

end TauCeti.UniversalCover
