/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.CriticalPoints
public import TauCeti.Geometry.Manifold.Morse.Stable.Breaking
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import TauCeti.Geometry.Manifold.Morse.Stable.TrajectorySpace
import TauCeti.Geometry.Manifold.Morse.Stable.LevelSlice

/-!
# The mod-two Morse boundary on a compact manifold

Let `f` be a Morse function on a compact boundaryless manifold `M` and `X` a pseudo-gradient field
adapted to `f` satisfying the Morse–Smale condition. The mod-two Morse chains are the finitely
supported `ZMod 2`-valued functions on the critical points of `f`. The coefficient of `q` in the
boundary of `p` counts, modulo two, the trajectories of `X` from `p` to `q` when
`ind p = ind q + 1`, and is zero otherwise.

A trajectory from `p` to `q` is represented by its unique point on the level `(f p + f q) / 2`
halfway between the critical values. When the indices differ by one, these points form a finite
set (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.finite_morseTrajectorySlice`). This combines
the finiteness of the index-one level slices strictly between the critical values with the
observation that the slice is empty unless `f q < f p`. The boundary is the linear extension of
the resulting counts. Showing that it squares to zero needs the compactification and gluing of
index-two trajectory spaces, and is not asserted here; see
`TauCeti.Geometry.Manifold.Morse.Boundary.Square` for its reduction to counting broken
trajectories.

This is the manifold form of `TauCeti.Analysis.Calculus.Morse.Boundary.Basic`, which treats the
negative-gradient flow of a function with compact sublevels on a vector space. On a compact
manifold, the critical points of a Morse function are finite in number, so no sublevel
hypothesis is needed.

## Main declarations

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `morseTrajectorySlice`: the points of the trajectories from `p` to `q` on the middle level.
* `eq_of_flow_eq_flow`: trajectories through points of middle-level slices that meet are the same
  trajectory, through the same point.
* `neg_morseTrajectorySlice`: reversing the pseudo-gradient reverses the trajectories.
* `morseTrajectorySlice_eq_image_of_stableSet_subset`: the trajectories into `q` read off a
  decomposition of the stable set of `q` into orbits.
* `ncard_morseTrajectorySlice_eq_one_of_unstableSet_inter_stableSet_eq_orbit`: a single orbit of
  trajectories from `p` to `q` gives a single point of the slice.
* `IsMorseSmale.finite_morseTrajectorySlice`: for consecutive indices it is finite.
* `natCard_orbitQuotient_eq_ncard_morseTrajectorySlice`: the slice has as many points as there are
  unparametrized trajectories from `p` to `q`.
* `bijOn_levelPoint_morseTrajectorySlice_source` and
  `bijOn_levelPoint_morseTrajectorySlice_target`: moving the trajectory of a configuration broken at
  the source or at the target to a separating level identifies the configurations with their
  records.
* `IsMorseSmale.morseBoundaryCoeff`: the coefficient of `q` in the boundary of `p`.
* `IsMorseSmale.morseBoundaryCoeff_eq_natCard`: it is the number of unparametrized trajectories
  modulo two.
* `IsMorseSmale.morseBoundary`: the mod-two Morse boundary, an endomorphism of the free
  `ZMod 2`-module on the critical points.
* `IsMorseSmale.morseBoundary_single_apply`: the boundary of a critical point has the trajectory
  counts as coefficients.

## References

* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 4 (the Morse complex).
-/

public section

open Set
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

variable (hX : IsAdaptedPseudoGradient f X)

/-- The points on the level `(f p + f q) / 2` of the trajectories of an adapted pseudo-gradient
from `p` to `q`. For distinct critical points `p` and `q`, every trajectory from `p` to `q`
crosses this level exactly once, so the set stands for the unparametrized trajectories. -/
noncomputable def morseTrajectorySlice (p q : M) : Set M :=
  hX.flow.unstableSet p ∩ hX.flow.stableSet q ∩ {z | f z = (f p + f q) / 2}

/-- Membership in the middle-level trajectory slice. -/
@[simp]
theorem mem_morseTrajectorySlice {p q z : M} :
    z ∈ hX.morseTrajectorySlice p q ↔
      z ∈ hX.flow.unstableSet p ∧ z ∈ hX.flow.stableSet q ∧ f z = (f p + f q) / 2 := by
  simp only [morseTrajectorySlice, mem_inter_iff, mem_ofPred_eq, and_assoc]

/-- The points of the middle-level slice lie on trajectories from `p` to `q`. -/
theorem morseTrajectorySlice_subset (p q : M) :
    hX.morseTrajectorySlice p q ⊆ hX.flow.unstableSet p ∩ hX.flow.stableSet q :=
  inter_subset_left

/-- The middle-level slice of trajectories between distinct points is empty unless the value of
`f` drops strictly from the source to the target. -/
theorem value_lt_of_mem_morseTrajectorySlice {p q z : M}
    (hpq : p ≠ q) (hz : z ∈ hX.morseTrajectorySlice p q) : f q < f p := by
  rw [mem_morseTrajectorySlice] at hz
  have h := hX.mem_Ioo_of_mem_unstableSet_inter_stableSet hpq ⟨hz.1, hz.2.1⟩
  exact h.1.trans h.2

/-- **Meeting trajectories coincide.** If the trajectory through a point `y` of the middle-level
slice from `p` to `q ≠ p` meets the trajectory through a point `y'` of the middle-level slice from
`p'` to `q'`, then `p = p'`, `q = q'` and `y = y'`. -/
theorem eq_of_flow_eq_flow {p q p' q' y y' : M} (hpq : p ≠ q)
    (hy : y ∈ hX.morseTrajectorySlice p q) (hy' : y' ∈ hX.morseTrajectorySlice p' q') {s s' : ℝ}
    (h : hX.flow s y = hX.flow s' y') : p = p' ∧ q = q' ∧ y = y' := by
  rw [mem_morseTrajectorySlice] at hy hy'
  have hy'eq : y' = hX.flow (-s' + s) y := by
    rw [Flow.map_add, h, ← Flow.map_add, neg_add_cancel, Flow.map_zero_apply]
  have hu : y' ∈ hX.flow.unstableSet p := hy'eq ▸ (Flow.apply_mem_unstableSet_iff _ _).2 hy.1
  have hs : y' ∈ hX.flow.stableSet q := hy'eq ▸ (Flow.apply_mem_stableSet_iff _ _).2 hy.2.1
  obtain rfl : p = p' := by
    by_contra hne
    exact (Flow.disjoint_unstableSet hne).ne_of_mem hu hy'.1 rfl
  obtain rfl : q = q' := by
    by_contra hne
    exact (Flow.disjoint_stableSet hne).ne_of_mem hs hy'.2.1 rfl
  exact ⟨rfl, rfl, hX.eq_of_flow_eq_of_value_eq hpq ⟨hy.1, hy.2.1⟩ h (hy.2.2.trans hy'.2.2.symm)⟩

/-- **Reversing the pseudo-gradient reverses the trajectories.** The middle-level slice of the
trajectories of `-X` from `q` to `p` is the middle-level slice of the trajectories of `X` from `p`
to `q`. -/
theorem neg_morseTrajectorySlice (hf : IsMorse 𝓘(ℝ, E) f) (p q : M) :
    (hX.neg hf).morseTrajectorySlice q p = hX.morseTrajectorySlice p q := by
  ext z
  simp only [mem_morseTrajectorySlice, hX.neg_flow hf, Flow.unstableSet_reverse,
    Flow.stableSet_reverse, Pi.neg_apply]
  exact ⟨fun ⟨h₁, h₂, _⟩ ↦ ⟨h₂, h₁, by linarith⟩, fun ⟨h₁, h₂, _⟩ ↦ ⟨h₂, h₁, by linarith⟩⟩

/-- **Trajectories read off a decomposition of a stable set.** Suppose that, apart from `q` itself,
the stable set of a point `q` is covered by the orbits of points `y i`, where `y i` flows
from a point `a i` to `q` and crosses the middle level between `a i` and `q` at time `τ i`.
Then the trajectories from a point `p ≠ q` to `q` are the crossings of the orbits starting at
`p`. -/
theorem morseTrajectorySlice_eq_image_of_stableSet_subset
    {ι : Type*} {p q : M} {a y : ι → M} {τ : ι → ℝ}
    (hpq : p ≠ q)
    (hW : hX.flow.stableSet q ⊆ insert q (⋃ i, hX.flow.orbit (y i)))
    (hy : ∀ i, y i ∈ hX.flow.unstableSet (a i) ∩ hX.flow.stableSet q)
    (hτ : ∀ i, f (hX.flow (τ i) (y i)) = (f (a i) + f q) / 2) :
    hX.morseTrajectorySlice p q = (fun i ↦ hX.flow (τ i) (y i)) '' {i | a i = p} := by
  ext w
  simp only [mem_morseTrajectorySlice, mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨hwu, hws, hwc⟩
    -- The rest point `q` lies in no unstable set but its own, so `w` lies on some orbit `y i`.
    have hwq : w ≠ q := by
      rintro rfl
      exact Flow.disjoint_unstableSet hpq |>.ne_of_mem hwu
        (Flow.self_mem_unstableSet_iff.2 (Flow.fixed_of_mem_stableSet hws)) rfl
    obtain ⟨i, t, rfl⟩ : ∃ i t, hX.flow t (y i) = w := by
      simpa [hwq, Flow.mem_orbit_iff] using hW hws
    have hai : a i = p := by
      by_contra hne
      exact Flow.disjoint_unstableSet hne |>.ne_of_mem
        ((Flow.apply_mem_unstableSet_iff _ _).2 (hy i).1) hwu rfl
    -- The orbit of `y i` crosses the middle level only once.
    obtain ⟨s, -, hs⟩ :=
      hX.existsUnique_flow_eq_midpoint_of_mem_unstableSet_inter_stableSet (hai ▸ hpq) (hy i)
    refine ⟨i, hai, ?_⟩
    rw [hs (τ i) (hτ i), hs t (hwc.trans (by rw [hai]))]
  · rintro ⟨i, rfl, rfl⟩
    exact ⟨(Flow.apply_mem_unstableSet_iff _ _).2 (hy i).1,
      (Flow.apply_mem_stableSet_iff _ _).2 (hy i).2, hτ i⟩

/-- **A single orbit of trajectories crosses the middle level once.** If the trajectories from `p`
to a different point `q` form the single orbit of `z`, then the middle-level slice from `p` to `q`
is a single point, where the orbit of `z` crosses the level. -/
theorem ncard_morseTrajectorySlice_eq_one_of_unstableSet_inter_stableSet_eq_orbit {p q z : M}
    (hpq : p ≠ q) (hz : hX.flow.unstableSet p ∩ hX.flow.stableSet q = hX.flow.orbit z) :
    (hX.morseTrajectorySlice p q).ncard = 1 := by
  have hzm : z ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet q := hz ▸ Flow.mem_orbit_self _ z
  obtain ⟨s, hs, huniq⟩ :=
    hX.existsUnique_flow_eq_midpoint_of_mem_unstableSet_inter_stableSet hpq hzm
  refine ncard_eq_one.2 ⟨hX.flow s z, Set.ext fun y ↦ ?_⟩
  rw [mem_morseTrajectorySlice, mem_singleton_iff]
  constructor
  · rintro ⟨hyu, hys, hyc⟩
    obtain ⟨s', rfl⟩ := (Flow.mem_orbit_iff _).1 (hz ▸ ⟨hyu, hys⟩ : y ∈ hX.flow.orbit z)
    rw [huniq s' hyc]
  · rintro rfl
    exact ⟨(Flow.apply_mem_unstableSet_iff _ s).2 hzm.1, (Flow.apply_mem_stableSet_iff _ s).2 hzm.2,
      hs⟩

omit hX in
/-- **Finitely many trajectories between critical points of consecutive index.** Under the
Morse–Smale condition, if `ind p = ind q + 1`, then the middle-level slice of trajectories from
`p` to `q` is finite. -/
theorem IsMorseSmale.finite_morseTrajectorySlice {hX : IsAdaptedPseudoGradient f X}
    (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f) {p q : M}
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1) :
    (hX.morseTrajectorySlice p q).Finite :=
  h.finite_unstableSet_inter_stableSet_inter_level hf hind _

/-- **Counting unparametrized trajectories.** For all points `p` and `q`, the unparametrized
trajectories from `p` to `q` are as many as the points of the middle-level slice
`TauCeti.IsAdaptedPseudoGradient.morseTrajectorySlice`. -/
theorem natCard_orbitQuotient_eq_ncard_morseTrajectorySlice {p q : M} :
    Nat.card (Quotient (Flow.connectingOrbitSetoid hX.flow p q)) =
      (hX.morseTrajectorySlice p q).ncard := by
  rw [morseTrajectorySlice]
  by_cases hpq : p = q
  · -- A trajectory from a point back to itself is constant, so there is at most one.
    subst hpq
    have hC : ∀ y ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet p, y = p := fun y hy ↦
      hX.eq_of_mem_unstableSet_inter_stableSet hy
    have : Subsingleton ↥(hX.flow.unstableSet p ∩ hX.flow.stableSet p) :=
      ⟨fun a b ↦ Subtype.ext ((hC _ a.property).trans (hC _ b.property).symm)⟩
    have hlevel : hX.flow.unstableSet p ∩ hX.flow.stableSet p ∩ {z | f z = (f p + f p) / 2} =
        hX.flow.unstableSet p ∩ hX.flow.stableSet p :=
      inter_eq_left.2 fun z hz ↦ by rw [mem_ofPred_eq, hC z hz]; ring
    rw [hlevel, ← Nat.card_coe_set_eq]
    exact (Nat.card_congr (Equiv.ofBijective (Quotient.mk (Flow.connectingOrbitSetoid hX.flow p p))
      ⟨fun a b _ ↦ Subsingleton.elim a b, Quotient.mk_surjective⟩).symm)
  by_cases hlt : f q < f p
  · obtain ⟨e, -⟩ := hX.exists_orbitQuotient_homeomorph_levelSlice hpq
      (c := (f p + f q) / 2) ⟨by linarith, by linarith⟩
    exact (Nat.card_congr e.toEquiv).trans (Nat.card_coe_set_eq _)
  · -- Without a drop in value there are no trajectories at all.
    have hC : hX.flow.unstableSet p ∩ hX.flow.stableSet q = ∅ :=
      eq_empty_of_forall_notMem fun y hy ↦
        hlt ((hX.mem_Ioo_of_mem_unstableSet_inter_stableSet hpq hy).1.trans
          (hX.mem_Ioo_of_mem_unstableSet_inter_stableSet hpq hy).2)
    have : IsEmpty ↥(hX.flow.unstableSet p ∩ hX.flow.stableSet q) := by
      rw [hC]
      infer_instance
    rw [Nat.card_of_isEmpty, hC, empty_inter, ncard_empty]

/-- **Level points of trajectories broken at the source.** Let `c < f p` lie above every critical
value of `f` below `f p`. Moving the point `z` of the middle-level slice of a trajectory from `p` to
a critical point `a` with `ind p = ind a + 1` to the level `c` is a bijection from the triples
`(a, z, y)` with `Q a` and `R a y` onto the pairs `(u, y)` of a point `u` on the level `c` of a
trajectory from `p` to such an `a` and a point `y` with `R a y`. -/
theorem bijOn_levelPoint_morseTrajectorySlice_source {α : Type*} (Q : M → Prop)
    (R : M → α → Prop) {p : M} {c : ℝ} (hc : c < f p)
    (hgap : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f, f x < f p → f x < c) :
    BijOn (fun x : criticalPoints 𝓘(ℝ, E) f × M × α ↦ (hX.levelPoint c x.2.1, x.2.2))
      {x | manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f x.1 + 1 ∧ Q x.1 ∧
        x.2.1 ∈ hX.morseTrajectorySlice p x.1 ∧ R x.1 x.2.2}
      {w | ∃ a, manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f a + 1 ∧ Q a ∧
        w.1 ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet a ∧ f w.1 = c ∧ R a w.2} := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨a, z, y⟩ ⟨hpa, hQ, hz, hy⟩
    rw [mem_morseTrajectorySlice] at hz
    obtain ⟨hpa', hac⟩ :=
      hX.ne_and_apply_lt_of_manifoldMorseIndex_eq_add_one hgap hpa ⟨hz.1, hz.2.1⟩
    obtain ⟨hmem, hzc⟩ := hX.mapsTo_levelPoint hpa' hac hc ⟨hz.1, hz.2.1⟩
    exact ⟨a, hpa, hQ, hmem, hzc, hy⟩
  · rintro ⟨a, z, y⟩ ⟨hpa, -, hz, -⟩ ⟨a', z', y'⟩ ⟨hpa₂, -, hz', -⟩ heq
    dsimp only at hpa hz hpa₂ hz'
    simp only [Prod.mk.injEq] at heq
    obtain ⟨heq, rfl⟩ := heq
    rw [mem_morseTrajectorySlice] at hz hz'
    obtain ⟨hpa', hac⟩ :=
      hX.ne_and_apply_lt_of_manifoldMorseIndex_eq_add_one hgap hpa ⟨hz.1, hz.2.1⟩
    obtain ⟨hpa₂', hac'⟩ :=
      hX.ne_and_apply_lt_of_manifoldMorseIndex_eq_add_one hgap hpa₂ ⟨hz'.1, hz'.2.1⟩
    obtain ⟨-, ha, rfl⟩ := hX.eq_of_levelPoint_eq_of_mem_midpoint hpa' hac hc hpa₂' hac' hc
      ⟨⟨hz.1, hz.2.1⟩, hz.2.2⟩ ⟨⟨hz'.1, hz'.2.1⟩, hz'.2.2⟩ heq
    rw [Subtype.ext ha]
  · rintro ⟨u, y⟩ ⟨a, hpa, hQ, hu, huc, hy⟩
    have ha := mem_criticalPoints_iff_mfderiv_eq_zero.2 (hX.mfderiv_eq_zero_of_mem_stableSet hu.2)
    obtain ⟨hpa', hac⟩ := hX.ne_and_apply_lt_of_manifoldMorseIndex_eq_add_one hgap hpa hu
    -- `u` is the level point of a point of the middle-level slice.
    obtain ⟨z, hz, hzu⟩ := (hX.bijOn_levelPoint_midpoint hpa' hac hc).surjOn ⟨hu, huc⟩
    exact ⟨(⟨a, ha⟩, z, y), ⟨hpa, hQ, (hX.mem_morseTrajectorySlice).2 ⟨hz.1.1, hz.1.2, hz.2⟩, hy⟩,
      Prod.ext hzu rfl⟩

/-- **Level points of trajectories broken at the target.** Let `f q < c` lie below every critical
value of `f` above `f q`. Moving the point `z` of the middle-level slice of a trajectory from a
critical point `b` with `ind b = ind q + 1` to `q` to the level `c` is a bijection from the triples
`(b, y, z)` with `Q b` and `R b y` onto the pairs `(y, u)` of a point `y` with `R b y` and a point
`u` on the level `c` of a trajectory from such a `b` to `q`. -/
theorem bijOn_levelPoint_morseTrajectorySlice_target {α : Type*} (Q : M → Prop)
    (R : M → α → Prop) {q : M} {c : ℝ} (hc : f q < c)
    (hgap : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f, f q < f x → c < f x) :
    BijOn (fun x : criticalPoints 𝓘(ℝ, E) f × α × M ↦ (x.2.1, hX.levelPoint c x.2.2))
      {x | Q x.1 ∧ manifoldMorseIndex 𝓘(ℝ, E) f x.1 = manifoldMorseIndex 𝓘(ℝ, E) f q + 1 ∧
        R x.1 x.2.1 ∧ x.2.2 ∈ hX.morseTrajectorySlice x.1 q}
      {w | ∃ b, Q b ∧ manifoldMorseIndex 𝓘(ℝ, E) f b = manifoldMorseIndex 𝓘(ℝ, E) f q + 1 ∧
        R b w.1 ∧ w.2 ∈ hX.flow.unstableSet b ∩ hX.flow.stableSet q ∧ f w.2 = c} := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨b, y, z⟩ ⟨hQ, hbq, hy, hz⟩
    rw [mem_morseTrajectorySlice] at hz
    obtain ⟨hbq', hcb⟩ :=
      hX.ne_and_lt_apply_of_manifoldMorseIndex_eq_add_one hgap hbq ⟨hz.1, hz.2.1⟩
    obtain ⟨hmem, hzc⟩ := hX.mapsTo_levelPoint hbq' hc hcb ⟨hz.1, hz.2.1⟩
    exact ⟨b, hQ, hbq, hy, hmem, hzc⟩
  · rintro ⟨b, y, z⟩ ⟨-, hbq, -, hz⟩ ⟨b', y', z'⟩ ⟨-, hbq₂, -, hz'⟩ heq
    dsimp only at hbq hz hbq₂ hz'
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, heq⟩ := heq
    rw [mem_morseTrajectorySlice] at hz hz'
    obtain ⟨hbq', hcb⟩ :=
      hX.ne_and_lt_apply_of_manifoldMorseIndex_eq_add_one hgap hbq ⟨hz.1, hz.2.1⟩
    obtain ⟨hbq₂', hcb'⟩ :=
      hX.ne_and_lt_apply_of_manifoldMorseIndex_eq_add_one hgap hbq₂ ⟨hz'.1, hz'.2.1⟩
    obtain ⟨hb, -, rfl⟩ := hX.eq_of_levelPoint_eq_of_mem_midpoint hbq' hc hcb hbq₂' hc hcb'
      ⟨⟨hz.1, hz.2.1⟩, hz.2.2⟩ ⟨⟨hz'.1, hz'.2.1⟩, hz'.2.2⟩ heq
    rw [Subtype.ext hb]
  · rintro ⟨y, u⟩ ⟨b, hQ, hbq, hy, hu, huc⟩
    have hb := mem_criticalPoints_iff_mfderiv_eq_zero.2
      (hX.mfderiv_eq_zero_of_mem_unstableSet hu.1)
    obtain ⟨hbq', hcb⟩ := hX.ne_and_lt_apply_of_manifoldMorseIndex_eq_add_one hgap hbq hu
    -- `u` is the level point of a point of the middle-level slice.
    obtain ⟨z, hz, hzu⟩ := (hX.bijOn_levelPoint_midpoint hbq' hc hcb).surjOn ⟨hu, huc⟩
    exact ⟨(⟨b, hb⟩, y, z), ⟨hQ, hbq, hy, (hX.mem_morseTrajectorySlice).2 ⟨hz.1.1, hz.1.2, hz.2⟩⟩,
      Prod.ext rfl hzu⟩

namespace IsMorseSmale

variable {hX : IsAdaptedPseudoGradient f X} (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)

/-- The coefficient of the critical point `q` in the mod-two Morse boundary of the critical point
`p`: the number of trajectories from `p` to `q` modulo two when `ind p = ind q + 1`, and `0`
otherwise. The finiteness of the trajectory slice enters the definition, so no infinite slice is
silently counted as zero. -/
noncomputable def morseBoundaryCoeff (p q : criticalPoints 𝓘(ℝ, E) f) : ZMod 2 :=
  if hind : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1 then
    (h.finite_morseTrajectorySlice hf hind).toFinset.card
  else 0

/-- For critical points of consecutive index, the boundary coefficient is the number of
trajectories, read on the middle level, modulo two. -/
theorem morseBoundaryCoeff_eq_ncard {p q : criticalPoints 𝓘(ℝ, E) f}
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1) :
    h.morseBoundaryCoeff hf p q = ((hX.morseTrajectorySlice p q).ncard : ZMod 2) := by
  rw [morseBoundaryCoeff, dite_eq_left hind, ncard_eq_toFinset_card _
    (h.finite_morseTrajectorySlice hf hind)]

/-- **The Morse boundary counts unparametrized trajectories.** For critical points of consecutive
index, the coefficient of `q` in the mod-two Morse boundary of `p` is the number of unparametrized
trajectories from `p` to `q`, modulo two. -/
theorem morseBoundaryCoeff_eq_natCard {p q : criticalPoints 𝓘(ℝ, E) f}
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1) :
    h.morseBoundaryCoeff hf p q =
      (Nat.card (Quotient (Flow.connectingOrbitSetoid hX.flow p q)) : ZMod 2) := by
  rw [h.morseBoundaryCoeff_eq_ncard hf hind, hX.natCard_orbitQuotient_eq_ncard_morseTrajectorySlice]

/-- The boundary coefficient vanishes between critical points whose indices do not differ by
one. -/
@[simp]
theorem morseBoundaryCoeff_eq_zero_of_morseIndex_ne_add_one {p q : criticalPoints 𝓘(ℝ, E) f}
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f p ≠ manifoldMorseIndex 𝓘(ℝ, E) f q + 1) :
    h.morseBoundaryCoeff hf p q = 0 := by
  rw [morseBoundaryCoeff, dite_eq_right hind]

/-- A nonzero boundary coefficient joins critical points whose indices differ by one. -/
theorem morseIndex_eq_add_one_of_morseBoundaryCoeff_ne_zero {p q : criticalPoints 𝓘(ℝ, E) f}
    (hpq : h.morseBoundaryCoeff hf p q ≠ 0) :
    manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1 := by
  by_contra hind
  exact hpq (h.morseBoundaryCoeff_eq_zero_of_morseIndex_ne_add_one hf hind)

/-- A nonzero boundary coefficient joins critical points with strictly decreasing critical
value. -/
theorem value_lt_of_morseBoundaryCoeff_ne_zero {p q : criticalPoints 𝓘(ℝ, E) f}
    (hpq : h.morseBoundaryCoeff hf p q ≠ 0) : f q < f p := by
  have hind := h.morseIndex_eq_add_one_of_morseBoundaryCoeff_ne_zero hf hpq
  rw [h.morseBoundaryCoeff_eq_ncard hf hind] at hpq
  obtain ⟨z, hz⟩ := nonempty_of_ncard_ne_zero fun h0 ↦ hpq (by rw [h0, Nat.cast_zero])
  have hne : (p : M) ≠ q := fun he ↦ by
    rw [he] at hind
    omega
  exact hX.value_lt_of_mem_morseTrajectorySlice hne hz

/-- The boundary coefficient vanishes unless the critical value drops. -/
theorem morseBoundaryCoeff_eq_zero_of_value_le {p q : criticalPoints 𝓘(ℝ, E) f}
    (hpq : f p ≤ f q) : h.morseBoundaryCoeff hf p q = 0 := by
  by_contra hne
  exact (h.value_lt_of_morseBoundaryCoeff_ne_zero hf hne).not_ge hpq

/-- **The mod-two Morse boundary.** The `ZMod 2`-linear endomorphism of the free module on the
critical points of `f` sending a critical point `p` to the sum of the critical points `q` with
`ind q = ind p - 1`, each weighted by the number of trajectories from `p` to `q` modulo two. -/
noncomputable def morseBoundary :
    (criticalPoints 𝓘(ℝ, E) f →₀ ZMod 2) →ₗ[ZMod 2] (criticalPoints 𝓘(ℝ, E) f →₀ ZMod 2) :=
  haveI := hf.finite_criticalPoints.to_subtype
  Finsupp.linearCombination (ZMod 2) fun p ↦
    Finsupp.ofSupportFinite (h.morseBoundaryCoeff hf p) (toFinite _)

/-- The coefficient of `q` in the Morse boundary of a chain `c` is the sum over the critical
points `p` of `c p` times the boundary coefficient `morseBoundaryCoeff`: the number of
trajectories from `p` to `q` modulo two when `ind p = ind q + 1`, and zero otherwise. -/
theorem morseBoundary_apply (c : criticalPoints 𝓘(ℝ, E) f →₀ ZMod 2)
    (q : criticalPoints 𝓘(ℝ, E) f) :
    h.morseBoundary hf c q = c.sum fun p a ↦ a * h.morseBoundaryCoeff hf p q := by
  simp [morseBoundary, Finsupp.linearCombination_apply, Finsupp.ofSupportFinite_coe]

/-- The coefficient of `q` in the Morse boundary of `a • p` is `a` times the boundary
coefficient `morseBoundaryCoeff`: the number of trajectories from `p` to `q` modulo two when
`ind p = ind q + 1`, and zero otherwise. -/
@[simp]
theorem morseBoundary_single_apply (p q : criticalPoints 𝓘(ℝ, E) f) (a : ZMod 2) :
    h.morseBoundary hf (Finsupp.single p a) q = a * h.morseBoundaryCoeff hf p q := by
  rw [morseBoundary_apply, Finsupp.sum_single_index (zero_mul _)]

/-- A linear map `φ` takes the Morse boundary of a critical point `p` to the sum over the critical
points `q` of the boundary coefficient of `(p, q)` times `φ q`. -/
theorem apply_morseBoundary_single [Fintype (criticalPoints 𝓘(ℝ, E) f)] {N : Type*}
    [AddCommMonoid N] [Module (ZMod 2) N]
    (φ : (criticalPoints 𝓘(ℝ, E) f →₀ ZMod 2) →ₗ[ZMod 2] N) (p : criticalPoints 𝓘(ℝ, E) f) :
    φ (h.morseBoundary hf (Finsupp.single p 1)) =
      ∑ q, h.morseBoundaryCoeff hf p q • φ (Finsupp.single q 1) := by
  conv_lhs => rw [← Finsupp.univ_sum_single (h.morseBoundary hf (Finsupp.single p 1))]
  simp_rw [map_sum, morseBoundary_single_apply, one_mul,
    ← Finsupp.smul_single_one _ (h.morseBoundaryCoeff hf p _), map_smul]

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
