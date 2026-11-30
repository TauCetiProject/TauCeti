/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.TopologicalEntropy.CoverEntropy
public import Mathlib.Dynamics.TopologicalEntropy.NetEntropy
public import TauCeti.Dynamics.OrbitWindow.Factor

/-!
# Finite-window spanning and separated sets

For an action of `M` on `X`, a window `F : Finset M` and an entourage `U`,
`TauCeti.IsOrbitCoverOf F K U s` says that every point of `K` stays `U`-close along `F` to a point
of `s` (a spanning set), and `TauCeti.IsOrbitNetIn F K U s` says that `s ⊆ K` and the
`orbitEntourage F U`-balls around points of `s` are pairwise disjoint (a separated set). They are
Mathlib's `Dynamics.IsDynCoverOf` and `Dynamics.IsDynNetIn` with the dynamical entourage replaced
by the orbit entourage `TauCeti.orbitEntourage F U`, and for `IterateMulAct T` along
`{0, …, n - 1}` they are exactly those (`TauCeti.isOrbitCoverOf_iterateWindow_iff`,
`TauCeti.isOrbitNetIn_iterateWindow_iff`). No amenability is needed.

Spanning sets stay spanning for smaller windows, larger entourages and smaller sets, separated
sets stay separated for larger windows, smaller entourages and larger sets, and an equivariant
map sending `U`-close pairs to `V`-close pairs carries `U`-spanning sets of `K` to `V`-spanning
sets of the image, and separated sets of the image lift to separated sets of `K`.

## Main definitions

* `TauCeti.IsOrbitCoverOf F K U s`, `TauCeti.IsOrbitNetIn F K U s`.

## Main results

* `TauCeti.isOrbitCoverOf_iterateWindow_iff`, `TauCeti.isOrbitNetIn_iterateWindow_iff`.
* `TauCeti.IsOrbitCoverOf.anti_window`, `TauCeti.IsOrbitCoverOf.mono_entourage`,
  `TauCeti.IsOrbitCoverOf.anti_set`, `TauCeti.IsOrbitNetIn.mono_window`,
  `TauCeti.IsOrbitNetIn.anti_entourage`, `TauCeti.IsOrbitNetIn.mono_set`.
* `TauCeti.isOrbitCoverOf_empty`, `TauCeti.isOrbitCoverOf_empty_right`,
  `TauCeti.isOrbitCoverOf_empty_window`, `TauCeti.isOrbitNetIn_empty`,
  `TauCeti.isOrbitNetIn_singleton`: degenerate cases.
* `TauCeti.IsOrbitCoverOf.image`: factor transport of spanning sets.
* `TauCeti.IsOrbitNetIn.of_image`, `TauCeti.IsOrbitNetIn.exists_lift`: factor transport of
  separated sets.
-/

public section

namespace TauCeti

variable {M X Y : Type*}

section SMul

variable [SMul M X]

/-- `s` spans `K` along the window `F` at scale `U`: every point of `K` stays `U`-close along `F`
to some point of `s`. -/
def IsOrbitCoverOf (F : Finset M) (K : Set X) (U : SetRel X X) (s : Set X) : Prop :=
  SetRel.IsCover (orbitEntourage F U) K s

/-- `s` is a separated subset of `K` along the window `F` at scale `U`: the `orbitEntourage F U`
balls around the points of `s` are pairwise disjoint. -/
def IsOrbitNetIn (F : Finset M) (K : Set X) (U : SetRel X X) (s : Set X) : Prop :=
  s ⊆ K ∧ s.PairwiseDisjoint fun x ↦ (orbitEntourage F U).inv.ball x

theorem isOrbitCoverOf_def {F : Finset M} {K : Set X} {U : SetRel X X} {s : Set X} :
    IsOrbitCoverOf F K U s ↔ SetRel.IsCover (orbitEntourage F U) K s :=
  Iff.rfl

theorem isOrbitNetIn_def {F : Finset M} {K : Set X} {U : SetRel X X} {s : Set X} :
    IsOrbitNetIn F K U s ↔ s ⊆ K ∧ s.PairwiseDisjoint fun x ↦ (orbitEntourage F U).inv.ball x :=
  Iff.rfl

variable {F G : Finset M} {K L : Set X} {U V : SetRel X X} {s : Set X}

/-- Every set spans the empty set. -/
@[simp]
theorem isOrbitCoverOf_empty : IsOrbitCoverOf F (∅ : Set X) U s :=
  SetRel.IsCover.empty

/-- Only the empty set is spanned by the empty set. -/
@[simp]
theorem isOrbitCoverOf_empty_right : IsOrbitCoverOf F K U ∅ ↔ K = ∅ :=
  SetRel.isCover_empty_right

/-- A set spanning a nonempty set is nonempty. -/
theorem IsOrbitCoverOf.nonempty (hK : K.Nonempty) (h : IsOrbitCoverOf F K U s) : s.Nonempty :=
  SetRel.IsCover.nonempty h hK

/-- Along the empty window, `s` spans `K` exactly when `K` is empty or `s` is nonempty. -/
@[simp]
theorem isOrbitCoverOf_empty_window :
    IsOrbitCoverOf (∅ : Finset M) K U s ↔ K = ∅ ∨ s.Nonempty := by
  rcases K.eq_empty_or_nonempty with rfl | hK
  · simp
  refine ⟨fun h ↦ .inr (h.nonempty hK), fun h ↦ ?_⟩
  obtain ⟨y, hy⟩ := h.resolve_left hK.ne_empty
  exact fun _ _ ↦ ⟨y, hy, by simp⟩

/-- Spanning sets of `K` span every subset of `K`. -/
theorem IsOrbitCoverOf.anti_set (hKL : K ⊆ L) (h : IsOrbitCoverOf F L U s) :
    IsOrbitCoverOf F K U s :=
  SetRel.IsCover.anti hKL h

/-- The empty set is separated in every set. -/
theorem isOrbitNetIn_empty : IsOrbitNetIn F K U (∅ : Set X) :=
  ⟨Set.empty_subset K, Set.pairwiseDisjoint_empty⟩

/-- A singleton of a point of `K` is separated in `K`. -/
theorem isOrbitNetIn_singleton {x : X} (hx : x ∈ K) : IsOrbitNetIn F K U {x} :=
  ⟨Set.singleton_subset_iff.2 hx, Set.pairwiseDisjoint_singleton x _⟩

/-- Separated subsets of `K` are separated in every superset of `K`. -/
theorem IsOrbitNetIn.mono_set (hKL : K ⊆ L) (h : IsOrbitNetIn F K U s) :
    IsOrbitNetIn F L U s :=
  ⟨h.1.trans hKL, h.2⟩

/-- Spanning sets for a window span for every smaller window. -/
theorem IsOrbitCoverOf.anti_window (hFG : F ⊆ G) (h : IsOrbitCoverOf G K U s) :
    IsOrbitCoverOf F K U s :=
  SetRel.IsCover.mono_entourage (orbitEntourage_anti hFG U) h

/-- Spanning sets at scale `U` span at every larger scale. -/
theorem IsOrbitCoverOf.mono_entourage (hUV : U ⊆ V) (h : IsOrbitCoverOf F K U s) :
    IsOrbitCoverOf F K V s :=
  SetRel.IsCover.mono_entourage (orbitEntourage_mono F hUV) h

/-- Separated sets for a window are separated for every larger window. -/
theorem IsOrbitNetIn.mono_window (hFG : F ⊆ G) (h : IsOrbitNetIn F K U s) :
    IsOrbitNetIn G K U s :=
  ⟨h.1, h.2.mono fun x ↦ SetRel.ball_mono (SetRel.inv_mono (orbitEntourage_anti hFG U)) x⟩

/-- Separated sets at scale `U` are separated at every smaller scale. -/
theorem IsOrbitNetIn.anti_entourage (hVU : V ⊆ U) (h : IsOrbitNetIn F K U s) :
    IsOrbitNetIn F K V s :=
  ⟨h.1, h.2.mono fun x ↦ SetRel.ball_mono (SetRel.inv_mono (orbitEntourage_mono F hVU)) x⟩

/-- **Factor transport.** An equivariant map sending `U`-close pairs to `V`-close pairs carries a
set spanning `K` along `F` at scale `U` to a set spanning the image of `K` at scale `V`. -/
theorem IsOrbitCoverOf.image [SMul M Y] {π : X → Y} (hπ : ∀ (g : M) (x : X), π (g • x) = g • π x)
    {V : SetRel Y Y} (hUV : ∀ x y, (x, y) ∈ U → (π x, π y) ∈ V) (h : IsOrbitCoverOf F K U s) :
    IsOrbitCoverOf F (π '' K) V (π '' s) := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, hxy⟩ := h hx
  exact ⟨π y, Set.mem_image_of_mem π hy, mapsTo_orbitEntourage hπ F (fun p hp ↦ hUV p.1 p.2 hp) hxy⟩

/-- **Factor transport of separated sets.** Let an equivariant map send `U`-close pairs to
`V`-close pairs. If `s ⊆ K`, the map is injective on `s`, and the image of `s` is separated in the
image of `K` along `F` at scale `V`, then `s` is separated in `K` along `F` at scale `U`. -/
theorem IsOrbitNetIn.of_image [SMul M Y] {π : X → Y}
    (hπ : ∀ (g : M) (x : X), π (g • x) = g • π x) {V : SetRel Y Y}
    (hUV : ∀ x y, (x, y) ∈ U → (π x, π y) ∈ V) (hsK : s ⊆ K) (hinj : Set.InjOn π s)
    (h : IsOrbitNetIn F (π '' K) V (π '' s)) : IsOrbitNetIn F K U s := by
  have hmaps := mapsTo_orbitEntourage hπ F (U := U) (V := V) fun p hp ↦ hUV p.1 p.2 hp
  refine ⟨hsK, fun x hx y hy hxy ↦ Set.disjoint_left.2 fun z hzx hzy ↦ ?_⟩
  exact Set.disjoint_left.1
    (h.2 (Set.mem_image_of_mem π hx) (Set.mem_image_of_mem π hy) fun he ↦ hxy (hinj hx hy he))
    (hmaps hzx) (hmaps hzy)

/-- **Separated sets lift along factors.** Let an equivariant map send `U`-close pairs to
`V`-close pairs. Every set `t` separated in the image of `K` along `F` at scale `V` is the
injective image of a set separated in `K` along `F` at scale `U`. -/
theorem IsOrbitNetIn.exists_lift [SMul M Y] {π : X → Y}
    (hπ : ∀ (g : M) (x : X), π (g • x) = g • π x) {V : SetRel Y Y}
    (hUV : ∀ x y, (x, y) ∈ U → (π x, π y) ∈ V) {t : Set Y} (h : IsOrbitNetIn F (π '' K) V t) :
    ∃ s ⊆ K, π '' s = t ∧ Set.InjOn π s ∧ IsOrbitNetIn F K U s := by
  obtain ⟨s, hs, hbij⟩ := Set.exists_subset_bijOn (K ∩ π ⁻¹' t) π
  have ht : π '' (K ∩ π ⁻¹' t) = t := by
    rw [Set.image_inter_preimage, Set.inter_eq_right.2 h.1]
  rw [ht] at hbij
  have hsK : s ⊆ K := hs.trans Set.inter_subset_left
  refine ⟨s, hsK, hbij.image_eq, hbij.injOn, IsOrbitNetIn.of_image hπ hUV hsK hbij.injOn ?_⟩
  rwa [hbij.image_eq]

end SMul

section Iterate

variable (T : X → X) {K : Set X} {U : SetRel X X} {s : Set X} {n : ℕ}

/-- For `IterateMulAct T` along `{0, …, n - 1}`, spanning sets are Mathlib's dynamical covers. -/
theorem isOrbitCoverOf_iterateWindow_iff :
    IsOrbitCoverOf (iterateWindow T n) K U s ↔ Dynamics.IsDynCoverOf T K U n s := by
  rw [isOrbitCoverOf_def, orbitEntourage_iterateWindow]
  rfl

/-- For `IterateMulAct T` along `{0, …, n - 1}`, separated sets are Mathlib's dynamical nets. -/
theorem isOrbitNetIn_iterateWindow_iff :
    IsOrbitNetIn (iterateWindow T n) K U s ↔ Dynamics.IsDynNetIn T K U n s := by
  rw [isOrbitNetIn_def, orbitEntourage_iterateWindow]
  rfl

end Iterate

end TauCeti
