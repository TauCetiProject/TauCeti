/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupAction.Orbit.Basic
import Mathlib.GroupTheory.GroupAction.Blocks

/-!
# Subgroup orbits under the normalizer

The normalizer of a subgroup permutes its orbits. This follows from the orbit
formula for normal subgroups applied inside the normalizer.

For a subgroup `N` of `G`, whether `g ∈ G` maps a point `y` into its own `N`-orbit depends only on
the coset `N g` (`MulAction.inv_mul_smul_mem_orbit_iff`). If `g` normalizes `N`, this condition is
equivalent to `g` preserving the `N`-orbit of `y`, and so it depends only on that orbit
(`MulAction.smul_smul_mem_orbit_iff`).

Let `s` be a set of representatives of the orbits of a subgroup `T`, up to a subgroup `T₀`: it meets
every `T`-orbit, and an element of `T` maps a point of `s` into `s` exactly when it is in `T₀`.
Suppose that `T₀ ∩ T` is normal in `T`. Translation by an element that normalizes `T` and `T₀` need
not preserve `s`, but it can be corrected on each `T`-orbit by an element of `T` to map `s` into
itself (`MulAction.exists_forall_smul_smul_mem_of_mem_normalizer`).
-/

public section

open scoped Pointwise in
/-- An element of the normalizer sends each subgroup orbit onto the orbit of the
translated point. -/
theorem Subgroup.image_smul_orbit_of_mem_normalizer {G X : Type*} [Group G] [MulAction G X]
    (H : Subgroup G) {g : G} (hg : g ∈ Subgroup.normalizer (H : Set G)) (x : X) :
    (g • ·) '' MulAction.orbit H x = MulAction.orbit H (g • x) := by
  rw [Set.image_smul]
  have h := MulAction.smul_orbit_eq_orbit_smul
    (H.subgroupOf (Subgroup.normalizer (H : Set G))) x ⟨g, hg⟩
  rw [MulAction.orbit_subgroupOf, MulAction.orbit_subgroupOf, inf_eq_left.mpr H.le_normalizer] at h
  simpa only [Subgroup.smul_def] using h

namespace MulAction

/-- If `g ∈ G` normalizes the subgroup `N`, the set of points whose `N`-orbit is preserved by `g` is
invariant under `N`. -/
theorem smul_smul_mem_orbit_iff {G X : Type*} [Group G] [MulAction G X] {N : Subgroup G}
    {g : G} (hg : g ∈ Subgroup.normalizer (N : Set G)) (n : N) (y : X) :
    g • n • y ∈ orbit N (n • y) ↔ g • y ∈ orbit N y := by
  rw [← orbit_eq_iff, ← N.image_smul_orbit_of_mem_normalizer hg, orbit_smul,
    N.image_smul_orbit_of_mem_normalizer hg, orbit_eq_iff]

/-- Whether `g ∈ G` moves `y` within its `N`-orbit, that is `g • y ∈ N • y`, depends only on the
coset `N g`. -/
theorem inv_mul_smul_mem_orbit_iff {G X : Type*} [Group G] [MulAction G X] {N : Subgroup G}
    (n : N) (g : G) (y : X) : ((n : G)⁻¹ * g) • y ∈ orbit N y ↔ g • y ∈ orbit N y := by
  rw [mul_smul, ← Subgroup.coe_inv, ← Subgroup.smul_def, ← orbit_eq_iff, orbit_smul, orbit_eq_iff]

/-- Let `s` be a set that meets every `T`-orbit, such that an element of `T` maps a point of `s`
into `s` exactly when it is in `T₀`, where `T₀ ∩ T` is normal in `T`. If `w` normalizes `T` and
`T₀`, then translation by `w` can be corrected on each `T`-orbit by an element `l` of `T`, so that
`x ↦ l • w • x` maps the points of `s` in this orbit into `s`. -/
theorem exists_forall_smul_smul_mem_of_mem_normalizer {G X : Type*} [Group G] [MulAction G X]
    {T T₀ : Subgroup G} [hn : (T₀.subgroupOf T).Normal] {s : Set X}
    (hex : ∀ x : X, ∃ g ∈ T, g • x ∈ s)
    (hs : ∀ x ∈ s, ∀ g ∈ T, g • x ∈ s ↔ g ∈ T₀) {w : G}
    (hw : w ∈ Subgroup.normalizer (T : Set G)) (hw₀ : w ∈ Subgroup.normalizer (T₀ : Set G))
    (q : orbitRel.Quotient T X) :
    ∃ l ∈ T, ∀ x ∈ s, Quotient.mk (orbitRel T X) x = q → l • w • x ∈ s := by
  rw [Subgroup.mem_normalizer_iff] at hw hw₀
  induction q using Quotient.inductionOn with | _ x
  obtain ⟨g, hg, hx⟩ := hex x
  obtain ⟨l, hl, hlx⟩ := hex (w • g • x)
  refine ⟨l, hl, fun y hy hyx ↦ ?_⟩
  obtain ⟨⟨h, hh⟩, rfl⟩ := orbitRel_apply.1 (Quotient.eq.1 hyx)
  have hmem : h * g⁻¹ ∈ T := mul_mem hh (inv_mem hg)
  have h₀ : h * g⁻¹ ∈ T₀ := (hs _ hx _ hmem).1 (by simpa [mul_smul, Subgroup.smul_def] using hy)
  have hmem' := (hw _).1 hmem
  have h₀' : l * (w * (h * g⁻¹) * w⁻¹) * l⁻¹ ∈ T₀ := by
    simpa only [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv] using
      hn.conj_mem ⟨_, hmem'⟩ (Subgroup.mem_subgroupOf.2 ((hw₀ _).1 h₀)) ⟨l, hl⟩
  convert (hs _ hlx _ (mul_mem (mul_mem hl hmem') (inv_mem hl))).2 h₀' using 1
  simp [mul_smul, Subgroup.smul_def]

end MulAction
