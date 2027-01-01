/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.GroupAction.TransverseSlice
public import TauCeti.Geometry.Manifold.Instances.Comap.Basic
public import TauCeti.Topology.IsLocalHomeomorph.Basic

import TauCeti.Geometry.Manifold.LocalDiffeomorph.Prod.Basic

/-!
# Refinements of families of slices

Let a Lie group `G` act on `M`, and let `σ : X → M` and `τ : Y → M` be two families of slices: maps
whose slice maps `(h, x) ↦ h • σ x` and `(h, y) ↦ h • τ y` are local diffeomorphisms. A
*refinement* of `σ` by `τ` is a map `φ : Y → X` with labels `b : Y → G` such that

`b y • σ (φ y) = τ y`.

Such a `φ` is a local diffeomorphism as soon as `φ` and `b` are continuous
(`TauCeti.isLocalDiffeomorph_of_smul_eq`); conversely, moving and reindexing a family of slices
along a local diffeomorphism gives a family of slices (`IsLocalDiffeomorph.smul_slice_refine`).
Every orbit that `τ` meets is met by `σ` (`TauCeti.exists_smul_eq_of_smul_eq`).

Any two families of slices have a common refinement: the fibre product `Z` of the slice map of `σ`
with `τ`, whose points are the `(g, x, y)` with `g • σ x = τ y`, carries the family
`(g, x, y) ↦ τ y`. It refines `τ` along the local diffeomorphism `(g, x, y) ↦ y` with labels `1`
(`TauCeti.isLocalDiffeomorph_pullback_snd_of_isLocalDiffeomorph_smul`), and `σ` along the local
diffeomorphism `(g, x, y) ↦ x` with the smooth labels `(g, x, y) ↦ g`
(`TauCeti.isLocalDiffeomorph_snd_pullback_fst_of_isLocalDiffeomorph_smul`,
`TauCeti.contMDiff_fst_pullback_fst_of_isLocalDiffeomorph_smul`). It meets every orbit that both
families meet (`TauCeti.exists_smul_pullback_eq`).

## Main results

* `TauCeti.exists_smul_eq_of_smul_eq`: a family meets every orbit that a refinement of it meets.
* `TauCeti.contMDiff_label_of_smul_eq`, `TauCeti.contMDiff_of_smul_eq`: the labels and the map of a
  refinement are smooth as soon as they are continuous.
* `TauCeti.isLocalDiffeomorph_of_smul_eq`: a refinement between two families of slices is a local
  diffeomorphism.
* `TauCeti.exists_smul_pullback_eq`,
  `TauCeti.isLocalDiffeomorph_pullback_snd_of_isLocalDiffeomorph_smul`,
  `TauCeti.contMDiff_fst_pullback_fst_of_isLocalDiffeomorph_smul`,
  `TauCeti.isLocalDiffeomorph_snd_pullback_fst_of_isLocalDiffeomorph_smul`: two families of slices
  have a common refinement.

## References

* I. Moerdijk and J. Mrčun, *Introduction to foliations and Lie groupoids*, Section 5.4.
-/

public section

open Function
open scoped Manifold ContDiff

namespace TauCeti

variable {G M X Y : Type*}

/-- **A family of slices meets every orbit that a refinement of it meets.** If
`b y • σ (φ y) = τ y` and `m` lies in the orbit of some `τ y`, then `m` lies in the orbit of
`σ (φ y)`. -/
theorem exists_smul_eq_of_smul_eq [Semigroup G] [SemigroupAction G M] {σ : X → M} {τ : Y → M}
    {φ : Y → X} {b : Y → G} (h : ∀ y, b y • σ (φ y) = τ y) {m : M}
    (hτ : ∃ g : G, ∃ y : Y, g • τ y = m) : ∃ g : G, ∃ x : X, g • σ x = m := by
  obtain ⟨g, y, hy⟩ := hτ
  exact ⟨g * b y, φ y, by rw [mul_smul, h, hy]⟩

/-- **The common refinement of two families of slices meets every orbit both families meet.** The
points of the fibre product of the slice map of `σ` with `τ` are the `(g, x, y)` with
`g • σ x = τ y`. -/
theorem exists_smul_pullback_eq [Group G] [MulAction G M] {σ : X → M} {τ : Y → M} {m : M}
    (hσ : ∃ g : G, ∃ x : X, g • σ x = m) (hτ : ∃ g : G, ∃ y : Y, g • τ y = m) :
    ∃ (g : G) (z : (fun p : G × X ↦ p.1 • σ p.2).Pullback τ), g • τ z.snd = m := by
  obtain ⟨g, x, hx⟩ := hσ
  obtain ⟨k, y, hy⟩ := hτ
  exact ⟨k, ⟨((k⁻¹ * g, x), y), by simp [mul_smul, hx, ← hy]⟩, hy⟩

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H}
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [TopologicalSpace H']
  {I' : ModelWithCorners 𝕜 E' H'}
  {F K : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace K]
  {J : ModelWithCorners 𝕜 F K}
  {F' K' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] [TopologicalSpace K']
  {J' : ModelWithCorners 𝕜 F' K'} {n : ℕ∞ω}
  [Group G] [TopologicalSpace G] [ChartedSpace H G]
  [TopologicalSpace X] [ChartedSpace K X] [TopologicalSpace Y] [ChartedSpace K' Y]
  [TopologicalSpace M] [ChartedSpace H' M] [MulAction G M] {σ : X → M} {τ : Y → M}

/-- **The labels of a refinement are smooth.** If the slice map of `σ` is a `C^n` local
diffeomorphism, `τ` is `C^n`, `φ` and `b` are continuous and `b y • σ (φ y) = τ y`, then `b` is
`C^n`: the slice map of `σ` sends the continuous map `y ↦ (b y, φ y)` to `τ`. -/
theorem contMDiff_label_of_smul_eq {φ : Y → X} {b : Y → G}
    (hΦ : IsLocalDiffeomorph (I.prod J) I' n fun p : G × X ↦ p.1 • σ p.2)
    (hτ : ContMDiff J' I' n τ) (hφ : Continuous φ) (hb : Continuous b)
    (h : ∀ y, b y • σ (φ y) = τ y) : ContMDiff J' I n b :=
  contMDiff_fst.comp <| (hΦ.comp_contMDiff_iff (hb.prodMk hφ)).1 (hτ.congr h)

/-- **The map of a refinement is smooth.** If the slice map of `σ` is a `C^n` local diffeomorphism,
`τ` is `C^n`, `φ` and `b` are continuous and `b y • σ (φ y) = τ y`, then `φ` is `C^n`. The companion
for the labels `b` is `TauCeti.contMDiff_label_of_smul_eq`. -/
theorem contMDiff_of_smul_eq {φ : Y → X} {b : Y → G}
    (hΦ : IsLocalDiffeomorph (I.prod J) I' n fun p : G × X ↦ p.1 • σ p.2)
    (hτ : ContMDiff J' I' n τ) (hφ : Continuous φ) (hb : Continuous b)
    (h : ∀ y, b y • σ (φ y) = τ y) : ContMDiff J' J n φ :=
  contMDiff_snd.comp <| (hΦ.comp_contMDiff_iff (hb.prodMk hφ)).1 (hτ.congr h)

/-- **Refinements between families of slices are local diffeomorphisms.** If the slice maps of `σ`
and `τ` are `C^n` local diffeomorphisms, `φ` and `b` are continuous and `b y • σ (φ y) = τ y`, then
`φ` is a `C^n` local diffeomorphism. -/
theorem isLocalDiffeomorph_of_smul_eq [LieGroup I n G] {φ : Y → X} {b : Y → G}
    (hΦ : IsLocalDiffeomorph (I.prod J) I' n fun p : G × X ↦ p.1 • σ p.2)
    (hΨ : IsLocalDiffeomorph (I.prod J') I' n fun p : G × Y ↦ p.1 • τ p.2)
    (hφ : Continuous φ) (hb : Continuous b) (h : ∀ y, b y • σ (φ y) = τ y) :
    IsLocalDiffeomorph J' J n φ := by
  have hb :=
    contMDiff_label_of_smul_eq hΦ (contMDiff_of_contMDiff_smul_slice hΨ.contMDiff) hφ hb h
  -- Undoing the labels turns `τ` into `σ ∘ φ`, whose slice map is that of `σ` after `id × φ`.
  have hσφ := hΨ.smul_slice_refine (τ := σ ∘ φ) (φ := id) (b := fun y ↦ (b y)⁻¹)
    (Diffeomorph.refl J' Y n).isLocalDiffeomorph ((contMDiff_inv I n).comp hb)
    fun y ↦ by simp [← h]
  have hid : IsLocalDiffeomorph (I.prod J') (I.prod J) n (Prod.map (id : G → G) φ) := fun p ↦
    .of_comp_left (hσφ p) (hΦ _) (continuous_id.prodMap hφ).continuousAt
  exact fun y ↦ (hid (1, y)).snd_of_prodMap

/-- **The common refinement of two families of slices refines the second along its projection.**
Let the slice map of `σ : X → M` be a `C^n` local diffeomorphism, let `τ : Y → M` be continuous, for
instance another family of slices, and let `Z` be the fibre product of the slice map of `σ` with
`τ`, whose points are the `(g, x, y)` with `g • σ x = τ y`, with the charts of `Y` pulled back along
`(g, x, y) ↦ y`. Then `(g, x, y) ↦ y` is a `C^n` local diffeomorphism `Z → Y`, along which the
family `(g, x, y) ↦ τ y` refines `τ` with labels `1`. -/
theorem isLocalDiffeomorph_pullback_snd_of_isLocalDiffeomorph_smul
    (hΦ : IsLocalDiffeomorph (I.prod J) I' n fun p : G × X ↦ p.1 • σ p.2) (hτ : Continuous τ) :
    letI := (hΦ.isLocalHomeomorph.pullback_snd hτ).chartedSpaceComap (H := K')
    IsLocalDiffeomorph J' J' n (Pullback.snd : (fun p : G × X ↦ p.1 • σ p.2).Pullback τ → Y) :=
  (hΦ.isLocalHomeomorph.pullback_snd hτ).isLocalDiffeomorph_chartedSpaceComap

/-- **The labels of the common refinement of two families of slices are smooth.** In the setting of
`TauCeti.isLocalDiffeomorph_pullback_snd_of_isLocalDiffeomorph_smul`, if `τ` is `C^n`, then the
labels `(g, x, y) ↦ g`, with which `(g, x, y) ↦ τ y` refines `σ`, are `C^n` on the fibre product. -/
theorem contMDiff_fst_pullback_fst_of_isLocalDiffeomorph_smul
    (hΦ : IsLocalDiffeomorph (I.prod J) I' n fun p : G × X ↦ p.1 • σ p.2)
    (hτ : ContMDiff J' I' n τ) :
    letI := (hΦ.isLocalHomeomorph.pullback_snd hτ.continuous).chartedSpaceComap (H := K')
    ContMDiff J' I n (fun z : (fun p : G × X ↦ p.1 • σ p.2).Pullback τ ↦ z.fst.1) := by
  let := (hΦ.isLocalHomeomorph.pullback_snd hτ.continuous).chartedSpaceComap (H := K')
  have hfstc : Continuous (Pullback.fst : (fun p : G × X ↦ p.1 • σ p.2).Pullback τ → G × X) :=
    continuous_fst.comp continuous_subtypeVal
  -- The slice map of `σ` after `(g, x, y) ↦ (g, x)` is the smooth map `(g, x, y) ↦ τ y`.
  exact contMDiff_fst.comp <| (hΦ.comp_contMDiff_iff hfstc).1
    ((hτ.comp (isLocalDiffeomorph_pullback_snd_of_isLocalDiffeomorph_smul hΦ
      hτ.continuous).contMDiff).congr fun z ↦ z.property)

/-- **Two families of slices have a common refinement.** In the setting of
`TauCeti.isLocalDiffeomorph_pullback_snd_of_isLocalDiffeomorph_smul`, if the slice map of `τ` is
also a `C^n` local diffeomorphism, then the family `(g, x, y) ↦ τ y` on the fibre product also
refines `σ`, along the map `(g, x, y) ↦ x` with the `C^n` labels `(g, x, y) ↦ g`
(`TauCeti.contMDiff_fst_pullback_fst_of_isLocalDiffeomorph_smul`), and this map is a `C^n` local
diffeomorphism. -/
theorem isLocalDiffeomorph_snd_pullback_fst_of_isLocalDiffeomorph_smul [LieGroup I n G]
    (hΦ : IsLocalDiffeomorph (I.prod J) I' n fun p : G × X ↦ p.1 • σ p.2)
    (hΨ : IsLocalDiffeomorph (I.prod J') I' n fun p : G × Y ↦ p.1 • τ p.2) :
    letI := (hΦ.isLocalHomeomorph.pullback_snd
      (contMDiff_of_contMDiff_smul_slice hΨ.contMDiff).continuous).chartedSpaceComap (H := K')
    IsLocalDiffeomorph J' J n (fun z : (fun p : G × X ↦ p.1 • σ p.2).Pullback τ ↦ z.fst.2) := by
  have hτ := contMDiff_of_contMDiff_smul_slice hΨ.contMDiff
  let := (hΦ.isLocalHomeomorph.pullback_snd hτ.continuous).chartedSpaceComap (H := K')
  have hsnd :=
    isLocalDiffeomorph_pullback_snd_of_isLocalDiffeomorph_smul (J' := J') hΦ hτ.continuous
  have hZ := hΨ.smul_slice_refine (τ := fun z ↦ τ (Pullback.snd z)) hsnd
    (contMDiff_const (c := (1 : G))) fun z ↦ one_smul G _
  exact isLocalDiffeomorph_of_smul_eq hΦ hZ
    (continuous_snd.comp (continuous_fst.comp continuous_subtypeVal))
    (contMDiff_fst_pullback_fst_of_isLocalDiffeomorph_smul hΦ hτ).continuous fun z ↦ z.property

end TauCeti
