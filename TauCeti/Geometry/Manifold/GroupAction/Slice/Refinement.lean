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

Any two families of slices have a common refinement: the fibre product `Z` of the slice map of `σ`
with `τ`, whose points are the `(g, x, y)` with `g • σ x = τ y`, carries the family
`(g, x, y) ↦ τ y`. It refines `τ` along the local diffeomorphism `(g, x, y) ↦ y` with labels `1`
(`TauCeti.isLocalDiffeomorph_pullback_snd_of_isLocalDiffeomorph_smul`), and `σ` along the local
diffeomorphism `(g, x, y) ↦ x` with the smooth labels `(g, x, y) ↦ g`
(`TauCeti.isLocalDiffeomorph_snd_pullback_fst_of_isLocalDiffeomorph_smul`,
`TauCeti.contMDiff_fst_pullback_fst_of_isLocalDiffeomorph_smul`). It meets every orbit that both
families meet (`TauCeti.exists_smul_pullback_eq`).

## Main results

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
  -- The sheared swap `(y, t) ↦ (t * (b y)⁻¹, y)`, after which the slice map of `τ` is the swapped
  -- slice map of `σ` after `φ × id`.
  let S : (Y × G) ≃ₘ^n⟮J'.prod I, I.prod J'⟯ (G × Y) :=
    { toFun := fun p ↦ (p.2 * (b p.1)⁻¹, p.1)
      invFun := fun p ↦ (p.2, p.1 * b p.2)
      left_inv := fun p ↦ by simp
      right_inv := fun p ↦ by simp
      contMDiff_toFun :=
        (contMDiff_snd.mul ((contMDiff_inv I n).comp (hb.comp contMDiff_fst))).prodMk contMDiff_fst
      contMDiff_invFun := contMDiff_snd.prodMk (contMDiff_fst.mul (hb.comp contMDiff_snd)) }
  have hSp (p : Y × G) : S p = (p.2 * (b p.1)⁻¹, p.1) := rfl
  have hcomp : ((fun p : G × X ↦ p.1 • σ p.2) ∘ Prod.swap) ∘ Prod.map φ (id : G → G) =
      (fun p : G × Y ↦ p.1 • τ p.2) ∘ S := by
    funext p
    simp [hSp, mul_smul, ← h]
  have hswap := (Diffeomorph.prodComm J I X G n).isLocalDiffeomorph
  rw [Diffeomorph.coe_prodComm] at hswap
  have hid : IsLocalDiffeomorph (J'.prod I) (J.prod I) n (Prod.map φ (id : G → G)) := fun p ↦
    .of_comp_left (by rw [hcomp]; exact (S.isLocalDiffeomorph p).comp (hg := hΨ (S p)))
      ((hswap _).comp (hg := hΦ _)) (hφ.prodMap continuous_id).continuousAt
  exact fun y ↦ (hid (y, 1)).fst_of_prodMap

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
