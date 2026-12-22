/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.ContMDiff.Constructions
public import Mathlib.GroupTheory.GroupAction.Defs
import TauCeti.Topology.Algebra.GroupAction.SliceChart

/-!
# Smooth transitions of orbit-space slice charts

Let a group `G` act on a manifold `M`, and let `τ : S → M` be a slice whose slice map
`(g, s) ↦ g • τ s` is injective on `G × U` and a `C^n` local diffeomorphism at every point of
`G × U`, for an open set `U ⊆ S`. Then `s ↦ [τ s]` is a chart of the orbit space `M ⧸ G`
(`TauCeti.MulAction.isOpenEmbedding_quotientMk_slice`). This file shows that the slice coordinate
of the orbit of a point inherits its regularity: for every map `f` into `M` that is `C^n` at `z`,
with `f z` in an orbit through `τ (U)`, the point of `U` on the orbit of `f z'` is given near `z`
by a function `t` that is `C^n` at `z` (`TauCeti.exists_contMDiffAt_quotientMk_slice_eq_iff`). It
is the second component of the local inverse of the slice map applied to `f`.

Applied to the slice `σ` of a second such chart, with `f = σ`, this says that the transition maps
between these charts of `M ⧸ G` are `C^n`. For a free proper smooth action of a Lie group,
transverse slices through every point give such charts, and these smooth transitions are what
make the orbit space a smooth manifold (the quotient manifold theorem).

The underlying lifting step needs no injectivity: if the slice map is a `C^n` local diffeomorphism
at `(g, s)` and `f z = g • τ s`, then near `z` the map `f` lifts through the slice map to a group
element `γ z'` and a slice point `t z'`, both `C^n` at `z`, with `γ z' • τ (t z') = f z'`
(`TauCeti.exists_contMDiffAt_smul_slice_eq`). For a slice on which the slice map is injective
modulo a set `K` of group elements, such as a finite stabilizer acting on the slice, this gives
`C^n` transitions into its orbit-space chart, determined up to `K`
(`TauCeti.exists_contMDiffAt_smul_eq_slice_and_smul_eq_slice_iff`).

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer, 2013, proof of Theorem 21.10
  (the quotient manifold theorem).
* E. Meinrenken, *Group actions on manifolds*, lecture notes, University of Toronto, 2003, proof of
  Theorem 1.21.
-/

public section

open Function Set Filter Manifold Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [MulAction G M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners 𝕜 F K}
  {S : Type*} [TopologicalSpace S] [ChartedSpace K S]

/-- **Local smooth lifts through a slice map.** Let the slice map `(g, s) ↦ g • τ s` be a `C^n`
local diffeomorphism at `(g, s)`, and let `f : P → M` be `C^n` at `z` with `f z = g • τ s`. Then
near `z` the map `f` lifts through the slice map: there are `γ : P → G` and `t : P → S`, both `C^n`
at `z`, with `γ z = g`, `t z = s` and `γ z' • τ (t z') = f z'` for `z'` near `z`. They are the
components of the local inverse of the slice map composed with `f`. -/
theorem exists_contMDiffAt_smul_slice_eq {n : ℕ∞ω} {τ : S → M} {g : G} {s : S}
    (hl : IsLocalDiffeomorphAt (I.prod J) I' n (fun p : G × S ↦ p.1 • τ p.2) (g, s))
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
    {K' : Type*} [TopologicalSpace K'] {L : ModelWithCorners 𝕜 F' K'}
    {P : Type*} [TopologicalSpace P] [ChartedSpace K' P] {f : P → M} {z : P}
    (hf : ContMDiffAt L I' n f z) (hfz : g • τ s = f z) :
    ∃ (γ : P → G) (t : P → S), ContMDiffAt L I n γ z ∧ ContMDiffAt L J n t z ∧ γ z = g ∧
      t z = s ∧ ∀ᶠ z' in 𝓝 z, γ z' • τ (t z') = f z' := by
  have hgs : (fun p : G × S ↦ p.1 • τ p.2) (g, s) = f z := hfz
  have hq : ContMDiffAt L (I.prod J) n (hl.localInverse ∘ f) z :=
    hl.contMDiffAt_localInverse.comp_of_eq hf hgs.symm
  have hqz : (hl.localInverse ∘ f) z = (g, s) := by
    rw [comp_apply, ← hgs]
    exact hl.localInverse_left_inv hl.localInverse_mem_target
  refine ⟨fun z' ↦ (hl.localInverse (f z')).1, fun z' ↦ (hl.localInverse (f z')).2,
    contMDiffAt_fst.comp z hq, contMDiffAt_snd.comp z hq, congrArg Prod.fst hqz,
    congrArg Prod.snd hqz, ?_⟩
  filter_upwards [hf.continuousAt.preimage_mem_nhds
    (hl.localInverse_open_source.mem_nhds (hgs ▸ hl.localInverse_mem_source))] with z' hz'
  exact hl.localInverse_right_inv hz'

/-- **Transitions into a slice with finite isotropy.** Let `σ₂ : S → M` be a slice whose slice map
`(g, w) ↦ g • σ₂ w` is a `C^n` local diffeomorphism on `G × U₂`, for an open `U₂`, and on which an
element `g` carries `σ₂ v` to `σ₂ w`, for `v, w ∈ U₂`, exactly when `g` lies in a set `K₂`, such as
a finite stabilizer, and `A g v = w` for a given action `A` of `K₂` on slice parameters. Let
`τ : P → M` be `C^n` at `v₁`, and `g • τ v₁ = σ₂ v₂` with `v₂ ∈ U₂`. Then near `v₁` there are maps
`γ` to `G` and `φ` to `U₂`, `C^n` at `v₁`, with `γ v₁ = g`, `φ v₁ = v₂` and
`γ v • τ v = σ₂ (φ v)`; and `h • τ v = σ₂ w` with `w ∈ U₂` holds exactly when `h (γ v)⁻¹ ∈ K₂` and
`A (h (γ v)⁻¹) (φ v) = w`. So the transition from `τ` into the slice `σ₂` is `C^n`, and unique up
to `K₂`. -/
theorem exists_contMDiffAt_smul_eq_slice_and_smul_eq_slice_iff {n : ℕ∞ω} [LieGroup I n G]
    {σ₂ : S → M} {U₂ : Set S} (hU₂ : IsOpen U₂)
    (hloc : IsLocalDiffeomorphOn (I.prod J) I' n (fun p : G × S ↦ p.1 • σ₂ p.2) (univ ×ˢ U₂))
    {K₂ : Set G} {A : K₂ → S → S}
    (hiff : ∀ g : G, ∀ v ∈ U₂, ∀ w ∈ U₂, g • σ₂ v = σ₂ w ↔ ∃ hg : g ∈ K₂, A ⟨g, hg⟩ v = w)
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
    {K' : Type*} [TopologicalSpace K'] {L : ModelWithCorners 𝕜 F' K'}
    {P : Type*} [TopologicalSpace P] [ChartedSpace K' P] {τ : P → M} {v₁ : P}
    (hτ : ContMDiffAt L I' n τ v₁) {g : G} {v₂ : S} (hv₂ : v₂ ∈ U₂) (hg : g • τ v₁ = σ₂ v₂) :
    ∃ (γ : P → G) (φ : P → S), ContMDiffAt L I n γ v₁ ∧ ContMDiffAt L J n φ v₁ ∧ γ v₁ = g ∧
      φ v₁ = v₂ ∧ ∀ᶠ v in 𝓝 v₁, φ v ∈ U₂ ∧ γ v • τ v = σ₂ (φ v) ∧
        ∀ h : G, ∀ w ∈ U₂,
          h • τ v = σ₂ w ↔ ∃ hk : h * (γ v)⁻¹ ∈ K₂, A ⟨_, hk⟩ (φ v) = w := by
  -- Lift `τ` through the slice map near `(g⁻¹, v₂)`, which it sends to `τ v₁`.
  have hg' : g⁻¹ • σ₂ v₂ = τ v₁ := inv_smul_eq_iff.2 hg.symm
  obtain ⟨γ', φ, hγ', hφ, hγ'v₁, hφv₁, hγ'φ⟩ :=
    exists_contMDiffAt_smul_slice_eq (hloc ⟨(g⁻¹, v₂), mem_univ _, hv₂⟩) hτ hg'
  refine ⟨fun v ↦ (γ' v)⁻¹, φ, (contMDiff_inv I n).contMDiffAt.comp v₁ hγ', hφ, by
    simp [hγ'v₁], hφv₁, ?_⟩
  filter_upwards [hφ.continuousAt.preimage_mem_nhds (hU₂.mem_nhds (hφv₁ ▸ hv₂)), hγ'φ]
    with v hφU hrel
  have hrel' : (γ' v)⁻¹ • τ v = σ₂ (φ v) := inv_smul_eq_iff.2 hrel.symm
  refine ⟨hφU, hrel', fun h w hw ↦ ?_⟩
  -- `h • τ v = σ₂ w` says that `h (γ v)⁻¹` carries `σ₂ (φ v)` to `σ₂ w`.
  rw [← hiff _ _ hφU _ hw, ← hrel', smul_smul, inv_mul_cancel_right]

/-- **Smooth transitions of slice charts.** Let the slice map `(g, s) ↦ g • τ s` be injective on
`G × U` and a `C^n` local diffeomorphism at every point of `G × U`, for an open set `U`, so that
`s ↦ [τ s]` is a chart of the orbit space. Let `f : P → M` be `C^n` at `z`, with `f z` in the orbit
of `τ s` for some `s ∈ U`. Then the point of `U` on the orbit of `f z'` is given near `z` by a map
`t` that is `C^n` at `z`: we have `t z = s`, and for `z'` near `z` the points `s' ∈ U` with
`[τ s'] = [f z']` are exactly `t z'`. Applied to the slice of another chart, this is
the smoothness of the chart transitions of the orbit space. -/
theorem exists_contMDiffAt_quotientMk_slice_eq_iff {n : ℕ∞ω} {τ : S → M} {U : Set S} (hU : IsOpen U)
    (hinj : InjOn (fun p : G × S ↦ p.1 • τ p.2) (univ ×ˢ U))
    (hloc : IsLocalDiffeomorphOn (I.prod J) I' n (fun p : G × S ↦ p.1 • τ p.2) (univ ×ˢ U))
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
    {K' : Type*} [TopologicalSpace K'] {L : ModelWithCorners 𝕜 F' K'}
    {P : Type*} [TopologicalSpace P] [ChartedSpace K' P] {f : P → M} {z : P}
    (hf : ContMDiffAt L I' n f z) {s : S} (hs : s ∈ U)
    (hfs : Quotient.mk (MulAction.orbitRel G M) (τ s) = Quotient.mk _ (f z)) :
    ∃ t : P → S, ContMDiffAt L J n t z ∧ t z = s ∧ ∀ᶠ z' in 𝓝 z, t z' ∈ U ∧
      ∀ s' ∈ U, Quotient.mk (MulAction.orbitRel G M) (τ s') = Quotient.mk _ (f z') ↔ s' = t z' := by
  obtain ⟨g, hg⟩ :=
    MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 (Quotient.exact hfs.symm))
  -- Lift `f` through the slice map near `(g, s)`, which it sends to `f z`.
  obtain ⟨γ, t, -, ht, -, hts, hγt⟩ :=
    exists_contMDiffAt_smul_slice_eq (hloc ⟨(g, s), mem_univ _, hs⟩) hf hg
  refine ⟨t, ht, hts, ?_⟩
  filter_upwards [ht.continuousAt.preimage_mem_nhds (hU.mem_nhds (hts ▸ hs)), hγt]
    with z' hzU hrel
  have hqt : Quotient.mk (MulAction.orbitRel G M) (τ (t z')) = Quotient.mk _ (f z') :=
    Quotient.sound (MulAction.orbitRel_apply.2 (MulAction.mem_orbit_iff.2
      ⟨(γ z')⁻¹, inv_smul_eq_iff.2 hrel.symm⟩))
  -- `τ s'` and `τ (t z')` lie on one orbit, so injectivity on `G × U` identifies them.
  exact ⟨hzU, fun s' hs' ↦ ⟨fun h' ↦
    MulAction.injOn_quotientMk_slice hinj hs' hzU (h'.trans hqt.symm), fun h' ↦ h' ▸ hqt⟩⟩

end TauCeti
