/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Stable.Broken.Face.Interior
import TauCeti.Geometry.Manifold.Morse.Stable.Broken.Collar
import TauCeti.Topology.OpenPartialHomeomorph.TwoArcs

/-!
# The corners of the boundary in index difference three

Let `f` be a Morse function on a compact boundaryless manifold `M`, `X` a pseudo-gradient adapted
to `f` satisfying the Morse–Smale condition, and record broken trajectories on countably many
levels `c i` that avoid the critical values and are dense between any two of them. For critical
points with `ind x = ind y + 3`, the compactified trajectory space `L(x, y)`
(`TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectorySpace`) is two-dimensional, and its
boundary `∂L(x, y)` (`TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectorySpaceBoundary`) is a
one-dimensional manifold away from finitely many corners, the trajectories broken twice
(`IsMorseSmale.nonempty_chartedSpace_morseBrokenTrajectorySpaceFaceInterior`,
`IsMorseSmale.finite_compl_morseBrokenTrajectorySpaceFaceInterior`). This file shows that the
corners are interior points of this one-dimensional manifold, so that the whole boundary is a
topological manifold of dimension `ind x - ind y - 2`, in every index difference up to three
(`IsMorseSmale.nonempty_chartedSpace_morseBrokenTrajectorySpaceBoundary`).

A corner `w` breaks first at a critical point `z₁` with `ind z₁ = ind x - 1`, and its second
component breaks at `z₂` with `ind z₂ = ind y + 1`:
`w = a ⋆ (r ⋆ b) = (a ⋆ r) ⋆ b` for rigid trajectories `a`, `r` and `b`. So `w` lies on two faces:
the face `L(x, z₁) × L(z₁, y)` of `z₁`, as the pair of the rigid `a` and the endpoint `r ⋆ b` of the
one-dimensional `L(z₁, y)`, and the face `L(x, z₂) × L(z₂, y)` of `z₂`, as the pair of the endpoint
`a ⋆ r` of `L(x, z₂)` and the rigid `b`. Since the first break of a broken trajectory is unique
(`TauCeti.IsAdaptedPseudoGradient.eq_of_morseBrokenTrajectorySpaceComp_eq`), no other face contains
`w`. The collars of the boundaries of the index-two spaces `L(z₁, y)` and `L(x, z₂)`
(`IsMorseSmale.isCollared_morseBrokenTrajectorySpaceBoundary`) give an arc in each of these two
faces, starting at `w`:

* `s ↦ a ⋆ κ₁(r ⋆ b, s)`, along which the second factor leaves the boundary of `L(z₁, y)`;
* `s ↦ κ₂(a ⋆ r, s) ⋆ b`, along which the first factor leaves the boundary of `L(x, z₂)`.

Away from `w` the two arcs consist of trajectories broken exactly once, at `z₁` and at `z₂`
respectively, so they meet only at `w`, and their pieces of depth in `(0, 1/2)` are open in the
boundary, as images of open sets under concatenation of unbroken trajectories
(`IsMorseSmale.isOpenEmbedding_morseBrokenTrajectorySpaceComp_compl_prod_compl`). Together they
contain a neighbourhood of `w` in `∂L(x, y)`: outside a closed set avoiding `w`, made of the faces
of the other critical points and of the parts of the two faces away from `(a, r ⋆ b)` and from
`(a ⋆ r, b)`, every boundary point lies on one of the arcs. So running along the second arc
backwards and then along the first is a chart of `∂L(x, y)` at `w`
(`TauCeti.exists_openPartialHomeomorph_real_mem_source_of_arcs`).

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`:

* `nonempty_chartedSpace_morseBrokenTrajectorySpaceBoundary`: in index difference at most three,
  the boundary of a compactified trajectory space is a topological manifold of dimension
  `ind x - ind y - 2`.

## References

* J.-F. Barraud, O. Cornea, *Lagrangian intersections and the Serre spectral sequence*, Ann. of
  Math. (2) 166 (2007), 657–722, Appendix A.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 5 (Theorem 5.2.1, the
  compactified trajectory spaces are manifolds with corners).
* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §2 (the strata of the compactified spaces of flow lines).
-/

public section

open Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*}

namespace IsAdaptedPseudoGradient

namespace IsMorseSmale

variable {hX : IsAdaptedPseudoGradient f X} (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
  {c : ι → ℝ} (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))

/-! ### The two faces through a corner -/

include h hf hc in
/-- In index difference three, a trajectory broken more than once breaks twice: it is `a ⋆ (r ⋆ b)`
for rigid trajectories `a`, `r` and `b` through critical points `z₁` and `z₂` of the intermediate
indices. -/
private theorem exists_eq_of_notMem_morseBrokenTrajectorySpaceFaceInterior
    {x y : criticalPoints 𝓘(ℝ, E) f}
    (hxy : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 3)
    {w : hX.morseBrokenTrajectorySpaceBoundary c x y}
    (hw : w ∉ hX.morseBrokenTrajectorySpaceFaceInterior hc x y) :
    ∃ (z₁ z₂ : criticalPoints 𝓘(ℝ, E) f) (a : hX.morseBrokenTrajectorySpace c x z₁)
      (r : hX.morseBrokenTrajectorySpace c z₁ z₂) (b : hX.morseBrokenTrajectorySpace c z₂ y),
      manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f z₁ + 1 ∧
      manifoldMorseIndex 𝓘(ℝ, E) f z₁ = manifoldMorseIndex 𝓘(ℝ, E) f z₂ + 1 ∧
      manifoldMorseIndex 𝓘(ℝ, E) f z₂ = manifoldMorseIndex 𝓘(ℝ, E) f y + 1 ∧
      a ∉ hX.morseBrokenTrajectorySpaceBoundary c x z₁ ∧
      r ∉ hX.morseBrokenTrajectorySpaceBoundary c z₁ z₂ ∧
      b ∉ hX.morseBrokenTrajectorySpaceBoundary c z₂ y ∧
      hX.morseBrokenTrajectorySpaceComp hc x z₁ y
        (a, hX.morseBrokenTrajectorySpaceComp hc z₁ z₂ y (r, b)) = w := by
  have hcrit (z : criticalPoints 𝓘(ℝ, E) f) : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f z = 0 :=
    mem_criticalPoints_iff_mfderiv_eq_zero.1 z.property
  obtain ⟨z₁, a, u, ha, hau⟩ :=
    hX.exists_morseBrokenTrajectorySpaceComp_eq_of_mem_morseBrokenTrajectorySpaceBoundary hc
      w.property
  -- The second factor is broken, since `w` is not broken exactly once.
  have hu : u ∈ hX.morseBrokenTrajectorySpaceBoundary c z₁ y := by
    by_contra hu
    rw [mem_morseBrokenTrajectorySpaceFaceInterior] at hw
    exact hw ⟨z₁, a, u, ha, hu, hau⟩
  have hxz₁ := h.manifoldMorseIndex_lt_of_mem_morseBrokenTrajectorySpace hf a.property
  -- A nonempty boundary needs an index drop of at least two.
  have hz₁y : manifoldMorseIndex 𝓘(ℝ, E) f y + 1 < manifoldMorseIndex 𝓘(ℝ, E) f z₁ := by
    by_contra hle
    rw [h.morseBrokenTrajectorySpaceBoundary_eq_empty hf (hcrit z₁) (hcrit y) (by omega)] at hu
    exact hu
  obtain ⟨z₂, r, b, h₁, h₂, hr, hb, hrb⟩ :=
    h.exists_morseBrokenTrajectorySpaceComp_eq_of_le_add_two hc hf (by omega) hu
  exact ⟨z₁, z₂, a, r, b, by omega, h₁, h₂, ha, hr, hb, by rw [hrb, hau]⟩

include h hf hc hdense in
/-- A corner `a ⋆ (r ⋆ b)` of index difference three lies on the faces of `z₁` and `z₂` only. -/
private theorem eq_or_eq_of_morseBrokenTrajectorySpaceComp_eq
    {x z₁ z₂ y z : criticalPoints 𝓘(ℝ, E) f}
    (hz₁z₂ : manifoldMorseIndex 𝓘(ℝ, E) f z₁ = manifoldMorseIndex 𝓘(ℝ, E) f z₂ + 1)
    (hz₂y : manifoldMorseIndex 𝓘(ℝ, E) f z₂ = manifoldMorseIndex 𝓘(ℝ, E) f y + 1)
    {a : hX.morseBrokenTrajectorySpace c x z₁} {r : hX.morseBrokenTrajectorySpace c z₁ z₂}
    {b : hX.morseBrokenTrajectorySpace c z₂ y}
    (ha : a ∉ hX.morseBrokenTrajectorySpaceBoundary c x z₁)
    (hr : r ∉ hX.morseBrokenTrajectorySpaceBoundary c z₁ z₂)
    {p : hX.morseBrokenTrajectorySpace c x z × hX.morseBrokenTrajectorySpace c z y}
    (hp : hX.morseBrokenTrajectorySpaceComp hc x z y p =
      hX.morseBrokenTrajectorySpaceComp hc x z₁ y
        (a, hX.morseBrokenTrajectorySpaceComp hc z₁ z₂ y (r, b))) :
    z = z₁ ∨ z = z₂ := by
  obtain ⟨a', u'⟩ := p
  by_cases ha' : a' ∈ hX.morseBrokenTrajectorySpaceBoundary c x z
  · -- If `a'` is broken, it breaks first at `z₁`, and the rest `r' ⋆ u'` of `p` breaks first at
    -- `z`; this is the break `z₂` of `r ⋆ b`.
    right
    obtain ⟨z', a'', r', ha'', rfl⟩ :=
      hX.exists_morseBrokenTrajectorySpaceComp_eq_of_mem_morseBrokenTrajectorySpaceBoundary hc ha'
    rw [hX.morseBrokenTrajectorySpaceComp_assoc hc] at hp
    obtain rfl := (hX.eq_of_morseBrokenTrajectorySpaceComp_eq hc hdense ha'' ha hp).symm
    have hru := (Prod.mk.inj ((hX.injective_morseBrokenTrajectorySpaceComp hc _ _ _) hp)).2
    -- The trajectory `r'` from `z₁` to `z` is rigid, so unbroken.
    have hz₁z := h.manifoldMorseIndex_lt_of_mem_morseBrokenTrajectorySpace hf r'.property
    have hzy := h.manifoldMorseIndex_lt_of_mem_morseBrokenTrajectorySpace hf u'.property
    have hr' : r' ∉ hX.morseBrokenTrajectorySpaceBoundary c z₁ z := by
      rw [h.morseBrokenTrajectorySpaceBoundary_eq_empty hf
        (mem_criticalPoints_iff_mfderiv_eq_zero.1 z₁.property)
        (mem_criticalPoints_iff_mfderiv_eq_zero.1 z.property) (by omega)]
      exact notMem_empty _
    exact hX.eq_of_morseBrokenTrajectorySpaceComp_eq hc hdense hr' hr hru
  · exact Or.inl (hX.eq_of_morseBrokenTrajectorySpaceComp_eq hc hdense ha' ha hp)

/-! ### The arcs at a corner -/

/-- The depth `projIcc 0 (1/2) t` in the collar parameter `[0, 1)`, which is `t` on `[0, 1/2]`. -/
private noncomputable def collarDepth (t : ℝ) : Ico (0 : ℝ) 1 :=
  ⟨projIcc 0 (1 / 2) (by norm_num) t, (projIcc 0 (1 / 2) _ t).property.1,
    (projIcc 0 (1 / 2) _ t).property.2.trans_lt (by norm_num)⟩

private theorem continuous_collarDepth : Continuous collarDepth :=
  (continuous_subtypeVal.comp continuous_projIcc).subtype_mk _

private theorem coe_collarDepth {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 2)) :
    (collarDepth t : ℝ) = t := by
  simp only [collarDepth, projIcc_of_mem _ ht]

private theorem collarDepth_zero : collarDepth 0 = ⟨0, by norm_num, by norm_num⟩ :=
  Subtype.ext (coe_collarDepth ⟨le_rfl, by norm_num⟩)

include h hf hc hdense in
/-- **The arc of a corner in the face of its first break.** Let `ind x = ind z + 1` and
`ind z = ind y + 2`, `a` a rigid trajectory from `x` to `z` and `u` a boundary point of the
one-dimensional `L(z, y)`. Moving the second factor of `a ⋆ u` into `L(z, y)` along the collar of
its boundary is an arc `α` in `∂L(x, y)`, injective on `[0, 1/2]`, made of trajectories broken
exactly once at positive depth, with open image of `(0, 1/2)`, and containing all the points
`a ⋆ u'` with `u'` in some neighbourhood of `u`. -/
private theorem exists_arc_left [Countable ι] {x z y : criticalPoints 𝓘(ℝ, E) f}
    (hxz : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f z + 1)
    (hzy : manifoldMorseIndex 𝓘(ℝ, E) f z = manifoldMorseIndex 𝓘(ℝ, E) f y + 2)
    {a : hX.morseBrokenTrajectorySpace c x z}
    (ha : a ∉ hX.morseBrokenTrajectorySpaceBoundary c x z) {u : hX.morseBrokenTrajectorySpace c z y}
    (hu : u ∈ hX.morseBrokenTrajectorySpaceBoundary c z y) :
    ∃ α : ℝ → hX.morseBrokenTrajectorySpaceBoundary c x y, Continuous α ∧
      (α 0 : hX.morseBrokenTrajectorySpace c x y) =
        hX.morseBrokenTrajectorySpaceComp hc x z y (a, u) ∧
      InjOn α (Icc 0 (1 / 2)) ∧
      (∀ s ∈ Ioc (0 : ℝ) (1 / 2), (α s : hX.morseBrokenTrajectorySpace c x y) ∈
        hX.morseBrokenTrajectorySpaceComp hc x z y ''
          ((hX.morseBrokenTrajectorySpaceBoundary c x z)ᶜ ×ˢ
            (hX.morseBrokenTrajectorySpaceBoundary c z y)ᶜ)) ∧
      IsOpen (α '' Ioo 0 (1 / 2)) ∧
      ∃ O : Set (hX.morseBrokenTrajectorySpace c z y), IsOpen O ∧ u ∈ O ∧
        ∀ p : hX.morseBrokenTrajectorySpaceBoundary c x y,
          (p : hX.morseBrokenTrajectorySpace c x y) ∈
            hX.morseBrokenTrajectorySpaceComp hc x z y '' ({a} ×ˢ O) → p ∈ α '' Ico 0 (1 / 2) := by
  obtain ⟨κ, hκ⟩ := isCollared_iff.1 <|
    h.isCollared_morseBrokenTrajectorySpaceBoundary hf hc (hdense z y) hzy
  have := h.discreteTopology_morseBrokenTrajectorySpaceBoundary hc hf hdense hzy.le
  have : Finite (hX.morseBrokenTrajectorySpace c x z) := (h.finite_morseBrokenTrajectorySpace hf
    (mem_criticalPoints_iff_mfderiv_eq_zero.1 x.property)
    (mem_criticalPoints_iff_mfderiv_eq_zero.1 z.property) hxz).to_subtype
  -- Points of positive depth in the collar lie off the boundary.
  have hκB {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) (1 / 2)) :
      κ (⟨u, hu⟩, collarDepth t) ∉ hX.morseBrokenTrajectorySpaceBoundary c z y := fun hB ↦
    ht.1.ne' ((coe_collarDepth (Ioc_subset_Icc_self ht)).symm.trans
      (hκ.apply_mem_range_iff.1 ⟨⟨_, hB⟩, rfl⟩))
  have hT : IsOpen {s : Ico (0 : ℝ) 1 | (s : ℝ) ∈ Ioo 0 (1 / 2)} :=
    isOpen_Ioo.preimage continuous_subtypeVal
  refine ⟨fun t ↦ ⟨hX.morseBrokenTrajectorySpaceComp hc x z y (a, κ (⟨u, hu⟩, collarDepth t)),
      hX.morseBrokenTrajectorySpaceComp_mem_morseBrokenTrajectorySpaceBoundary hc hdense _ _ _ _⟩,
    ((map_continuous _).comp (continuous_const.prodMk (hκ.isOpenEmbedding.continuous.comp
      (continuous_const.prodMk continuous_collarDepth)))).subtype_mk _,
    by simp only [collarDepth_zero, hκ.apply_zero], fun s hs t ht hst ↦ ?_,
    fun s hs ↦ ⟨_, ⟨ha, hκB hs⟩, rfl⟩, ?_,
    κ '' ({⟨u, hu⟩} ×ˢ {s : Ico (0 : ℝ) 1 | (s : ℝ) < 1 / 2}), hκ.isOpenEmbedding.isOpenMap _
      ((isOpen_discrete _).prod (isOpen_lt continuous_subtypeVal continuous_const)),
    ⟨(⟨u, hu⟩, ⟨0, by norm_num⟩), ⟨rfl, by norm_num⟩, hκ.apply_zero _⟩, ?_⟩
  · -- Injectivity: concatenation and the collar are injective.
    have h₁ := (Prod.mk.inj ((hX.injective_morseBrokenTrajectorySpaceComp hc _ _ _)
      (congrArg Subtype.val hst))).2
    have h₂ := congrArg Subtype.val (Prod.mk.inj (hκ.isOpenEmbedding.injective h₁)).2
    rwa [coe_collarDepth hs, coe_collarDepth ht] at h₂
  · -- The open piece: the image of the isolated `a` and an open piece of the collar under the
    -- open embedding of the pairs of unbroken trajectories.
    convert (h.isOpenEmbedding_morseBrokenTrajectorySpaceComp_compl_prod_compl hc hf hdense
      x z y).isOpenMap _ ((isOpen_discrete {(⟨a, ha⟩ : ↥(hX.morseBrokenTrajectorySpaceBoundary
        c x z)ᶜ)}).prod ((hκ.isOpenEmbedding.isOpenMap _
          ((isOpen_discrete {⟨u, hu⟩}).prod hT)).preimage continuous_subtypeVal)) using 1
    ext q
    refine ⟨?_, ?_⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨(⟨a, ha⟩, ⟨_, hκB (Ioo_subset_Ioc_self ht)⟩), ⟨rfl, ⟨(⟨u, hu⟩, collarDepth t), ⟨rfl, by
        rw [mem_ofPred_eq, coe_collarDepth (Ioo_subset_Icc_self ht)]; exact ht⟩, rfl⟩⟩, rfl⟩
    · rintro ⟨⟨a', q'⟩, ⟨ha', ⟨⟨u', s⟩, ⟨hu', hs⟩, hq'⟩⟩, rfl⟩
      rw [mem_singleton_iff] at ha' hu'
      subst ha' hu'
      have hs' : collarDepth s = s :=
        Subtype.ext (coe_collarDepth (Ioo_subset_Icc_self hs))
      exact ⟨s, hs, Subtype.ext (by simp only [hs', hq'])⟩
  · -- The neighbourhood: the collar of depth less than `1/2` above `u`.
    rintro p ⟨⟨a', u'⟩, ⟨ha', ⟨u'', s⟩, ⟨hu'', hs⟩, hq⟩, hp⟩
    rw [mem_singleton_iff] at ha' hu''
    subst ha' hu''
    have hs' : collarDepth s = s := Subtype.ext (coe_collarDepth ⟨s.property.1, hs.le⟩)
    exact ⟨s, ⟨s.property.1, hs⟩, Subtype.ext (by simp only [hs', hq, hp])⟩

include h hf hc hdense in
/-- **The arc of a corner in the face of its last break**, the mirror image of `exists_arc_left`:
for `ind x = ind z + 2` and `ind z = ind y + 1`, a boundary point `v` of the one-dimensional
`L(x, z)` and a rigid trajectory `b` from `z` to `y`, moving the first factor of `v ⋆ b` into
`L(x, z)` along the collar of its boundary. -/
private theorem exists_arc_right [Countable ι] {x z y : criticalPoints 𝓘(ℝ, E) f}
    (hxz : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f z + 2)
    (hzy : manifoldMorseIndex 𝓘(ℝ, E) f z = manifoldMorseIndex 𝓘(ℝ, E) f y + 1)
    {v : hX.morseBrokenTrajectorySpace c x z}
    (hv : v ∈ hX.morseBrokenTrajectorySpaceBoundary c x z) {b : hX.morseBrokenTrajectorySpace c z y}
    (hb : b ∉ hX.morseBrokenTrajectorySpaceBoundary c z y) :
    ∃ β : ℝ → hX.morseBrokenTrajectorySpaceBoundary c x y, Continuous β ∧
      (β 0 : hX.morseBrokenTrajectorySpace c x y) =
        hX.morseBrokenTrajectorySpaceComp hc x z y (v, b) ∧
      InjOn β (Icc 0 (1 / 2)) ∧
      (∀ s ∈ Ioc (0 : ℝ) (1 / 2), (β s : hX.morseBrokenTrajectorySpace c x y) ∈
        hX.morseBrokenTrajectorySpaceComp hc x z y ''
          ((hX.morseBrokenTrajectorySpaceBoundary c x z)ᶜ ×ˢ
            (hX.morseBrokenTrajectorySpaceBoundary c z y)ᶜ)) ∧
      IsOpen (β '' Ioo 0 (1 / 2)) ∧
      ∃ O : Set (hX.morseBrokenTrajectorySpace c x z), IsOpen O ∧ v ∈ O ∧
        ∀ p : hX.morseBrokenTrajectorySpaceBoundary c x y,
          (p : hX.morseBrokenTrajectorySpace c x y) ∈
            hX.morseBrokenTrajectorySpaceComp hc x z y '' (O ×ˢ {b}) → p ∈ β '' Ico 0 (1 / 2) := by
  obtain ⟨κ, hκ⟩ := isCollared_iff.1 <|
    h.isCollared_morseBrokenTrajectorySpaceBoundary hf hc (hdense x z) hxz
  have := h.discreteTopology_morseBrokenTrajectorySpaceBoundary hc hf hdense hxz.le
  have : Finite (hX.morseBrokenTrajectorySpace c z y) := (h.finite_morseBrokenTrajectorySpace hf
    (mem_criticalPoints_iff_mfderiv_eq_zero.1 z.property)
    (mem_criticalPoints_iff_mfderiv_eq_zero.1 y.property) hzy).to_subtype
  -- Points of positive depth in the collar lie off the boundary.
  have hκB {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) (1 / 2)) :
      κ (⟨v, hv⟩, collarDepth t) ∉ hX.morseBrokenTrajectorySpaceBoundary c x z := fun hB ↦
    ht.1.ne' ((coe_collarDepth (Ioc_subset_Icc_self ht)).symm.trans
      (hκ.apply_mem_range_iff.1 ⟨⟨_, hB⟩, rfl⟩))
  have hT : IsOpen {s : Ico (0 : ℝ) 1 | (s : ℝ) ∈ Ioo 0 (1 / 2)} :=
    isOpen_Ioo.preimage continuous_subtypeVal
  refine ⟨fun t ↦ ⟨hX.morseBrokenTrajectorySpaceComp hc x z y (κ (⟨v, hv⟩, collarDepth t), b),
      hX.morseBrokenTrajectorySpaceComp_mem_morseBrokenTrajectorySpaceBoundary hc hdense _ _ _ _⟩,
    ((map_continuous _).comp ((hκ.isOpenEmbedding.continuous.comp
      (continuous_const.prodMk continuous_collarDepth)).prodMk continuous_const)).subtype_mk _,
    by simp only [collarDepth_zero, hκ.apply_zero], fun s hs t ht hst ↦ ?_,
    fun s hs ↦ ⟨_, ⟨hκB hs, hb⟩, rfl⟩, ?_,
    κ '' ({⟨v, hv⟩} ×ˢ {s : Ico (0 : ℝ) 1 | (s : ℝ) < 1 / 2}), hκ.isOpenEmbedding.isOpenMap _
      ((isOpen_discrete _).prod (isOpen_lt continuous_subtypeVal continuous_const)),
    ⟨(⟨v, hv⟩, ⟨0, by norm_num⟩), ⟨rfl, by norm_num⟩, hκ.apply_zero _⟩, ?_⟩
  · -- Injectivity: concatenation and the collar are injective.
    have h₁ := (Prod.mk.inj ((hX.injective_morseBrokenTrajectorySpaceComp hc _ _ _)
      (congrArg Subtype.val hst))).1
    have h₂ := congrArg Subtype.val (Prod.mk.inj (hκ.isOpenEmbedding.injective h₁)).2
    rwa [coe_collarDepth hs, coe_collarDepth ht] at h₂
  · -- The open piece: the image of an open piece of the collar and the isolated `b` under the
    -- open embedding of the pairs of unbroken trajectories.
    convert (h.isOpenEmbedding_morseBrokenTrajectorySpaceComp_compl_prod_compl hc hf hdense
      x z y).isOpenMap _ (((hκ.isOpenEmbedding.isOpenMap _ ((isOpen_discrete {⟨v, hv⟩}).prod
        hT)).preimage continuous_subtypeVal).prod (isOpen_discrete {(⟨b, hb⟩ :
          ↥(hX.morseBrokenTrajectorySpaceBoundary c z y)ᶜ)})) using 1
    ext q
    refine ⟨?_, ?_⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨(⟨_, hκB (Ioo_subset_Ioc_self ht)⟩, ⟨b, hb⟩), ⟨⟨(⟨v, hv⟩, collarDepth t), ⟨rfl, by
        rw [mem_ofPred_eq, coe_collarDepth (Ioo_subset_Icc_self ht)]; exact ht⟩, rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨⟨q', b'⟩, ⟨⟨⟨v', s⟩, ⟨hv', hs⟩, hq'⟩, hb'⟩, rfl⟩
      rw [mem_singleton_iff] at hb' hv'
      subst hb' hv'
      have hs' : collarDepth s = s :=
        Subtype.ext (coe_collarDepth (Ioo_subset_Icc_self hs))
      exact ⟨s, hs, Subtype.ext (by simp only [hs', hq'])⟩
  · -- The neighbourhood: the collar of depth less than `1/2` above `v`.
    rintro p ⟨⟨v', b'⟩, ⟨⟨⟨v'', s⟩, ⟨hv'', hs⟩, hq⟩, hb'⟩, hp⟩
    rw [mem_singleton_iff] at hb' hv''
    subst hb' hv''
    have hs' : collarDepth s = s := Subtype.ext (coe_collarDepth ⟨s.property.1, hs.le⟩)
    exact ⟨s, ⟨s.property.1, hs⟩, Subtype.ext (by simp only [hs', hq, hp])⟩

include h hf hc hdense in
/-- **Near a corner the boundary lies in the two faces through it.** For a corner
`w = a ⋆ (r ⋆ b)` of index difference three and neighbourhoods `O₁` of `r ⋆ b` in `L(z₁, y)` and
`O₂` of `a ⋆ r` in `L(x, z₂)`, the boundary points `a ⋆ u'` with `u' ∈ O₁` and `v' ⋆ b` with
`v' ∈ O₂` form a neighbourhood of `w` in `∂L(x, y)`: the other faces and the parts of these two
faces away from `(a, r ⋆ b)` and `(a ⋆ r, b)` form a closed set missing `w`. -/
private theorem mem_nhds_of_corner [Countable ι] {x z₁ z₂ y : criticalPoints 𝓘(ℝ, E) f}
    (hxz₁ : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f z₁ + 1)
    (hz₁z₂ : manifoldMorseIndex 𝓘(ℝ, E) f z₁ = manifoldMorseIndex 𝓘(ℝ, E) f z₂ + 1)
    (hz₂y : manifoldMorseIndex 𝓘(ℝ, E) f z₂ = manifoldMorseIndex 𝓘(ℝ, E) f y + 1)
    {a : hX.morseBrokenTrajectorySpace c x z₁} {r : hX.morseBrokenTrajectorySpace c z₁ z₂}
    {b : hX.morseBrokenTrajectorySpace c z₂ y}
    (ha : a ∉ hX.morseBrokenTrajectorySpaceBoundary c x z₁)
    (hr : r ∉ hX.morseBrokenTrajectorySpaceBoundary c z₁ z₂)
    {O₁ : Set (hX.morseBrokenTrajectorySpace c z₁ y)} (hO₁ : IsOpen O₁)
    (hu : hX.morseBrokenTrajectorySpaceComp hc z₁ z₂ y (r, b) ∈ O₁)
    {O₂ : Set (hX.morseBrokenTrajectorySpace c x z₂)} (hO₂ : IsOpen O₂)
    (hv : hX.morseBrokenTrajectorySpaceComp hc x z₁ z₂ (a, r) ∈ O₂)
    {w : hX.morseBrokenTrajectorySpaceBoundary c x y}
    (hw : hX.morseBrokenTrajectorySpaceComp hc x z₁ y
      (a, hX.morseBrokenTrajectorySpaceComp hc z₁ z₂ y (r, b)) = w) :
    {p : hX.morseBrokenTrajectorySpaceBoundary c x y | (p : hX.morseBrokenTrajectorySpace c x y) ∈
      hX.morseBrokenTrajectorySpaceComp hc x z₁ y '' ({a} ×ˢ O₁) ∪
        hX.morseBrokenTrajectorySpaceComp hc x z₂ y '' (O₂ ×ˢ {b})} ∈ 𝓝 w := by
  have := hf.finite_criticalPoints.to_subtype
  have := h.compactSpace_morseBrokenTrajectorySpace hf hc z₁ y
  have := h.compactSpace_morseBrokenTrajectorySpace hf hc x z₂
  have : Finite (hX.morseBrokenTrajectorySpace c x z₁) := (h.finite_morseBrokenTrajectorySpace hf
    (mem_criticalPoints_iff_mfderiv_eq_zero.1 x.property)
    (mem_criticalPoints_iff_mfderiv_eq_zero.1 z₁.property) hxz₁).to_subtype
  have : Finite (hX.morseBrokenTrajectorySpace c z₂ y) := (h.finite_morseBrokenTrajectorySpace hf
    (mem_criticalPoints_iff_mfderiv_eq_zero.1 z₂.property)
    (mem_criticalPoints_iff_mfderiv_eq_zero.1 y.property) hz₂y).to_subtype
  -- The closed set of the boundary points away from the corner.
  set K : Set (hX.morseBrokenTrajectorySpace c x y) :=
    (⋃ z ∈ ({z₁, z₂}ᶜ : Set (criticalPoints 𝓘(ℝ, E) f)),
      range (hX.morseBrokenTrajectorySpaceComp hc x z y)) ∪
    hX.morseBrokenTrajectorySpaceComp hc x z₁ y '' ({a} ×ˢ O₁)ᶜ ∪
    hX.morseBrokenTrajectorySpaceComp hc x z₂ y '' (O₂ ×ˢ {b})ᶜ
  have hK : IsClosed K :=
    (((Set.toFinite _).isClosed_biUnion fun z _ ↦
      h.isClosed_range_morseBrokenTrajectorySpaceComp hc hf x z y).union
      (((isOpen_discrete {a}).prod hO₁).isClosed_compl.isCompact.image
        (map_continuous _)).isClosed).union
      ((hO₂.prod (isOpen_discrete {b})).isClosed_compl.isCompact.image
        (map_continuous _)).isClosed
  -- The corner lies on the faces of `z₁` and `z₂` only, and there at `(a, r ⋆ b)` and `(a ⋆ r, b)`.
  have hwK : (w : hX.morseBrokenTrajectorySpace c x y) ∉ K := by
    rintro ((hK₀ | ⟨q, hq, hqw⟩) | ⟨q, hq, hqw⟩)
    · obtain ⟨z, hz, q, hq⟩ := mem_iUnion₂.1 hK₀
      rw [← hw] at hq
      rcases eq_or_eq_of_morseBrokenTrajectorySpaceComp_eq h hf hc hdense hz₁z₂ hz₂y ha hr hq
        with rfl | rfl <;> simp at hz
    · rw [← hw] at hqw
      obtain rfl := hX.injective_morseBrokenTrajectorySpaceComp hc _ _ _ hqw
      exact hq ⟨rfl, hu⟩
    · rw [← hw, ← hX.morseBrokenTrajectorySpaceComp_assoc hc] at hqw
      obtain rfl := hX.injective_morseBrokenTrajectorySpaceComp hc _ _ _ hqw
      exact hq ⟨hv, rfl⟩
  refine Filter.mem_of_superset ((hK.isOpen_compl.preimage continuous_subtypeVal).mem_nhds hwK) ?_
  -- Off `K`, a boundary point lies on the face of `z₁` in `{a} × O₁` or on that of `z₂` in
  -- `O₂ × {b}`.
  intro p hp
  obtain ⟨z, q, hq⟩ :=
    mem_iUnion.1 (hX.morseBrokenTrajectorySpaceBoundary_subset_iUnion_range hc x y p.property)
  by_cases hz : z ∈ ({z₁, z₂} : Set (criticalPoints 𝓘(ℝ, E) f))
  · rcases hz with hz | hz
    · subst z
      by_contra hqO
      exact hp (Or.inl (Or.inr ⟨q, fun hq' ↦ hqO (Or.inl ⟨q, hq', hq⟩), hq⟩))
    · rw [mem_singleton_iff] at hz
      subst z
      by_contra hqO
      exact hp (Or.inr ⟨q, fun hq' ↦ hqO (Or.inr ⟨q, hq', hq⟩), hq⟩)
  · refine absurd (Or.inl (Or.inl ?_)) hp
    exact mem_iUnion₂.2 ⟨z, hz, q, hq⟩

/-! ### The chart at a corner -/

include h hf hc hdense in
/-- **The boundary is a one-dimensional manifold at a corner.** In index difference three, a
boundary point of `L(x, y)` broken more than once lies in the source of an open partial
homeomorphism from `∂L(x, y)` to `ℝ`: the arcs of the two faces through it form a chart. -/
private theorem exists_openPartialHomeomorph_real_mem_source [Countable ι]
    {x y : criticalPoints 𝓘(ℝ, E) f}
    (hxy : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 3)
    {w : hX.morseBrokenTrajectorySpaceBoundary c x y}
    (hw : w ∉ hX.morseBrokenTrajectorySpaceFaceInterior hc x y) :
    ∃ e : OpenPartialHomeomorph (hX.morseBrokenTrajectorySpaceBoundary c x y) ℝ, w ∈ e.source := by
  obtain ⟨z₁, z₂, a, r, b, hxz₁, hz₁z₂, hz₂y, ha, hr, hb, hw'⟩ :=
    h.exists_eq_of_notMem_morseBrokenTrajectorySpaceFaceInterior hf hc hxy hw
  have hz₁₂ : z₁ ≠ z₂ := fun he ↦ by rw [he] at hz₁z₂; omega
  obtain ⟨α, hαc, hα0, hαi, hα₁, hαo, O₁, hO₁, hu, hαO⟩ := exists_arc_left h hf hc hdense hxz₁
    (by omega) ha (hX.morseBrokenTrajectorySpaceComp_mem_morseBrokenTrajectorySpaceBoundary hc
      hdense z₁ z₂ y (r, b))
  obtain ⟨β, hβc, hβ0, hβi, hβ₁, hβo, O₂, hO₂, hv, hβO⟩ := exists_arc_right h hf hc hdense
    (by omega) hz₂y (hX.morseBrokenTrajectorySpaceComp_mem_morseBrokenTrajectorySpaceBoundary hc
      hdense x z₁ z₂ (a, r)) hb
  have hα0' : α 0 = w := Subtype.ext (hα0.trans hw')
  have hβ0' : β 0 = w := Subtype.ext <| hβ0.trans <| by
    rw [hX.morseBrokenTrajectorySpaceComp_assoc hc, hw']
  -- Away from the corner the arcs are broken exactly once, at `z₁` and at `z₂`, so they do not
  -- meet.
  have hαβ : ∀ s ∈ Ioc (0 : ℝ) (1 / 2), ∀ t ∈ Ioc (0 : ℝ) (1 / 2), α s ≠ β t := fun s hs t ht hst ↦
    disjoint_left.1 (hX.disjoint_range_morseBrokenTrajectorySpaceComp_image hc hdense hz₁₂.symm)
      (image_subset_range _ _ (hβ₁ t ht)) (congrArg Subtype.val hst ▸ hα₁ s hs)
  -- Together they contain a neighbourhood of the corner.
  have hn : α '' Ico 0 (1 / 2) ∪ β '' Ico 0 (1 / 2) ∈ 𝓝 (α 0) :=
    hα0' ▸ Filter.mem_of_superset (mem_nhds_of_corner h hf hc hdense hxz₁ hz₁z₂ hz₂y ha hr hO₁ hu
      hO₂ hv hw') fun p hp ↦ hp.elim (fun hp ↦ Or.inl (hαO p hp)) fun hp ↦ Or.inr (hβO p hp)
  obtain ⟨e, he⟩ := exists_openPartialHomeomorph_real_mem_source_of_arcs hαc hβc
    (hβ0'.trans hα0'.symm) hαi hβi hαβ hαo hβo hn
  exact ⟨e, hα0' ▸ he⟩

/-! ### The boundary is a manifold -/

include h hf hc hdense in
/-- **In index difference at most three, the boundary of a trajectory space is a manifold of
dimension `ind x - ind y - 2`.** For countably many levels, dense between the critical values and
none of which is a critical value, if `ind x ≤ ind y + 3` then the boundary `∂L(x, y)` of the
compactified trajectory space is a topological manifold modelled on `ℝᵈ`, `d + ind y + 2 = ind x`.
In index difference two it is a finite set of points; in index difference three it is a
one-dimensional manifold, also at the trajectories broken twice, where two faces meet. When
`ind x ≤ ind y + 1` it is empty, and every `d` serves. -/
theorem nonempty_chartedSpace_morseBrokenTrajectorySpaceBoundary [Countable ι]
    {x y : criticalPoints 𝓘(ℝ, E) f} {d : ℕ}
    (hxy : manifoldMorseIndex 𝓘(ℝ, E) f x ≤ manifoldMorseIndex 𝓘(ℝ, E) f y + 3)
    (hd : manifoldMorseIndex 𝓘(ℝ, E) f y + 1 < manifoldMorseIndex 𝓘(ℝ, E) f x →
      d + manifoldMorseIndex 𝓘(ℝ, E) f y + 2 = manifoldMorseIndex 𝓘(ℝ, E) f x) :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin d))
      (hX.morseBrokenTrajectorySpaceBoundary c x y)) := by
  rcases le_or_gt (manifoldMorseIndex 𝓘(ℝ, E) f x) (manifoldMorseIndex 𝓘(ℝ, E) f y + 1)
    with h₁ | h₁
  · -- Between consecutive indices the boundary is empty.
    have : IsEmpty (hX.morseBrokenTrajectorySpaceBoundary c x y) := by
      rw [h.morseBrokenTrajectorySpaceBoundary_eq_empty hf
        (mem_criticalPoints_iff_mfderiv_eq_zero.1 x.property)
        (mem_criticalPoints_iff_mfderiv_eq_zero.1 y.property) h₁]
      infer_instance
    exact ⟨ChartedSpace.empty _ _⟩
  have hd' := hd h₁
  rcases (by omega : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 2 ∨
    manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 3) with h₂ | h₃
  · -- In index difference two the boundary is discrete.
    obtain rfl : d = 0 := by omega
    have := h.discreteTopology_morseBrokenTrajectorySpaceBoundary hc hf hdense h₂.le
    exact ⟨ChartedSpace.ofDiscreteTopology⟩
  -- In index difference three, chart the once-broken trajectories by the charts of their open
  -- subspace, and the corners by the arcs of the two faces through them.
  obtain rfl : d = 1 := by omega
  obtain ⟨C⟩ := h.nonempty_chartedSpace_morseBrokenTrajectorySpaceFaceInterior hf hc hdense
    (x := x) (y := y) (d := 1) fun _ ↦ by omega
  have hU :=
    (h.isOpen_morseBrokenTrajectorySpaceFaceInterior hf hc hdense x y).isOpenEmbedding_subtypeVal
  let e₁ : ℝ ≃ₜ EuclideanSpace ℝ (Fin 1) :=
    (PiLp.equivOfUnique 2 ℝ fun _ : Fin 1 ↦ ℝ).symm.toHomeomorph
  have hchart (p : hX.morseBrokenTrajectorySpaceBoundary c x y) :
      ∃ e : OpenPartialHomeomorph (hX.morseBrokenTrajectorySpaceBoundary c x y)
        (EuclideanSpace ℝ (Fin 1)), p ∈ e.source := by
    by_cases hp : p ∈ hX.morseBrokenTrajectorySpaceFaceInterior hc x y
    · exact ⟨(chartAt (EuclideanSpace ℝ (Fin 1)) (⟨p, hp⟩ :
        hX.morseBrokenTrajectorySpaceFaceInterior hc x y)).lift_openEmbedding hU,
        ⟨⟨p, hp⟩, mem_chart_source _ _, rfl⟩⟩
    · obtain ⟨e, he⟩ := h.exists_openPartialHomeomorph_real_mem_source hf hc hdense h₃ hp
      exact ⟨e.trans e₁.toOpenPartialHomeomorph, by simpa using he⟩
  choose e he using hchart
  exact ⟨{
    atlas := range e
    chartAt := e
    mem_chart_source := he
    chart_mem_atlas := mem_range_self }⟩

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
