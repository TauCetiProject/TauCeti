/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Chart
public import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Collar
import TauCeti.Geometry.Manifold.Boundary.Collar.Arc
import TauCeti.Geometry.Manifold.Morse.Stable.Broken.Collar
import TauCeti.Topology.OpenPartialHomeomorph.TwoArcs

/-!
# The corners of the continuation spaces in dimension two

Let `f₀` and `f₁` be Morse functions on a compact boundaryless manifold `M`, with Morse–Smale
pseudo-gradients `X₀` and `X₁` forming a Morse–Smale pair, and let `N(x, r)` be the continuation
space along the identity from a critical point `x` of `f₀` to a critical point `r` of `f₁`
(`TauCeti.IsAdaptedPseudoGradient.morseContinuationSpace`). The existence theorem for representing
continuation chain systems of fundamental classes
(`TauCeti.ContinuationChainSystem.exists_isRepresenting_of_subsingleton_units`) asks for the
boundary `∂N(x, r)` to be a manifold of dimension `ind x - ind r - 1`. Away from the corners this
is `IsMorseSmale.nonempty_chartedSpace_morseContinuationSpaceFaceInterior`. This file charts the
corners in dimension two, as `TauCeti.Geometry.Manifold.Morse.Stable.Broken.Face.Corner` does for
the trajectory spaces.

Let `ind x = ind r + 2`. A configuration of `∂N(x, r)` that is not broken exactly once is a corner
broken exactly twice, in one of three ways, each break lowering the index by one through rigid
pieces:

* twice at the source, `a ⋆ (a' ⋆ n) = (a ⋆ a') ⋆ n`, on the faces at the source of its two
  breaks `z` and `z₂`;
* once at the source and once at the target, `a ⋆ (n ⋆ b) = (a ⋆ n) ⋆ b`, on the face at the
  source of `z` and the face at the target of `w`;
* twice at the target, `(n ⋆ b') ⋆ b = n ⋆ (b' ⋆ b)`, on the faces at the target of its two
  breaks `w₁` and `w₂`.

Such a corner lies on no other face. In each of its two faces one factor is rigid and the other is
a boundary point of a one-dimensional space: a continuation space `N(z, r)` or `N(x, w)`, whose
boundary is collared (`IsMorseSmalePair.isCollared_morseContinuationSpaceBoundary`), or a
trajectory space `L₀(x, z₂)` or `L₁(w₂, r)` of index difference two, whose boundary is collared
(`IsMorseSmale.isCollared_morseBrokenTrajectorySpaceBoundary`). Moving that factor along its
collar is an arc in the face (`TauCeti.exists_arc_of_isCollared`). The two arcs meet only at the
corner, since away from it they are broken exactly once and the interiors of distinct faces are
disjoint, and together they contain a neighbourhood of the corner, so running along one backwards
and then along the other is a chart
(`TauCeti.exists_openPartialHomeomorph_real_mem_source_of_arcs`). Hence the whole boundary is a
topological manifold of dimension `ind x - ind r - 1` whenever `ind x ≤ ind r + 2`
(`IsMorseSmalePair.nonempty_chartedSpace_morseContinuationSpaceBoundary`): empty below, a finite
set of points in dimension one, and a one-dimensional manifold in dimension two.

The levels on which configurations are recorded are dense between any two critical values, and
for `∂N(x, r)` also below `f₀ x` and above `f₁ r`, as the collars of the one-dimensional
continuation spaces require. In higher dimensions the charts at a corner need the gluing of
configurations broken several times.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair`:

* `nonempty_chartedSpace_morseContinuationSpaceBoundary`: along the identity, in dimension at most
  two, the boundary of a continuation space is a manifold of dimension `ind x - ind r - 1`.

## References

* J.-F. Barraud, O. Cornea, *Lagrangian intersections and the Serre spectral sequence*, Ann. of
  Math. (2) 166 (2007), 657–722, Appendix A.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 6 (the spaces of
  continuation trajectories, their boundaries and their fundamental chains).
-/

public section

open Function Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M] {ι : Type*}

namespace IsAdaptedPseudoGradient

/-! ### The boundary in dimension at most two, along the identity -/

section Identity

variable {f₀ f₁ : M → ℝ} {X₀ X₁ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {hf₁ : IsMorse 𝓘(ℝ, E) f₁} {c₀ c₁ : ι → ℝ}

namespace IsMorseSmalePair

variable (h : IsMorseSmalePair hX₀ hX₁) (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale)
  (hf₀ : IsMorse 𝓘(ℝ, E) f₀)

/-! #### Index bounds -/

include h h₀ h₁ hf₀ in
/-- A nonempty continuation space from `z` to `r` along the identity has `ind r ≤ ind z`. -/
private theorem le_of_morseContinuationSpace {z : criticalPoints 𝓘(ℝ, E) f₀}
    {r : criticalPoints 𝓘(ℝ, E) f₁} (d : hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ z r) :
    manifoldMorseIndex 𝓘(ℝ, E) f₁ r ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ z := by
  by_contra hlt
  exact (h.isEmpty_morseContinuationSpace h₀ h₁ hf₀ (not_le.1 hlt)).false d

include h h₀ h₁ hf₀ in
/-- A broken configuration from `z` to `r` along the identity has `ind r < ind z`. -/
private theorem lt_of_mem_morseContinuationSpaceBoundary {z : criticalPoints 𝓘(ℝ, E) f₀}
    {r : criticalPoints 𝓘(ℝ, E) f₁} {d : hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ z r}
    (hd : d ∈ hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ z r) :
    manifoldMorseIndex 𝓘(ℝ, E) f₁ r < manifoldMorseIndex 𝓘(ℝ, E) f₀ z := by
  by_contra hle
  rw [h.morseContinuationSpaceBoundary_eq_empty h₀ h₁ hf₀ (not_lt.1 hle)] at hd
  exact hd

include h h₀ h₁ hf₀ in
/-- A configuration from `z` to `r` along the identity with `ind z ≤ ind r` is unbroken. -/
private theorem notMem_morseContinuationSpaceBoundary_of_le {z : criticalPoints 𝓘(ℝ, E) f₀}
    {r : criticalPoints 𝓘(ℝ, E) f₁} (hzr : manifoldMorseIndex 𝓘(ℝ, E) f₀ z ≤
      manifoldMorseIndex 𝓘(ℝ, E) f₁ r)
    (d : hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ z r) :
    d ∉ hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ z r := fun hd ↦
  (h.lt_of_mem_morseContinuationSpaceBoundary h₀ h₁ hf₀ hd).not_ge hzr

/-! #### Finiteness in dimension at most one -/

include h h₀ h₁ hf₀ in
/-- **The rigid continuation spaces along the identity are finite.** When `ind z ≤ ind r`, no
configuration from `z` to `r` is broken, and the unbroken ones are the finitely many points of
`W^u_{X₀}(z) ∩ W^s_{X₁}(r)`. -/
private theorem finite_morseContinuationSpace {z : criticalPoints 𝓘(ℝ, E) f₀}
    {r : criticalPoints 𝓘(ℝ, E) f₁}
    (hzr : manifoldMorseIndex 𝓘(ℝ, E) f₀ z ≤ manifoldMorseIndex 𝓘(ℝ, E) f₁ r) :
    Finite (hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ z r) := by
  obtain ⟨Φ, -⟩ := exists_homeomorph_compl_morseContinuationSpaceBoundary (hX₀ := hX₀)
    (φ := .id M) (hX₁ := hX₁) (hf₁ := hf₁) (c₀ := c₀) (c₁ := c₁) z r
  have : Finite ↥(hX₀.flow.unstableSet z ∩ (ContinuousMap.id M) ⁻¹' hX₁.flow.stableSet r) :=
    (h.finite_unstableSet_inter_stableSet h₀ h₁ hf₀ hf₁ hzr).to_subtype
  have : Finite ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ z r)ᶜ :=
    .of_equiv _ Φ.symm.toEquiv
  exact .of_injective (fun d ↦ (⟨d, h.notMem_morseContinuationSpaceBoundary_of_le h₀ h₁ hf₀ hzr d⟩ :
    ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ z r)ᶜ))
    fun _ _ hd ↦ congrArg Subtype.val hd

include h h₀ h₁ hf₀ in
/-- **In dimension at most one, the boundary of a continuation space along the identity is
finite.** When `ind x ≤ ind r + 1`, every broken configuration is a composite of a rigid
trajectory and a rigid configuration, of which there are finitely many. -/
private theorem finite_morseContinuationSpaceBoundary
    (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
    (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₁), c₁ i ≠ f₁ x)
    (hdense₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
    (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₁, Ioo (f₁ y) (f₁ x) ⊆ closure (range c₁))
    {x : criticalPoints 𝓘(ℝ, E) f₀} {r : criticalPoints 𝓘(ℝ, E) f₁}
    (hxr : manifoldMorseIndex 𝓘(ℝ, E) f₀ x ≤ manifoldMorseIndex 𝓘(ℝ, E) f₁ r + 1) :
    (hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x r).Finite := by
  have := hf₀.finite_criticalPoints.to_subtype
  have := hf₁.finite_criticalPoints.to_subtype
  rw [morseContinuationSpaceBoundary_eq_iUnion_range hc₀ hc₁ x r (hdense₀ x) (hdense₁ · r)]
  refine (finite_iUnion fun z ↦ ?_).union (finite_iUnion fun w ↦ ?_)
  · -- A face at the source is the image of a product of rigid spaces, or of an empty product.
    rcases isEmpty_or_nonempty (hX₀.morseBrokenTrajectorySpace c₀ x z ×
        hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ z r) with hP | ⟨a, d⟩
    · exact finite_range _
    have hxz := h₀.manifoldMorseIndex_lt_of_mem_morseBrokenTrajectorySpace hf₀ a.property
    have hzr := h.le_of_morseContinuationSpace h₀ h₁ hf₀ d
    have := h₀.finite_morseBrokenTrajectorySpace_of_eq_add_one hf₀ (c := c₀)
      (x := x) (z := z) (by omega)
    have := h.finite_morseContinuationSpace h₀ h₁ hf₀ (hf₁ := hf₁) (c₀ := c₀) (c₁ := c₁)
      (z := z) (r := r)
      (by omega)
    exact finite_range _
  · -- So is a face at the target.
    rcases isEmpty_or_nonempty (hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x w ×
        hX₁.morseBrokenTrajectorySpace c₁ w r) with hP | ⟨e, b⟩
    · exact finite_range _
    have hxw := h.le_of_morseContinuationSpace h₀ h₁ hf₀ e
    have hwr := h₁.manifoldMorseIndex_lt_of_mem_morseBrokenTrajectorySpace hf₁ b.property
    have := h.finite_morseContinuationSpace h₀ h₁ hf₀ (hf₁ := hf₁) (c₀ := c₀) (c₁ := c₁)
      (z := x) (r := w)
      (by omega)
    have := h₁.finite_morseBrokenTrajectorySpace_of_eq_add_one hf₁ (c := c₁)
      (x := w) (z := r) (by omega)
    exact finite_range _

/-! #### Arcs in the faces through a corner -/

variable (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₁), c₁ i ≠ f₁ x)
  (hdense₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
  (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₁, Ioo (f₁ y) (f₁ x) ⊆ closure (range c₁))

include h h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ in
/-- **The arc of a corner in a face at the source, moving the configuration.** For
`ind x = ind z + 1 = ind r + 2`, a rigid trajectory `a` from `x` to `z` and a boundary point `u` of
the one-dimensional `N(z, r)`, moving the second factor of the composite at the source of `a` and
`u` into `N(z, r)` along the collar of its boundary is an arc `α` in `∂N(x, r)`, injective on
`[0, 1/2]`, made of configurations broken exactly once at positive depth, with open image of
`(0, 1/2)`, and containing the composites of `a` with the points of a neighbourhood of `u`. -/
private theorem exists_arc_source_snd [Countable ι] {x z : criticalPoints 𝓘(ℝ, E) f₀}
    {r : criticalPoints 𝓘(ℝ, E) f₁}
    (hxz : manifoldMorseIndex 𝓘(ℝ, E) f₀ x = manifoldMorseIndex 𝓘(ℝ, E) f₀ z + 1)
    (hzr : manifoldMorseIndex 𝓘(ℝ, E) f₀ z = manifoldMorseIndex 𝓘(ℝ, E) f₁ r + 1)
    (hz : Iio (f₀ z) ⊆ closure (range c₀)) (hr : Ioi (f₁ r) ⊆ closure (range c₁))
    {a : hX₀.morseBrokenTrajectorySpace c₀ x z}
    (ha : a ∉ hX₀.morseBrokenTrajectorySpaceBoundary c₀ x z)
    {u : hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ z r}
    (hu : u ∈ hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ z r) :
    ∃ α : ℝ → hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x r, Continuous α ∧
      (α 0 : hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x r) =
        hX₀.morseContinuationSpaceSourceComp (.id M) hX₁ hf₁ hc₀ x z r (a, u) ∧
      InjOn α (Icc 0 (1 / 2)) ∧
      (∀ s ∈ Ioc (0 : ℝ) (1 / 2), (α s : hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x r) ∈
        hX₀.morseContinuationSpaceSourceComp (.id M) hX₁ hf₁ hc₀ x z r ''
          ((hX₀.morseBrokenTrajectorySpaceBoundary c₀ x z)ᶜ ×ˢ
            (hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ z r)ᶜ)) ∧
      IsOpen (α '' Ioo 0 (1 / 2)) ∧
      ∃ O : Set (hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ z r), IsOpen O ∧ u ∈ O ∧
        hX₀.morseContinuationSpaceSourceComp (.id M) hX₁ hf₁ hc₀ x z r '' ({a} ×ˢ O) ⊆
          Subtype.val '' (α '' Ico 0 (1 / 2)) := by
  have := (h.finite_morseContinuationSpaceBoundary h₀ h₁ hf₀ (hf₁ := hf₁) hc₀ hc₁ hdense₀ hdense₁
    (x := z) (r := r) hzr.le).to_subtype
  have := h₀.finite_morseBrokenTrajectorySpace_of_eq_add_one hf₀ (c := c₀) hxz
  -- Composition at the source after the isolated `a` is open on the unbroken configurations.
  obtain ⟨α, hαc, hα0, hαi, hα₁, hαo, O, hO, huO, hαO⟩ := exists_arc_of_isCollared
    (h.isCollared_morseContinuationSpaceBoundary h₀ h₁ hf₀ hc₀ hc₁ hz hr hzr) hu
    (Φ := fun v ↦ ⟨hX₀.morseContinuationSpaceSourceComp (.id M) hX₁ hf₁ hc₀ x z r (a, v),
      morseContinuationSpaceSourceComp_mem_morseContinuationSpaceBoundary hc₀ (hdense₀ x z) _⟩)
    (((map_continuous _).comp (continuous_const.prodMk continuous_id)).subtype_mk _)
    (fun v v' hv ↦ (Prod.mk.inj ((injective_morseContinuationSpaceSourceComp hc₀ _ _ _)
      (congrArg Subtype.val hv))).2) fun U hU ↦ by
      convert (IsMorseSmale.isOpenEmbedding_morseContinuationSpaceSourceComp_compl_prod_compl
        hc₀ hc₁ h₀ h₁ hf₀ hdense₀ hdense₁ x z r).isOpenMap _ ((isOpen_discrete
          {(⟨a, ha⟩ : ↥(hX₀.morseBrokenTrajectorySpaceBoundary c₀ x z)ᶜ)}).prod hU) using 1
      rw [singleton_prod, image_image]
      exact image_congr fun _ _ ↦ Subtype.ext (by simp only [domRestrict_apply])
  refine ⟨α, hαc, congrArg Subtype.val hα0, hαi, fun s hs ↦ ?_, hαo, O, hO, huO, ?_⟩
  · obtain ⟨v, hv, hvs⟩ := hα₁ s hs
    exact ⟨(a, v), ⟨ha, hv⟩, congrArg Subtype.val hvs⟩
  · rintro _ ⟨⟨a', v⟩, ⟨rfl, hv⟩, rfl⟩
    obtain ⟨t, ht, hts⟩ := hαO ⟨v, hv, rfl⟩
    exact ⟨α t, ⟨t, ht, rfl⟩, congrArg Subtype.val hts⟩

include h h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ in
/-- **The arc of a corner in a face at the source, moving the trajectory.** For
`ind x = ind z + 2` and `ind z = ind r`, a boundary point `u` of the one-dimensional `L₀(x, z)` and
a rigid configuration `n` from `z` to `r`, moving the first factor of the composite at the source
of `u` and `n` into `L₀(x, z)` along the collar of its boundary, as in `exists_arc_source_snd`. -/
private theorem exists_arc_source_fst [Countable ι] {x z : criticalPoints 𝓘(ℝ, E) f₀}
    {r : criticalPoints 𝓘(ℝ, E) f₁}
    (hxz : manifoldMorseIndex 𝓘(ℝ, E) f₀ x = manifoldMorseIndex 𝓘(ℝ, E) f₀ z + 2)
    (hzr : manifoldMorseIndex 𝓘(ℝ, E) f₀ z = manifoldMorseIndex 𝓘(ℝ, E) f₁ r)
    {u : hX₀.morseBrokenTrajectorySpace c₀ x z}
    (hu : u ∈ hX₀.morseBrokenTrajectorySpaceBoundary c₀ x z)
    (n : hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ z r) :
    ∃ α : ℝ → hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x r, Continuous α ∧
      (α 0 : hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x r) =
        hX₀.morseContinuationSpaceSourceComp (.id M) hX₁ hf₁ hc₀ x z r (u, n) ∧
      InjOn α (Icc 0 (1 / 2)) ∧
      (∀ s ∈ Ioc (0 : ℝ) (1 / 2), (α s : hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x r) ∈
        hX₀.morseContinuationSpaceSourceComp (.id M) hX₁ hf₁ hc₀ x z r ''
          ((hX₀.morseBrokenTrajectorySpaceBoundary c₀ x z)ᶜ ×ˢ
            (hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ z r)ᶜ)) ∧
      IsOpen (α '' Ioo 0 (1 / 2)) ∧
      ∃ O : Set (hX₀.morseBrokenTrajectorySpace c₀ x z), IsOpen O ∧ u ∈ O ∧
        hX₀.morseContinuationSpaceSourceComp (.id M) hX₁ hf₁ hc₀ x z r '' (O ×ˢ {n}) ⊆
          Subtype.val '' (α '' Ico 0 (1 / 2)) := by
  have hn := h.notMem_morseContinuationSpaceBoundary_of_le h₀ h₁ hf₀ hzr.le n
  have := h₀.discreteTopology_morseBrokenTrajectorySpaceBoundary hc₀ hf₀ hdense₀ hxz.le
  have := h.finite_morseContinuationSpace h₀ h₁ hf₀ (hf₁ := hf₁) (c₀ := c₀) (c₁ := c₁) hzr.le
  -- Composition at the source before the isolated `n` is open on the unbroken trajectories.
  obtain ⟨α, hαc, hα0, hαi, hα₁, hαo, O, hO, huO, hαO⟩ := exists_arc_of_isCollared
    (h₀.isCollared_morseBrokenTrajectorySpaceBoundary hf₀ hc₀ (hdense₀ x z) hxz) hu
    (Φ := fun v ↦ ⟨hX₀.morseContinuationSpaceSourceComp (.id M) hX₁ hf₁ hc₀ x z r (v, n),
      morseContinuationSpaceSourceComp_mem_morseContinuationSpaceBoundary hc₀ (hdense₀ x z) _⟩)
    (((map_continuous _).comp (continuous_id.prodMk continuous_const)).subtype_mk _)
    (fun v v' hv ↦ (Prod.mk.inj ((injective_morseContinuationSpaceSourceComp hc₀ _ _ _)
      (congrArg Subtype.val hv))).1) fun U hU ↦ by
      convert (IsMorseSmale.isOpenEmbedding_morseContinuationSpaceSourceComp_compl_prod_compl
        hc₀ hc₁ h₀ h₁ hf₀ hdense₀ hdense₁ x z r).isOpenMap _ (hU.prod (isOpen_discrete
          {(⟨n, hn⟩ : ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ z r)ᶜ)}))
        using 1
      rw [prod_singleton, image_image]
      exact image_congr fun _ _ ↦ Subtype.ext (by simp only [domRestrict_apply])
  refine ⟨α, hαc, congrArg Subtype.val hα0, hαi, fun s hs ↦ ?_, hαo, O, hO, huO, ?_⟩
  · obtain ⟨v, hv, hvs⟩ := hα₁ s hs
    exact ⟨(v, n), ⟨hv, hn⟩, congrArg Subtype.val hvs⟩
  · rintro _ ⟨⟨v, n'⟩, ⟨hv, rfl⟩, rfl⟩
    obtain ⟨t, ht, hts⟩ := hαO ⟨v, hv, rfl⟩
    exact ⟨α t, ⟨t, ht, rfl⟩, congrArg Subtype.val hts⟩

include h h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ in
/-- **The arc of a corner in a face at the target, moving the configuration.** For
`ind x = ind w + 1 = ind r + 2`, a boundary point `u` of the one-dimensional `N(x, w)` and a rigid
trajectory `b` from `w` to `r`, moving the first factor of the composite at the target of `u` and
`b` into `N(x, w)` along the collar of its boundary, as in `exists_arc_source_snd`. -/
private theorem exists_arc_target_fst [Countable ι] {x : criticalPoints 𝓘(ℝ, E) f₀}
    {w r : criticalPoints 𝓘(ℝ, E) f₁}
    (hxw : manifoldMorseIndex 𝓘(ℝ, E) f₀ x = manifoldMorseIndex 𝓘(ℝ, E) f₁ w + 1)
    (hwr : manifoldMorseIndex 𝓘(ℝ, E) f₁ w = manifoldMorseIndex 𝓘(ℝ, E) f₁ r + 1)
    (hx : Iio (f₀ x) ⊆ closure (range c₀)) (hw : Ioi (f₁ w) ⊆ closure (range c₁))
    {u : hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x w}
    (hu : u ∈ hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x w)
    {b : hX₁.morseBrokenTrajectorySpace c₁ w r}
    (hb : b ∉ hX₁.morseBrokenTrajectorySpaceBoundary c₁ w r) :
    ∃ α : ℝ → hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x r, Continuous α ∧
      (α 0 : hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x r) =
        hX₀.morseContinuationSpaceTargetComp (.id M) hX₁ hf₁ hc₁ x w r (u, b) ∧
      InjOn α (Icc 0 (1 / 2)) ∧
      (∀ s ∈ Ioc (0 : ℝ) (1 / 2), (α s : hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x r) ∈
        hX₀.morseContinuationSpaceTargetComp (.id M) hX₁ hf₁ hc₁ x w r ''
          ((hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x w)ᶜ ×ˢ
            (hX₁.morseBrokenTrajectorySpaceBoundary c₁ w r)ᶜ)) ∧
      IsOpen (α '' Ioo 0 (1 / 2)) ∧
      ∃ O : Set (hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x w), IsOpen O ∧ u ∈ O ∧
        hX₀.morseContinuationSpaceTargetComp (.id M) hX₁ hf₁ hc₁ x w r '' (O ×ˢ {b}) ⊆
          Subtype.val '' (α '' Ico 0 (1 / 2)) := by
  have := (h.finite_morseContinuationSpaceBoundary h₀ h₁ hf₀ (hf₁ := hf₁) hc₀ hc₁ hdense₀ hdense₁
    (x := x) (r := w) hxw.le).to_subtype
  have := h₁.finite_morseBrokenTrajectorySpace_of_eq_add_one hf₁ (c := c₁) hwr
  -- Composition at the target before the isolated `b` is open on the unbroken configurations.
  obtain ⟨α, hαc, hα0, hαi, hα₁, hαo, O, hO, huO, hαO⟩ := exists_arc_of_isCollared
    (h.isCollared_morseContinuationSpaceBoundary h₀ h₁ hf₀ hc₀ hc₁ hx hw hxw) hu
    (Φ := fun v ↦ ⟨hX₀.morseContinuationSpaceTargetComp (.id M) hX₁ hf₁ hc₁ x w r (v, b),
      morseContinuationSpaceTargetComp_mem_morseContinuationSpaceBoundary hc₁ (hdense₁ w r) _⟩)
    (((map_continuous _).comp (continuous_id.prodMk continuous_const)).subtype_mk _)
    (fun v v' hv ↦ (Prod.mk.inj ((injective_morseContinuationSpaceTargetComp hc₁ _ _ _)
      (congrArg Subtype.val hv))).1) fun U hU ↦ by
      convert (IsMorseSmale.isOpenEmbedding_morseContinuationSpaceTargetComp_compl_prod_compl
        hc₀ hc₁ h₀ h₁ hf₀ hdense₀ hdense₁ x w r).isOpenMap _ (hU.prod (isOpen_discrete
          {(⟨b, hb⟩ : ↥(hX₁.morseBrokenTrajectorySpaceBoundary c₁ w r)ᶜ)})) using 1
      rw [prod_singleton, image_image]
      exact image_congr fun _ _ ↦ Subtype.ext (by simp only [domRestrict_apply])
  refine ⟨α, hαc, congrArg Subtype.val hα0, hαi, fun s hs ↦ ?_, hαo, O, hO, huO, ?_⟩
  · obtain ⟨v, hv, hvs⟩ := hα₁ s hs
    exact ⟨(v, b), ⟨hv, hb⟩, congrArg Subtype.val hvs⟩
  · rintro _ ⟨⟨v, b'⟩, ⟨hv, rfl⟩, rfl⟩
    obtain ⟨t, ht, hts⟩ := hαO ⟨v, hv, rfl⟩
    exact ⟨α t, ⟨t, ht, rfl⟩, congrArg Subtype.val hts⟩

include h h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ in
/-- **The arc of a corner in a face at the target, moving the trajectory.** For `ind x = ind w`
and `ind w = ind r + 2`, a rigid configuration `n` from `x` to `w` and a boundary point `u` of the
one-dimensional `L₁(w, r)`, moving the second factor of the composite at the target of `n` and `u`
into `L₁(w, r)` along the collar of its boundary, as in `exists_arc_source_snd`. -/
private theorem exists_arc_target_snd [Countable ι] {x : criticalPoints 𝓘(ℝ, E) f₀}
    {w r : criticalPoints 𝓘(ℝ, E) f₁}
    (hxw : manifoldMorseIndex 𝓘(ℝ, E) f₀ x = manifoldMorseIndex 𝓘(ℝ, E) f₁ w)
    (hwr : manifoldMorseIndex 𝓘(ℝ, E) f₁ w = manifoldMorseIndex 𝓘(ℝ, E) f₁ r + 2)
    (n : hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x w)
    {u : hX₁.morseBrokenTrajectorySpace c₁ w r}
    (hu : u ∈ hX₁.morseBrokenTrajectorySpaceBoundary c₁ w r) :
    ∃ α : ℝ → hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x r, Continuous α ∧
      (α 0 : hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x r) =
        hX₀.morseContinuationSpaceTargetComp (.id M) hX₁ hf₁ hc₁ x w r (n, u) ∧
      InjOn α (Icc 0 (1 / 2)) ∧
      (∀ s ∈ Ioc (0 : ℝ) (1 / 2), (α s : hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x r) ∈
        hX₀.morseContinuationSpaceTargetComp (.id M) hX₁ hf₁ hc₁ x w r ''
          ((hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x w)ᶜ ×ˢ
            (hX₁.morseBrokenTrajectorySpaceBoundary c₁ w r)ᶜ)) ∧
      IsOpen (α '' Ioo 0 (1 / 2)) ∧
      ∃ O : Set (hX₁.morseBrokenTrajectorySpace c₁ w r), IsOpen O ∧ u ∈ O ∧
        hX₀.morseContinuationSpaceTargetComp (.id M) hX₁ hf₁ hc₁ x w r '' ({n} ×ˢ O) ⊆
          Subtype.val '' (α '' Ico 0 (1 / 2)) := by
  have hn := h.notMem_morseContinuationSpaceBoundary_of_le h₀ h₁ hf₀ hxw.le n
  have := h₁.discreteTopology_morseBrokenTrajectorySpaceBoundary hc₁ hf₁ hdense₁ hwr.le
  have := h.finite_morseContinuationSpace h₀ h₁ hf₀ (hf₁ := hf₁) (c₀ := c₀) (c₁ := c₁) hxw.le
  -- Composition at the target after the isolated `n` is open on the unbroken trajectories.
  obtain ⟨α, hαc, hα0, hαi, hα₁, hαo, O, hO, huO, hαO⟩ := exists_arc_of_isCollared
    (h₁.isCollared_morseBrokenTrajectorySpaceBoundary hf₁ hc₁ (hdense₁ w r) hwr) hu
    (Φ := fun v ↦ ⟨hX₀.morseContinuationSpaceTargetComp (.id M) hX₁ hf₁ hc₁ x w r (n, v),
      morseContinuationSpaceTargetComp_mem_morseContinuationSpaceBoundary hc₁ (hdense₁ w r) _⟩)
    (((map_continuous _).comp (continuous_const.prodMk continuous_id)).subtype_mk _)
    (fun v v' hv ↦ (Prod.mk.inj ((injective_morseContinuationSpaceTargetComp hc₁ _ _ _)
      (congrArg Subtype.val hv))).2) fun U hU ↦ by
      convert (IsMorseSmale.isOpenEmbedding_morseContinuationSpaceTargetComp_compl_prod_compl
        hc₀ hc₁ h₀ h₁ hf₀ hdense₀ hdense₁ x w r).isOpenMap _ ((isOpen_discrete
          {(⟨n, hn⟩ : ↥(hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x w)ᶜ)}).prod hU)
        using 1
      rw [singleton_prod, image_image]
      exact image_congr fun _ _ ↦ Subtype.ext (by simp only [domRestrict_apply])
  refine ⟨α, hαc, congrArg Subtype.val hα0, hαi, fun s hs ↦ ?_, hαo, O, hO, huO, ?_⟩
  · obtain ⟨v, hv, hvs⟩ := hα₁ s hs
    exact ⟨(n, v), ⟨hn, hv⟩, congrArg Subtype.val hvs⟩
  · rintro _ ⟨⟨n', v⟩, ⟨rfl, hv⟩, rfl⟩
    obtain ⟨t, ht, hts⟩ := hαO ⟨v, hv, rfl⟩
    exact ⟨α t, ⟨t, ht, rfl⟩, congrArg Subtype.val hts⟩

/-! #### The corners in dimension two -/

include h h₀ h₁ hf₀ in
/-- **The corners in dimension two.** For `ind x = ind r + 2`, a configuration of `∂N(x, r)` that is
not broken exactly once is broken exactly twice: twice at the source, through critical points `z`
and `z₂` of `f₀`; once at the source, through `z`, and once at the target, through `w`; or twice at
the target, through critical points `w₂` and `w₁` of `f₁`. Each break lowers the index by one, and
the pieces are rigid. -/
private theorem exists_eq_of_notMem_morseContinuationSpaceFaceInterior
    {x : criticalPoints 𝓘(ℝ, E) f₀} {r : criticalPoints 𝓘(ℝ, E) f₁}
    (hxr : manifoldMorseIndex 𝓘(ℝ, E) f₀ x = manifoldMorseIndex 𝓘(ℝ, E) f₁ r + 2)
    {v : hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x r}
    (hv : v ∉ hX₀.morseContinuationSpaceFaceInterior (.id M) hX₁ hf₁ c₀ c₁ hc₀ hc₁ x r) :
    (∃ (z z₂ : criticalPoints 𝓘(ℝ, E) f₀) (a : hX₀.morseBrokenTrajectorySpace c₀ x z)
        (a' : hX₀.morseBrokenTrajectorySpace c₀ z z₂)
        (n : hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ z₂ r),
        manifoldMorseIndex 𝓘(ℝ, E) f₀ x = manifoldMorseIndex 𝓘(ℝ, E) f₀ z + 1 ∧
        manifoldMorseIndex 𝓘(ℝ, E) f₀ z = manifoldMorseIndex 𝓘(ℝ, E) f₀ z₂ + 1 ∧
        manifoldMorseIndex 𝓘(ℝ, E) f₀ z₂ = manifoldMorseIndex 𝓘(ℝ, E) f₁ r ∧
        a ∉ hX₀.morseBrokenTrajectorySpaceBoundary c₀ x z ∧
        a' ∉ hX₀.morseBrokenTrajectorySpaceBoundary c₀ z z₂ ∧
        hX₀.morseContinuationSpaceSourceComp (.id M) hX₁ hf₁ hc₀ x z r
          (a, hX₀.morseContinuationSpaceSourceComp (.id M) hX₁ hf₁ hc₀ z z₂ r (a', n)) = v) ∨
      (∃ (z : criticalPoints 𝓘(ℝ, E) f₀) (w : criticalPoints 𝓘(ℝ, E) f₁)
        (a : hX₀.morseBrokenTrajectorySpace c₀ x z)
        (n : hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ z w)
        (b : hX₁.morseBrokenTrajectorySpace c₁ w r),
        manifoldMorseIndex 𝓘(ℝ, E) f₀ x = manifoldMorseIndex 𝓘(ℝ, E) f₀ z + 1 ∧
        manifoldMorseIndex 𝓘(ℝ, E) f₀ z = manifoldMorseIndex 𝓘(ℝ, E) f₁ w ∧
        manifoldMorseIndex 𝓘(ℝ, E) f₁ w = manifoldMorseIndex 𝓘(ℝ, E) f₁ r + 1 ∧
        a ∉ hX₀.morseBrokenTrajectorySpaceBoundary c₀ x z ∧
        b ∉ hX₁.morseBrokenTrajectorySpaceBoundary c₁ w r ∧
        hX₀.morseContinuationSpaceSourceComp (.id M) hX₁ hf₁ hc₀ x z r
          (a, hX₀.morseContinuationSpaceTargetComp (.id M) hX₁ hf₁ hc₁ z w r (n, b)) = v) ∨
      ∃ (w₂ w₁ : criticalPoints 𝓘(ℝ, E) f₁)
        (n : hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x w₂)
        (b' : hX₁.morseBrokenTrajectorySpace c₁ w₂ w₁) (b : hX₁.morseBrokenTrajectorySpace c₁ w₁ r),
        manifoldMorseIndex 𝓘(ℝ, E) f₀ x = manifoldMorseIndex 𝓘(ℝ, E) f₁ w₂ ∧
        manifoldMorseIndex 𝓘(ℝ, E) f₁ w₂ = manifoldMorseIndex 𝓘(ℝ, E) f₁ w₁ + 1 ∧
        manifoldMorseIndex 𝓘(ℝ, E) f₁ w₁ = manifoldMorseIndex 𝓘(ℝ, E) f₁ r + 1 ∧
        b' ∉ hX₁.morseBrokenTrajectorySpaceBoundary c₁ w₂ w₁ ∧
        b ∉ hX₁.morseBrokenTrajectorySpaceBoundary c₁ w₁ r ∧
        hX₀.morseContinuationSpaceTargetComp (.id M) hX₁ hf₁ hc₁ x w₁ r
          (hX₀.morseContinuationSpaceTargetComp (.id M) hX₁ hf₁ hc₁ x w₂ w₁ (n, b'), b) = v := by
  rcases mem_morseContinuationSpaceBoundary.1 v.property with hs | ht
  · -- Broken at the source: split at the first break; the rest is broken, at the source or at the
    -- target.
    obtain ⟨z, a, d, ha, had⟩ := exists_morseContinuationSpaceSourceComp_eq hc₀ hs
    have hd : d ∈ hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ z r := by
      by_contra hd
      exact hv ((mem_morseContinuationSpaceFaceInterior hc₀ hc₁).2 (Or.inl ⟨z, a, d, ha, hd, had⟩))
    have hxz := h₀.manifoldMorseIndex_lt_of_mem_morseBrokenTrajectorySpace hf₀ a.property
    have hzr := h.lt_of_mem_morseContinuationSpaceBoundary h₀ h₁ hf₀ hd
    rcases mem_morseContinuationSpaceBoundary.1 hd with hs' | ht'
    · obtain ⟨z₂, a', n, ha', rfl⟩ := exists_morseContinuationSpaceSourceComp_eq hc₀ hs'
      have hzz₂ := h₀.manifoldMorseIndex_lt_of_mem_morseBrokenTrajectorySpace hf₀ a'.property
      have hz₂r := h.le_of_morseContinuationSpace h₀ h₁ hf₀ n
      exact Or.inl ⟨z, z₂, a, a', n, by omega, by omega, by omega, ha, ha', had⟩
    · obtain ⟨w, n, b, hb, rfl⟩ := exists_morseContinuationSpaceTargetComp_eq hc₁ ht'
      have hzw := h.le_of_morseContinuationSpace h₀ h₁ hf₀ n
      have hwr := h₁.manifoldMorseIndex_lt_of_mem_morseBrokenTrajectorySpace hf₁ b.property
      exact Or.inr (Or.inl ⟨z, w, a, n, b, by omega, by omega, by omega, ha, hb, had⟩)
  · -- Broken at the target: split at the last break; the rest is broken, at the source or at the
    -- target.
    obtain ⟨w₁, e, b, hb, heb⟩ := exists_morseContinuationSpaceTargetComp_eq hc₁ ht
    have he : e ∈ hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x w₁ := by
      by_contra he
      exact hv ((mem_morseContinuationSpaceFaceInterior hc₀ hc₁).2 (Or.inr ⟨w₁, e, b, he, hb, heb⟩))
    have hw₁r := h₁.manifoldMorseIndex_lt_of_mem_morseBrokenTrajectorySpace hf₁ b.property
    have hxw₁ := h.lt_of_mem_morseContinuationSpaceBoundary h₀ h₁ hf₀ he
    rcases mem_morseContinuationSpaceBoundary.1 he with hs' | ht'
    · obtain ⟨z, a, n, ha, rfl⟩ := exists_morseContinuationSpaceSourceComp_eq hc₀ hs'
      have hxz := h₀.manifoldMorseIndex_lt_of_mem_morseBrokenTrajectorySpace hf₀ a.property
      have hzw₁ := h.le_of_morseContinuationSpace h₀ h₁ hf₀ n
      refine Or.inr (Or.inl ⟨z, w₁, a, n, b, by omega, by omega, by omega, ha, hb, ?_⟩)
      rwa [← morseContinuationSpaceTargetComp_sourceComp]
    · obtain ⟨w₂, n, b', hb', rfl⟩ := exists_morseContinuationSpaceTargetComp_eq hc₁ ht'
      have hxw₂ := h.le_of_morseContinuationSpace h₀ h₁ hf₀ n
      have hw₂w₁ := h₁.manifoldMorseIndex_lt_of_mem_morseBrokenTrajectorySpace hf₁ b'.property
      exact Or.inr (Or.inr ⟨w₂, w₁, n, b', b, by omega, by omega, by omega, hb', hb, heb⟩)

include h h₀ h₁ hf₀ hdense₀ hdense₁ in
/-- **The faces through a corner broken twice at the source.** Such a corner lies on no face at
the target, and on the faces at the source of its two breaks only. -/
private theorem faces_of_source_source {x z z₂ : criticalPoints 𝓘(ℝ, E) f₀}
    {r : criticalPoints 𝓘(ℝ, E) f₁}
    (hxz : manifoldMorseIndex 𝓘(ℝ, E) f₀ x = manifoldMorseIndex 𝓘(ℝ, E) f₀ z + 1)
    (hzz₂ : manifoldMorseIndex 𝓘(ℝ, E) f₀ z = manifoldMorseIndex 𝓘(ℝ, E) f₀ z₂ + 1)
    (hz₂r : manifoldMorseIndex 𝓘(ℝ, E) f₀ z₂ = manifoldMorseIndex 𝓘(ℝ, E) f₁ r)
    {a : hX₀.morseBrokenTrajectorySpace c₀ x z} {a' : hX₀.morseBrokenTrajectorySpace c₀ z z₂}
    (ha : a ∉ hX₀.morseBrokenTrajectorySpaceBoundary c₀ x z)
    (ha' : a' ∉ hX₀.morseBrokenTrajectorySpaceBoundary c₀ z z₂)
    (n : hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ z₂ r) :
    (∀ w q, hX₀.morseContinuationSpaceTargetComp (.id M) hX₁ hf₁ hc₁ x w r q ≠
      hX₀.morseContinuationSpaceSourceComp (.id M) hX₁ hf₁ hc₀ x z r
        (a, hX₀.morseContinuationSpaceSourceComp (.id M) hX₁ hf₁ hc₀ z z₂ r (a', n))) ∧
    ∀ z' q, hX₀.morseContinuationSpaceSourceComp (.id M) hX₁ hf₁ hc₀ x z' r q =
      hX₀.morseContinuationSpaceSourceComp (.id M) hX₁ hf₁ hc₀ x z r
        (a, hX₀.morseContinuationSpaceSourceComp (.id M) hX₁ hf₁ hc₀ z z₂ r (a', n)) →
      z' = z ∨ z' = z₂ := by
  have hassoc := morseContinuationSpaceSourceComp_assoc hX₀ (.id M) hX₁ hf₁ hc₀ x z z₂ r a a' n
  refine ⟨fun w q hq ↦ ?_, fun z' ⟨a'', d''⟩ hq ↦ ?_⟩
  · -- The configuration after the second break is unbroken, at the target too.
    exact disjoint_left.1 (disjoint_range_morseContinuationSpaceTargetComp_image_sourceComp
      hc₀ hc₁ (hdense₁ w r)) ⟨q, hq.trans hassoc.symm⟩
      ⟨(_, n), ⟨mem_univ _, h.notMem_morseContinuationSpaceBoundary_of_le h₀ h₁ hf₀ hz₂r.le n⟩,
        rfl⟩
  by_cases ha'' : a'' ∈ hX₀.morseBrokenTrajectorySpaceBoundary c₀ x z'
  · -- A broken first factor breaks first at `z`, and its rigid rest from `z` ends at `z' = z₂`.
    obtain ⟨z₃, a₃, a₄, ha₃, rfl⟩ :=
      hX₀.exists_morseBrokenTrajectorySpaceComp_eq_of_mem_morseBrokenTrajectorySpaceBoundary hc₀
        ha''
    rw [morseContinuationSpaceSourceComp_assoc] at hq
    obtain rfl := eq_of_morseContinuationSpaceSourceComp_eq hc₀ hdense₀ ha₃ ha hq
    have hq' := (Prod.mk.inj (injective_morseContinuationSpaceSourceComp hc₀ _ _ _ hq)).2
    have hz₃z' := h₀.manifoldMorseIndex_lt_of_mem_morseBrokenTrajectorySpace hf₀ a₄.property
    have hz'r := h.le_of_morseContinuationSpace h₀ h₁ hf₀ d''
    have ha₄ : a₄ ∉ hX₀.morseBrokenTrajectorySpaceBoundary c₀ z₃ z' := by
      rw [h₀.morseBrokenTrajectorySpaceBoundary_eq_empty_of_le_add_one hf₀ (by omega)]
      exact notMem_empty _
    exact Or.inr (eq_of_morseContinuationSpaceSourceComp_eq hc₀ hdense₀ ha₄ ha' hq')
  · exact Or.inl (eq_of_morseContinuationSpaceSourceComp_eq hc₀ hdense₀ ha'' ha hq)

include h h₀ h₁ hf₀ hdense₀ hdense₁ in
/-- **The faces through a corner broken once at the source and once at the target.** Such a corner
lies on the face at the source of its first break and on the face at the target of its last break
only. -/
private theorem faces_of_source_target {x z : criticalPoints 𝓘(ℝ, E) f₀}
    {w r : criticalPoints 𝓘(ℝ, E) f₁}
    (hxz : manifoldMorseIndex 𝓘(ℝ, E) f₀ x = manifoldMorseIndex 𝓘(ℝ, E) f₀ z + 1)
    (hzw : manifoldMorseIndex 𝓘(ℝ, E) f₀ z = manifoldMorseIndex 𝓘(ℝ, E) f₁ w)
    (hwr : manifoldMorseIndex 𝓘(ℝ, E) f₁ w = manifoldMorseIndex 𝓘(ℝ, E) f₁ r + 1)
    {a : hX₀.morseBrokenTrajectorySpace c₀ x z}
    (ha : a ∉ hX₀.morseBrokenTrajectorySpaceBoundary c₀ x z)
    (n : hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ z w)
    {b : hX₁.morseBrokenTrajectorySpace c₁ w r}
    (hb : b ∉ hX₁.morseBrokenTrajectorySpaceBoundary c₁ w r) :
    (∀ z' q, hX₀.morseContinuationSpaceSourceComp (.id M) hX₁ hf₁ hc₀ x z' r q =
      hX₀.morseContinuationSpaceSourceComp (.id M) hX₁ hf₁ hc₀ x z r
        (a, hX₀.morseContinuationSpaceTargetComp (.id M) hX₁ hf₁ hc₁ z w r (n, b)) → z' = z) ∧
    ∀ w' q, hX₀.morseContinuationSpaceTargetComp (.id M) hX₁ hf₁ hc₁ x w' r q =
      hX₀.morseContinuationSpaceSourceComp (.id M) hX₁ hf₁ hc₀ x z r
        (a, hX₀.morseContinuationSpaceTargetComp (.id M) hX₁ hf₁ hc₁ z w r (n, b)) → w' = w := by
  have hcomm :=
    morseContinuationSpaceTargetComp_sourceComp hX₀ (.id M) hX₁ hf₁ hc₀ hc₁ x z w r a n b
  refine ⟨fun z' ⟨a'', d''⟩ hq ↦ ?_, fun w' ⟨e'', b''⟩ hq ↦ ?_⟩
  · by_cases ha'' : a'' ∈ hX₀.morseBrokenTrajectorySpaceBoundary c₀ x z'
    · -- A broken first factor leaves a rigid configuration, unbroken at the target, unlike the
      -- corner.
      have hxz' : manifoldMorseIndex 𝓘(ℝ, E) f₀ z' + 1 < manifoldMorseIndex 𝓘(ℝ, E) f₀ x := by
        by_contra hle
        rw [h₀.morseBrokenTrajectorySpaceBoundary_eq_empty_of_le_add_one hf₀ (by omega)] at ha''
        exact ha''
      have hz'r := h.le_of_morseContinuationSpace h₀ h₁ hf₀ d''
      exact (disjoint_left.1 (disjoint_range_morseContinuationSpaceTargetComp_image_sourceComp
        hc₀ hc₁ (hdense₁ w r)) ⟨_, hcomm⟩ ⟨(a'', d''), ⟨mem_univ _,
          h.notMem_morseContinuationSpaceBoundary_of_le h₀ h₁ hf₀ (by omega) d''⟩, hq⟩).elim
    · exact eq_of_morseContinuationSpaceSourceComp_eq hc₀ hdense₀ ha'' ha hq
  · by_cases hb'' : b'' ∈ hX₁.morseBrokenTrajectorySpaceBoundary c₁ w' r
    · -- A broken second factor leaves a rigid configuration, unbroken at the source, unlike the
      -- corner.
      have hw'r : manifoldMorseIndex 𝓘(ℝ, E) f₁ r + 1 < manifoldMorseIndex 𝓘(ℝ, E) f₁ w' := by
        by_contra hle
        rw [h₁.morseBrokenTrajectorySpaceBoundary_eq_empty_of_le_add_one hf₁ (by omega)] at hb''
        exact hb''
      have hxw' := h.le_of_morseContinuationSpace h₀ h₁ hf₀ e''
      exact (disjoint_left.1 (disjoint_range_morseContinuationSpaceSourceComp_image_targetComp
        hc₀ hc₁ (hdense₀ x z)) ⟨_, rfl⟩ ⟨(e'', b''), ⟨h.notMem_morseContinuationSpaceBoundary_of_le
          h₀ h₁ hf₀ (by omega) e'', mem_univ _⟩, hq⟩).elim
    · exact eq_of_morseContinuationSpaceTargetComp_eq hc₁ hdense₁ hb'' hb (hq.trans hcomm.symm)

include h h₀ h₁ hf₀ hdense₀ hdense₁ in
/-- **The faces through a corner broken twice at the target.** Such a corner lies on no face at
the source, and on the faces at the target of its two breaks only. -/
private theorem faces_of_target_target {x : criticalPoints 𝓘(ℝ, E) f₀}
    {w₂ w₁ r : criticalPoints 𝓘(ℝ, E) f₁}
    (hxw₂ : manifoldMorseIndex 𝓘(ℝ, E) f₀ x = manifoldMorseIndex 𝓘(ℝ, E) f₁ w₂)
    (hw₂w₁ : manifoldMorseIndex 𝓘(ℝ, E) f₁ w₂ = manifoldMorseIndex 𝓘(ℝ, E) f₁ w₁ + 1)
    (hw₁r : manifoldMorseIndex 𝓘(ℝ, E) f₁ w₁ = manifoldMorseIndex 𝓘(ℝ, E) f₁ r + 1)
    (n : hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x w₂)
    {b' : hX₁.morseBrokenTrajectorySpace c₁ w₂ w₁} {b : hX₁.morseBrokenTrajectorySpace c₁ w₁ r}
    (hb' : b' ∉ hX₁.morseBrokenTrajectorySpaceBoundary c₁ w₂ w₁)
    (hb : b ∉ hX₁.morseBrokenTrajectorySpaceBoundary c₁ w₁ r) :
    (∀ z q, hX₀.morseContinuationSpaceSourceComp (.id M) hX₁ hf₁ hc₀ x z r q ≠
      hX₀.morseContinuationSpaceTargetComp (.id M) hX₁ hf₁ hc₁ x w₁ r
        (hX₀.morseContinuationSpaceTargetComp (.id M) hX₁ hf₁ hc₁ x w₂ w₁ (n, b'), b)) ∧
    ∀ w q, hX₀.morseContinuationSpaceTargetComp (.id M) hX₁ hf₁ hc₁ x w r q =
      hX₀.morseContinuationSpaceTargetComp (.id M) hX₁ hf₁ hc₁ x w₁ r
        (hX₀.morseContinuationSpaceTargetComp (.id M) hX₁ hf₁ hc₁ x w₂ w₁ (n, b'), b) →
      w = w₁ ∨ w = w₂ := by
  have hassoc := morseContinuationSpaceTargetComp_assoc hX₀ (.id M) hX₁ hf₁ hc₁ x w₂ w₁ r n b' b
  refine ⟨fun z q hq ↦ ?_, fun w ⟨e'', b''⟩ hq ↦ ?_⟩
  · -- The configuration before the first break is unbroken, at the source too.
    exact disjoint_left.1 (disjoint_range_morseContinuationSpaceSourceComp_image_targetComp
      hc₀ hc₁ (hdense₀ x z)) ⟨q, hq.trans hassoc⟩
      ⟨(n, _), ⟨h.notMem_morseContinuationSpaceBoundary_of_le h₀ h₁ hf₀ hxw₂.le n, mem_univ _⟩,
        rfl⟩
  by_cases hb'' : b'' ∈ hX₁.morseBrokenTrajectorySpaceBoundary c₁ w r
  · -- A broken second factor breaks first at `w = w₂`, and its rigid rest ends at `w₁`.
    obtain ⟨w₃, b₃, b₄, hb₃, rfl⟩ :=
      hX₁.exists_morseBrokenTrajectorySpaceComp_eq_of_mem_morseBrokenTrajectorySpaceBoundary hc₁
        hb''
    have hxw := h.le_of_morseContinuationSpace h₀ h₁ hf₀ e''
    have hww₃ := h₁.manifoldMorseIndex_lt_of_mem_morseBrokenTrajectorySpace hf₁ b₃.property
    have hw₃r := h₁.manifoldMorseIndex_lt_of_mem_morseBrokenTrajectorySpace hf₁ b₄.property
    have hb₄ : b₄ ∉ hX₁.morseBrokenTrajectorySpaceBoundary c₁ w₃ r := by
      rw [h₁.morseBrokenTrajectorySpaceBoundary_eq_empty_of_le_add_one hf₁ (by omega)]
      exact notMem_empty _
    rw [← morseContinuationSpaceTargetComp_assoc] at hq
    obtain rfl := eq_of_morseContinuationSpaceTargetComp_eq hc₁ hdense₁ hb₄ hb hq
    have hq' := (Prod.mk.inj (injective_morseContinuationSpaceTargetComp hc₁ _ _ _ hq)).1
    exact Or.inr (eq_of_morseContinuationSpaceTargetComp_eq hc₁ hdense₁ hb₃ hb' hq')
  · exact Or.inl (eq_of_morseContinuationSpaceTargetComp_eq hc₁ hdense₁ hb'' hb hq)

/-! #### Charts at the corners -/

include hdense₀ in
/-- A subset of `∂N(x, r)` containing the composites at the source of the points of a
neighbourhood of `q` is a neighbourhood of their value within the face at the source: the
composition map is an embedding into the boundary. -/
private theorem mem_nhdsWithin_source {x z : criticalPoints 𝓘(ℝ, E) f₀}
    {r : criticalPoints 𝓘(ℝ, E) f₁}
    {v : hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x r}
    {q : hX₀.morseBrokenTrajectorySpace c₀ x z ×
      hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ z r}
    (hq : hX₀.morseContinuationSpaceSourceComp (.id M) hX₁ hf₁ hc₀ x z r q = v)
    {U : Set (hX₀.morseBrokenTrajectorySpace c₀ x z ×
      hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ z r)} (hU : U ∈ 𝓝 q)
    {S : Set (hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x r)}
    (hUS : hX₀.morseContinuationSpaceSourceComp (.id M) hX₁ hf₁ hc₀ x z r '' U ⊆ Subtype.val '' S) :
    S ∈ 𝓝[Subtype.val ⁻¹' range (hX₀.morseContinuationSpaceSourceComp (.id M) hX₁ hf₁ hc₀ x z r)]
      v := by
  have hmem := morseContinuationSpaceSourceComp_mem_morseContinuationSpaceBoundary (r := (r : M))
    (hX₀ := hX₀) (φ := .id M) (hX₁ := hX₁) (hf₁ := hf₁) (c₁ := c₁) hc₀
    (hdense₀ x z)
  have hg := (isEmbedding_morseContinuationSpaceSourceComp (φ := .id M) hc₀ x z (r : M)).codRestrict
    _ hmem
  have hrange : range (codRestrict _ _ hmem) =
      Subtype.val ⁻¹' range (hX₀.morseContinuationSpaceSourceComp (.id M) hX₁ hf₁ hc₀ x z r) := by
    ext p
    exact ⟨fun ⟨q', hq'⟩ ↦ ⟨q', congrArg Subtype.val hq'⟩, fun ⟨q', hq'⟩ ↦ ⟨q', Subtype.ext hq'⟩⟩
  have hgq : codRestrict _ _ hmem q = v := Subtype.ext hq
  rw [← hrange, ← hgq]
  refine Filter.mem_of_superset (hg.isInducing.image_mem_nhdsWithin hU) ?_
  rintro _ ⟨q', hq', rfl⟩
  obtain ⟨p, hp, hpq⟩ := hUS ⟨q', hq', rfl⟩
  obtain rfl : p = codRestrict _ _ hmem q' := Subtype.ext hpq
  exact hp

include hdense₁ in
/-- A subset of `∂N(x, r)` containing the composites at the target of the points of a
neighbourhood of `q` is a neighbourhood of their value within the face at the target, as in
`mem_nhdsWithin_source`. -/
private theorem mem_nhdsWithin_target {x : criticalPoints 𝓘(ℝ, E) f₀}
    {w r : criticalPoints 𝓘(ℝ, E) f₁}
    {v : hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x r}
    {q : hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x w ×
      hX₁.morseBrokenTrajectorySpace c₁ w r}
    (hq : hX₀.morseContinuationSpaceTargetComp (.id M) hX₁ hf₁ hc₁ x w r q = v)
    {U : Set (hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x w ×
      hX₁.morseBrokenTrajectorySpace c₁ w r)} (hU : U ∈ 𝓝 q)
    {S : Set (hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x r)}
    (hUS : hX₀.morseContinuationSpaceTargetComp (.id M) hX₁ hf₁ hc₁ x w r '' U ⊆ Subtype.val '' S) :
    S ∈ 𝓝[Subtype.val ⁻¹' range (hX₀.morseContinuationSpaceTargetComp (.id M) hX₁ hf₁ hc₁ x w r)]
      v := by
  have hmem := morseContinuationSpaceTargetComp_mem_morseContinuationSpaceBoundary (p := (x : M))
    (hX₀ := hX₀) (φ := .id M) (hX₁ := hX₁) (hf₁ := hf₁) (c₀ := c₀) hc₁
    (hdense₁ w r)
  have hg := (isEmbedding_morseContinuationSpaceTargetComp (φ := .id M) hc₁ (x : M) w r).codRestrict
    _ hmem
  have hrange : range (codRestrict _ _ hmem) =
      Subtype.val ⁻¹' range (hX₀.morseContinuationSpaceTargetComp (.id M) hX₁ hf₁ hc₁ x w r) := by
    ext p
    exact ⟨fun ⟨q', hq'⟩ ↦ ⟨q', congrArg Subtype.val hq'⟩, fun ⟨q', hq'⟩ ↦ ⟨q', Subtype.ext hq'⟩⟩
  have hgq : codRestrict _ _ hmem q = v := Subtype.ext hq
  rw [← hrange, ← hgq]
  refine Filter.mem_of_superset (hg.isInducing.image_mem_nhdsWithin hU) ?_
  rintro _ ⟨q', hq', rfl⟩
  obtain ⟨p, hp, hpq⟩ := hUS ⟨q', hq', rfl⟩
  obtain rfl : p = codRestrict _ _ hmem q' := Subtype.ext hpq
  exact hp

include h₀ h₁ hf₀ hdense₀ hdense₁ in
/-- **A neighbourhood of a point of `∂N(x, r)` read on the faces through it.** If `v` lies on no
face at the source of a critical point outside `T₀` and on no face at the target of a critical
point outside `T₁`, a set that is a neighbourhood of `v` within each face of `T₀` and of `T₁` is a
neighbourhood of `v`: the other faces are closed, and with these they cover the boundary. -/
private theorem mem_nhds_of_mem_nhdsWithin_faces [Countable ι] {x : criticalPoints 𝓘(ℝ, E) f₀}
    {r : criticalPoints 𝓘(ℝ, E) f₁} (T₀ : Set (criticalPoints 𝓘(ℝ, E) f₀))
    (T₁ : Set (criticalPoints 𝓘(ℝ, E) f₁))
    {v : hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x r}
    (hv₀ : ∀ z ∉ T₀,
      (v : hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x r) ∉
        range (hX₀.morseContinuationSpaceSourceComp (.id M) hX₁ hf₁ hc₀ x z r))
    (hv₁ : ∀ w ∉ T₁,
      (v : hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x r) ∉
        range (hX₀.morseContinuationSpaceTargetComp (.id M) hX₁ hf₁ hc₁ x w r))
    {S : Set (hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x r)}
    (hS₀ : ∀ z ∈ T₀, S ∈
      𝓝[Subtype.val ⁻¹' range (hX₀.morseContinuationSpaceSourceComp (.id M) hX₁ hf₁ hc₀ x z r)] v)
    (hS₁ : ∀ w ∈ T₁, S ∈
      𝓝[Subtype.val ⁻¹' range (hX₀.morseContinuationSpaceTargetComp (.id M) hX₁ hf₁ hc₁ x w r)] v) :
    S ∈ 𝓝 v := by
  have := hf₀.finite_criticalPoints.to_subtype
  have := hf₁.finite_criticalPoints.to_subtype
  -- The faces outside `T₀` and `T₁` form a closed set missing `v`.
  set C : Set (hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x r) := Subtype.val ⁻¹'
    ((⋃ z ∈ T₀ᶜ, range (hX₀.morseContinuationSpaceSourceComp (.id M) hX₁ hf₁ hc₀ x z r)) ∪
      ⋃ w ∈ T₁ᶜ, range (hX₀.morseContinuationSpaceTargetComp (.id M) hX₁ hf₁ hc₁ x w r))
  have hC : IsClosed C := (((toFinite _).isClosed_biUnion fun z _ ↦
      IsMorseSmale.isClosed_range_morseContinuationSpaceSourceComp hc₀ hc₁ h₀ h₁ hf₀ x z r).union
    ((toFinite _).isClosed_biUnion fun w _ ↦
      IsMorseSmale.isClosed_range_morseContinuationSpaceTargetComp hc₀ hc₁ h₀ h₁ hf₀ x w
        r)).preimage continuous_subtypeVal
  have hvC : v ∉ C := by
    rintro (hv | hv)
    · obtain ⟨z, hz, hvz⟩ := mem_iUnion₂.1 hv
      exact hv₀ z hz hvz
    · obtain ⟨w, hw, hvw⟩ := mem_iUnion₂.1 hv
      exact hv₁ w hw hvw
  -- Every boundary point lies on a face, so off `C` it lies on a face of `T₀` or of `T₁`.
  have hcov : Cᶜ ⊆ (⋃ z ∈ T₀, Subtype.val ⁻¹'
      range (hX₀.morseContinuationSpaceSourceComp (.id M) hX₁ hf₁ hc₀ x z r)) ∪
      ⋃ w ∈ T₁, Subtype.val ⁻¹'
        range (hX₀.morseContinuationSpaceTargetComp (.id M) hX₁ hf₁ hc₁ x w r) := by
    intro p hp
    rcases (morseContinuationSpaceBoundary_eq_iUnion_range hc₀ hc₁ x r (hdense₀ x)
      (hdense₁ · r)).subset p.property with hp' | hp'
    · obtain ⟨z, hz⟩ := mem_iUnion.1 hp'
      by_cases hzT : z ∈ T₀
      · exact Or.inl (mem_iUnion₂.2 ⟨z, hzT, hz⟩)
      · exact absurd (Or.inl (mem_iUnion₂.2 ⟨z, hzT, hz⟩)) hp
    · obtain ⟨w, hw⟩ := mem_iUnion.1 hp'
      by_cases hwT : w ∈ T₁
      · exact Or.inr (mem_iUnion₂.2 ⟨w, hwT, hw⟩)
      · exact absurd (Or.inr (mem_iUnion₂.2 ⟨w, hwT, hw⟩)) hp
  rw [← nhdsWithin_eq_nhds.2 (hC.isOpen_compl.mem_nhds hvC)]
  refine nhdsWithin_mono v hcov ?_
  rw [nhdsWithin_union, nhdsWithin_biUnion (toFinite T₀), nhdsWithin_biUnion (toFinite T₁)]
  exact Filter.mem_sup.2 ⟨Filter.mem_iSup.2 fun z ↦ Filter.mem_iSup.2 (hS₀ z),
    Filter.mem_iSup.2 fun w ↦ Filter.mem_iSup.2 (hS₁ w)⟩

include h h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ in
/-- **A chart at a corner broken twice at the source.** The arcs in the faces of the two breaks,
along the collars of the boundaries of `N(z, r)` and of `L₀(x, z₂)`, form a chart of `∂N(x, r)` at
the corner. -/
private theorem exists_openPartialHomeomorph_source_source [Countable ι]
    {x z z₂ : criticalPoints 𝓘(ℝ, E) f₀} {r : criticalPoints 𝓘(ℝ, E) f₁}
    (hx : Iio (f₀ x) ⊆ closure (range c₀)) (hr : Ioi (f₁ r) ⊆ closure (range c₁))
    (hxz : manifoldMorseIndex 𝓘(ℝ, E) f₀ x = manifoldMorseIndex 𝓘(ℝ, E) f₀ z + 1)
    (hzz₂ : manifoldMorseIndex 𝓘(ℝ, E) f₀ z = manifoldMorseIndex 𝓘(ℝ, E) f₀ z₂ + 1)
    (hz₂r : manifoldMorseIndex 𝓘(ℝ, E) f₀ z₂ = manifoldMorseIndex 𝓘(ℝ, E) f₁ r)
    {a : hX₀.morseBrokenTrajectorySpace c₀ x z} {a' : hX₀.morseBrokenTrajectorySpace c₀ z z₂}
    (ha : a ∉ hX₀.morseBrokenTrajectorySpaceBoundary c₀ x z)
    (ha' : a' ∉ hX₀.morseBrokenTrajectorySpaceBoundary c₀ z z₂)
    (n : hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ z₂ r)
    {v : hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x r}
    (hv : hX₀.morseContinuationSpaceSourceComp (.id M) hX₁ hf₁ hc₀ x z r
      (a, hX₀.morseContinuationSpaceSourceComp (.id M) hX₁ hf₁ hc₀ z z₂ r (a', n)) = v) :
    ∃ e : OpenPartialHomeomorph (hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x r) ℝ,
      v ∈ e.source := by
  have := h₀.finite_morseBrokenTrajectorySpace_of_eq_add_one hf₀ (c := c₀) hxz
  have := h.finite_morseContinuationSpace h₀ h₁ hf₀ (hf₁ := hf₁) (c₀ := c₀) (c₁ := c₁) hz₂r.le
  have hassoc := morseContinuationSpaceSourceComp_assoc hX₀ (.id M) hX₁ hf₁ hc₀ x z z₂ r a a' n
  obtain ⟨α, hαc, hα0, hαi, hα₁, hαo, O₁, hO₁, hu₁, hαO⟩ :=
    exists_arc_source_snd h h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ (r := r) hxz (by omega)
      ((Iio_subset_Iio (hX₀.value_lt_of_mem_morseBrokenTrajectorySpace a.property).le).trans hx) hr
      ha (morseContinuationSpaceSourceComp_mem_morseContinuationSpaceBoundary hc₀ (hdense₀ z z₂) _)
  obtain ⟨β, hβc, hβ0, hβi, hβ₁, hβo, O₂, hO₂, hu₂, hβO⟩ :=
    exists_arc_source_fst h h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ (x := x) (by omega) hz₂r
      (hX₀.morseBrokenTrajectorySpaceComp_mem_morseBrokenTrajectorySpaceBoundary hc₀ hdense₀ x z z₂
        (a, a')) n
  have hα0' : α 0 = v := Subtype.ext (hα0.trans hv)
  have hβ0' : β 0 = v := Subtype.ext (hβ0.trans (hassoc.trans hv))
  have hzz₂' : z ≠ z₂ := fun he ↦ by rw [he] at hzz₂; omega
  -- Away from the corner the arcs are broken exactly once, at `z` and at `z₂`, so they do not
  -- meet.
  have hαβ : ∀ s ∈ Ioc (0 : ℝ) (1 / 2), ∀ t ∈ Ioc (0 : ℝ) (1 / 2), α s ≠ β t := fun s hs t ht hst ↦
    disjoint_left.1 (disjoint_range_morseContinuationSpaceSourceComp_image hc₀ hdense₀ hzz₂')
      (image_subset_range _ _ (hα₁ s hs)) (congrArg Subtype.val hst ▸ hβ₁ t ht)
  obtain ⟨hF₁, hF₀⟩ :=
    faces_of_source_source h h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ hxz hzz₂ hz₂r ha ha' n
  -- Together the arcs contain a neighbourhood of the corner.
  have hn : α '' Ico 0 (1 / 2) ∪ β '' Ico 0 (1 / 2) ∈ 𝓝 (α 0) := by
    rw [hα0']
    refine mem_nhds_of_mem_nhdsWithin_faces h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ {z, z₂} ∅
      (fun z' hz' ⟨q, hq⟩ ↦ hz' (hF₀ z' q (hq.trans hv.symm)))
      (fun w _ ⟨q, hq⟩ ↦ hF₁ w q (hq.trans hv.symm)) ?_ fun w hw ↦ absurd hw (notMem_empty w)
    rintro z' (rfl | rfl)
    · exact mem_nhdsWithin_source hc₀ hdense₀ hv
        (prod_mem_nhds ((isOpen_discrete {a}).mem_nhds rfl) (hO₁.mem_nhds hu₁))
        (hαO.trans (image_mono subset_union_left))
    · exact mem_nhdsWithin_source hc₀ hdense₀ (hassoc.trans hv)
        (prod_mem_nhds (hO₂.mem_nhds hu₂) ((isOpen_discrete {n}).mem_nhds rfl))
        (hβO.trans (image_mono subset_union_right))
  obtain ⟨e, he⟩ := exists_openPartialHomeomorph_real_mem_source_of_arcs hαc hβc
    (hβ0'.trans hα0'.symm) hαi hβi hαβ hαo hβo hn
  exact ⟨e, hα0' ▸ he⟩

include h h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ in
/-- **A chart at a corner broken once at the source and once at the target.** The arcs in the face
at the source and in the face at the target, along the collars of the boundaries of `N(z, r)` and
of `N(x, w)`, form a chart of `∂N(x, r)` at the corner. -/
private theorem exists_openPartialHomeomorph_source_target [Countable ι]
    {x z : criticalPoints 𝓘(ℝ, E) f₀} {w r : criticalPoints 𝓘(ℝ, E) f₁}
    (hx : Iio (f₀ x) ⊆ closure (range c₀)) (hr : Ioi (f₁ r) ⊆ closure (range c₁))
    (hxz : manifoldMorseIndex 𝓘(ℝ, E) f₀ x = manifoldMorseIndex 𝓘(ℝ, E) f₀ z + 1)
    (hzw : manifoldMorseIndex 𝓘(ℝ, E) f₀ z = manifoldMorseIndex 𝓘(ℝ, E) f₁ w)
    (hwr : manifoldMorseIndex 𝓘(ℝ, E) f₁ w = manifoldMorseIndex 𝓘(ℝ, E) f₁ r + 1)
    {a : hX₀.morseBrokenTrajectorySpace c₀ x z}
    (ha : a ∉ hX₀.morseBrokenTrajectorySpaceBoundary c₀ x z)
    (n : hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ z w)
    {b : hX₁.morseBrokenTrajectorySpace c₁ w r}
    (hb : b ∉ hX₁.morseBrokenTrajectorySpaceBoundary c₁ w r)
    {v : hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x r}
    (hv : hX₀.morseContinuationSpaceSourceComp (.id M) hX₁ hf₁ hc₀ x z r
      (a, hX₀.morseContinuationSpaceTargetComp (.id M) hX₁ hf₁ hc₁ z w r (n, b)) = v) :
    ∃ e : OpenPartialHomeomorph (hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x r) ℝ,
      v ∈ e.source := by
  have := h₀.finite_morseBrokenTrajectorySpace_of_eq_add_one hf₀ (c := c₀) hxz
  have := h₁.finite_morseBrokenTrajectorySpace_of_eq_add_one hf₁ (c := c₁) hwr
  have hcomm :=
    morseContinuationSpaceTargetComp_sourceComp hX₀ (.id M) hX₁ hf₁ hc₀ hc₁ x z w r a n b
  obtain ⟨α, hαc, hα0, hαi, hα₁, hαo, O₁, hO₁, hu₁, hαO⟩ :=
    exists_arc_source_snd h h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ (r := r) hxz (by omega)
      ((Iio_subset_Iio (hX₀.value_lt_of_mem_morseBrokenTrajectorySpace a.property).le).trans hx) hr
      ha (morseContinuationSpaceTargetComp_mem_morseContinuationSpaceBoundary hc₁ (hdense₁ w r) _)
  obtain ⟨β, hβc, hβ0, hβi, hβ₁, hβo, O₂, hO₂, hu₂, hβO⟩ :=
    exists_arc_target_fst h h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ (x := x) (by omega) hwr hx
      ((Ioi_subset_Ioi (hX₁.value_lt_of_mem_morseBrokenTrajectorySpace b.property).le).trans hr)
      (morseContinuationSpaceSourceComp_mem_morseContinuationSpaceBoundary hc₀ (hdense₀ x z) _) hb
  have hα0' : α 0 = v := Subtype.ext (hα0.trans hv)
  have hβ0' : β 0 = v := Subtype.ext (hβ0.trans (hcomm.trans hv))
  -- Away from the corner the arcs are broken exactly once, at the source and at the target, so
  -- they do not meet.
  have hαβ : ∀ s ∈ Ioc (0 : ℝ) (1 / 2), ∀ t ∈ Ioc (0 : ℝ) (1 / 2), α s ≠ β t := fun s hs t ht hst ↦
    disjoint_left.1 (disjoint_range_morseContinuationSpaceSourceComp_image_targetComp hc₀ hc₁
      (hdense₀ x z)) (image_subset_range _ _ (hα₁ s hs))
      (image_mono (prod_mono subset_rfl (subset_univ _)) (congrArg Subtype.val hst ▸ hβ₁ t ht))
  obtain ⟨hF₀, hF₁⟩ :=
    faces_of_source_target h h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ hxz hzw hwr ha n hb
  -- Together the arcs contain a neighbourhood of the corner.
  have hn : α '' Ico 0 (1 / 2) ∪ β '' Ico 0 (1 / 2) ∈ 𝓝 (α 0) := by
    rw [hα0']
    refine mem_nhds_of_mem_nhdsWithin_faces h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ {z} {w}
      (fun z' hz' ⟨q, hq⟩ ↦ hz' (hF₀ z' q (hq.trans hv.symm)))
      (fun w' hw' ⟨q, hq⟩ ↦ hw' (hF₁ w' q (hq.trans hv.symm))) ?_ ?_
    · rintro z' rfl
      exact mem_nhdsWithin_source hc₀ hdense₀ hv
        (prod_mem_nhds ((isOpen_discrete {a}).mem_nhds rfl) (hO₁.mem_nhds hu₁))
        (hαO.trans (image_mono subset_union_left))
    · rintro w' rfl
      exact mem_nhdsWithin_target hc₁ hdense₁ (hcomm.trans hv)
        (prod_mem_nhds (hO₂.mem_nhds hu₂) ((isOpen_discrete {b}).mem_nhds rfl))
        (hβO.trans (image_mono subset_union_right))
  obtain ⟨e, he⟩ := exists_openPartialHomeomorph_real_mem_source_of_arcs hαc hβc
    (hβ0'.trans hα0'.symm) hαi hβi hαβ hαo hβo hn
  exact ⟨e, hα0' ▸ he⟩

include h h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ in
/-- **A chart at a corner broken twice at the target.** The arcs in the faces of the two breaks,
along the collars of the boundaries of `N(x, w₁)` and of `L₁(w₂, r)`, form a chart of `∂N(x, r)` at
the corner. -/
private theorem exists_openPartialHomeomorph_target_target [Countable ι]
    {x : criticalPoints 𝓘(ℝ, E) f₀} {w₂ w₁ r : criticalPoints 𝓘(ℝ, E) f₁}
    (hx : Iio (f₀ x) ⊆ closure (range c₀)) (hr : Ioi (f₁ r) ⊆ closure (range c₁))
    (hxw₂ : manifoldMorseIndex 𝓘(ℝ, E) f₀ x = manifoldMorseIndex 𝓘(ℝ, E) f₁ w₂)
    (hw₂w₁ : manifoldMorseIndex 𝓘(ℝ, E) f₁ w₂ = manifoldMorseIndex 𝓘(ℝ, E) f₁ w₁ + 1)
    (hw₁r : manifoldMorseIndex 𝓘(ℝ, E) f₁ w₁ = manifoldMorseIndex 𝓘(ℝ, E) f₁ r + 1)
    (n : hX₀.morseContinuationSpace (.id M) hX₁ hf₁ c₀ c₁ x w₂)
    {b' : hX₁.morseBrokenTrajectorySpace c₁ w₂ w₁} {b : hX₁.morseBrokenTrajectorySpace c₁ w₁ r}
    (hb' : b' ∉ hX₁.morseBrokenTrajectorySpaceBoundary c₁ w₂ w₁)
    (hb : b ∉ hX₁.morseBrokenTrajectorySpaceBoundary c₁ w₁ r)
    {v : hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x r}
    (hv : hX₀.morseContinuationSpaceTargetComp (.id M) hX₁ hf₁ hc₁ x w₁ r
      (hX₀.morseContinuationSpaceTargetComp (.id M) hX₁ hf₁ hc₁ x w₂ w₁ (n, b'), b) = v) :
    ∃ e : OpenPartialHomeomorph (hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x r) ℝ,
      v ∈ e.source := by
  have := h₁.finite_morseBrokenTrajectorySpace_of_eq_add_one hf₁ (c := c₁) hw₁r
  have := h.finite_morseContinuationSpace h₀ h₁ hf₀ (hf₁ := hf₁) (c₀ := c₀) (c₁ := c₁) hxw₂.le
  have hassoc := morseContinuationSpaceTargetComp_assoc hX₀ (.id M) hX₁ hf₁ hc₁ x w₂ w₁ r n b' b
  obtain ⟨α, hαc, hα0, hαi, hα₁, hαo, O₁, hO₁, hu₁, hαO⟩ :=
    exists_arc_target_fst h h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ (x := x) (by omega) hw₁r hx
      ((Ioi_subset_Ioi (hX₁.value_lt_of_mem_morseBrokenTrajectorySpace b.property).le).trans hr)
      (morseContinuationSpaceTargetComp_mem_morseContinuationSpaceBoundary hc₁ (hdense₁ w₂ w₁) _) hb
  obtain ⟨β, hβc, hβ0, hβi, hβ₁, hβo, O₂, hO₂, hu₂, hβO⟩ :=
    exists_arc_target_snd h h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ (r := r) hxw₂ (by omega) n
      (hX₁.morseBrokenTrajectorySpaceComp_mem_morseBrokenTrajectorySpaceBoundary hc₁ hdense₁ w₂ w₁ r
        (b', b))
  have hα0' : α 0 = v := Subtype.ext (hα0.trans hv)
  have hβ0' : β 0 = v := Subtype.ext (hβ0.trans (hassoc.symm.trans hv))
  have hw₁₂ : w₁ ≠ w₂ := fun he ↦ by rw [he] at hw₂w₁; omega
  -- Away from the corner the arcs are broken exactly once, at `w₁` and at `w₂`, so they do not
  -- meet.
  have hαβ : ∀ s ∈ Ioc (0 : ℝ) (1 / 2), ∀ t ∈ Ioc (0 : ℝ) (1 / 2), α s ≠ β t := fun s hs t ht hst ↦
    disjoint_left.1 (disjoint_range_morseContinuationSpaceTargetComp_image hc₁ hdense₁ hw₁₂)
      (image_subset_range _ _ (hα₁ s hs)) (congrArg Subtype.val hst ▸ hβ₁ t ht)
  obtain ⟨hF₀, hF₁⟩ :=
    faces_of_target_target h h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ hxw₂ hw₂w₁ hw₁r n hb' hb
  -- Together the arcs contain a neighbourhood of the corner.
  have hn : α '' Ico 0 (1 / 2) ∪ β '' Ico 0 (1 / 2) ∈ 𝓝 (α 0) := by
    rw [hα0']
    refine mem_nhds_of_mem_nhdsWithin_faces h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ ∅ {w₁, w₂}
      (fun z _ ⟨q, hq⟩ ↦ hF₀ z q (hq.trans hv.symm))
      (fun w' hw' ⟨q, hq⟩ ↦ hw' (hF₁ w' q (hq.trans hv.symm)))
      (fun z hz ↦ absurd hz (notMem_empty z)) ?_
    rintro w' (rfl | rfl)
    · exact mem_nhdsWithin_target hc₁ hdense₁ hv
        (prod_mem_nhds (hO₁.mem_nhds hu₁) ((isOpen_discrete {b}).mem_nhds rfl))
        (hαO.trans (image_mono subset_union_left))
    · exact mem_nhdsWithin_target hc₁ hdense₁ (hassoc.symm.trans hv)
        (prod_mem_nhds ((isOpen_discrete {n}).mem_nhds rfl) (hO₂.mem_nhds hu₂))
        (hβO.trans (image_mono subset_union_right))
  obtain ⟨e, he⟩ := exists_openPartialHomeomorph_real_mem_source_of_arcs hαc hβc
    (hβ0'.trans hα0'.symm) hαi hβi hαβ hαo hβo hn
  exact ⟨e, hα0' ▸ he⟩

include h h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ in
/-- **A chart at every corner in dimension two.** For `ind x = ind r + 2`, a configuration of
`∂N(x, r)` that is not broken exactly once is a corner of one of the three kinds
(`exists_eq_of_notMem_morseContinuationSpaceFaceInterior`), and the arcs of the two faces through it
form a chart. -/
private theorem exists_openPartialHomeomorph_of_notMem_morseContinuationSpaceFaceInterior
    [Countable ι] {x : criticalPoints 𝓘(ℝ, E) f₀} {r : criticalPoints 𝓘(ℝ, E) f₁}
    (hx : Iio (f₀ x) ⊆ closure (range c₀)) (hr : Ioi (f₁ r) ⊆ closure (range c₁))
    (hxr : manifoldMorseIndex 𝓘(ℝ, E) f₀ x = manifoldMorseIndex 𝓘(ℝ, E) f₁ r + 2)
    {v : hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x r}
    (hv : v ∉ hX₀.morseContinuationSpaceFaceInterior (.id M) hX₁ hf₁ c₀ c₁ hc₀ hc₁ x r) :
    ∃ e : OpenPartialHomeomorph (hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x r) ℝ,
      v ∈ e.source := by
  rcases exists_eq_of_notMem_morseContinuationSpaceFaceInterior h h₀ h₁ hf₀ hc₀ hc₁ hxr hv with
    ⟨z, z₂, a, a', n, hxz, hzz₂, hz₂r, ha, ha', hv⟩ |
    ⟨z, w, a, n, b, hxz, hzw, hwr, ha, hb, hv⟩ |
    ⟨w₂, w₁, n, b', b, hxw₂, hw₂w₁, hw₁r, hb', hb, hv⟩
  · exact exists_openPartialHomeomorph_source_source h h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ hx hr
      hxz hzz₂ hz₂r ha ha' n hv
  · exact exists_openPartialHomeomorph_source_target h h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ hx hr
      hxz hzw hwr ha n hb hv
  · exact exists_openPartialHomeomorph_target_target h h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ hx hr
      hxw₂ hw₂w₁ hw₁r n hb' hb hv

/-! #### The boundary is a manifold -/

include h h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ in
/-- **In dimension at most two, the boundary of a continuation space along the identity is a
manifold.** Let `X₀` and `X₁` be Morse–Smale pseudo-gradients of Morse functions `f₀` and `f₁`
forming a Morse–Smale pair, and record configurations on countably many levels, none of which is a
critical value, dense between any two critical values, below `f₀ x` and above `f₁ r`.
If `ind x ≤ ind r + 2`, the boundary `∂N(x, r)` of the continuation space along the identity is a
topological manifold modelled on `ℝᵈ`, `d + ind r + 1 = ind x`. In dimension one it is a finite
set of points. In dimension two it is a one-dimensional manifold, also at the configurations broken
twice, where two faces meet. When `ind x ≤ ind r` it is empty, and every `d` serves. -/
theorem nonempty_chartedSpace_morseContinuationSpaceBoundary [Countable ι]
    {x : criticalPoints 𝓘(ℝ, E) f₀} {r : criticalPoints 𝓘(ℝ, E) f₁} {d : ℕ}
    (hx : Iio (f₀ x) ⊆ closure (range c₀)) (hr : Ioi (f₁ r) ⊆ closure (range c₁))
    (hxr : manifoldMorseIndex 𝓘(ℝ, E) f₀ x ≤ manifoldMorseIndex 𝓘(ℝ, E) f₁ r + 2)
    (hd : manifoldMorseIndex 𝓘(ℝ, E) f₁ r < manifoldMorseIndex 𝓘(ℝ, E) f₀ x →
      d + manifoldMorseIndex 𝓘(ℝ, E) f₁ r + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₀ x) :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin d))
      (hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x r)) := by
  rcases le_or_gt (manifoldMorseIndex 𝓘(ℝ, E) f₀ x) (manifoldMorseIndex 𝓘(ℝ, E) f₁ r)
    with hle | hlt
  · -- No configuration is broken.
    have : IsEmpty (hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x r) := by
      rw [h.morseContinuationSpaceBoundary_eq_empty h₀ h₁ hf₀ hle]
      infer_instance
    exact ⟨ChartedSpace.empty _ _⟩
  have hd' := hd hlt
  rcases (by omega : manifoldMorseIndex 𝓘(ℝ, E) f₀ x = manifoldMorseIndex 𝓘(ℝ, E) f₁ r + 1 ∨
    manifoldMorseIndex 𝓘(ℝ, E) f₀ x = manifoldMorseIndex 𝓘(ℝ, E) f₁ r + 2) with h₁' | h₂'
  · -- In dimension one the boundary is finite, hence discrete.
    obtain rfl : d = 0 := by omega
    have := (h.finite_morseContinuationSpaceBoundary h₀ h₁ hf₀ (hf₁ := hf₁) hc₀ hc₁ hdense₀ hdense₁
      h₁'.le).to_subtype
    exact ⟨ChartedSpace.ofDiscreteTopology⟩
  -- In dimension two, chart the configurations broken once by the charts of their open subspace,
  -- and the corners by the arcs of the two faces through them.
  obtain rfl : d = 1 := by omega
  obtain ⟨C⟩ := IsMorseSmale.nonempty_chartedSpace_morseContinuationSpaceFaceInterior (φ := .id M)
    hc₀ hc₁ h₀ h₁ hf₀ hdense₀ hdense₁ (isMorseSmaleMap_id_iff.2 h) contMDiff_id (x := x) (r := r)
    (d := 1)
    fun _ ↦ by omega
  have hU := (IsMorseSmale.isOpen_morseContinuationSpaceFaceInterior (φ := .id M) (hf₁ := hf₁) hc₀
    hc₁ h₀ h₁ hf₀ hdense₀ hdense₁ x r).isOpenEmbedding_subtypeVal
  let e₁ : ℝ ≃ₜ EuclideanSpace ℝ (Fin 1) :=
    (PiLp.equivOfUnique 2 ℝ fun _ : Fin 1 ↦ ℝ).symm.toHomeomorph
  have hchart (p : hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x r) :
      ∃ e : OpenPartialHomeomorph (hX₀.morseContinuationSpaceBoundary (.id M) hX₁ hf₁ c₀ c₁ x r)
        (EuclideanSpace ℝ (Fin 1)), p ∈ e.source := by
    by_cases hp : p ∈ hX₀.morseContinuationSpaceFaceInterior (.id M) hX₁ hf₁ c₀ c₁ hc₀ hc₁ x r
    · exact ⟨(chartAt (EuclideanSpace ℝ (Fin 1)) (⟨p, hp⟩ :
        hX₀.morseContinuationSpaceFaceInterior (.id M) hX₁ hf₁ c₀ c₁ hc₀ hc₁ x
          r)).lift_openEmbedding hU, ⟨⟨p, hp⟩, mem_chart_source _ _, rfl⟩⟩
    obtain ⟨e, he⟩ := exists_openPartialHomeomorph_of_notMem_morseContinuationSpaceFaceInterior h h₀
      h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ hx hr h₂' hp
    exact ⟨e.trans e₁.toOpenPartialHomeomorph, by simpa using he⟩
  choose e he using hchart
  exact ⟨{
    atlas := range e
    chartAt := e
    mem_chart_source := he
    chart_mem_atlas := mem_range_self }⟩

end IsMorseSmalePair

end Identity

end IsAdaptedPseudoGradient

end TauCeti
