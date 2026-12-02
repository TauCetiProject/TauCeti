/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Stable.Broken.Opposite
public import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell

/-!
# Spaces of broken continuation trajectories of a pair of pseudo-gradients

Let `f₀` and `f₁` be smooth functions on a compact boundaryless manifold `M`, `f₁` Morse, with
adapted pseudo-gradients `X₀` and `X₁`. For the pair `(X₀, X₁)` transported by the transition
diffeomorphism of a continuation, the continuation trajectories from a critical point `p` of `f₀`
to a critical point `r` of `f₁` are the points of `W^u_{X₀}(p) ∩ W^s_{X₁}(r)`
(`TauCeti.IsContinuationField.eventually_morseContinuationSlice_eq_preimage_mpullback`). This file
constructs, in every dimension, spaces of broken continuation trajectories whose unbroken parts are
these intersections, compact for Morse–Smale pseudo-gradients, with the composition maps of the
spaces of a continuation chain system (`TauCeti.ContinuationChainSystem`).

A point `y` of `W^u_{X₀}(p) ∩ W^s_{X₁}(r)` is the common end of a half-trajectory of `X₀` leaving
`p` and of a half-trajectory of `X₁` arriving at `r`. The latter is a half-trajectory of `-X₁`
leaving `r`, a point of the unstable manifold of `r` for `-X₁`, which is adapted to `-f₁`
(`TauCeti.IsAdaptedPseudoGradient.neg`). Both are compactified by their Latour cells
(`TauCeti.IsAdaptedPseudoGradient.morseLatourCell`), the spaces of broken half-trajectories. So
the **continuation space** from `p` to `r`
(`TauCeti.IsAdaptedPseudoGradient.morseContinuationSpace`) is the fibre product

`N(p, r) = Ū_{X₀}(p) ×_M Ū_{-X₁}(r)`

of the Latour cell of `p` for `X₀`, recorded on levels `c₀` of `f₀`, and the Latour cell of `r`
for `-X₁`, recorded on the levels `-c₁` of `-f₁`, over their ends: a broken half-trajectory of
`X₀` leaving `p` and a broken half-trajectory of `X₁` arriving at `r`, with the same end. Its
unbroken part, where neither half-trajectory is broken, is a copy of `W^u_{X₀}(p) ∩ W^s_{X₁}(r)`
(`TauCeti.IsAdaptedPseudoGradient.exists_homeomorph_compl_morseContinuationSpaceBoundary`). When
`X₀` and `X₁` are Morse–Smale, it is compact
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.compactSpace_morseContinuationSpace`).

The broken configurations are of two kinds. Breaking at the source, a broken trajectory of `X₀`
from `p` to a critical point `a` followed by a configuration from `a` to `r` is a configuration
from `p` to `r`, through the composition maps of the Latour cells of `X₀`
(`TauCeti.IsAdaptedPseudoGradient.morseContinuationSpaceSourceComp`). Breaking at the target, a
configuration from `p` to a critical point `b` of `f₁` followed by a broken trajectory of `X₁`
from `b` to `r` is a configuration from `p` to `r`: read backwards, the trajectory of `X₁` is a
broken trajectory of `-X₁` from `r` to `b`
(`TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectorySpaceNegHomeomorph`), which is put in front
of the half-trajectory of `-X₁` leaving `b` by the composition maps of the Latour cells of `-X₁`
(`TauCeti.IsAdaptedPseudoGradient.morseContinuationSpaceTargetComp`). These are the maps `κ` and
`κ'` of a continuation chain system between the trajectory spaces of `X₀` and of `X₁`:

* `κ (ι (a, b), d) = κ (a, κ (b, d))`
  (`TauCeti.IsAdaptedPseudoGradient.morseContinuationSpaceSourceComp_assoc`);
* `κ' (κ (a, b), d) = κ (a, κ' (b, d))`
  (`TauCeti.IsAdaptedPseudoGradient.morseContinuationSpaceTargetComp_sourceComp`);
* `κ' (κ' (a, b), d) = κ' (a, ι' (b, d))`
  (`TauCeti.IsAdaptedPseudoGradient.morseContinuationSpaceTargetComp_assoc`),

the associativity hypotheses `hκ`, `hκκ'` and `hκ'` of
`TauCeti.cubicalChainDifferential_continuationChainSum`. When the levels avoid the critical values
and are dense between them, the **boundary** of `N(p, r)`, the configurations with a broken
half-trajectory (`TauCeti.IsAdaptedPseudoGradient.morseContinuationSpaceBoundary`), is exactly the
union of the images of the two kinds of composition maps
(`TauCeti.IsAdaptedPseudoGradient.morseContinuationSpaceBoundary_eq_iUnion_range`).

## Main definitions

* `TauCeti.IsAdaptedPseudoGradient.morseContinuationSpace`: the space of broken continuation
  trajectories from `p` to `r`.
* `TauCeti.IsAdaptedPseudoGradient.morseContinuationSpaceBoundary`: its broken configurations.
* `TauCeti.IsAdaptedPseudoGradient.morseContinuationSpaceSourceComp`,
  `TauCeti.IsAdaptedPseudoGradient.morseContinuationSpaceTargetComp`: the composition maps,
  breaking at the source and at the target.

## Main results

* `TauCeti.IsAdaptedPseudoGradient.morseContinuationSpaceSourceComp_assoc`,
  `TauCeti.IsAdaptedPseudoGradient.morseContinuationSpaceTargetComp_sourceComp`,
  `TauCeti.IsAdaptedPseudoGradient.morseContinuationSpaceTargetComp_assoc`: the composition maps
  are associative.
* `TauCeti.IsAdaptedPseudoGradient.morseContinuationSpaceBoundary_eq_iUnion_range`: the boundary
  is the union of the images of the composition maps.
* `TauCeti.IsAdaptedPseudoGradient.exists_homeomorph_compl_morseContinuationSpaceBoundary`: the
  unbroken part is a copy of `W^u_{X₀}(p) ∩ W^s_{X₁}(r)`.
* `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.compactSpace_morseContinuationSpace`: for
  Morse–Smale pseudo-gradients the continuation spaces are compact.

## References

* J.-F. Barraud, O. Cornea, *Lagrangian intersections and the Serre spectral sequence*, Ann. of
  Math. 166 (2007), 657–722, Section 2 and Appendix A.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 5 and 6 (the spaces of
  continuation trajectories and their composition maps).
* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §4.1 (continuation maps).
-/

public section

open Function Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f₀ f₁ : M → ℝ} {X₀ X₁ : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*}

namespace IsAdaptedPseudoGradient

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- The levels `-c` avoid the critical values of `-f` when the levels `c` avoid those of `f`. -/
private theorem neg_levels_ne {f : M → ℝ} {c : ι → ℝ}
    (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x) (i : ι)
    (x : criticalPoints 𝓘(ℝ, E) (-f)) : (-c) i ≠ (-f) x :=
  neg_injective.ne (hc i ⟨x, by simpa using x.property⟩)

/-! ### The continuation spaces -/

section Space

variable (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
  (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (c₀ c₁ : ι → ℝ)

/-- **The space of broken continuation trajectories from `p` to `r`**: the pairs of a broken
half-trajectory of `X₀` leaving `p`, recorded on the levels `c₀` of `f₀` (a point of the Latour
cell of `p` for `X₀`), and a broken half-trajectory of `-X₁` leaving `r`, recorded on the levels
`-c₁` of `-f₁` (a point of the Latour cell of `r` for `-X₁`), with the same end. Read backwards,
the second is a broken half-trajectory of `X₁` arriving at `r`. -/
def morseContinuationSpace (p r : M) :
    Set (hX₀.morseLatourCell c₀ p × (hX₁.neg hf₁).morseLatourCell (-c₁) r) :=
  {uv | (uv.1 : M × (c₀ ⁻¹' Iio (f₀ p) → M)).1 = (uv.2 : M × ((-c₁) ⁻¹' Iio ((-f₁) r) → M)).1}

/-- **The boundary of the continuation space from `p` to `r`**: its configurations in which one of
the two half-trajectories is broken, that is, lies in the boundary of its Latour cell. -/
def morseContinuationSpaceBoundary (p r : M) :
    Set (hX₀.morseContinuationSpace hX₁ hf₁ c₀ c₁ p r) :=
  {uv | uv.val.1 ∈ hX₀.morseLatourCellBoundary c₀ p ∨
    uv.val.2 ∈ (hX₁.neg hf₁).morseLatourCellBoundary (-c₁) r}

variable {hX₀ hX₁ hf₁ c₀ c₁}

/-- Membership in a continuation space. -/
@[simp]
theorem mem_morseContinuationSpace {p r : M}
    {uv : hX₀.morseLatourCell c₀ p × (hX₁.neg hf₁).morseLatourCell (-c₁) r} :
    uv ∈ hX₀.morseContinuationSpace hX₁ hf₁ c₀ c₁ p r ↔
      (uv.1 : M × (c₀ ⁻¹' Iio (f₀ p) → M)).1 = (uv.2 : M × ((-c₁) ⁻¹' Iio ((-f₁) r) → M)).1 :=
  Iff.rfl

/-- Membership in the boundary of a continuation space. -/
@[simp]
theorem mem_morseContinuationSpaceBoundary {p r : M}
    {uv : hX₀.morseContinuationSpace hX₁ hf₁ c₀ c₁ p r} :
    uv ∈ hX₀.morseContinuationSpaceBoundary hX₁ hf₁ c₀ c₁ p r ↔
      uv.val.1 ∈ hX₀.morseLatourCellBoundary c₀ p ∨
        uv.val.2 ∈ (hX₁.neg hf₁).morseLatourCellBoundary (-c₁) r :=
  Iff.rfl

/-- **The unbroken configurations.** A configuration lies outside the boundary of the continuation
space exactly when both of its half-trajectories are unbroken: the first records a point of the
unstable manifold of `p` for `X₀`, and the second a point of the unstable manifold of `r` for
`-X₁`. -/
theorem notMem_morseContinuationSpaceBoundary {p r : M}
    {uv : hX₀.morseContinuationSpace hX₁ hf₁ c₀ c₁ p r} :
    uv ∉ hX₀.morseContinuationSpaceBoundary hX₁ hf₁ c₀ c₁ p r ↔
      (uv.val.1 : M × (c₀ ⁻¹' Iio (f₀ p) → M)) ∈
          hX₀.morseUnstableRecords p ((c₀ ⁻¹' Iio (f₀ p)).domRestrict c₀) ∧
        (uv.val.2 : M × ((-c₁) ⁻¹' Iio ((-f₁) r) → M)) ∈
          (hX₁.neg hf₁).morseUnstableRecords r (((-c₁) ⁻¹' Iio ((-f₁) r)).domRestrict (-c₁)) := by
  simp only [mem_morseContinuationSpaceBoundary, mem_morseLatourCellBoundary, not_or, not_not]

/-- **The end of an unbroken configuration from `p` to `r`** lies in the unstable manifold of `p`
for `X₀` and in the stable manifold of `r` for `X₁`. -/
theorem mem_unstableSet_inter_stableSet_of_notMem_morseContinuationSpaceBoundary {p r : M}
    {uv : hX₀.morseContinuationSpace hX₁ hf₁ c₀ c₁ p r}
    (huv : uv ∉ hX₀.morseContinuationSpaceBoundary hX₁ hf₁ c₀ c₁ p r) :
    (uv.val.1 : M × (c₀ ⁻¹' Iio (f₀ p) → M)).1 ∈
      hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r := by
  obtain ⟨h₀, h₁⟩ := notMem_morseContinuationSpaceBoundary.1 huv
  refine ⟨(hX₀.mem_morseUnstableRecords.1 h₀).1, ?_⟩
  rw [hX₁.stableSet_eq_unstableSet_neg hf₁, mem_morseContinuationSpace.1 uv.property]
  exact ((hX₁.neg hf₁).mem_morseUnstableRecords.1 h₁).1

/-- **The unbroken part of a continuation space is `W^u_{X₀}(p) ∩ W^s_{X₁}(r)`.** Reading off the
common end identifies the unbroken configurations from `p` to `r` with the points of the unstable
manifold of `p` for `X₀` that lie in the stable manifold of `r` for `X₁`. -/
theorem exists_homeomorph_compl_morseContinuationSpaceBoundary (p r : M) :
    ∃ Φ : ↥(hX₀.morseContinuationSpaceBoundary hX₁ hf₁ c₀ c₁ p r)ᶜ ≃ₜ
        ↥(hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r),
      ∀ uv, (Φ uv : M) = (uv.val.val.1 : M × (c₀ ⁻¹' Iio (f₀ p) → M)).1 := by
  have hs : hX₁.flow.stableSet r = (hX₁.neg hf₁).flow.unstableSet r :=
    hX₁.stableSet_eq_unstableSet_neg hf₁ r
  -- The records of the points of the two unstable manifolds, at a common end `y`.
  let rec₀ (y : M) : M × (c₀ ⁻¹' Iio (f₀ p) → M) :=
    (y, fun i ↦ hX₀.upperLevelPoint (c₀ i) y)
  let rec₁ (y : M) : M × ((-c₁) ⁻¹' Iio ((-f₁) r) → M) :=
    (y, fun i ↦ (hX₁.neg hf₁).upperLevelPoint ((-c₁) i) y)
  have hrec₀ : ∀ y ∈ hX₀.flow.unstableSet p,
      rec₀ y ∈ hX₀.morseUnstableRecords p ((c₀ ⁻¹' Iio (f₀ p)).domRestrict c₀) :=
    fun y hy ↦ hX₀.mk_mem_morseUnstableRecords hy _
  have hrec₁ : ∀ y ∈ (hX₁.neg hf₁).flow.unstableSet r, rec₁ y ∈
      (hX₁.neg hf₁).morseUnstableRecords r (((-c₁) ⁻¹' Iio ((-f₁) r)).domRestrict (-c₁)) :=
    fun y hy ↦ (hX₁.neg hf₁).mk_mem_morseUnstableRecords hy _
  have hcont₀ : Continuous fun y : ↥(hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r) ↦
      rec₀ (y : M) :=
    continuous_subtypeVal.prodMk (continuous_pi fun i ↦
      (hX₀.continuousOn_upperLevelPoint i.property).comp_continuous continuous_subtypeVal
        fun y ↦ y.property.1)
  have hcont₁ : Continuous fun y : ↥(hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r) ↦
      rec₁ (y : M) :=
    continuous_subtypeVal.prodMk (continuous_pi fun i ↦
      ((hX₁.neg hf₁).continuousOn_upperLevelPoint i.property).comp_continuous
        continuous_subtypeVal fun y ↦ hs ▸ y.property.2)
  -- An unbroken configuration is recorded by the level points of its end.
  have hrec : ∀ uv : ↥(hX₀.morseContinuationSpaceBoundary hX₁ hf₁ c₀ c₁ p r)ᶜ,
      rec₀ (uv.val.val.1 : M × (c₀ ⁻¹' Iio (f₀ p) → M)).1 = uv.val.val.1 ∧
        rec₁ (uv.val.val.1 : M × (c₀ ⁻¹' Iio (f₀ p) → M)).1 = uv.val.val.2 := fun uv ↦ by
    obtain ⟨h₀, h₁⟩ := notMem_morseContinuationSpaceBoundary.1 uv.property
    refine ⟨Prod.ext rfl (funext fun i ↦ ((hX₀.mem_morseUnstableRecords.1 h₀).2 i).symm),
      Prod.ext uv.val.property ?_⟩
    funext i
    rw [((hX₁.neg hf₁).mem_morseUnstableRecords.1 h₁).2 i]
    exact congrArg _ uv.val.property
  exact ⟨
    { toFun uv := ⟨(uv.val.val.1 : M × (c₀ ⁻¹' Iio (f₀ p) → M)).1,
        mem_unstableSet_inter_stableSet_of_notMem_morseContinuationSpaceBoundary uv.property⟩
      invFun y := ⟨⟨(⟨rec₀ y, mem_morseLatourCell.2
          (hX₀.morseUnstableRecords_subset_morseBrokenUnstableRecords (fun i ↦ i.property)
            (hrec₀ y y.property.1))⟩,
        ⟨rec₁ y, mem_morseLatourCell.2
          ((hX₁.neg hf₁).morseUnstableRecords_subset_morseBrokenUnstableRecords
            (fun i ↦ i.property) (hrec₁ y (hs ▸ y.property.2)))⟩), rfl⟩,
        notMem_morseContinuationSpaceBoundary.2 ⟨hrec₀ y y.property.1, hrec₁ y (hs ▸ y.property.2)⟩⟩
      left_inv uv := Subtype.ext (Subtype.ext (Prod.ext (Subtype.ext (hrec uv).1)
        (Subtype.ext (hrec uv).2)))
      right_inv _ := rfl
      continuous_toFun := by fun_prop
      continuous_invFun := (((hcont₀.subtype_mk _).prodMk (hcont₁.subtype_mk _)).subtype_mk
        _).subtype_mk _ }, fun _ ↦ rfl⟩

end Space

/-! ### The composition maps -/

section Comp

variable (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
  (hf₁ : IsMorse 𝓘(ℝ, E) f₁) {c₀ c₁ : ι → ℝ}
  (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₁), c₁ i ≠ f₁ x)

/-- **The composition maps breaking at the source**: a broken trajectory of `X₀` from `x` to `y`,
followed by a configuration from `y` to `r`, concatenated at `y` by the composition maps of the
Latour cells of `X₀`. -/
noncomputable def morseContinuationSpaceSourceComp
    (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x) (x y : criticalPoints 𝓘(ℝ, E) f₀)
    (r : M) :
    C(hX₀.morseBrokenTrajectorySpace c₀ x y × hX₀.morseContinuationSpace hX₁ hf₁ c₀ c₁ y r,
      hX₀.morseContinuationSpace hX₁ hf₁ c₀ c₁ x r) where
  toFun w := ⟨(hX₀.morseLatourCellComp hc₀ x y (w.1, w.2.val.1), w.2.val.2),
    mem_morseContinuationSpace.2 <|
      (congrArg Prod.fst (hX₀.coe_morseLatourCellComp_apply hc₀ x y (w.1, w.2.val.1))).trans
        w.2.property⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact ((hX₀.morseLatourCellComp hc₀ x y).continuous.comp (continuous_fst.prodMk
      (continuous_fst.comp (continuous_subtypeVal.comp continuous_snd)))).prodMk
        (continuous_snd.comp (continuous_subtypeVal.comp continuous_snd))

/-- The configuration underlying a composite breaking at the source: the composite in the Latour
cell of `X₀`, and the unchanged half-trajectory of `-X₁`. -/
@[simp]
theorem coe_morseContinuationSpaceSourceComp_apply (x y : criticalPoints 𝓘(ℝ, E) f₀) (r : M)
    (w : hX₀.morseBrokenTrajectorySpace c₀ x y × hX₀.morseContinuationSpace hX₁ hf₁ c₀ c₁ y r) :
    (hX₀.morseContinuationSpaceSourceComp hX₁ hf₁ hc₀ x y r w).val =
      (hX₀.morseLatourCellComp hc₀ x y (w.1, w.2.val.1), w.2.val.2) :=
  (rfl)

/-- **The composition maps breaking at the target**: a configuration from `p` to `y`, followed by
a broken trajectory of `X₁` from `y` to `z`. Read backwards, the trajectory is a broken trajectory
of `-X₁` from `z` to `y`, put in front of the half-trajectory of `-X₁` leaving `y` by the
composition maps of the Latour cells of `-X₁`. -/
noncomputable def morseContinuationSpaceTargetComp
    (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₁), c₁ i ≠ f₁ x) (p : M)
    (y z : criticalPoints 𝓘(ℝ, E) f₁) :
    C(hX₀.morseContinuationSpace hX₁ hf₁ c₀ c₁ p y × hX₁.morseBrokenTrajectorySpace c₁ y z,
      hX₀.morseContinuationSpace hX₁ hf₁ c₀ c₁ p z) where
  toFun w := ⟨(w.1.val.1, (hX₁.neg hf₁).morseLatourCellComp (neg_levels_ne hc₁)
      (Set.equivOfEq criticalPoints_neg.symm z) (Set.equivOfEq criticalPoints_neg.symm y)
      (hX₁.morseBrokenTrajectorySpaceNegHomeomorph hf₁ c₁ y z w.2, w.1.val.2)),
    mem_morseContinuationSpace.2 <| w.1.property.trans
      (congrArg Prod.fst ((hX₁.neg hf₁).coe_morseLatourCellComp_apply (neg_levels_ne hc₁)
        (Set.equivOfEq criticalPoints_neg.symm z) (Set.equivOfEq criticalPoints_neg.symm y)
        (hX₁.morseBrokenTrajectorySpaceNegHomeomorph hf₁ c₁ y z w.2, w.1.val.2))).symm⟩
  continuous_toFun := by fun_prop

/-- The configuration underlying a composite breaking at the target: the unchanged
half-trajectory of `X₀`, and the composite in the Latour cell of `-X₁` of the backward reading of
the trajectory of `X₁`. The critical points of `-f₁` are those of `f₁`
(`TauCeti.criticalPoints_neg`). Any proof `hc₁'` that the levels `-c₁` avoid the critical
values of `-f₁` may be used. -/
theorem coe_morseContinuationSpaceTargetComp_apply
    (hc₁' : ∀ i (x : criticalPoints 𝓘(ℝ, E) (-f₁)), (-c₁) i ≠ (-f₁) x) (p : M)
    (y z : criticalPoints 𝓘(ℝ, E) f₁)
    (w : hX₀.morseContinuationSpace hX₁ hf₁ c₀ c₁ p y × hX₁.morseBrokenTrajectorySpace c₁ y z) :
    (hX₀.morseContinuationSpaceTargetComp hX₁ hf₁ hc₁ p y z w).val =
      (w.1.val.1, (hX₁.neg hf₁).morseLatourCellComp hc₁'
        (Set.equivOfEq criticalPoints_neg.symm z) (Set.equivOfEq criticalPoints_neg.symm y)
        (hX₁.morseBrokenTrajectorySpaceNegHomeomorph hf₁ c₁ y z w.2, w.1.val.2)) :=
  (rfl)

/-- **The composition maps breaking at the source are associative** with the composition maps of
the trajectory spaces of `X₀`, in the form of the hypothesis `hκ` of
`TauCeti.cubicalChainDifferential_continuationChainSum`. -/
theorem morseContinuationSpaceSourceComp_assoc (x w z : criticalPoints 𝓘(ℝ, E) f₀) (r : M)
    (a : hX₀.morseBrokenTrajectorySpace c₀ x w) (b : hX₀.morseBrokenTrajectorySpace c₀ w z)
    (d : hX₀.morseContinuationSpace hX₁ hf₁ c₀ c₁ z r) :
    hX₀.morseContinuationSpaceSourceComp hX₁ hf₁ hc₀ x z r
        (hX₀.morseBrokenTrajectorySpaceComp hc₀ x w z (a, b), d) =
      hX₀.morseContinuationSpaceSourceComp hX₁ hf₁ hc₀ x w r
        (a, hX₀.morseContinuationSpaceSourceComp hX₁ hf₁ hc₀ w z r (b, d)) :=
  Subtype.ext <| Prod.ext (hX₀.morseLatourCellComp_assoc hc₀ x w z a b _) rfl

/-- **The two kinds of composition maps commute**: breaking at the source and then at the target
is breaking at the target and then at the source, in the form of the hypothesis `hκκ'` of
`TauCeti.cubicalChainDifferential_continuationChainSum`. -/
theorem morseContinuationSpaceTargetComp_sourceComp (x w : criticalPoints 𝓘(ℝ, E) f₀)
    (z y : criticalPoints 𝓘(ℝ, E) f₁) (a : hX₀.morseBrokenTrajectorySpace c₀ x w)
    (b : hX₀.morseContinuationSpace hX₁ hf₁ c₀ c₁ w z) (d : hX₁.morseBrokenTrajectorySpace c₁ z y) :
    hX₀.morseContinuationSpaceTargetComp hX₁ hf₁ hc₁ x z y
        (hX₀.morseContinuationSpaceSourceComp hX₁ hf₁ hc₀ x w z (a, b), d) =
      hX₀.morseContinuationSpaceSourceComp hX₁ hf₁ hc₀ x w y
        (a, hX₀.morseContinuationSpaceTargetComp hX₁ hf₁ hc₁ w z y (b, d)) :=
  (rfl)

/-- **The composition maps breaking at the target are associative** with the composition maps of
the trajectory spaces of `X₁`, in the form of the hypothesis `hκ'` of
`TauCeti.cubicalChainDifferential_continuationChainSum`. Read backwards, a composite of broken
trajectories of `X₁` is the composite of the backward readings in the opposite order
(`TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectorySpaceNegHomeomorph_comp`). -/
theorem morseContinuationSpaceTargetComp_assoc (p : M) (w z y : criticalPoints 𝓘(ℝ, E) f₁)
    (a : hX₀.morseContinuationSpace hX₁ hf₁ c₀ c₁ p w) (b : hX₁.morseBrokenTrajectorySpace c₁ w z)
    (d : hX₁.morseBrokenTrajectorySpace c₁ z y) :
    hX₀.morseContinuationSpaceTargetComp hX₁ hf₁ hc₁ p z y
        (hX₀.morseContinuationSpaceTargetComp hX₁ hf₁ hc₁ p w z (a, b), d) =
      hX₀.morseContinuationSpaceTargetComp hX₁ hf₁ hc₁ p w y
        (a, hX₁.morseBrokenTrajectorySpaceComp hc₁ w z y (b, d)) := by
  refine Subtype.ext <| Prod.ext rfl ?_
  simp only [coe_morseContinuationSpaceTargetComp_apply hX₀ hX₁ hf₁ hc₁ (neg_levels_ne hc₁)]
  rw [hX₁.morseBrokenTrajectorySpaceNegHomeomorph_comp hf₁ hc₁ (neg_levels_ne hc₁)]
  exact ((hX₁.neg hf₁).morseLatourCellComp_assoc (neg_levels_ne hc₁) _ _ _ _ _ _).symm

end Comp

/-! ### The boundary -/

section Boundary

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {hf₁ : IsMorse 𝓘(ℝ, E) f₁} {c₀ c₁ : ι → ℝ}
  (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₁), c₁ i ≠ f₁ x)

/-- **The composites breaking at the source lie in the boundary.** If the levels `c₀` are dense
between `f₀ y` and `f₀ x`, a configuration broken at the source along a trajectory of `X₀` from `x`
to `y` is broken. -/
theorem morseContinuationSpaceSourceComp_mem_morseContinuationSpaceBoundary
    {x y : criticalPoints 𝓘(ℝ, E) f₀} {r : M} (hdense : Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
    (w : hX₀.morseBrokenTrajectorySpace c₀ x y × hX₀.morseContinuationSpace hX₁ hf₁ c₀ c₁ y r) :
    hX₀.morseContinuationSpaceSourceComp hX₁ hf₁ hc₀ x y r w ∈
      hX₀.morseContinuationSpaceBoundary hX₁ hf₁ c₀ c₁ x r :=
  Or.inl (hX₀.morseLatourCellComp_mem_morseLatourCellBoundary hc₀ hdense _)

omit [TopologicalSpace M] [CompactSpace M] [T2Space M] in
/-- The levels `-c₁` are dense between `-f₁ y` and `-f₁ z` when the levels `c₁` are dense between
`f₁ z` and `f₁ y`. -/
private theorem Ioo_neg_subset_closure_range_neg {y z : M}
    (hdense : Ioo (f₁ z) (f₁ y) ⊆ closure (range c₁)) :
    Ioo ((-f₁) y) ((-f₁) z) ⊆ closure (range (-c₁)) := by
  intro t ht
  simp only [mem_Ioo, Pi.neg_apply] at ht
  have h : -t ∈ closure (range c₁) := hdense ⟨lt_neg_of_lt_neg ht.2, neg_lt.1 ht.1⟩
  simpa using map_mem_closure continuous_neg h (t := range (-c₁))
    (by rintro _ ⟨i, rfl⟩; exact ⟨i, rfl⟩)

/-- **The composites breaking at the target lie in the boundary.** If the levels `c₁` are dense
between `f₁ z` and `f₁ y`, a configuration broken at the target along a trajectory of `X₁` from `y`
to `z` is broken. -/
theorem morseContinuationSpaceTargetComp_mem_morseContinuationSpaceBoundary {p : M}
    {y z : criticalPoints 𝓘(ℝ, E) f₁} (hdense : Ioo (f₁ z) (f₁ y) ⊆ closure (range c₁))
    (w : hX₀.morseContinuationSpace hX₁ hf₁ c₀ c₁ p y × hX₁.morseBrokenTrajectorySpace c₁ y z) :
    hX₀.morseContinuationSpaceTargetComp hX₁ hf₁ hc₁ p y z w ∈
      hX₀.morseContinuationSpaceBoundary hX₁ hf₁ c₀ c₁ p z := by
  refine Or.inr ?_
  rw [coe_morseContinuationSpaceTargetComp_apply hX₀ hX₁ hf₁ hc₁ (neg_levels_ne hc₁)]
  exact (hX₁.neg hf₁).morseLatourCellComp_mem_morseLatourCellBoundary (neg_levels_ne hc₁)
    (x := Set.equivOfEq criticalPoints_neg.symm z) (y := Set.equivOfEq criticalPoints_neg.symm y)
    (Ioo_neg_subset_closure_range_neg hdense) _

/-- **The boundary of a continuation space is the union of the images of the composition maps.**
If no level of `c₀` is a critical value of `f₀`, no level of `c₁` is a critical value of `f₁`, and
the levels are dense between the critical values, a configuration from `x` to `r` is broken
exactly when it is broken at the source, along a trajectory of `X₀` from `x` to some critical
point `y` of `f₀`, or at the target, along a trajectory of `X₁` from some critical point `y` of
`f₁` to `r`. -/
theorem morseContinuationSpaceBoundary_eq_iUnion_range (x : criticalPoints 𝓘(ℝ, E) f₀)
    (r : criticalPoints 𝓘(ℝ, E) f₁)
    (hdense₀ : ∀ y : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
    (hdense₁ : ∀ y : criticalPoints 𝓘(ℝ, E) f₁, Ioo (f₁ r) (f₁ y) ⊆ closure (range c₁)) :
    hX₀.morseContinuationSpaceBoundary hX₁ hf₁ c₀ c₁ x r =
      (⋃ y, range (hX₀.morseContinuationSpaceSourceComp hX₁ hf₁ hc₀ x y r)) ∪
        ⋃ y, range (hX₀.morseContinuationSpaceTargetComp hX₁ hf₁ hc₁ x y r) := by
  refine subset_antisymm (fun uv huv ↦ ?_) (union_subset
    (iUnion_subset fun y ↦ range_subset_iff.2
      (morseContinuationSpaceSourceComp_mem_morseContinuationSpaceBoundary hc₀ (hdense₀ y)))
    (iUnion_subset fun y ↦ range_subset_iff.2
      (morseContinuationSpaceTargetComp_mem_morseContinuationSpaceBoundary hc₁ (hdense₁ y))))
  rcases huv with h | h
  · -- Broken at the source: split the half-trajectory of `X₀` at its first breaking point.
    replace h := (hX₀.morseLatourCellBoundary_eq_iUnion_range hc₀ x hdense₀).subset h
    obtain ⟨y, ⟨a, u⟩, hau⟩ := mem_iUnion.1 h
    refine Or.inl (mem_iUnion.2 ⟨y, ⟨a, ⟨(u, uv.val.2), ?_⟩⟩, ?_⟩)
    · rw [mem_morseContinuationSpace, ← uv.property, ← hau, coe_morseLatourCellComp_apply]
    · exact Subtype.ext (Prod.ext hau rfl)
  · -- Broken at the target: split the half-trajectory of `-X₁` at its first breaking point, and
    -- read the broken trajectory of `-X₁` backwards as a broken trajectory of `X₁`.
    replace h := ((hX₁.neg hf₁).morseLatourCellBoundary_eq_iUnion_range (neg_levels_ne hc₁)
      (Set.equivOfEq criticalPoints_neg.symm r) fun y ↦
        Ioo_neg_subset_closure_range_neg (hdense₁ (Set.equivOfEq criticalPoints_neg y))).subset h
    obtain ⟨y, ⟨a, v⟩, hav⟩ := mem_iUnion.1 h
    obtain ⟨a, rfl⟩ :=
      (hX₁.morseBrokenTrajectorySpaceNegHomeomorph hf₁ c₁ (Set.equivOfEq criticalPoints_neg y)
        r).surjective a
    refine Or.inr (mem_iUnion.2
      ⟨Set.equivOfEq criticalPoints_neg y, ⟨⟨(uv.val.1, v), ?_⟩, a⟩, ?_⟩)
    · rw [mem_morseContinuationSpace, uv.property, ← hav, coe_morseLatourCellComp_apply]
    · refine Subtype.ext (Prod.ext rfl ?_)
      simp only [coe_morseContinuationSpaceTargetComp_apply hX₀ hX₁ hf₁ hc₁ (neg_levels_ne hc₁)]
      exact hav

end Boundary

/-! ### Compactness -/

/-- **The continuation spaces of Morse–Smale pseudo-gradients are compact.** If `X₀` and `X₁` are
Morse–Smale and the countably many levels `c₀` and `c₁` contain no critical point of `f₀` and of
`f₁` respectively, every continuation space is compact: it is the closed subset of the product of
two compact Latour cells where the ends agree. -/
theorem IsMorseSmale.compactSpace_morseContinuationSpace [Countable ι]
    {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
    (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hf₁ : IsMorse 𝓘(ℝ, E) f₁) {c₀ c₁ : ι → ℝ}
    (hreg₀ : ∀ i y, f₀ y = c₀ i → mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f₀ y ≠ 0)
    (hreg₁ : ∀ i y, f₁ y = c₁ i → mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f₁ y ≠ 0) (p r : M) :
    CompactSpace (hX₀.morseContinuationSpace hX₁ hf₁ c₀ c₁ p r) := by
  have e₀ : hX₀.morseLatourCell c₀ p =
      hX₀.morseBrokenUnstableRecords p ((c₀ ⁻¹' Iio (f₀ p)).domRestrict c₀) :=
    Set.ext fun _ ↦ mem_morseLatourCell
  have e₁ : (hX₁.neg hf₁).morseLatourCell (-c₁) r = (hX₁.neg hf₁).morseBrokenUnstableRecords r
      (((-c₁) ⁻¹' Iio ((-f₁) r)).domRestrict (-c₁)) :=
    Set.ext fun _ ↦ mem_morseLatourCell
  have : CompactSpace (hX₀.morseLatourCell c₀ p) := isCompact_iff_compactSpace.1 <| e₀ ▸
    (h₀.isCompact_morseBrokenUnstableRecords hf₀ (p := p) (c := (c₀ ⁻¹' Iio (f₀ p)).domRestrict c₀)
      (fun i y hy ↦ hreg₀ i y hy) fun i ↦ i.property)
  have : CompactSpace ((hX₁.neg hf₁).morseLatourCell (-c₁) r) := isCompact_iff_compactSpace.1 <|
    e₁ ▸ ((h₁.neg hf₁).isCompact_morseBrokenUnstableRecords hf₁.neg (p := r)
      (c := ((-c₁) ⁻¹' Iio ((-f₁) r)).domRestrict (-c₁))
      (fun i y hy ↦ mfderiv_neg_eq_zero_iff.not.2 (hreg₁ i y (neg_injective hy)))
      fun i ↦ i.property)
  refine isCompact_iff_compactSpace.1 (IsClosed.isCompact ?_)
  exact isClosed_eq (continuous_fst.comp (continuous_subtypeVal.comp continuous_fst))
    (continuous_fst.comp (continuous_subtypeVal.comp continuous_snd))

end IsAdaptedPseudoGradient

end TauCeti
