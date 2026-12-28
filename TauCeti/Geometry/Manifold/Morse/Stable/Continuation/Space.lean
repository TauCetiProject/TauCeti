/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Stable.Broken.Opposite
public import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Basic

/-!
# Spaces of broken continuation trajectories along a map

Let `f₀` be a smooth function on a compact boundaryless manifold `M` and `f₁` a Morse function on
a compact boundaryless manifold `M'`, with adapted pseudo-gradients `X₀` and `X₁`, and let
`φ : M → M'` be continuous. The continuation trajectories along `φ` from a critical point `p` of
`f₀` to a critical point `r` of `f₁` are the points of `W^u_{X₀}(p) ∩ φ⁻¹ W^s_{X₁}(r)`: a
half-trajectory of `X₀` leaving `p`, whose end `φ` sends to the start of a half-trajectory of `X₁`
arriving at `r`. When `φ` is smooth and its restriction to `W^u_{X₀}(p)` is transverse to
`W^s_{X₁}(r)`, these are the trajectories counted by the direct map `φ_*` of Morse homology.
For `M' = M` and `φ` the identity they are the points of `W^u_{X₀}(p) ∩ W^s_{X₁}(r)`, which for the
pair `(X₀, X₁)` transported by the transition diffeomorphism of a continuation are the
continuation trajectories of a change of Morse data
(`TauCeti.IsContinuationField.eventually_morseContinuationSlice_eq_preimage_mpullback`). This file
constructs, in every dimension, spaces of broken continuation trajectories along `φ` whose
unbroken parts are these intersections, with the composition maps of the spaces of a continuation
chain system (`TauCeti.ContinuationChainSystem`). They are compact when `f₀` is also Morse, `X₀`
and `X₁` are Morse–Smale, and the countably many levels contain no critical points.

A half-trajectory of `X₁` arriving at `r` is a half-trajectory of `-X₁` leaving `r`, a point of
the unstable manifold of `r` for `-X₁`, which is adapted to `-f₁`
(`TauCeti.IsAdaptedPseudoGradient.neg`). Half-trajectories of `X₀` and of `-X₁` are compactified
by their Latour cells (`TauCeti.IsAdaptedPseudoGradient.morseLatourCell`), the spaces of broken
half-trajectories. So the **continuation space** along `φ` from `p` to `r`
(`TauCeti.IsAdaptedPseudoGradient.morseContinuationSpace`) is the fibre product

`N(p, r) = Ū_{X₀}(p) ×_{M'} Ū_{-X₁}(r)`

of the Latour cell of `p` for `X₀`, recorded on levels `c₀` of `f₀` and mapped to `M'` by `φ`
applied to its end, and the Latour cell of `r` for `-X₁`, recorded on the levels `-c₁` of `-f₁`
and mapped to `M'` by its end: a broken half-trajectory of `X₀` leaving `p` and a broken
half-trajectory of `X₁` arriving at `r`, the image under `φ` of the end of the first being the
start of the second. Its unbroken part, where neither half-trajectory is broken, is a copy of
`W^u_{X₀}(p) ∩ φ⁻¹ W^s_{X₁}(r)`
(`TauCeti.IsAdaptedPseudoGradient.exists_homeomorph_compl_morseContinuationSpaceBoundary`). When
`f₀` is also Morse, `X₀` and `X₁` are Morse–Smale, and the countably many levels `c₀` and `c₁`
contain no critical points of `f₀` and of `f₁` respectively, it is compact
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
(`TauCeti.IsAdaptedPseudoGradient.morseContinuationSpaceTargetComp`). Neither changes the point
where the two half-trajectories meet, so `φ` plays no role in them. These are the maps `κ` and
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
  trajectories along `φ` from `p` to `r`.
* `TauCeti.IsAdaptedPseudoGradient.morseContinuationSpaceBoundary`: its broken configurations.
* `TauCeti.IsAdaptedPseudoGradient.morseContinuationSpaceSourceComp`,
  `TauCeti.IsAdaptedPseudoGradient.morseContinuationSpaceTargetComp`: the composition maps,
  breaking at the source and at the target.

## Main results

* `TauCeti.IsAdaptedPseudoGradient.morseContinuationSpaceSourceComp_assoc`,
  `TauCeti.IsAdaptedPseudoGradient.morseContinuationSpaceTargetComp_sourceComp`,
  `TauCeti.IsAdaptedPseudoGradient.morseContinuationSpaceTargetComp_assoc`: the composition maps
  are associative.
* `TauCeti.IsAdaptedPseudoGradient.exists_morseContinuationSpaceSourceComp_eq`,
  `TauCeti.IsAdaptedPseudoGradient.exists_morseContinuationSpaceTargetComp_eq`: a broken
  configuration is a composite at its first or its last break, with an unbroken trajectory.
* `exists_morseContinuationSpaceSourceComp_eq_of_morseLatourCellComp_eq`,
  `exists_morseContinuationSpaceTargetComp_eq_of_morseLatourCellComp_eq`, in the namespace
  `TauCeti.IsAdaptedPseudoGradient`: a configuration splits where one of its two half-trajectories
  does.
* `TauCeti.IsAdaptedPseudoGradient.mem_range_morseContinuationSpaceSourceComp_iff`,
  `TauCeti.IsAdaptedPseudoGradient.mem_range_morseContinuationSpaceTargetComp_iff`: a configuration
  breaks where one of its two half-trajectories does.
* `TauCeti.IsAdaptedPseudoGradient.morseContinuationSpaceBoundary_eq_iUnion_range`: the boundary
  is the union of the images of the composition maps.
* `TauCeti.IsAdaptedPseudoGradient.exists_homeomorph_compl_morseContinuationSpaceBoundary`: the
  unbroken part is a copy of `W^u_{X₀}(p) ∩ φ⁻¹ W^s_{X₁}(r)`.
* `TauCeti.IsAdaptedPseudoGradient.exists_apply_le_and_le_apply_of_mem_morseContinuationSpace`:
  a configuration from `p` to `r` passes through a point `m` with `f₀ m ≤ f₀ p` and
  `f₁ r ≤ f₁ (φ m)`; so if `φ` maps `{f₀ ≤ a}` into `{f₁ ≤ b}`, there is no configuration from
  the sublevel `{f₀ ≤ a}` to a point above `b`
  (`TauCeti.IsAdaptedPseudoGradient.isEmpty_morseContinuationSpace_of_mapsTo`).
* `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.compactSpace_morseContinuationSpace`: for
  Morse functions `f₀`, `f₁` with Morse–Smale pseudo-gradients, and countably many levels `c₀`,
  `c₁` containing no critical points of `f₀` and of `f₁`, the continuation spaces are compact.

## References

* J.-F. Barraud, O. Cornea, *Lagrangian intersections and the Serre spectral sequence*, Ann. of
  Math. 166 (2007), 657–722, Section 2 and Appendix A.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 5 and 6 (the spaces of
  continuation trajectories and their composition maps), and their direct maps.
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
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M']
  {f₀ : M → ℝ} {f₁ : M' → ℝ} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X₁ : (x : M') → TangentSpace 𝓘(ℝ, E') x} {ι : Type*}

namespace IsAdaptedPseudoGradient

/-! ### The continuation spaces -/

section Space

variable (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (φ : C(M, M'))
  (hX₁ : IsAdaptedPseudoGradient f₁ X₁) (hf₁ : IsMorse 𝓘(ℝ, E') f₁) (c₀ c₁ : ι → ℝ)

/-- **The space of broken continuation trajectories along `φ` from `p` to `r`**: the pairs of a
broken half-trajectory of `X₀` leaving `p`, recorded on the levels `c₀` of `f₀` (a point of the
Latour cell of `p` for `X₀`), and a broken half-trajectory of `-X₁` leaving `r`, recorded on the
levels `-c₁` of `-f₁` (a point of the Latour cell of `r` for `-X₁`), such that `φ` sends the end of
the first to the end of the second. Read backwards, the second is a broken half-trajectory of `X₁`
arriving at `r`. -/
def morseContinuationSpace (p : M) (r : M') :
    Set (hX₀.morseLatourCell c₀ p × (hX₁.neg hf₁).morseLatourCell (-c₁) r) :=
  {uv | φ (uv.1 : M × (c₀ ⁻¹' Iio (f₀ p) → M)).1 = (uv.2 : M' × ((-c₁) ⁻¹' Iio ((-f₁) r) → M')).1}

/-- **The boundary of the continuation space from `p` to `r`**: its configurations in which one of
the two half-trajectories is broken, that is, lies in the boundary of its Latour cell. -/
def morseContinuationSpaceBoundary (p : M) (r : M') :
    Set (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p r) :=
  {uv | uv.val.1 ∈ hX₀.morseLatourCellBoundary c₀ p ∨
    uv.val.2 ∈ (hX₁.neg hf₁).morseLatourCellBoundary (-c₁) r}

variable {hX₀ φ hX₁ hf₁ c₀ c₁}

/-- Membership in a continuation space. -/
@[simp]
theorem mem_morseContinuationSpace {p : M} {r : M'}
    {uv : hX₀.morseLatourCell c₀ p × (hX₁.neg hf₁).morseLatourCell (-c₁) r} :
    uv ∈ hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p r ↔
      φ (uv.1 : M × (c₀ ⁻¹' Iio (f₀ p) → M)).1 =
        (uv.2 : M' × ((-c₁) ⁻¹' Iio ((-f₁) r) → M')).1 :=
  Iff.rfl

/-- Membership in the boundary of a continuation space. -/
@[simp]
theorem mem_morseContinuationSpaceBoundary {p : M} {r : M'}
    {uv : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p r} :
    uv ∈ hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ p r ↔
      uv.val.1 ∈ hX₀.morseLatourCellBoundary c₀ p ∨
        uv.val.2 ∈ (hX₁.neg hf₁).morseLatourCellBoundary (-c₁) r :=
  Iff.rfl

/-- **The unbroken configurations.** A configuration lies outside the boundary of the continuation
space exactly when both of its half-trajectories are unbroken: the first records a point of the
unstable manifold of `p` for `X₀`, and the second a point of the unstable manifold of `r` for
`-X₁`. -/
theorem notMem_morseContinuationSpaceBoundary {p : M} {r : M'}
    {uv : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p r} :
    uv ∉ hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ p r ↔
      (uv.val.1 : M × (c₀ ⁻¹' Iio (f₀ p) → M)) ∈
          hX₀.morseUnstableRecords p ((c₀ ⁻¹' Iio (f₀ p)).domRestrict c₀) ∧
        (uv.val.2 : M' × ((-c₁) ⁻¹' Iio ((-f₁) r) → M')) ∈
          (hX₁.neg hf₁).morseUnstableRecords r (((-c₁) ⁻¹' Iio ((-f₁) r)).domRestrict (-c₁)) := by
  simp only [mem_morseContinuationSpaceBoundary, mem_morseLatourCellBoundary, not_or, not_not]

/-- **The end of an unbroken configuration from `p` to `r`** lies in the unstable manifold of `p`
for `X₀`, and `φ` sends it into the stable manifold of `r` for `X₁`. -/
theorem mem_unstableSet_inter_preimage_stableSet_of_notMem_morseContinuationSpaceBoundary
    {p : M} {r : M'} {uv : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p r}
    (huv : uv ∉ hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ p r) :
    (uv.val.1 : M × (c₀ ⁻¹' Iio (f₀ p) → M)).1 ∈
      hX₀.flow.unstableSet p ∩ φ ⁻¹' hX₁.flow.stableSet r := by
  obtain ⟨h₀, h₁⟩ := notMem_morseContinuationSpaceBoundary.1 huv
  refine ⟨(hX₀.mem_morseUnstableRecords.1 h₀).1, ?_⟩
  rw [mem_preimage, hX₁.stableSet_eq_unstableSet_neg hf₁, mem_morseContinuationSpace.1 uv.property]
  exact ((hX₁.neg hf₁).mem_morseUnstableRecords.1 h₁).1

/-- **The unbroken part of a continuation space along `φ` is `W^u_{X₀}(p) ∩ φ⁻¹ W^s_{X₁}(r)`.**
Reading off the end of the half-trajectory of `X₀` identifies the unbroken configurations from `p`
to `r` with the points of the unstable manifold of `p` for `X₀` that `φ` sends into the stable
manifold of `r` for `X₁`. For `φ` the identity of `M` this is `W^u_{X₀}(p) ∩ W^s_{X₁}(r)`. -/
theorem exists_homeomorph_compl_morseContinuationSpaceBoundary (p : M) (r : M') :
    ∃ Φ : ↥(hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ p r)ᶜ ≃ₜ
        ↥(hX₀.flow.unstableSet p ∩ φ ⁻¹' hX₁.flow.stableSet r),
      ∀ uv, (Φ uv : M) = (uv.val.val.1 : M × (c₀ ⁻¹' Iio (f₀ p) → M)).1 := by
  have hs : hX₁.flow.stableSet r = (hX₁.neg hf₁).flow.unstableSet r :=
    hX₁.stableSet_eq_unstableSet_neg hf₁ r
  -- The records of the points of the two unstable manifolds form copies of them.
  obtain ⟨Φ₀, hΦ₀⟩ :=
    hX₀.exists_homeomorph_morseUnstableRecords (c := (c₀ ⁻¹' Iio (f₀ p)).domRestrict c₀)
      fun i ↦ i.property
  obtain ⟨Φ₁, hΦ₁⟩ := (hX₁.neg hf₁).exists_homeomorph_morseUnstableRecords
    (c := ((-c₁) ⁻¹' Iio ((-f₁) r)).domRestrict (-c₁)) fun i ↦ i.property
  -- The records of a point `y` of `W^u_{X₀}(p) ∩ φ⁻¹ W^s_{X₁}(r)` in the unstable manifold of `p`
  -- for `X₀`, and of `φ y` in the unstable manifold of `r` for `-X₁`.
  let rec₀ (y : ↥(hX₀.flow.unstableSet p ∩ φ ⁻¹' hX₁.flow.stableSet r)) :=
    Φ₀.symm ⟨y, y.property.1⟩
  let rec₁ (y : ↥(hX₀.flow.unstableSet p ∩ φ ⁻¹' hX₁.flow.stableSet r)) :=
    Φ₁.symm ⟨φ y, hs ▸ y.property.2⟩
  have hend₀ (y) : (rec₀ y : M × (c₀ ⁻¹' Iio (f₀ p) → M)).1 = y :=
    (hΦ₀ _).symm.trans (congrArg Subtype.val (Φ₀.apply_symm_apply _))
  have hend₁ (y) : (rec₁ y : M' × ((-c₁) ⁻¹' Iio ((-f₁) r) → M')).1 = φ y :=
    (hΦ₁ _).symm.trans (congrArg Subtype.val (Φ₁.apply_symm_apply _))
  exact ⟨
    { toFun uv := ⟨(uv.val.val.1 : M × (c₀ ⁻¹' Iio (f₀ p) → M)).1,
        mem_unstableSet_inter_preimage_stableSet_of_notMem_morseContinuationSpaceBoundary
          uv.property⟩
      invFun y := ⟨⟨(⟨rec₀ y, mem_morseLatourCell.2
          (hX₀.morseUnstableRecords_subset_morseBrokenUnstableRecords (fun i ↦ i.property)
            (rec₀ y).property)⟩,
        ⟨rec₁ y, mem_morseLatourCell.2
          ((hX₁.neg hf₁).morseUnstableRecords_subset_morseBrokenUnstableRecords
            (fun i ↦ i.property) (rec₁ y).property)⟩),
          (congrArg φ (hend₀ y)).trans (hend₁ y).symm⟩,
        notMem_morseContinuationSpaceBoundary.2 ⟨(rec₀ y).property, (rec₁ y).property⟩⟩
      left_inv uv := by
        -- An unbroken configuration is the pair of records of its end and of the image of its
        -- end under `φ`.
        obtain ⟨h₀, h₁⟩ := notMem_morseContinuationSpaceBoundary.1 uv.property
        refine Subtype.ext (Subtype.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))) <;>
          dsimp only
        · exact congrArg Subtype.val
            ((Φ₀.symm_apply_eq (x := ⟨_, h₀⟩)).2 (Subtype.ext (hΦ₀ ⟨_, h₀⟩).symm))
        · exact congrArg Subtype.val ((Φ₁.symm_apply_eq (x := ⟨_, h₁⟩)).2
            (Subtype.ext ((hΦ₁ ⟨_, h₁⟩).trans uv.val.property.symm).symm))
      right_inv y := Subtype.ext (hend₀ y)
      continuous_toFun := by fun_prop
      continuous_invFun := by
        have hcont₀ : Continuous rec₀ :=
          Φ₀.symm.continuous.comp (continuous_subtypeVal.subtype_mk _)
        have hcont₁ : Continuous rec₁ :=
          Φ₁.symm.continuous.comp ((φ.continuous.comp continuous_subtypeVal).subtype_mk _)
        exact ((((continuous_subtypeVal.comp hcont₀).subtype_mk _).prodMk
          ((continuous_subtypeVal.comp hcont₁).subtype_mk _)).subtype_mk _).subtype_mk _ },
    fun _ ↦ rfl⟩

/-- **The levels along a continuation configuration.** A configuration of the continuation space
along `φ` from `p` to `r` passes through a point `m` of `M` with `f₀ m ≤ f₀ p` and
`f₁ r ≤ f₁ (φ m)`: the end of its broken half-trajectory of `f₀` leaving `p`, which `φ` sends to the
start of its broken half-trajectory of `f₁` arriving at `r`. -/
theorem exists_apply_le_and_le_apply_of_mem_morseContinuationSpace {p : M} {r : M'}
    {uv : hX₀.morseLatourCell c₀ p × (hX₁.neg hf₁).morseLatourCell (-c₁) r}
    (huv : uv ∈ hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p r) :
    ∃ m, f₀ m ≤ f₀ p ∧ f₁ r ≤ f₁ (φ m) := by
  have hu := mem_morseLatourCell.1 uv.1.property
  have hv := mem_morseLatourCell.1 uv.2.property
  refine ⟨uv.1.val.1, hX₀.value_fst_le_of_mem_morseBrokenUnstableRecords hu, ?_⟩
  have h := (hX₁.neg hf₁).value_fst_le_of_mem_morseBrokenUnstableRecords hv
  rw [mem_morseContinuationSpace.1 huv]
  simpa only [Pi.neg_apply, neg_le_neg_iff] using h

/-- **Continuation spaces of a map of sublevels.** If `φ` maps `{f₀ ≤ a}` into `{f₁ ≤ b}`, the
continuation space along `φ` from a point `p` with `f₀ p ≤ a` to a point `r` with `b < f₁ r` is
empty. -/
theorem isEmpty_morseContinuationSpace_of_mapsTo {a b : ℝ}
    (hφ : MapsTo φ {m | f₀ m ≤ a} {m | f₁ m ≤ b}) {p : M} {r : M'} (hp : f₀ p ≤ a)
    (hr : b < f₁ r) : IsEmpty (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p r) := by
  refine ⟨fun uv ↦ ?_⟩
  obtain ⟨m, hm, hmr⟩ := exists_apply_le_and_le_apply_of_mem_morseContinuationSpace uv.property
  exact (hmr.trans (hφ (hm.trans hp))).not_gt hr

end Space

/-! ### The composition maps -/

section Comp

variable (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (φ : C(M, M'))
  (hX₁ : IsAdaptedPseudoGradient f₁ X₁) (hf₁ : IsMorse 𝓘(ℝ, E') f₁) {c₀ c₁ : ι → ℝ}
  (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x)

/-- **The composition maps breaking at the source**: a broken trajectory of `X₀` from `x` to `y`,
followed by a configuration from `y` to `r`, concatenated at `y` by the composition maps of the
Latour cells of `X₀`. -/
noncomputable def morseContinuationSpaceSourceComp
    (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x) (x y : criticalPoints 𝓘(ℝ, E) f₀)
    (r : M') :
    C(hX₀.morseBrokenTrajectorySpace c₀ x y × hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ y r,
      hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x r) where
  toFun w := ⟨(hX₀.morseLatourCellComp hc₀ x y (w.1, w.2.val.1), w.2.val.2),
    mem_morseContinuationSpace.2 <|
      (congrArg φ (congrArg Prod.fst
        (hX₀.coe_morseLatourCellComp_apply hc₀ x y (w.1, w.2.val.1)))).trans w.2.property⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact ((hX₀.morseLatourCellComp hc₀ x y).continuous.comp (continuous_fst.prodMk
      (continuous_fst.comp (continuous_subtypeVal.comp continuous_snd)))).prodMk
        (continuous_snd.comp (continuous_subtypeVal.comp continuous_snd))

/-- The configuration underlying a composite breaking at the source: the composite in the Latour
cell of `X₀`, and the unchanged half-trajectory of `-X₁`. -/
@[simp]
theorem coe_morseContinuationSpaceSourceComp_apply (x y : criticalPoints 𝓘(ℝ, E) f₀) (r : M')
    (w : hX₀.morseBrokenTrajectorySpace c₀ x y × hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ y r) :
    (hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x y r w).val =
      (hX₀.morseLatourCellComp hc₀ x y (w.1, w.2.val.1), w.2.val.2) :=
  (rfl)

/-- **The composition maps breaking at the target**: a configuration from `p` to `y`, followed by
a broken trajectory of `X₁` from `y` to `z`. Read backwards, the trajectory is a broken trajectory
of `-X₁` from `z` to `y`, put in front of the half-trajectory of `-X₁` leaving `y` by the
composition maps of the Latour cells of `-X₁`. -/
noncomputable def morseContinuationSpaceTargetComp
    (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x) (p : M)
    (y z : criticalPoints 𝓘(ℝ, E') f₁) :
    C(hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p y × hX₁.morseBrokenTrajectorySpace c₁ y z,
      hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p z) where
  toFun w := ⟨(w.1.val.1, (hX₁.neg hf₁).morseLatourCellComp
      (neg_apply_ne_of_forall_criticalPoints_ne hc₁) (Set.equivOfEq criticalPoints_neg.symm z)
      (Set.equivOfEq criticalPoints_neg.symm y)
      (hX₁.morseBrokenTrajectorySpaceNegHomeomorph hf₁ c₁ y z w.2, w.1.val.2)),
    mem_morseContinuationSpace.2 <| w.1.property.trans
      (congrArg Prod.fst ((hX₁.neg hf₁).coe_morseLatourCellComp_apply
        (neg_apply_ne_of_forall_criticalPoints_ne hc₁) (Set.equivOfEq criticalPoints_neg.symm z)
        (Set.equivOfEq criticalPoints_neg.symm y)
        (hX₁.morseBrokenTrajectorySpaceNegHomeomorph hf₁ c₁ y z w.2, w.1.val.2))).symm⟩
  continuous_toFun := by fun_prop

/-- The configuration underlying a composite breaking at the target: the unchanged
half-trajectory of `X₀`, and the composite in the Latour cell of `-X₁` of the backward reading of
the trajectory of `X₁`. The critical points of `-f₁` are those of `f₁`
(`TauCeti.criticalPoints_neg`). -/
@[simp]
theorem coe_morseContinuationSpaceTargetComp_apply (p : M) (y z : criticalPoints 𝓘(ℝ, E') f₁)
    (w : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p y × hX₁.morseBrokenTrajectorySpace c₁ y z) :
    (hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ p y z w).val =
      (w.1.val.1, (hX₁.neg hf₁).morseLatourCellComp (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
        (Set.equivOfEq criticalPoints_neg.symm z) (Set.equivOfEq criticalPoints_neg.symm y)
        (hX₁.morseBrokenTrajectorySpaceNegHomeomorph hf₁ c₁ y z w.2, w.1.val.2)) :=
  (rfl)

/-- **The composition maps breaking at the source are associative** with the composition maps of
the trajectory spaces of `X₀`, in the form of the hypothesis `hκ` of
`TauCeti.cubicalChainDifferential_continuationChainSum`. -/
theorem morseContinuationSpaceSourceComp_assoc (x w z : criticalPoints 𝓘(ℝ, E) f₀) (r : M')
    (a : hX₀.morseBrokenTrajectorySpace c₀ x w) (b : hX₀.morseBrokenTrajectorySpace c₀ w z)
    (d : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ z r) :
    hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x z r
        (hX₀.morseBrokenTrajectorySpaceComp hc₀ x w z (a, b), d) =
      hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x w r
        (a, hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ w z r (b, d)) :=
  Subtype.ext <| Prod.ext (hX₀.morseLatourCellComp_assoc hc₀ x w z a b _) rfl

/-- **The two kinds of composition maps commute**: breaking at the source and then at the target
is breaking at the target and then at the source, in the form of the hypothesis `hκκ'` of
`TauCeti.cubicalChainDifferential_continuationChainSum`. -/
theorem morseContinuationSpaceTargetComp_sourceComp (x w : criticalPoints 𝓘(ℝ, E) f₀)
    (z y : criticalPoints 𝓘(ℝ, E') f₁) (a : hX₀.morseBrokenTrajectorySpace c₀ x w)
    (b : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ w z)
    (d : hX₁.morseBrokenTrajectorySpace c₁ z y) :
    hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x z y
        (hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x w z (a, b), d) =
      hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x w y
        (a, hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ w z y (b, d)) :=
  -- The source composite changes only the first component, the target composite only the second.
  Subtype.ext <| Prod.ext rfl rfl

/-- **The composition maps breaking at the target are associative** with the composition maps of
the trajectory spaces of `X₁`, in the form of the hypothesis `hκ'` of
`TauCeti.cubicalChainDifferential_continuationChainSum`. Read backwards, a composite of broken
trajectories of `X₁` is the composite of the backward readings in the opposite order
(`TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectorySpaceNegHomeomorph_comp`). -/
theorem morseContinuationSpaceTargetComp_assoc (p : M) (w z y : criticalPoints 𝓘(ℝ, E') f₁)
    (a : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p w) (b : hX₁.morseBrokenTrajectorySpace c₁ w z)
    (d : hX₁.morseBrokenTrajectorySpace c₁ z y) :
    hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ p z y
        (hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ p w z (a, b), d) =
      hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ p w y
        (a, hX₁.morseBrokenTrajectorySpaceComp hc₁ w z y (b, d)) := by
  refine Subtype.ext <| Prod.ext rfl ?_
  simp only [coe_morseContinuationSpaceTargetComp_apply hX₀ φ hX₁ hf₁ hc₁]
  rw [hX₁.morseBrokenTrajectorySpaceNegHomeomorph_comp hf₁ hc₁]
  exact ((hX₁.neg hf₁).morseLatourCellComp_assoc (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
    _ _ _ _ _ _).symm

end Comp

/-! ### The boundary -/

section Boundary

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {φ : C(M, M')}
  {hX₁ : IsAdaptedPseudoGradient f₁ X₁} {hf₁ : IsMorse 𝓘(ℝ, E') f₁} {c₀ c₁ : ι → ℝ}
  (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x)

/-- **The composites breaking at the source lie in the boundary.** If the levels `c₀` are dense
between `f₀ y` and `f₀ x`, a configuration broken at the source along a trajectory of `X₀` from `x`
to `y` is broken. -/
theorem morseContinuationSpaceSourceComp_mem_morseContinuationSpaceBoundary
    {x y : criticalPoints 𝓘(ℝ, E) f₀} {r : M'} (hdense : Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
    (w : hX₀.morseBrokenTrajectorySpace c₀ x y × hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ y r) :
    hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x y r w ∈
      hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x r :=
  Or.inl (hX₀.morseLatourCellComp_mem_morseLatourCellBoundary hc₀ hdense _)

/-- **The composites breaking at the target lie in the boundary.** If the levels `c₁` are dense
between `f₁ z` and `f₁ y`, a configuration broken at the target along a trajectory of `X₁` from `y`
to `z` is broken. -/
theorem morseContinuationSpaceTargetComp_mem_morseContinuationSpaceBoundary {p : M}
    {y z : criticalPoints 𝓘(ℝ, E') f₁} (hdense : Ioo (f₁ z) (f₁ y) ⊆ closure (range c₁))
    (w : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p y × hX₁.morseBrokenTrajectorySpace c₁ y z) :
    hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ p y z w ∈
      hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ p z := by
  refine Or.inr ?_
  rw [coe_morseContinuationSpaceTargetComp_apply hX₀ φ hX₁ hf₁ hc₁]
  -- The levels `-c₁` are dense between `-f₁ y` and `-f₁ z`.
  exact (hX₁.neg hf₁).morseLatourCellComp_mem_morseLatourCellBoundary
    (neg_apply_ne_of_forall_criticalPoints_ne hc₁) (x := Set.equivOfEq criticalPoints_neg.symm z)
    (y := Set.equivOfEq criticalPoints_neg.symm y) (Ioo_neg_neg_subset_closure_range_neg hdense) _

/-- **Splitting a configuration at the source.** If the half-trajectory of `X₀` of a configuration
from `x` is the composite at `z` of a trajectory `a` of `X₀` from `x` to `z` and a half-trajectory
`u` leaving `z`, the configuration is the composite at the source of `a` and the configuration from
`z` made of `u` and its half-trajectory of `X₁`. -/
theorem exists_morseContinuationSpaceSourceComp_eq_of_morseLatourCellComp_eq
    {x z : criticalPoints 𝓘(ℝ, E) f₀} {r : M'} {uv : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x r}
    {a : hX₀.morseBrokenTrajectorySpace c₀ x z} {u : hX₀.morseLatourCell c₀ (z : M)}
    (hau : hX₀.morseLatourCellComp hc₀ x z (a, u) = uv.val.1) :
    ∃ d : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ z r,
      hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x z r (a, d) = uv := by
  refine ⟨⟨(u, uv.val.2), ?_⟩, Subtype.ext ?_⟩
  · rw [mem_morseContinuationSpace, ← mem_morseContinuationSpace.1 uv.property, ← hau,
      coe_morseLatourCellComp_apply]
  · rw [coe_morseContinuationSpaceSourceComp_apply]
    exact Prod.ext hau rfl

/-- **A configuration broken at the source breaks first at a critical point of `f₀`.** If the
half-trajectory of `X₀` of a configuration from `x` to `r` is broken, the configuration is the
composite at the source, at some critical point `z` of `f₀`, of an unbroken trajectory of `X₀` from
`x` to `z` and a configuration from `z` to `r`. -/
theorem exists_morseContinuationSpaceSourceComp_eq {x : criticalPoints 𝓘(ℝ, E) f₀} {r : M'}
    {uv : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x r}
    (huv : uv.val.1 ∈ hX₀.morseLatourCellBoundary c₀ x) :
    ∃ (z : criticalPoints 𝓘(ℝ, E) f₀) (a : hX₀.morseBrokenTrajectorySpace c₀ x z)
      (d : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ z r),
      a ∉ hX₀.morseBrokenTrajectorySpaceBoundary c₀ x z ∧
        hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x z r (a, d) = uv := by
  -- Split the half-trajectory of `X₀` at its first break.
  obtain ⟨z, a, u, ha, hau⟩ :=
    hX₀.exists_morseLatourCellComp_eq_of_mem_morseLatourCellBoundary hc₀ huv
  obtain ⟨d, hd⟩ := exists_morseContinuationSpaceSourceComp_eq_of_morseLatourCellComp_eq hc₀ hau
  exact ⟨z, a, d, ha, hd⟩

/-- A configuration is broken at the source at `z` exactly when its half-trajectory of `X₀` breaks
at `z`. -/
theorem mem_range_morseContinuationSpaceSourceComp_iff {x z : criticalPoints 𝓘(ℝ, E) f₀} {r : M'}
    {uv : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x r} :
    uv ∈ range (hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x z r) ↔
      uv.val.1 ∈ range (hX₀.morseLatourCellComp hc₀ x z) := by
  refine ⟨fun ⟨ad, had⟩ ↦ ⟨(ad.1, ad.2.val.1), ?_⟩, fun ⟨⟨a, u⟩, hau⟩ ↦ ?_⟩
  · rw [← had, coe_morseContinuationSpaceSourceComp_apply]
  · obtain ⟨d, hd⟩ := exists_morseContinuationSpaceSourceComp_eq_of_morseLatourCellComp_eq hc₀ hau
    exact ⟨(a, d), hd⟩

/-- **Splitting a configuration at the target.** If the half-trajectory of `-X₁` of a configuration
to `r` is the composite at `w` of the trajectory of `-X₁` read from a trajectory `b` of `X₁` from
`w` to `r` and a half-trajectory `v` of `-X₁` leaving `w`, the configuration is the composite at the
target of the configuration to `w` made of its half-trajectory of `X₀` and `v`, and `b`. -/
theorem exists_morseContinuationSpaceTargetComp_eq_of_morseLatourCellComp_eq {p : M}
    {w r : criticalPoints 𝓘(ℝ, E') f₁} {uv : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p r}
    {b : hX₁.morseBrokenTrajectorySpace c₁ w r} {v : (hX₁.neg hf₁).morseLatourCell (-c₁) (w : M')}
    (hbv : (hX₁.neg hf₁).morseLatourCellComp (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
        (Set.equivOfEq criticalPoints_neg.symm r) (Set.equivOfEq criticalPoints_neg.symm w)
        (hX₁.morseBrokenTrajectorySpaceNegHomeomorph hf₁ c₁ w r b, v) = uv.val.2) :
    ∃ e : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p w,
      hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ p w r (e, b) = uv := by
  refine ⟨⟨(uv.val.1, v), ?_⟩, Subtype.ext ?_⟩
  · rw [mem_morseContinuationSpace, mem_morseContinuationSpace.1 uv.property, ← hbv,
      coe_morseLatourCellComp_apply]
  · rw [coe_morseContinuationSpaceTargetComp_apply hX₀ φ hX₁ hf₁ hc₁]
    exact Prod.ext rfl hbv

/-- A configuration is broken at the target at `w` exactly when its half-trajectory of `-X₁` breaks
at `w`. -/
theorem mem_range_morseContinuationSpaceTargetComp_iff {p : M} {w r : criticalPoints 𝓘(ℝ, E') f₁}
    {uv : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p r} :
    uv ∈ range (hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ p w r) ↔
      uv.val.2 ∈ range ((hX₁.neg hf₁).morseLatourCellComp
        (neg_apply_ne_of_forall_criticalPoints_ne hc₁) (Set.equivOfEq criticalPoints_neg.symm r)
        (Set.equivOfEq criticalPoints_neg.symm w)) := by
  refine ⟨fun ⟨eb, heb⟩ ↦ ⟨(hX₁.morseBrokenTrajectorySpaceNegHomeomorph hf₁ c₁ w r eb.2,
    eb.1.val.2), ?_⟩, fun ⟨⟨a, v⟩, hav⟩ ↦ ?_⟩
  · rw [← heb, coe_morseContinuationSpaceTargetComp_apply hX₀ φ hX₁ hf₁ hc₁]
  · obtain ⟨b, rfl⟩ := (hX₁.morseBrokenTrajectorySpaceNegHomeomorph hf₁ c₁ w r).surjective a
    obtain ⟨e, he⟩ := exists_morseContinuationSpaceTargetComp_eq_of_morseLatourCellComp_eq hc₁ hav
    exact ⟨(e, b), he⟩

/-- **A configuration broken at the target breaks last at a critical point of `f₁`.** If the
half-trajectory of `X₁` of a configuration from `p` to `r` is broken, the configuration is the
composite at the target, at some critical point `w` of `f₁`, of a configuration from `p` to `w` and
an unbroken trajectory of `X₁` from `w` to `r`. -/
theorem exists_morseContinuationSpaceTargetComp_eq {p : M} {r : criticalPoints 𝓘(ℝ, E') f₁}
    {uv : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p r}
    (huv : uv.val.2 ∈ (hX₁.neg hf₁).morseLatourCellBoundary (-c₁) r) :
    ∃ (w : criticalPoints 𝓘(ℝ, E') f₁) (e : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p w)
      (b : hX₁.morseBrokenTrajectorySpace c₁ w r),
      b ∉ hX₁.morseBrokenTrajectorySpaceBoundary c₁ w r ∧
        hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ p w r (e, b) = uv := by
  -- Split the half-trajectory of `-X₁` at its first break, and read the unbroken trajectory of
  -- `-X₁` backwards as an unbroken trajectory of `X₁`.
  obtain ⟨y, a, v, ha, hav⟩ :=
    (hX₁.neg hf₁).exists_morseLatourCellComp_eq_of_mem_morseLatourCellBoundary
      (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
      (x := Set.equivOfEq criticalPoints_neg.symm r) huv
  obtain ⟨b, rfl⟩ := (hX₁.morseBrokenTrajectorySpaceNegHomeomorph hf₁ c₁
    (Set.equivOfEq criticalPoints_neg y) r).surjective a
  obtain ⟨e, he⟩ := exists_morseContinuationSpaceTargetComp_eq_of_morseLatourCellComp_eq hc₁
    (w := Set.equivOfEq criticalPoints_neg y) hav
  exact ⟨Set.equivOfEq criticalPoints_neg y, e, b,
    fun hb ↦ ha
      ((hX₁.morseBrokenTrajectorySpaceNegHomeomorph_mem_morseBrokenTrajectorySpaceBoundary_iff
        hf₁ c₁).2 hb), he⟩

/-- **The boundary of a continuation space is the union of the images of the composition maps.**
If no level of `c₀` is a critical value of `f₀`, no level of `c₁` is a critical value of `f₁`, and
the levels are dense between the critical values, a configuration from `x` to `r` is broken
exactly when it is broken at the source, along a trajectory of `X₀` from `x` to some critical
point `y` of `f₀`, or at the target, along a trajectory of `X₁` from some critical point `y` of
`f₁` to `r`. -/
theorem morseContinuationSpaceBoundary_eq_iUnion_range (x : criticalPoints 𝓘(ℝ, E) f₀)
    (r : criticalPoints 𝓘(ℝ, E') f₁)
    (hdense₀ : ∀ y : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
    (hdense₁ : ∀ y : criticalPoints 𝓘(ℝ, E') f₁, Ioo (f₁ r) (f₁ y) ⊆ closure (range c₁)) :
    hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x r =
      (⋃ y, range (hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x y r)) ∪
        ⋃ y, range (hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x y r) := by
  refine subset_antisymm (fun uv huv ↦ ?_) (union_subset
    (iUnion_subset fun y ↦ range_subset_iff.2
      (morseContinuationSpaceSourceComp_mem_morseContinuationSpaceBoundary hc₀ (hdense₀ y)))
    (iUnion_subset fun y ↦ range_subset_iff.2
      (morseContinuationSpaceTargetComp_mem_morseContinuationSpaceBoundary hc₁ (hdense₁ y))))
  rcases huv with h | h
  · -- Broken at the source: split at the first break.
    obtain ⟨y, a, d, -, rfl⟩ := exists_morseContinuationSpaceSourceComp_eq hc₀ h
    exact Or.inl (mem_iUnion.2 ⟨y, (a, d), rfl⟩)
  · -- Broken at the target: split at the last break.
    obtain ⟨y, e, b, -, rfl⟩ := exists_morseContinuationSpaceTargetComp_eq hc₁ h
    exact Or.inr (mem_iUnion.2 ⟨y, (e, b), rfl⟩)

end Boundary

/-! ### Compactness -/

/-- **The continuation spaces of Morse–Smale pseudo-gradients are compact.** If `X₀` and `X₁` are
Morse–Smale and the countably many levels `c₀` and `c₁` contain no critical point of `f₀` and of
`f₁` respectively, every continuation space is compact: it is the closed subset of the product of
two compact Latour cells where `φ` sends the end of the first to the end of the second. -/
theorem IsMorseSmale.compactSpace_morseContinuationSpace [Countable ι]
    {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁} (φ : C(M, M'))
    (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hf₁ : IsMorse 𝓘(ℝ, E') f₁) {c₀ c₁ : ι → ℝ}
    (hreg₀ : ∀ i y, f₀ y = c₀ i → mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f₀ y ≠ 0)
    (hreg₁ : ∀ i y, f₁ y = c₁ i → mfderiv 𝓘(ℝ, E') 𝓘(ℝ) f₁ y ≠ 0) (p : M) (r : M') :
    CompactSpace (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p r) := by
  have := h₀.compactSpace_morseLatourCell hf₀ hreg₀ p
  have := (h₁.neg hf₁).compactSpace_morseLatourCell hf₁.neg (c := -c₁)
    (fun i y hy ↦ mfderiv_neg_eq_zero_iff.not.2 (hreg₁ i y (neg_injective hy))) r
  refine isCompact_iff_compactSpace.1 (IsClosed.isCompact ?_)
  exact isClosed_eq
    (φ.continuous.comp (continuous_fst.comp (continuous_subtypeVal.comp continuous_fst)))
    (continuous_fst.comp (continuous_subtypeVal.comp continuous_snd))

end IsAdaptedPseudoGradient

end TauCeti
