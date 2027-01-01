/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Space

/-!
# Spaces of broken continuation trajectories along a homotopy

Let `f₀` be a smooth function on a compact boundaryless manifold `M` and `f₁` a Morse function on
a compact boundaryless manifold `M'`, with adapted pseudo-gradients `X₀` and `X₁`, and let
`Φ : [0, 1] × M → M'` be a homotopy between the maps `Φ 0` and `Φ 1`. The spaces of broken
continuation trajectories along each map `Φ λ`
(`TauCeti.IsAdaptedPseudoGradient.morseContinuationSpace`) carry the continuation chain systems
whose continuation maps model the direct maps `(Φ λ)_*` of Morse homology with DG coefficients.
Comparing the two ends of `Φ` takes one more dimension: the continuation trajectories along all the
maps `Φ λ` at once. This file constructs these spaces, in every dimension, with the composition
maps and the two end inclusions of the spaces `H x y` of a parametrized chain system
(`TauCeti.ParametrizedChainSystem`) between the continuation chain systems along `Φ 0` and along
`Φ 1`.

The **parametrized space** along `Φ` from `p` to `r`
(`TauCeti.IsAdaptedPseudoGradient.morseParametrizedSpace`) consists of the triples `(λ, a, b)` of a
parameter `λ ∈ [0, 1]`, a broken half-trajectory `a` of `X₀` leaving `p` (a point of the Latour
cell of `p` for `X₀`) and a broken half-trajectory `b` of `-X₁` leaving `r` (a point of the Latour
cell of `r` for `-X₁`) such that `Φ λ` sends the end of `a` to the end of `b`. Its slice at `λ` is
the continuation space along `Φ λ`: including the latter at the parameter `λ`
(`TauCeti.IsAdaptedPseudoGradient.morseParametrizedSpaceIncl`) is a closed embedding onto the
configurations with parameter `λ`
(`TauCeti.IsAdaptedPseudoGradient.isClosedEmbedding_morseParametrizedSpaceIncl`,
`TauCeti.IsAdaptedPseudoGradient.range_morseParametrizedSpaceIncl`). Its unbroken interior, where
`0 < λ < 1` and neither half-trajectory is broken, is a copy of the parametrized intersection
`{(λ, y) | 0 < λ < 1, y ∈ W^u_{X₀}(p), Φ λ y ∈ W^s_{X₁}(r)}`
(`TauCeti.IsAdaptedPseudoGradient.exists_homeomorph_compl_morseParametrizedSpaceBoundary`), and so
is the same set of pairs read in `ℝ × M` through any `Ψ : ℝ → M → M'` agreeing with `Φ` on
`[0, 1] × M`
(`TauCeti.IsAdaptedPseudoGradient.exists_homeomorph_compl_morseParametrizedSpaceBoundary_uncurry`),
the form in which a smooth homotopy cuts out a manifold. It is
compact when `f₀` is also Morse, `X₀` and `X₁` are Morse–Smale, and the countably many levels
contain no critical points
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.compactSpace_morseParametrizedSpace`).

As for a single map, a configuration breaks at the source, along a broken trajectory of `X₀`
(`TauCeti.IsAdaptedPseudoGradient.morseParametrizedSpaceSourceComp`), or at the target, along a
broken trajectory of `X₁` (`TauCeti.IsAdaptedPseudoGradient.morseParametrizedSpaceTargetComp`);
neither changes the parameter. At the parameter `λ` they are the composition maps of the
continuation space along `Φ λ`, placed at `λ`, so their laws are those of the continuation spaces
(`TauCeti.IsAdaptedPseudoGradient.morseContinuationSpaceSourceComp_assoc` and its siblings).
With the composition maps `ι` and `ι'` of the trajectory spaces of `X₀` and of `X₁`, the
composition maps `κ_λ` and `κ'_λ` of the continuation spaces along `Φ λ` and the end inclusions
`j_λ`, they satisfy the laws that make the parametrized sum of a parametrized chain system a cycle
(`TauCeti.cubicalChainDifferential_parametrizedChainSum`):

* `κH (ι (a, b), c) = κH (a, κH (b, c))`
  (`TauCeti.IsAdaptedPseudoGradient.morseParametrizedSpaceSourceComp_assoc`);
* `κH' (κH (a, b), c) = κH (a, κH' (b, c))`
  (`TauCeti.IsAdaptedPseudoGradient.morseParametrizedSpaceTargetComp_sourceComp`);
* `κH' (κH' (a, b), c) = κH' (a, ι' (b, c))`
  (`TauCeti.IsAdaptedPseudoGradient.morseParametrizedSpaceTargetComp_assoc`);
* `j_λ (κ_λ (u, v)) = κH (u, j_λ v)` and `j_λ (κ'_λ (u, v)) = κH' (j_λ u, v)`
  (`TauCeti.IsAdaptedPseudoGradient.morseParametrizedSpaceIncl_morseContinuationSpaceSourceComp`,
  `TauCeti.IsAdaptedPseudoGradient.morseParametrizedSpaceIncl_morseContinuationSpaceTargetComp`).

The **boundary** of the parametrized space, the configurations at the ends `λ = 0` and `λ = 1` or
with a broken half-trajectory (`TauCeti.IsAdaptedPseudoGradient.morseParametrizedSpaceBoundary`),
is exactly the union of the images of the two end inclusions and of the two kinds of composition
maps, when the levels avoid the critical values and are dense between them
(`TauCeti.IsAdaptedPseudoGradient.morseParametrizedSpaceBoundary_eq_iUnion_range`).

Neither the fundamental chains of these spaces nor their evaluation into Moore loops is
constructed here. The chains are the input of a parametrized chain system, and the push-forwards
of such chains along an evaluation form a parametrized cocycle
(`TauCeti.ParametrizedChainSystem.parametrizedCocycle`), the chain homotopy between the
continuation maps along `Φ 0` and along `Φ 1`.

## Main definitions

* `TauCeti.IsAdaptedPseudoGradient.morseParametrizedSpace`: the space of broken continuation
  trajectories along the homotopy `Φ` from `p` to `r`.
* `TauCeti.IsAdaptedPseudoGradient.morseParametrizedSpaceBoundary`: its configurations at the ends
  of the homotopy or with a broken half-trajectory.
* `TauCeti.IsAdaptedPseudoGradient.morseParametrizedSpaceIncl`: the inclusion of the continuation
  space along `Φ λ` as the slice at `λ`.
* `TauCeti.IsAdaptedPseudoGradient.morseParametrizedSpaceSourceComp`,
  `TauCeti.IsAdaptedPseudoGradient.morseParametrizedSpaceTargetComp`: the composition maps,
  breaking at the source and at the target.

## Main results

* `TauCeti.IsAdaptedPseudoGradient.morseParametrizedSpaceSourceComp_assoc`,
  `TauCeti.IsAdaptedPseudoGradient.morseParametrizedSpaceTargetComp_sourceComp`,
  `TauCeti.IsAdaptedPseudoGradient.morseParametrizedSpaceTargetComp_assoc`: the composition maps
  are associative.
* `TauCeti.IsAdaptedPseudoGradient.morseParametrizedSpaceIncl_morseContinuationSpaceSourceComp`,
  `TauCeti.IsAdaptedPseudoGradient.morseParametrizedSpaceIncl_morseContinuationSpaceTargetComp`:
  the slice inclusions commute with the composition maps.
* `TauCeti.IsAdaptedPseudoGradient.isClosedEmbedding_morseParametrizedSpaceIncl`,
  `TauCeti.IsAdaptedPseudoGradient.range_morseParametrizedSpaceIncl`: the slice inclusion at `λ` is
  a closed embedding onto the configurations with parameter `λ`.
* `TauCeti.IsAdaptedPseudoGradient.morseParametrizedSpaceBoundary_eq_iUnion_range`: the boundary
  is the union of the images of the end inclusions and of the composition maps.
* `TauCeti.IsAdaptedPseudoGradient.exists_homeomorph_compl_morseParametrizedSpaceBoundary`: the
  unbroken interior is a copy of the parametrized intersection.
* `TauCeti.IsAdaptedPseudoGradient.exists_homeomorph_compl_morseParametrizedSpaceBoundary_uncurry`:
  the same, read in `ℝ × M` through a family `Ψ : ℝ → M → M'` agreeing with `Φ` on `[0, 1] × M`.
* `TauCeti.IsAdaptedPseudoGradient.isEmpty_morseParametrizedSpace_of_mapsTo`: along a homotopy of
  maps of sublevels, the parametrized space from a point of the sublevel to a point above the level
  is empty.
* `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.compactSpace_morseParametrizedSpace`: for Morse
  functions with Morse–Smale pseudo-gradients and regular levels, the parametrized spaces are
  compact.

## References

* J.-F. Barraud, O. Cornea, *Lagrangian intersections and the Serre spectral sequence*, Ann. of
  Math. 166 (2007), 657–722, Section 2 and Appendix A.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 6 (the parametrized spaces
  of continuation trajectories and the chain homotopies between continuation maps).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §1.4, Definition 1.11.
-/

public section

open Function Set Topology unitInterval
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

/-! ### The parametrized spaces -/

section Space

variable (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (Φ : C(I × M, M'))
  (hX₁ : IsAdaptedPseudoGradient f₁ X₁) (hf₁ : IsMorse 𝓘(ℝ, E') f₁) (c₀ c₁ : ι → ℝ)

/-- **The space of broken continuation trajectories along the homotopy `Φ` from `p` to `r`**: the
triples of a parameter `λ ∈ [0, 1]`, a broken half-trajectory of `X₀` leaving `p`, recorded on the
levels `c₀` of `f₀` (a point of the Latour cell of `p` for `X₀`), and a broken half-trajectory of
`-X₁` leaving `r`, recorded on the levels `-c₁` of `-f₁` (a point of the Latour cell of `r` for
`-X₁`), such that `Φ λ` sends the end of the first to the end of the second. Its slice at `λ` is
the continuation space along `Φ λ`. -/
def morseParametrizedSpace (p : M) (r : M') :
    Set (I × (hX₀.morseLatourCell c₀ p × (hX₁.neg hf₁).morseLatourCell (-c₁) r)) :=
  {w | Φ (w.1, (w.2.1 : M × (c₀ ⁻¹' Iio (f₀ p) → M)).1) =
    (w.2.2 : M' × ((-c₁) ⁻¹' Iio ((-f₁) r) → M')).1}

/-- **The boundary of the parametrized space from `p` to `r`**: its configurations at one of the
two ends `λ = 0` and `λ = 1` of the homotopy, or in which one of the two half-trajectories is
broken, that is, lies in the boundary of its Latour cell. -/
def morseParametrizedSpaceBoundary (p : M) (r : M') :
    Set (hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ p r) :=
  {w | w.val.1 = 0 ∨ w.val.1 = 1 ∨ w.val.2.1 ∈ hX₀.morseLatourCellBoundary c₀ p ∨
    w.val.2.2 ∈ (hX₁.neg hf₁).morseLatourCellBoundary (-c₁) r}

variable {hX₀ Φ hX₁ hf₁ c₀ c₁}

/-- Membership in a parametrized space. -/
@[simp]
theorem mem_morseParametrizedSpace {p : M} {r : M'}
    {w : I × (hX₀.morseLatourCell c₀ p × (hX₁.neg hf₁).morseLatourCell (-c₁) r)} :
    w ∈ hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ p r ↔
      Φ (w.1, (w.2.1 : M × (c₀ ⁻¹' Iio (f₀ p) → M)).1) =
        (w.2.2 : M' × ((-c₁) ⁻¹' Iio ((-f₁) r) → M')).1 :=
  Iff.rfl

/-- Membership in the boundary of a parametrized space. -/
@[simp]
theorem mem_morseParametrizedSpaceBoundary {p : M} {r : M'}
    {w : hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ p r} :
    w ∈ hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ p r ↔
      w.val.1 = 0 ∨ w.val.1 = 1 ∨ w.val.2.1 ∈ hX₀.morseLatourCellBoundary c₀ p ∨
        w.val.2.2 ∈ (hX₁.neg hf₁).morseLatourCellBoundary (-c₁) r :=
  Iff.rfl

/-- **The unbroken interior configurations.** A configuration lies outside the boundary of the
parametrized space exactly when its parameter lies in the open interval `(0, 1)` and both of its
half-trajectories are unbroken: the first records a point of the unstable manifold of `p` for `X₀`,
and the second a point of the unstable manifold of `r` for `-X₁`. -/
theorem notMem_morseParametrizedSpaceBoundary {p : M} {r : M'}
    {w : hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ p r} :
    w ∉ hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ p r ↔
      w.val.1 ∈ Ioo 0 1 ∧
        (w.val.2.1 : M × (c₀ ⁻¹' Iio (f₀ p) → M)) ∈
          hX₀.morseUnstableRecords p ((c₀ ⁻¹' Iio (f₀ p)).domRestrict c₀) ∧
        (w.val.2.2 : M' × ((-c₁) ⁻¹' Iio ((-f₁) r) → M')) ∈
          (hX₁.neg hf₁).morseUnstableRecords r (((-c₁) ⁻¹' Iio ((-f₁) r)).domRestrict (-c₁)) := by
  simp only [mem_morseParametrizedSpaceBoundary, mem_morseLatourCellBoundary, not_or, not_not,
    mem_Ioo, unitInterval.pos_iff_ne_zero, unitInterval.lt_one_iff_ne_one, and_assoc, ne_eq]

/-- **The end of an unbroken interior configuration from `p` to `r`**: its parameter lies in
`(0, 1)`, the end of its half-trajectory of `X₀` lies in the unstable manifold of `p` for `X₀`, and
`Φ λ` sends it into the stable manifold of `r` for `X₁`. -/
theorem mem_inter_preimage_stableSet_of_notMem_morseParametrizedSpaceBoundary
    {p : M} {r : M'} {w : hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ p r}
    (hw : w ∉ hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ p r) :
    (w.val.1, (w.val.2.1 : M × (c₀ ⁻¹' Iio (f₀ p) → M)).1) ∈
      (Ioo 0 1 ×ˢ hX₀.flow.unstableSet p) ∩ Φ ⁻¹' hX₁.flow.stableSet r := by
  obtain ⟨ht, h₀, h₁⟩ := notMem_morseParametrizedSpaceBoundary.1 hw
  refine ⟨⟨ht, (hX₀.mem_morseUnstableRecords.1 h₀).1⟩, ?_⟩
  rw [mem_preimage, hX₁.stableSet_eq_unstableSet_neg hf₁, mem_morseParametrizedSpace.1 w.property]
  exact ((hX₁.neg hf₁).mem_morseUnstableRecords.1 h₁).1

/-- **Parametrized spaces of a homotopy of maps of sublevels.** If every map `Φ t` of the homotopy
sends `{f₀ ≤ a}` into `{f₁ ≤ b}`, the parametrized space along `Φ` from a point `p` with `f₀ p ≤ a`
to a point `r` with `b < f₁ r` is empty: its slice at `t` is the continuation space along `Φ t`,
which is empty. -/
theorem isEmpty_morseParametrizedSpace_of_mapsTo {a b : ℝ}
    (hΦ : ∀ t, MapsTo (Φ.curry t) {m | f₀ m ≤ a} {m | f₁ m ≤ b}) {p : M} {r : M'}
    (hp : f₀ p ≤ a) (hr : b < f₁ r) :
    IsEmpty (hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ p r) :=
  ⟨fun w ↦ (isEmpty_morseContinuationSpace_of_mapsTo (hX₁ := hX₁) (hf₁ := hf₁) (hΦ w.val.1) hp
    hr).false
    ⟨w.val.2, mem_morseContinuationSpace.2 (mem_morseParametrizedSpace.1 w.property)⟩⟩

/-- **The unbroken interior of a parametrized space along `Φ` is the parametrized intersection.**
Reading off the parameter and the end of the half-trajectory of `X₀` identifies the unbroken
interior configurations from `p` to `r` with the pairs `(λ, y)` of a parameter `0 < λ < 1` and a
point `y` of the unstable manifold of `p` for `X₀` that `Φ λ` sends into the stable manifold of `r`
for `X₁`. -/
theorem exists_homeomorph_compl_morseParametrizedSpaceBoundary (p : M) (r : M') :
    ∃ Ψ : ↥(hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ p r)ᶜ ≃ₜ
        ↥((Ioo 0 1 ×ˢ hX₀.flow.unstableSet p) ∩ Φ ⁻¹' hX₁.flow.stableSet r),
      ∀ w, (Ψ w : I × M) = (w.val.val.1, (w.val.val.2.1 : M × (c₀ ⁻¹' Iio (f₀ p) → M)).1) := by
  have hs : hX₁.flow.stableSet r = (hX₁.neg hf₁).flow.unstableSet r :=
    hX₁.stableSet_eq_unstableSet_neg hf₁ r
  -- The records of the points of the two unstable manifolds form copies of them.
  obtain ⟨Φ₀, hΦ₀⟩ :=
    hX₀.exists_homeomorph_morseUnstableRecords (c := (c₀ ⁻¹' Iio (f₀ p)).domRestrict c₀)
      fun i ↦ i.property
  obtain ⟨Φ₁, hΦ₁⟩ := (hX₁.neg hf₁).exists_homeomorph_morseUnstableRecords
    (c := ((-c₁) ⁻¹' Iio ((-f₁) r)).domRestrict (-c₁)) fun i ↦ i.property
  -- The records of the point `q.2` in the unstable manifold of `p` for `X₀`, and of `Φ q` in the
  -- unstable manifold of `r` for `-X₁`, for `q` in the parametrized intersection.
  let rec₀ (q : ↥((Ioo 0 1 ×ˢ hX₀.flow.unstableSet p) ∩ Φ ⁻¹' hX₁.flow.stableSet r)) :=
    Φ₀.symm ⟨(q : I × M).2, q.property.1.2⟩
  let rec₁ (q : ↥((Ioo 0 1 ×ˢ hX₀.flow.unstableSet p) ∩ Φ ⁻¹' hX₁.flow.stableSet r)) :=
    Φ₁.symm ⟨Φ q, hs ▸ q.property.2⟩
  have hend₀ (q) : (rec₀ q : M × (c₀ ⁻¹' Iio (f₀ p) → M)).1 = (q : I × M).2 :=
    (hΦ₀ _).symm.trans (congrArg Subtype.val (Φ₀.apply_symm_apply _))
  have hend₁ (q) : (rec₁ q : M' × ((-c₁) ⁻¹' Iio ((-f₁) r) → M')).1 = Φ q :=
    (hΦ₁ _).symm.trans (congrArg Subtype.val (Φ₁.apply_symm_apply _))
  exact ⟨
    { toFun w := ⟨(w.val.val.1, (w.val.val.2.1 : M × (c₀ ⁻¹' Iio (f₀ p) → M)).1),
        mem_inter_preimage_stableSet_of_notMem_morseParametrizedSpaceBoundary w.property⟩
      invFun q := ⟨⟨((q : I × M).1, ⟨rec₀ q, mem_morseLatourCell.2
          (hX₀.morseUnstableRecords_subset_morseBrokenUnstableRecords (fun i ↦ i.property)
            (rec₀ q).property)⟩,
        ⟨rec₁ q, mem_morseLatourCell.2
          ((hX₁.neg hf₁).morseUnstableRecords_subset_morseBrokenUnstableRecords
            (fun i ↦ i.property) (rec₁ q).property)⟩),
          (congrArg (fun y ↦ Φ ((q : I × M).1, y)) (hend₀ q)).trans (hend₁ q).symm⟩,
        notMem_morseParametrizedSpaceBoundary.2
          ⟨q.property.1.1, (rec₀ q).property, (rec₁ q).property⟩⟩
      left_inv w := by
        -- An unbroken interior configuration is its parameter with the pair of records of its end
        -- and of the image of its end under `Φ λ`.
        obtain ⟨-, h₀, h₁⟩ := notMem_morseParametrizedSpaceBoundary.1 w.property
        refine Subtype.ext (Subtype.ext (Prod.ext rfl (Prod.ext (Subtype.ext ?_)
          (Subtype.ext ?_)))) <;> dsimp only
        · exact congrArg Subtype.val
            ((Φ₀.symm_apply_eq (x := ⟨_, h₀⟩)).2 (Subtype.ext (hΦ₀ ⟨_, h₀⟩).symm))
        · exact congrArg Subtype.val ((Φ₁.symm_apply_eq (x := ⟨_, h₁⟩)).2
            (Subtype.ext ((hΦ₁ ⟨_, h₁⟩).trans w.val.property.symm).symm))
      right_inv q := Subtype.ext (Prod.ext rfl (hend₀ q))
      continuous_toFun := by fun_prop
      continuous_invFun := by
        have hcont₀ : Continuous rec₀ :=
          Φ₀.symm.continuous.comp ((continuous_snd.comp continuous_subtypeVal).subtype_mk _)
        have hcont₁ : Continuous rec₁ :=
          Φ₁.symm.continuous.comp ((Φ.continuous.comp continuous_subtypeVal).subtype_mk _)
        fun_prop },
    fun _ ↦ rfl⟩

/-- **The unbroken interior of a parametrized space, read in `ℝ × M`.** If `Ψ : ℝ → M → M'`
agrees on `[0, 1] × M` with the homotopy `Φ`, reading off the parameter and the end of the
half-trajectory of `X₀` identifies the unbroken interior configurations of the parametrized space
from `p` to `r` along `Φ` with the pairs `(λ, y)` of `ℝ × M` with `0 < λ < 1`, `y ∈ W^u_{X₀}(p)`
and `Ψ λ y ∈ W^s_{X₁}(r)`. -/
theorem exists_homeomorph_compl_morseParametrizedSpaceBoundary_uncurry {Ψ : ℝ → M → M'}
    (hΨΦ : ∀ (t : I) (y : M), Ψ t y = Φ (t, y)) (p : M) (r : M') :
    ∃ Θ : ↥(hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ p r)ᶜ ≃ₜ
        ↥(Ioo 0 1 ×ˢ hX₀.flow.unstableSet p ∩ uncurry Ψ ⁻¹' hX₁.flow.stableSet r),
      ∀ w, (Θ w : ℝ × M) =
        ((w.val.val.1 : ℝ), (w.val.val.2.1 : M × (c₀ ⁻¹' Iio (f₀ p) → M)).1) := by
  obtain ⟨Θ, hΘ⟩ := exists_homeomorph_compl_morseParametrizedSpaceBoundary (hX₀ := hX₀) (Φ := Φ)
    (hX₁ := hX₁) (hf₁ := hf₁) (c₀ := c₀) (c₁ := c₁) p r
  -- The parametrized intersection inside `[0, 1] × M` is a copy of the one inside `ℝ × M`.
  have hmem (w : I × M) :
      w ∈ (Ioo 0 1 ×ˢ hX₀.flow.unstableSet p) ∩ Φ ⁻¹' hX₁.flow.stableSet r ↔
        ((w.1 : ℝ), w.2) ∈ Ioo 0 1 ×ˢ hX₀.flow.unstableSet p ∩
          uncurry Ψ ⁻¹' hX₁.flow.stableSet r := by
    simp only [mem_inter_iff, mem_prod, mem_Ioo, mem_preimage, uncurry_apply_pair, hΨΦ,
      unitInterval.coe_pos, unitInterval.coe_lt_one, Prod.mk.eta]
  let e : ↥((Ioo 0 1 ×ˢ hX₀.flow.unstableSet p) ∩ Φ ⁻¹' hX₁.flow.stableSet r) ≃ₜ
      ↥(Ioo 0 1 ×ˢ hX₀.flow.unstableSet p ∩ uncurry Ψ ⁻¹' hX₁.flow.stableSet r) :=
    { toFun w := ⟨((w.val.1 : ℝ), w.val.2), (hmem _).1 w.property⟩
      invFun z := ⟨(⟨z.val.1, Ioo_subset_Icc_self z.property.1.1⟩, z.val.2), (hmem _).2 z.property⟩
      left_inv _ := rfl
      right_inv _ := rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact ⟨Θ.trans e, fun w ↦ by simp [e, hΘ]⟩

end Space

/-! ### The slices -/

section Slice

variable (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (Φ : C(I × M, M'))
  (hX₁ : IsAdaptedPseudoGradient f₁ X₁) (hf₁ : IsMorse 𝓘(ℝ, E') f₁) (c₀ c₁ : ι → ℝ)

/-- **The slice inclusion at `λ`**: a continuation configuration along the map `Φ λ`, placed at
the parameter `λ`. For `λ = 0` and `λ = 1` these are the inclusions `j₀` and `j₁` of the two ends
of the homotopy. -/
def morseParametrizedSpaceIncl (t : I) (p : M) (r : M') :
    C(hX₀.morseContinuationSpace (Φ.curry t) hX₁ hf₁ c₀ c₁ p r,
      hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ p r) where
  toFun uv := ⟨(t, uv.val), mem_morseParametrizedSpace.2 <|
    (Φ.curry_apply t _).symm.trans (mem_morseContinuationSpace.1 uv.property)⟩
  continuous_toFun := by fun_prop

variable {hX₀ Φ hX₁ hf₁ c₀ c₁}

/-- The configuration underlying the slice inclusion: the parameter `λ`, and the unchanged pair of
half-trajectories. -/
@[simp]
theorem coe_morseParametrizedSpaceIncl_apply (t : I) (p : M) (r : M')
    (uv : hX₀.morseContinuationSpace (Φ.curry t) hX₁ hf₁ c₀ c₁ p r) :
    (hX₀.morseParametrizedSpaceIncl Φ hX₁ hf₁ c₀ c₁ t p r uv).val = (t, uv.val) :=
  (rfl)

/-- **The slice at `λ` is the image of the slice inclusion**: the configurations with parameter
`λ` are exactly the continuation configurations along `Φ λ`. -/
theorem range_morseParametrizedSpaceIncl (t : I) (p : M) (r : M') :
    range (hX₀.morseParametrizedSpaceIncl Φ hX₁ hf₁ c₀ c₁ t p r) = {w | w.val.1 = t} := by
  refine subset_antisymm (range_subset_iff.2 fun _ ↦ rfl) fun w (hw : w.val.1 = t) ↦ ?_
  obtain ⟨⟨s, uv⟩, hsuv⟩ := w
  obtain rfl : s = t := hw
  exact ⟨⟨uv, mem_morseContinuationSpace.2 ((Φ.curry_apply s _).trans hsuv)⟩, rfl⟩

/-- **The slice inclusion at `λ` is a closed embedding.** -/
theorem isClosedEmbedding_morseParametrizedSpaceIncl (t : I) (p : M) (r : M') :
    IsClosedEmbedding (hX₀.morseParametrizedSpaceIncl Φ hX₁ hf₁ c₀ c₁ t p r) := by
  refine ⟨?_, ?_⟩
  · -- Followed by the inclusion of the parametrized space, it is `uv ↦ (t, uv)` on the continuation
    -- space, an embedding.
    refine IsEmbedding.of_comp (map_continuous _) continuous_subtypeVal ?_
    exact (isEmbedding_prodMkRight t).comp IsEmbedding.subtypeVal
  · rw [range_morseParametrizedSpaceIncl]
    exact isClosed_eq (continuous_fst.comp continuous_subtypeVal) continuous_const

/-- **The slice inclusions at the two ends take values in the boundary.** -/
theorem morseParametrizedSpaceIncl_mem_morseParametrizedSpaceBoundary {t : I} (ht : t = 0 ∨ t = 1)
    {p : M} {r : M'} (uv : hX₀.morseContinuationSpace (Φ.curry t) hX₁ hf₁ c₀ c₁ p r) :
    hX₀.morseParametrizedSpaceIncl Φ hX₁ hf₁ c₀ c₁ t p r uv ∈
      hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ p r := by
  rcases ht with ht | ht
  · exact Or.inl ht
  · exact Or.inr (Or.inl ht)

/-- **The images of the two end inclusions are disjoint.** -/
theorem disjoint_range_morseParametrizedSpaceIncl_zero_one (p : M) (r : M') :
    Disjoint (range (hX₀.morseParametrizedSpaceIncl Φ hX₁ hf₁ c₀ c₁ 0 p r))
      (range (hX₀.morseParametrizedSpaceIncl Φ hX₁ hf₁ c₀ c₁ 1 p r)) := by
  simp only [range_morseParametrizedSpaceIncl]
  exact disjoint_left.2 fun w h₀ h₁ ↦ zero_ne_one ((h₀ : w.val.1 = 0).symm.trans h₁)

end Slice

/-! ### The composition maps -/

section Comp

variable (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (Φ : C(I × M, M'))
  (hX₁ : IsAdaptedPseudoGradient f₁ X₁) (hf₁ : IsMorse 𝓘(ℝ, E') f₁) {c₀ c₁ : ι → ℝ}
  (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x)

/-- **The composition maps breaking at the source**: a broken trajectory of `X₀` from `x` to `y`,
followed by a configuration from `y` to `r` at the parameter `λ`, is their composite as a
continuation configuration along `Φ λ`
(`TauCeti.IsAdaptedPseudoGradient.morseContinuationSpaceSourceComp`), placed at `λ`: the
trajectories are concatenated at `y` by the composition maps of the Latour cells of `X₀`. -/
noncomputable def morseParametrizedSpaceSourceComp
    (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x) (x y : criticalPoints 𝓘(ℝ, E) f₀)
    (r : M') :
    C(hX₀.morseBrokenTrajectorySpace c₀ x y × hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ y r,
      hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ x r) where
  toFun w := hX₀.morseParametrizedSpaceIncl Φ hX₁ hf₁ c₀ c₁ w.2.val.1 x r
    (hX₀.morseContinuationSpaceSourceComp (Φ.curry w.2.val.1) hX₁ hf₁ hc₀ x y r
      (w.1, ⟨w.2.val.2, mem_morseContinuationSpace.2 ((Φ.curry_apply _ _).trans w.2.property)⟩))
  continuous_toFun := by
    refine continuous_induced_rng.2 ?_
    simp only [comp_def, coe_morseParametrizedSpaceIncl_apply,
      coe_morseContinuationSpaceSourceComp_apply]
    fun_prop

/-- The configuration underlying a composite breaking at the source: the unchanged parameter, the
composite in the Latour cell of `X₀`, and the unchanged half-trajectory of `-X₁`. -/
@[simp]
theorem coe_morseParametrizedSpaceSourceComp_apply (x y : criticalPoints 𝓘(ℝ, E) f₀) (r : M')
    (w : hX₀.morseBrokenTrajectorySpace c₀ x y × hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ y r) :
    (hX₀.morseParametrizedSpaceSourceComp Φ hX₁ hf₁ hc₀ x y r w).val =
      (w.2.val.1, hX₀.morseLatourCellComp hc₀ x y (w.1, w.2.val.2.1), w.2.val.2.2) := by
  simp only [morseParametrizedSpaceSourceComp, ContinuousMap.coe_mk,
    coe_morseParametrizedSpaceIncl_apply, coe_morseContinuationSpaceSourceComp_apply]

/-- **The composition maps breaking at the target**: a configuration from `p` to `y` at the
parameter `λ`, followed by a broken trajectory of `X₁` from `y` to `z`, is their composite as a
continuation configuration along `Φ λ`
(`TauCeti.IsAdaptedPseudoGradient.morseContinuationSpaceTargetComp`), placed at `λ`. Read
backwards, the trajectory is a broken trajectory of `-X₁` from `z` to `y`, put in front of the
half-trajectory of `-X₁` leaving `y` by the composition maps of the Latour cells of `-X₁`. -/
noncomputable def morseParametrizedSpaceTargetComp
    (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x) (p : M)
    (y z : criticalPoints 𝓘(ℝ, E') f₁) :
    C(hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ p y × hX₁.morseBrokenTrajectorySpace c₁ y z,
      hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ p z) where
  toFun w := hX₀.morseParametrizedSpaceIncl Φ hX₁ hf₁ c₀ c₁ w.1.val.1 p z
    (hX₀.morseContinuationSpaceTargetComp (Φ.curry w.1.val.1) hX₁ hf₁ hc₁ p y z
      (⟨w.1.val.2, mem_morseContinuationSpace.2 ((Φ.curry_apply _ _).trans w.1.property)⟩, w.2))
  continuous_toFun := by
    refine continuous_induced_rng.2 ?_
    simp only [comp_def, coe_morseParametrizedSpaceIncl_apply,
      coe_morseContinuationSpaceTargetComp_apply]
    fun_prop

/-- The configuration underlying a composite breaking at the target: the unchanged parameter and
half-trajectory of `X₀`, and the composite in the Latour cell of `-X₁` of the backward reading of
the trajectory of `X₁`. -/
@[simp]
theorem coe_morseParametrizedSpaceTargetComp_apply (p : M) (y z : criticalPoints 𝓘(ℝ, E') f₁)
    (w : hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ p y × hX₁.morseBrokenTrajectorySpace c₁ y z) :
    (hX₀.morseParametrizedSpaceTargetComp Φ hX₁ hf₁ hc₁ p y z w).val =
      (w.1.val.1, w.1.val.2.1, (hX₁.neg hf₁).morseLatourCellComp
        (neg_apply_ne_of_forall_criticalPoints_ne hc₁) (Set.equivOfEq criticalPoints_neg.symm z)
        (Set.equivOfEq criticalPoints_neg.symm y)
        (hX₁.morseBrokenTrajectorySpaceNegHomeomorph hf₁ c₁ y z w.2, w.1.val.2.2)) := by
  simp only [morseParametrizedSpaceTargetComp, ContinuousMap.coe_mk,
    coe_morseParametrizedSpaceIncl_apply, coe_morseContinuationSpaceTargetComp_apply]
  -- The two sides differ only in proof arguments.
  rfl

/-- **The composition maps breaking at the source are associative** with the composition maps of
the trajectory spaces of `X₀`, in the form of the hypothesis `hκH` of
`TauCeti.cubicalChainDifferential_parametrizedChainSum`. -/
theorem morseParametrizedSpaceSourceComp_assoc (x w z : criticalPoints 𝓘(ℝ, E) f₀) (r : M')
    (a : hX₀.morseBrokenTrajectorySpace c₀ x w) (b : hX₀.morseBrokenTrajectorySpace c₀ w z)
    (d : hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ z r) :
    hX₀.morseParametrizedSpaceSourceComp Φ hX₁ hf₁ hc₀ x z r
        (hX₀.morseBrokenTrajectorySpaceComp hc₀ x w z (a, b), d) =
      hX₀.morseParametrizedSpaceSourceComp Φ hX₁ hf₁ hc₀ x w r
        (a, hX₀.morseParametrizedSpaceSourceComp Φ hX₁ hf₁ hc₀ w z r (b, d)) :=
  congrArg (hX₀.morseParametrizedSpaceIncl Φ hX₁ hf₁ c₀ c₁ d.val.1 x r)
    (hX₀.morseContinuationSpaceSourceComp_assoc (Φ.curry d.val.1) hX₁ hf₁ hc₀ x w z r a b _)

/-- **The two kinds of composition maps commute**: breaking at the source and then at the target
is breaking at the target and then at the source, in the form of the hypothesis `hκHκH'` of
`TauCeti.cubicalChainDifferential_parametrizedChainSum`. -/
theorem morseParametrizedSpaceTargetComp_sourceComp (x w : criticalPoints 𝓘(ℝ, E) f₀)
    (z y : criticalPoints 𝓘(ℝ, E') f₁) (a : hX₀.morseBrokenTrajectorySpace c₀ x w)
    (b : hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ w z)
    (d : hX₁.morseBrokenTrajectorySpace c₁ z y) :
    hX₀.morseParametrizedSpaceTargetComp Φ hX₁ hf₁ hc₁ x z y
        (hX₀.morseParametrizedSpaceSourceComp Φ hX₁ hf₁ hc₀ x w z (a, b), d) =
      hX₀.morseParametrizedSpaceSourceComp Φ hX₁ hf₁ hc₀ x w y
        (a, hX₀.morseParametrizedSpaceTargetComp Φ hX₁ hf₁ hc₁ w z y (b, d)) :=
  congrArg (hX₀.morseParametrizedSpaceIncl Φ hX₁ hf₁ c₀ c₁ b.val.1 x y)
    (hX₀.morseContinuationSpaceTargetComp_sourceComp (Φ.curry b.val.1) hX₁ hf₁ hc₀ hc₁ x w z y a
      _ d)

/-- **The composition maps breaking at the target are associative** with the composition maps of
the trajectory spaces of `X₁`, in the form of the hypothesis `hκH'` of
`TauCeti.cubicalChainDifferential_parametrizedChainSum`. -/
theorem morseParametrizedSpaceTargetComp_assoc (p : M) (w z y : criticalPoints 𝓘(ℝ, E') f₁)
    (a : hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ p w)
    (b : hX₁.morseBrokenTrajectorySpace c₁ w z) (d : hX₁.morseBrokenTrajectorySpace c₁ z y) :
    hX₀.morseParametrizedSpaceTargetComp Φ hX₁ hf₁ hc₁ p z y
        (hX₀.morseParametrizedSpaceTargetComp Φ hX₁ hf₁ hc₁ p w z (a, b), d) =
      hX₀.morseParametrizedSpaceTargetComp Φ hX₁ hf₁ hc₁ p w y
        (a, hX₁.morseBrokenTrajectorySpaceComp hc₁ w z y (b, d)) :=
  congrArg (hX₀.morseParametrizedSpaceIncl Φ hX₁ hf₁ c₀ c₁ a.val.1 p y)
    (hX₀.morseContinuationSpaceTargetComp_assoc (Φ.curry a.val.1) hX₁ hf₁ hc₁ p w z y _ b d)

/-- **The slice inclusions commute with breaking at the source**: a continuation configuration
along `Φ λ` broken at the source, placed at `λ`, is the configuration placed at `λ` broken at the
source. This is the hypothesis `hj₀κ`, respectively `hj₁κ`, of
`TauCeti.cubicalChainDifferential_parametrizedChainSum` for `λ = 0`, respectively `λ = 1`. -/
theorem morseParametrizedSpaceIncl_morseContinuationSpaceSourceComp (t : I)
    (x z : criticalPoints 𝓘(ℝ, E) f₀) (r : M') (u : hX₀.morseBrokenTrajectorySpace c₀ x z)
    (v : hX₀.morseContinuationSpace (Φ.curry t) hX₁ hf₁ c₀ c₁ z r) :
    hX₀.morseParametrizedSpaceIncl Φ hX₁ hf₁ c₀ c₁ t x r
        (hX₀.morseContinuationSpaceSourceComp (Φ.curry t) hX₁ hf₁ hc₀ x z r (u, v)) =
      hX₀.morseParametrizedSpaceSourceComp Φ hX₁ hf₁ hc₀ x z r
        (u, hX₀.morseParametrizedSpaceIncl Φ hX₁ hf₁ c₀ c₁ t z r v) :=
  (rfl)

/-- **The slice inclusions commute with breaking at the target**: a continuation configuration
along `Φ λ` broken at the target, placed at `λ`, is the configuration placed at `λ` broken at the
target. This is the hypothesis `hj₀κ'`, respectively `hj₁κ'`, of
`TauCeti.cubicalChainDifferential_parametrizedChainSum` for `λ = 0`, respectively `λ = 1`. -/
theorem morseParametrizedSpaceIncl_morseContinuationSpaceTargetComp (t : I) (p : M)
    (z y : criticalPoints 𝓘(ℝ, E') f₁)
    (u : hX₀.morseContinuationSpace (Φ.curry t) hX₁ hf₁ c₀ c₁ p z)
    (v : hX₁.morseBrokenTrajectorySpace c₁ z y) :
    hX₀.morseParametrizedSpaceIncl Φ hX₁ hf₁ c₀ c₁ t p y
        (hX₀.morseContinuationSpaceTargetComp (Φ.curry t) hX₁ hf₁ hc₁ p z y (u, v)) =
      hX₀.morseParametrizedSpaceTargetComp Φ hX₁ hf₁ hc₁ p z y
        (hX₀.morseParametrizedSpaceIncl Φ hX₁ hf₁ c₀ c₁ t p z u, v) :=
  (rfl)

end Comp

/-! ### The boundary -/

section Boundary

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {Φ : C(I × M, M')}
  {hX₁ : IsAdaptedPseudoGradient f₁ X₁} {hf₁ : IsMorse 𝓘(ℝ, E') f₁} {c₀ c₁ : ι → ℝ}
  (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x)

/-- **The composites breaking at the source lie in the boundary.** If the levels `c₀` are dense
between `f₀ y` and `f₀ x`, a configuration broken at the source along a trajectory of `X₀` from `x`
to `y` is broken. -/
theorem morseParametrizedSpaceSourceComp_mem_morseParametrizedSpaceBoundary
    {x y : criticalPoints 𝓘(ℝ, E) f₀} {r : M'} (hdense : Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
    (w : hX₀.morseBrokenTrajectorySpace c₀ x y × hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ y r) :
    hX₀.morseParametrizedSpaceSourceComp Φ hX₁ hf₁ hc₀ x y r w ∈
      hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ x r := by
  refine Or.inr (Or.inr (Or.inl ?_))
  rw [coe_morseParametrizedSpaceSourceComp_apply hX₀ Φ hX₁ hf₁ hc₀]
  exact hX₀.morseLatourCellComp_mem_morseLatourCellBoundary hc₀ hdense _

/-- **The composites breaking at the target are broken at the target.** If the levels `c₁` are
dense between `f₁ z` and `f₁ y`, the half-trajectory of `X₁` of a configuration broken at the target
along a trajectory of `X₁` from `y` to `z` is broken. -/
theorem snd_snd_morseParametrizedSpaceTargetComp_mem_morseLatourCellBoundary {p : M}
    {y z : criticalPoints 𝓘(ℝ, E') f₁} (hdense : Ioo (f₁ z) (f₁ y) ⊆ closure (range c₁))
    (w : hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ p y × hX₁.morseBrokenTrajectorySpace c₁ y z) :
    (hX₀.morseParametrizedSpaceTargetComp Φ hX₁ hf₁ hc₁ p y z w).val.2.2 ∈
      (hX₁.neg hf₁).morseLatourCellBoundary (-c₁) z := by
  rw [coe_morseParametrizedSpaceTargetComp_apply hX₀ Φ hX₁ hf₁ hc₁]
  -- The levels `-c₁` are dense between `-f₁ y` and `-f₁ z`.
  exact (hX₁.neg hf₁).morseLatourCellComp_mem_morseLatourCellBoundary
    (neg_apply_ne_of_forall_criticalPoints_ne hc₁) (x := Set.equivOfEq criticalPoints_neg.symm z)
    (y := Set.equivOfEq criticalPoints_neg.symm y) (Ioo_neg_neg_subset_closure_range_neg hdense) _

/-- **The composites breaking at the target lie in the boundary.** If the levels `c₁` are dense
between `f₁ z` and `f₁ y`, a configuration broken at the target along a trajectory of `X₁` from `y`
to `z` is broken. -/
theorem morseParametrizedSpaceTargetComp_mem_morseParametrizedSpaceBoundary {p : M}
    {y z : criticalPoints 𝓘(ℝ, E') f₁} (hdense : Ioo (f₁ z) (f₁ y) ⊆ closure (range c₁))
    (w : hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ p y × hX₁.morseBrokenTrajectorySpace c₁ y z) :
    hX₀.morseParametrizedSpaceTargetComp Φ hX₁ hf₁ hc₁ p y z w ∈
      hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ p z :=
  Or.inr (Or.inr (Or.inr
    (snd_snd_morseParametrizedSpaceTargetComp_mem_morseLatourCellBoundary hc₁ hdense w)))

/-- **The boundary of a parametrized space is the union of the images of the end inclusions and of
the composition maps.** If no level of `c₀` is a critical value of `f₀`, no level of `c₁` is a
critical value of `f₁`, and the levels are dense between the critical values, a configuration from
`x` to `r` lies in the boundary exactly when it is a continuation configuration along `Φ 0` or
along `Φ 1` placed at that end, or it is broken at the source, along a trajectory of `X₀` from `x`
to some critical point `y` of `f₀`, or at the target, along a trajectory of `X₁` from some critical
point `y` of `f₁` to `r`. -/
theorem morseParametrizedSpaceBoundary_eq_iUnion_range (x : criticalPoints 𝓘(ℝ, E) f₀)
    (r : criticalPoints 𝓘(ℝ, E') f₁)
    (hdense₀ : ∀ y : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
    (hdense₁ : ∀ y : criticalPoints 𝓘(ℝ, E') f₁, Ioo (f₁ r) (f₁ y) ⊆ closure (range c₁)) :
    hX₀.morseParametrizedSpaceBoundary Φ hX₁ hf₁ c₀ c₁ x r =
      range (hX₀.morseParametrizedSpaceIncl Φ hX₁ hf₁ c₀ c₁ 0 x r) ∪
        range (hX₀.morseParametrizedSpaceIncl Φ hX₁ hf₁ c₀ c₁ 1 x r) ∪
        (⋃ y, range (hX₀.morseParametrizedSpaceSourceComp Φ hX₁ hf₁ hc₀ x y r)) ∪
        ⋃ y, range (hX₀.morseParametrizedSpaceTargetComp Φ hX₁ hf₁ hc₁ x y r) := by
  refine subset_antisymm (fun w hw ↦ ?_) (union_subset (union_subset (union_subset
    (range_subset_iff.2 (morseParametrizedSpaceIncl_mem_morseParametrizedSpaceBoundary
      (Or.inl rfl)))
    (range_subset_iff.2 (morseParametrizedSpaceIncl_mem_morseParametrizedSpaceBoundary
      (Or.inr rfl))))
    (iUnion_subset fun y ↦ range_subset_iff.2
      (morseParametrizedSpaceSourceComp_mem_morseParametrizedSpaceBoundary hc₀ (hdense₀ y))))
    (iUnion_subset fun y ↦ range_subset_iff.2
      (morseParametrizedSpaceTargetComp_mem_morseParametrizedSpaceBoundary hc₁ (hdense₁ y))))
  rcases hw with h | h | h
  · -- At the end `λ = 0`: the slice there.
    exact Or.inl (Or.inl (Or.inl ((range_morseParametrizedSpaceIncl _ _ _).ge h)))
  · -- At the end `λ = 1`: the slice there.
    exact Or.inl (Or.inl (Or.inr ((range_morseParametrizedSpaceIncl _ _ _).ge h)))
  · -- Broken: read in the continuation space along `Φ λ`, the configuration is broken there, so it
    -- is a composite of continuation configurations along `Φ λ`, placed at `λ`.
    let uv : hX₀.morseContinuationSpace (Φ.curry w.val.1) hX₁ hf₁ c₀ c₁ x r :=
      ⟨w.val.2, mem_morseContinuationSpace.2 ((Φ.curry_apply _ _).trans w.property)⟩
    -- Placed back at its parameter, `uv` is `w` (the pair `(w.val.1, w.val.2)` is `w.val`).
    have hw : hX₀.morseParametrizedSpaceIncl Φ hX₁ hf₁ c₀ c₁ w.val.1 x r uv = w := Subtype.ext rfl
    rcases (morseContinuationSpaceBoundary_eq_iUnion_range hc₀ hc₁ x r hdense₀ hdense₁).subset
      (mem_morseContinuationSpaceBoundary.2 h : uv ∈ _) with huv | huv
    · obtain ⟨y, ⟨a, u⟩, hau⟩ := mem_iUnion.1 huv
      exact Or.inl (Or.inr (mem_iUnion.2
        ⟨y, (a, hX₀.morseParametrizedSpaceIncl Φ hX₁ hf₁ c₀ c₁ w.val.1 y r u),
          (morseParametrizedSpaceIncl_morseContinuationSpaceSourceComp hX₀ Φ hX₁ hf₁ hc₀ _ x y r
            a u).symm.trans
            ((congrArg (hX₀.morseParametrizedSpaceIncl Φ hX₁ hf₁ c₀ c₁ _ x r) hau).trans hw)⟩))
    · obtain ⟨y, ⟨u, b⟩, hub⟩ := mem_iUnion.1 huv
      exact Or.inr (mem_iUnion.2
        ⟨y, (hX₀.morseParametrizedSpaceIncl Φ hX₁ hf₁ c₀ c₁ w.val.1 x y u, b),
          (morseParametrizedSpaceIncl_morseContinuationSpaceTargetComp hX₀ Φ hX₁ hf₁ hc₁ _ x y r
            u b).symm.trans
            ((congrArg (hX₀.morseParametrizedSpaceIncl Φ hX₁ hf₁ c₀ c₁ _ x r) hub).trans hw)⟩)

end Boundary

/-! ### Compactness -/

/-- **The parametrized spaces of Morse–Smale pseudo-gradients are compact.** If `X₀` and `X₁` are
Morse–Smale and the countably many levels `c₀` and `c₁` contain no critical point of `f₀` and of
`f₁` respectively, every parametrized space is compact: it is the closed subset of the product of
`[0, 1]` and two compact Latour cells where `Φ λ` sends the end of the first half-trajectory to
the end of the second. -/
theorem IsMorseSmale.compactSpace_morseParametrizedSpace [Countable ι]
    {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁} (Φ : C(I × M, M'))
    (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hf₁ : IsMorse 𝓘(ℝ, E') f₁) {c₀ c₁ : ι → ℝ}
    (hreg₀ : ∀ i y, f₀ y = c₀ i → mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f₀ y ≠ 0)
    (hreg₁ : ∀ i y, f₁ y = c₁ i → mfderiv 𝓘(ℝ, E') 𝓘(ℝ) f₁ y ≠ 0) (p : M) (r : M') :
    CompactSpace (hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ p r) := by
  have := isCompact_iff_compactSpace.1 (h₀.isCompact_morseLatourCell hf₀ hreg₀ p)
  have := isCompact_iff_compactSpace.1 ((h₁.neg hf₁).isCompact_morseLatourCell hf₁.neg
    (c := -c₁) (fun i y hy ↦ mfderiv_neg_eq_zero_iff.not.2 (hreg₁ i y (neg_injective hy))) r)
  refine isCompact_iff_compactSpace.1 (IsClosed.isCompact ?_)
  exact isClosed_eq (by fun_prop) (by fun_prop)

end IsAdaptedPseudoGradient

end TauCeti
