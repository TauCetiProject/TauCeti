/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region
public import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Parametrized

/-!
# Continuation cocycles of regions along a homotopy of evaluation maps

Let `f₀` and `f₁` be Morse functions on closed manifolds `M` and `M'` with Morse–Smale adapted
pseudo-gradients, let `W₀` and `W₁` be regions saturated for their sublevels
(`TauCeti.IsSublevelSaturated`), and let `φ : M → M'` send `W₀` into `W₁`. The trajectories in the
two regions are evaluated into Moore loops of a based space `(Y, y₀)` through maps `θ₀ : W₀ → Y` and
`θ : W₁ → Y` sending the critical points to `y₀`. This file constructs a continuation cocycle from
the Barraud–Cornea cocycle of `W₀` for `θ₀` to that of `W₁` for `θ`, from a homotopy `H` on `W₀`
from `θ₀` to `θ ∘ φ`.

A continuation configuration along `φ` consists of a broken half-trajectory `a` of `X₀` from a
critical point in `W₀` to a point `m`, and a broken half-trajectory `b` of `X₁` from `φ m` to a
critical point in `W₁`. Its evaluation (`TauCeti.IsAdaptedPseudoGradient.regionTrackEvaluation`) is
the Moore loop

`(θ₀ ∘ a) · (t ↦ H (t, m)) · (θ ∘ b)`.

It is multiplicative when the configuration breaks, on either side, so the chains of a continuation
chain system along `φ` are pushed forward to a continuation cocycle
(`TauCeti.IsAdaptedPseudoGradient.regionTrackCocycle`). No condition is needed on the images under
`φ` of the critical points in `W₀`, in contrast to
`TauCeti.IsAdaptedPseudoGradient.regionContinuationCocycle`, which evaluates the whole configuration
through `θ`.

The construction has a version with a parameter. Let `Φ : [0, 1] × M → M'` send `W₀` into `W₁` at
every time, and let `K t` be homotopies from `θ₀` to `θ ∘ Φ t` depending continuously on `t`.
Evaluating the configurations at the parameter `t` along `K t` pushes the chains of a parametrized
chain system along `Φ` forward to a parametrized cocycle between the continuation cocycles of
`(Φ 0, K 0)` and `(Φ 1, K 1)` (`TauCeti.IsAdaptedPseudoGradient.regionParametrizedTrackCocycle`).
Hence the continuation maps of the two ends are chain homotopic.

## Main definitions

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `regionTrackEvaluation`: the evaluation of the continuation configurations along a homotopy.
* `regionTrackCocycle`: the continuation cocycle of `φ` and `H`.
* `regionParametrizedTrackEvaluation`, `regionParametrizedTrackCocycle`: their versions with a
  parameter.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `regionTrackEvaluation_morseContinuationSpaceSourceComp`,
  `regionTrackEvaluation_morseContinuationSpaceTargetComp`: the evaluation is multiplicative.
* `regionParametrizedTrackEvaluation_comp_morseParametrizedSpaceIncl`: on a slice, the evaluation
  with a parameter is the evaluation of the slice.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 6 and 9.
-/

public section

noncomputable section

open CategoryTheory Set unitInterval
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M']
  {f₀ : M → ℝ} {f₁ : M' → ℝ} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X₁ : (x : M') → TangentSpace 𝓘(ℝ, E') x} {ι : Type*} [Countable ι]

variable (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
  (hf₁ : IsMorse 𝓘(ℝ, E') f₁) {c₀ c₁ : ι → ℝ}
  {W₀ : Set M} {W₁ : Set M'} (hW₀ : IsSublevelSaturated f₀ W₀) (hW₁ : IsSublevelSaturated f₁ W₁)
  (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
  (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x)
  (hdense₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
  (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E') f₁, Ioo (f₁ y) (f₁ x) ⊆ closure (range c₁))

/-! ### The evaluation of continuation configurations -/

variable {Y : Type*} [TopologicalSpace Y] {θ₀ : C(W₀, Y)} {θ : C(W₁, Y)} {y₀ : Y}
  (hθ₀ : ∀ x : criticalPointsIn 𝓘(ℝ, E) f₀ W₀, θ₀ ⟨x, x.property⟩ = y₀)
  (hθ : ∀ x : criticalPointsIn 𝓘(ℝ, E') f₁ W₁, θ ⟨x, x.property⟩ = y₀)

include hW₀ h₀ hf₀ hc₀ hdense₀ in
/-- The point at which the two halves of a continuation configuration from `W₀` meet lies in `W₁`,
when `φ` sends `W₀` into `W₁`. -/
theorem snd_val_fst_mem_of_mapsTo {φ : C(M, M')} (hφ : MapsTo φ W₀ W₁)
    (p : criticalPointsIn 𝓘(ℝ, E) f₀ W₀) {r : M'}
    (w : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p r) : w.val.2.val.1 ∈ W₁ := by
  rw [← mem_morseContinuationSpace.1 w.property,
    ← hX₀.coe_target_regionLatourPath hf₀ hdense₀ hW₀ hc₀ h₀ p w.val.1]
  exact hφ (Subtype.property _)

/-- The two halves of a continuation configuration between saturated regions meet, as Moore paths in
the two regions: `φ` sends the end of the first to the start of the second. -/
theorem mapsToRestrict_target_regionLatourPath {φ : C(M, M')} (hφ : MapsTo φ W₀ W₁)
    (p : criticalPointsIn 𝓘(ℝ, E) f₀ W₀) (r : criticalPointsIn 𝓘(ℝ, E') f₁ W₁)
    (w : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p r) :
    φ.mapsToRestrict hφ (hX₀.regionLatourPath hf₀ hdense₀ hW₀ hc₀ h₀ p w.val.1).target =
      (hX₁.regionNegLatourPath hf₁ hdense₁ hW₁ hc₁ h₁ r
        ⟨w.val.2, hX₀.snd_val_fst_mem_of_mapsTo hX₁ hf₁ hW₀ h₀ hf₀ hc₀ hdense₀ hφ p w⟩).source := by
  rw [source_regionNegLatourPath]
  refine Subtype.ext ?_
  rw [ContinuousMap.coe_mapsToRestrict_apply, coe_target_regionLatourPath]
  exact mem_morseContinuationSpace.1 w.property

section Evaluation

variable (φ : C(M, M')) (hφ : MapsTo φ W₀ W₁) (H : θ₀.Homotopy (θ.comp (φ.mapsToRestrict hφ)))

/-- **The evaluation of the continuation configurations between saturated regions along a homotopy
of evaluation maps.** Let `φ` send `W₀` into `W₁`, and let `H` be a homotopy from `θ₀ : W₀ → Y` to
`θ ∘ φ`, for `θ : W₁ → Y`. A configuration along `φ` is a broken half-trajectory of `X₀` ending at a
point `m` of `W₀`, and one of `X₁` starting at `φ m`. Its Moore loop is the first one mapped by
`θ₀`, followed by the track of `H` at `m`, followed by the second one mapped by `θ`. -/
def regionTrackEvaluation (p : criticalPointsIn 𝓘(ℝ, E) f₀ W₀)
    (r : criticalPointsIn 𝓘(ℝ, E') f₁ W₁) :
    C(hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p r, MooreLoopSpace Y y₀) where
  toFun w := ⟨(hX₀.regionLatourPath hf₀ hdense₀ hW₀ hc₀ h₀ p w.val.1).mapTrack H
      (hX₁.regionNegLatourPath hf₁ hdense₁ hW₁ hc₁ h₁ r
        ⟨w.val.2, hX₀.snd_val_fst_mem_of_mapsTo hX₁ hf₁ hW₀ h₀ hf₀ hc₀ hdense₀ hφ p w⟩)
      (hX₀.mapsToRestrict_target_regionLatourPath hX₁ hf₁ hW₀ hW₁ h₀ h₁ hf₀ hc₀ hc₁ hdense₀
        hdense₁ hφ p r w),
    by rw [MoorePath.source_mapTrack, source_regionLatourPath, hθ₀],
    by rw [MoorePath.target_mapTrack, target_regionNegLatourPath, hθ]⟩
  continuous_toFun := MooreLoopSpace.isEmbedding_toMoorePath.continuous_iff.2 <|
    Continuous.moorePath_mapTrack (l := fun _ ↦ ()) (φ := fun _ ↦ φ.mapsToRestrict hφ)
      (H := fun _ ↦ H) (H.continuous.comp continuous_snd) continuous_const
      ((map_continuous _).comp (continuous_fst.comp continuous_subtypeVal))
      ((map_continuous _).comp ((continuous_snd.comp continuous_subtypeVal).subtype_mk _)) _

/-- The Moore loop of a configuration is its first half mapped by `θ₀`, followed by the track of the
homotopy, followed by its second half mapped by `θ`. -/
@[simp]
theorem toMoorePath_regionTrackEvaluation (p : criticalPointsIn 𝓘(ℝ, E) f₀ W₀)
    (r : criticalPointsIn 𝓘(ℝ, E') f₁ W₁)
    (w : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p r) :
    (hX₀.regionTrackEvaluation hX₁ hf₁ hW₀ hW₁ h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ φ hφ H p r
        w).toMoorePath =
      (hX₀.regionLatourPath hf₀ hdense₀ hW₀ hc₀ h₀ p w.val.1).mapTrack H
        (hX₁.regionNegLatourPath hf₁ hdense₁ hW₁ hc₁ h₁ r
          ⟨w.val.2, hX₀.snd_val_fst_mem_of_mapsTo hX₁ hf₁ hW₀ h₀ hf₀ hc₀ hdense₀ hφ p w⟩)
        (hX₀.mapsToRestrict_target_regionLatourPath hX₁ hf₁ hW₀ hW₁ h₀ h₁ hf₀ hc₀ hc₁ hdense₀
        hdense₁ hφ p r w) :=
  (rfl)

/-- **The evaluation is multiplicative when a configuration breaks at the source.** -/
theorem regionTrackEvaluation_morseContinuationSpaceSourceComp
    (x y : criticalPointsIn 𝓘(ℝ, E) f₀ W₀) (r : criticalPointsIn 𝓘(ℝ, E') f₁ W₁)
    (a : hX₀.morseBrokenTrajectorySpace c₀ x y)
    (w : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ y r) :
    hX₀.regionTrackEvaluation hX₁ hf₁ hW₀ hW₁ h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ φ hφ H x r
        (hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x y r (a, w)) =
      mooreLoopEvaluation (hX₀.source_regionLevelPath hf₀ hdense₀ hW₀)
          (hX₀.target_regionLevelPath hf₀ hdense₀ hW₀) hθ₀ x y a *
        hX₀.regionTrackEvaluation hX₁ hf₁ hW₀ hW₁ h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ φ hφ H y
          r w :=
  MooreLoopSpace.ext <| by
    rw [MooreLoopSpace.toMoorePath_mul]
    simp only [toMoorePath_regionTrackEvaluation, toMoorePath_mooreLoopEvaluation,
      coe_morseContinuationSpaceSourceComp_apply, regionLatourPath_morseLatourCellComp]
    exact MoorePath.mapTrack_trans_left H _ _ _ _ _

/-- **The evaluation is multiplicative when a configuration breaks at the target.** -/
theorem regionTrackEvaluation_morseContinuationSpaceTargetComp
    (p : criticalPointsIn 𝓘(ℝ, E) f₀ W₀) (y z : criticalPointsIn 𝓘(ℝ, E') f₁ W₁)
    (w : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p y)
    (b : hX₁.morseBrokenTrajectorySpace c₁ y z) :
    hX₀.regionTrackEvaluation hX₁ hf₁ hW₀ hW₁ h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ φ hφ H p z
        (hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ p y z (w, b)) =
      hX₀.regionTrackEvaluation hX₁ hf₁ hW₀ hW₁ h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ φ hφ H p y
          w *
        mooreLoopEvaluation (hX₁.source_regionLevelPath hf₁ hdense₁ hW₁)
          (hX₁.target_regionLevelPath hf₁ hdense₁ hW₁) hθ y z b := by
  -- The second half of the composite is that of `w` followed by the trajectory `b`.
  have h := hX₀.symm_morseLatourPath_snd_morseContinuationSpaceTargetComp φ hX₁ h₁ hf₁ hc₁ hdense₁
    p y z w b
  have hsnd : hX₁.regionNegLatourPath hf₁ hdense₁ hW₁ hc₁ h₁ z
      ⟨(hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ p y z (w, b)).val.2,
        hX₀.snd_val_fst_mem_of_mapsTo hX₁ hf₁ hW₀ h₀ hf₀ hc₀ hdense₀ hφ p _⟩ =
      (hX₁.regionNegLatourPath hf₁ hdense₁ hW₁ hc₁ h₁ y
        ⟨w.val.2, hX₀.snd_val_fst_mem_of_mapsTo hX₁ hf₁ hW₀ h₀ hf₀ hc₀ hdense₀ hφ p w⟩).trans
        (hX₁.regionLevelPath hf₁ hdense₁ hW₁ y z b)
        (by rw [target_regionNegLatourPath, source_regionLevelPath]) := by
    refine MoorePath.map_subtypeVal_injective ?_
    rw [MoorePath.map_trans]
    simp only [map_subtypeVal_regionNegLatourPath, map_subtypeVal_regionLevelPath]
    exact h
  refine MooreLoopSpace.ext ?_
  rw [MooreLoopSpace.toMoorePath_mul]
  simp only [toMoorePath_regionTrackEvaluation, toMoorePath_mooreLoopEvaluation, hsnd]
  simp only [coe_morseContinuationSpaceTargetComp_apply]
  exact MoorePath.mapTrack_trans_right H _ _ _ _ _

end Evaluation

section ParametrizedEvaluation

variable (Φ : C(I × M, M')) (hΦ : ∀ t, MapsTo (Φ.curry t) W₀ W₁)
  (K : ∀ t, θ₀.Homotopy (θ.comp ((Φ.curry t).mapsToRestrict (hΦ t))))
  (hK : Continuous fun p : I × (I × W₀) ↦ K p.1 p.2)

/-- **The evaluation of the parametrized configurations between saturated regions along homotopies
of evaluation maps.** Let `Φ` be a homotopy sending `W₀` into `W₁` at every time, and let `K t` be
homotopies from `θ₀ : W₀ → Y` to `θ ∘ Φ t`, for `θ : W₁ → Y`, depending continuously on `t`. A
configuration at the parameter `t` is a continuation configuration along `Φ t`, and its Moore loop
is the evaluation of that configuration along `K t`. -/
def regionParametrizedTrackEvaluation (p : criticalPointsIn 𝓘(ℝ, E) f₀ W₀)
    (r : criticalPointsIn 𝓘(ℝ, E') f₁ W₁) :
    C(hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ p r, MooreLoopSpace Y y₀) where
  toFun w := hX₀.regionTrackEvaluation hX₁ hf₁ hW₀ hW₁ h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ
    (Φ.curry w.val.1) (hΦ _) (K w.val.1) p r ⟨w.val.2, mem_morseContinuationSpace.2
      ((Φ.curry_apply _ _).trans (mem_morseParametrizedSpace.1 w.property))⟩
  continuous_toFun := MooreLoopSpace.isEmbedding_toMoorePath.continuous_iff.2 <| by
    simp only [Function.comp_def, toMoorePath_regionTrackEvaluation]
    exact Continuous.moorePath_mapTrack hK (continuous_fst.comp continuous_subtypeVal)
      ((map_continuous _).comp
        (continuous_fst.comp (continuous_snd.comp continuous_subtypeVal)))
      ((map_continuous _).comp
        ((continuous_snd.comp (continuous_snd.comp continuous_subtypeVal)).subtype_mk _)) _

/-- The Moore loop of a parametrized configuration at the parameter `t` is that of the continuation
configuration along `Φ t` with the same two halves. -/
theorem regionParametrizedTrackEvaluation_apply_of_val_eq {p : criticalPointsIn 𝓘(ℝ, E) f₀ W₀}
    {r : criticalPointsIn 𝓘(ℝ, E') f₁ W₁} {w : hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ p r}
    {t : I} {u : hX₀.morseContinuationSpace (Φ.curry t) hX₁ hf₁ c₀ c₁ p r}
    (h : w.val = (t, u.val)) :
    hX₀.regionParametrizedTrackEvaluation hX₁ hf₁ hW₀ hW₁ h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ Φ
        hΦ K hK p r w =
      hX₀.regionTrackEvaluation hX₁ hf₁ hW₀ hW₁ h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ
        (Φ.curry t) (hΦ t) (K t) p r u := by
  obtain ⟨⟨t', w⟩, hw⟩ := w
  obtain ⟨u, hu⟩ := u
  cases h
  rfl

/-- **On the slice at `t`, the parametrized evaluation is the evaluation along `K t`.** -/
@[simp]
theorem regionParametrizedTrackEvaluation_comp_morseParametrizedSpaceIncl (t : I)
    (p : criticalPointsIn 𝓘(ℝ, E) f₀ W₀) (r : criticalPointsIn 𝓘(ℝ, E') f₁ W₁) :
    (hX₀.regionParametrizedTrackEvaluation hX₁ hf₁ hW₀ hW₁ h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ
        Φ hΦ K hK p r).comp (hX₀.morseParametrizedSpaceIncl Φ hX₁ hf₁ c₀ c₁ t p r) =
      hX₀.regionTrackEvaluation hX₁ hf₁ hW₀ hW₁ h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ
        (Φ.curry t) (hΦ t) (K t) p r :=
  ContinuousMap.ext fun _ ↦ hX₀.regionParametrizedTrackEvaluation_apply_of_val_eq hX₁ hf₁ hW₀ hW₁ h₀
    h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ Φ hΦ K hK (coe_morseParametrizedSpaceIncl_apply ..)

/-- The parametrized evaluation is multiplicative when a configuration breaks at the source. -/
theorem regionParametrizedTrackEvaluation_morseParametrizedSpaceSourceComp
    (x y : criticalPointsIn 𝓘(ℝ, E) f₀ W₀) (r : criticalPointsIn 𝓘(ℝ, E') f₁ W₁)
    (a : hX₀.morseBrokenTrajectorySpace c₀ x y)
    (w : hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ y r) :
    hX₀.regionParametrizedTrackEvaluation hX₁ hf₁ hW₀ hW₁ h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ Φ
        hΦ K hK x r (hX₀.morseParametrizedSpaceSourceComp Φ hX₁ hf₁ hc₀ x y r (a, w)) =
      mooreLoopEvaluation (hX₀.source_regionLevelPath hf₀ hdense₀ hW₀)
          (hX₀.target_regionLevelPath hf₀ hdense₀ hW₀) hθ₀ x y a *
        hX₀.regionParametrizedTrackEvaluation hX₁ hf₁ hW₀ hW₁ h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ hθ₀
          hθ Φ hΦ K hK y r w := by
  -- The composition preserves the parameter `w.val.1`, where it is the composition of the slice.
  rw [hX₀.regionParametrizedTrackEvaluation_apply_of_val_eq hX₁ hf₁ hW₀ hW₁ h₀ h₁ hf₀ hc₀ hc₁
      hdense₀ hdense₁ hθ₀ hθ Φ hΦ K hK (w := w) (t := w.val.1)
      (u := ⟨w.val.2, mem_morseContinuationSpace.2
        ((Φ.curry_apply _ _).trans (mem_morseParametrizedSpace.1 w.property))⟩) rfl,
    ← hX₀.regionTrackEvaluation_morseContinuationSpaceSourceComp hX₁ hf₁ hW₀ hW₁ h₀ h₁ hf₀ hc₀ hc₁
      hdense₀ hdense₁ hθ₀ hθ]
  apply regionParametrizedTrackEvaluation_apply_of_val_eq
  rw [coe_morseParametrizedSpaceSourceComp_apply, coe_morseContinuationSpaceSourceComp_apply]

/-- The parametrized evaluation is multiplicative when a configuration breaks at the target. -/
theorem regionParametrizedTrackEvaluation_morseParametrizedSpaceTargetComp
    (p : criticalPointsIn 𝓘(ℝ, E) f₀ W₀) (y z : criticalPointsIn 𝓘(ℝ, E') f₁ W₁)
    (w : hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ p y)
    (b : hX₁.morseBrokenTrajectorySpace c₁ y z) :
    hX₀.regionParametrizedTrackEvaluation hX₁ hf₁ hW₀ hW₁ h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ Φ
        hΦ K hK p z (hX₀.morseParametrizedSpaceTargetComp Φ hX₁ hf₁ hc₁ p y z (w, b)) =
      hX₀.regionParametrizedTrackEvaluation hX₁ hf₁ hW₀ hW₁ h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ
          Φ hΦ K hK p y w *
        mooreLoopEvaluation (hX₁.source_regionLevelPath hf₁ hdense₁ hW₁)
          (hX₁.target_regionLevelPath hf₁ hdense₁ hW₁) hθ y z b := by
  -- The composition preserves the parameter `w.val.1`, where it is the composition of the slice.
  rw [hX₀.regionParametrizedTrackEvaluation_apply_of_val_eq hX₁ hf₁ hW₀ hW₁ h₀ h₁ hf₀ hc₀ hc₁
      hdense₀ hdense₁ hθ₀ hθ Φ hΦ K hK (w := w) (t := w.val.1)
      (u := ⟨w.val.2, mem_morseContinuationSpace.2
        ((Φ.curry_apply _ _).trans (mem_morseParametrizedSpace.1 w.property))⟩) rfl,
    ← hX₀.regionTrackEvaluation_morseContinuationSpaceTargetComp hX₁ hf₁ hW₀ hW₁ h₀ h₁ hf₀ hc₀ hc₁
      hdense₀ hdense₁ hθ₀ hθ]
  apply regionParametrizedTrackEvaluation_apply_of_val_eq
  rw [coe_morseParametrizedSpaceTargetComp_apply, coe_morseContinuationSpaceTargetComp_apply]
  -- The two sides are the same configuration, written with the components of the pair `(w, b)`.
  rfl

end ParametrizedEvaluation

/-! ### The cocycles -/

section Cocycle

variable [Fintype (criticalPoints 𝓘(ℝ, E) f₀)] [Fintype (criticalPoints 𝓘(ℝ, E') f₁)]
  [DecidablePred (· ∈ W₀)] [DecidablePred (· ∈ W₁)]
  {R : Type*} [CommRing R]
  {S₀ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f₀ ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ)) (hX₀.morseBrokenTrajectorySpaceComp hc₀) R}
  {S₁ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E') f₁ ↦
    (manifoldMorseIndex 𝓘(ℝ, E') f₁ x : ℤ)) (hX₁.morseBrokenTrajectorySpaceComp hc₁) R}

section Single

variable (φ : C(M, M')) (hφ : MapsTo φ W₀ W₁) (H : θ₀.Homotopy (θ.comp (φ.mapsToRestrict hφ)))
  (T : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x y z) S₀ S₁)

/-- **The continuation cocycle between saturated regions along a homotopy of evaluation maps.** Let
`φ : M → M'` send `W₀` into `W₁`, and let `H` be a homotopy from `θ₀ : W₀ → Y` to `θ ∘ φ`, for
`θ : W₁ → Y`. The chains of a continuation chain system along `φ`, pushed into the Moore loops of
`Y` by `regionTrackEvaluation`, form a continuation cocycle from the Barraud–Cornea cocycle of `W₀`
evaluated by `θ₀` to that of `W₁` evaluated by `θ`. -/
def regionTrackCocycle :
    ContinuationCocycle (hX₀.regionBarraudCorneaCocycle hf₀ hdense₀ hW₀ hc₀ hθ₀ S₀)
      (hX₁.regionBarraudCorneaCocycle hf₁ hdense₁ hW₁ hc₁ hθ S₁) :=
  (T.restrict (criticalPointsIn 𝓘(ℝ, E) f₀ W₀) (criticalPointsIn 𝓘(ℝ, E') f₁ W₁)
    (hX₀.isEmpty_morseBrokenTrajectorySpace_of_mem_of_notMem hf₀ hdense₀ hW₀)
    (hX₁.isEmpty_morseBrokenTrajectorySpace_of_mem_of_notMem hf₁ hdense₁ hW₁)
    (hX₀.isEmpty_morseContinuationSpace_of_mem_of_notMem φ hX₁ hf₁ hW₀ hW₁ hφ h₀ h₁ hf₀ hc₀ hc₁
      hdense₀ hdense₁)).continuationCocycle
    (hX₀.regionTrackEvaluation hX₁ hf₁ hW₀ hW₁ h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ φ hφ H)
    (mooreLoopEvaluation_mul _ _ _
      (hX₀.regionLevelPath_morseBrokenTrajectorySpaceComp hf₀ hdense₀ hW₀ hc₀))
    (mooreLoopEvaluation_mul _ _ _
      (hX₁.regionLevelPath_morseBrokenTrajectorySpaceComp hf₁ hdense₁ hW₁ hc₁))
    (hX₀.regionTrackEvaluation_morseContinuationSpaceSourceComp hX₁ hf₁ hW₀ hW₁ h₀ h₁ hf₀ hc₀ hc₁
      hdense₀ hdense₁ hθ₀ hθ φ hφ H)
    (hX₀.regionTrackEvaluation_morseContinuationSpaceTargetComp hX₁ hf₁ hW₀ hW₁ h₀ h₁ hf₀ hc₀ hc₁
      hdense₀ hdense₁ hθ₀ hθ φ hφ H)

/-- The entries of the continuation cocycle between saturated regions along a homotopy of evaluation
maps are the push-forwards of the chains of the continuation chain system. -/
@[simp]
theorem regionTrackCocycle_ν (p : criticalPointsIn 𝓘(ℝ, E) f₀ W₀)
    (r : criticalPointsIn 𝓘(ℝ, E') f₁ W₁) :
    (hX₀.regionTrackCocycle hX₁ hf₁ hW₀ hW₁ h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ φ hφ H T).ν p
        r =
      cubicalChainSumMap R (hX₀.regionTrackEvaluation hX₁ hf₁ hW₀ hW₁ h₀ h₁ hf₀ hc₀ hc₁ hdense₀
        hdense₁ hθ₀ hθ φ hφ H p r) (T.chain p r) := by
  rw [regionTrackCocycle, ContinuationChainSystem.continuationCocycle_ν,
    ContinuationChainSystem.restrict_chain]

end Single

section Parametrized

variable (Φ : C(I × M, M')) (hΦ : ∀ t, MapsTo (Φ.curry t) W₀ W₁)
  (K : ∀ t, θ₀.Homotopy (θ.comp ((Φ.curry t).mapsToRestrict (hΦ t))))
  (hK : Continuous fun p : I × (I × W₀) ↦ K p.1 p.2)
  {T₀ : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceSourceComp (Φ.curry 0) hX₁ hf₁ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceTargetComp (Φ.curry 0) hX₁ hf₁ hc₁ x y z) S₀ S₁}
  {T₁ : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceSourceComp (Φ.curry 1) hX₁ hf₁ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceTargetComp (Φ.curry 1) hX₁ hf₁ hc₁ x y z) S₀ S₁}

/-- **The parametrized cocycle between saturated regions along homotopies of evaluation maps.** Let
`Φ` send `W₀` into `W₁` at every time, and let `K t` be homotopies from `θ₀` to `θ ∘ Φ t` depending
continuously on `t`. The chains of a parametrized chain system along `Φ`, pushed into the Moore
loops of `Y`, compare the continuation cocycles of the two ends of `Φ`, evaluated along `K 0` and
`K 1`. In particular the continuation maps of the two ends are chain homotopic
(`TauCeti.ParametrizedCocycle.homotopy`). -/
def regionParametrizedTrackCocycle
    (η : ParametrizedChainSystem
      (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
        hX₀.morseParametrizedSpaceSourceComp Φ hX₁ hf₁ hc₀ x y z)
      (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
        hX₀.morseParametrizedSpaceTargetComp Φ hX₁ hf₁ hc₁ x y z)
      (fun x y ↦ hX₀.morseParametrizedSpaceIncl Φ hX₁ hf₁ c₀ c₁ 0 x y)
      (fun x y ↦ hX₀.morseParametrizedSpaceIncl Φ hX₁ hf₁ c₀ c₁ 1 x y) T₀ T₁) :
    ParametrizedCocycle
      (hX₀.regionTrackCocycle hX₁ hf₁ hW₀ hW₁ h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ (Φ.curry 0)
        (hΦ 0) (K 0) T₀)
      (hX₀.regionTrackCocycle hX₁ hf₁ hW₀ hW₁ h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ (Φ.curry 1)
        (hΦ 1) (K 1) T₁) :=
  (η.restrict (criticalPointsIn 𝓘(ℝ, E) f₀ W₀) (criticalPointsIn 𝓘(ℝ, E') f₁ W₁)
    (hX₀.isEmpty_morseBrokenTrajectorySpace_of_mem_of_notMem hf₀ hdense₀ hW₀)
    (hX₁.isEmpty_morseBrokenTrajectorySpace_of_mem_of_notMem hf₁ hdense₁ hW₁)
    (fun p r hp hr ↦ ⟨fun w ↦ (hX₀.isEmpty_morseContinuationSpace_of_mem_of_notMem
      (Φ.curry w.val.1) hX₁ hf₁ hW₀ hW₁ (hΦ _) h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ p r hp hr).false
        ⟨w.val.2, mem_morseContinuationSpace.2
          ((Φ.curry_apply _ _).trans (mem_morseParametrizedSpace.1 w.property))⟩⟩)
    ).parametrizedCocycle
    (hX₀.regionParametrizedTrackEvaluation hX₁ hf₁ hW₀ hW₁ h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ
      Φ hΦ K hK)
    (mooreLoopEvaluation_mul _ _ _
      (hX₀.regionLevelPath_morseBrokenTrajectorySpaceComp hf₀ hdense₀ hW₀ hc₀))
    (mooreLoopEvaluation_mul _ _ _
      (hX₁.regionLevelPath_morseBrokenTrajectorySpaceComp hf₁ hdense₁ hW₁ hc₁))
    (hX₀.regionTrackEvaluation_morseContinuationSpaceSourceComp hX₁ hf₁ hW₀ hW₁ h₀ h₁ hf₀ hc₀ hc₁
      hdense₀ hdense₁ hθ₀ hθ (Φ.curry 0) (hΦ 0) (K 0))
    (hX₀.regionTrackEvaluation_morseContinuationSpaceTargetComp hX₁ hf₁ hW₀ hW₁ h₀ h₁ hf₀ hc₀ hc₁
      hdense₀ hdense₁ hθ₀ hθ (Φ.curry 0) (hΦ 0) (K 0))
    (hX₀.regionTrackEvaluation_morseContinuationSpaceSourceComp hX₁ hf₁ hW₀ hW₁ h₀ h₁ hf₀ hc₀ hc₁
      hdense₀ hdense₁ hθ₀ hθ (Φ.curry 1) (hΦ 1) (K 1))
    (hX₀.regionTrackEvaluation_morseContinuationSpaceTargetComp hX₁ hf₁ hW₀ hW₁ h₀ h₁ hf₀ hc₀ hc₁
      hdense₀ hdense₁ hθ₀ hθ (Φ.curry 1) (hΦ 1) (K 1))
    (hX₀.regionParametrizedTrackEvaluation_comp_morseParametrizedSpaceIncl hX₁ hf₁ hW₀ hW₁ h₀ h₁ hf₀
      hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ Φ hΦ K hK 0)
    (hX₀.regionParametrizedTrackEvaluation_comp_morseParametrizedSpaceIncl hX₁ hf₁ hW₀ hW₁ h₀ h₁ hf₀
      hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ Φ hΦ K hK 1)
    (hX₀.regionParametrizedTrackEvaluation_morseParametrizedSpaceSourceComp hX₁ hf₁ hW₀ hW₁ h₀ h₁
      hf₀ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ Φ hΦ K hK)
    (hX₀.regionParametrizedTrackEvaluation_morseParametrizedSpaceTargetComp hX₁ hf₁ hW₀ hW₁ h₀ h₁
      hf₀ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ Φ hΦ K hK)

/-- The entries of the parametrized cocycle between saturated regions are the push-forwards of the
chains of the parametrized chain system. -/
@[simp]
theorem regionParametrizedTrackCocycle_h
    (η : ParametrizedChainSystem
      (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
        hX₀.morseParametrizedSpaceSourceComp Φ hX₁ hf₁ hc₀ x y z)
      (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
        hX₀.morseParametrizedSpaceTargetComp Φ hX₁ hf₁ hc₁ x y z)
      (fun x y ↦ hX₀.morseParametrizedSpaceIncl Φ hX₁ hf₁ c₀ c₁ 0 x y)
      (fun x y ↦ hX₀.morseParametrizedSpaceIncl Φ hX₁ hf₁ c₀ c₁ 1 x y) T₀ T₁)
    (p : criticalPointsIn 𝓘(ℝ, E) f₀ W₀) (r : criticalPointsIn 𝓘(ℝ, E') f₁ W₁) :
    (hX₀.regionParametrizedTrackCocycle hX₁ hf₁ hW₀ hW₁ h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ Φ
        hΦ K hK η).h p r =
      cubicalChainSumMap R (hX₀.regionParametrizedTrackEvaluation hX₁ hf₁ hW₀ hW₁ h₀ h₁ hf₀ hc₀ hc₁
        hdense₀ hdense₁ hθ₀ hθ Φ hΦ K hK p r) (η.chain p r) := by
  rw [regionParametrizedTrackCocycle, ParametrizedChainSystem.parametrizedCocycle_h,
    ParametrizedChainSystem.restrict_chain]

end Parametrized

end Cocycle

end IsAdaptedPseudoGradient

end TauCeti
