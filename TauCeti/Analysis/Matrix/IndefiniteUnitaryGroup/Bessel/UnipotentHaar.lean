/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.FreeEntries
public import TauCeti.MeasureTheory.Constructions.Polish.Units
public import TauCeti.MeasureTheory.Group.Measure
public import TauCeti.MeasureTheory.Group.OrbitCutoff.Discrete
public import TauCeti.MeasureTheory.Group.Prod
public import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Bessel
public import TauCeti.Topology.Bases
public import TauCeti.Topology.Instances.Matrix
public import TauCeti.Topology.MetricSpace.Polish.Matrix

/-!
# The measure `μ⁰` on `U⁰` is a two-sided Haar measure with an orbit cutoff

Let `U⁰ = TauCeti.besselU0 ϱ (middleGram N)` be the group of complex isometries of the split form
of `diag(1_κ, -N)` that are block unitriangular for the levels and fix the frame, for `N ≠ 0`, and
let `μ⁰ = TauCeti.besselU0Volume ϱ κ N` be the pull-back of Lebesgue measure along the free entries
`c = (c₁, c₂, c₃)` (`Matrix.besselFreeEntries`).

In the free entries the product of `U⁰` is a skew translation
(`TauCeti.besselFreeEntries_mul`): `c(uv) = c(u) + c(v) + (0, q(c₁(u), c₁(v)))`, where the
correction `q(x, y)` (`TauCeti.besselFreeCoordsMulCorrection`) has the entries
`-Σ_i x_{ai} conj(y_{bi})` for `a < b` and `-Im Σ_i x_{ai} conj(y_{ai})` for `a < ϱ`; this is the
composition law `μ(uv) = μ(u) + μ(v) + ω(u)ᴴ ω(v)` of the coordinates `(ω, μ)` of `U⁰`, read in the
free entries. So left and right translations by an element of `U⁰` act on the free entries by maps
of the form `(x, y) ↦ (x + a, y + g(x))`, which preserve Lebesgue measure. Hence `μ⁰` is a left
and right invariant Haar measure on `U⁰`; it is σ-finite (`TauCeti.sigmaFinite_besselU0Volume`)
and, being two-sided invariant, invariant under inversion.

`U⁰` is closed in the unitary group `G_N` of the split form (`Matrix.isClosed_besselU0`), and `G_N`
is a closed subset of the matrices. So the action of `U⁰` on `G_N` by left multiplication is proper,
and `G_N` is σ-compact: the action has an orbit cutoff for `μ⁰`, a measurable
`β : G_N → ℝ≥0∞` with `∫⁻ u, β (u • y) ∂μ⁰ = 1` for every `y`. For `N = 1`, `G_N` is the real group
`G₁`: for an s-finite `U⁰`-invariant measure `μ` on `G₁`, the measure `μ⁰.cutoffMeasure μ` computes
the integrals over `U⁰ \ G₁` of measurable `U⁰`-invariant functions. The invariance properties and
the cutoff are instances, for `N` with `[NeZero N]`. With the canonical σ-algebras on `U⁰` and
`G_N`, which are Borel (`Units.borelSpace`), the invariance instances are found by instance search.

## Main results

* `TauCeti.isHaarMeasure_besselU0Volume`, `TauCeti.isMulRightInvariant_besselU0Volume`,
  `TauCeti.isInvInvariant_besselU0Volume`: `μ⁰` is a left Haar measure that is right invariant and
  invariant under inversion.
* `TauCeti.hasOrbitCutoff_besselU0Volume`: the action of `U⁰` on `G_N` by left multiplication has
  an orbit cutoff for `μ⁰`.

## References

* The statements follow the Lean project grh-lean (https://github.com/lsernau/grh-lean,
  Apache 2.0, Copyright 2026 Anthropic, PBC), file
  `src/Lib/DiscreteSeries/Bessel/UnipotentHaarMeasure.lean`, declarations
  `New.RealPlace.IsUnimodularHaar`, `New.RealPlace.isUnimodularHaar_besselHaar₀`,
  `New.RealPlace.exists_measurePreserving_freeEntries` and
  `New.RealPlace.IsUnimodularHaar.of_freeEntries`. There right invariance comes from right
  translations acting on the free entries through a unitriangular linear map, and the other
  properties from the uniqueness of Haar measure and the invariance of Haar measures under
  conjugation by the Bessel subgroup; here both translations are skew translations of the free
  entries, read off from the composition law of the coordinates `(ω, μ)`, and inversion invariance
  follows from two-sided invariance. The orbit cutoff comes from the existence of cutoffs for
  proper actions (`MeasureTheory.hasOrbitCutoff_of_properSMul`), as there.
* H. Xue, *Bessel models for real unitary groups: the tempered case*, Duke Math. J. 172 (2023).
* R. Beuzart-Plessis, *A local trace formula for the Gan–Gross–Prasad conjecture for unitary
  groups: the Archimedean case*, Astérisque 418 (2020), for the Bessel subgroups of unitary groups
  and their Haar measures.
-/

public section

open Matrix MeasureTheory Measure

namespace TauCeti

/-! ### Invariance of `μ⁰` -/

variable {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] {N : ℂ} [NeZero N]
  [MeasurableSpace (besselU0 ϱ (middleGram (κ := κ) N))]
  [BorelSpace (besselU0 ϱ (middleGram (κ := κ) N))]

/-- A self-map of `U⁰` that acts on the free entries by a skew translation
`(x, y) ↦ (x + a, y + g(x))`, with `g` continuous, preserves `μ⁰`: skew translations preserve
Lebesgue measure. -/
private theorem measurePreserving_besselU0Volume_of_skew (a : Fin ϱ → κ → ℂ)
    {g : (Fin ϱ → κ → ℂ) → ({p : Fin ϱ × Fin ϱ // p.1 < p.2} → ℂ) × (Fin ϱ → ℝ)}
    (hg : Continuous g)
    {f : besselU0 ϱ (middleGram (κ := κ) N) → besselU0 ϱ (middleGram (κ := κ) N)}
    (hf : ∀ u, besselFreeEntries ((f u : GL (BesselIndex ϱ κ) ℂ) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) =
      ((besselFreeEntries ((u : GL (BesselIndex ϱ κ) ℂ) :
          Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)).1 + a,
        (besselFreeEntries ((u : GL (BesselIndex ϱ κ) ℂ) :
          Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)).2 +
          g (besselFreeEntries ((u : GL (BesselIndex ϱ κ) ℂ) :
            Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)).1)) :
    MeasurePreserving f (besselU0Volume ϱ κ N) (besselU0Volume ϱ κ N) := by
  have hS : MeasurePreserving (fun c : BesselFreeCoords ϱ κ ↦ (c.1 + a, c.2 + g c.1)) :=
    measurePreserving_skew_add_right volume volume a hg.measurable
  have he := measurePreserving_besselU0FreeEntriesHomeomorph (ϱ := ϱ) (κ := κ) (NeZero.ne N)
  refine he.comp_left_iff.mp ?_
  have hfe : (besselU0FreeEntriesHomeomorph (NeZero.ne N)).toMeasurableEquiv ∘ f =
      (fun c : BesselFreeCoords ϱ κ ↦ (c.1 + a, c.2 + g c.1)) ∘
        (besselU0FreeEntriesHomeomorph (NeZero.ne N)).toMeasurableEquiv :=
    funext fun u ↦ by simp [hf]
  rw [hfe]
  exact hS.comp he

/-- **`μ⁰` is a left Haar measure on `U⁰`.** Left translation by `u` acts on the free entries by
`(x, y) ↦ (x + c₁(u), y + c₂₃(u) + q(c₁(u), x))`. -/
instance isHaarMeasure_besselU0Volume : (besselU0Volume ϱ κ N).IsHaarMeasure := by
  have hm : (besselU0Volume ϱ κ N).IsMulLeftInvariant := ⟨fun u ↦ by
    obtain ⟨c, hc⟩ : ∃ c, besselFreeEntries ((u : GL (BesselIndex ϱ κ) ℂ) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) = c := ⟨_, rfl⟩
    refine (measurePreserving_besselU0Volume_of_skew c.1
      (g := fun x ↦ c.2 + besselFreeCoordsMulCorrection c.1 x) (by fun_prop) fun v ↦ ?_).map_eq
    rw [besselFreeEntries_mul, hc]
    exact Prod.ext (by simp [add_comm]) (by simp only [Prod.snd_add]; abel)⟩
  rw [besselU0Volume_eq_map ϱ κ (NeZero.ne N)] at hm ⊢
  have := (besselU0FreeEntriesHomeomorph (ϱ := ϱ) (κ := κ) (NeZero.ne N)).symm.continuous
    |>.isOpenPosMeasure_map (μ := volume)
      (besselU0FreeEntriesHomeomorph (ϱ := ϱ) (κ := κ) (NeZero.ne N)).symm.surjective
  have := IsFiniteMeasureOnCompacts.map volume
    (besselU0FreeEntriesHomeomorph (ϱ := ϱ) (κ := κ) (NeZero.ne N)).symm
  exact {}

/-- **`μ⁰` is right invariant.** Right translation by `u` acts on the free entries by
`(x, y) ↦ (x + c₁(u), y + c₂₃(u) + q(x, c₁(u)))`. -/
instance isMulRightInvariant_besselU0Volume : (besselU0Volume ϱ κ N).IsMulRightInvariant :=
  ⟨fun u ↦ by
    obtain ⟨c, hc⟩ : ∃ c, besselFreeEntries ((u : GL (BesselIndex ϱ κ) ℂ) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) = c := ⟨_, rfl⟩
    refine (measurePreserving_besselU0Volume_of_skew c.1
      (g := fun x ↦ c.2 + besselFreeCoordsMulCorrection x c.1) (by fun_prop) fun v ↦ ?_).map_eq
    rw [besselFreeEntries_mul, hc]
    exact Prod.ext (by simp) (by simp only [Prod.snd_add]; abel)⟩

/-- **`μ⁰` is invariant under inversion**, being left and right invariant. -/
instance isInvInvariant_besselU0Volume : (besselU0Volume ϱ κ N).IsInvInvariant :=
  isInvInvariant_of_isMulRightInvariant _

/-! ### The orbit cutoff -/

/-- **The action of `U⁰` on the unitary group `G_N` of the split form by left multiplication has an
orbit cutoff for `μ⁰`**: a measurable `β : G_N → ℝ≥0∞` with `∫⁻ u, β (u • y) ∂μ⁰ = 1` for every
`y`. The action is proper, as `U⁰` is closed in `G_N`, and `G_N` is σ-compact, being closed in the
matrices. -/
instance hasOrbitCutoff_besselU0Volume
    [MeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))]
    [OpensMeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))] :
    HasOrbitCutoff (besselU0Volume ϱ κ N)
      (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))) := by
  have hG := unitaryGroupOf.isClosedEmbedding_val
    (isUnit_splitGram ϱ (isUnit_middleGram (κ := κ) (NeZero.ne N).isUnit))
  have := hG.sigmaCompactSpace
  -- a cutoff for the Borel σ-algebra of `G_N` is measurable for any finer σ-algebra
  have hb : @HasOrbitCutoff _ _ (besselU0Volume ϱ κ N) _
      (borel (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))) _ := by
    let _ : MeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))) := borel _
    have : BorelSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))) := ⟨rfl⟩
    exact hasOrbitCutoff_of_properSMul
  obtain ⟨β, hβ, hβ_one⟩ := hb.exists_isOrbitCutoff
  exact ⟨β, hβ.mono OpensMeasurableSpace.borel_le le_rfl, hβ_one⟩

end TauCeti
