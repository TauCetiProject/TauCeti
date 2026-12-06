/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Compact.Intertwiner.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.TotallyBounded
import Mathlib.Topology.Baire.LocallyCompactRegular
import TauCeti.RepresentationTheory.Continuous.StronglyContinuous

/-!
# Averaging preserves compact operators

Let a compact group `G` act on a normed space `V` and on a Banach space `W` by strongly continuous
representations `π` and `ρ`. The Haar average
`ContRepresentation.averageOperator π hπ ρ hρ T v = ∫ g, ρ g⁻¹ (T (π g v))` of a **compact**
operator `T : V →L[𝕜] W` is again compact
(`ContRepresentation.isCompactOperator_averageOperator`).

The average of a compact operator is not a norm limit of compact operators of an obvious
form, since the conjugates `ρ g⁻¹ ∘ T ∘ π g` need not depend continuously on `g` in operator norm
when the representations are only strongly continuous. The argument is instead about the image of
the unit ball. The action operators are uniformly bounded, by `Cπ` say, so for `‖v‖ ≤ 1` every
value `T (π g v)` lies in a compact set `K` containing the image under `T` of the ball of radius
`Cπ`. Every value of the integrand then lies in the image `S` of the compact set `G × K` under the
jointly continuous map `(g, w) ↦ ρ g⁻¹ w`. A Bochner integral against a probability measure lies
in every closed convex set containing the values of the integrand (`Convex.integral_mem`), so the
average maps the unit ball into the closure of the convex hull of `S`. The convex hull of a
totally bounded set is totally bounded (`TotallyBounded.convexHull`), and in the Banach space `W`
the closure of a totally bounded set is compact.

On a compact manifold the operators of negative order act compactly on each Sobolev space, so
compact remainders are how lower-order terms appear at the level of bounded operators; averaging
over a compact group keeps such remainders compact.
-/

public section

open MeasureTheory Metric Set TauCeti

namespace ContRepresentation

variable {𝕜 G V W : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W] [NormedSpace ℝ W] [SMulCommClass ℝ 𝕜 W]
  [CompleteSpace W]

variable (π : ContRepresentation 𝕜 G V) (hπ : ∀ v, Continuous fun g ↦ π g v)
  (ρ : ContRepresentation 𝕜 G W) (hρ : ∀ w, Continuous fun g ↦ ρ g w)

/-- **Averaging preserves compact operators.** The Haar average of a compact operator between
strongly continuous representations of a compact group on a normed space and a Banach space is
compact. -/
theorem isCompactOperator_averageOperator {T : V →L[𝕜] W} (hT : IsCompactOperator T) :
    IsCompactOperator (averageOperator π hπ ρ hρ T) := by
  let : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ 𝕜 V
  obtain ⟨Cπ, hCπ0, hCπ⟩ := exists_norm_apply_le_of_isCompact_of_baire hπ isCompact_univ
  obtain ⟨K, hK, hTK⟩ := hT.image_closedBall_subset_compact Cπ
  -- Every value of the integrand, for `v` in the unit ball, lies in the compact set `S`.
  have hρc : Continuous fun p : G × W ↦ ρ p.1⁻¹ p.2 :=
    (continuous_apply_prod hρ).comp (continuous_fst.inv.prodMk continuous_snd)
  set S := (fun p : G × W ↦ ρ p.1⁻¹ p.2) '' (univ ×ˢ K)
  have hs : IsCompact (closure (convexHull ℝ S)) :=
    ((isCompact_univ.prod hK).image hρc).totallyBounded.convexHull.closure.isCompact_of_isClosed
      isClosed_closure
  refine (isCompactOperator_iff_image_closedBall_subset_compact
    (averageOperator π hπ ρ hρ T : V →ₗ[𝕜] W) one_pos).2 ⟨_, hs, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  have hmem (g : G) : ρ g⁻¹ (T (π g v)) ∈ S := by
    refine ⟨(g, T (π g v)), ⟨mem_univ g, hTK ⟨π g v, ?_, rfl⟩⟩, rfl⟩
    rw [mem_closedBall_zero_iff] at hv ⊢
    calc ‖π g v‖ ≤ Cπ * ‖v‖ := hCπ g (mem_univ g) v
      _ ≤ Cπ * 1 := by gcongr
      _ = Cπ := mul_one Cπ
  have hint : Integrable (fun g ↦ ρ g⁻¹ (T (π g v))) (haarProb G) :=
    integrable_continuousMap G
      ⟨_, hρc.comp (continuous_id.prodMk (T.continuous.comp (hπ v)))⟩
  rw [ContinuousLinearMap.coe_coe, averageOperator_apply]
  exact (convex_convexHull ℝ S).closure.integral_mem isClosed_closure
    (Filter.Eventually.of_forall fun g ↦ subset_closure (subset_convexHull ℝ S (hmem g))) hint

end ContRepresentation
