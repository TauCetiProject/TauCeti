/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.DiscreteSubset
import TauCeti.Geometry.Manifold.ExtChartAt.PuncturedNhds

/-!
# Coincidences of two maps with disjoint tangent ranges are isolated

Let `f : N₀ → M` and `g : N₁ → M` be maps of manifolds, where `N₀` and `N₁` are modelled on
finite-dimensional spaces over a complete field. A **coincidence** of `f` and `g` is a pair
`(a, b)` with `f a = g b`, a point of the fibre product of `f` and `g`. When `f` and `g` are
embeddings these are the intersection points of their images, such as the intersection points of
two Lagrangian submanifolds, which generate their Floer complex.

If both differentials `df_a` and `dg_b` are injective and their ranges meet only in `0`, then the
coincidence `(a, b)` is isolated: no other pair `(a', b')` close to `(a, b)` is a coincidence
(`TauCeti.eventually_apply_ne_apply_of_disjoint_range_mfderiv`). For maps with injective
differentials whose dimensions add up to that of a finite-dimensional `M`, as for two Lagrangian
immersions, these conditions say that the ranges of `df_a` and `dg_b` are complementary, which is
then the same as `f` and `g` meeting transversally at `(a, b)`. In general, transversality only
asks the two ranges to span the tangent space of `M`, and does not imply that they are disjoint.

The proof reads `f` and `g` in extended charts at `a`, `b` and at the common value `f a = g b`.
The difference `(x, y) ↦ φ (f (φ₀⁻¹ x)) - φ (g (φ₁⁻¹ y))` of the coordinate expressions has the
derivative `(u, v) ↦ df_a u - dg_b v` within the product of the ranges of the models, and this
derivative is injective. An injective linear map out of a finite-dimensional space is bounded
below, so the difference does not vanish at points other than `(φ₀ a, φ₁ b)` close to it
(`HasFDerivWithinAt.eventually_ne`). The argument is carried out within the ranges of the models
with corners, so `N₀` and `N₁` may have boundary or corners, and no smoothness beyond
differentiability at `a` and `b` is used. This is the coincidence counterpart of
`TauCeti.IsNondegenerateFixedPt.eventually_not_isFixedPt`, the fixed points of a self-map being
its coincidences with the identity.

Consequently a compact set of such coincidences is discrete, hence finite
(`IsCompact.finite_of_disjoint_range_mfderiv`), and two continuous maps of compact manifolds which
meet in this way at each of their coincidences have only finitely many of them
(`TauCeti.finite_setOf_apply_eq_apply_of_disjoint_range_mfderiv`).

## Main results

* `TauCeti.eventually_apply_ne_apply_of_disjoint_range_mfderiv`: a coincidence of two maps with
  injective differentials whose ranges meet only in `0` is isolated among the coincidences.
* `IsCompact.finite_of_disjoint_range_mfderiv`: a compact set of such coincidences is finite.
* `TauCeti.finite_setOf_apply_eq_apply_of_disjoint_range_mfderiv`: two continuous maps of compact
  manifolds meeting in this way at every coincidence have finitely many coincidences.

## References

* V. Guillemin and A. Pollack, *Differential Topology*, Prentice-Hall, 1974, Chapter 1, §5
  (transversality), and Chapter 2, §4 (transverse intersections of complementary dimension in a
  compact manifold are finite).
-/

public section

open Function Set Filter
open scoped Manifold Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E₀ H₀ N₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace 𝕜 E₀] [TopologicalSpace H₀]
  {I₀ : ModelWithCorners 𝕜 E₀ H₀} [TopologicalSpace N₀] [ChartedSpace H₀ N₀]
  {E₁ H₁ N₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] [TopologicalSpace H₁]
  {I₁ : ModelWithCorners 𝕜 E₁ H₁} [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M]
  {f : N₀ → M} {g : N₁ → M}

namespace TauCeti

variable [CompleteSpace 𝕜] [FiniteDimensional 𝕜 E₀] [FiniteDimensional 𝕜 E₁]

/-- **Coincidences with disjoint tangent ranges are isolated.** Let `f : N₀ → M` and
`g : N₁ → M` be maps of manifolds modelled on finite-dimensional spaces over a complete field,
with `f a = g b`. If the differentials `df_a` and `dg_b` are injective and their ranges meet only
in `0`, then no pair `(a', b') ≠ (a, b)` close to `(a, b)` satisfies `f a' = g b'`. The manifolds
`N₀` and `N₁` may have boundary or corners. -/
theorem eventually_apply_ne_apply_of_disjoint_range_mfderiv {a : N₀} {b : N₁} (hab : f a = g b)
    (hf : Injective (mfderiv I₀ I f a)) (hg : Injective (mfderiv I₁ I g b))
    (hfg : Disjoint (LinearMap.range (mfderiv I₀ I f a).toLinearMap)
      (LinearMap.range (mfderiv I₁ I g b).toLinearMap)) :
    ∀ᶠ p in 𝓝[≠] (a, b), f p.1 ≠ g p.2 := by
  set φ₀ := extChartAt I₀ a
  set φ₁ := extChartAt I₁ b
  set φ := extChartAt I (f a)
  set Df : E₀ →L[𝕜] E := mfderiv I₀ I f a
  set Dg : E₁ →L[𝕜] E := mfderiv I₁ I g b
  -- In the charts, `f` and `g` have the derivatives `Df` and `Dg` within the ranges of the models.
  -- `HasMFDerivAt` states the derivative of `writtenInExtChartAt` as the manifold derivative
  -- conjugated by `tangentSpaceCastModel`, which is the identity by definition, as the tangent
  -- spaces of `N₀`, `N₁` and `M` are their model spaces; `exact` uses this identification.
  have hf' : HasFDerivWithinAt (fun x ↦ φ (f (φ₀.symm x))) Df (range I₀) (φ₀ a) := by
    have h := (mdifferentiableAt_of_mfderiv_injective hf).hasMFDerivAt.2
    simp only [writtenInExtChartAt] at h
    exact h
  have hg' : HasFDerivWithinAt (fun y ↦ φ (g (φ₁.symm y))) Dg (range I₁) (φ₁ b) := by
    have h := (mdifferentiableAt_of_mfderiv_injective hg).hasMFDerivAt.2
    simp only [writtenInExtChartAt, ← hab] at h
    exact h
  -- So the difference of the coordinate expressions has the derivative `(u, v) ↦ Df u - Dg v`
  -- within the product of the ranges.
  set D : E₀ × E₁ →L[𝕜] E := Df.comp (.fst 𝕜 E₀ E₁) - Dg.comp (.snd 𝕜 E₀ E₁)
  have hd : HasFDerivWithinAt (fun z : E₀ × E₁ ↦ φ (f (φ₀.symm z.1)) - φ (g (φ₁.symm z.2))) D
      (range I₀ ×ˢ range I₁) (φ₀ a, φ₁ b) :=
    (hf'.comp (φ₀ a, φ₁ b) hasFDerivWithinAt_fst fun _ (hz : _ ∈ range I₀ ×ˢ range I₁) ↦ hz.1).sub
      (hg'.comp (φ₀ a, φ₁ b) hasFDerivWithinAt_snd fun _ (hz : _ ∈ range I₀ ×ˢ range I₁) ↦ hz.2)
  -- The derivative is injective, since `Df u = Dg v` lies in both ranges.
  have hD : Injective D := by
    refine (injective_iff_map_eq_zero D).2 fun z hz ↦ ?_
    have hz' : Df z.1 = Dg z.2 := sub_eq_zero.1 hz
    have h0 : Df z.1 = 0 :=
      (Submodule.disjoint_def.1 hfg) _ (LinearMap.mem_range_self _ _)
        (hz' ▸ LinearMap.mem_range_self _ _)
    exact Prod.ext (hf (h0.trans (map_zero _).symm))
      (hg ((hz'.symm.trans h0).trans (map_zero _).symm))
  obtain ⟨K, -, hK⟩ := D.toLinearMap.injective_iff_antilipschitz.1 hD
  have hne := hd.eventually_ne (c := 0) ⟨K, hK⟩
  -- The charts send pairs `≠ (a, b)` near `(a, b)` to pairs `≠ (φ₀ a, φ₁ b)` of the ranges.
  have hsource : φ₀.source ×ˢ φ₁.source ∈ 𝓝[≠] (a, b) :=
    mem_nhdsWithin_of_mem_nhds
      (prod_mem_nhds (extChartAt_source_mem_nhds a) (extChartAt_source_mem_nhds b))
  have htends : Tendsto (fun p : N₀ × N₁ ↦ (φ₀ p.1, φ₁ p.2)) (𝓝[≠] (a, b))
      (𝓝[range I₀ ×ˢ range I₁ \ {(φ₀ a, φ₁ b)}] (φ₀ a, φ₁ b)) := by
    have h := tendsto_extChartAt_nhdsWithin_range_sdiff_singleton (I := I₀.prod I₁) (a, b)
    rwa [extChartAt_prod, ModelWithCorners.range_prod] at h
  filter_upwards [htends.eventually hne, hsource] with p hp hps hfg
  apply hp
  simp only [φ₀.left_inv hps.1, φ₁.left_inv hps.2, hfg, sub_self]

/-- **Finiteness of compact sets of coincidences with disjoint tangent ranges.** Let
`f : N₀ → M` and `g : N₁ → M` be maps of manifolds modelled on finite-dimensional spaces over a
complete field. A compact set of coincidences `(a, b)`, `f a = g b`, at each of which `df_a` and
`dg_b` are injective with ranges meeting only in `0`, is finite, since each of its points is
isolated among the coincidences. -/
theorem _root_.IsCompact.finite_of_disjoint_range_mfderiv {s : Set (N₀ × N₁)} (hs : IsCompact s)
    (hsfg : ∀ p ∈ s, f p.1 = g p.2)
    (hf : ∀ p ∈ s, Injective (mfderiv I₀ I f p.1)) (hg : ∀ p ∈ s, Injective (mfderiv I₁ I g p.2))
    (hfg : ∀ p ∈ s, Disjoint (LinearMap.range (mfderiv I₀ I f p.1).toLinearMap)
      (LinearMap.range (mfderiv I₁ I g p.2).toLinearMap)) :
    s.Finite :=
  hs.finite <| isDiscrete_iff_nhdsNE.2 fun p hp ↦ inf_principal_eq_bot.2 <|
    (eventually_apply_ne_apply_of_disjoint_range_mfderiv (hsfg p hp) (hf p hp) (hg p hp)
      (hfg p hp)).mono fun q hq hqs ↦ hq (hsfg q hqs)

/-- **Finiteness of coincidences with disjoint tangent ranges.** Let `f : N₀ → M` and
`g : N₁ → M` be continuous maps from compact manifolds, modelled on finite-dimensional spaces over
a complete field, to a Hausdorff manifold. If at every coincidence `f a = g b` the differentials
`df_a` and `dg_b` are injective with ranges meeting only in `0`, then there are only finitely many
coincidences. -/
theorem finite_setOf_apply_eq_apply_of_disjoint_range_mfderiv [CompactSpace N₀] [CompactSpace N₁]
    [T2Space M] (hfc : Continuous f) (hgc : Continuous g)
    (hf : ∀ a b, f a = g b → Injective (mfderiv I₀ I f a))
    (hg : ∀ a b, f a = g b → Injective (mfderiv I₁ I g b))
    (hfg : ∀ a b, f a = g b → Disjoint (LinearMap.range (mfderiv I₀ I f a).toLinearMap)
      (LinearMap.range (mfderiv I₁ I g b).toLinearMap)) :
    {p : N₀ × N₁ | f p.1 = g p.2}.Finite :=
  (isClosed_eq (hfc.comp continuous_fst)
    (hgc.comp continuous_snd)).isCompact.finite_of_disjoint_range_mfderiv (fun _ hp ↦ hp)
    (fun p hp ↦ hf p.1 p.2 hp) (fun p hp ↦ hg p.1 p.2 hp) (fun p hp ↦ hfg p.1 p.2 hp)

end TauCeti
