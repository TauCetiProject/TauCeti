/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Holder.Little.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Holder.ParallelTransport
import TauCeti.Analysis.SpecialFunctions.Pow.Scaling
import TauCeti.Geometry.Manifold.VectorBundle.Holder.Little.Atlas
import TauCeti.Geometry.Manifold.VectorBundle.Holder.Little.Characterization
import TauCeti.Geometry.Manifold.VectorBundle.Holder.Little.CovariantDerivative
import TauCeti.Topology.VectorBundle.Riemannian.OperatorNorm

/-!
# Little Hölder sections and parallel transport

Let `V → M` be a smooth real vector bundle over a compact manifold without boundary, with
continuous fibre norms, a continuous Riemannian metric on `M` and a continuous connection on `V`.
For a section `u` and a curve `γ` of length `ℓ`, compare the value of `u` at the end of `γ` with
the parallel transport along `γ` of its value at the start. For `0 < α ≤ 1`, `u` is `C^{0,α}`
exactly when the difference is `O(ℓ ^ α)` for short curves
(`TauCeti.FiniteBundleAtlas.memHolderSection_zero_iff_exists_hasParallelIncrementLE`). This file
shows that for `α < 1` a `C^{0,α}` section lies in the little Hölder space `h^{0,α}(V)`, the closure
of the smooth sections, exactly when the difference is `o(ℓ ^ α)`.

Applied to the covariant derivative of a section, regarded as a section of the bundle of `V`-valued
one-forms, this characterizes the little Hölder space `h^{1,α}(V)`: for a `C¹` covariant derivative
`∇`, a `C^{1,α}` section `u` lies in it exactly when `∇u` differs from its parallel transport, for
any continuous connection on the bundle of one-forms, by `o(ℓ ^ α)`.

These conditions are stated without charts, while the little Hölder space is defined without a
metric or a connection. So the vanishing of the small-scale modulus depends neither on the finite
atlas nor on the metrics and connections used to measure it.

## Main results

* `TauCeti.HolderSection.mem_littleHolder_zero_iff_forall_exists_hasParallelIncrementLE`: the
  characterization of `h^{0,α}(V)`.
* `TauCeti.HolderSection.mem_littleHolder_one_iff_forall_exists_hasParallelIncrementLE`: the
  characterization of `h^{1,α}(V)` by the covariant derivative.

## The argument

By `TauCeti.HolderSection.mem_littleHolder_zero_iff_forall_norm_coord_sub_le`, a section is little
Hölder when the increments of its chart readings over distances `d` are `o(d ^ α)`. The comparison
of these increments with parallel transport, in both directions, costs a term `O(ℓ)`
(`TauCeti.FiniteBundleAtlas.exists_forall_isParallelAlong_norm_sub_le_of_norm_coord_sub_le`,
`TauCeti.FiniteBundleAtlas.exists_forall_norm_coord_sub_le_of_hasParallelIncrementLE`), which is
`o(ℓ ^ α)` as `α < 1`.

For order one, `∇u` is little Hölder exactly when `u` is, by
`IsCovariantDerivativeOn.holderL_mem_littleHolder_iff` for an atlas with convex chart images. Every
atlas may be replaced by such an atlas
(`TauCeti.HolderSection.atlasEquiv_mem_littleHolder_iff`).

## References

* M. E. Taylor, *Partial Differential Equations III*, Chapter 13, for Hölder spaces on compact
  manifolds.
* A. Lunardi, *Analytic Semigroups and Optimal Regularity in Parabolic Problems*, Birkhäuser
  (1995), Chapter 0, for little Hölder spaces as closures of smooth functions.
-/

public section

open Bundle FiberBundle Manifold Set
open scoped ContDiff ENNReal Manifold NNReal Topology

noncomputable section

universe u

namespace TauCeti.HolderSection

open CovariantDerivative

/-- The constant by which a prescribed `ε` is divided absorbs a factor `C`. -/
private lemma mul_div_two_mul_add_one_le {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    C * (ε / (2 * (C + 1))) ≤ ε / 2 := by
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
  nlinarith

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContinuousFiberNorm F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
  {A : FiniteBundleAtlas E M F V} {α : ℝ≥0}

/-- **Little Hölder sections through parallel transport.** For `α < 1`, a `C^{0,α}` section is a
little Hölder section exactly when its difference from parallel transport along a curve of length
`ℓ` is `o(ℓ ^ α)`, uniformly over all curves.

The right-hand side does not mention the finite atlas `A`, and the left-hand side mentions neither
the connection nor the metrics, so the condition is independent of all these choices. -/
theorem mem_littleHolder_zero_iff_forall_exists_hasParallelIncrementLE
    {cov : CovariantDerivative 𝓘(ℝ, E) F V} [ContMDiffCovariantDerivative cov 0] (hα : α < 1)
    {w : HolderSection A 0 α} :
    w ∈ littleHolder A 0 α ↔
      ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), cov.HasParallelIncrementLE α ε δ (toSection w) := by
  rw [mem_littleHolder_zero_iff_forall_norm_coord_sub_le hα]
  constructor
  · intro hw ε hε
    obtain ⟨C, hC⟩ := A.exists_forall_isParallelAlong_norm_sub_le_of_norm_coord_sub_le cov
    choose δ hδ h using fun i ↦ hw i (ε / (2 * (C + 1))) (by positivity)
    obtain ⟨⟨r, hr⟩, hrδ⟩ := Finite.exists_ge fun i ↦ (⟨δ i, hδ i⟩ : Ioi (0 : ℝ))
    obtain ⟨δ', hδ', h'⟩ := hC α hα.le (toSection w) ‖w‖ (ε / (2 * (C + 1))) r (by positivity) hr
      (fun i y hy ↦ norm_coord_toSection_le w i ⟨y, hy⟩)
      fun i y hy z hz hyz ↦ h i y hy z hz (hyz.trans (hrδ i))
    obtain ⟨δ'', hδ'', hs⟩ := Real.exists_forall_mul_le_mul_rpow (NNReal.coe_lt_one.2 hα) (C * ‖w‖)
      (half_pos hε)
    refine ⟨min δ' δ'', lt_min hδ' hδ'', hasParallelIncrementLE_iff.2 fun γ W hW h0 hL ↦ ?_⟩
    refine (h' γ W hW h0 (hL.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _)))).trans ?_
    have hℓ := hs _ ENNReal.toReal_nonneg (ENNReal.toReal_le_of_le_ofReal hδ''.le
      (hL.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _))))
    set ℓ := (pathELength 𝓘(ℝ, E) γ 0 1).toReal
    have hpow : 0 ≤ ℓ ^ (α : ℝ) := Real.rpow_nonneg ENNReal.toReal_nonneg _
    have := mul_div_two_mul_add_one_le C.coe_nonneg hε
    nlinarith [mul_le_mul_of_nonneg_right this hpow]
  · intro hw i ε hε
    obtain ⟨C, hC⟩ := A.exists_forall_norm_coord_sub_le_of_hasParallelIncrementLE cov
    obtain ⟨δ, hδ, h⟩ := hw (ε / (2 * (C + 1))) (by positivity)
    obtain ⟨δ', hδ', h'⟩ := hC α hα.le _ _ δ (by positivity) hδ h
    obtain ⟨δ'', hδ'', hs⟩ := Real.exists_forall_mul_le_mul_rpow (NNReal.coe_lt_one.2 hα) (C * ‖w‖)
      (half_pos hε)
    refine ⟨min δ' δ'', lt_min hδ' hδ'', fun y hy z hz hyz ↦ ?_⟩
    refine (h' i y hy z hz (hyz.trans (min_le_left _ _))).trans ?_
    have hℓ := hs _ dist_nonneg (hyz.trans (min_le_right _ _))
    have hpow : 0 ≤ dist y z ^ (α : ℝ) := Real.rpow_nonneg dist_nonneg _
    have hw : dist y z * ‖A.coord i (toSection w) y‖ ≤ dist y z * ‖w‖ :=
      mul_le_mul_of_nonneg_left (norm_coord_toSection_le w i ⟨y, hy⟩) dist_nonneg
    have := mul_div_two_mul_add_one_le C.coe_nonneg hε
    nlinarith [mul_le_mul_of_nonneg_right this hpow, mul_le_mul_of_nonneg_left hw C.coe_nonneg]

/-- The case of an atlas with convex chart images of
`mem_littleHolder_one_iff_forall_exists_hasParallelIncrementLE`. -/
private theorem mem_littleHolder_one_iff_of_convex (hα : α < 1)
    (hconv : ∀ i, Convex ℝ (A.image i : Set E))
    {cov : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] V x}
    (hcov : IsCovariantDerivativeOn F cov) (hs : ContMDiffCovariantDerivativeOn F 1 cov univ)
    (cov' : CovariantDerivative 𝓘(ℝ, E) (E →L[ℝ] F) fun x ↦ TangentSpace 𝓘(ℝ, E) x →L[ℝ] V x)
    [ContMDiffCovariantDerivative cov' 0] {w : HolderSection A 1 α} :
    w ∈ littleHolder A 1 α ↔
      ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), cov'.HasParallelIncrementLE α ε δ (cov (toSection w)) := by
  have hs' : ContMDiffCovariantDerivativeOn F ((0 : ℕ) + 1) cov univ := by simpa using hs
  rw [← hcov.holderL_mem_littleHolder_iff (k := 0) hs' A hconv hα (w := w)]
  refine (mem_littleHolder_zero_iff_forall_exists_hasParallelIncrementLE
    (V := fun x ↦ TangentSpace 𝓘(ℝ, E) x →L[ℝ] V x) (F := E →L[ℝ] F) (A := A.tangentHom)
    (cov := cov') hα).trans ?_
  rw [hcov.toSection_holderL]

/-- **Little `C^{1,α}` sections through parallel transport of the covariant derivative.** Let `cov`
be a `C¹` covariant derivative on a bundle `V` with a continuous fibre norm, let `cov'` be any
continuous connection on the bundle of `V`-valued one-forms with its operator norms, and let
`α < 1`. A `C^{1,α}` section `u` is a little Hölder section exactly when the difference of `cov u`
from its parallel transport along a curve of length `ℓ` is `o(ℓ ^ α)`, uniformly over all curves.

The right-hand side does not mention the finite atlas `A`, and the left-hand side mentions neither
the connections nor the metrics, so the condition is independent of all these choices. -/
theorem mem_littleHolder_one_iff_forall_exists_hasParallelIncrementLE (hα : α < 1)
    {cov : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] V x}
    (hcov : IsCovariantDerivativeOn F cov) (hs : ContMDiffCovariantDerivativeOn F 1 cov univ)
    (cov' : CovariantDerivative 𝓘(ℝ, E) (E →L[ℝ] F) fun x ↦ TangentSpace 𝓘(ℝ, E) x →L[ℝ] V x)
    [ContMDiffCovariantDerivative cov' 0] {w : HolderSection A 1 α} :
    w ∈ littleHolder A 1 α ↔
      ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), cov'.HasParallelIncrementLE α ε δ (cov (toSection w)) := by
  -- Pass to an atlas whose chart images are balls, which leaves the underlying section unchanged.
  have := A.compactSpace
  have := FiniteDimensional.proper_real E
  obtain ⟨B, hB⟩ := FiniteBundleAtlas.exists_image_eq_ball (E := E) (M := M) (F := F) (V := V)
  have hconv (i : Fin B.n) : Convex ℝ (B.image i : Set E) := by
    obtain ⟨r, hr⟩ := hB i
    exact hr ▸ convex_ball _ _
  have hn : ((1 : ℕ) : WithTop ℕ∞) + 1 ≤ (∞ : WithTop ℕ∞) := by simp
  rw [← atlasEquiv_mem_littleHolder_iff (B := B) hα.le hn,
    mem_littleHolder_one_iff_of_convex hα hconv hcov hs cov', toSection_atlasEquiv]

end TauCeti.HolderSection
