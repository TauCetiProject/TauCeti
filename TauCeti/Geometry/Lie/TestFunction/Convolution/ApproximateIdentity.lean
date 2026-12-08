/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.TestFunction.ApproximateIdentity
public import TauCeti.Geometry.Lie.TestFunction.Convolution.Deriv
public import TauCeti.Geometry.Lie.TestFunction.RightDeriv.Continuity
import TauCeti.Topology.Algebra.Group.UCB.Basic

/-!
# Convolution with a smooth approximate identity

Let `G` be a finite-dimensional real Lie group and `μ` a measure on `G` that is positive on
nonempty open sets and finite on compact sets, for instance a Haar measure. Let
`u_U = smoothApproximateIdentity I μ U` be the smooth approximate identities, indexed by the open
identity neighbourhoods `U`. For every test function `a`, the convolutions
`(u_U * a) g = ∫ x, u_U x * a (x⁻¹ g) ∂μ` tend to `a` as `U` shrinks, in every fixed-support
seminorm and hence in the LF topology of test functions. There is no convolution unit when `G` has
positive dimension, so this approximation is what replaces one.

The fixed-support seminorms are built from left differentiations `L_X`, which do not pass to the
second factor of a convolution: for a left-invariant `μ` they move onto the first factor,
`L_X (u * a) = L_X u * a` (`TauCeti.LieTestFunction.leftDeriv_convolution`), whose derivatives
blow up as `U` shrinks. Right
differentiations instead act on the second factor, `R(X) (u * a) = u * R(X) a`
(`TauCeti.LieTestFunction.rightDeriv_convolution`). On a compact set, the seminorm along `Y :: w`
is bounded by the seminorms along `w` of the right derivatives `R(Yᵢ) f` in a basis `Yᵢ`
(`TauCeti.LieTestFunction.exists_fixedSupportSeminorm_cons_le_rightDeriv`), and
`R(Yᵢ) (u_U * a - a) = u_U * R(Yᵢ) a - R(Yᵢ) a`. Induction on the word reduces the claim to
the uniform convergence `u_U * a → a`. That holds because a continuous function of compact
support is uniformly continuous for the right uniformity of `G`: `a (x⁻¹ g)` is uniformly close
to `a g` for `x` near the identity.

No invariance of `μ` is needed.

## Main results

* `LieTestFunction.tendsto_fixedSupportSeminorm_convolution_smoothApproximateIdentity_sub`:
  `u_U * a → a` in every fixed-support seminorm.
* `TauCeti.LieTestFunction.tendsto_convolution_smoothApproximateIdentity`: `u_U * a → a` in the LF
  topology.
* `exists_compacts_eventually_tsupport_convolution_smoothApproximateIdentity_subset`:
  eventually the `u_U * a` are supported in one compact set containing the support of `a`.

## References

* J. Bernstein, B. Krötz, *Smooth Fréchet globalizations of Harish-Chandra modules*, §2.5.
* J. R. Getz, *An introduction to automorphic representations*, §3.3.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology TopologicalSpace
open scoped ContDiff Manifold Pointwise

namespace TauCeti

namespace LieTestFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [MeasurableSpace G] [OpensMeasurableSpace G] (μ : Measure G) [μ.IsOpenPosMeasure]
  [IsFiniteMeasureOnCompacts μ]

/-- The convolutions `u_U * a` tend to `a` uniformly: eventually they are within `ε` of `a` at
every point. -/
private theorem eventually_norm_convolution_smoothApproximateIdentity_sub_le
    (a : LieTestFunction I G) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ U in atBot, ∀ g, ‖convolution μ (smoothApproximateIdentity I μ U) a g - a g‖ ≤ ε := by
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  let _ : UniformSpace G := IsTopologicalGroup.rightUniformSpace G
  -- `a (x⁻¹ g)` is uniformly close to `a g` for `x` near the identity.
  have ha := (uniformContinuous_rightUniformSpace_iff (a : G → ℂ)).1
    (a.hasCompactSupport.uniformContinuous_of_continuous a.continuous) ε hε
  have hW : {x : G | ∀ g, dist (a (x⁻¹ * g)) (a g) < ε} ∈ 𝓝 (1 : G) :=
    (continuous_inv.tendsto' (1 : G) 1 inv_one).eventually ha
  filter_upwards [tendsto_smallSets_iff.1 (tendsto_tsupport_smoothApproximateIdentity I μ) _ hW]
    with U hU g
  have hφ : Continuous fun x : G ↦ a (x⁻¹ * g) :=
    a.continuous.comp (continuous_inv.mul continuous_const)
  simpa only [convolution_apply, smul_eq_mul] using
    norm_integral_smoothApproximateIdentity_smul_sub_le I μ U hφ fun x hx ↦ by
      rw [← dist_eq_norm]
      exact (hU hx g).le

/-- Eventually the convolutions `u_U * a` are all supported in one compact set, which also
contains the support of `a`. -/
theorem exists_compacts_eventually_tsupport_convolution_smoothApproximateIdentity_subset
    (a : LieTestFunction I G) :
    ∃ C : Compacts G, tsupport a ⊆ C ∧ ∀ᶠ U in atBot,
      tsupport (convolution μ (smoothApproximateIdentity I μ U) a) ⊆ C := by
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  have : LocallyCompactSpace G := Manifold.locallyCompact_of_finiteDimensional I
  -- Take `C = K₀ * supp a ∪ supp a` for a compact identity neighbourhood `K₀`.
  obtain ⟨K₀, hK₀, hK₀1⟩ := exists_compact_mem_nhds (1 : G)
  refine ⟨⟨K₀ * tsupport a ∪ tsupport a,
      (hK₀.mul a.hasCompactSupport.isCompact).union a.hasCompactSupport.isCompact⟩,
    subset_union_right, ?_⟩
  filter_upwards [tendsto_smallSets_iff.1 (tendsto_tsupport_smoothApproximateIdentity I μ) _
    hK₀1] with U hU
  exact (tsupport_convolution_subset μ _ a).trans <|
    (mul_subset_mul_right hU).trans subset_union_left

variable [I.Boundaryless]

/-- **Smooth approximate identities converge in every fixed-support seminorm.** For every test
function `a` and every word `w` in the Lie algebra, the fixed-support seminorm of `u_U * a - a`
along `w` tends to zero as the identity neighbourhood `U` shrinks. -/
theorem tendsto_fixedSupportSeminorm_convolution_smoothApproximateIdentity_sub
    (w : List (GroupLieAlgebra I G)) (a : LieTestFunction I G) :
    Tendsto (fun U ↦
        fixedSupportSeminorm w (convolution μ (smoothApproximateIdentity I μ U) a - a))
      atBot (𝓝 0) := by
  induction w generalizing a with
  | nil =>
    refine tendsto_order.2 ⟨fun ε hε ↦ .of_forall fun U ↦ hε.trans_le (apply_nonneg _ _),
      fun ε hε ↦ ?_⟩
    filter_upwards [eventually_norm_convolution_smoothApproximateIdentity_sub_le μ a
      (half_pos hε)] with U hU
    refine ((fixedSupportSeminorm_le_iff _ _ (half_pos hε).le).2 fun g ↦ ?_).trans_lt
      (half_lt_self hε)
    simpa only [leftDerivWord_nil, LinearMap.id_apply, sub_apply] using hU g
  | cons Y w ih =>
    -- Eventually `u_U * a - a` is supported in a fixed compact set `C`, on which its seminorm
    -- along `Y :: w` is controlled by those along `w` of its right derivatives
    -- `R(b i) (u_U * a - a) = u_U * R(b i) a - R(b i) a`.
    let b := Module.finBasis ℝ (GroupLieAlgebra I G)
    obtain ⟨C, ha, hev⟩ :=
      exists_compacts_eventually_tsupport_convolution_smoothApproximateIdentity_subset μ a
    obtain ⟨K, -, hK⟩ := exists_fixedSupportSeminorm_cons_le_rightDeriv b C.isCompact Y
    have hR : Tendsto (fun U ↦ K * ∑ i, fixedSupportSeminorm w
        (rightDeriv (b i) (convolution μ (smoothApproximateIdentity I μ U) a - a))) atBot
        (𝓝 0) := by
      simpa only [map_sub, rightDeriv_convolution, Finset.sum_const_zero, mul_zero] using
        (tendsto_finsetSum _ fun i _ ↦ ih (rightDeriv (b i) a)).const_mul K
    refine squeeze_zero' (.of_forall fun U ↦ apply_nonneg _ _) ?_ hR
    filter_upwards [hev] with U hU
    exact hK w _ ((tsupport_sub _ _).trans (union_subset hU ha))

/-- **Smooth approximate identities converge in the LF topology.** For every test function `a`,
`u_U * a → a` in the topology of test functions as the identity neighbourhood `U` shrinks. -/
theorem tendsto_convolution_smoothApproximateIdentity (a : LieTestFunction I G) :
    Tendsto (fun U ↦ convolution μ (smoothApproximateIdentity I μ U) a) atBot (𝓝 a) := by
  classical
  -- Eventually all the convolutions lie in the fixed-support space of a compact set `C`, where
  -- they converge in every seminorm.
  obtain ⟨C, ha, hev⟩ :=
    exists_compacts_eventually_tsupport_convolution_smoothApproximateIdentity_subset μ a
  -- The convolutions as elements of the fixed-support space, replaced by `a` where they leave it.
  let F (U : OpenNhdsOf (1 : G)) : FixedSupport I G (C : Set G) :=
    if h : tsupport (convolution μ (smoothApproximateIdentity I μ U) a) ⊆ (C : Set G) then
      FixedSupport.mk _ h
    else FixedSupport.mk a ha
  have hF : ∀ᶠ U in atBot, FixedSupport.inclusion I G (C : Set G) (F U) =
      convolution μ (smoothApproximateIdentity I μ U) a := by
    filter_upwards [hev] with U hU
    simp only [F, hU, ↓reduceDIte, FixedSupport.inclusion_mk]
  have hlim : Tendsto F atBot (𝓝 (FixedSupport.mk a ha)) := by
    refine (FixedSupport.withSeminorms I G (C : Set G)).tendsto_nhds _ _ |>.2 fun w ε hε ↦ ?_
    filter_upwards [hF, (tendsto_order.1
      (tendsto_fixedSupportSeminorm_convolution_smoothApproximateIdentity_sub μ w a)).2 ε hε]
      with U hU hlt
    rwa [FixedSupport.seminormFamily_apply, map_sub, hU, FixedSupport.inclusion_mk]
  have hcont := ((FixedSupport.continuous_inclusion C).tendsto _).comp hlim
  rw [FixedSupport.inclusion_mk] at hcont
  exact hcont.congr' hF

end LieTestFunction

end TauCeti
