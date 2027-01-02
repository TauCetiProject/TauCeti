/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.Support
public import Mathlib.Analysis.Distribution.TemperedDistribution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.LinearAlgebra.Multilinear.Basis
import TauCeti.Analysis.Distribution.SchwartzSpace.Cutoff
import TauCeti.Analysis.Distribution.SchwartzSpace.Dilation
import TauCeti.Analysis.Distribution.SchwartzSpace.Jet
import TauCeti.Analysis.Distribution.Support
import TauCeti.Analysis.Distribution.TemperedDistribution.Deriv
import TauCeti.Analysis.Distribution.TemperedDistribution.Seminorm
import TauCeti.Analysis.Distribution.TestFunction.Schwartz
import TauCeti.LinearAlgebra.Dual.Codimension
import TauCeti.Topology.Algebra.Module.Spaces.PointwiseConvergenceCLM

/-!
# Support of tempered distributions and distributions supported at a point

Mathlib's support `dsupport T` of a tempered distribution `T` is the complement of the union of
the open sets on which `T` vanishes. On a finite-dimensional real space `T` vanishes on that union
(`Distribution.TemperedDistribution.isVanishingOn_compl_dsupport`, the localization principle).
A Schwartz function whose closed support avoids `dsupport T` is the limit of its products with
dilated compactly supported cutoffs, whose supports also avoid `dsupport T`, and on compactly
supported functions the localization principle for test functions applies. In particular `T` is zero
exactly when its support is empty.

Vanishing on an open ball about the origin passes to the closed ball: a test function supported in
the closed ball need not vanish near the boundary sphere, but its dilates `g (c⁻¹ • ·)`, `c < 1`,
are supported in the open ball and converge to it in Schwartz space as `c → 1`
(`SchwartzMap.tendsto_dilate`). Likewise vanishing outside a closed ball passes to the complement of
the open ball. Only the continuity of `T` on Schwartz space is used, not its finite order.

The main results describe the tempered distributions supported at a point `x`.

* Such a `T` with values in a normed space has finite order at `x`: there is an `N` such that
  `T f = 0` for every Schwartz function `f` whose derivatives of order at most `N` vanish at `x`.
  Indeed `T` is bounded by finitely many Schwartz seminorms, of derivative order at most `N`. The
  value `T f` does not change when `f` is multiplied by a cutoff `φ (t • (· - x))` equal to one
  near `x`, and the seminorms of order at most `N` of these products tend to zero as `t → ∞`,
  since their derivatives of order at most `N` are `O(t⁻¹)`
  (`SchwartzMap.tendsto_seminorm_smulLeftCLM_comp_smul_sub_atTop_of_iteratedFDeriv_eq_zero`).
* Consequently a tempered distribution with values in a normed space `F` is supported in `{x}`
  exactly when it is a finite linear combination of derivatives `∂^m δ_x` of the Dirac
  distribution with coefficients in `F`. In coordinates on `ℝⁿ` these are the combinations
  `∑_{|α| ≤ N} c_α ∂^α δ_x` with `c_α ∈ F`. The distributions `∂^α δ_x` of order at most `N` span a
  finite-dimensional space of functionals whose common kernel lies in the kernel of the
  distribution, so the distribution factors through them
  (`Module.Dual.exists_eq_sum_smulRight_of_iInf_ker_le_ker`).

A normed target is needed for the finite order: on `ℝ`, the tempered distribution with values in
`ℂ^ℕ` whose `n`-th coordinate is `f ↦ f⁽ⁿ⁾(0)` is supported at `0` but sees every derivative
there.

This description of point-supported distributions is the input for classifying the distributions
on `ℝ` and `ℂ` that are supported at the origin and transform by a character under dilations, as
in Tate's local theory at the archimedean places.

## Main results

* `Distribution.TemperedDistribution.isVanishingOn_of_frequently_smul_subset`: vanishing passes to
  sets dilated into the vanishing set by scales arbitrarily close to `1`, with the cases
  `Distribution.TemperedDistribution.isVanishingOn_closedBall_of_isVanishingOn_ball` and
  `Distribution.TemperedDistribution.isVanishingOn_compl_ball_of_isVanishingOn_compl_closedBall`.
* `Distribution.TemperedDistribution.isVanishingOn_compl_dsupport`: the localization principle.
* `Distribution.TemperedDistribution.isVanishingOn_iff_disjoint_dsupport`,
  `Distribution.TemperedDistribution.dsupport_eq_empty_iff`: its consequences for open sets and
  for the zero distribution.
* `Distribution.TemperedDistribution.exists_apply_eq_zero_of_dsupport_subset_singleton`: a tempered
  distribution supported at `x` vanishes on the Schwartz functions whose derivatives of order at
  most some `N` vanish at `x`.
* `Distribution.TemperedDistribution.dsupport_subset_singleton_iff_mem_span`: a tempered
  distribution with values in `F` is supported in `{x}` if and only if it lies in the span of the
  distributions `f ↦ (∂^m δ_x) f • c`, `c ∈ F`.
* `SchwartzMap.isVanishingOn_toTemperedDistributionCLM_compl_tsupport`: a Schwartz function, as a
  tempered distribution, vanishes off its support.
* `TemperedDistribution.exists_pos_isVanishingOn_fourier_compl_closedBall_of_hasCompactSupport`: a
  Schwartz function whose Fourier transform has compact support is band-limited.
* `TemperedDistribution.exists_isVanishingOn_fourier_compl_singleton_and_sub_apply_eq`: every
  tempered distribution has a correction with spectrum at `x`, depending continuously and linearly
  on it, after which it only tests functions whose inverse Fourier transform is flat at `x`.
* `TemperedDistribution.isVanishingOn_fourier_of_hasSum`: if the Fourier transforms of the terms of
  a convergent series vanish on a common set, so does that of its sum.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, Theorem 2.3.4
  (distributions supported at a point).
* W. Rudin, *Functional Analysis*, 2nd ed., Theorem 6.25.
* S. S. Kudla, *Tate's thesis*, in *An Introduction to the Langlands Program*, §3.
-/

public section

open Filter Set Function TopologicalSpace Distribution
open scoped Topology ContDiff SchwartzMap Distributions LineDeriv

namespace Distribution.TemperedDistribution

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section Dilation

open scoped Pointwise

variable [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [T2Space F]

/-- **Vanishing passes to sets dilated into the vanishing set.** If a tempered distribution `T`
vanishes on `U`, and `c • S ⊆ U` for scales `c` arbitrarily close to `1`, then `T` vanishes on
`S`. A test function supported in `S` is the limit in Schwartz space of its dilates
`g (c⁻¹ • ·)`, which are supported in `c • S`. -/
theorem isVanishingOn_of_frequently_smul_subset {T : 𝓢'(E, F)} {U S : Set E}
    (hT : IsVanishingOn T U) (hS : ∃ᶠ c in 𝓝 (1 : ℝ), c • S ⊆ U) : IsVanishingOn T S := by
  intro g hg
  let A := {c : ℝ | c ≠ 0 ∧ c • S ⊆ U}
  let l : Filter A := comap Subtype.val (𝓝 1)
  have : l.NeBot := comap_neBot_iff_frequently.2 <| by
    rw [Subtype.range_coe]
    exact (hS.and_eventually (eventually_ne_nhds one_ne_zero)).mono fun c hc ↦ ⟨hc.2, hc.1⟩
  have hlim : Tendsto (fun c : A ↦ (c : ℝ)⁻¹) l (𝓝 1) := by
    simpa only [Function.comp_def, inv_one] using
      (tendsto_inv₀ (one_ne_zero (α := ℝ))).comp (tendsto_comap (f := ((↑) : A → ℝ)))
  have ht := g.tendsto_dilate (fun c : A ↦ inv_ne_zero c.property.1) one_ne_zero hlim
  rw [SchwartzMap.dilate_one] at ht
  refine tendsto_nhds_unique (((T : 𝓢(E, ℂ) →L[ℂ] F).continuous.tendsto g).comp ht)
    (tendsto_const_nhds.congr fun c ↦ (hT _ ?_).symm)
  -- The dilate `g (c⁻¹ • ·)` is supported in `c • tsupport g ⊆ c • S ⊆ U`.
  refine (closure_minimal (fun x hx ↦ ?_) ((isClosed_tsupport g).smul₀ (c : ℝ))).trans
    ((Set.smul_set_mono hg).trans c.property.2)
  rw [Function.mem_support, SchwartzMap.dilate_apply] at hx
  exact ⟨(c : ℝ)⁻¹ • x, subset_tsupport g hx, smul_inv_smul₀ c.property.1 x⟩

/-- **Vanishing on an open ball gives vanishing on the closed ball.** A tempered distribution that
vanishes on the open ball of radius `r > 0` about the origin vanishes on every test function
supported in the closed ball, even though such a function need not vanish near the boundary
sphere. -/
theorem isVanishingOn_closedBall_of_isVanishingOn_ball {T : 𝓢'(E, F)} {r : ℝ} (hr : 0 < r)
    (hT : IsVanishingOn T (Metric.ball 0 r)) : IsVanishingOn T (Metric.closedBall 0 r) := by
  refine isVanishingOn_of_frequently_smul_subset hT <|
    ((frequently_lt_nhds (1 : ℝ)).and_eventually (lt_mem_nhds one_pos)).mono ?_
  rintro c ⟨hc₁, hc₀⟩ _ ⟨x, hx, rfl⟩
  rw [mem_closedBall_zero_iff] at hx
  rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hc₀]
  calc c * ‖x‖ ≤ c * r := by gcongr
    _ < r := mul_lt_of_lt_one_left hr hc₁

/-- **Vanishing outside a closed ball gives vanishing outside the open ball.** A tempered
distribution that vanishes outside the closed ball of radius `r > 0` about the origin vanishes on
every test function supported outside the open ball. -/
theorem isVanishingOn_compl_ball_of_isVanishingOn_compl_closedBall {T : 𝓢'(E, F)} {r : ℝ}
    (hr : 0 < r) (hT : IsVanishingOn T (Metric.closedBall 0 r)ᶜ) :
    IsVanishingOn T (Metric.ball 0 r)ᶜ := by
  refine isVanishingOn_of_frequently_smul_subset hT <| (frequently_gt_nhds (1 : ℝ)).mono ?_
  rintro c hc _ ⟨x, hx, rfl⟩
  rw [Set.mem_compl_iff, mem_ball_zero_iff, not_lt] at hx
  rw [Set.mem_compl_iff, mem_closedBall_zero_iff, not_le, norm_smul, Real.norm_eq_abs,
    abs_of_pos (one_pos.trans hc)]
  calc r < c * r := lt_mul_of_one_lt_left hr hc
    _ ≤ c * ‖x‖ := by gcongr

end Dilation

variable [FiniteDimensional ℝ E]

section Localization

variable [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]

/-- **Localization principle.** A tempered distribution on a finite-dimensional space vanishes on
every Schwartz function whose closed support avoids the support of the distribution. -/
theorem isVanishingOn_compl_dsupport [T2Space F] (T : 𝓢'(E, F)) :
    IsVanishingOn T (dsupport T)ᶜ := by
  -- On compactly supported tests this is the localization principle for test functions.
  have hc : ∀ g : 𝓢(E, ℂ), HasCompactSupport g → tsupport g ⊆ (dsupport T)ᶜ → T g = 0 := by
    intro g hg hgs
    let S : 𝓓((⊤ : Opens E), ℂ) →ₗ[ℂ] F :=
      { toFun φ := T (TestFunction.toSchwartzMapCLM ℂ φ)
        map_add' := by simp
        map_smul' := by simp }
    have hS : dsupport S ⊆ dsupport T := fun y hy ↦ by_contra fun hyT ↦ by
      obtain ⟨s, hs, hso, hys⟩ := (notMem_dsupport_iff y).1 hyT
      exact (notMem_dsupport_iff y).2 ⟨s, fun φ hφ ↦ hs _ (by simpa [S] using hφ), hso, hys⟩ hy
    have := Distribution.isVanishingOn_compl_dsupport S (g.toTestFunction hg (subset_univ _))
      (by simpa using hgs.trans (compl_subset_compl.2 hS))
    simpa [S] using this
  -- A general test is the limit of its products with dilated cutoffs.
  intro f hf
  set b : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  set b' := b.hasCompactSupport.toSchwartzMap b.contDiff
  have ht := SchwartzMap.tendsto_smulLeftCLM_comp_smul (F := ℂ) f
    (g := b') b.eventuallyEq_one.eq_of_nhds
  have hT := ((T : 𝓢(E, ℂ) →L[ℂ] F).continuous.tendsto f).comp
    (ht.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)))
  refine tendsto_nhds_unique hT (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hcs : HasCompactSupport (fun x ↦ b (ε • x)) := b.hasCompactSupport.comp_smul hε
  have hg := hcs.hasTemperateGrowth (b.contDiff.comp (contDiff_const_smul _))
  refine (hc _ ?_ ?_).symm <;> simp only [HasCompactSupport.toSchwartzMap_toFun, b']
  · rw [SchwartzMap.smulLeftCLM_apply hg]
    exact hcs.smul_right
  · rw [SchwartzMap.smulLeftCLM_apply hg]
    exact (tsupport_smul_subset_right _ _).trans hf

/-- A tempered distribution vanishes on an open set exactly when that set is disjoint from its
support. -/
theorem isVanishingOn_iff_disjoint_dsupport [T2Space F] (T : 𝓢'(E, F)) {s : Set E}
    (hs : IsOpen s) : IsVanishingOn T s ↔ Disjoint s (dsupport T) :=
  ⟨fun h ↦ h.disjoint_dsupport hs,
    fun h ↦ (isVanishingOn_compl_dsupport T).mono h.subset_compl_right⟩

/-- A tempered distribution is zero exactly when its support is empty. -/
theorem dsupport_eq_empty_iff [T2Space F] [IsTopologicalAddGroup F] {T : 𝓢'(E, F)} :
    dsupport T = ∅ ↔ T = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · ext f
    simpa using isVanishingOn_compl_dsupport T f (by simp [h])
  · rintro rfl
    exact univ_disjoint.1 ((isVanishingOn_iff_disjoint_dsupport _ isOpen_univ).1 fun _ _ ↦ rfl)

end Localization

section PointSupport

variable [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- **A tempered distribution supported at a point has finite order there.** If a tempered
distribution `T` with values in a normed space is supported in `{x}`, there is an `N` such that
`T f = 0` for every Schwartz function `f` whose iterated derivatives of order at most `N` vanish
at `x`. -/
theorem exists_apply_eq_zero_of_dsupport_subset_singleton {T : 𝓢'(E, F)} {x : E}
    (hT : dsupport T ⊆ {x}) :
    ∃ N : ℕ, ∀ f : 𝓢(E, ℂ), (∀ i ≤ N, iteratedFDeriv ℝ i f x = 0) → T f = 0 := by
  -- `T` has some finite order `N`.
  obtain ⟨N, hN⟩ := TemperedDistribution.exists_tendsto_zero_of_tendsto_seminorm T
  refine ⟨N, fun f hf ↦ ?_⟩
  have hvan : IsVanishingOn T {x}ᶜ :=
    (isVanishingOn_compl_dsupport T).mono (compl_subset_compl.2 hT)
  set b : ContDiffBump (0 : E) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  set g : ℝ → 𝓢(E, ℂ) := fun t ↦ SchwartzMap.smulLeftCLM ℂ (fun y ↦ b (t • (y - x))) f
  -- Cutting `f` off near `x` does not change the value of `T`.
  have heq : ∀ t : ℝ, 0 < t → T f = T (g t) := by
    intro t ht
    rw [← sub_eq_zero, ← map_sub]
    refine hvan _ (subset_compl_singleton_iff.2 (notMem_tsupport_iff_eventuallyEq.2 ?_))
    have hopen : IsOpen {y : E | t • (y - x) ∈ Metric.ball (0 : E) (1 / 2)} :=
      Metric.isOpen_ball.preimage (by fun_prop)
    filter_upwards [hopen.mem_nhds (by simp)] with y hy
    have hb : b (t • (y - x)) = 1 := b.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
    simp [g, SchwartzMap.smulLeftCLM_comp_smul_sub_apply b.contDiff b.hasCompactSupport ht.ne',
      hb]
  -- The seminorms of order at most `N` of the cut-off functions tend to zero.
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) (hN fun k n hn ↦
    SchwartzMap.tendsto_seminorm_smulLeftCLM_comp_smul_sub_atTop_of_iteratedFDeriv_eq_zero
      b.contDiff b.tsupport_eq.subset f hf k hn)
  filter_upwards [eventually_gt_atTop 0] with t ht
  exact heq t ht

/-- **Tempered distributions supported at a point.** A tempered distribution `T` on a
finite-dimensional space, with values in a normed space `F`, is supported in `{x}` if and only if
it is a finite sum of terms `f ↦ (∂^m δ_x) f • c` with `c ∈ F`, that is, a finite linear
combination of iterated directional derivatives `∂^m δ_x` of the Dirac distribution at `x` with
coefficients in `F`. For `F = ℂ`, `f ↦ (∂^m δ_x) f • c` is the scalar multiple `c • ∂^m δ_x`
(`PointwiseConvergenceCLM.postcomp_toSpanSingleton_eq_smul`). -/
theorem dsupport_subset_singleton_iff_mem_span {T : 𝓢'(E, F)} {x : E} :
    dsupport T ⊆ {x} ↔
      T ∈ Submodule.span ℂ (⋃ n : ℕ, range fun p : (Fin n → E) × F ↦
        PointwiseConvergenceCLM.postcomp 𝓢(E, ℂ) (ContinuousLinearMap.toSpanSingleton ℂ p.2)
          (∂^{p.1} (TemperedDistribution.delta x))) := by
  constructor
  · intro hT
    obtain ⟨N, hN⟩ := exists_apply_eq_zero_of_dsupport_subset_singleton hT
    -- Derivatives of `δ_x` along tuples of basis vectors, of order at most `N`.
    let b := Module.finBasis ℝ E
    let D : (Σ n : Fin (N + 1), Fin n → Fin (Module.finrank ℝ E)) → 𝓢'(E, ℂ) :=
      fun i ↦ ∂^{b ∘ i.2} (TemperedDistribution.delta x)
    -- Tempered distributions as linear maps; applying `toLin S` is applying `S` itself.
    let toLin := PointwiseConvergenceCLM.coeLM ℂ 𝓢(E, ℂ) ℂ
    have htoLin (S : 𝓢'(E, ℂ)) (f : 𝓢(E, ℂ)) : toLin S f = S f := rfl
    let toLinF := PointwiseConvergenceCLM.coeLM ℂ 𝓢(E, ℂ) F
    have htoLinF (f : 𝓢(E, ℂ)) : toLinF T f = T f := rfl
    -- `T` vanishes on the common kernel of the `D i`, so it is a combination of them.
    have hker : ⨅ i, LinearMap.ker (toLin (D i)) ≤ LinearMap.ker (toLinF T) := by
      intro f hf
      simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hf
      rw [LinearMap.mem_ker, htoLinF]
      refine hN f fun n hn ↦ ContinuousMultilinearMap.toMultilinearMap_injective
        (Module.Basis.ext_multilinear (fun _ ↦ b) fun v ↦ ?_)
      have := hf ⟨⟨n, Nat.lt_succ_of_le hn⟩, v ∘ Fin.rev⟩
      simp only [htoLin, D] at this
      rw [TemperedDistribution.iteratedLineDerivOp_delta_apply, mul_eq_zero] at this
      simpa only [ContinuousMultilinearMap.coe_coe, ContinuousMultilinearMap.toMultilinearMap_zero,
        zero_apply, Function.comp_def, Fin.rev_rev] using
        this.resolve_left (pow_ne_zero _ (by norm_num))
    obtain ⟨c, hc⟩ := Module.Dual.exists_eq_sum_smulRight_of_iInf_ker_le_ker hker
    have hT : T = ∑ i, PointwiseConvergenceCLM.postcomp 𝓢(E, ℂ)
        (ContinuousLinearMap.toSpanSingleton ℂ (c i)) (D i) := by
      ext f
      simp only [_root_.sum_apply, PointwiseConvergenceCLM.postcomp_apply_apply,
        ContinuousLinearMap.toSpanSingleton_apply]
      simpa only [htoLin, htoLinF, LinearMap.coe_sum, Finset.sum_apply,
        LinearMap.smulRight_apply] using LinearMap.congr_fun hc f
    rw [hT]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.subset_span (mem_iUnion.2 ⟨i.1, (b ∘ i.2, c i), rfl⟩)
  · intro hT
    have hvan : IsVanishingOn T {x}ᶜ := by
      induction hT using Submodule.span_induction with
      | mem S hS =>
        obtain ⟨n, p, rfl⟩ := mem_iUnion.1 hS
        intro f hf
        rw [PointwiseConvergenceCLM.postcomp_apply_apply,
          Distribution.TemperedDistribution.IsVanishingOn.iteratedLineDerivOp
            (TemperedDistribution.isVanishingOn_delta x) p.1 f hf, map_zero]
      | zero => intro f _; simp
      | add S S' _ _ hS hS' => intro f hf; simp [hS f hf, hS' f hf]
      | smul a S _ hS => intro f hf; simp [hS f hf]
    exact disjoint_compl_left_iff_subset.1 (hvan.disjoint_dsupport isOpen_compl_singleton)

end PointSupport

end Distribution.TemperedDistribution

namespace SchwartzMap

open MeasureTheory

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- **A Schwartz function vanishes off its support as a tempered distribution.** The tempered
distribution `∫ g • f ∂μ` of a Schwartz function `f` vanishes on the complement of `tsupport f`. -/
theorem isVanishingOn_toTemperedDistributionCLM_compl_tsupport
    (μ : Measure E := by volume_tac) [μ.HasTemperateGrowth] (f : 𝓢(E, F)) :
    Distribution.IsVanishingOn (SchwartzMap.toTemperedDistributionCLM E F μ f) (tsupport f)ᶜ := by
  intro g hg
  simp only [SchwartzMap.toTemperedDistributionCLM_apply_apply]
  refine integral_eq_zero_of_ae (ae_of_all _ fun x ↦ ?_)
  by_cases hx : x ∈ tsupport g
  · simp [image_eq_zero_of_notMem_tsupport fun h ↦ hg hx h]
  · simp [image_eq_zero_of_notMem_tsupport hx]

end SchwartzMap

namespace TemperedDistribution

open FourierTransform

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- **Compactly supported Fourier transforms are band-limited.** If the Fourier transform of a
Schwartz function `φ` has compact support, then the Fourier transform of `φ` as a tempered
distribution vanishes outside some closed ball of positive radius centred at `0`. -/
theorem exists_pos_isVanishingOn_fourier_compl_closedBall_of_hasCompactSupport [CompleteSpace F]
    {φ : 𝓢(E, F)} (hφ : HasCompactSupport ((𝓕 φ : 𝓢(E, F)) : E → F)) :
    ∃ R > 0, Distribution.IsVanishingOn (𝓕 (φ : 𝓢'(E, F)) : 𝓢'(E, F))
      (Metric.closedBall 0 R)ᶜ := by
  obtain ⟨R₀, hR₀⟩ := hφ.isCompact.isBounded.subset_closedBall 0
  refine ⟨max R₀ 1, by positivity, ?_⟩
  rw [fourier_toTemperedDistributionCLM_eq]
  exact Distribution.IsVanishingOn.mono
    (Set.compl_subset_compl.2 (hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))))
    (SchwartzMap.isVanishingOn_toTemperedDistributionCLM_compl_tsupport _ _)

/-- **Splitting off the spectrum at a point.** For a point `x` and an order `N` there are a
continuous linear map `P` on Schwartz space such that `h - P h` is flat to order `N` at `x` for
every `h`, and a continuous linear map `R` on the tempered distributions such that the Fourier
transform of `R u` vanishes on `E \ {x}` and `(u - R u) ψ = u (𝓕 (𝓕⁻ ψ - P (𝓕⁻ ψ)))`. So modulo
distributions with spectrum at `x`, a tempered distribution `u` only has to be tested against
Fourier transforms of functions flat at `x`. -/
theorem exists_isVanishingOn_fourier_compl_singleton_and_sub_apply_eq {F : Type*}
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousConstSMul ℂ F] (x : E) (N : ℕ) :
    ∃ (P : 𝓢(E, ℂ) →L[ℂ] 𝓢(E, ℂ)) (R : 𝓢'(E, F) →L[ℂ] 𝓢'(E, F)),
      (∀ h : 𝓢(E, ℂ), ∀ i ≤ N, iteratedFDeriv ℝ i (h - P h) x = 0) ∧
        (∀ u, Distribution.IsVanishingOn (𝓕 (R u) : 𝓢'(E, F)) {x}ᶜ) ∧
          ∀ u ψ, (u - R u) ψ = u (𝓕 (𝓕⁻ ψ - P (𝓕⁻ ψ))) := by
  obtain ⟨P, hPflat, hP0⟩ :=
    SchwartzMap.exists_continuousLinearMap_iteratedFDeriv_sub_eq_zero ℂ (F := ℂ) x N
  -- `R u` tests `u` against the part of `𝓕⁻ ψ` carried by its jet at `x`.
  set R : 𝓢'(E, F) →L[ℂ] 𝓢'(E, F) := PointwiseConvergenceCLM.precomp F
    (fourierCLM ℂ 𝓢(E, ℂ) ∘L P ∘L fourierInvCLM ℂ 𝓢(E, ℂ))
  have hR (u : 𝓢'(E, F)) (ψ : 𝓢(E, ℂ)) : R u ψ = u (𝓕 (P (𝓕⁻ ψ))) := by
    simp only [R, PointwiseConvergenceCLM.precomp_apply]
    -- `𝓢'(E, F)` is a type synonym of `𝓢(E, ℂ) →L[ℂ] F` with its own coercion to functions, so
    -- `ContinuousLinearMap.comp_apply` cannot rewrite the outer composition; unfold it by hand.
    change u ((fourierCLM ℂ 𝓢(E, ℂ) ∘L P ∘L fourierInvCLM ℂ 𝓢(E, ℂ)) ψ) = _
    simp only [ContinuousLinearMap.comp_apply, fourierCLM_apply, fourierInvCLM_apply]
  refine ⟨P, R, hPflat, fun u ψ hψ ↦ ?_, fun u ψ ↦ ?_⟩
  · -- A test function supported away from `x` has zero jet there.
    have hψ0 : P ψ = 0 := hP0 ψ fun i _ ↦ Function.notMem_support.1 fun h ↦
      hψ (support_iteratedFDeriv_subset i h) rfl
    rw [fourier_apply, hR, fourierInv_fourier_eq, hψ0]
    simp
  · rw [_root_.sub_apply, hR, FourierTransform.fourier_sub, map_sub,
      fourier_fourierInv_eq]

/-- **Summation preserves Fourier vanishing on a common set.** If the Fourier transforms of the
terms `f i` of a series vanish on `s`, so does that of its sum `v` in `𝓢'(E, F)`. -/
theorem isVanishingOn_fourier_of_hasSum {F : Type*} [AddCommGroup F] [Module ℂ F]
    [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousConstSMul ℂ F] [T1Space F]
    {ι : Type*} {f : ι → 𝓢'(E, F)} {v : 𝓢'(E, F)} {s : Set E}
    (hf : ∀ i, Distribution.IsVanishingOn (𝓕 (f i) : 𝓢'(E, F)) s) (hv : HasSum f v) :
    Distribution.IsVanishingOn (𝓕 v : 𝓢'(E, F)) s :=
  .of_hasSum hf fun ψ ↦ by
    simp only [fourier_apply]
    exact hv.map (PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) F (𝓕 ψ))
      (PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) F (𝓕 ψ)).continuous

end TemperedDistribution
