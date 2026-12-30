/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Dynamics.Flow.TimeDependent
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.BumpFunction.DerivativeApproximation
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.ContDiff.Displacement
import TauCeti.Analysis.Calculus.DisplacementIsotopy.FlowBox
import TauCeti.Analysis.Calculus.Incidence.SmallDiffeomorph
import TauCeti.Analysis.Calculus.MeanValue.Lipschitz
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Dynamics.Flow.TimeDependent.Comparison

/-!
# Steering the traces of immersions transverse in a slab

Let `v` be a jointly `C^n` time-dependent vector field on a finite-dimensional real vector space
`V`, with globally Lipschitz suspension and flow `φ`, `1 ≤ n ≤ ∞`. Let `a : A → V` and `b : B → V`
be `C^n` maps which are immersions at the points of compact sets `K ⊆ A` and `L ⊆ B`. We think of
the image of `a` as a trace on the entrance `{τ₀} × V` of the slab `[τ₀, τ₁] × V`, and of that of
`b` as a trace on its exit. This file modifies `v` inside the slab, by a `C^m`-small amount for any
finite `m ≤ n`, so that the flow carries the first trace to one which is transverse to the second:
`φ'(τ₀, τ₁) ∘ a` is transverse to `b` at the points of `K × L`
(`TauCeti.exists_timeDependentFlow_range_fderiv_comp_sup_range_fderiv_eq_top`). The new field is
again jointly `C^n`. It is equal to `v` outside a compact subset of the open slab, which can be
chosen in any given neighbourhood of the orbits of the points `a x`, `x ∈ K`.

No relation between `n` and the dimensions is needed, and no derivative is lost: the field and the
two traces have the same regularity `n`, which may be `1`. This is the local step in the density of
the Morse–Smale metrics of finite regularity. In coordinates adapted to the regular levels of a
`C^(n+1)` function `f`, the normalized gradient field of a `C^n` metric is `(1, v)`, with `v` only
`C^n`, and `a` and `b` parametrize the traces of an unstable and of a stable manifold, which are
only `C^n` as well.

## The proof

* A small `C^n` diffeomorphism `h` of `V` makes `a` transverse to the target `b` carried back to the
  entrance (`TauCeti.exists_diffeomorph_range_fderiv_comp_sup_range_fderiv_eq_top`). Sard's theorem
  is only used there, for a smooth approximation of `a`, so that a low regularity is no obstacle.
* If `v` is jointly `C^(n+1)`, the diffeomorphism `h` is realized by the steered field of its
  displacement isotopy, whose transit map is `φ(τ₀, τ₁) ∘ h`. The construction loses one derivative
  of `v`, since it differentiates the flow.
* A field which is only `C^n` is therefore first replaced, in a smaller slab and near the orbits of
  the points `a x`, by a smooth field `s`. The steering of `s` in the smaller slab is supported
  where the replacement is equal to `s`, so that it can be glued. Outside the smaller slab the flow
  is a `C^n` diffeomorphism at each time, and it carries the two traces to the ends of the smaller
  slab.

For a trace which is a graph, a target which is a linear subspace, a field with one more
derivative and `C¹`-small changes, see `TauCeti.Analysis.Calculus.DisplacementIsotopy.Transverse`,
which also gives a smooth graph as the new trace.

## Main results

* `TauCeti.exists_timeDependentFlow_range_fderiv_comp_sup_range_fderiv_eq_top`: a jointly `C^n`
  field has `C^m`-small modifications in a slab, supported near the orbits of a compact piece of a
  `C^n` immersion `a`, whose transit map makes `a` transverse to a `C^n` immersion `b`.

## References

* S. Smale, *On gradient dynamical systems*, Ann. of Math. **74** (1961), 199–206 (modifying a
  gradient-like field in a slab of regular levels to achieve transversality).
* M. Audin and M. Damian, *Théorie de Morse et homologie de Floer*, EDP Sciences, 2010,
  Lemme 2.2.8 (perturbing a pseudo-gradient field in a slab of regular levels).
* M. W. Hirsch, *Differential Topology*, Graduate Texts in Mathematics 33, Springer, 1976,
  Chapter 3, §2 (transversality by small perturbations).
-/

public section

open Function Metric Set
open scoped ContDiff Manifold NNReal Topology

namespace TauCeti

variable {A B V : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A smooth function which is `0` up to time `σ₀` and `1` from time `σ₁` on, with bounded
derivatives. -/
private theorem exists_slabCutoff (n : ℕ) {σ₀ σ₁ : ℝ} (hσ : σ₀ < σ₁) :
    ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ τ ≤ σ₀, ρ τ = 0) ∧ (∀ τ, σ₁ ≤ τ → ρ τ = 1) ∧
      (∀ τ, |ρ τ| ≤ 1) ∧ ∃ R, ∀ i ≤ n, ∀ τ, ‖iteratedDeriv i ρ τ‖ ≤ R := by
  have hpos : 0 < σ₁ - σ₀ := sub_pos.2 hσ
  set ρ : ℝ → ℝ := fun τ ↦ Real.smoothTransition ((τ - σ₀) / (σ₁ - σ₀))
  have hρ : ContDiff ℝ ∞ ρ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have h0 (τ : ℝ) (hτ : τ ≤ σ₀) : ρ τ = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le)
  have h1 (τ : ℝ) (hτ : σ₁ ≤ τ) : ρ τ = 1 :=
    Real.smoothTransition.one_of_one_le ((one_le_div hpos).2 (by linarith))
  have hb (τ : ℝ) : |ρ τ| ≤ 1 := Real.smoothTransition.abs_le_one _
  -- On the slab the derivatives are bounded by compactness, and off the slab `ρ` is constant.
  obtain ⟨R, hR⟩ := (hρ.of_le (by exact_mod_cast le_top) :
    ContDiff ℝ n ρ).exists_norm_iteratedDeriv_le_of_isCompact (isCompact_Icc (a := σ₀) (b := σ₁))
  refine ⟨ρ, hρ, h0, h1, hb, max R 1, fun i hi τ ↦ ?_⟩
  by_cases hτ : τ ∈ Icc σ₀ σ₁
  · exact (hR i hi τ hτ).trans (le_max_left _ _)
  rcases eq_or_ne i 0 with rfl | hi0
  · simpa using (hb τ).trans (le_max_right _ _)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ρ =ᶠ[𝓝 τ] fun _ ↦ c := by
    rcases not_and_or.1 hτ with h | h
    · exact ⟨0, Filter.eventually_of_mem (Iio_mem_nhds (not_le.1 h)) fun s hs ↦ h0 s (le_of_lt hs)⟩
    · exact ⟨1, Filter.eventually_of_mem (Ioi_mem_nhds (not_le.1 h)) fun s hs ↦ h1 s (le_of_lt hs)⟩
  rw [hc.iteratedDeriv_eq i, iteratedDeriv_const, ite_eq_right hi0]
  simp

/-- A `C^n` map is replaced, where a cutoff `χ` is one, by a smooth compactly supported map, with an
error which is `C^m`-small for a finite `m ≤ n`. -/
private theorem exists_contDiff_norm_iteratedFDeriv_smul_sub_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {n : ℕ∞} {m : ℕ} {f : E → F}
    (hf : ContDiff ℝ n f) (hmn : m ≤ n) {χ : E → ℝ} (hχ : ContDiff ℝ m χ)
    (hχc : HasCompactSupport χ) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      ∀ k ≤ m, ∀ x, ‖iteratedFDeriv ℝ k (fun x ↦ χ x • (g x - f x)) x‖ ≤ ε := by
  have hmn' : (m : ℕ∞ω) ≤ n := by exact_mod_cast hmn
  obtain ⟨C, hC0, hC⟩ := exists_norm_iteratedFDeriv_smul_comp_le (G := F) hχ hχc isOpen_univ
    contDiffOn_id isOpen_univ (mapsTo_univ _ _) (subset_univ _)
  have hδ : 0 < ε / (C + 1) := by positivity
  obtain ⟨g, L, hL, -, hg, hlim⟩ :=
    hf.contDiffOn.exists_contDiff_hasCompactSupport_tendstoUniformlyOn_iteratedFDeriv (N := n)
      isOpen_univ hχc (subset_univ _)
  obtain ⟨i, hi⟩ : ∃ i, ∀ k ∈ Finset.range (m + 1), ∀ x ∈ tsupport χ,
      ‖iteratedFDeriv ℝ k f x - iteratedFDeriv ℝ k (g i) x‖ < ε / (C + 1) :=
    ((Finset.eventually_all _).2 fun k hk ↦ by
      simpa only [dist_eq_norm] using Metric.tendstoUniformlyOn_iff.1
        (hlim k (hmn.trans' (by exact_mod_cast Finset.mem_range_succ_iff.1 hk))) _ hδ).exists
  have hgn : ContDiff ℝ n (g i) := (hg i).1.of_le (by exact_mod_cast le_top)
  refine ⟨g i, (hg i).1, hL.of_isClosed_subset (isClosed_tsupport _) (hg i).2, fun k hk x ↦ ?_⟩
  refine (hC (fun x ↦ g i x - f x) ((hgn.sub hf).of_le hmn').contDiffOn (ε / (C + 1))
    (fun j hj x hx ↦ ?_) k hk x).trans ?_
  · rw [image_id] at hx
    have hj' : (j : ℕ∞ω) ≤ n := hmn'.trans' (by exact_mod_cast hj)
    rw [fun_iteratedFDeriv_sub_apply (hgn.contDiffAt.of_le hj') (hf.contDiffAt.of_le hj'),
      norm_sub_rev]
    exact (hi j (Finset.mem_range_succ_iff.2 hj) x hx).le
  · rw [max_eq_left hδ.le, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith

variable [FiniteDimensional ℝ V] {n : ℕ∞} {m : ℕ} {a : A → V} {b : B → V} {U Kc : Set A}
  {U' L : Set B} {W : Set (ℝ × V)} {K : ℝ≥0} {v : ℝ → V → V} {τ₀ τ₁ : ℝ}

/-- The derivative of the evolution of a point `a x` for the flow of a jointly `C¹` field is
injective when that of `a` is. -/
private theorem injective_fderiv_timeDependentFlow_comp
    (hv : LipschitzWith K (timeDependentSuspension v))
    (hvs : ContDiff ℝ 1 fun p : ℝ × V ↦ v p.1 p.2) (s t : ℝ) {x : A} (ha : DifferentiableAt ℝ a x)
    (hai : Injective (fderiv ℝ a x)) :
    Injective (fderiv ℝ (timeDependentFlow v hv s t ∘ a) x) := by
  have := FiniteDimensional.completeSpace ℝ V
  rw [fderiv_comp x (differentiable_timeDependentFlow hv hvs s t _) ha]
  exact (LinearMap.injective_iff_surjective.2
    (surjective_fderiv_timeDependentFlow hv hvs s t (a x)) :
      Injective (fderiv ℝ (timeDependentFlow v hv s t) (a x)).toLinearMap).comp hai

/-- **Transversality at a time is transversality at another time.** The derivatives of the time maps
of the flow of a jointly `C¹` field preserve transversality at a point of incidence. -/
private theorem range_fderiv_timeDependentFlow_comp_sup_eq_top
    (hv : LipschitzWith K (timeDependentSuspension v))
    (hvs : ContDiff ℝ 1 fun p : ℝ × V ↦ v p.1 p.2) (s t : ℝ) {x : A} {y : B}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b y)
    (hab : a x = timeDependentFlow v hv t s (b y))
    (h : (fderiv ℝ a x).range ⊔ (fderiv ℝ (timeDependentFlow v hv t s ∘ b) y).range = ⊤) :
    (fderiv ℝ (timeDependentFlow v hv s t ∘ a) x).range ⊔ (fderiv ℝ b y).range = ⊤ := by
  have := FiniteDimensional.completeSpace ℝ V
  have hd (s t : ℝ) := differentiable_timeDependentFlow hv hvs s t
  have hbb : timeDependentFlow v hv s t ∘ (timeDependentFlow v hv t s ∘ b) = b := by
    funext y
    simp
  -- The surjective derivative of the time map carries the two ranges to ranges spanning `V`.
  have hs := surjective_fderiv_timeDependentFlow hv hvs s t (a x)
  rw [← congrArg (fderiv ℝ · y) hbb, fderiv_comp x (hd s t _) ha,
    fderiv_comp y (hd s t _) ((hd t s _).comp y hb), comp_apply, ← hab,
    ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.toLinearMap_comp,
    LinearMap.range_comp, LinearMap.range_comp, ← Submodule.map_sup, h, Submodule.map_top,
    LinearMap.range_eq_top]
  exact hs

/-- **Realizing a small diffeomorphism as a transit map.** For a jointly `C^(n+1)` field `v`, a
`C^n` displacement `h - id` which is `C^m`-small enough and has support in a fixed ball is realized
by a jointly `C^n` field `v'`: the flow of `v'` from `τ₀` to `τ₁` is `φ(τ₀, τ₁) ∘ h`. The difference
`v' - v` is `C^m`-small and is supported in the orbits, between the times `τ₀` and `τ₁`, of the
points of the support of `h - id`. -/
private theorem exists_pos_forall_exists_timeDependentFlow_eq_comp
    (hv : LipschitzWith K (timeDependentSuspension v)) (hm : 1 ≤ m) (hmn : m ≤ n)
    (hvs : ContDiff ℝ (n + 1) fun p : ℝ × V ↦ v p.1 p.2) (hτ : τ₀ < τ₁) (r : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ h : V → V, ContDiff ℝ n h → (tsupport fun z ↦ h z - z) ⊆ closedBall 0 r →
      (∀ k ≤ m, ∀ z, ‖iteratedFDeriv ℝ k (fun z ↦ h z - z) z‖ ≤ δ) →
      ∃ v' : ℝ → V → V, ContDiff ℝ n (fun p : ℝ × V ↦ v' p.1 p.2) ∧
        (∀ t ∉ Ioo τ₀ τ₁, v' t = v t) ∧
        (tsupport fun p : ℝ × V ↦ v' p.1 p.2 - v p.1 p.2) ⊆
          timeDependentFlowBox hv τ₀ '' (Icc τ₀ τ₁ ×ˢ tsupport fun z ↦ h z - z) ∧
        (∀ k ≤ m, ∀ p, ‖iteratedFDeriv ℝ k (fun p : ℝ × V ↦ v' p.1 p.2 - v p.1 p.2) p‖ ≤ ε) ∧
        ∀ {K' : ℝ≥0} (hv' : LipschitzWith K' (timeDependentSuspension v')) (z : V),
          timeDependentFlow v' hv' τ₀ τ₁ z = timeDependentFlow v hv τ₀ τ₁ (h z) := by
  have := FiniteDimensional.completeSpace ℝ V
  have hmn' : (m : ℕ∞ω) ≤ n := by exact_mod_cast hmn
  have hn1 : (1 : ℕ∞ω) ≤ n := hmn'.trans' (by exact_mod_cast hm)
  obtain ⟨ρ, hρs, hρ0, hρ1, hρ, R, hR⟩ := exists_slabCutoff (m + 1) hτ
  have hhalf : (1 / 2 : ℝ≥0) < 1 := by norm_num
  obtain ⟨C, hC0, hC⟩ :=
    exists_norm_iteratedFDeriv_timeDependentFlowBoxPushforward_displacementIsotopyGenerator_sub_le
      (hv := hv) (τ₀ := τ₀) (hvs.of_le (add_le_add_left hmn' 1)) (isCompact_Icc (a := τ₀) (b := τ₁))
      (isCompact_closedBall (0 : V) r) hρ (hρs.of_le (by exact_mod_cast le_top)) hR hhalf 1
  refine ⟨min (1 / 2) (ε / (C + 1)), lt_min (by norm_num) (by positivity),
    fun h hh hsupp hhδ ↦ ?_⟩
  have hu : LipschitzWith (1 / 2) fun z ↦ h z - z := by
    refine (lipschitzWith_of_norm_fderiv_le
      ((hh.sub contDiff_id).differentiable (zero_lt_one.trans_le hn1).ne')
      (C := 1 / 2) fun z ↦ ?_).weaken (Real.toNNReal_le_iff_le_coe.2 (by norm_num))
    rw [← norm_iteratedFDeriv_one]
    exact (hhδ 1 hm z).trans (min_le_left _ _)
  have hρ0' (τ : ℝ) (hτ : τ ≤ τ₀) : ρ τ = ρ τ₀ := (hρ0 τ hτ).trans (hρ0 τ₀ le_rfl).symm
  have hρ1' (τ : ℝ) (hτ : τ₁ ≤ τ) : ρ τ = ρ τ₁ := (hρ1 τ hτ).trans (hρ1 τ₁ le_rfl).symm
  have hts := tsupport_timeDependentFlowBoxPushforward_displacementIsotopyGenerator_sub_subset
    (hv := hv) hu hhalf hρ hρ0' hρ1'
    ((isCompact_closedBall (0 : V) r).of_isClosed_subset (isClosed_tsupport _) hsupp)
  refine ⟨timeDependentFlowBoxPushforward hv τ₀ (displacementIsotopyGenerator hu hhalf hρ),
    contDiff_timeDependentFlowBoxPushforward hv τ₀ n hvs
      (contDiff_displacementIsotopyGenerator hu hhalf hρ hh (hρs.of_le (by exact_mod_cast le_top))),
    fun _ ↦ timeDependentFlowBoxPushforward_displacementIsotopyGenerator_of_notMem_Ioo
      hu hhalf hρ hρ0' hρ1', hts, fun k hk p ↦ ?_, fun hv' z ↦ ?_⟩
  · by_cases hp : p.1 ∈ Icc τ₀ τ₁
    · refine (hC hu (hh.of_le hmn') ((subset_tsupport _).trans hsupp)
        ((min_le_left _ _).trans (by norm_num)) hhδ p.1 hp p.2 k hk).trans
          ((mul_le_mul_of_nonneg_left (min_le_right _ _) hC0).trans ?_)
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    · refine (norm_eq_zero.2 (image_eq_zero_of_notMem_tsupport fun hp' ↦ ?_)).trans_le hε.le
      obtain ⟨q, hq, rfl⟩ := hts (tsupport_iteratedFDeriv_subset k hp')
      exact hp (by simpa using hq.1)
  · rw [timeDependentFlow_timeDependentFlowBoxPushforward_displacementIsotopyGenerator
      (hvs.of_le (hn1.trans le_self_add)) hu hhalf hρ (hρs.differentiable (by simp))
      (hρ0 τ₀ le_rfl) hv', displacementIsotopy_of_eq_one (hρ1 τ₁ le_rfl)]

/-- **Steering for a field with one more derivative**: the case of the main theorem of this file in
which the field `v` is jointly `C^(n+1)`. No approximation of the field is needed. -/
private theorem exists_steering_of_contDiff_succ (hv : LipschitzWith K (timeDependentSuspension v))
    (hn : 1 ≤ n) (hmn : m ≤ n) (hvs : ContDiff ℝ (n + 1) fun p : ℝ × V ↦ v p.1 p.2) (hτ : τ₀ < τ₁)
    (hK : IsCompact Kc) (hL : IsCompact L) (hU : IsOpen U) (hKU : Kc ⊆ U) (hU' : IsOpen U')
    (hLU' : L ⊆ U') (ha : ContDiffOn ℝ n a U) (hb : ContDiffOn ℝ n b U')
    (hai : ∀ x ∈ Kc, Injective (fderiv ℝ a x)) (hbi : ∀ y ∈ L, Injective (fderiv ℝ b y))
    (hW : IsOpen W) (haW : ∀ x ∈ Kc, ∀ t ∈ Icc τ₀ τ₁, (t, timeDependentFlow v hv τ₀ t (a x)) ∈ W)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ v' : ℝ → V → V, ContDiff ℝ n (fun p : ℝ × V ↦ v' p.1 p.2) ∧
      (∀ t ∉ Ioo τ₀ τ₁, v' t = v t) ∧
      HasCompactSupport (fun p : ℝ × V ↦ v' p.1 p.2 - v p.1 p.2) ∧
      (tsupport fun p : ℝ × V ↦ v' p.1 p.2 - v p.1 p.2) ⊆ W ∩ Icc τ₀ τ₁ ×ˢ univ ∧
      (∀ k ≤ m, ∀ p, ‖iteratedFDeriv ℝ k (fun p : ℝ × V ↦ v' p.1 p.2 - v p.1 p.2) p‖ ≤ ε) ∧
      ∀ {K' : ℝ≥0} (hv' : LipschitzWith K' (timeDependentSuspension v')),
        ∀ x ∈ Kc, ∀ y ∈ L, timeDependentFlow v' hv' τ₀ τ₁ (a x) = b y →
          (fderiv ℝ (timeDependentFlow v' hv' τ₀ τ₁ ∘ a) x).range ⊔ (fderiv ℝ b y).range = ⊤ := by
  have := FiniteDimensional.completeSpace ℝ V
  have hn1 : (1 : ℕ∞ω) ≤ n := by exact_mod_cast hn
  have hmax : ((max 1 m : ℕ) : ℕ∞) ≤ n := by exact_mod_cast max_le hn hmn
  have hn0 : (n : ℕ∞ω) ≠ 0 := (zero_lt_one.trans_le hn1).ne'
  have hvn : ContDiff ℝ n fun p : ℝ × V ↦ v p.1 p.2 := hvs.of_le le_self_add
  have hv1 : ContDiff ℝ 1 fun p : ℝ × V ↦ v p.1 p.2 := hvn.of_le hn1
  have hbd (y : B) (hy : y ∈ L) : DifferentiableAt ℝ b y :=
    (hb.contDiffAt (hU'.mem_nhds (hLU' hy))).differentiableAt hn0
  have had (x : A) (hx : x ∈ Kc) : DifferentiableAt ℝ a x :=
    (ha.contDiffAt (hU.mem_nhds (hKU hx))).differentiableAt hn0
  -- The displacement is supported in a ball, at points whose orbits stay in `W`.
  obtain ⟨r, hr⟩ := (hK.image_of_continuousOn (ha.continuousOn.mono hKU)).isBounded.subset_ball 0
  have hW₀ : IsOpen ({z | ∀ t ∈ Icc τ₀ τ₁, (t, timeDependentFlow v hv τ₀ t z) ∈ W} ∩ ball 0 r) :=
    (isOpen_setOf_forall_timeDependentFlow_mem hv hW isCompact_Icc τ₀).inter isOpen_ball
  obtain ⟨δ, hδ, H⟩ := exists_pos_forall_exists_timeDependentFlow_eq_comp hv (le_max_left 1 m)
    hmax hvs hτ r hε
  -- The diffeomorphism `h` makes `a` transverse to the target carried back to the time `τ₀`.
  obtain ⟨h, hhc, hsupp, hhδ, htr⟩ :=
    exists_diffeomorph_range_fderiv_comp_sup_range_fderiv_eq_top (n := n) (m := max 1 m)
      (b := timeDependentFlow v hv τ₁ τ₀ ∘ b) hn hmax hK hL hU hKU hU' hLU'
      hW₀ ha ((contDiff_timeDependentFlow_apply hv (r := n) hvn _ _).comp_contDiffOn hb)
      (fun x hx _ _ _ ↦ ⟨haW x hx, hr (mem_image_of_mem a hx)⟩)
      (fun x hx y hy _ ↦ ⟨hai x hx,
        injective_fderiv_timeDependentFlow_comp hv hv1 _ _ (hbd y hy) (hbi y hy)⟩) hδ
  obtain ⟨v', hv'n, hv'o, hv's, hv'ε, hv'h⟩ := H h h.contDiff
    (hsupp.trans (inter_subset_right.trans ball_subset_closedBall)) hhδ
  refine ⟨v', hv'n, hv'o, ((isCompact_Icc.prod hhc).image
    (timeDependentFlowBox hv τ₀).continuous).of_isClosed_subset (isClosed_tsupport _) hv's,
    hv's.trans ?_, fun k hk ↦ hv'ε k (hk.trans (le_max_right 1 m)), fun hv' x hx y hy hxy ↦ ?_⟩
  · rintro _ ⟨⟨t, z⟩, ⟨ht, hz⟩, rfl⟩
    rw [timeDependentFlowBox_apply]
    exact ⟨(hsupp hz).1 t ht, ht, mem_univ _⟩
  · have hhx : h (a x) = timeDependentFlow v hv τ₁ τ₀ (b y) := by
      rw [← hxy, hv'h hv', timeDependentFlow_trans, timeDependentFlow_self]
    rw [show timeDependentFlow v' hv' τ₀ τ₁ ∘ a = timeDependentFlow v hv τ₀ τ₁ ∘ (h ∘ a) from
      funext fun x ↦ hv'h hv' (a x)]
    exact range_fderiv_timeDependentFlow_comp_sup_eq_top hv hv1 _ _
      ((h.contDiff.differentiable hn0 _).comp x (had x hx)) (hbd y hy) hhx (htr x hx y hy hhx)

/-- **Smoothing a field in a tube.** Let `T` be a compact set with an open neighbourhood `O`. There
is an open set `G` between them such that the jointly `C^n` field `v` has jointly `C^n`
modifications `v₁`, as `C^m`-close to `v` as desired, which agree on `G` with a jointly smooth field
`s` and are equal to `v` outside a compact subset of `O`. -/
private theorem exists_isOpen_forall_exists_smoothing
    (hv : LipschitzWith K (timeDependentSuspension v))
    (hn : 1 ≤ n) (hmn : m ≤ n) (hvs : ContDiff ℝ n fun p : ℝ × V ↦ v p.1 p.2) {T O : Set (ℝ × V)}
    (hT : IsCompact T) (hO : IsOpen O) (hTO : T ⊆ O) :
    ∃ G : Set (ℝ × V), IsOpen G ∧ T ⊆ G ∧ G ⊆ O ∧ ∀ ε > 0, ∃ s v₁ : ℝ → V → V,
      ContDiff ℝ ∞ (fun p : ℝ × V ↦ s p.1 p.2) ∧
      (∃ C : ℝ≥0, LipschitzWith C (timeDependentSuspension s)) ∧
      (∃ C : ℝ≥0, LipschitzWith C (timeDependentSuspension v₁)) ∧
      ContDiff ℝ n (fun p : ℝ × V ↦ v₁ p.1 p.2) ∧
      HasCompactSupport (fun p : ℝ × V ↦ v₁ p.1 p.2 - v p.1 p.2) ∧
      (tsupport fun p : ℝ × V ↦ v₁ p.1 p.2 - v p.1 p.2) ⊆ O ∧
      (∀ k ≤ m, ∀ p, ‖iteratedFDeriv ℝ k (fun p : ℝ × V ↦ v₁ p.1 p.2 - v p.1 p.2) p‖ ≤ ε) ∧
      ∀ p ∈ G, v₁ p.1 p.2 = s p.1 p.2 := by
  have := FiniteDimensional.completeSpace ℝ V
  have hn1 : (1 : ℕ∞ω) ≤ n := by exact_mod_cast hn
  obtain ⟨χ, hχ, -, hχT, hχc, hχO⟩ := hT.exists_contDiff_cutoff hO hTO
  have hχn : ContDiff ℝ n χ := hχ.of_le (by exact_mod_cast le_top)
  have hχ1 (p : ℝ × V) (hp : p ∈ interior (χ ⁻¹' {1})) : χ p = 1 := interior_subset hp
  refine ⟨interior (χ ⁻¹' {1}), isOpen_interior, hχT,
    fun p hp ↦ hχO (subset_tsupport _ (by simp [hχ1 p hp])), fun ε hε ↦ ?_⟩
  obtain ⟨g, hg, hgc, hgε⟩ := exists_contDiff_norm_iteratedFDeriv_smul_sub_le hvs hmn
    (hχ.of_le (by exact_mod_cast le_top)) hχc hε
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hgc hg (by simp)
  set d : ℝ × V → V := fun p ↦ χ p • (g p - v p.1 p.2)
  have hd : ContDiff ℝ n d := hχn.smul ((hg.of_le (by exact_mod_cast le_top)).sub hvs)
  have hdc : HasCompactSupport d := hχc.smul_right
  have hdO : tsupport d ⊆ O := (closure_mono (support_smul_subset_left _ _)).trans hχO
  set v₁ : ℝ → V → V := fun t z ↦ v t z + d (t, z)
  have hsub : (fun p : ℝ × V ↦ v₁ p.1 p.2 - v p.1 p.2) = d := funext fun p ↦ add_sub_cancel_left _ _
  exact ⟨fun t z ↦ g (t, z), v₁, hg, ⟨C, lipschitzWith_timeDependentSuspension hC⟩,
    exists_lipschitzWith_timeDependentSuspension_of_hasCompactSupport_sub hv
      (by rw [hsub]; exact hd.of_le hn1) (by rwa [hsub]),
    hvs.add hd, by rwa [hsub], by rwa [hsub], by rwa [hsub], fun p hp ↦ by simp [v₁, d, hχ1 p hp]⟩

/-- **Smoothing a field along the orbits.** Suppose that the orbits from time `τ₀` of the points of
the compact set `Z` stay in the open set `W` during `[τ₀, τ₁]`, and let `τ₀ < σ₀` and `σ₁ < τ₁`. The
field has jointly `C^n` and `C^m`-small modifications `v₁`, supported in `W` at times in `(τ₀, τ₁)`,
which are smooth in an open set `G`. For every field `η`-close to `v`, the orbits of the points of
`Z` stay in `W` during `[τ₀, τ₁]`, and in `G` during `[σ₀, σ₁]`. -/
private theorem exists_isOpen_forall_smoothing_forall_mem
    (hv : LipschitzWith K (timeDependentSuspension v)) (hn : 1 ≤ n) (hmn : m ≤ n)
    (hvs : ContDiff ℝ n fun p : ℝ × V ↦ v p.1 p.2) {σ₀ σ₁ : ℝ} (h₀ : τ₀ < σ₀)
    (h₁ : σ₁ < τ₁) {Z : Set V} (hZ : IsCompact Z) (hW : IsOpen W)
    (hZW : ∀ z ∈ Z, ∀ t ∈ Icc τ₀ τ₁, (t, timeDependentFlow v hv τ₀ t z) ∈ W) :
    ∃ (G : Set (ℝ × V)) (η : ℝ), IsOpen G ∧ G ⊆ W ∩ Ioo τ₀ τ₁ ×ˢ univ ∧ 0 < η ∧
      (∀ {K' : ℝ≥0} {w : ℝ → V → V} (hw : LipschitzWith K' (timeDependentSuspension w)),
        (∀ t z, ‖w t z - v t z‖ ≤ η) → ∀ z ∈ Z,
          (∀ t ∈ Icc τ₀ τ₁, (t, timeDependentFlow w hw τ₀ t z) ∈ W) ∧
          ∀ t ∈ Icc σ₀ σ₁, (t, timeDependentFlow w hw τ₀ t z) ∈ G) ∧
      ∀ ε > 0, ∃ s v₁ : ℝ → V → V, ContDiff ℝ ∞ (fun p : ℝ × V ↦ s p.1 p.2) ∧
        (∃ C : ℝ≥0, LipschitzWith C (timeDependentSuspension s)) ∧
        (∃ C : ℝ≥0, LipschitzWith C (timeDependentSuspension v₁)) ∧
        ContDiff ℝ n (fun p : ℝ × V ↦ v₁ p.1 p.2) ∧
        HasCompactSupport (fun p : ℝ × V ↦ v₁ p.1 p.2 - v p.1 p.2) ∧
        (tsupport fun p : ℝ × V ↦ v₁ p.1 p.2 - v p.1 p.2) ⊆ W ∩ Ioo τ₀ τ₁ ×ˢ univ ∧
        (∀ k ≤ m, ∀ p, ‖iteratedFDeriv ℝ k (fun p : ℝ × V ↦ v₁ p.1 p.2 - v p.1 p.2) p‖ ≤ ε) ∧
        ∀ p ∈ G, v₁ p.1 p.2 = s p.1 p.2 := by
  have := FiniteDimensional.completeSpace ℝ V
  have hσI : Icc σ₀ σ₁ ⊆ Icc τ₀ τ₁ := Icc_subset_Icc h₀.le h₁.le
  have hTW : timeDependentFlowBox hv τ₀ '' (Icc σ₀ σ₁ ×ˢ Z) ⊆ W ∩ Ioo τ₀ τ₁ ×ˢ univ := by
    rintro _ ⟨⟨t, z⟩, ⟨ht, hz⟩, rfl⟩
    rw [timeDependentFlowBox_apply]
    exact ⟨hZW z hz t (hσI ht), ⟨h₀.trans_le ht.1, ht.2.trans_lt h₁⟩, mem_univ _⟩
  obtain ⟨G, hG, hTG, hGW, H⟩ := exists_isOpen_forall_exists_smoothing hv hn hmn hvs
    ((isCompact_Icc.prod hZ).image (timeDependentFlowBox hv τ₀).continuous)
    (hW.inter (isOpen_Ioo.prod isOpen_univ)) hTW
  -- The orbits stay in the open set of points of `W` which are in `G` if their time is in the slab.
  obtain ⟨η, hη, hηG⟩ := exists_pos_forall_timeDependentFlow_mem hv
    (hW.inter ((isClosed_Icc.preimage continuous_fst).isOpen_compl.union hG)) hZ
    (a := τ₀) (b := τ₁) (W := W ∩ ((Prod.fst ⁻¹' Icc σ₀ σ₁)ᶜ ∪ G)) fun z hz t ht ↦
      ⟨hZW z hz t ht, or_iff_not_imp_left.2 fun h ↦ hTG ⟨(t, z), ⟨not_not.1 h, hz⟩, by simp⟩⟩
  exact ⟨G, η, hG, hGW, hη, fun hw hwv z hz ↦
    ⟨fun t ht ↦ (hηG hw (fun t _ ↦ hwv t) z hz t ht).1, fun t ht ↦
      (hηG hw (fun t _ ↦ hwv t) z hz t (hσI ht)).2.resolve_left (not_not.2 ht)⟩, H⟩

/-- **Evolution through a modified slab.** Let `v'` agree with `v₁` outside the open slab
`(σ₀, σ₁)`, and with `s'` at the points of a set `G`. If the orbit of `z` for `v'` lies in `G`
during `[σ₀, σ₁]`, then it is the concatenation of an orbit of `v₁`, one of `s'` and one of `v₁`. -/
private theorem timeDependentFlow_eq_comp_of_forall_mem {v₁ s' v' : ℝ → V → V} {K₁ K₂ K' : ℝ≥0}
    (hv₁ : LipschitzWith K₁ (timeDependentSuspension v₁))
    (hs' : LipschitzWith K₂ (timeDependentSuspension s'))
    (hv' : LipschitzWith K' (timeDependentSuspension v')) {σ₀ σ₁ : ℝ} (h₀ : τ₀ ≤ σ₀)
    (hσ : σ₀ ≤ σ₁) (h₁ : σ₁ ≤ τ₁) {G : Set (ℝ × V)} (hout : ∀ t ∉ Ioo σ₀ σ₁, v' t = v₁ t)
    (hG : ∀ p ∈ G, v' p.1 p.2 = s' p.1 p.2) {z : V}
    (hz : ∀ t ∈ Icc σ₀ σ₁, (t, timeDependentFlow v' hv' τ₀ t z) ∈ G) :
    timeDependentFlow v' hv' τ₀ τ₁ z = timeDependentFlow v₁ hv₁ σ₁ τ₁
      (timeDependentFlow s' hs' σ₀ σ₁ (timeDependentFlow v₁ hv₁ τ₀ σ₀ z)) := by
  have := FiniteDimensional.completeSpace ℝ V
  rw [← timeDependentFlow_trans v' hv' τ₀ σ₁ τ₁, ← timeDependentFlow_trans v' hv' τ₀ σ₀ σ₁,
    timeDependentFlow_eq_of_forall_mem_uIcc hv' hv₁ (s := σ₁) (t := τ₁) fun t ht ↦ ?_,
    timeDependentFlow_eq_of_forall_mem_uIcc hv' hs' (s := σ₀) (t := σ₁) fun t ht ↦ ?_,
    timeDependentFlow_eq_of_forall_mem_uIcc hv' hv₁ (s := τ₀) (t := σ₀) fun t ht ↦ ?_]
  · rw [uIcc_of_le h₀] at ht
    rw [hout t fun h ↦ h.1.not_ge ht.2]
  · rw [timeDependentFlow_trans]
    exact hG _ (hz t (uIcc_of_le hσ ▸ ht))
  · rw [uIcc_of_le h₁] at ht
    rw [hout t fun h ↦ h.2.not_ge ht.1]

/-- **Transversality through a modified slab.** In the situation of
`timeDependentFlow_eq_comp_of_forall_mem`, for the orbit of a point `a x` with
`φ'(τ₀, τ₁) (a x) = b y`, transversality of the traces of `a` and `b`, carried by the flow of `v₁`
to the times `σ₀` and `σ₁`, for the flow of `s'` implies that of `a` and `b` for the flow of `v'`.
-/
private theorem range_fderiv_timeDependentFlow_comp_sup_eq_top_of_forall_mem
    {v₁ s' v' : ℝ → V → V} {K₁ K₂ K' : ℝ≥0}
    (hv₁ : LipschitzWith K₁ (timeDependentSuspension v₁))
    (hs' : LipschitzWith K₂ (timeDependentSuspension s'))
    (hv' : LipschitzWith K' (timeDependentSuspension v'))
    (hv₁s : ContDiff ℝ 1 fun p : ℝ × V ↦ v₁ p.1 p.2)
    (hs's : ContDiff ℝ 1 fun p : ℝ × V ↦ s' p.1 p.2) {σ₀ σ₁ : ℝ} (h₀ : τ₀ ≤ σ₀)
    (hσ : σ₀ ≤ σ₁) (h₁ : σ₁ ≤ τ₁) {G : Set (ℝ × V)} (hGo : IsOpen G)
    (hout : ∀ t ∉ Ioo σ₀ σ₁, v' t = v₁ t) (hG : ∀ p ∈ G, v' p.1 p.2 = s' p.1 p.2) {x : A} {y : B}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b y)
    (hx : ∀ t ∈ Icc σ₀ σ₁, (t, timeDependentFlow v' hv' τ₀ t (a x)) ∈ G)
    (hxy : timeDependentFlow v' hv' τ₀ τ₁ (a x) = b y)
    (h : timeDependentFlow s' hs' σ₀ σ₁ (timeDependentFlow v₁ hv₁ τ₀ σ₀ (a x)) =
        timeDependentFlow v₁ hv₁ τ₁ σ₁ (b y) →
      (fderiv ℝ (timeDependentFlow s' hs' σ₀ σ₁ ∘ (timeDependentFlow v₁ hv₁ τ₀ σ₀ ∘ a)) x).range ⊔
        (fderiv ℝ (timeDependentFlow v₁ hv₁ τ₁ σ₁ ∘ b) y).range = ⊤) :
    (fderiv ℝ (timeDependentFlow v' hv' τ₀ τ₁ ∘ a) x).range ⊔ (fderiv ℝ b y).range = ⊤ := by
  have := FiniteDimensional.completeSpace ℝ V
  -- The orbits of the points near `a x` lie in `G` during the smaller slab as well.
  have hev : ∀ᶠ z in 𝓝 (a x), timeDependentFlow v' hv' τ₀ τ₁ z = timeDependentFlow v₁ hv₁ σ₁ τ₁
      (timeDependentFlow s' hs' σ₀ σ₁ (timeDependentFlow v₁ hv₁ τ₀ σ₀ z)) :=
    Filter.mem_of_superset
      ((isOpen_setOf_forall_timeDependentFlow_mem hv' hGo isCompact_Icc τ₀).mem_nhds hx)
      fun z hz ↦ timeDependentFlow_eq_comp_of_forall_mem hv₁ hs' hv' h₀ hσ h₁ hout hG hz
  have hxy' : timeDependentFlow s' hs' σ₀ σ₁ (timeDependentFlow v₁ hv₁ τ₀ σ₀ (a x)) =
      timeDependentFlow v₁ hv₁ τ₁ σ₁ (b y) := by
    rw [← hxy, hev.self_of_nhds, timeDependentFlow_trans, timeDependentFlow_self]
  have hcomp : timeDependentFlow v' hv' τ₀ τ₁ ∘ a =ᶠ[𝓝 x] timeDependentFlow v₁ hv₁ σ₁ τ₁ ∘
      (timeDependentFlow s' hs' σ₀ σ₁ ∘ (timeDependentFlow v₁ hv₁ τ₀ σ₀ ∘ a)) :=
    ha.continuousAt.eventually hev
  rw [hcomp.fderiv_eq]
  exact range_fderiv_timeDependentFlow_comp_sup_eq_top hv₁ hv₁s σ₁ τ₁
    ((differentiable_timeDependentFlow hs' hs's _ _ _).comp x
      ((differentiable_timeDependentFlow hv₁ hv₁s _ _ _).comp x ha)) hb hxy' (h hxy')

/-- **Steering inside a smoothed tube.** Suppose that `v₁` agrees with a smooth field `s` on an open
set `G`, which contains the orbits for `v₁` of the points `a x` during the smaller slab `[σ₀, σ₁]`.
There is a small `C^n` correction `d`, with compact support in `G`, such that the transit map of
`v' = v₁ + d` from `τ₀` to `τ₁` makes `a` transverse to `b` at every `x ∈ Kc` for which the orbit of
`a x` for `v'` lies in `G` during the smaller slab. -/
private theorem exists_steering_of_eqOn_smooth {s v₁ : ℝ → V → V} {Ks K₁ : ℝ≥0}
    (hsL : LipschitzWith Ks (timeDependentSuspension s))
    (hv₁ : LipschitzWith K₁ (timeDependentSuspension v₁)) (hn : 1 ≤ n) (hmn : m ≤ n)
    (hs : ContDiff ℝ ∞ fun p : ℝ × V ↦ s p.1 p.2)
    (hv₁n : ContDiff ℝ n fun p : ℝ × V ↦ v₁ p.1 p.2) {σ₀ σ₁ : ℝ} (h₀ : τ₀ ≤ σ₀) (hσ : σ₀ < σ₁)
    (h₁ : σ₁ ≤ τ₁) {G : Set (ℝ × V)} (hG : IsOpen G) (hv₁s : ∀ p ∈ G, v₁ p.1 p.2 = s p.1 p.2)
    (hK : IsCompact Kc) (hL : IsCompact L) (hU : IsOpen U) (hKU : Kc ⊆ U) (hU' : IsOpen U')
    (hLU' : L ⊆ U') (ha : ContDiffOn ℝ n a U) (hb : ContDiffOn ℝ n b U')
    (hai : ∀ x ∈ Kc, Injective (fderiv ℝ a x)) (hbi : ∀ y ∈ L, Injective (fderiv ℝ b y))
    (haG : ∀ x ∈ Kc, ∀ t ∈ Icc σ₀ σ₁, (t, timeDependentFlow v₁ hv₁ τ₀ t (a x)) ∈ G)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℝ × V → V, ContDiff ℝ n d ∧ HasCompactSupport d ∧ tsupport d ⊆ G ∧
      (∀ k ≤ m, ∀ p, ‖iteratedFDeriv ℝ k d p‖ ≤ ε) ∧
      ∀ {v' : ℝ → V → V} {K' : ℝ≥0} (hv' : LipschitzWith K' (timeDependentSuspension v')),
        (∀ t z, v' t z = v₁ t z + d (t, z)) →
        ∀ x ∈ Kc, (∀ t ∈ Icc σ₀ σ₁, (t, timeDependentFlow v' hv' τ₀ t (a x)) ∈ G) →
        ∀ y ∈ L, timeDependentFlow v' hv' τ₀ τ₁ (a x) = b y →
          (fderiv ℝ (timeDependentFlow v' hv' τ₀ τ₁ ∘ a) x).range ⊔ (fderiv ℝ b y).range = ⊤ := by
  have := FiniteDimensional.completeSpace ℝ V
  have hn1 : (1 : ℕ∞ω) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℕ∞ω) ≠ 0 := (zero_lt_one.trans_le hn1).ne'
  have hv₁1 : ContDiff ℝ 1 fun p : ℝ × V ↦ v₁ p.1 p.2 := hv₁n.of_le hn1
  have hbd (y : B) (hy : y ∈ L) : DifferentiableAt ℝ b y :=
    (hb.contDiffAt (hU'.mem_nhds (hLU' hy))).differentiableAt hn0
  have had (x : A) (hx : x ∈ Kc) : DifferentiableAt ℝ a x :=
    (ha.contDiffAt (hU.mem_nhds (hKU hx))).differentiableAt hn0
  -- Steer the smooth field `s` between the traces carried to the times `σ₀` and `σ₁`.
  obtain ⟨s', hs'n, hs'o, hs'c, hs'G, hs'ε, hs'⟩ := exists_steering_of_contDiff_succ hsL hn hmn
    (hs.of_le (by exact_mod_cast le_top)) hσ hK hL hU hKU hU' hLU'
    ((contDiff_timeDependentFlow_apply hv₁ (r := n) hv₁n τ₀ σ₀).comp_contDiffOn ha)
    ((contDiff_timeDependentFlow_apply hv₁ (r := n) hv₁n τ₁ σ₁).comp_contDiffOn hb)
    (fun x hx ↦ injective_fderiv_timeDependentFlow_comp hv₁ hv₁1 _ _ (had x hx) (hai x hx))
    (fun y hy ↦ injective_fderiv_timeDependentFlow_comp hv₁ hv₁1 _ _ (hbd y hy) (hbi y hy)) hG
    (fun x hx t ht ↦ by
      -- In `G` the fields `s` and `v₁` agree, so the orbits for `v₁` are orbits for `s`.
      rw [comp_apply, ← timeDependentFlow_eq_of_forall_mem_uIcc hv₁ hsL fun r hr ↦ ?_,
        timeDependentFlow_trans]
      · exact haG x hx t ht
      · rw [timeDependentFlow_trans]
        exact hv₁s _ (haG x hx r (Icc_subset_Icc_right ht.2 (uIcc_of_le ht.1 ▸ hr)))) hε
  have hdn := hs'n.sub (hs.of_le (by exact_mod_cast le_top) : ContDiff ℝ n _)
  obtain ⟨K₂, hs'L⟩ := exists_lipschitzWith_timeDependentSuspension_of_hasCompactSupport_sub hsL
    (hdn.of_le hn1) hs'c
  exact ⟨_, hdn, hs'c, hs'G.trans inter_subset_left, hs'ε, fun hv' hv'e x hx hxG y hy hxy ↦
    range_fderiv_timeDependentFlow_comp_sup_eq_top_of_forall_mem hv₁ hs'L hv' hv₁1
      (hs'n.of_le hn1) h₀ hσ.le h₁ hG (fun t ht ↦ funext fun z ↦ by simp [hv'e, hs'o t ht])
      (fun p hp ↦ by simp [hv'e, hv₁s p hp]) (had x hx) (hbd y hy) hxG hxy (hs' hs'L x hx y hy)⟩

/-- **Steering the traces of two immersions transverse in a slab.** Let `v` be a jointly `C^n`
time-dependent field on `V`, `1 ≤ n ≤ ∞`, with globally Lipschitz suspension and flow `φ`, and let
`τ₀ < τ₁`. Let `a : A → V` and `b : B → V` be `C^n` on open sets containing the compact sets `Kc`
and `L`, with injective derivatives at the points of `Kc` and `L`, and let `W` be an open subset of
`ℝ × V` containing the orbits `(t, φ(τ₀, t) (a x))`, for `x ∈ Kc` and `t ∈ [τ₀, τ₁]`. For every
finite `m ≤ n` and every `ε > 0` there is a jointly `C^n` field `v'` with globally Lipschitz
suspension and flow `φ'` such that

* `v' - v` has compact support, contained in `W` and in the open slab `(τ₀, τ₁) × V`;
* the derivatives of orders `0` to `m` of `v' - v`, jointly in the time and the point, are bounded
  by `ε`;
* the orbits `(t, φ'(τ₀, t) (a x))`, for `x ∈ Kc` and `t ∈ [τ₀, τ₁]`, are still contained in `W`;
* `φ'(τ₀, τ₁) ∘ a` is transverse to `b`: if `φ'(τ₀, τ₁) (a x) = b y` with `x ∈ Kc` and `y ∈ L`, the
  ranges of the derivatives of `φ'(τ₀, τ₁) ∘ a` at `x` and of `b` at `y` span `V`. -/
theorem exists_timeDependentFlow_range_fderiv_comp_sup_range_fderiv_eq_top
    (hv : LipschitzWith K (timeDependentSuspension v))
    (hn : 1 ≤ n) (hmn : m ≤ n) (hvs : ContDiff ℝ n fun p : ℝ × V ↦ v p.1 p.2) (hτ : τ₀ < τ₁)
    (hK : IsCompact Kc) (hL : IsCompact L) (hU : IsOpen U) (hKU : Kc ⊆ U) (hU' : IsOpen U')
    (hLU' : L ⊆ U') (ha : ContDiffOn ℝ n a U) (hb : ContDiffOn ℝ n b U')
    (hai : ∀ x ∈ Kc, Injective (fderiv ℝ a x)) (hbi : ∀ y ∈ L, Injective (fderiv ℝ b y))
    (hW : IsOpen W) (haW : ∀ x ∈ Kc, ∀ t ∈ Icc τ₀ τ₁, (t, timeDependentFlow v hv τ₀ t (a x)) ∈ W)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (v' : ℝ → V → V) (K' : ℝ≥0) (hv' : LipschitzWith K' (timeDependentSuspension v')),
      ContDiff ℝ n (fun p : ℝ × V ↦ v' p.1 p.2) ∧
      HasCompactSupport (fun p : ℝ × V ↦ v' p.1 p.2 - v p.1 p.2) ∧
      (tsupport fun p : ℝ × V ↦ v' p.1 p.2 - v p.1 p.2) ⊆ W ∩ Ioo τ₀ τ₁ ×ˢ univ ∧
      (∀ k ≤ m, ∀ p, ‖iteratedFDeriv ℝ k (fun p : ℝ × V ↦ v' p.1 p.2 - v p.1 p.2) p‖ ≤ ε) ∧
      (∀ x ∈ Kc, ∀ t ∈ Icc τ₀ τ₁, (t, timeDependentFlow v' hv' τ₀ t (a x)) ∈ W) ∧
      ∀ x ∈ Kc, ∀ y ∈ L, timeDependentFlow v' hv' τ₀ τ₁ (a x) = b y →
        (fderiv ℝ (timeDependentFlow v' hv' τ₀ τ₁ ∘ a) x).range ⊔ (fderiv ℝ b y).range = ⊤ := by
  have := FiniteDimensional.completeSpace ℝ V
  have hn1 : (1 : ℕ∞ω) ≤ n := by exact_mod_cast hn
  obtain ⟨σ₀, h₀, hσ₀⟩ := exists_between hτ
  obtain ⟨σ₁, hσ, h₁⟩ := exists_between hσ₀
  -- Smooth the field near the orbits during the smaller slab `[σ₀, σ₁]`.
  obtain ⟨G, η, hG, hGW, hη, hηG, H⟩ := exists_isOpen_forall_smoothing_forall_mem hv hn hmn hvs h₀
    h₁ (hK.image_of_continuousOn (ha.continuousOn.mono hKU)) hW (forall_mem_image.2 haW)
  obtain ⟨s, v₁, hs, ⟨Ks, hsL⟩, ⟨K₁, hv₁⟩, hv₁n, hv₁c, hv₁W, hv₁ε, hv₁s⟩ :=
    H _ (half_pos (lt_min hη hε))
  have hη0 {w : ℝ → V → V} {δ : ℝ} (hδ : δ ≤ η) (hwε : ∀ k ≤ m, ∀ p,
      ‖iteratedFDeriv ℝ k (fun p : ℝ × V ↦ w p.1 p.2 - v p.1 p.2) p‖ ≤ δ) (t : ℝ) (z : V) :
      ‖w t z - v t z‖ ≤ η := by
    simpa using (hwε 0 (Nat.zero_le m) (t, z)).trans hδ
  have hmin : min η ε / 2 ≤ η := by linarith [min_le_left η ε]
  obtain ⟨d, hd, hdc, hdG, hdε, hd'⟩ := exists_steering_of_eqOn_smooth hsL hv₁ hn hmn hs hv₁n h₀.le
    hσ h₁.le hG hv₁s hK hL hU hKU hU' hLU' ha hb hai hbi
    (fun x hx ↦ (hηG hv₁ (hη0 hmin hv₁ε) _ (mem_image_of_mem a hx)).2) (half_pos (lt_min hη hε))
  -- The field `v'` is `v₁`, corrected by the steering in the smooth region.
  set v' : ℝ → V → V := fun t z ↦ v₁ t z + d (t, z)
  have hv'eq : (fun p : ℝ × V ↦ v' p.1 p.2 - v p.1 p.2) =
      (fun p : ℝ × V ↦ v₁ p.1 p.2 - v p.1 p.2) + d :=
    funext fun p ↦ by simp [v', add_sub_right_comm]
  have hd₁ := hv₁n.sub hvs
  have hv'c : HasCompactSupport fun p : ℝ × V ↦ v' p.1 p.2 - v p.1 p.2 := hv'eq ▸ hv₁c.add hdc
  have hv'ε (k : ℕ) (hk : k ≤ m) (p : ℝ × V) :
      ‖iteratedFDeriv ℝ k (fun p : ℝ × V ↦ v' p.1 p.2 - v p.1 p.2) p‖ ≤ min η ε := by
    have hk' : (k : ℕ∞ω) ≤ n := by exact_mod_cast (Nat.cast_le.2 hk).trans hmn
    rw [hv'eq, iteratedFDeriv_add_apply (hd₁.contDiffAt.of_le hk') (hd.contDiffAt.of_le hk')]
    exact (norm_add_le_of_le (hv₁ε k hk p) (hdε k hk p)).trans_eq (add_halves _)
  obtain ⟨K', hv'⟩ := exists_lipschitzWith_timeDependentSuspension_of_hasCompactSupport_sub hv
    (w := v') (hv'eq ▸ (hd₁.add hd).of_le hn1) hv'c
  have horb (x : A) (hx : x ∈ Kc) :=
    hηG hv' (hη0 (min_le_left _ _) hv'ε) _ (mem_image_of_mem a hx)
  refine ⟨v', K', hv', hv₁n.add hd, hv'c, ?_, fun k hk p ↦ (hv'ε k hk p).trans (min_le_right _ _),
    fun x hx ↦ (horb x hx).1, fun x hx ↦ hd' hv' (fun _ _ ↦ rfl) x hx (horb x hx).2⟩
  rw [hv'eq]
  exact (tsupport_add _ _).trans (union_subset hv₁W (hdG.trans hGW))

end TauCeti
