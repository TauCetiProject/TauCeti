/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiff.Holder
public import TauCeti.Geometry.Manifold.Instances.AddCircle
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Holder.Jet.Bounds
import TauCeti.Topology.MetricSpace.Holder

/-!
# Hölder continuous functions on the circle

The inverse of every extended chart of `AddCircle p` is the quotient map `ℝ → AddCircle p` on its
target (`AddCircle.extChartAt_symm_apply`). Hence a function `g` on the circle whose lift
`g ∘ (↑)` is `C^k` on `ℝ` with `α`-Hölder `k`th derivative is `C^{k,α}`
(`AddCircle.contMDiffHolder_of_contDiff_comp_coe`). In particular, a continuous `g` whose lift is
`α`-Hölder is `C^{0,α}` (`AddCircle.contMDiffHolder_of_holderWith_comp_coe`).

A function on the line supported in `(-p/4, p/4)` gives a function on the circle by
`AddCircle.liftIco`, equal near `0` to the given one and zero near the antipode. If the given
function is `C^k` with `α`-Hölder `k`th derivative, so is the function on the circle
(`AddCircle.contMDiffHolder_liftIco`): its lift to `ℝ` agrees near each point with a translate of
the given function (`AddCircle.contMDiffHolder_of_eqOn_Ico`). This makes local singularities such
as `x ↦ x |x|` near `0` into functions on the circle.
-/

public section

open Set TauCeti
open scoped Manifold NNReal Topology

namespace AddCircle

variable {p : ℝ} [Fact (0 < p)] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A function on `AddCircle p` whose lift to `ℝ` is `C^k` with `α`-Hölder `k`th derivative is
`C^{k,α}`. -/
theorem contMDiffHolder_of_contDiff_comp_coe {g : AddCircle p → F} {k : ℕ} {C α : ℝ≥0}
    (hg : ContDiff ℝ k (g ∘ ((↑) : ℝ → AddCircle p)))
    (hD : HolderWith C α (iteratedFDeriv ℝ k (g ∘ ((↑) : ℝ → AddCircle p)))) :
    ContMDiffHolder 𝓘(ℝ) 𝓘(ℝ, F) k α g := by
  have hgc : Continuous g :=
    (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples p)).continuous_iff.2 hg.continuous
  refine contMDiffHolder_iff.2 fun x ↦ contMDiffHolderAt_iff.2 ?_
  set T := (extChartAt 𝓘(ℝ) x).target
  have hT : IsOpen T := isOpen_extChartAt_target x
  obtain ⟨r, hr, hrT⟩ := Metric.isOpen_iff.1 hT _ (mem_extChartAt_target x)
  set s := range 𝓘(ℝ) ∩ Metric.ball (extChartAt 𝓘(ℝ) x x) r
  have hs : s = Metric.ball (extChartAt 𝓘(ℝ) x x) r := by
    simp [s]
  have hrep : EqOn (writtenInExtChartAt 𝓘(ℝ) 𝓘(ℝ, F) x g) (g ∘ ((↑) : ℝ → AddCircle p)) s :=
    fun y hy ↦ by
      simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, Function.comp_apply,
        PartialEquiv.refl_coe, id_eq, extChartAt_symm_apply x (hrT hy.2)]
  have hsopen : IsOpen s := hs ▸ Metric.isOpen_ball
  refine ⟨hgc.continuousAt, r, hr, C, fun y hy ↦ ⟨hrT hy.2, by simp⟩,
    (hg.contDiffOn.congr hrep), ?_⟩
  refine HolderOnWith.of_dist_le fun y hy w hw ↦ ?_
  rw [iteratedFDerivWithin_congr hrep hy, iteratedFDerivWithin_congr hrep hw,
    iteratedFDerivWithin_of_isOpen _ hsopen hy, iteratedFDerivWithin_of_isOpen _ hsopen hw]
  exact hD.dist_le y w

/-- A continuous function on `AddCircle p` whose lift to `ℝ` is `α`-Hölder is `C^{0,α}`. The
continuity hypothesis is needed for `α = 0`, where the Hölder condition only bounds the
oscillation of the lift. -/
theorem contMDiffHolder_of_holderWith_comp_coe {g : AddCircle p → F} {C α : ℝ≥0}
    (hgc : Continuous g) (hg : HolderWith C α (g ∘ ((↑) : ℝ → AddCircle p))) :
    ContMDiffHolder 𝓘(ℝ) 𝓘(ℝ, F) 0 α g := by
  simpa using contMDiffHolder_of_contDiff_comp_coe (k := 0)
    (contDiff_zero.2 (hgc.comp (AddCircle.continuous_mk' p)))
    (holderOnWith_univ.1 (holderOnWith_iteratedFDeriv_zero_iff.2 (hg.holderOnWith univ)))

/-- Every real number lies in `[-p/2, p/2)` after a translation by a multiple `n p` of `p`, and
then in the ball of radius `3p/4` about `n p`. -/
theorem exists_sub_mul_mem_Ico (x : ℝ) : ∃ n : ℤ,
    x - n * p ∈ Ico (-(p / 2)) (p / 2) ∧ x ∈ Metric.ball (n * p : ℝ) (3 * p / 4) := by
  have hp : 0 < p := Fact.out
  have h := toIcoMod_mem_Ico hp (-(p / 2)) x
  rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul, show -(p / 2) + p = p / 2 by ring] at h
  refine ⟨toIcoDiv hp (-(p / 2)) x, h, ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [h.1, h.2]

variable {g : AddCircle p → F} {h : ℝ → F}

omit [NormedSpace ℝ F] in
/-- If the lift of `g` agrees on `[-p/2, p/2)` with a function `h` supported in `(-p/4, p/4)`,
then on the ball of radius `3p/4` about `n p` the lift is the translate `y ↦ h (y - n p)`. -/
theorem eqOn_ball_of_eqOn_Ico (hs : Function.support h ⊆ Ioo (-(p / 4)) (p / 4))
    (hg : EqOn (g ∘ ((↑) : ℝ → AddCircle p)) h (Ico (-(p / 2)) (p / 2))) (n : ℤ) :
    EqOn (g ∘ ((↑) : ℝ → AddCircle p)) (fun y ↦ h (y - n * p))
      (Metric.ball (n * p : ℝ) (3 * p / 4)) := by
  have hp : 0 < p := Fact.out
  have hzero : ∀ t, p / 4 ≤ |t| → h t = 0 := fun t ht ↦ by
    by_contra hne
    have h' := hs hne
    rw [mem_Ioo] at h'
    exact absurd ht (not_le.2 (abs_lt.2 h'))
  intro y hy
  rw [Metric.mem_ball, Real.dist_eq] at hy
  obtain ⟨m, hm, -⟩ := exists_sub_mul_mem_Ico (p := p) y
  have hGy : (g ∘ ((↑) : ℝ → AddCircle p)) y = h (y - m * p) := by
    rw [← hg hm]
    simp only [Function.comp_apply, AddCircle.coe_sub]
    rw [show ((m * p : ℝ) : AddCircle p) = 0 by
      rw [AddCircle.coe_eq_zero_iff]; exact ⟨m, by rw [zsmul_eq_mul]⟩, sub_zero]
  simp only [hGy]
  rcases eq_or_ne m n with rfl | hmn
  · rfl
  have h1 : (1 : ℝ) ≤ |(n - m : ℝ)| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hmn.symm)
  have hsum : p ≤ |y - m * p| + |y - n * p| := by
    calc p ≤ |(n - m : ℝ)| * p := le_mul_of_one_le_left hp.le h1
      _ = |(y - m * p) - (y - n * p)| := by
        rw [← abs_of_pos hp, ← abs_mul, abs_of_pos hp]; congr 1; ring
      _ ≤ _ := abs_sub _ _
  have hm' : |y - m * p| ≤ p / 2 := abs_le.2 ⟨hm.1, hm.2.le⟩
  rw [hzero _ (by linarith), hzero _ (by linarith)]

/-- Under the hypotheses of `AddCircle.eqOn_ball_of_eqOn_Ico`, on the ball of radius `3p/4` about
`n p` the derivatives of the lift of `g` are those of `h` translated by `n p`. -/
theorem iteratedFDeriv_comp_coe_of_eqOn_Ico (hs : Function.support h ⊆ Ioo (-(p / 4)) (p / 4))
    (hg : EqOn (g ∘ ((↑) : ℝ → AddCircle p)) h (Ico (-(p / 2)) (p / 2))) (k : ℕ) (n : ℤ) {z : ℝ}
    (hz : z ∈ Metric.ball (n * p : ℝ) (3 * p / 4)) :
    iteratedFDeriv ℝ k (g ∘ ((↑) : ℝ → AddCircle p)) z = iteratedFDeriv ℝ k h (z - n * p) := by
  have hev : g ∘ ((↑) : ℝ → AddCircle p) =ᶠ[𝓝 z] fun y ↦ h (y - n * p) :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) (eqOn_ball_of_eqOn_Ico hs hg n)
  rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds, iteratedFDeriv_comp_sub]

/-- A function on `AddCircle p` whose lift agrees on `[-p/2, p/2)` with a `C^k` function `h`
supported in `(-p/4, p/4)` whose `k`th derivative is `α`-Hölder is `C^{k,α}`. Near each point the
lift is a translate of `h` by a multiple of `p` (`AddCircle.eqOn_ball_of_eqOn_Ico`), so its `k`th
derivative is `α`-Hölder at distances less than `p/4`, and it is bounded. -/
theorem contMDiffHolder_of_eqOn_Ico {k : ℕ} {C α : ℝ≥0}
    (hh : ContDiff ℝ k h) (hD : HolderWith C α (iteratedFDeriv ℝ k h))
    (hs : Function.support h ⊆ Ioo (-(p / 4)) (p / 4))
    (hg : EqOn (g ∘ ((↑) : ℝ → AddCircle p)) h (Ico (-(p / 2)) (p / 2))) :
    ContMDiffHolder 𝓘(ℝ) 𝓘(ℝ, F) k α g := by
  have hp : 0 < p := Fact.out
  set G := g ∘ ((↑) : ℝ → AddCircle p)
  have hG : ContDiff ℝ k G := contDiff_iff_contDiffAt.2 fun x ↦ by
    obtain ⟨n, -, hx⟩ := exists_sub_mul_mem_Ico (p := p) x
    exact ((hh.comp (contDiff_id.sub contDiff_const)).contDiffAt).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hx) (eqOn_ball_of_eqOn_Ico hs hg n))
  have hcs : HasCompactSupport h :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport h)
      (closure_minimal (hs.trans Ioo_subset_Icc_self) isClosed_Icc)
  obtain ⟨B, -, hB⟩ := hcs.exists_bound_iteratedFDeriv_of_contDiff hh
  have hGB : ∀ x, ‖iteratedFDeriv ℝ k G x‖ ≤ B := fun x ↦ by
    obtain ⟨n, -, hx⟩ := exists_sub_mul_mem_Ico (p := p) x
    rw [iteratedFDeriv_comp_coe_of_eqOn_Ico hs hg k n hx]
    exact hB k le_rfl _
  set δ : ℝ≥0 := (p / 4).toNNReal
  have hδ : (δ : ℝ) = p / 4 := Real.coe_toNNReal _ (by positivity)
  have hH : HolderOnWith (C + (2 * B).toNNReal * δ ^ (-(α : ℝ))) α
      (iteratedFDeriv ℝ k G) univ := by
    refine HolderOnWith.of_dist_lt_of_dist_le (by rw [← NNReal.coe_pos, hδ]; positivity)
      (fun x _ y _ hxy ↦ ?_) (fun x _ y _ ↦ ?_)
    · obtain ⟨n, hn, hx⟩ := exists_sub_mul_mem_Ico (p := p) x
      have hy : y ∈ Metric.ball (n * p : ℝ) (3 * p / 4) := by
        rw [hδ, Real.dist_eq, abs_lt] at hxy
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hn.1, hn.2]
      rw [iteratedFDeriv_comp_coe_of_eqOn_Ico hs hg k n hx,
        iteratedFDeriv_comp_coe_of_eqOn_Ico hs hg k n hy]
      refine (hD.dist_le _ _).trans_eq ?_
      rw [Real.dist_eq, Real.dist_eq]
      congr 3
      ring
    · refine (dist_le_norm_add_norm _ _).trans ?_
      rw [Real.coe_toNNReal _ (by linarith [(norm_nonneg _).trans (hGB x)])]
      linarith [hGB x, hGB y]
  exact contMDiffHolder_of_contDiff_comp_coe hG (holderOnWith_univ.1 hH)

/-- The function on `AddCircle p` given on `[-p/2, p/2)` by a `C^k` function `h` supported in
`(-p/4, p/4)` whose `k`th derivative is `α`-Hölder is `C^{k,α}`. -/
theorem contMDiffHolder_liftIco {k : ℕ} {C α : ℝ≥0} (hh : ContDiff ℝ k h)
    (hD : HolderWith C α (iteratedFDeriv ℝ k h))
    (hs : Function.support h ⊆ Ioo (-(p / 4)) (p / 4)) :
    ContMDiffHolder 𝓘(ℝ) 𝓘(ℝ, F) k α (liftIco p (-(p / 2)) h) :=
  contMDiffHolder_of_eqOn_Ico hh hD hs fun x hx ↦
    liftIco_coe_apply (by rwa [show -(p / 2) + p = p / 2 by ring])

end AddCircle
