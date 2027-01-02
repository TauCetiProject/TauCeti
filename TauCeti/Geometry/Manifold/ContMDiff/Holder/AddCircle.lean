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

A function on the line whose closed support lies in `(-p/2, p/2)` gives a function on the circle
by `AddCircle.liftIco`, equal near `0` to the given one and zero near the antipode. If the given
function is `C^k` with `α`-Hölder `k`th derivative, so is the function on the circle
(`AddCircle.contMDiffHolder_liftIco`, and `AddCircle.contMDiffHolder_of_eqOn_Ico` for any
function on the circle with this lift on `[-p/2, p/2)`). The support vanishes at distance at least
`p/2 - δ` from `0` for some `δ > 0`, so near each point the lift to `ℝ` agrees, on a ball of radius
`p/2 + δ` about a multiple `n p` of the period, with the translate `y ↦ h (y - n p)`. Hence its
`k`th derivative is `α`-Hölder at distances less than `δ`, and it is bounded. This makes local
singularities such as `x ↦ x |x|` near `0` into functions on the circle.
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

/-- Every real number lies in `[-p/2, p/2)` after a translation by a multiple `n p` of `p`. -/
private theorem exists_sub_mul_mem_Ico (x : ℝ) : ∃ n : ℤ, x - n * p ∈ Ico (-(p / 2)) (p / 2) := by
  have hp : 0 < p := Fact.out
  have h := toIcoMod_mem_Ico hp (-(p / 2)) x
  rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul, show -(p / 2) + p = p / 2 by ring] at h
  exact ⟨toIcoDiv hp (-(p / 2)) x, h⟩

variable {g : AddCircle p → F} {h : ℝ → F}

omit [NormedSpace ℝ F] in
/-- If the lift of `g` agrees on `[-p/2, p/2)` with a function `h` vanishing at distance at least
`p/2 - δ` from `0`, then on the ball of radius `p/2 + δ` about `n p` the lift is the translate
`y ↦ h (y - n p)`. -/
private theorem eqOn_ball_of_eqOn_Ico {δ : ℝ} (hδ : 0 < δ) (hs : ∀ t, p / 2 - δ ≤ |t| → h t = 0)
    (hg : EqOn (g ∘ ((↑) : ℝ → AddCircle p)) h (Ico (-(p / 2)) (p / 2))) (n : ℤ) :
    EqOn (g ∘ ((↑) : ℝ → AddCircle p)) (fun y ↦ h (y - n * p))
      (Metric.ball (n * p : ℝ) (p / 2 + δ)) := by
  have hp : 0 < p := Fact.out
  intro y hy
  rw [Metric.mem_ball, Real.dist_eq] at hy
  obtain ⟨m, hm⟩ := exists_sub_mul_mem_Ico (p := p) y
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
      _ = |(n - m : ℝ) * p| := by rw [abs_mul, abs_of_pos hp]
      _ = |(y - m * p) - (y - n * p)| := by congr 1; ring
      _ ≤ _ := abs_sub _ _
  have hm' : |y - m * p| ≤ p / 2 := abs_le.2 ⟨hm.1, hm.2.le⟩
  rw [hs _ (by linarith), hs _ (by linarith)]

/-- Under the hypotheses of `AddCircle.eqOn_ball_of_eqOn_Ico`, on the ball of radius `p/2 + δ`
about `n p` the derivatives of the lift of `g` are those of `h` translated by `n p`. -/
private theorem iteratedFDeriv_comp_coe_of_eqOn_Ico {δ : ℝ} (hδ : 0 < δ)
    (hs : ∀ t, p / 2 - δ ≤ |t| → h t = 0)
    (hg : EqOn (g ∘ ((↑) : ℝ → AddCircle p)) h (Ico (-(p / 2)) (p / 2))) (k : ℕ) (n : ℤ) {z : ℝ}
    (hz : z ∈ Metric.ball (n * p : ℝ) (p / 2 + δ)) :
    iteratedFDeriv ℝ k (g ∘ ((↑) : ℝ → AddCircle p)) z = iteratedFDeriv ℝ k h (z - n * p) := by
  have hev : g ∘ ((↑) : ℝ → AddCircle p) =ᶠ[𝓝 z] fun y ↦ h (y - n * p) :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) (eqOn_ball_of_eqOn_Ico hδ hs hg n)
  rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds, iteratedFDeriv_comp_sub]

omit [Fact (0 < p)] [NormedSpace ℝ F] in
/-- A function on the line whose closed support lies in `(-p/2, p/2)` vanishes at distance at least
`p/2 - δ` from `0`, for some `δ > 0`. -/
private theorem exists_pos_forall_abs_le_eq_zero (hs : tsupport h ⊆ Ioo (-(p / 2)) (p / 2)) :
    ∃ δ > 0, ∀ t, p / 2 - δ ≤ |t| → h t = 0 := by
  have hK : IsCompact (tsupport h) :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport h) (hs.trans Ioo_subset_Icc_self)
  obtain ⟨δ, hδ, hδs⟩ := hK.exists_cthickening_subset_open isOpen_Ioo hs
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  by_contra hne
  have htK : t ∈ tsupport h := subset_tsupport h hne
  have h1 := hδs (Metric.mem_cthickening_of_dist_le (t + δ) t δ _ htK (by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ]))
  have h2 := hδs (Metric.mem_cthickening_of_dist_le (t - δ) t δ _ htK (by
    rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ]))
  rw [mem_Ioo] at h1 h2
  rcases abs_cases t with ⟨h3, -⟩ | ⟨h3, -⟩ <;> linarith [h1.2, h2.1]

/-- A function on `AddCircle p` whose lift agrees on `[-p/2, p/2)` with a `C^k` function `h`
whose closed support lies in `(-p/2, p/2)` and whose `k`th derivative is `α`-Hölder is
`C^{k,α}`. -/
theorem contMDiffHolder_of_eqOn_Ico {k : ℕ} {C α : ℝ≥0}
    (hh : ContDiff ℝ k h) (hD : HolderWith C α (iteratedFDeriv ℝ k h))
    (hs : tsupport h ⊆ Ioo (-(p / 2)) (p / 2))
    (hg : EqOn (g ∘ ((↑) : ℝ → AddCircle p)) h (Ico (-(p / 2)) (p / 2))) :
    ContMDiffHolder 𝓘(ℝ) 𝓘(ℝ, F) k α g := by
  obtain ⟨δ, hδ, hz⟩ := exists_pos_forall_abs_le_eq_zero hs
  set G := g ∘ ((↑) : ℝ → AddCircle p)
  -- Every point lies in a ball of radius `p/2 + δ` about a multiple of the period.
  have hball (x : ℝ) : ∃ n : ℤ, x - n * p ∈ Ico (-(p / 2)) (p / 2) ∧
      x ∈ Metric.ball (n * p : ℝ) (p / 2 + δ) := by
    obtain ⟨n, hn⟩ := exists_sub_mul_mem_Ico (p := p) x
    refine ⟨n, hn, ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hn.1, hn.2]
  have hG : ContDiff ℝ k G := contDiff_iff_contDiffAt.2 fun x ↦ by
    obtain ⟨n, -, hx⟩ := hball x
    exact ((hh.comp (contDiff_id.sub contDiff_const)).contDiffAt).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hx)
        (eqOn_ball_of_eqOn_Ico hδ hz hg n))
  have hcs : HasCompactSupport h :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport h) (hs.trans Ioo_subset_Icc_self)
  obtain ⟨B, -, hB⟩ := hcs.exists_bound_iteratedFDeriv_of_contDiff hh
  have hGB : ∀ x, ‖iteratedFDeriv ℝ k G x‖ ≤ B := fun x ↦ by
    obtain ⟨n, -, hx⟩ := hball x
    rw [iteratedFDeriv_comp_coe_of_eqOn_Ico hδ hz hg k n hx]
    exact hB k le_rfl _
  have hδ' : (0 : ℝ≥0) < δ.toNNReal := Real.toNNReal_pos.2 hδ
  have hH : HolderOnWith (C + (2 * B).toNNReal * δ.toNNReal ^ (-(α : ℝ))) α
      (iteratedFDeriv ℝ k G) univ := by
    refine HolderOnWith.of_dist_lt_of_dist_le hδ' (fun x _ y _ hxy ↦ ?_) (fun x _ y _ _ ↦ ?_)
    · obtain ⟨n, hn, hx⟩ := hball x
      have hy : y ∈ Metric.ball (n * p : ℝ) (p / 2 + δ) := by
        rw [Real.coe_toNNReal _ hδ.le, Real.dist_eq, abs_lt] at hxy
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hn.1, hn.2]
      rw [iteratedFDeriv_comp_coe_of_eqOn_Ico hδ hz hg k n hx,
        iteratedFDeriv_comp_coe_of_eqOn_Ico hδ hz hg k n hy]
      exact (hD.dist_le _ _).trans_eq (by rw [dist_sub_right])
    · refine (dist_le_norm_add_norm _ _).trans ?_
      rw [Real.coe_toNNReal _ (by linarith [(norm_nonneg _).trans (hGB x)])]
      linarith [hGB x, hGB y]
  exact contMDiffHolder_of_contDiff_comp_coe hG (holderOnWith_univ.1 hH)

/-- The function on `AddCircle p` given on `[-p/2, p/2)` by a `C^k` function `h` whose closed
support lies in `(-p/2, p/2)` and whose `k`th derivative is `α`-Hölder is `C^{k,α}`. -/
theorem contMDiffHolder_liftIco {k : ℕ} {C α : ℝ≥0} (hh : ContDiff ℝ k h)
    (hD : HolderWith C α (iteratedFDeriv ℝ k h)) (hs : tsupport h ⊆ Ioo (-(p / 2)) (p / 2)) :
    ContMDiffHolder 𝓘(ℝ) 𝓘(ℝ, F) k α (liftIco p (-(p / 2)) h) :=
  contMDiffHolder_of_eqOn_Ico hh hD hs fun x hx ↦
    liftIco_coe_apply (by rwa [show -(p / 2) + p = p / 2 by ring])

end AddCircle
