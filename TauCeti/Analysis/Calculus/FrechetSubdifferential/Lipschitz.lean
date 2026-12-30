/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.FrechetSubdifferential.Limiting
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Topology.Algebra.SeparationQuotient.FiniteDimensional

/-!
# Lipschitz continuity and the horizon subdifferential

Let `f : E → EReal` be a function on a finite-dimensional real seminormed space that is lower
semicontinuous at all points near `x`. Then `f` is real-valued and Lipschitz near `x` exactly when
its horizon subdifferential at `x` is `{0}`, and in that case its limiting subdifferential at `x` is
nonempty and compact.

## Main results

* `LipschitzOnWith.limitingSubdiff_nonempty`, `LipschitzOnWith.isCompact_limitingSubdiff`,
  `LipschitzOnWith.horizonSubdiff_eq_zero`: for a real function that is Lipschitz near a point of a
  finite-dimensional space, the limiting subdifferential at this point is nonempty and compact, and
  the horizon subdifferential is `{0}`.
* `TauCeti.horizonSubdiff_subset_zero_of_eventually_norm_le`: if the regular subgradients of `f` at
  the points `u` near `x` with `f u` near `f x` are bounded, then `f` has no nonzero horizon
  subgradient at `x`.
* `TauCeti.horizonSubdiff_subset_zero_iff`: in finite dimension, at a point `x` where `f` is finite,
  the horizon subdifferential contains no nonzero functional exactly when these regular
  subgradients are bounded.
* `TauCeti.exists_lipschitzOnWith_of_eventually_norm_le`: in finite dimension, if these regular
  subgradients are bounded, `f x` is finite and `f` is lower semicontinuous at the points near `x`,
  then `f` is real-valued and Lipschitz near `x`.
* `TauCeti.lipschitz_near_iff_horizonSubdiff_eq_zero`: the characterization of Lipschitz continuity.

## References

* R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Grundlehren der mathematischen
  Wissenschaften 317, Springer, 1998, Theorem 9.13, pp. 358-359.
-/

public section

open Filter Set Topology
open scoped NNReal

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {x : E}

/-! ### Lipschitz functions -/

namespace LipschitzOnWith

open TauCeti

variable [FiniteDimensional ℝ E] {g : E → ℝ} {K : ℝ≥0} {U : Set E}

/-- In finite dimension, a real function that is Lipschitz near `x` has a limiting subgradient at
`x`. -/
theorem limitingSubdiff_nonempty (hg : LipschitzOnWith K g U) (hU : U ∈ 𝓝 x) :
    (limitingSubdiff (fun y ↦ (g y : EReal)) x).Nonempty := by
  rw [← convexHull_nonempty_iff (𝕜 := ℝ),
    ← clarkeSubdiff_eq_convexHull_limitingSubdiff ⟨K, U, hU, hg⟩]
  exact (clarkeSubdiff_spec hU hg).1

/-- In finite dimension, the limiting subdifferential at `x` of a real function that is Lipschitz
near `x` is compact. -/
theorem isCompact_limitingSubdiff (hg : LipschitzOnWith K g U) (hU : U ∈ 𝓝 x) :
    IsCompact (limitingSubdiff (fun y ↦ (g y : EReal)) x) := by
  have := LocallyCompactSpace.of_finiteDimensional_of_complete ℝ (StrongDual ℝ E)
  have := ProperSpace.of_locallyCompactSpace ℝ (E := StrongDual ℝ E)
  exact (isCompact_closedBall (0 : StrongDual ℝ E) K).of_isClosed_subset
    (isClosed_limitingSubdiff _ x)
    ((limitingSubdiff_coe_subset_clarkeSubdiff g x).trans (clarkeSubdiff_spec hU hg).2.2.1)

end LipschitzOnWith

namespace TauCeti

variable {f : E → EReal}

/-- If the regular subgradients of `f` at the points `u` near `x` with `f u` near `f x` are
bounded, then `f` has no nonzero horizon subgradient at `x`. -/
theorem horizonSubdiff_subset_zero_of_eventually_norm_le {K : ℝ}
    (h : ∀ᶠ u in 𝓝 x ⊓ comap f (𝓝 (f x)), ∀ w ∈ regularSubdiff f u, ‖w‖ ≤ K) :
    horizonSubdiff f x ⊆ {0} := by
  intro v hv
  obtain ⟨-, -, u, w, c, hw, hc, hu, hfu, hwv⟩ := mem_horizonSubdiff_iff.1 hv
  have hbd : ∀ᶠ n in atTop, ‖w n‖ ≤ K :=
    ((tendsto_inf.2 ⟨hu, tendsto_comap_iff.2 hfu⟩).eventually h).mono fun n hn ↦ hn _ (hw n).2
  exact tendsto_nhds_unique hwv <| hc.zero_smul_isBoundedUnder_le ⟨K, eventually_map.2 hbd⟩

end TauCeti

/-- In finite dimension, the horizon subdifferential at `x` of a real function that is Lipschitz
near `x` is `{0}`. -/
theorem LipschitzOnWith.horizonSubdiff_eq_zero [FiniteDimensional ℝ E] {g : E → ℝ} {K : ℝ≥0}
    {U : Set E} (hg : LipschitzOnWith K g U) (hU : U ∈ 𝓝 x) :
    TauCeti.horizonSubdiff (fun y ↦ (g y : EReal)) x = {0} := by
  refine Subset.antisymm (TauCeti.horizonSubdiff_subset_zero_of_eventually_norm_le (K := K) ?_) ?_
  · filter_upwards [mem_inf_of_left (eventually_mem_nhds_iff.2 hU)] with u hu w hw
    exact TauCeti.norm_le_of_mem_clarkeSubdiff hu hg
      (TauCeti.regularSubdiff_coe_subset_clarkeSubdiff g u hw)
  · obtain ⟨v, hv⟩ := hg.limitingSubdiff_nonempty hU
    obtain ⟨hb, ht, u, w, hw, hu, hfu, -⟩ := TauCeti.mem_limitingSubdiff_iff.1 hv
    exact singleton_subset_iff.2 <|
      TauCeti.zero_mem_horizonSubdiff hb ht (fun n ↦ ⟨w n, hw n⟩) hu hfu

namespace TauCeti

variable {f : E → EReal}

/-! ### Bounded subgradients -/

/-- In finite dimension, at a point `x` where `f` is finite, `f` has no nonzero horizon subgradient
exactly when its regular subgradients at the points `u` near `x` with `f u` near `f x` are
bounded. -/
theorem horizonSubdiff_subset_zero_iff [FiniteDimensional ℝ E] (hb : f x ≠ ⊥) (ht : f x ≠ ⊤) :
    horizonSubdiff f x ⊆ {0} ↔
      ∃ K : ℝ, ∀ᶠ u in 𝓝 x ⊓ comap f (𝓝 (f x)), ∀ w ∈ regularSubdiff f u, ‖w‖ ≤ K := by
  refine ⟨fun h ↦ ?_, fun ⟨K, hK⟩ ↦ horizonSubdiff_subset_zero_of_eventually_norm_le hK⟩
  have := LocallyCompactSpace.of_finiteDimensional_of_complete ℝ (StrongDual ℝ E)
  have := ProperSpace.of_locallyCompactSpace ℝ (E := StrongDual ℝ E)
  by_contra! hunb
  -- Normalize unbounded subgradients `w n` at points `u n`; a limit of the unit functionals
  -- `‖w n‖⁻¹ • w n` is a horizon subgradient of norm one.
  obtain ⟨b, hbasis⟩ := (𝓝 x ⊓ comap f (𝓝 (f x))).exists_antitone_basis
  have hex (n : ℕ) : ∃ u ∈ b n, ∃ w ∈ regularSubdiff f u, (n : ℝ) + 1 < ‖w‖ := by
    obtain ⟨u, hu, hub⟩ := ((hunb (n + 1)).and_eventually (hbasis.mem n)).exists
    exact ⟨u, hub, hu⟩
  choose u hub w hw hlt using hex
  obtain ⟨hu, hfu⟩ := tendsto_inf.1 (hbasis.tendsto hub)
  have hpos (n : ℕ) : 0 < ‖w n‖ := (by positivity : (0 : ℝ) < n + 1).trans (hlt n)
  have hc : Tendsto (fun n ↦ ‖w n‖⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp <| tendsto_atTop_mono (fun n ↦ (hlt n).le)
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hmem (n : ℕ) : ‖w n‖⁻¹ • w n ∈ Metric.sphere (0 : StrongDual ℝ E) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hpos n).ne']
  obtain ⟨v, hv, ψ, hψ, hlim⟩ := (isCompact_sphere (0 : StrongDual ℝ E) 1).tendsto_subseq hmem
  have hψ' := hψ.tendsto_atTop
  have hv₀ : v = 0 := h <| mem_horizonSubdiff_iff.2 ⟨hb, ht, u ∘ ψ, w ∘ ψ, fun n ↦ ‖w (ψ n)‖⁻¹,
    fun n ↦ ⟨inv_pos.2 (hpos _), hw _⟩, hc.comp hψ', hu.comp hψ',
    (tendsto_comap_iff.1 hfu).comp hψ', hlim⟩
  rw [mem_sphere_zero_iff_norm, hv₀, norm_zero] at hv
  exact zero_ne_one hv

/-- At a point where `f x = a` is real and `f` is lower semicontinuous, the bound on the regular
subgradients at the points near `x` with values near `a` holds, for some `ε > 0`, at the points
near `x` with values below `a + ε`. -/
private theorem exists_eventually_lt_and_norm_le {a K : ℝ} (ha : f x = a)
    (hl : LowerSemicontinuousAt f x)
    (hK : ∀ᶠ u in 𝓝 x ⊓ comap f (𝓝 (f x)), ∀ w ∈ regularSubdiff f u, ‖w‖ ≤ K) :
    ∃ ε > 0, ∀ᶠ z in 𝓝 x, ((a - ε : ℝ) : EReal) < f z ∧
      (f z < (a + ε : ℝ) → ∀ w ∈ regularSubdiff f z, ‖w‖ ≤ K) := by
  obtain ⟨S, hS, V, hV, hSV⟩ := mem_inf_iff_superset.1 hK
  obtain ⟨V', hV', hVV'⟩ := mem_comap.1 hV
  rw [ha] at hV'
  obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.1 (continuous_coe_real_ereal.continuousAt hV')
  rw [Real.ball_eq_Ioo] at hεV
  refine ⟨ε, hε, ?_⟩
  filter_upwards [hl _ ((EReal.coe_lt_coe_iff.2 (sub_lt_self a hε)).trans_eq ha.symm), hS]
    with z hz hzS
  refine ⟨hz, fun hfz ↦ hSV ⟨hzS, hVV' (mem_preimage.2 ?_)⟩⟩
  lift f z to ℝ using ⟨hfz.ne_top, hz.ne_bot⟩ with b
  exact hεV ⟨EReal.coe_lt_coe_iff.1 hz, EReal.coe_lt_coe_iff.1 hfz⟩

section Penalty

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {T : E →L[ℝ] F}
  {C K L a r ε ρ : ℝ} {y y' z : E}

/-- If `‖z‖ ≤ C * ‖T z‖` for all `z` and `z ↦ f z + L * ‖T (z - y')‖` has a local minimum at a point
`y` with `T (y - y') ≠ 0` where `f` is finite, then `f` has a regular subgradient `w` at `y` with
`L ≤ C * ‖w‖`. -/
private theorem exists_mem_regularSubdiff_le_mul_norm (hT : ∀ z, ‖z‖ ≤ C * ‖T z‖)
    (h : IsLocalMin (fun z ↦ f z + ((L * ‖T (z - y')‖ : ℝ) : EReal)) y) (hy : T (y - y') ≠ 0)
    (hb : f y ≠ ⊥) (ht : f y ≠ ⊤) : ∃ w ∈ regularSubdiff f y, L ≤ C * ‖w‖ := by
  have hN : DifferentiableAt ℝ (‖·‖) (T (y - y')) :=
    (contDiffAt_norm ℝ hy).differentiableAt one_ne_zero
  have hd : HasFDerivAt (fun z ↦ ‖T (z - y')‖) ((fderiv ℝ (‖·‖) (T (y - y'))).comp T) y :=
    hN.hasFDerivAt.comp y (T.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const y'))
  set φ' := L • (fderiv ℝ (‖·‖) (T (y - y'))).comp T with hφ'
  have hd' : HasFDerivAt (fun z ↦ L * ‖T (z - y')‖) φ' y := by
    simpa only [smul_eq_mul] using hd.fun_const_smul L
  refine ⟨-φ', h.neg_mem_regularSubdiff hd'.mem_frechetSuperdifferential hb ht,
    le_of_mul_le_mul_right ?_ (norm_pos_iff.2 hy)⟩
  calc L * ‖T (y - y')‖ = φ' (y - y') := by
        rw [hφ', smul_apply, ContinuousLinearMap.comp_apply, hN.fderiv_norm_self, smul_eq_mul]
    _ ≤ ‖φ'‖ * ‖y - y'‖ := (Real.le_norm_self _).trans (φ'.le_opNorm _)
    _ ≤ ‖φ'‖ * (C * ‖T (y - y')‖) := by gcongr; exact hT _
    _ = C * ‖-φ'‖ * ‖T (y - y')‖ := by rw [norm_neg]; ring

/-- For a steep penalty, a minimum of `z ↦ f z + L * ‖T (z - y')‖` over the region
`‖T (z - x)‖ ≤ r` is attained only at points `y` with `‖y - y'‖ = 0`. -/
private theorem norm_sub_eq_zero_of_isMinOn (hT : ∀ z, ‖z‖ ≤ C * ‖T z‖) (hfx : f x = a)
    (hlow : ((a - ε : ℝ) : EReal) < f y)
    (hsub : f y < (a + ε : ℝ) → ∀ w ∈ regularSubdiff f y, ‖w‖ ≤ K)
    (hKL : max 0 (C * K) < L) (hρr : L * (2 * ρ) + ε ≤ L * r) (hρε : L * ρ ≤ ε)
    (hy' : ‖T (y' - x)‖ ≤ ρ)
    (hmin : IsMinOn (fun z ↦ f z + ((L * ‖T (z - y')‖ : ℝ) : EReal)) {z | ‖T (z - x)‖ ≤ r} y) :
    ‖y - y'‖ = 0 := by
  suffices h : T (y - y') = 0 from
    le_antisymm ((hT _).trans_eq (by rw [h, norm_zero, mul_zero])) (norm_nonneg _)
  by_contra hne
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hT _)) (norm_pos_iff.2 hne)
  have hL : 0 < L := (le_max_left _ _).trans_lt hKL
  have hr : 0 ≤ r := by
    refine le_of_mul_le_mul_left ?_ hL
    linarith [mul_nonneg hL.le ((norm_nonneg _).trans hy')]
  have hpos : 0 < L * ‖T (y - y')‖ := mul_pos hL (norm_pos_iff.2 hne)
  have hle : f y + ((L * ‖T (y - y')‖ : ℝ) : EReal) ≤ ((a + L * ρ : ℝ) : EReal) := by
    refine (isMinOn_iff.1 hmin x (by simpa using hr)).trans ?_
    rw [hfx, ← EReal.coe_add, EReal.coe_le_coe_iff, ← neg_sub, map_neg, norm_neg]
    gcongr
  have hbot : f y ≠ ⊥ := hlow.ne_bot
  have htop : f y ≠ ⊤ := fun h ↦ by
    rw [h, EReal.top_add_coe, top_le_iff] at hle
    exact EReal.coe_ne_top _ hle
  have hfy : f y = ((f y).toReal : EReal) := (EReal.coe_toReal htop hbot).symm
  rw [hfy, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
  rw [hfy, EReal.coe_lt_coe_iff] at hlow
  -- The minimum point is interior to the region.
  have hint : ‖T (y - x)‖ < r := by
    refine lt_of_mul_lt_mul_left (lt_of_lt_of_le ?_ hρr) hL.le
    calc L * ‖T (y - x)‖ ≤ L * (‖T (y - y')‖ + ‖T (y' - x)‖) := by
          gcongr
          rw [← sub_add_sub_cancel y y' x, map_add]
          exact norm_add_le _ _
      _ ≤ L * (‖T (y - y')‖ + ρ) := by gcongr
      _ < L * (2 * ρ) + ε := by linarith
  have hloc := hmin.isLocalMin <| mem_of_superset
    ((isOpen_lt (by fun_prop : Continuous fun z ↦ ‖T (z - x)‖) continuous_const).mem_nhds hint)
    fun _ h ↦ (mem_ofPred.1 h).le
  obtain ⟨w, hw, hLw⟩ := exists_mem_regularSubdiff_le_mul_norm hT hloc hne hbot htop
  have hK := hsub (by rw [hfy, EReal.coe_lt_coe_iff]; linarith) w hw
  exact ((le_max_right _ _).trans_lt hKL).not_ge (hLw.trans (mul_le_mul_of_nonneg_left hK hC))

/-- A one-sided Lipschitz estimate with respect to `z ↦ ‖T z‖` on the region `‖T (z - x)‖ ≤ ρ` makes
`f` real-valued and Lipschitz near `x`, when `f x` is finite. -/
private theorem exists_lipschitzOnWith_of_forall_le_add {L : ℝ≥0} (hb : f x ≠ ⊥) (ht : f x ≠ ⊤)
    (hρ : 0 < ρ) (h : ∀ y z, ‖T (y - x)‖ ≤ ρ → ‖T (z - x)‖ ≤ ρ →
      f y ≤ f z + ((L * ‖T (z - y)‖ : ℝ) : EReal)) :
    ∃ L : ℝ≥0, ∃ U ∈ 𝓝 x, ∃ g : E → ℝ, (∀ y ∈ U, f y = g y) ∧ LipschitzOnWith L g U := by
  have hx : ‖T (x - x)‖ ≤ ρ := by simpa using hρ.le
  have hreal (y : E) (hy : ‖T (y - x)‖ ≤ ρ) : f y = (f y).toReal := by
    refine (EReal.coe_toReal (fun htop ↦ ?_) fun hbot ↦ ?_).symm
    · have := h y x hy hx
      rw [htop, top_le_iff, EReal.add_eq_top_iff_eq_top_left (EReal.coe_ne_bot _)
        (EReal.coe_ne_top _)] at this
      exact ht this
    · have := h x y hx hy
      rw [hbot, EReal.bot_add, le_bot_iff] at this
      exact hb this
  refine ⟨_, {z | ‖T (z - x)‖ ≤ ρ},
    (by fun_prop : Continuous fun z ↦ ‖T (z - x)‖).continuousAt.eventually_le_const
      (by simpa using hρ),
    fun y ↦ (f y).toReal, hreal, LipschitzOnWith.of_le_add_mul' (L * ‖T‖) fun y hy z hz ↦ ?_⟩
  have h := h y z hy hz
  rw [hreal y hy, hreal z hz, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
  rw [dist_comm, dist_eq_norm, mul_assoc]
  exact h.trans (by gcongr; exact T.le_opNorm _)

end Penalty

open SeparationQuotient in
/-- In finite dimension, if `f x` is finite, `f` is lower semicontinuous at the points near `x` and
its regular subgradients at the points `u` near `x` with `f u` near `f x` are bounded, then near
`x` the function `f` is real-valued and Lipschitz. -/
theorem exists_lipschitzOnWith_of_eventually_norm_le [FiniteDimensional ℝ E] (hb : f x ≠ ⊥)
    (ht : f x ≠ ⊤) (hl : ∀ᶠ y in 𝓝 x, LowerSemicontinuousAt f y) {K : ℝ}
    (hK : ∀ᶠ u in 𝓝 x ⊓ comap f (𝓝 (f x)), ∀ w ∈ regularSubdiff f u, ‖w‖ ≤ K) :
    ∃ L : ℝ≥0, ∃ U ∈ 𝓝 x, ∃ g : E → ℝ, (∀ y ∈ U, f y = g y) ∧ LipschitzOnWith L g U := by
  -- A map `T` onto a Euclidean space whose norm is equivalent to that of `E`.
  let e := toEuclidean (E := SeparationQuotient E)
  let T := e.toContinuousLinearMap ∘L mkCLM ℝ E
  have hT (z : E) : ‖z‖ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖T z‖ := by
    simpa [T] using e.symm.toContinuousLinearMap.le_opNorm (T z)
  have hind : IsInducing T := e.toHomeomorph.isInducing.comp isInducing_mk
  have hsurj : Function.Surjective T := e.surjective.comp surjective_mk
  set C := ‖e.symm.toContinuousLinearMap‖
  obtain ⟨a, ha⟩ : ∃ a : ℝ, f x = a := ⟨_, (EReal.coe_toReal ht hb).symm⟩
  -- Choose the size `ε` of the variation of `f`, then the radius `r` of the region.
  obtain ⟨ε, hε, hεK⟩ := exists_eventually_lt_and_norm_le ha hl.self_of_nhds hK
  have hreg := hl.and hεK
  rw [hind.nhds_eq_comap] at hreg
  obtain ⟨r, hr, hreg⟩ := (Metric.nhds_basis_closedBall.comap T).eventually_iff.1 hreg
  have hball : T ⁻¹' Metric.closedBall (T x) r = {z | ‖T (z - x)‖ ≤ r} := by
    ext z
    rw [mem_preimage, mem_closedBall_iff_norm, ← map_sub, mem_ofPred]
  have hW := hind.isCompact_preimage' (isCompact_closedBall (T x) r)
    (hsurj.range_eq ▸ subset_univ _)
  rw [hball] at hreg hW
  obtain ⟨L, hL⟩ := exists_gt (max (max 0 (C * K)) (3 * ε / r))
  obtain ⟨hKL, hLr⟩ := max_lt_iff.1 hL
  have hL₀ := (le_max_left _ _).trans_lt hKL
  lift L to ℝ≥0 using hL₀.le
  rw [div_lt_iff₀ hr] at hLr
  have hLρ : L * (ε / L) = ε := mul_div_cancel₀ _ hL₀.ne'
  -- For `y'` near `x`, the function `z ↦ f z + L * ‖T (z - y')‖` is minimal at `y'`.
  refine exists_lipschitzOnWith_of_forall_le_add (T := T) (L := L) hb ht (div_pos hε hL₀)
    fun y' z hy' hz ↦ ?_
  have hsub : {z | ‖T (z - x)‖ ≤ ε / L} ⊆ {z | ‖T (z - x)‖ ≤ r} := fun z hz ↦
    (mem_ofPred.1 hz).trans ((div_le_iff₀' hL₀).2 (by linarith))
  have hφ : Continuous fun z ↦ ((L * ‖T (z - y')‖ : ℝ) : EReal) :=
    continuous_coe_real_ereal.comp (by fun_prop)
  have hlsc (z : E) (hz : ‖T (z - x)‖ ≤ r) :=
    (hreg hz).1.add' hφ.continuousAt.lowerSemicontinuousAt (EReal.continuousAt_add
      (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _)))
  obtain ⟨y, hy, hmin⟩ := LowerSemicontinuousOn.exists_isMinOn ⟨z, hsub hz⟩ hW
    fun z hz ↦ (hlsc z hz).lowerSemicontinuousWithinAt _
  have hyy' := norm_sub_eq_zero_of_isMinOn hT ha (hreg hy).2.1 (hreg hy).2.2 hKL (by linarith)
    hLρ.le hy' hmin
  have hle : f y' + ((L * ‖T (y' - y')‖ : ℝ) : EReal) ≤ f y + ((L * ‖T (y - y')‖ : ℝ) : EReal) :=
    le_of_forall_lt fun c hc ↦ (Metric.inseparable_iff.2 ((dist_eq_norm y y').trans
      hyy')).specializes.pure_le_nhds (hlsc y' (hsub hy') c hc)
  rw [sub_self, map_zero, norm_zero, mul_zero, EReal.coe_zero, add_zero] at hle
  exact hle.trans (isMinOn_iff.1 hmin z (hsub hz))

/-- **Lipschitz continuity and horizon subgradients.** Let `f` be lower semicontinuous at the points
near a point `x` of a finite-dimensional space. Then `f` is real-valued and Lipschitz near `x`
exactly when its horizon subdifferential at `x` is `{0}`, and in this case its limiting
subdifferential at `x` is nonempty and compact. If `f x` is infinite, neither condition holds. -/
theorem lipschitz_near_iff_horizonSubdiff_eq_zero [FiniteDimensional ℝ E]
    (hl : ∀ᶠ y in 𝓝 x, LowerSemicontinuousAt f y) :
    ((∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, ∃ g : E → ℝ, (∀ y ∈ U, f y = g y) ∧ LipschitzOnWith K g U) ↔
        horizonSubdiff f x = {0}) ∧
      (horizonSubdiff f x = {0} →
        (limitingSubdiff f x).Nonempty ∧ IsCompact (limitingSubdiff f x)) := by
  have hiff : (∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, ∃ g : E → ℝ,
      (∀ y ∈ U, f y = g y) ∧ LipschitzOnWith K g U) ↔ horizonSubdiff f x = {0} := by
    refine ⟨fun ⟨K, U, hU, g, hfg, hg⟩ ↦ ?_, fun h ↦ ?_⟩
    · rw [(eventuallyEq_of_mem hU hfg).horizonSubdiff_eq, hg.horizonSubdiff_eq_zero hU]
    · obtain ⟨hb, ht, -⟩ := mem_horizonSubdiff_iff.1 (h.ge (mem_singleton 0))
      obtain ⟨K, hK⟩ := (horizonSubdiff_subset_zero_iff hb ht).1 h.le
      exact exists_lipschitzOnWith_of_eventually_norm_le hb ht hl hK
  refine ⟨hiff, fun h ↦ ?_⟩
  obtain ⟨K, U, hU, g, hfg, hg⟩ := hiff.2 h
  rw [(eventuallyEq_of_mem hU hfg).limitingSubdiff_eq]
  exact ⟨hg.limitingSubdiff_nonempty hU, hg.isCompact_limitingSubdiff hU⟩

end TauCeti
