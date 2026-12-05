/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lorentz

/-!
# Almost everywhere convergence from a dense class

Let `T i` be a countable directed family of additive maps from an additive group `X` with
continuous subtraction to a.e. classes of functions `S →ₘ[μ] Y` with values in a Banach space
`Y`. Suppose the pointwise limsup `s ↦ limsup_i ‖T i x s‖` is small in measure when `x` is
small: for every level `t > 0`, the measure of `{s | t < limsup_i ‖T i x s‖}` tends to zero as
`x → 0`. Then the set of `x` for which `T i x` converges almost everywhere is closed. So a.e.
convergence on a dense class propagates to the whole space. This is Banach's principle in the
form where continuity in measure of the maximal operator is assumed, rather than derived from
its finiteness a.e. by a Baire category argument.

A weak `Lᵖ` bound on the pointwise limsup, `‖limsup_i ‖T i x‖‖_{p, ∞} ≤ C ‖x‖`, gives the
hypothesis by Chebyshev's inequality. For linear `T i`, the limit is then the unique linear map
`U : X → S →ₘ[μ] Y` with `T i x → U x` a.e., and it satisfies the same weak bound
`‖U x‖_{p, ∞} ≤ C ‖x‖`. Here `‖·‖_{p, ∞}` is the weak `Lᵖ` gauge `TauCeti.eLorentzNorm · p ∞ μ`.

The index type `ι` is any countable join-semilattice with the filter `atTop`, nonempty for the
linear limit to be unique. This covers sequences (`ι = ℕ`) and joint limits in two indices
(`ι = ℕ × ℕ`). Countability makes the a.e. identities `T i (x - d) = T i x - T i d` hold
simultaneously for all `i`.

## Main statements

* `TauCeti.isClosed_setOf_ae_exists_tendsto`: the inputs with a.e. convergent images form a
  closed set when the pointwise limsup is small in measure for small inputs.
* `TauCeti.ae_exists_tendsto_of_dense`: a.e. convergence on a dense set gives a.e. convergence
  for every input.
* `TauCeti.existsUnique_linearMap_ae_tendsto`: a.e. convergence for every input of a family of
  linear maps has a unique linear a.e. limit.
* `TauCeti.existsUnique_linearMap_ae_tendsto_of_dense`: under a weak `Lᵖ` bound on the
  pointwise limsup, a.e. convergence on a dense set gives a unique linear a.e. limit, which
  obeys the same weak `Lᵖ` bound.

## References

* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Graduate Texts in Mathematics 249,
  Springer, 2014, Theorem 2.1.14.
* A. M. Garsia, *Topics in Almost Everywhere Convergence*, Markham, 1970, Chapter 1.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {S X Y F ι : Type*} [MeasurableSpace S] {μ : Measure S} [NormedAddCommGroup Y]
  [Countable ι] [SemilatticeSup ι]

section Closed

variable [AddGroup X] [FunLike F X (S →ₘ[μ] Y)]
  [AddMonoidHomClass F X (S →ₘ[μ] Y)]

/-- If `T i d` converges a.e., then off a null set the oscillation of `T i x` stays below
`3δ` wherever the limsup of `‖T i (x - d)‖` is at most `t < δ`. -/
private theorem measure_not_cauchy_le [Nonempty ι] (T : ι → F) {x d : X}
    (hd : ∀ᵐ s ∂μ, ∃ y, Tendsto (fun i ↦ T i d s) atTop (𝓝 y)) {δ : ℝ} (hδ : 0 < δ)
    {t : ℝ≥0} (htδ : (t : ℝ) < δ) :
    μ {s | ¬∃ N, ∀ m ≥ N, ∀ n ≥ N, dist (T m x s) (T n x s) < 3 * δ} ≤
      μ {s | (t : ℝ≥0∞) < limsup (fun i ↦ ‖T i (x - d) s‖ₑ) atTop} := by
  have hsub : ∀ᵐ s ∂μ, ∀ i, T i (x - d) s = T i x s - T i d s :=
    ae_all_iff.2 fun i ↦ by rw [map_sub]; exact AEEqFun.coeFn_sub _ _
  refine measure_mono_ae ((hsub.and hd).mono fun s ⟨hs, y, hy⟩ hbad ↦ ?_)
  by_contra hle
  refine hbad ?_
  have hlt : limsup (fun i ↦ ‖T i (x - d) s‖ₑ) atTop < ENNReal.ofReal δ :=
    (not_lt.1 hle).trans_lt <| ENNReal.ofReal_coe_nnreal.symm.trans_lt <|
      (ENNReal.ofReal_lt_ofReal_iff hδ).2 htδ
  have hclose : ∀ᶠ i in atTop, dist (T i x s) (T i d s) < δ := by
    filter_upwards [eventually_lt_of_limsup_lt hlt] with i hi
    rwa [hs i, ← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff hδ, ← dist_eq_norm] at hi
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 hclose
  obtain ⟨N₂, hN₂⟩ := Metric.cauchySeq_iff.1 hy.cauchySeq δ hδ
  refine ⟨N₁ ⊔ N₂, fun m hm n hn ↦ ?_⟩
  calc dist (T m x s) (T n x s)
      ≤ dist (T m x s) (T m d s) + dist (T m d s) (T n d s) + dist (T n d s) (T n x s) :=
        dist_triangle4 _ _ _ _
    _ < δ + δ + δ := by
        gcongr
        · exact hN₁ m (le_sup_left.trans hm)
        · exact hN₂ m (le_sup_right.trans hm) n (le_sup_right.trans hn)
        · rw [dist_comm]; exact hN₁ n (le_sup_left.trans hn)
    _ = 3 * δ := by ring

variable [TopologicalSpace X] [ContinuousSub X] [CompleteSpace Y]

/-- **Banach principle, closedness form.** Suppose that, for each level `t > 0`, the measure
of `{s | t < limsup_i ‖T i x s‖}` tends to zero as `x → 0`. Then the set of inputs `x` for
which `T i x` converges almost everywhere is closed. -/
theorem isClosed_setOf_ae_exists_tendsto (T : ι → F)
    (hT : ∀ t : ℝ≥0, 0 < t → Tendsto
      (fun x ↦ μ {s | (t : ℝ≥0∞) < limsup (fun i ↦ ‖T i x s‖ₑ) atTop}) (𝓝 0) (𝓝 0)) :
    IsClosed {x | ∀ᵐ s ∂μ, ∃ y, Tendsto (fun i ↦ T i x s) atTop (𝓝 y)} := by
  set G := {x | ∀ᵐ s ∂μ, ∃ y, Tendsto (fun i ↦ T i x s) atTop (𝓝 y)}
  rcases isEmpty_or_nonempty ι with hι | hι
  · -- With no indices, `atTop` is `⊥` and every family converges.
    convert isClosed_univ
    exact eq_univ_of_forall fun x ↦ ae_of_all _ fun s ↦
      ⟨0, by rw [Filter.filter_eq_bot_of_isEmpty atTop]; exact tendsto_bot⟩
  rw [← closure_subset_iff_isClosed]
  intro x hx
  have := mem_closure_iff_nhdsWithin_neBot.1 hx
  -- For each `δ > 0`, the set where the oscillation of `T i x` is at least `3δ` is null.
  have hnull (δ : ℝ) (hδ : 0 < δ) :
      μ {s | ¬∃ N, ∀ m ≥ N, ∀ n ≥ N, dist (T m x s) (T n x s) < 3 * δ} = 0 := by
    set t := (δ / 2).toNNReal
    have ht : 0 < t := Real.toNNReal_pos.2 (half_pos hδ)
    have htδ : (t : ℝ) < δ := by
      rw [Real.coe_toNNReal _ (half_pos hδ).le]; exact half_lt_self hδ
    have hlim : Tendsto (fun d ↦ μ {s | (t : ℝ≥0∞) < limsup (fun i ↦ ‖T i (x - d) s‖ₑ) atTop})
        (𝓝[G] x) (𝓝 0) :=
      (hT t ht).comp <| ((continuous_const.sub continuous_id).tendsto' x 0 (sub_self x)).mono_left
        nhdsWithin_le_nhds
    exact nonpos_iff_eq_zero.1 <| ge_of_tendsto hlim <|
      eventually_nhdsWithin_of_forall fun d hd ↦ measure_not_cauchy_le T hd hδ htδ
  have hbad : μ (⋃ n : ℕ, {s | ¬∃ N, ∀ m ≥ N, ∀ k ≥ N,
      dist (T m x s) (T k x s) < 3 * (1 / ((n : ℝ) + 1))}) = 0 :=
    measure_iUnion_null fun n ↦ hnull _ Nat.one_div_pos_of_nat
  refine (measure_eq_zero_iff_ae_notMem.1 hbad).mono fun s hs ↦
    cauchySeq_tendsto_of_complete <| Metric.cauchySeq_iff.2 fun ε hε ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (div_pos hε three_pos)
  obtain ⟨N, hN⟩ := not_not.1 fun h ↦ hs (mem_iUnion.2 ⟨n, h⟩)
  exact ⟨N, fun m hm k hk ↦ (hN m hm k hk).trans (by linarith)⟩

/-- **Banach principle, dense form.** Suppose that, for each level `t > 0`, the measure of
`{s | t < limsup_i ‖T i x s‖}` tends to zero as `x → 0`. If `T i x` converges almost everywhere
for every `x` in a dense set, then it converges almost everywhere for every `x`. -/
theorem ae_exists_tendsto_of_dense (T : ι → F)
    (hT : ∀ t : ℝ≥0, 0 < t → Tendsto
      (fun x ↦ μ {s | (t : ℝ≥0∞) < limsup (fun i ↦ ‖T i x s‖ₑ) atTop}) (𝓝 0) (𝓝 0))
    {D : Set X} (hD : Dense D)
    (hconv : ∀ x ∈ D, ∀ᵐ s ∂μ, ∃ y, Tendsto (fun i ↦ T i x s) atTop (𝓝 y)) (x : X) :
    ∀ᵐ s ∂μ, ∃ y, Tendsto (fun i ↦ T i x s) atTop (𝓝 y) :=
  (isClosed_setOf_ae_exists_tendsto T hT).closure_subset_iff.2 hconv (hD x)

end Closed

section Linear

variable [Nonempty ι] {𝕜 : Type*} [Semiring 𝕜] [Module 𝕜 Y] [ContinuousConstSMul 𝕜 Y]

/-- If every `T i x` converges almost everywhere, then there is a unique linear map `U` into
a.e. classes such that `T i x → U x` almost everywhere for every `x`. -/
theorem existsUnique_linearMap_ae_tendsto [AddCommMonoid X] [Module 𝕜 X]
    (T : ι → X →ₗ[𝕜] (S →ₘ[μ] Y))
    (hT : ∀ x, ∀ᵐ s ∂μ, ∃ y, Tendsto (fun i ↦ T i x s) atTop (𝓝 y)) :
    ∃! U : X →ₗ[𝕜] (S →ₘ[μ] Y),
      ∀ x, ∀ᵐ s ∂μ, Tendsto (fun i ↦ T i x s) atTop (𝓝 (U x s)) := by
  set g : X → S → Y := fun x s ↦ limUnder atTop fun i ↦ T i x s
  have hg (x : X) : ∀ᵐ s ∂μ, Tendsto (fun i ↦ T i x s) atTop (𝓝 (g x s)) :=
    (hT x).mono fun _ h ↦ tendsto_nhds_limUnder h
  set U₀ : X → S →ₘ[μ] Y := fun x ↦
    AEEqFun.mk (g x) (aestronglyMeasurable_of_tendsto_ae atTop
      (fun i ↦ (T i x).aestronglyMeasurable) (hg x))
  have hU₀ (x : X) : ∀ᵐ s ∂μ, Tendsto (fun i ↦ T i x s) atTop (𝓝 (U₀ x s)) := by
    filter_upwards [hg x, AEEqFun.coeFn_mk (g x) _] with s hs hs'
    rwa [hs']
  -- An a.e. limit of `T i x` is `U₀ x`.
  have huniq (x : X) (u : S →ₘ[μ] Y)
      (hu : ∀ᵐ s ∂μ, Tendsto (fun i ↦ T i x s) atTop (𝓝 (u s))) : u = U₀ x :=
    AEEqFun.ext <| (hu.and (hU₀ x)).mono fun _ h ↦ tendsto_nhds_unique h.1 h.2
  refine ⟨{ toFun := U₀
            map_add' := fun x y ↦ (huniq _ _ ?_).symm
            map_smul' := fun c x ↦ (huniq _ _ ?_).symm }, hU₀,
    fun V hV ↦ LinearMap.ext fun x ↦ huniq x _ (hV x)⟩
  · have hadd : ∀ᵐ s ∂μ, ∀ i, T i (x + y) s = T i x s + T i y s :=
      ae_all_iff.2 fun i ↦ by rw [map_add]; exact AEEqFun.coeFn_add _ _
    filter_upwards [hadd, hU₀ x, hU₀ y, AEEqFun.coeFn_add (U₀ x) (U₀ y)] with s hs hx hy hxy
    simp only [hs, hxy, Pi.add_apply]
    exact hx.add hy
  · have hsmul : ∀ᵐ s ∂μ, ∀ i, T i (c • x) s = c • T i x s :=
      ae_all_iff.2 fun i ↦ by rw [map_smul]; exact AEEqFun.coeFn_smul _ _
    filter_upwards [hsmul, hU₀ x, AEEqFun.coeFn_smul c (U₀ x)] with s hs hx hcx
    simp only [hs, RingHom.id_apply, hcx, Pi.smul_apply]
    exact hx.const_smul c

/-- **Banach principle in weak `Lᵖ`.** Let `0 < p < ∞`, and let `T i` be a countable directed
family of linear maps into a.e. classes. Suppose the pointwise limsup of `‖T i x‖` has weak
`Lᵖ` gauge at most `C ‖x‖`. If `T i x` converges almost everywhere for every `x` in a dense
set, then there is a unique linear map `U` with `T i x → U x` almost everywhere for every `x`.
Moreover `U x` has weak `Lᵖ` gauge at most `C ‖x‖`. -/
theorem existsUnique_linearMap_ae_tendsto_of_dense [SeminormedAddCommGroup X] [Module 𝕜 X]
    [CompleteSpace Y] {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) (C : ℝ≥0)
    (T : ι → X →ₗ[𝕜] (S →ₘ[μ] Y))
    (hT : ∀ x, eLorentzNorm (fun s ↦ limsup (fun i ↦ ‖T i x s‖ₑ) atTop) p ∞ μ ≤ C * ‖x‖ₑ)
    {D : Set X} (hD : Dense D)
    (hconv : ∀ x ∈ D, ∀ᵐ s ∂μ, ∃ y, Tendsto (fun i ↦ T i x s) atTop (𝓝 y)) :
    ∃! U : X →ₗ[𝕜] (S →ₘ[μ] Y), ∀ x, eLorentzNorm (U x) p ∞ μ ≤ C * ‖x‖ₑ ∧
      ∀ᵐ s ∂μ, Tendsto (fun i ↦ T i x s) atTop (𝓝 (U x s)) := by
  -- Chebyshev's inequality turns the weak bound into smallness in measure.
  have hsmall (t : ℝ≥0) (ht : 0 < t) : Tendsto
      (fun x ↦ μ {s | (t : ℝ≥0∞) < limsup (fun i ↦ ‖T i x s‖ₑ) atTop}) (𝓝 0) (𝓝 0) := by
    have hnorm : Tendsto (fun x : X ↦ ‖x‖ₑ) (𝓝 0) (𝓝 0) := by
      simpa using continuous_eNorm.tendsto (0 : X)
    have hbound : Tendsto (fun x : X ↦ ((C : ℝ≥0∞) * ‖x‖ₑ / t) ^ p.toReal) (𝓝 0) (𝓝 0) := by
      have h : Tendsto (fun x : X ↦ ((C : ℝ≥0∞) * ‖x‖ₑ / t) ^ p.toReal) (𝓝 0)
          (𝓝 (((C : ℝ≥0∞) * 0 / t) ^ p.toReal)) :=
        (ENNReal.Tendsto.div_const (ENNReal.Tendsto.const_mul hnorm
          (Or.inr ENNReal.coe_ne_top)) (Or.inr (ENNReal.coe_ne_zero.2 ht.ne'))).ennrpow_const
          p.toReal
      simpa [ENNReal.zero_rpow_of_pos (ENNReal.toReal_pos hp0 hp)] using h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
      (fun _ ↦ zero_le) fun x ↦ ?_
    calc μ {s | (t : ℝ≥0∞) < limsup (fun i ↦ ‖T i x s‖ₑ) atTop}
        ≤ (eLorentzNorm (fun s ↦ limsup (fun i ↦ ‖T i x s‖ₑ) atTop) p ∞ μ / t) ^ p.toReal := by
          simpa only [eNorm_eq_self] using measure_gt_le_eLorentzNorm_top_div_rpow
            (f := fun s ↦ limsup (fun i ↦ ‖T i x s‖ₑ) atTop) hp0 hp
            (ENNReal.coe_ne_zero.2 ht.ne') ENNReal.coe_ne_top
      _ ≤ ((C : ℝ≥0∞) * ‖x‖ₑ / t) ^ p.toReal := by gcongr; exact hT x
  obtain ⟨U, hU, hUuniq⟩ :=
    existsUnique_linearMap_ae_tendsto T (ae_exists_tendsto_of_dense T hsmall hD hconv)
  refine ⟨U, fun x ↦ ⟨?_, hU x⟩, fun V hV ↦ hUuniq V fun x ↦ (hV x).2⟩
  refine (eLorentzNorm_mono_eNorm_ae (U x).aestronglyMeasurable <| (hU x).mono fun s hs ↦ ?_).trans
    (hT x)
  rw [eNorm_eq_self]
  exact (((continuous_eNorm.tendsto _).comp hs).limsup_eq).ge

end Linear

end TauCeti
