/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.CompressibleEuler.CausalCurve.Limit
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Causal pasts of a sound-cone field

The *causal past* `J⁻_D(p)` of a point `p` in a subset `D` of the spacetime `ℝ × E`, for a cone
field `κ = (c, v)`, is the set of points of the past causal curves in `D` ending at `p`. The curves
have to stay in `D`, so `J⁻_D(p)` is in general smaller than the intersection of `D` with the causal
past in a larger set.

## Main definitions

* `TauCeti.CompressibleEuler.causalPast`: the causal past `J⁻_D(p)`.

## Main results

* `TauCeti.CompressibleEuler.causalPast_subset_causalPast`: transitivity.
* `TauCeti.CompressibleEuler.causalPast_eq_of_subset` and
  `TauCeti.CompressibleEuler.futureDomainOfDependence_inter_subset`: restriction to a subset which
  contains the causal pasts of its points.
* `TauCeti.CompressibleEuler.isCompact_causalPast`: if `p` lies in the domain of dependence of a
  subset of the initial slice, then `J⁻_D(p)` is compact.
* `TauCeti.CompressibleEuler.causalPast_const`: the causal pasts of a constant cone field on a
  half-space.

## References

* Ettore Minguzzi, *Lorentzian causality theory*, Living Rev. Relativ. 22 (2019), §2.11: limit curve
  theorems, which give the compactness of causal pasts in the classical setting.
* Ettore Minguzzi, *Causality theory for closed cone structures with applications*, Rev. Math. Phys.
  31 (2019) (arXiv:1709.06494), Definition 2.17: domains of dependence for cone structures.
-/

public section

open Set Filter Topology

namespace TauCeti.CompressibleEuler

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {κ : ℝ × E → ℝ × E} {D D' S : Set (ℝ × E)} {p q : ℝ × E} {J : Set ℝ} {x : ℝ → E} {t₀ : ℝ}

/-- The causal past `J⁻_D(p)` of `p` in `D`: the points of the past causal curves in `D` ending at
`p`. -/
def causalPast (κ : ℝ × E → ℝ × E) (D : Set (ℝ × E)) (p : ℝ × E) : Set (ℝ × E) :=
  {q | ∃ (J : Set ℝ) (x : ℝ → E), IsPastCausalCurve κ D p J x ∧ q.1 ∈ J ∧ x q.1 = q.2}

/-- Membership in the causal past. -/
theorem mem_causalPast : q ∈ causalPast κ D p ↔
    ∃ (J : Set ℝ) (x : ℝ → E), IsPastCausalCurve κ D p J x ∧ q.1 ∈ J ∧ x q.1 = q.2 := Iff.rfl

/-- The points of a past causal curve ending at `p` lie in the causal past of `p`. -/
theorem IsPastCausalCurve.mem_causalPast (hx : IsPastCausalCurve κ D p J x) {t : ℝ} (ht : t ∈ J) :
    (t, x t) ∈ causalPast κ D p := ⟨J, x, hx, ht, rfl⟩

/-- A point `q` is in the causal past of `p` exactly when a causal curve on the time interval from
`q` to `p` joins them. -/
theorem mem_causalPast_iff_exists_Icc : q ∈ causalPast κ D p ↔ q.1 ≤ p.1 ∧
    ∃ x : ℝ → E, IsCausalCurve κ D (Icc q.1 p.1) x ∧ x q.1 = q.2 ∧ x p.1 = p.2 := by
  constructor
  · rintro ⟨J, x, hx, hq, hxq⟩
    exact ⟨hx.isGreatest.2 hq, x, hx.toIsCausalCurve.restrict ordConnected_Icc
      (hx.ordConnected.out hq hx.isGreatest.1), hxq, hx.apply_fst⟩
  · rintro ⟨hqp, x, hx, hxq, hxp⟩
    exact ⟨_, x, ⟨hx, isGreatest_Icc hqp, hxp⟩, ⟨le_rfl, hqp⟩, hxq⟩

/-- The causal past in `D` is contained in `D`. -/
theorem causalPast_subset : causalPast κ D p ⊆ D := by
  rintro q ⟨J, x, hx, hq, hxq⟩
  simpa only [hxq] using hx.mem _ hq

/-- The points of the causal past of `p` are not later than `p`. -/
theorem fst_le_of_mem_causalPast (hq : q ∈ causalPast κ D p) : q.1 ≤ p.1 :=
  (mem_causalPast_iff_exists_Icc.1 hq).1

/-- A point is in its own causal past in `D` exactly when it is in `D`. -/
@[simp]
theorem self_mem_causalPast : p ∈ causalPast κ D p ↔ p ∈ D := by
  refine ⟨fun h ↦ causalPast_subset h, fun hp ↦ mem_causalPast_iff_exists_Icc.2
    ⟨le_rfl, fun _ ↦ p.2, ?_, rfl, rfl⟩⟩
  rw [Icc_self]
  refine ⟨ordConnected_singleton, by rintro _ rfl; exact hp,
    (LipschitzWith.const p.2).locallyLipschitz.locallyLipschitzOn, ?_⟩
  filter_upwards [MeasureTheory.Measure.ae_ne MeasureTheory.volume p.1] with t ht ht'
    using absurd ht' ht

/-- The causal past in `D` is empty exactly for the points outside `D`. -/
@[simp]
theorem causalPast_eq_empty_iff : causalPast κ D p = ∅ ↔ p ∉ D := by
  refine ⟨fun h hp ↦ by simpa [h] using self_mem_causalPast (κ := κ).2 hp,
    fun hp ↦ eq_empty_of_forall_notMem ?_⟩
  rintro q ⟨J, x, hx, -, -⟩
  exact hp (causalPast_subset (hx.apply_fst ▸ hx.mem_causalPast hx.isGreatest.1))

/-- The causal past grows with the set in which the curves run. -/
theorem causalPast_mono (h : D ⊆ D') : causalPast κ D p ⊆ causalPast κ D' p := by
  rintro q ⟨J, x, hx, hq⟩
  exact ⟨J, x, ⟨hx.toIsCausalCurve.mono h, hx.isGreatest, hx.apply_fst⟩, hq⟩

/-- **Transitivity.** The causal past of a point in the causal past of `p` is contained in the
causal past of `p`. -/
theorem causalPast_subset_causalPast (hq : q ∈ causalPast κ D p) :
    causalPast κ D q ⊆ causalPast κ D p := by
  intro r hr
  obtain ⟨hqp, x, hx, hxq, hxp⟩ := mem_causalPast_iff_exists_Icc.1 hq
  obtain ⟨hrq, y, hy, hyr, hyq⟩ := mem_causalPast_iff_exists_Icc.1 hr
  -- Follow `y` up to the time of `q`, and `x` afterwards.
  set z : ℝ → E := fun t ↦ if t ≤ q.1 then y t else x t
  have hzy : EqOn z y (Icc r.1 q.1) := fun t ht ↦ ite_eq_left ht.2
  have hzx : EqOn z x (Icc q.1 p.1) := fun t ht ↦ by
    rcases ht.1.eq_or_lt with rfl | h
    · simp [z, hyq, hxq]
    · exact ite_eq_right h.not_ge
  have hz := (hy.congr hzy).union (hx.congr hzx) (isGreatest_Icc hrq) (isLeast_Icc hqp)
  rw [Icc_union_Icc_eq_Icc hrq hqp] at hz
  exact mem_causalPast_iff_exists_Icc.2 ⟨hrq.trans hqp, z, hz,
    (hzy ⟨le_rfl, hrq⟩).trans hyr, (hzx ⟨hqp, le_rfl⟩).trans hxp⟩

/-! ### Restriction to past-closed subsets -/

/-- **Past-closed restriction of causal pasts.** If `D' ⊆ D` contains the causal past of `p` in `D`,
then this is also the causal past of `p` in `D'`. -/
theorem causalPast_eq_of_subset (h : D' ⊆ D) (hp : causalPast κ D p ⊆ D') :
    causalPast κ D' p = causalPast κ D p := by
  refine (causalPast_mono h).antisymm ?_
  rintro q ⟨J, x, hx, hq⟩
  exact ⟨J, x, ⟨hx.toIsCausalCurve.of_mem fun t ht ↦ hp (hx.mem_causalPast ht), hx.isGreatest,
    hx.apply_fst⟩, hq⟩

/-- **Past-closed restriction of domains of dependence.** If `D' ⊆ D` contains the causal pasts in
`D` of its points, then the points of `D'` which depend on `S` in `D` depend on `S ∩ D'` in `D'`. -/
theorem futureDomainOfDependence_inter_subset (h : D' ⊆ D)
    (hD' : ∀ q ∈ D', causalPast κ D q ⊆ D') :
    futureDomainOfDependence κ D S ∩ D' ⊆ futureDomainOfDependence κ D' (S ∩ D') := by
  rintro p ⟨hp, hpD'⟩
  refine mem_futureDomainOfDependence.2 ⟨hpD', fun J x hx hinext ↦ ?_⟩
  obtain ⟨t, ht, htS⟩ := (mem_futureDomainOfDependence.1 hp).2 J x
    ⟨hx.toIsCausalCurve.mono h, hx.isGreatest, hx.apply_fst⟩
    (isPastInextendible_iff.2 fun J' y hy ↦ isPastInextendible_iff.1 hinext J' y
      ⟨hy.toIsCausalCurve.of_mem fun t ht ↦ hD' p hpD' (hy.mem_causalPast ht), hy.isGreatest,
        hy.apply_fst⟩)
  exact ⟨t, ht, htS, hx.mem t ht⟩

/-! ### Dependence on a subset of the initial slice -/

/-- A past causal curve in a subset of the half-space `[t₀, ∞) × E` which is defined at the time
`t₀` is past-inextendible. -/
theorem IsPastCausalCurve.isPastInextendible_of_left_mem (hD : D ⊆ Ici t₀ ×ˢ univ)
    (hx : IsPastCausalCurve κ D p J x) (ht₀ : t₀ ∈ J) : IsPastInextendible κ D p J x :=
  isPastInextendible_iff.2 fun _ _ hy hJ _ ↦ Subset.antisymm (fun _ ht ↦
    hx.ordConnected.out ht₀ hx.isGreatest.1 ⟨(hD (hy.mem _ ht)).1, hy.isGreatest.2 ht⟩) hJ

/-- Let `D ⊆ [t₀, ∞) × E` and let `p` depend on a subset `S` of the slice at the time `t₀`. Then
every past-inextendible causal curve in `D` ending at `p` is defined on `[t₀, p.1]`, and it starts
in `S`. -/
theorem IsPastInextendible.eq_Icc_and_mem_of_mem_futureDomainOfDependence
    (hinext : IsPastInextendible κ D p J x) (hx : IsPastCausalCurve κ D p J x)
    (hD : D ⊆ Ici t₀ ×ˢ univ) (hS : S ⊆ {t₀} ×ˢ univ) (hp : p ∈ futureDomainOfDependence κ D S) :
    J = Icc t₀ p.1 ∧ (t₀, x t₀) ∈ S := by
  obtain ⟨t, ht, htS⟩ := (mem_futureDomainOfDependence.1 hp).2 J x hx hinext
  obtain rfl : t = t₀ := (hS htS).1
  exact ⟨Subset.antisymm (fun s hs ↦ ⟨(hD (hx.mem s hs)).1, hx.isGreatest.2 hs⟩)
    (hx.ordConnected.out ht hx.isGreatest.1), htS⟩

/-- If `D ⊆ [t₀, ∞) × E` and `p` depends on a subset `S` of the slice at the time `t₀`, then the
causal past of `p` meets this slice only in points of `S`. -/
theorem causalPast_inter_subset (hD : D ⊆ Ici t₀ ×ˢ univ) (hS : S ⊆ {t₀} ×ˢ univ)
    (hp : p ∈ futureDomainOfDependence κ D S) : causalPast κ D p ∩ {t₀} ×ˢ univ ⊆ S := by
  rintro ⟨t, y⟩ ⟨⟨J, x, hx, hq, hxq⟩, ht, -⟩
  obtain rfl : t = t₀ := ht
  obtain rfl : x t = y := hxq
  exact ((hx.isPastInextendible_of_left_mem hD hq).eq_Icc_and_mem_of_mem_futureDomainOfDependence hx
    hD hS hp).2

/-- **Causal pasts are compact.** Let `κ = (c, v)` be a continuous cone field on a locally closed
subset `D` of `[t₀, ∞) × E`, for example a relatively open one, with `E` finite-dimensional. If `p`
lies in the domain of dependence in `D` of a subset of the slice at the time `t₀`, then the causal
past of `p` in `D` is compact. -/
theorem isCompact_causalPast [FiniteDimensional ℝ E] (hDc : IsLocallyClosed D)
    (hD : D ⊆ Ici t₀ ×ˢ univ) (hκ : ContinuousOn κ D) (hS : S ⊆ {t₀} ×ˢ univ)
    (hp : p ∈ futureDomainOfDependence κ D S) : IsCompact (causalPast κ D p) := by
  refine isCompact_iff_isSeqCompact.2 fun q hq ↦ ?_
  choose hqp x hx hxq hxp using fun m ↦ mem_causalPast_iff_exists_Icc.1 (hq m)
  have hq₀ (m : ℕ) : t₀ ≤ (q m).1 := (hD (causalPast_subset (hq m))).1
  -- Along a subsequence the times of the points converge, and the curves have a limit.
  obtain ⟨α, hα, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq fun m ↦
    (⟨hq₀ m, hqp m⟩ : (q m).1 ∈ Icc t₀ p.1)
  obtain ⟨ψ, hψ, J, y, hy, hJ, hconv, hinext⟩ := exists_strictMono_tendsto_of_isPastCausalCurve hDc
    hκ hlim (tendsto_const_nhds (x := p)) (futureDomainOfDependence_subset hp)
    (x := fun m ↦ x (φ m)) fun m ↦ ⟨hx (φ m), isGreatest_Icc (hqp _), hxp _⟩
  have hαJ : α ∈ J := by
    by_contra h
    obtain ⟨rfl, -⟩ := (hinext h).eq_Icc_and_mem_of_mem_futureDomainOfDependence hy hD hS hp
    exact h hα
  refine ⟨(α, y α), hy.mem_causalPast hαJ, φ ∘ ψ, hφ.comp hψ, ?_⟩
  have h := hconv α hαJ (fun m ↦ (q (φ (ψ m))).1) (fun m ↦ ⟨le_rfl, hqp _⟩)
    (hlim.comp hψ.tendsto_atTop)
  simp only [hxq] at h
  exact (hlim.comp hψ.tendsto_atTop).prodMk_nhds h

/-! ### Dilations and translations -/

/-- The preimage of a causal past under `q ↦ k q + b` is contained in the causal past of the
preimages. -/
private theorem preimage_causalPast_subset {k : ℝ} (hk : 0 < k) (b p : ℝ × E) :
    (fun q ↦ k • q + b) ⁻¹' causalPast κ D (k • p + b) ⊆
      causalPast (fun q ↦ κ (k • q + b)) ((fun q ↦ k • q + b) ⁻¹' D) p := by
  rintro q ⟨J, x, hx, hq, hxq⟩
  refine ⟨_, _, hx.comp_smul_add hk b, by simpa using hq, ?_⟩
  simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.snd_add, Prod.smul_snd] at hxq
  rw [hxq, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hk.ne', one_smul]

/-- **Causal pasts are covariant under dilations and translations of spacetime.** The causal past
for the cone field pulled back under `q ↦ k q + b`, `k > 0`, is the preimage of the causal past. -/
theorem causalPast_comp_smul_add {k : ℝ} (hk : 0 < k) (b p : ℝ × E) :
    causalPast (fun q ↦ κ (k • q + b)) ((fun q ↦ k • q + b) ⁻¹' D) p =
      (fun q ↦ k • q + b) ⁻¹' causalPast κ D (k • p + b) := by
  refine Subset.antisymm (fun q hq ↦ ?_) (preimage_causalPast_subset hk b p)
  have hinv (q : ℝ × E) : k • (k⁻¹ • q + -(k⁻¹ • b)) + b = q := by simp [smul_smul, hk.ne']
  have hinv' (q : ℝ × E) : k⁻¹ • (k • q + b) + -(k⁻¹ • b) = q := by simp [smul_smul, hk.ne']
  have h := preimage_causalPast_subset (inv_pos.2 hk) (-(k⁻¹ • b)) (k • p + b)
    (show k • q + b ∈ _ by rwa [mem_preimage, hinv', hinv'])
  simpa only [preimage_preimage, hinv, preimage_id', mem_preimage] using h

/-- **Causal pasts of periodic cone fields.** If the cone field and the set `D` are invariant under
the translation by `b`, then the causal past of `p + b` is the translate of that of `p`. -/
theorem add_mem_causalPast_add_iff {b : ℝ × E} (hκ : ∀ q, κ (q + b) = κ q)
    (hD : ∀ q, q + b ∈ D ↔ q ∈ D) : q + b ∈ causalPast κ D (p + b) ↔ q ∈ causalPast κ D p := by
  have h := causalPast_comp_smul_add (κ := κ) (D := D) one_pos b p
  simp only [one_smul, hκ] at h
  rw [show (· + b) ⁻¹' D = D from ext hD] at h
  rw [h, mem_preimage]

/-! ### Constant cone fields -/

/-- **The causal pasts of a constant cone field.** For a constant cone field `(c₀, v₀)` on the
half-space `[t₀, ∞) × E`, the causal past of `p` is the solid backward cone of points `q` with
`‖(p.2 - q.2) - (p.1 - q.1) v₀‖ ≤ c₀ (p.1 - q.1)` in the half-space. -/
theorem causalPast_const (c₀ : ℝ) (v₀ : E) (t₀ : ℝ) (p : ℝ × E) :
    causalPast (fun _ ↦ (c₀, v₀)) (Ici t₀ ×ˢ univ) p =
      {q | q.1 ∈ Icc t₀ p.1 ∧ ‖p.2 - q.2 - (p.1 - q.1) • v₀‖ ≤ c₀ * (p.1 - q.1)} := by
  ext q
  constructor
  · intro hq
    obtain ⟨hqp, x, hx, hxq, hxp⟩ := mem_causalPast_iff_exists_Icc.1 hq
    refine ⟨⟨(causalPast_subset hq).1, hqp⟩, ?_⟩
    obtain ⟨g, hg, hgx⟩ := exists_dual_vector'' ℝ (p.2 - q.2 - (p.1 - q.1) • v₀)
    have h := hx.apply_sub_le_integral continuousOn_const hg ⟨le_rfl, hqp⟩ ⟨hqp, le_rfl⟩ hqp
    simp only [intervalIntegral.integral_const, hxq, hxp, smul_eq_mul] at h
    simp only [map_sub, map_smul, smul_eq_mul, RCLike.ofReal_real_eq_id, id_eq] at hgx
    linarith
  · rintro ⟨⟨hq₀, hqp⟩, hq⟩
    rcases hqp.eq_or_lt with h | h
    · -- At the time of `p` the cone consists of `p`.
      have : p.2 = q.2 := by simpa [h, sub_eq_zero] using hq
      rw [show q = p from Prod.ext h this.symm, self_mem_causalPast]
      exact ⟨hq₀.trans hqp, mem_univ _⟩
    · -- The segment from `q` to `p` is causal.
      have hpos : 0 < p.1 - q.1 := sub_pos.2 h
      set w : E := (p.1 - q.1)⁻¹ • (p.2 - q.2)
      have hw : (p.1 - q.1) • w = p.2 - q.2 := smul_inv_smul₀ hpos.ne' _
      have hwc : ‖w - v₀‖ ≤ c₀ := by
        refine le_of_mul_le_mul_left ?_ hpos
        rw [mul_comm _ c₀]
        refine le_of_eq_of_le ?_ hq
        rw [← hw, ← smul_sub, norm_smul, Real.norm_of_nonneg hpos.le]
      refine mem_causalPast_iff_exists_Icc.2 ⟨hqp, fun t ↦ q.2 + (t - q.1) • w,
        isCausalCurve_add_smul ordConnected_Icc _ _ _ (fun t ht ↦ ⟨hq₀.trans ht.1, mem_univ _⟩)
          fun _ _ ↦ hwc, by simp, by simp [hw]⟩

end TauCeti.CompressibleEuler
