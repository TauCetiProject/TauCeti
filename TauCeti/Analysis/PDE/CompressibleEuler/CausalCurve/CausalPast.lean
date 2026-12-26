/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.CompressibleEuler.CausalCurve.Limit
public import TauCeti.Analysis.PDE.CompressibleEuler.CausalPast
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Order.Interval.Set.Piecewise
import TauCeti.Topology.Order.Interval.Basic

/-!
# Causal pasts of a sound-cone field: transitivity and compactness

The *causal past* `J⁻_D(p)` of a point `p` in a subset `D` of the spacetime `ℝ × E`, for a cone
field `κ = (c, v)`, is defined in `TauCeti.Analysis.PDE.CompressibleEuler.CausalPast` as the
set of points of the past causal curves in `D` ending at `p`. The curves have to stay in `D`, so
`J⁻_D(p)` is in general smaller than the intersection of `D` with the causal past in a larger set.

## Main results

* `TauCeti.CompressibleEuler.causalPast_subset_causalPast`: transitivity.
* `TauCeti.CompressibleEuler.causalPast_mono_cone`: causal pasts grow with the cones.
* `TauCeti.CompressibleEuler.causalPast_eq_of_subset` and
  `TauCeti.CompressibleEuler.futureDomainOfDependence_inter_subset`: restriction to a subset which
  contains the causal pasts of its points.
* `TauCeti.CompressibleEuler.isCompact_causalPast`: let `E` be finite-dimensional, `D` a locally
  closed subset of the half-space `[t₀, ∞) × E`, and `κ` continuous on `D`. If `p` lies in the
  domain of dependence in `D` of a subset of the slice at the time `t₀`, then `J⁻_D(p)` is compact.
* `TauCeti.CompressibleEuler.exists_causalPast_add_subset`: in the same setting, the causal pasts of
  `p` for the wider cone fields `(c + ε, v)` lie in any given neighbourhood of `J⁻_D(p)` for small
  `ε > 0`.
* `TauCeti.CompressibleEuler.causalPast_const`: the causal pasts of a constant cone field on a
  half-space.

## References

* Ettore Minguzzi, *Lorentzian causality theory*, Living Rev. Relativ. 22 (2019), §2.11: limit curve
  theorems, which give the compactness of causal pasts in the classical setting.
* Ettore Minguzzi, *Causality theory for closed cone structures with applications*, Rev. Math. Phys.
  31 (2019) (arXiv:1709.06494), Definition 2.17: domains of dependence for cone structures.
-/

public section

open Set Filter Topology Metric

namespace TauCeti.CompressibleEuler

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {κ κ' : ℝ × E → ℝ × E} {D D' S : Set (ℝ × E)} {p q : ℝ × E} {J : Set ℝ} {x : ℝ → E} {t₀ : ℝ}

/-- The points of a past causal curve ending at `p` lie in the causal past of `p`. -/
theorem IsPastCausalCurve.mem_causalPast (hx : IsPastCausalCurve κ D p J x) {t : ℝ} (ht : t ∈ J) :
    (t, x t) ∈ causalPast κ D p := CompressibleEuler.mem_causalPast.2 ⟨J, x, hx, ht, rfl⟩

/-- A point `q` is in the causal past of `p` exactly when a causal curve on the time interval from
`q` to `p` joins them. -/
theorem mem_causalPast_iff_exists_Icc : q ∈ causalPast κ D p ↔ q.1 ≤ p.1 ∧
    ∃ x : ℝ → E, IsCausalCurve κ D (Icc q.1 p.1) x ∧ x q.1 = q.2 ∧ x p.1 = p.2 := by
  rw [mem_causalPast_iff_Icc]
  exact ⟨fun ⟨x, hx, hxq⟩ ↦ ⟨hx.isGreatest.1.1, x, hx.toIsCausalCurve, hxq, hx.apply_fst⟩,
    fun ⟨hqp, x, hx, hxq, hxp⟩ ↦ ⟨x, ⟨hx, isGreatest_Icc hqp, hxp⟩, hxq⟩⟩

/-- The points of the causal past of `p` are not later than `p`. -/
theorem fst_le_of_mem_causalPast (hq : q ∈ causalPast κ D p) : q.1 ≤ p.1 :=
  (mem_causalPast_iff_exists_Icc.1 hq).1

/-- The causal past in `D` is empty exactly for the points outside `D`. -/
@[simp]
theorem causalPast_eq_empty_iff : causalPast κ D p = ∅ ↔ p ∉ D := by
  refine ⟨fun h hp ↦ by simpa [h] using self_mem_causalPast (κ := κ).2 hp,
    fun hp ↦ eq_empty_of_forall_notMem ?_⟩
  intro q hq
  obtain ⟨J, x, hx, -, -⟩ := mem_causalPast.1 hq
  exact hp (causalPast_subset (hx.apply_fst ▸ hx.mem_causalPast hx.isGreatest.1))

/-- The causal past grows with the set in which the curves run. -/
theorem causalPast_mono (h : D ⊆ D') : causalPast κ D p ⊆ causalPast κ D' p := by
  intro q hq
  obtain ⟨J, x, hx, hq⟩ := mem_causalPast.1 hq
  exact mem_causalPast.2 ⟨J, x, hx.mono h (eqOn_refl _ _), hq⟩

/-- The causal past grows with the cones: the cone `(c', v')` contains the cone `(c, v)` when
`c + ‖v - v'‖ ≤ c'`. -/
theorem causalPast_mono_cone {κ' : ℝ × E → ℝ × E}
    (h : ∀ q ∈ D, (κ q).1 + ‖(κ q).2 - (κ' q).2‖ ≤ (κ' q).1) :
    causalPast κ D p ⊆ causalPast κ' D p := by
  intro q hq
  obtain ⟨J, x, hx, hq⟩ := mem_causalPast.1 hq
  exact mem_causalPast.2 ⟨J, x, ⟨hx.toIsCausalCurve.mono_cone h, hx.isGreatest, hx.apply_fst⟩, hq⟩

/-- The causal past in `D` only depends on the values of the cone field on `D`. -/
theorem causalPast_congr (h : EqOn κ κ' D) : causalPast κ D p = causalPast κ' D p := by
  ext q
  simp only [mem_causalPast, isPastCausalCurve_congr h]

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
  have hzx : EqOn z x (Icc q.1 p.1) :=
    (eqOn_ite_le_Ici (hyq.trans hxq.symm)).mono Icc_subset_Ici_self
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
  intro q hq
  obtain ⟨J, x, hx, hq⟩ := mem_causalPast.1 hq
  exact mem_causalPast.2 ⟨J, x, ⟨hx.toIsCausalCurve.of_mem fun t ht ↦ hp (hx.mem_causalPast ht),
    hx.isGreatest, hx.apply_fst⟩, hq⟩

/-- **Past-closed restriction of domains of dependence.** If `D' ⊆ D` contains the causal pasts in
`D` of its points, then the points of `D'` which depend on `S` in `D` depend on `S ∩ D'` in `D'`. -/
theorem futureDomainOfDependence_inter_subset (h : D' ⊆ D)
    (hD' : ∀ q ∈ D', causalPast κ D q ⊆ D') :
    futureDomainOfDependence κ D S ∩ D' ⊆ futureDomainOfDependence κ D' (S ∩ D') := by
  rintro p ⟨hp, hpD'⟩
  refine mem_futureDomainOfDependence.2 ⟨hpD', fun J x hx hinext ↦ ?_⟩
  obtain ⟨t, ht, htS⟩ := (mem_futureDomainOfDependence.1 hp).2 J x
    (hx.mono h (eqOn_refl _ _))
    (isPastInextendible_iff.2 fun J' y hy ↦ isPastInextendible_iff.1 hinext J' y
      ⟨hy.toIsCausalCurve.of_mem fun t ht ↦ hD' p hpD' (hy.mem_causalPast ht), hy.isGreatest,
        hy.apply_fst⟩)
  exact ⟨t, ht, htS, hx.mem t ht⟩

/-! ### Dependence on a subset of the initial slice -/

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

omit [NormedSpace ℝ E] in
/-- A curve on `[a, b]` in a closed set `Z`, ending in `K` and starting outside the closed
`r`-thickening of `K`, has a last entry time `σ` into that thickening: from `σ` on it stays in the
thickening and in `Z`, and at `σ` it is not in the open `r`-thickening of `K`. -/
private theorem exists_last_entry_cthickening {K Z : Set (ℝ × E)} (hZ : IsClosed Z) {r a b : ℝ}
    (hab : a ≤ b) (hx : ContinuousOn x (Icc a b)) (hxZ : ∀ t ∈ Icc a b, (t, x t) ∈ Z)
    (hb : (b, x b) ∈ K) (ha : (a, x a) ∉ cthickening r K) :
    ∃ σ ∈ Icc a b, (∀ t ∈ Icc σ b, (t, x t) ∈ cthickening r K ∩ Z) ∧
      (σ, x σ) ∉ thickening r K := by
  obtain ⟨σ, hσI, hσC, -, hσ⟩ := (isClosed_cthickening.inter hZ).exists_last_entry
    (γ := fun t ↦ (t, x t)) (continuousOn_id.prodMk hx) hab
    ⟨self_subset_cthickening _ hb, hxZ b ⟨hab, le_rfl⟩⟩
  refine ⟨σ, hσI, hσC, fun hmem ↦ ?_⟩
  rcases hσI.1.eq_or_lt with h | h
  · exact ha (h ▸ (hσC σ ⟨le_rfl, hσI.2⟩).1)
  · refine hσ h (mem_nhdsWithin.2 ⟨_, isOpen_thickening, hmem, ?_⟩)
    rintro z ⟨hz, t, ht, rfl⟩
    exact ⟨thickening_subset_cthickening _ _ hz, hxZ t ht⟩

/-- **Causal pasts for slightly wider cones.** Let `κ = (c, v)` be a continuous cone field on a
locally closed subset `D` of `[t₀, ∞) × E`, with `E` finite-dimensional, and let `p` lie in the
domain of dependence in `D` of a subset of the slice at the time `t₀`. Then every neighbourhood of
the causal past of `p` contains the causal past of `p` for the wider cone field `(c + ε, v)`, once
`ε > 0` is small enough. -/
theorem exists_causalPast_add_subset [FiniteDimensional ℝ E] (hDc : IsLocallyClosed D)
    (hD : D ⊆ Ici t₀ ×ˢ univ) (hκ : ContinuousOn κ D) (hS : S ⊆ {t₀} ×ˢ univ)
    (hp : p ∈ futureDomainOfDependence κ D S) {N : Set (ℝ × E)}
    (hN : N ∈ 𝓝ˢ (causalPast κ D p)) : ∃ ε > 0, causalPast (fun q ↦ κ q + (ε, 0)) D p ⊆ N := by
  have := FiniteDimensional.proper ℝ E
  have hK := isCompact_causalPast hDc hD hκ hS hp
  have hpD : p ∈ D := futureDomainOfDependence_subset hp
  obtain ⟨U, Z, hU, hZ, hDUZ⟩ := hDc
  -- A compact neighbourhood `C` of the causal past within `D`, contained in `N`.
  obtain ⟨r, hr, hrK⟩ := hK.exists_cthickening_subset_open (hU.inter isOpen_interior)
    (subset_inter (fun q hq ↦ (hDUZ ▸ causalPast_subset hq).1)
      (subset_interior_iff_mem_nhdsSet.2 hN))
  set C := cthickening r (causalPast κ D p) ∩ Z
  have hC : IsCompact C := hK.cthickening.inter_right hZ
  have hCD : C ⊆ D := fun q hq ↦ hDUZ ▸ ⟨(hrK hq.1).1, hq.2⟩
  by_contra! hcon
  -- Points `q m ∉ N` on past causal curves `x m` of the cone fields `(c + ε m, v)`, `ε m → 0`,
  -- which stay in `C` from a time `σ m` on, at which they are outside the `r`-thickening.
  set ε : ℕ → ℝ := fun m ↦ 1 / (m + 1)
  have hε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose q hq hqN using fun m ↦ not_subset.1 (hcon (ε m) Nat.one_div_pos_of_nat)
  choose hqp x hx hxq hxp using fun m ↦ mem_causalPast_iff_exists_Icc.1 (hq m)
  choose σ hσI hσC hσout using fun m ↦ exists_last_entry_cthickening
    (K := causalPast κ D p) (r := r) hZ (hqp m)
    (hx m).continuousOn (fun t ht ↦ (hDUZ ▸ (hx m).mem t ht).2)
    (by simpa only [hxp m, Prod.mk.eta] using self_mem_causalPast.2 hpD)
    (by simpa only [hxq m, Prod.mk.eta] using fun h ↦ hqN m (interior_subset (hrK h).2))
  -- Along a subsequence the curves converge to a past causal curve `y` of `κ` in `C`.
  obtain ⟨α, hα, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq fun m ↦
    (⟨(hD ((hx m).mem _ (hσI m))).1, (hσI m).2⟩ : σ m ∈ Icc t₀ p.1)
  obtain ⟨ψ, hψ, J, y, hy, hJ, hconv, hinext⟩ := exists_strictMono_tendsto_of_isPastCausalCurve_add
    hC (hκ.mono hCD) (hε.comp hφ.tendsto_atTop) hlim
    ⟨self_subset_cthickening _ (self_mem_causalPast.2 hpD), (hDUZ ▸ hpD).2⟩
    (x := fun m ↦ x (φ m)) fun m ↦ ⟨(hx (φ m)).restrict ordConnected_Icc
      (Icc_subset_Icc_left (hσI _).1) (hσC _) fun _ _ ↦ rfl, isGreatest_Icc (hσI _).2, hxp _⟩
  have hyD : IsPastCausalCurve κ D p J y := hy.mono hCD (eqOn_refl _ _)
  by_cases hαJ : α ∈ J
  · -- The points at the times `σ m` converge to a point of the causal past, which they avoid
    -- the `r`-thickening of.
    have hσψ := hlim.comp hψ.tendsto_atTop
    have h := hconv α hαJ (fun m ↦ σ (φ (ψ m))) (fun m ↦ ⟨le_rfl, (hσI _).2⟩) hσψ
    exact isOpen_thickening.isClosed_compl.mem_of_tendsto (hσψ.prodMk_nhds h)
      (.of_forall fun m ↦ hσout _) (self_subset_thickening hr _ (hyD.mem_causalPast hαJ))
  · -- A past-inextendible extension of `y` in `D` is defined on `[t₀, p.1]`, and on `[α, p.1]`
    -- it extends `y` within `C`.
    obtain ⟨J', z, hJJ', hzy, hz, hzinext⟩ := hyD.exists_isPastInextendible
    obtain ⟨rfl, -⟩ := hzinext.eq_Icc_and_mem_of_mem_futureDomainOfDependence hz hD hS hp
    have hsub : Icc α p.1 ⊆ Icc t₀ p.1 := Icc_subset_Icc_left hα.1
    have hzC : IsPastCausalCurve κ C p (Icc α p.1) z :=
      hz.restrict ordConnected_Icc hsub ⟨hα.2, le_rfl⟩ (fun t ht ↦ ⟨self_subset_cthickening _
        (hz.mem_causalPast (hsub ht)), (hDUZ ▸ hz.mem t (hsub ht)).2⟩) fun _ _ ↦ rfl
    exact hαJ (isPastInextendible_iff.1 (hinext hαJ) _ _ hzC hJ hzy ▸ left_mem_Icc.2 hα.2)

/-! ### Dilations and translations -/

/-- The preimage of a causal past under `q ↦ k q + b` is contained in the causal past of the
preimages. -/
private theorem preimage_causalPast_subset {k : ℝ} (hk : 0 < k) (b p : ℝ × E) :
    (fun q ↦ k • q + b) ⁻¹' causalPast κ D (k • p + b) ⊆
      causalPast (fun q ↦ κ (k • q + b)) ((fun q ↦ k • q + b) ⁻¹' D) p := by
  intro q hq
  obtain ⟨J, x, hx, hq, hxq⟩ := mem_causalPast.1 hq
  refine mem_causalPast.2 ⟨_, _, hx.comp_smul_add hk b, by simpa using hq, ?_⟩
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

/-- **Causal pasts of periodic cone fields.** If the set `D` and the cone field on `D` are invariant
under the translation by `b`, then the causal past of `p + b` is the translate of that of `p`. -/
theorem add_mem_causalPast_add_iff {b : ℝ × E} (hκ : ∀ q ∈ D, κ (q + b) = κ q)
    (hD : ∀ q, q + b ∈ D ↔ q ∈ D) : q + b ∈ causalPast κ D (p + b) ↔ q ∈ causalPast κ D p := by
  have h := causalPast_comp_smul_add (κ := κ) (D := D) one_pos b p
  simp only [one_smul] at h
  rw [show (· + b) ⁻¹' D = D from ext hD, causalPast_congr hκ] at h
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
