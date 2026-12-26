/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.CompressibleEuler.CausalCurve.Limit
public import TauCeti.Analysis.PDE.CompressibleEuler.CausalPast
public import Mathlib.Topology.Semicontinuity.Hemicontinuity
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Order.Interval.Set.Piecewise

/-!
# Causal pasts of a sound-cone field: transitivity and compactness

The *causal past* `J⁻_D(p)` of a point `p` in a subset `D` of the spacetime `ℝ × E`, for a cone
field `κ = (c, v)`, is defined in `TauCeti.Analysis.PDE.CompressibleEuler.CausalPast` as the
set of points of the past causal curves in `D` ending at `p`. The curves have to stay in `D`, so
`J⁻_D(p)` is in general smaller than the intersection of `D` with the causal past in a larger set.

## Main results

* `TauCeti.CompressibleEuler.IsPastCausalCurve.exists_extension_of_mem_causalPast` and
  `TauCeti.CompressibleEuler.causalPast_subset_causalPast`: concatenation of causal curves, and
  transitivity.
* `TauCeti.CompressibleEuler.causalPast_mono_cone`: causal pasts grow with the cones.
* `TauCeti.CompressibleEuler.causalPast_eq_of_subset` and
  `TauCeti.CompressibleEuler.futureDomainOfDependence_inter_subset`: restriction to a subset which
  contains the causal pasts of its points.
* `TauCeti.CompressibleEuler.isCompact_causalPast`: let `E` be finite-dimensional, `D` a locally
  closed subset of the half-space `[t₀, ∞) × E`, and `κ` continuous on `D`. If `p` lies in the
  domain of dependence in `D` of a subset of the slice at the time `t₀`, then `J⁻_D(p)` is compact.
* `TauCeti.CompressibleEuler.tendsto_subseq_of_mem_causalPast_add`: in the same setting, points of
  the causal pasts of `p' m` for the cone fields `(c + ε m, v)`, with `p' m → p` and `ε m → 0`,
  subconverge to a point of `J⁻_D(p)`.
* `TauCeti.CompressibleEuler.upperHemicontinuousAt_causalPast_add` and
  `TauCeti.CompressibleEuler.upperHemicontinuousAt_causalPast`: in the same setting, every
  neighbourhood of `J⁻_D(p)` contains the causal pasts of the points near `p`, also for the cone
  fields `(c + ε, v)` with `ε` near `0`.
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
  exact mem_causalPast.2 ⟨J, x, hx.mono_cone h, hq⟩

/-- The causal past in `D` only depends on the values of the cone field on `D`. -/
theorem causalPast_congr (h : EqOn κ κ' D) : causalPast κ D p = causalPast κ' D p := by
  ext q
  simp only [mem_causalPast, isPastCausalCurve_congr h]

/-- **Concatenation.** A past causal curve ending at a point `q` of the causal past of `p` is the
part up to the time of `q` of a past causal curve ending at `p`. -/
theorem IsPastCausalCurve.exists_extension_of_mem_causalPast (hx : IsPastCausalCurve κ D q J x)
    (hq : q ∈ causalPast κ D p) :
    ∃ y, IsPastCausalCurve κ D p (J ∪ Icc q.1 p.1) y ∧ EqOn y x J := by
  obtain ⟨hqp, z, hz, hzq, hzp⟩ := mem_causalPast_iff_exists_Icc.1 hq
  -- Follow `x` up to the time of `q`, and `z` afterwards.
  set y : ℝ → E := fun t ↦ if t ≤ q.1 then x t else z t
  have hyx : EqOn y x J := fun t ht ↦ ite_eq_left (hx.isGreatest.2 ht)
  have hyz : EqOn y z (Icc q.1 p.1) :=
    (eqOn_ite_le_Ici (hx.apply_fst.trans hzq.symm)).mono Icc_subset_Ici_self
  exact ⟨y, ⟨(hx.toIsCausalCurve.congr hyx).union (hz.congr hyz) hx.isGreatest (isLeast_Icc hqp),
    ⟨.inr ⟨hqp, le_rfl⟩, fun t ht ↦ ht.elim (fun h ↦ (hx.isGreatest.2 h).trans hqp) (·.2)⟩,
    (hyz ⟨hqp, le_rfl⟩).trans hzp⟩, hyx⟩

/-- **Transitivity.** The causal past of a point in the causal past of `p` is contained in the
causal past of `p`. -/
theorem causalPast_subset_causalPast (hq : q ∈ causalPast κ D p) :
    causalPast κ D q ⊆ causalPast κ D p := by
  intro r hr
  obtain ⟨J, x, hx, hrJ, hxr⟩ := mem_causalPast.1 hr
  obtain ⟨y, hy, hyx⟩ := hx.exists_extension_of_mem_causalPast hq
  exact mem_causalPast.2 ⟨_, y, hy, .inl hrJ, (hyx hrJ).trans hxr⟩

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

/-- If `p` depends on a subset of the slice at the time `t₀`, then the causal past of `p` contains a
point at every time from `t₀` to the time of `p`. -/
theorem exists_mem_causalPast_fst_eq (hS : S ⊆ {t₀} ×ˢ univ)
    (hp : p ∈ futureDomainOfDependence κ D S) {t : ℝ} (ht : t ∈ Icc t₀ p.1) :
    ∃ q ∈ causalPast κ D p, q.1 = t := by
  obtain ⟨J, x, hx, -⟩ := mem_causalPast.1
    (self_mem_causalPast (κ := κ).2 (futureDomainOfDependence_subset hp))
  obtain ⟨J', y, -, -, hy, hinext⟩ := hx.exists_isPastInextendible
  obtain ⟨s, hs, hsS⟩ := (mem_futureDomainOfDependence.1 hp).2 J' y hy hinext
  obtain rfl : s = t₀ := (hS hsS).1
  exact ⟨(t, y t), hy.mem_causalPast (hy.ordConnected.out hs hy.isGreatest.1 ht), rfl⟩

/-- **Limits of points of causal pasts for shrinking cones.** Let `κ = (c, v)` be a continuous cone
field on a locally closed subset `D` of `[t₀, ∞) × E`, with `E` finite-dimensional, and let `p` lie
in the domain of dependence in `D` of a subset of the slice at the time `t₀`. If `ε m → 0`,
`p' m → p`, and every `q m` lies in the causal past of `p' m` for the cone field `(c + ε m, v)`,
then a subsequence of `q` converges to a point of the causal past of `p` for `κ`. -/
theorem tendsto_subseq_of_mem_causalPast_add [FiniteDimensional ℝ E] (hDc : IsLocallyClosed D)
    (hD : D ⊆ Ici t₀ ×ˢ univ) (hκ : ContinuousOn κ D) (hS : S ⊆ {t₀} ×ˢ univ)
    (hp : p ∈ futureDomainOfDependence κ D S) {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    {p' q : ℕ → ℝ × E} (hp' : Tendsto p' atTop (𝓝 p))
    (hq : ∀ m, q m ∈ causalPast (fun z ↦ κ z + (ε m, 0)) D (p' m)) :
    ∃ q' ∈ causalPast κ D p, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (q ∘ φ) atTop (𝓝 q') := by
  choose hqp x hx hxq hxp using fun m ↦ mem_causalPast_iff_exists_Icc.1 (hq m)
  have hq₀ (m : ℕ) : t₀ ≤ (q m).1 := (hD (causalPast_subset (hq m))).1
  -- Along a subsequence the times of the points converge, and the curves have a limit `y` which
  -- reaches the limit time, since otherwise it would be past-inextendible.
  obtain ⟨M, hM⟩ := hp'.fst_nhds.bddAbove_range
  obtain ⟨α, hα, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq fun m ↦
    (⟨hq₀ m, (hqp m).trans (hM (mem_range_self m))⟩ : (q m).1 ∈ Icc t₀ M)
  have hαp : α ≤ p.1 := le_of_tendsto_of_tendsto' hlim (hp'.fst_nhds.comp hφ.tendsto_atTop)
    fun m ↦ hqp (φ m)
  obtain ⟨ψ, hψ, J, y, hy, hJ, hconv, hinext⟩ := exists_strictMono_tendsto_of_isPastCausalCurve_add
    hDc hκ (hε.comp hφ.tendsto_atTop) hlim (hp'.comp hφ.tendsto_atTop)
    (futureDomainOfDependence_subset hp) (x := fun m ↦ x (φ m))
    fun m ↦ ⟨hx (φ m), isGreatest_Icc (hqp _), hxp _⟩
  have hαJ : α ∈ J := by
    by_contra h
    obtain ⟨rfl, -⟩ := (hinext h).eq_Icc_and_mem_of_mem_futureDomainOfDependence hy hD hS hp
    exact h ⟨hα.1, hαp⟩
  refine ⟨(α, y α), hy.mem_causalPast hαJ, φ ∘ ψ, hφ.comp hψ, ?_⟩
  have h := hconv α hαJ (fun m ↦ (q (φ (ψ m))).1) (fun m ↦ ⟨le_rfl, hqp _⟩)
    (hlim.comp hψ.tendsto_atTop)
  simp only [hxq] at h
  exact (hlim.comp hψ.tendsto_atTop).prodMk_nhds h

/-- **Causal pasts are compact.** Let `κ = (c, v)` be a continuous cone field on a locally closed
subset `D` of `[t₀, ∞) × E`, for example a relatively open one, with `E` finite-dimensional. If `p`
lies in the domain of dependence in `D` of a subset of the slice at the time `t₀`, then the causal
past of `p` in `D` is compact. -/
theorem isCompact_causalPast [FiniteDimensional ℝ E] (hDc : IsLocallyClosed D)
    (hD : D ⊆ Ici t₀ ×ˢ univ) (hκ : ContinuousOn κ D) (hS : S ⊆ {t₀} ×ˢ univ)
    (hp : p ∈ futureDomainOfDependence κ D S) : IsCompact (causalPast κ D p) :=
  isCompact_iff_isSeqCompact.2 fun q hq ↦ tendsto_subseq_of_mem_causalPast_add hDc hD hκ hS hp
    (tendsto_const_nhds (x := 0)) tendsto_const_nhds fun m ↦ by
      simpa only [Prod.mk_zero_zero, add_zero] using hq m

/-- **Upper semicontinuity of causal pasts, in the point and in the cones.** Let `κ = (c, v)` be a
continuous cone field on a locally closed subset `D` of `[t₀, ∞) × E`, with `E` finite-dimensional,
and let `p` lie in the domain of dependence in `D` of a subset of the slice at the time `t₀`. Then
every neighbourhood of the causal past of `p` contains the causal past of `p'` for the cone field
`(c + ε, v)`, for all `(ε, p')` near `(0, p)`. -/
theorem upperHemicontinuousAt_causalPast_add [FiniteDimensional ℝ E] (hDc : IsLocallyClosed D)
    (hD : D ⊆ Ici t₀ ×ˢ univ) (hκ : ContinuousOn κ D) (hS : S ⊆ {t₀} ×ˢ univ)
    (hp : p ∈ futureDomainOfDependence κ D S) :
    UpperHemicontinuousAt
      (fun r : ℝ × (ℝ × E) ↦ causalPast (fun q ↦ κ q + (r.1, 0)) D r.2) (0, p) := by
  refine .of_forall_isOpen fun N hN hpN ↦ ?_
  simp only [Prod.mk_zero_zero, add_zero] at hpN
  by_contra hcon
  -- Points `q m ∉ N` of the causal pasts of `p' m → p` for the cone fields `(c + ε m, v)`,
  -- `ε m → 0`, have a subsequence converging to a point of the causal past of `p`.
  obtain ⟨r, hr, hrN⟩ := exists_seq_forall_of_frequently (not_eventually.1 hcon)
  choose q hq hqN using fun m ↦ not_subset.1 (hrN m)
  obtain ⟨q', hq', φ, -, hφ⟩ := tendsto_subseq_of_mem_causalPast_add hDc hD hκ hS hp
    hr.fst_nhds hr.snd_nhds hq
  obtain ⟨m, hm⟩ := (hφ.eventually (hN.mem_nhds (hpN hq'))).exists
  exact hqN _ hm

/-- **Upper semicontinuity of causal pasts.** Let `κ` be a continuous cone field on a locally closed
subset `D` of `[t₀, ∞) × E`, with `E` finite-dimensional, and let `p` lie in the domain of
dependence in `D` of a subset of the slice at the time `t₀`. Then every neighbourhood of the causal
past of `p` contains the causal pasts of the points near `p`. -/
theorem upperHemicontinuousAt_causalPast [FiniteDimensional ℝ E] (hDc : IsLocallyClosed D)
    (hD : D ⊆ Ici t₀ ×ˢ univ) (hκ : ContinuousOn κ D) (hS : S ⊆ {t₀} ×ˢ univ)
    (hp : p ∈ futureDomainOfDependence κ D S) : UpperHemicontinuousAt (causalPast κ D) p := by
  have h := (upperHemicontinuousAt_causalPast_add hDc hD hκ hS hp).comp
    (g := fun q ↦ ((0 : ℝ), q)) (by fun_prop)
  simpa only [Function.comp_def, Prod.mk_zero_zero, add_zero] using h

/-- **Causal pasts for slightly wider cones.** In the setting of
`upperHemicontinuousAt_causalPast_add`, every neighbourhood of the causal past of `p` contains the
causal past of `p` for the wider cone field `(c + ε, v)`, for some `ε > 0`. -/
theorem exists_causalPast_add_subset [FiniteDimensional ℝ E] (hDc : IsLocallyClosed D)
    (hD : D ⊆ Ici t₀ ×ˢ univ) (hκ : ContinuousOn κ D) (hS : S ⊆ {t₀} ×ˢ univ)
    (hp : p ∈ futureDomainOfDependence κ D S) {N : Set (ℝ × E)}
    (hN : N ∈ 𝓝ˢ (causalPast κ D p)) : ∃ ε > 0, causalPast (fun q ↦ κ q + (ε, 0)) D p ⊆ N := by
  have h : ∀ᶠ ε : ℝ in 𝓝 0, N ∈ 𝓝ˢ (causalPast (fun q ↦ κ q + (ε, 0)) D p) :=
    (upperHemicontinuousAt_causalPast_add hDc hD hκ hS hp).comp (g := fun ε : ℝ ↦ (ε, p))
      (by fun_prop) N (by simpa only [Function.comp_def, Prod.mk_zero_zero, add_zero] using hN)
  obtain ⟨ε, hεN, hε⟩ := ((h.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  exact ⟨ε, hε, subset_of_mem_nhdsSet hεN⟩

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
