/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.CompressibleEuler.CausalCurve.CausalPast
public import TauCeti.Analysis.PDE.HalfSpaceDomain
public import TauCeti.Analysis.PDE.SymmetricHyperbolic.LocalUniqueness
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Uniqueness on domains of dependence for quasilinear symmetric hyperbolic systems

Fix a quasilinear symmetric hyperbolic system and a continuous map `κ` assigning to each admissible
state `U` a round cone `κ U = (c, w)` that dominates the system at `U`. A classical solution `U₁`
on a half-space domain `D ⊆ [t₀, ∞) × ℝⁿ` has the cone field `κ ∘ U₁`, with its causal pasts
`J⁻_D(p)` and future domains of dependence `D⁺_D(S)`. If a second classical solution `U₂` on a
half-space domain `O` agrees with `U₁` on an open set `S` of initial points, then the two agree on
the causal past `J⁻_D(p)` of every point `p ∈ D⁺_D({t₀} × S)` whose causal past lies in `O`
(`TauCeti.QuasilinearSystem.eqOn_causalPast`). Only the cones of `U₁` enter.

The proof sweeps through `J⁻_D(p)` in time steps of a fixed length `h`, applying local uniqueness
on lenses (`TauCeti.QuasilinearSystem.eqOn_lens_periodizedMovingCone`) to a moving cone below
each point `q` of the causal past of `p` for the slightly wider cone field `(c + ε, w)`. The moving
cone has the velocity `w(q)` and the speed `c(q) + ε / 4`; by uniform continuity of the cone field
near `J⁻_D(p)` it dominates the system on its lens, and its base lies in the wider causal past of
`q`, hence in that of `p`, where the two solutions agree by the previous step. The wider causal past
is contained in any given neighbourhood of `J⁻_D(p)` once `ε` is small
(`TauCeti.CompressibleEuler.exists_causalPast_add_subset`); a neighbourhood contained in `D ∩ O`
whose initial slice lies in `S` serves.

## Main results

* `TauCeti.QuasilinearSystem.eqOn_causalPast`: uniqueness on causal pasts of points of the domain
  of dependence.
* `TauCeti.QuasilinearSystem.eqOn_futureDomainOfDependence`: the domain-of-dependence form, for a
  second solution defined on a larger domain.
* `TauCeti.QuasilinearSystem.eqOn_slab`: uniqueness on a slab `[t₀, t₁) × ℝⁿ`, for one solution
  whose cone field is bounded on `[t₀, t₂] × ℝⁿ` for every `t₂ < t₁`.

## References

* A. Majda, *Compressible Fluid Flow and Systems of Conservation Laws in Several Space
  Variables*, Springer (1984), Chapter 2, §2.1, the energy method, whose localised form is used
  here.
-/

public section

open Filter Metric Set Topology
open TauCeti.CompressibleEuler

namespace TauCeti

namespace QuasilinearSystem

variable {n N : ℕ} {Q : QuasilinearSystem n N}
  {κ : EuclideanSpace ℝ (Fin N) → ℝ × EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
  {D O : Set (ℝ × EuclideanSpace ℝ (Fin n))}
  {U₁ U₂ : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)}

/-- **Sweep in time steps.** A property holds on a set `K` of events at times `≥ t₀` if it holds at
those at the time `t₀`, and holds at `q ∈ K` whenever it holds at the events of `K` up to some time
`τ ∈ [t₀, q.1)` with `q.1 - τ ≤ h`, for a fixed `h > 0`. -/
private theorem forall_of_forall_le_sub {E : Type*} {K : Set (ℝ × E)} {P : ℝ × E → Prop}
    {h : ℝ} (hh : 0 < h) (hK : ∀ q ∈ K, t₀ ≤ q.1) (h₀ : ∀ q ∈ K, q.1 = t₀ → P q)
    (hstep : ∀ q ∈ K, ∀ τ, t₀ ≤ τ → τ < q.1 → q.1 - τ ≤ h → (∀ z ∈ K, z.1 ≤ τ → P z) → P q) :
    ∀ q ∈ K, P q := by
  have key (k : ℕ) : ∀ q ∈ K, q.1 ≤ t₀ + k * h → P q := by
    induction k with
    | zero => exact fun q hq hqt ↦ h₀ q hq (le_antisymm (by simpa using hqt) (hK q hq))
    | succ k ih =>
      intro q hq hqt
      by_cases hqk : q.1 ≤ t₀ + k * h
      · exact ih q hq hqk
      push_cast at hqt
      exact hstep q hq _ (le_add_of_nonneg_right (by positivity)) (not_le.1 hqk) (by linarith) ih
  intro q hq
  obtain ⟨k, hk⟩ := exists_nat_ge ((q.1 - t₀) / h)
  refine key k q hq ?_
  rw [div_le_iff₀ hh] at hk
  linarith

/-- A set `K` inside two half-space domains `D` and `O` over the time `t₀`, whose events at the time
`t₀` lie above an open set `S`, lies in an open set `W` whose events at times `≥ t₀` lie in `D` and
in `O`, and above `S` at the time `t₀`. -/
private theorem exists_isOpen_superset {E : Type*} [TopologicalSpace E] {D O K : Set (ℝ × E)}
    {S : Set E} (hD : IsHalfSpaceDomain t₀ D) (hO : IsHalfSpaceDomain t₀ O) (hS : IsOpen S)
    (hK : K ⊆ D ∩ O) (hKS : ∀ q ∈ K, q.1 = t₀ → q.2 ∈ S) :
    ∃ W, IsOpen W ∧ K ⊆ W ∧ ∀ z ∈ W, t₀ ≤ z.1 → z ∈ D ∧ z ∈ O ∧ (z.1 = t₀ → z.2 ∈ S) := by
  obtain ⟨WD, hWD, rfl⟩ := isHalfSpaceDomain_def.1 hD
  obtain ⟨WO, hWO, rfl⟩ := isHalfSpaceDomain_def.1 hO
  refine ⟨WD ∩ WO ∩ ({q | q.1 ≠ t₀} ∪ Prod.snd ⁻¹' S), (hWD.inter hWO).inter
    ((isOpen_ne_fun continuous_fst continuous_const).union (hS.preimage continuous_snd)),
    fun q hq ↦ ⟨⟨(hK hq).1.1, (hK hq).2.1⟩, ?_⟩, fun z hz ht ↦
    ⟨⟨hz.1.1, ht, mem_univ _⟩, ⟨hz.1.2, ht, mem_univ _⟩, fun h ↦ hz.2.resolve_left (· h)⟩⟩
  by_cases hq₀ : q.1 = t₀
  · exact .inr (hKS q hq hq₀)
  · exact .inl hq₀

/-- **A uniform time step.** Let the cone field `κ'` be continuous on a compact set `C`, and let
the points of `H` within the distance `r > 0` of a point of `A ⊆ H` lie in `C`. Then there is a time
step `h > 0` such that, for `q ∈ A`, `s ≤ h` and `(c, w) = κ' q`, the points `z ∈ H` with
`|z.1 - q.1| ≤ s` and `‖z.2 - q.2‖ ≤ (c + ε / 2 + ‖w‖) s` lie in `C`, and the cone field varies
by less than `ε / 8` from `q` to `z`. -/
private theorem exists_pos_forall_near {E : Type*} [NormedAddCommGroup E] {κ' : ℝ × E → ℝ × E}
    {A C H : Set (ℝ × E)} (hC : IsCompact C) (hκ' : ContinuousOn κ' C) {r ε : ℝ} (hr : 0 < r)
    (hε : 0 < ε) (hAH : A ⊆ H) (hA : ∀ q ∈ A, ∀ z ∈ H, dist z q < r → z ∈ C) :
    ∃ h > 0, ∀ q ∈ A, ∀ s ≤ h, ∀ z ∈ H, |z.1 - q.1| ≤ s →
      ‖z.2 - q.2‖ ≤ ((κ' q).1 + ε / 2 + ‖(κ' q).2‖) * s →
      z ∈ C ∧ |(κ' z).1 - (κ' q).1| < ε / 8 ∧ ‖(κ' z).2 - (κ' q).2‖ < ε / 8 := by
  obtain ⟨B, hB⟩ := hC.exists_bound_of_continuousOn hκ'
  obtain ⟨δ, hδ, hunif⟩ := Metric.uniformContinuousOn_iff.1
    (hC.uniformContinuousOn_of_continuous hκ') (ε / 8) (by positivity)
  set L := 2 * |B| + ε + 1
  have hL : 1 ≤ L := by linarith [abs_nonneg B]
  refine ⟨min r δ / (2 * L), div_pos (lt_min hr hδ) (by positivity),
    fun q hq s hs z hz hz₁ hz₂ ↦ ?_⟩
  have hqC : q ∈ C := hA q hq q (hAH hq) (by simpa using hr)
  have hs0 : 0 ≤ s := (abs_nonneg _).trans hz₁
  have hκq : (κ' q).1 + ε / 2 + ‖(κ' q).2‖ ≤ L := by
    have := (Real.le_norm_self _).trans ((norm_fst_le _).trans (hB q hqC))
    have := (norm_snd_le (κ' q)).trans (hB q hqC)
    linarith [le_abs_self B]
  have hsL : L * s < min r δ := by
    calc L * s ≤ L * (min r δ / (2 * L)) := by gcongr
      _ = min r δ / 2 := by field_simp
      _ < min r δ := half_lt_self (lt_min hr hδ)
  have hzq : dist z q < min r δ := by
    have := le_mul_of_one_le_left hs0 hL
    have := mul_le_mul_of_nonneg_right hκq hs0
    rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm, max_lt_iff]
    constructor <;> linarith
  have hzC := hA q hq z hz (hzq.trans_le (min_le_left _ _))
  have h := hunif z hzC q hqC (hzq.trans_le (min_le_right _ _))
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, dist_eq_norm] at h
  exact ⟨hzC, h⟩

/-- A point `(τ, x)` below `(t, y)` whose displacement from `(t, y)` lies in the round cone
`(c + ε / 2, w)` of the cone field `κ'` at `(t, y)` lies in the causal past of `(t, y)` for the
wider cone field `(c + ε, w)`. This needs that the cone field varies by less than `ε / 8` on the
cylinder of the points `z` with `z.1 ∈ [τ, t]` and `‖z.2 - y‖ ≤ (c + ε / 2 + ‖w‖) (t - τ)`, which
lies in `D`. -/
private theorem mem_causalPast_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {κ' : ℝ × E → ℝ × E} {D : Set (ℝ × E)} {ε τ t : ℝ} {y x : E} (hε : 0 < ε) (hτt : τ < t)
    (hnear : ∀ z : ℝ × E, z.1 ∈ Icc τ t →
      ‖z.2 - y‖ ≤ ((κ' (t, y)).1 + ε / 2 + ‖(κ' (t, y)).2‖) * (t - τ) →
      z ∈ D ∧ |(κ' z).1 - (κ' (t, y)).1| < ε / 8 ∧ ‖(κ' z).2 - (κ' (t, y)).2‖ < ε / 8)
    (hx : ‖x - (y - (t - τ) • (κ' (t, y)).2)‖ < ((κ' (t, y)).1 + ε / 2) * (t - τ)) :
    (τ, x) ∈ causalPast (fun q ↦ κ' q + (ε, 0)) D (t, y) := by
  set s := t - τ with hs_def
  have hs : 0 < s := sub_pos.2 hτt
  set c₀ := (κ' (t, y)).1
  set w := (κ' (t, y)).2
  set u := s⁻¹ • (y - x)
  have hyx : ‖y - x‖ ≤ (c₀ + ε / 2 + ‖w‖) * s := by
    have : y - x = s • w - (x - (y - s • w)) := by abel
    rw [this]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
    linarith
  have hseg (r : ℝ) (hr : r ∈ Icc τ t) := hnear (r, y + (r - t) • u) hr (by
    have hrt : |r - t| ≤ s := by
      rw [abs_le, hs_def]
      constructor <;> linarith [hr.1, hr.2]
    simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, u, norm_inv, abs_of_pos hs]
    calc |r - t| * (s⁻¹ * ‖y - x‖) ≤ s * (s⁻¹ * ‖y - x‖) := by gcongr
      _ = ‖y - x‖ := by field_simp
      _ ≤ _ := hyx)
  have hcurve : IsPastCausalCurve (fun q ↦ κ' q + (ε, 0)) D (t, y) (Icc τ t)
      fun r ↦ y + (r - t) • u := by
    refine isPastCausalCurve_const_add_smul ordConnected_Icc (isGreatest_Icc hτt.le) u
      (fun r hr ↦ (hseg r hr).1) fun r hr _ ↦ ?_
    obtain ⟨-, hcz, hvz⟩ := hseg r hr
    simp only [Prod.fst_add, Prod.snd_add, add_zero]
    have huw : ‖u - w‖ < c₀ + ε / 2 := by
      have : u - w = s⁻¹ • (y - s • w - x) := by
        simp only [u, smul_sub, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
        abel
      rw [this, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hs, norm_sub_rev,
        inv_mul_lt_iff₀ hs]
      linarith
    have := (abs_lt.1 hcz).1
    calc ‖u - (κ' (r, y + (r - t) • u)).2‖
        ≤ ‖u - w‖ + ‖w - (κ' (r, y + (r - t) • u)).2‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := by
        rw [norm_sub_rev] at hvz
        linarith
  have hxτ : y + (τ - t) • u = x := by
    rw [show τ - t = -s by rw [hs_def]; ring, neg_smul, smul_smul, mul_inv_cancel₀ hs.ne',
      one_smul]
    abel
  simpa only [hxτ] using hcurve.mem_causalPast (left_mem_Icc.2 hτt.le)

/-- The closure of the lens on `[τ, t]` of the moving cone with apex `(τ, y - (t - τ) w)`, radius
`R`, velocity `w` and speed `M ≥ 0` lies in the cylinder of the points `z` with `z.1 ∈ [τ, t]` and
`‖z.2 - y‖ ≤ R + (t - τ) ‖w‖`. -/
private theorem closure_lens_subset_cylinder {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {τ t R M : ℝ} {y w : E} (hM : 0 ≤ M) :
    closure (lens τ t (periodizedMovingCone ⊥ τ (y - (t - τ) • w) w R M)) ⊆
      {z | z.1 ∈ Icc τ t ∧ ‖z.2 - y‖ ≤ R + (t - τ) * ‖w‖} := by
  set x₀ := y - (t - τ) • w
  set P := {z : ℝ × E | z.1 ∈ Icc τ t ∧ ‖z.2 - x₀ - (z.1 - τ) • w‖ ≤ R}
  have hPc : IsClosed P := (isClosed_Icc.preimage continuous_fst).inter
    (isClosed_le (by fun_prop : Continuous fun z : ℝ × E ↦ ‖z.2 - x₀ - (z.1 - τ) • w‖)
      continuous_const)
  have hlensP : lens τ t (periodizedMovingCone ⊥ τ x₀ w R M) ⊆ P := by
    rintro ⟨z₁, z₂⟩ hz
    obtain ⟨hz₁, hz₂⟩ := mem_lens.1 hz
    rw [periodizedMovingCone_bot] at hz₂
    have := mul_nonneg hM (sub_nonneg.2 hz₁.1)
    exact ⟨hz₁, by linarith⟩
  intro z hz
  obtain ⟨hz₁, hz⟩ := closure_minimal hlensP hPc hz
  refine ⟨hz₁, ?_⟩
  have hdecomp : z.2 - y = (z.2 - x₀ - (z.1 - τ) • w) + (z.1 - t) • w := by
    simp only [x₀, sub_smul]
    abel
  rw [hdecomp]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith [hz₁.2])]
  nlinarith [mul_nonneg (sub_nonneg.2 hz₁.1) (norm_nonneg w)]

/-- **One step of the sweep.** Let `U₁` and `U₂` be classical solutions on `D` and `O`, let `V` be
an open set whose events at times `≥ t₀` lie in `D` and in `O`, let `(t, y) ∈ D` and
`(c₀, w) = κ (U₁ (t, y))`. Suppose that the cylinder of the points `z` with `z.1 ∈ [τ, t]` and
`‖z.2 - y‖ ≤ (c₀ + ε / 2 + ‖w‖) (t - τ)` lies in `V`, that the cone field `κ ∘ U₁` varies by less
than `ε / 8` on it, and that the two solutions agree at the points of the slice at the time `τ ≥ t₀`
in the causal past of `(t, y)` for the wider cone field `(c + ε, w)`. Then they agree at `(t, y)`:
local uniqueness applies to the moving cone of velocity `w` and speed `c₀ + ε / 4` through
`(t, y)`, whose base lies in that causal past. -/
private theorem eq_of_forall_mem_causalPast_add
    (hκdom : ∀ U ∈ Q.domain, Q.Dominates U (κ U).1 (κ U).2) (h₁ : Q.IsClassicalSolution D U₁)
    (h₂ : Q.IsClassicalSolution O U₂) {V : Set (ℝ × EuclideanSpace ℝ (Fin n))} (hV : IsOpen V)
    (hVDO : ∀ z ∈ V, t₀ ≤ z.1 → z ∈ D ∧ z ∈ O) {ε τ t : ℝ} {y : EuclideanSpace ℝ (Fin n)}
    (hε : 0 < ε) (hτ : t₀ ≤ τ) (hτt : τ < t) (hty : (t, y) ∈ D)
    (hnear : ∀ z : ℝ × EuclideanSpace ℝ (Fin n), z.1 ∈ Icc τ t →
      ‖z.2 - y‖ ≤ ((κ (U₁ (t, y))).1 + ε / 2 + ‖(κ (U₁ (t, y))).2‖) * (t - τ) →
      z ∈ V ∧ |(κ (U₁ z)).1 - (κ (U₁ (t, y))).1| < ε / 8 ∧
        ‖(κ (U₁ z)).2 - (κ (U₁ (t, y))).2‖ < ε / 8)
    (hbase : ∀ x, (τ, x) ∈ causalPast (fun q ↦ (κ ∘ U₁) q + (ε, 0)) D (t, y) →
      U₁ (τ, x) = U₂ (τ, x)) : U₁ (t, y) = U₂ (t, y) := by
  set s := t - τ with hs_def
  have hs : 0 < s := sub_pos.2 hτt
  set c₀ := (κ (U₁ (t, y))).1
  set w := (κ (U₁ (t, y))).2
  set M := c₀ + ε / 4
  set R := (c₀ + ε / 2) * s
  set φ := periodizedMovingCone (⊥ : AddSubgroup (EuclideanSpace ℝ (Fin n))) τ (y - s • w) w R M
  have hc₀ : 0 < c₀ := ((Q.dominates_iff _ _ _).1 (hκdom _ (h₁.mapsTo_state hty))).1
  -- The closure of the lens lies in the cylinder, hence in the part `O'` of `V` over `[τ, t]`.
  have hcyl {z} (hz : z ∈ closure (lens τ t φ)) := by
    obtain ⟨hz₁, hz₂⟩ := closure_lens_subset_cylinder (M := M) (by positivity) hz
    exact hnear z hz₁ (by simp only [R] at hz₂; linarith)
  set O' := V ∩ Icc τ t ×ˢ univ
  have hO'u : UniqueDiffOn ℝ O' := by
    have := (UniqueDiffOn.prod (uniqueDiffOn_Icc hτt) uniqueDiffOn_univ).inter hV
    rwa [inter_comm] at this
  have hO'DO {z} (hz : z ∈ O') : z ∈ D ∧ z ∈ O := hVDO z hz.1 (hτ.trans hz.2.1.1)
  have hLO : closure (lens τ t φ) ⊆ O' := fun z hz ↦ ⟨(hcyl hz).1, closure_lens_subset hz⟩
  have hper (W : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)) :
      ∀ ℓ ∈ (⊥ : AddSubgroup (EuclideanSpace ℝ (Fin n))), ∀ q ∈ lens τ t φ,
        W (q.1, q.2 + ℓ) = W q := by
    rintro ℓ hℓ q -
    rw [AddSubgroup.mem_bot.1 hℓ, add_zero]
  -- The moving cone dominates the system on its lens.
  have hdom : ∀ z ∈ lens τ t φ, Q.Dominates (U₁ z) M w := by
    intro z hz
    obtain ⟨-, hcz, hvz⟩ := hcyl (subset_closure hz)
    refine Dominates.mono Q (hκdom _ (h₁.mapsTo_state (hO'DO (hLO (subset_closure hz))).1)) ?_
    rw [norm_sub_rev]
    simp only [M]
    linarith [(abs_lt.1 hcz).2]
  -- The base of the lens lies in the wider causal past of `(t, y)`.
  have hbase' : ∀ x, 0 < φ (τ, x) → U₁ (τ, x) = U₂ (τ, x) := by
    intro x hx
    simp only [φ, periodizedMovingCone_bot, sub_self, zero_smul, sub_zero, mul_zero] at hx
    refine hbase x (mem_causalPast_add hε hτt (fun z hz₁ hz₂ ↦ ?_) ?_)
    · obtain ⟨hzV, hzκ⟩ := hnear z hz₁ hz₂
      exact ⟨(hVDO z hzV (hτ.trans hz₁.1)).1, hzκ⟩
    · -- The radius is stated through `κ ∘ U₁`, which unfolds to `R`.
      change ‖x - (y - s • w)‖ < R
      linarith
  refine eqOn_lens_periodizedMovingCone (Λ := ⊥) (O := O') ⟨V, hV, rfl⟩ hLO
    (h₁.mono (fun z hz ↦ (hO'DO hz).1) hO'u) (h₂.mono (fun z hz ↦ (hO'DO hz).2) hO'u) (hper U₁)
    (hper U₂) hdom hbase' (mem_lens.2 ⟨⟨hτt.le, le_rfl⟩, ?_⟩)
  simp only [periodizedMovingCone_bot, R, M, ← hs_def]
  have : y - (y - s • w) - s • w = 0 := by abel
  rw [this, norm_zero]
  nlinarith [mul_pos hε hs]

/-- **Uniqueness on domains of dependence.** Let `κ` be a continuous map assigning to every
admissible state `U` a round cone `κ U = (c, w)` that dominates the system at `U`, let `U₁` be a
classical solution on a half-space domain `D ⊆ [t₀, ∞) × ℝⁿ` and `U₂` one on a half-space domain
`O`, and let them agree at the points of `{t₀} × S ∩ O`, for an open set `S`. Then they agree on the
causal past `J⁻_D(p)`, for the cone field `κ ∘ U₁`, of every point `p` of the domain of dependence
`D⁺_D({t₀} × S)` whose causal past lies in `O`. -/
theorem eqOn_causalPast (hκ : ContinuousOn κ Q.domain)
    (hκdom : ∀ U ∈ Q.domain, Q.Dominates U (κ U).1 (κ U).2) (hD : IsHalfSpaceDomain t₀ D)
    (hO : IsHalfSpaceDomain t₀ O) (h₁ : Q.IsClassicalSolution D U₁)
    (h₂ : Q.IsClassicalSolution O U₂) {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsOpen S)
    (hdata : ∀ x ∈ S, (t₀, x) ∈ O → U₁ (t₀, x) = U₂ (t₀, x)) {p : ℝ × EuclideanSpace ℝ (Fin n)}
    (hp : p ∈ futureDomainOfDependence (κ ∘ U₁) D ({t₀} ×ˢ S))
    (hpO : causalPast (κ ∘ U₁) D p ⊆ O) : EqOn U₁ U₂ (causalPast (κ ∘ U₁) D p) := by
  set K := causalPast (κ ∘ U₁) D p
  have hκ₁ : ContinuousOn (κ ∘ U₁) D := hκ.comp h₁.contDiffOn_state.continuousOn h₁.mapsTo_state
  have hSt : {t₀} ×ˢ S ⊆ {t₀} ×ˢ univ := prod_mono Subset.rfl (subset_univ S)
  have hK : IsCompact K := isCompact_causalPast hD.isLocallyClosed hD.subset hκ₁ hSt hp
  -- An open set `W ⊇ K` whose events at times `≥ t₀` lie in `D ∩ O`, above `S` at the time `t₀`.
  obtain ⟨W, hW, hKW, hWDO⟩ := exists_isOpen_superset hD hO hS
    (fun q hq ↦ ⟨causalPast_subset hq, hpO hq⟩) fun q hq hq₀ ↦
      (causalPast_inter_singleton_prod_subset hD.subset hSt hp ⟨hq, hq₀, mem_univ _⟩).2
  obtain ⟨r, hr, hrW⟩ := hK.exists_cthickening_subset_open hW hKW
  -- The compact set `C` near `K` on which the cone field is uniformly continuous.
  set C := cthickening r K ∩ Ici t₀ ×ˢ univ
  have hC : IsCompact C := hK.cthickening.inter_right (isClosed_Ici.prod isClosed_univ)
  have hCW (z) (hz : z ∈ C) := hWDO z (hrW hz.1) hz.2.1
  -- The causal past of `p` for the wider cone field `(c + ε, w)` lies within `r / 2` of `K`.
  obtain ⟨ε, hε, hKε⟩ := exists_causalPast_add_subset hD.isLocallyClosed hD.subset hκ₁ hSt hp
    (isOpen_thickening.mem_nhdsSet.2 (self_subset_thickening (half_pos hr) K))
  set Kε := causalPast (fun q ↦ (κ ∘ U₁) q + (ε, 0)) D p
  have hKεH : Kε ⊆ Ici t₀ ×ˢ univ := fun q hq ↦ hD.subset (causalPast_subset hq)
  obtain ⟨h, hh, hnear⟩ := exists_pos_forall_near hC (hκ₁.mono fun z hz ↦ (hCW z hz).1)
    (half_pos hr) hε hKεH fun q hq z hz hzq ↦ by
      obtain ⟨k, hk, hqk⟩ := mem_thickening_iff.1 (hKε hq)
      exact ⟨mem_cthickening_of_dist_le z k _ _ hk (by linarith [dist_triangle z q k]), hz⟩
  -- Sweep through `Kε`: the base of the lens below `q ∈ Kε` lies in `Kε` by transitivity.
  have heq : ∀ q ∈ Kε, U₁ q = U₂ q := by
    refine forall_of_forall_le_sub hh (fun q hq ↦ (hKεH hq).1) (fun q hq hq₀ ↦ ?_)
      fun q hq τ hτ hτq hqτ ih ↦ ?_
    · obtain ⟨hqC, -⟩ := hnear q hq 0 hh.le q (hKεH hq) (by simp) (by simp)
      obtain ⟨t, y⟩ := q
      obtain rfl : t = t₀ := hq₀
      obtain ⟨-, hqO, hqS⟩ := hCW _ hqC
      exact hdata y (hqS rfl) hqO
    obtain ⟨t, y⟩ := q
    refine eq_of_forall_mem_causalPast_add hκdom h₁ h₂ hW
      (fun z hz hzt ↦ ⟨(hWDO z hz hzt).1, (hWDO z hz hzt).2.1⟩) hε hτ hτq (causalPast_subset hq)
      (fun z hz₁ hz₂ ↦ ?_) fun x hx ↦ ih _ (causalPast_subset_causalPast hq hx) le_rfl
    have hz₁' : |z.1 - t| ≤ t - τ := abs_le.2 ⟨by linarith [hz₁.1], by linarith [hz₁.2]⟩
    obtain ⟨hzC, hzκ⟩ := hnear _ hq (t - τ) hqτ z ⟨hτ.trans hz₁.1, mem_univ _⟩ hz₁' hz₂
    exact ⟨hrW hzC.1, hzκ⟩
  -- The causal past of `p` lies in the wider one.
  refine fun q hq ↦ heq q (causalPast_mono_cone (fun z _ ↦ ?_) hq)
  simp only [Prod.fst_add, Prod.snd_add, add_zero, sub_self, norm_zero]
  linarith

/-- **Uniqueness on domains of dependence, domain-of-dependence form.** Two classical solutions on a
half-space domain `D` which agree at the points of `{t₀} × S ∩ D`, for an open set `S`, agree on
the domain of dependence `D⁺_D({t₀} × S)` for the cone field `κ ∘ U₁` of the first one. A solution
on a larger domain restricts to `D` by `TauCeti.QuasilinearSystem.IsClassicalSolution.mono`. -/
theorem eqOn_futureDomainOfDependence (hκ : ContinuousOn κ Q.domain)
    (hκdom : ∀ U ∈ Q.domain, Q.Dominates U (κ U).1 (κ U).2) (hD : IsHalfSpaceDomain t₀ D)
    (h₁ : Q.IsClassicalSolution D U₁) (h₂ : Q.IsClassicalSolution D U₂)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsOpen S)
    (hdata : ∀ x ∈ S, (t₀, x) ∈ D → U₁ (t₀, x) = U₂ (t₀, x)) :
    EqOn U₁ U₂ (futureDomainOfDependence (κ ∘ U₁) D ({t₀} ×ˢ S)) := fun _ hp ↦
  eqOn_causalPast hκ hκdom hD hD h₁ h₂ hS hdata hp causalPast_subset
    (self_mem_causalPast.2 (futureDomainOfDependence_subset hp))

/-- **Uniqueness on a slab.** Two classical solutions on the slab `[t₀, t₁) × ℝⁿ` with the same
initial values agree, if the cone field `κ ∘ U₁` of one of them is bounded on `[t₀, t₂] × ℝⁿ` for
every `t₂ < t₁`. Nothing is assumed of the cone field of the other solution. -/
theorem eqOn_slab (hκ : ContinuousOn κ Q.domain)
    (hκdom : ∀ U ∈ Q.domain, Q.Dominates U (κ U).1 (κ U).2) {t₁ : ℝ}
    (h₁ : Q.IsClassicalSolution (Ico t₀ t₁ ×ˢ univ) U₁)
    (h₂ : Q.IsClassicalSolution (Ico t₀ t₁ ×ˢ univ) U₂)
    (hbdd : ∀ t₂ < t₁, ∃ M, ∀ q ∈ Icc t₀ t₂ ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n))),
      (κ (U₁ q)).1 ≤ M ∧ ‖(κ (U₁ q)).2‖ ≤ M)
    (hdata : ∀ x, U₁ (t₀, x) = U₂ (t₀, x)) : EqOn U₁ U₂ (Ico t₀ t₁ ×ˢ univ) := by
  intro p hp
  refine eqOn_futureDomainOfDependence hκ hκdom (isHalfSpaceDomain_Ico_prod_univ t₀ t₁) h₁ h₂
    isOpen_univ (fun x _ _ ↦ hdata x) ?_
  refine (mem_futureDomainOfDependence_slab_iff
    (hκ.comp h₁.contDiffOn_state.continuousOn h₁.mapsTo_state)
    (fun q hq ↦ ((Q.dominates_iff _ _ _).1 (hκdom _ (h₁.mapsTo_state hq))).1) hbdd).2
    ⟨hp, fun _ _ ↦ mem_univ _⟩

end QuasilinearSystem

end TauCeti
