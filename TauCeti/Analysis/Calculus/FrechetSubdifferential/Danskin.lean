/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.FrechetSubdifferential
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Convex.DualHull

/-!
# Danskin-type bounds for Fréchet superdifferentials

Let `E` be a real normed space and `φ : E → ℝ` a real function on a neighbourhood `U ∈ 𝓝 x` that
admits approximate contact points from a family `c (·, y)` (`y ∈ K`): for every `x' ∈ U` and
`ε > 0`, there exists `y ∈ K` with `φ z - c (z, y) ≤ φ x' - c (x', y) + ε` for all `z ∈ U` (for
instance, when `φ` is `c`-concave with respect to `K`). This file bounds the Fréchet
superdifferential `D⁺φ(x)` in terms of the derivatives `Dₓ c (x, y)` at exact contact points
`y ∈ K`:

* for a compact set `K` in any topological space `Y` such that each `y ↦ c (z, y)` (`z ∈ U`) is
  continuous on `K` and `c (x', y') - c (x, y') = Dₓ c (x, y) (x' - x) + o(x' - x)` along
  `𝓝 x ×ˢ 𝓝[K] y` for every `y ∈ K`, in every direction `v` some contact point `y ∈ K` satisfies
  `Dₓ c (x, y) v ≤ P v` (`TauCeti.exists_mem_forall_sub_le_and_fderiv_apply_le_of_isLittleO`);
* specializing to a finite parameter set `K` (with the discrete topology) of functions
  differentiable at `x` in any real normed space `E`, every `P ∈ D⁺φ(x)` lies in the convex hull of
  the derivatives `Dₓ c (x, y)` of the contact points `y ∈ K`
  (`TauCeti.exists_mem_forall_sub_le_and_fderiv_apply_le_of_finite`,
  `TauCeti.frechetSuperdifferential_subset_convexHull_of_finite`);
* specializing to a compact set `K ⊆ Y` where the functions `c (·, y)`, `y ∈ K`, are all
  differentiable on one neighbourhood of `x`, independent of `y`, and `(x', y) ↦ Dₓ c (x', y)` is
  continuous within `univ ×ˢ K` at every `(x, y)` (`y ∈ K`), the uniform first-order expansion
  follows from `TauCeti.isLittleO_sub_sub_fderiv_slice_left`, yielding
  the directional inequality (`TauCeti.exists_mem_forall_sub_le_and_fderiv_apply_le`) and, when `E`
  is finite-dimensional, the convex-hull inclusion
  (`TauCeti.frechetSuperdifferential_subset_convexHull`).

## Main statements

* `TauCeti.exists_mem_forall_sub_le_and_fderiv_apply_le_of_isLittleO` — general directional Danskin
  inequality from uniform first-order expansions along `𝓝 x ×ˢ 𝓝[K] y`;
* `TauCeti.exists_mem_forall_sub_le_and_fderiv_apply_le_of_finite` and
  `TauCeti.frechetSuperdifferential_subset_convexHull_of_finite` — directional Danskin inequality
  and convex-hull inclusion for a finite parameter set `K` in any real normed space;
* `TauCeti.exists_mem_forall_sub_le_and_fderiv_apply_le` and
  `TauCeti.frechetSuperdifferential_subset_convexHull` — directional Danskin inequality and
  convex-hull inclusion for a compact parameter set `K` in any topological space.

## References

* J. M. Danskin, *The Theory of Max-Min and Its Application to Weapons Allocation Problems*,
  Econometrics and Operations Research V, Springer, 1967, Chapter I.
* F. H. Clarke, *Optimization and Nonsmooth Analysis*, Wiley, 1983, §2.8 (Theorem 2.8.2).
* G. De Philippis and A. Figalli, *The Monge–Ampère equation and its link to optimal
  transportation*, Bull. Amer. Math. Soc. 51 (2014), 527–580 (arXiv:1310.6167v1),
  Theorem 4.6 (arXiv pp. 38–40).
-/

public section

noncomputable section

open Set Filter Function
open scoped Topology Asymptotics

namespace TauCeti

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {c : E × Y → ℝ} {U : Set E}

/-- Approximate contact points along `x + (1 / (n + 1)) • v` with error `(1 / (n + 1))²`. -/
private theorem exists_approx_contact_seq {K : Set Y} {x : E} (hx : x ∈ U) {φ : E → ℝ}
    (hφ : ∀ x' ∈ U, ∀ ε > 0, ∃ y ∈ K, ∀ z ∈ U, φ z - c (z, y) ≤ φ x' - c (x', y) + ε) (v : E) :
    ∃ ys : ℕ → Y, (∀ n, ys n ∈ K) ∧ ∀ n : ℕ, x + (1 / ((n : ℝ) + 1)) • v ∈ U →
      ∀ z ∈ U, φ z - c (z, ys n) ≤
        φ (x + (1 / ((n : ℝ) + 1)) • v) - c (x + (1 / ((n : ℝ) + 1)) • v, ys n) +
          (1 / ((n : ℝ) + 1)) ^ 2 := by
  obtain ⟨y₀, hy₀, -⟩ := hφ x hx 1 one_pos
  have hch (n : ℕ) : ∃ y ∈ K, x + (1 / ((n : ℝ) + 1)) • v ∈ U →
      ∀ z ∈ U, φ z - c (z, y) ≤
        φ (x + (1 / ((n : ℝ) + 1)) • v) - c (x + (1 / ((n : ℝ) + 1)) • v, y) +
          (1 / ((n : ℝ) + 1)) ^ 2 := by
    by_cases hn : x + (1 / ((n : ℝ) + 1)) • v ∈ U
    · obtain ⟨y, hy, h⟩ := hφ _ hn _ (pow_pos Nat.one_div_pos_of_nat 2)
      exact ⟨y, hy, fun _ ↦ h⟩
    · exact ⟨y₀, hy₀, fun h ↦ absurd h hn⟩
  choose ys hysK hys using hch
  exact ⟨ys, hysK, hys⟩

/-- Limits of approximate contact points along `x + τ n • v`, `τ n → 0`, are contact points. -/
private theorem forall_sub_le_of_tendsto {l : Filter ℕ} [l.NeBot] {φ : E → ℝ} {x : E}
    {P : StrongDual ℝ E} (hP : P ∈ frechetSuperdifferential φ x) (v : E) {τ : ℕ → ℝ} {ys : ℕ → Y}
    {y : Y} (hτ : Tendsto τ l (𝓝 0))
    (hcz : ∀ z ∈ U, Tendsto (fun n ↦ c (z, ys n)) l (𝓝 (c (z, y))))
    (hcx : Tendsto (fun n ↦ c (x + τ n • v, ys n)) l (𝓝 (c (x, y))))
    (h : ∀ᶠ n in l, ∀ z ∈ U, φ z - c (z, ys n) ≤
      φ (x + τ n • v) - c (x + τ n • v, ys n) + τ n ^ 2) :
    ∀ z ∈ U, φ z - c (z, y) ≤ φ x - c (x, y) := by
  intro z hz
  have hτv : Tendsto (fun n ↦ τ n • v) l (𝓝 0) := by
    simpa only [zero_smul] using hτ.smul_const v
  have hxs : Tendsto (fun n ↦ x + τ n • v) l (𝓝 x) := by
    simpa only [add_zero] using tendsto_const_nhds.add hτv
  have hlim := le_of_tendsto_of_tendsto
    ((tendsto_const_nhds (x := φ z)).sub (hcz z hz))
    (((((tendsto_const_nhds (x := φ x)).add ((P.continuous.tendsto 0).comp hτv)).add
      ((continuous_norm.tendsto 0).comp hτv)).sub hcx).add (hτ.pow 2)) ?_
  · simpa only [map_zero, add_zero, norm_zero, sq, mul_zero] using hlim
  filter_upwards [h, hxs.eventually (mem_frechetSuperdifferential_iff.1 hP 1 one_pos)]
    with n hn hfn
  simp only [add_sub_cancel_left, one_mul, comp_apply] at hfn ⊢
  linarith [hn z hz]

/-- Along `x + τ n • v`, `τ n → 0⁺`, an `o(τ n • v)` linear expansion of `c (·, ys n)` at `x`
combined with approximate contact gives `L v ≤ P v` for every `P ∈ D⁺φ(x)`. -/
private theorem apply_le_of_isLittleO {l : Filter ℕ} [l.NeBot] {φ : E → ℝ} {x : E}
    {P L : StrongDual ℝ E} (hP : P ∈ frechetSuperdifferential φ x) (v : E) {τ : ℕ → ℝ}
    {ys : ℕ → Y} (hτ : Tendsto τ l (𝓝[>] 0))
    (hlo : (fun n ↦ c (x + τ n • v, ys n) - c (x, ys n) - L (τ n • v)) =o[l]
      fun n ↦ τ n • v)
    (h : ∀ᶠ n in l, φ x - c (x, ys n) ≤ φ (x + τ n • v) - c (x + τ n • v, ys n) + τ n ^ 2) :
    L v ≤ P v := by
  have hτ0 : Tendsto τ l (𝓝 0) := hτ.mono_right nhdsWithin_le_nhds
  have hxs : Tendsto (fun n ↦ x + τ n • v) l (𝓝 x) := by
    simpa only [zero_smul, add_zero] using tendsto_const_nhds.add (hτ0.smul_const v)
  have key (ε : ℝ) (hε : 0 < ε) : L v - P v ≤ ε * (2 * ‖v‖) := by
    refine ge_of_tendsto (by simpa only [add_zero] using hτ0.const_add (ε * (2 * ‖v‖))) ?_
    filter_upwards [h, hxs.eventually (mem_frechetSuperdifferential_iff.1 hP ε hε),
      (tendsto_nhdsWithin_iff.1 hτ).2, hlo.def hε] with n hn hfn (hτn : 0 < τ n) hcn
    simp only [add_sub_cancel_left, map_smul, smul_eq_mul, norm_smul,
      Real.norm_of_nonneg hτn.le] at hfn hcn
    have hcn' := (abs_le.1 ((Real.norm_eq_abs _).symm.trans_le hcn)).1
    refine le_of_mul_le_mul_left ?_ hτn
    linarith
  rw [← sub_nonpos]
  refine ge_of_tendsto (x := 𝓝[>] (0 : ℝ)) (f := fun ε ↦ ε * (2 * ‖v‖)) ?_
    (eventually_nhdsWithin_of_forall key)
  simpa only [id_eq, zero_mul] using
    ((tendsto_id (x := 𝓝 (0 : ℝ))).mul_const (2 * ‖v‖)).mono_left nhdsWithin_le_nhds

section Core

variable [TopologicalSpace Y]

/-- **Directional Danskin inequality from uniform first-order expansion.** Let `U ∈ 𝓝 x` and
`K ⊆ Y` a compact set in a topological space such that each `y ↦ c (z, y)` (`z ∈ U`) is continuous
on `K` and `c (x', y') - c (x, y') = Dₓ c (x, y) (x' - x) + o(x' - x)` along `𝓝 x ×ˢ 𝓝[K] y` for
every `y ∈ K`. If `φ : E → ℝ` has approximate contact points in `K` at every point of `U` and
`P ∈ D⁺φ(x)`, then in every direction `v` some exact contact point `y ∈ K` at `x` satisfies
`Dₓ c (x, y) v ≤ P v`. -/
theorem exists_mem_forall_sub_le_and_fderiv_apply_le_of_isLittleO {x : E} (hU : U ∈ 𝓝 x)
    {K : Set Y} (hK : IsCompact K) (hc_cont : ∀ z ∈ U, ContinuousOn (fun y ↦ c (z, y)) K)
    (hc_lo : ∀ y ∈ K,
      (fun p : E × Y ↦ c p - c (x, p.2) - fderiv ℝ (fun w ↦ c (w, y)) x (p.1 - x))
        =o[𝓝 x ×ˢ 𝓝[K] y] fun p ↦ p.1 - x)
    {φ : E → ℝ}
    (hφ : ∀ x' ∈ U, ∀ ε > 0, ∃ y ∈ K, ∀ z ∈ U, φ z - c (z, y) ≤ φ x' - c (x', y) + ε)
    {P : StrongDual ℝ E} (hP : P ∈ frechetSuperdifferential φ x) (v : E) :
    ∃ y ∈ K, (∀ z ∈ U, φ z - c (z, y) ≤ φ x - c (x, y)) ∧
      fderiv ℝ (fun x' ↦ c (x', y)) x v ≤ P v := by
  set τ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  obtain ⟨ys, hysK, hys⟩ := exists_approx_contact_seq (mem_of_mem_nhds hU) hφ v
  obtain ⟨y, hyK, hy⟩ :=
    hK.exists_mapClusterPt_of_frequently (Frequently.of_forall (f := atTop) hysK)
  let l : Filter ℕ := comap ys (𝓝 y) ⊓ atTop
  have : l.NeBot := neBot_inf_comap_iff_map'.2 hy
  have hτ : Tendsto τ l (𝓝[>] 0) :=
    (tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun _ ↦ Nat.one_div_pos_of_nat⟩).mono_left inf_le_right
  have hτ0 : Tendsto τ l (𝓝 0) := hτ.mono_right nhdsWithin_le_nhds
  have hτv : Tendsto (fun n ↦ τ n • v) l (𝓝 0) := by
    simpa only [zero_smul] using hτ0.smul_const v
  have hxs : Tendsto (fun n ↦ x + τ n • v) l (𝓝 x) := by
    simpa only [add_zero] using tendsto_const_nhds.add hτv
  have hev : ∀ᶠ n in l, ∀ z ∈ U, φ z - c (z, ys n) ≤
      φ (x + τ n • v) - c (x + τ n • v, ys n) + τ n ^ 2 := by
    filter_upwards [hxs.eventually hU] with n hn using hys n hn
  have hlimK : Tendsto ys l (𝓝[K] y) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_comap.mono_left inf_le_left) (Eventually.of_forall hysK)
  have hlo : (fun n ↦ c (x + τ n • v, ys n) - c (x, ys n) -
      fderiv ℝ (fun w ↦ c (w, y)) x (τ n • v)) =o[l] fun n ↦ τ n • v := by
    simpa only [Function.comp_def, add_sub_cancel_left] using
      (hc_lo y hyK).comp_tendsto (hxs.prodMk hlimK)
  have hcx : Tendsto (fun n ↦ c (x + τ n • v, ys n)) l (𝓝 (c (x, y))) := by
    have hdiff0 : Tendsto (fun n ↦ c (x + τ n • v, ys n) - c (x, ys n)) l (𝓝 0) := by
      have hL0 : Tendsto (fun n ↦ fderiv ℝ (fun w ↦ c (w, y)) x (τ n • v)) l (𝓝 0) := by
        simpa only [Function.comp_def, map_zero] using
          ((fderiv ℝ (fun w ↦ c (w, y)) x).continuous.tendsto 0).comp hτv
      have hlo0 : Tendsto (fun n ↦ c (x + τ n • v, ys n) - c (x, ys n) -
          fderiv ℝ (fun w ↦ c (w, y)) x (τ n • v)) l (𝓝 0) :=
        hlo.trans_tendsto hτv
      simpa only [sub_add_cancel, add_zero] using hlo0.add hL0
    simpa only [comp_apply, sub_add_cancel, zero_add] using
      hdiff0.add ((hc_cont x (mem_of_mem_nhds hU) y hyK).tendsto.comp hlimK)
  exact ⟨y, hyK, forall_sub_le_of_tendsto hP v hτ0
    (fun z hz ↦ (hc_cont z hz y hyK).tendsto.comp hlimK) hcx hev,
    apply_le_of_isLittleO hP v hτ hlo (hev.mono fun n hn ↦ hn x (mem_of_mem_nhds hU))⟩

end Core

section Finite

/-- **Directional Danskin inequality for a finite parameter set.** Let `U ∈ 𝓝 x` and `K` a finite
parameter set such that each `x' ↦ c (x', y)` (`y ∈ K`) is differentiable at `x`. If `φ : E → ℝ`
has approximate contact points in `K` on `U` and `P ∈ D⁺φ(x)`, then in every direction `v` some
exact contact point `y ∈ K` at `x` satisfies `Dₓ c (x, y) v ≤ P v`. -/
theorem exists_mem_forall_sub_le_and_fderiv_apply_le_of_finite {x : E} (hU : U ∈ 𝓝 x) {K : Set Y}
    (hK : K.Finite) (hc : ∀ y ∈ K, DifferentiableAt ℝ (fun x' ↦ c (x', y)) x) {φ : E → ℝ}
    (hφ : ∀ x' ∈ U, ∀ ε > 0, ∃ y ∈ K, ∀ z ∈ U, φ z - c (z, y) ≤ φ x' - c (x', y) + ε)
    {P : StrongDual ℝ E} (hP : P ∈ frechetSuperdifferential φ x) (v : E) :
    ∃ y ∈ K, (∀ z ∈ U, φ z - c (z, y) ≤ φ x - c (x, y)) ∧
      fderiv ℝ (fun x' ↦ c (x', y)) x v ≤ P v := by
  let _ : TopologicalSpace Y := ⊥
  have : DiscreteTopology Y := ⟨rfl⟩
  refine exists_mem_forall_sub_le_and_fderiv_apply_le_of_isLittleO hU hK.isCompact
    (fun _ _ ↦ continuous_of_discreteTopology.continuousOn) (fun y hyK ↦ ?_) hφ hP v
  have hpy : ∀ᶠ p : E × Y in 𝓝 x ×ˢ 𝓝[K] y, p.2 = y :=
    tendsto_snd.eventually (nhdsWithin_le_nhds ((isOpen_discrete {y}).mem_nhds rfl))
  refine ((hc y hyK).hasFDerivAt.isLittleO.comp_tendsto tendsto_fst).congr' ?_ EventuallyEq.rfl
  filter_upwards [hpy] with p hp
  simp only [comp_apply, ← hp, Prod.mk.eta]

/-- **Danskin's convex-hull bound for a finite parameter set.** Let `E` be a real normed space,
`U ∈ 𝓝 x`, and `K` a finite parameter set such that each `x' ↦ c (x', y)` (`y ∈ K`) is
differentiable at `x`. If `φ : E → ℝ` has approximate contact points in `K` on `U`, then `D⁺φ(x)`
lies in the convex hull of the derivatives `Dₓ c (x, y)` of the contact points `y ∈ K` of `φ` at
`x`. -/
theorem frechetSuperdifferential_subset_convexHull_of_finite {x : E} (hU : U ∈ 𝓝 x) {K : Set Y}
    (hK : K.Finite) (hc : ∀ y ∈ K, DifferentiableAt ℝ (fun x' ↦ c (x', y)) x) {φ : E → ℝ}
    (hφ : ∀ x' ∈ U, ∀ ε > 0, ∃ y ∈ K, ∀ z ∈ U, φ z - c (z, y) ≤ φ x' - c (x', y) + ε) :
    frechetSuperdifferential φ x ⊆ convexHull ℝ ((fun y ↦ fderiv ℝ (fun x' ↦ c (x', y)) x) ''
      {y ∈ K | ∀ z ∈ U, φ z - c (z, y) ≤ φ x - c (x, y)}) := by
  intro P hP
  refine (hK.subset (sep_subset _ _)).mem_convexHull_image_iff_forall_exists_apply_le'.2 fun v ↦ ?_
  obtain ⟨y, hyK, hy, hle⟩ :=
    exists_mem_forall_sub_le_and_fderiv_apply_le_of_finite hU hK hc hφ hP (-v)
  exact ⟨y, ⟨hyK, hy⟩, by simpa only [map_neg, neg_le_neg_iff] using hle⟩

end Finite

section Compact

variable [TopologicalSpace Y]

/-- **Directional Danskin inequality for a compact parameter set.** Let `U ∈ 𝓝 x` and `K ⊆ Y` a
compact set in a topological space such that each `y ↦ c (z, y)` (`z ∈ U`) is continuous on `K`,
the functions `c (·, y)`, `y ∈ K`, are all differentiable on one neighbourhood of `x`, independent
of `y`, and `(x', y) ↦ Dₓ c (x', y)` is continuous within `univ ×ˢ K` at every `(x, y)` (`y ∈ K`).
If `φ : E → ℝ` has approximate contact points in `K` at every point of `U` and `P ∈ D⁺φ(x)`, then
in every direction `v` some exact contact point `y ∈ K` at `x` satisfies
`Dₓ c (x, y) v ≤ P v`. -/
theorem exists_mem_forall_sub_le_and_fderiv_apply_le {x : E} (hU : U ∈ 𝓝 x) {K : Set Y}
    (hK : IsCompact K) (hc_cont : ∀ z ∈ U, ContinuousOn (fun y ↦ c (z, y)) K)
    (hc_diff : ∀ᶠ x' in 𝓝 x, ∀ y ∈ K, DifferentiableAt ℝ (fun w ↦ c (w, y)) x')
    (hc_deriv : ∀ y ∈ K, ContinuousWithinAt (fun p : E × Y ↦ fderiv ℝ (fun w ↦ c (w, p.2)) p.1)
      (univ ×ˢ K) (x, y)) {φ : E → ℝ}
    (hφ : ∀ x' ∈ U, ∀ ε > 0, ∃ y ∈ K, ∀ z ∈ U, φ z - c (z, y) ≤ φ x' - c (x', y) + ε)
    {P : StrongDual ℝ E} (hP : P ∈ frechetSuperdifferential φ x) (v : E) :
    ∃ y ∈ K, (∀ z ∈ U, φ z - c (z, y) ≤ φ x - c (x, y)) ∧
      fderiv ℝ (fun x' ↦ c (x', y)) x v ≤ P v :=
  exists_mem_forall_sub_le_and_fderiv_apply_le_of_isLittleO hU hK hc_cont
    (fun y hyK ↦ isLittleO_sub_sub_fderiv_slice_left tendsto_fst tendsto_snd
      ((tendsto_fst.eventually hc_diff).and (tendsto_snd.eventually self_mem_nhdsWithin)
        |>.mono fun p hp ↦ hp.1 p.2 hp.2)
      (hc_deriv y hyK))
    hφ hP v

/-- **Danskin's convex-hull bound for a compact parameter set.** Let `E` be finite-dimensional,
`U ∈ 𝓝 x`, and `K ⊆ Y` compact in a topological space such that each `y ↦ c (z, y)` (`z ∈ U`) is
continuous on `K`, the functions `c (·, y)`, `y ∈ K`, are all differentiable on one neighbourhood of
`x`, independent of `y`, and `(x', y) ↦ Dₓ c (x', y)` is continuous within `univ ×ˢ K` at every
`(x, y)` (`y ∈ K`). If `φ : E → ℝ` has approximate contact points in `K` at every point of `U`, then
`D⁺φ(x)` lies in the convex hull of the derivatives `Dₓ c (x, y)` of the contact points `y ∈ K` of
`φ` at `x`. -/
theorem frechetSuperdifferential_subset_convexHull [FiniteDimensional ℝ E] {x : E} (hU : U ∈ 𝓝 x)
    {K : Set Y} (hK : IsCompact K) (hc_cont : ∀ z ∈ U, ContinuousOn (fun y ↦ c (z, y)) K)
    (hc_diff : ∀ᶠ x' in 𝓝 x, ∀ y ∈ K, DifferentiableAt ℝ (fun w ↦ c (w, y)) x')
    (hc_deriv : ∀ y ∈ K, ContinuousWithinAt (fun p : E × Y ↦ fderiv ℝ (fun w ↦ c (w, p.2)) p.1)
      (univ ×ˢ K) (x, y)) {φ : E → ℝ}
    (hφ : ∀ x' ∈ U, ∀ ε > 0, ∃ y ∈ K, ∀ z ∈ U, φ z - c (z, y) ≤ φ x' - c (x', y) + ε) :
    frechetSuperdifferential φ x ⊆ convexHull ℝ ((fun y ↦ fderiv ℝ (fun x' ↦ c (x', y)) x) ''
      {y ∈ K | ∀ z ∈ U, φ z - c (z, y) ≤ φ x - c (x, y)}) := by
  intro P hP
  set T := {y ∈ K | ∀ z ∈ U, φ z - c (z, y) ≤ φ x - c (x, y)}
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hT : IsCompact T := by
    have hcl : IsClosed {y : K | ∀ z ∈ U, φ z - c (z, y) ≤ φ x - c (x, y)} := by
      simp_rw [ofPred_forall]
      refine isClosed_biInter fun z hz ↦ isClosed_le ?_ ?_
      · exact continuous_const.sub
          ((hc_cont z hz).comp_continuous continuous_subtypeVal Subtype.prop)
      · exact continuous_const.sub
          ((hc_cont x (mem_of_mem_nhds hU)).comp_continuous continuous_subtypeVal Subtype.prop)
    have heq : T = Subtype.val '' {y : K | ∀ z ∈ U, φ z - c (z, y) ≤ φ x - c (x, y)} :=
      (Subtype.image_preimage_coe K {y | ∀ z ∈ U, φ z - c (z, y) ≤ φ x - c (x, y)}).symm
    exact heq ▸ hcl.isCompact.image continuous_subtypeVal
  have hcontT : ContinuousOn (fun y ↦ fderiv ℝ (fun x' ↦ c (x', y)) x) T := fun y hy ↦
    (hc_deriv y hy.1).comp
      (continuousWithinAt_const.prodMk (continuousWithinAt_id (s := T) (x := y)))
      fun y' hy' ↦ ⟨trivial, hy'.1⟩
  refine (hT.mem_convexHull_image_iff_forall_exists_apply_le'
    fun v ↦ hcontT.clm_apply continuousOn_const).2 fun v ↦ ?_
  obtain ⟨y, hyK, hy, hle⟩ :=
    exists_mem_forall_sub_le_and_fderiv_apply_le hU hK hc_cont hc_diff hc_deriv hφ hP (-v)
  exact ⟨y, ⟨hyK, hy⟩, by simpa only [map_neg, neg_le_neg_iff] using hle⟩

end Compact

end TauCeti
