/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Lattice.Interpolation.Time
public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Lattice.Restriction.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.ProperSpace
import TauCeti.MeasureTheory.Integral.IntervalIntegral.RiemannSums

/-!
# Limits of space-time interpolants of lattice functions

Let `v a m` be lattice functions with values in a real normed space `E` (complete for the
integral identity), with meshes `h a → 0` and time steps `k a`, let
`U_a = timeInterp (h a) (k a) (M a) (v a)` be their space-time interpolants and `W_{a,i}` those of
the forward difference quotients `D₊ᵢ (v a m)`.

At the grid points `x_j = h j` the interpolants take the lattice values (`interp_gridPoint`,
`timeInterp_natCast_mul_gridPoint` at the time nodes), and a uniform limit of the interpolants is
continuous (`continuousOn_of_tendstoUniformlyOn_timeInterp`). If `U_a → u` and `W_{a,i} → wᵢ`
uniformly on `[0, T] × ℝⁿ`, then:

* if the meshes are eventually nonzero, the time steps eventually positive with `k a → 0` and the
  time nodes eventually cover the slab, `T ≤ M a k a`, the values `v a ⌊t/k⌋₊ (⌊x/h⌋)` at the
  lattice points `(⌊t/k⌋₊ k, h ⌊x/h⌋)` converge to `u(t, x)`; for positive meshes these are the
  lattice points nearest to `(t, x)` from below
  (`tendsto_apply_floor_of_tendstoUniformlyOn_timeInterp`);
* if the meshes are eventually positive, `u(t, x + s eᵢ) − u(t, x) = ∫₀ˢ wᵢ(t, x + σ eᵢ) dσ`
  (`sub_eq_integral_of_tendstoUniformlyOn_timeInterp`), so `wᵢ` is the partial derivative `∂ᵢ u`
  (`hasDerivAt_of_tendstoUniformlyOn_timeInterp`).

At lattice points tending to `x`, the node values approximate `u (m k) x` uniformly in the time
level `m` (`eventually_forall_norm_apply_sub_lt_of_tendstoUniformlyOn_timeInterp`, from the general
`eventually_forall_norm_sub_lt_of_continuousOn`).

The second statement passes to the limit in the shift identity
`U(t, x + q h eᵢ) − U(t, x) = h ∑_{l < q} Wᵢ(t, x + l h eᵢ)`
(`timeInterp_add_natCast_mul_smul_single_sub`), whose right side is a Riemann sum
(`ContinuousOn.tendsto_smul_sum_range_floor`). This identifies the limit of Friedrichs' scheme in
space.

## References

* F. John, *Partial Differential Equations*, 4th ed., Springer, 1982, Ch. 5 §3 (b).
-/

public section

open Filter Finset Function Set
open scoped Topology

namespace TauCeti.SymmetricHyperbolic.LatticeGrid

variable {n : ℕ}

/-! ### Lattice points and time nodes near a point -/

variable {ι : Type*} {l : Filter ι}

/-- The lattice point `h ⌊x/h⌋` (the lower corner of the lattice cell of `x` when `h > 0`) tends
to `x` as the mesh `h ≠ 0` tends to `0`. -/
theorem tendsto_gridPoint_interpIndex {h : ι → ℝ} (hh : ∀ᶠ a in l, h a ≠ 0)
    (hh0 : Tendsto h l (𝓝 0)) (x : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun a ↦ gridPoint (h a) (interpIndex (h a) x)) l (𝓝 x) := by
  have hfl (i : Fin n) : Tendsto (fun a ↦ h a * interpIndex (h a) x i) l (𝓝 (x i)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (g := fun a ↦ |h a|) (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (hh.mono fun a ha ↦ ?_) (by simpa using hh0.abs)
    have he : h a * interpIndex (h a) x i - x i = -(h a * interpFrac (h a) x i) := by
      have := interpIndex_add_interpFrac (h a) x i
      field_simp at this ⊢
      linarith
    rw [he, Real.norm_eq_abs, abs_neg, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _)
      (abs_le.2 ⟨by linarith [interpFrac_nonneg (h a) x i], (interpFrac_lt_one (h a) x i).le⟩)
  have := ((PiLp.continuous_toLp 2 _).tendsto (WithLp.ofLp x)).comp
    (tendsto_pi_nhds.2 fun i ↦ hfl i)
  refine this.congr fun a ↦ ?_
  ext i
  simp

/-- The lattice point `⌊x/h⌋ − eᵢ` next to `x` also tends to `x` as the mesh `h ≠ 0` tends to
`0`. -/
theorem tendsto_gridPoint_interpIndex_sub_single (hh : ∀ᶠ c in l, h c ≠ 0)
    (hh0 : Tendsto h l (𝓝 0)) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    Tendsto (fun c ↦ gridPoint (h c) (interpIndex (h c) x - Pi.single i 1)) l (𝓝 x) := by
  have h0 : Tendsto (fun c ↦ gridPoint (h c) (Pi.single i 1)) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa [norm_gridPoint_single] using hh0.abs
  simpa [gridPoint_sub] using (tendsto_gridPoint_interpIndex hh hh0 x).sub h0

/-! ### Values at grid points -/

section GridPoint

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- For a nonzero mesh `h`, the interpolant of `v` takes the value `v j` at the grid point
`x_j = h j`. -/
@[simp] theorem interp_gridPoint {h : ℝ} (hh : h ≠ 0) (v : (Fin n → ℤ) → E) (j : Fin n → ℤ) :
    interp h v (gridPoint h j) = v j := by
  have hj : gridPoint h j = WithLp.toLp 2 fun i ↦ h * j i :=
    PiLp.ext fun i ↦ by rw [gridPoint_apply, PiLp.toLp_apply]
  rw [hj, interp_toLp_mul hh]

/-- For a nonzero mesh `h` and a positive time step `k`, the space-time interpolant of
`v 0, …, v M` takes the value `v m j` at the lattice point `(m k, x_j)`, `m ≤ M`. -/
theorem timeInterp_natCast_mul_gridPoint {h k : ℝ} (hh : h ≠ 0) (hk : 0 < k) {M m : ℕ}
    (hm : m ≤ M) (v : ℕ → (Fin n → ℤ) → E) (j : Fin n → ℤ) :
    timeInterp h k M v (m * k) (gridPoint h j) = v m j := by
  rw [timeInterp_natCast_mul h hk hm, interp_gridPoint hh]

end GridPoint

/-- **Continuity of the limit.** A uniform limit on a set `s` of space-time interpolants along a
nontrivial filter is continuous on `s`, since every interpolant is continuous. -/
theorem continuousOn_of_tendstoUniformlyOn_timeInterp {E : Type*} [AddCommGroup E] [Module ℝ E]
    [UniformSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] [l.NeBot] {h k : ι → ℝ}
    {M : ι → ℕ} {v : ι → ℕ → (Fin n → ℤ) → E} {u : ℝ → EuclideanSpace ℝ (Fin n) → E}
    {s : Set (ℝ × EuclideanSpace ℝ (Fin n))}
    (hU : TendstoUniformlyOn (fun a (p : ℝ × EuclideanSpace ℝ (Fin n)) ↦
      timeInterp (h a) (k a) (M a) (v a) p.1 p.2) (uncurry u) l s) :
    ContinuousOn (uncurry u) s :=
  hU.continuousOn (Frequently.of_forall fun a ↦
    (continuous_uncurry_timeInterp (h a) (k a) (M a) (v a)).continuousOn)

/-! ### Limits -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {h k : ι → ℝ} {M : ι → ℕ}
  {v : ι → ℕ → (Fin n → ℤ) → E} {u : ℝ → EuclideanSpace ℝ (Fin n) → E} {T : ℝ}

/-- The lower node `⌊t/k⌋₊ k` of the grid of step `k` tends to `t ≥ 0` as `k → 0⁺`: it is
`⌊t k⁻¹⌋₊ / k⁻¹` with `k⁻¹ → ∞`. -/
private theorem tendsto_natFloor_div_mul {t : ℝ} (ht : 0 ≤ t) (hk0 : Tendsto k l (𝓝 0))
    (hk : ∀ᶠ a in l, 0 < k a) : Tendsto (fun a ↦ (⌊t / k a⌋₊ : ℝ) * k a) l (𝓝 t) :=
  ((tendsto_nat_floor_mul_div_atTop ht).comp (tendsto_inv_nhdsGT_zero.comp
    (tendsto_nhdsWithin_iff.2 ⟨hk0, hk⟩))).congr fun a ↦ by
      simp only [comp_apply, div_eq_mul_inv, inv_inv]

/-- **The limit at lattice points.** If the space-time interpolants converge uniformly on
`[0, T] × ℝⁿ` to `u`, with eventually nonzero meshes and eventually positive time steps tending
to `0`, and eventually `T ≤ M k`, then for `t ∈ [0, T]` the values at the lattice points
`(⌊t/k⌋₊ k, h ⌊x/h⌋)` (`interpIndex`) converge to `u(t, x)`. -/
theorem tendsto_apply_floor_of_tendstoUniformlyOn_timeInterp
    (hh : ∀ᶠ a in l, h a ≠ 0) (hh0 : Tendsto h l (𝓝 0)) (hk : ∀ᶠ a in l, 0 < k a)
    (hk0 : Tendsto k l (𝓝 0)) (hM : ∀ᶠ a in l, T ≤ M a * k a)
    (hU : TendstoUniformlyOn (fun a (p : ℝ × EuclideanSpace ℝ (Fin n)) ↦
      timeInterp (h a) (k a) (M a) (v a) p.1 p.2) (uncurry u) l (Icc 0 T ×ˢ Set.univ))
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun a ↦ v a ⌊t / k a⌋₊ (interpIndex (h a) x)) l (𝓝 (u t x)) := by
  rcases l.eq_or_neBot with rfl | _
  · exact tendsto_bot
  have hu : ContinuousOn (uncurry u) (Icc 0 T ×ˢ Set.univ) :=
    continuousOn_of_tendstoUniformlyOn_timeInterp hU
  -- The lower time node `⌊t/k⌋₊ k` tends to `t`.
  have hkt := tendsto_natFloor_div_mul ht.1 hk0 hk
  have hp : Tendsto (fun a ↦ ((⌊t / k a⌋₊ : ℝ) * k a, gridPoint (h a) (interpIndex (h a) x))) l
      (𝓝[Icc 0 T ×ˢ Set.univ] (t, x)) :=
    tendsto_nhdsWithin_iff.2 ⟨hkt.prodMk_nhds
      (tendsto_gridPoint_interpIndex hh hh0 x), hk.mono fun a ha ↦
        ⟨⟨by positivity, (le_div_iff₀ ha).1 ((Nat.floor_le (div_nonneg ht.1 ha.le)).trans
          (div_le_div_of_nonneg_right ht.2 ha.le))⟩, Set.mem_univ _⟩⟩
  refine (hU.tendsto_comp (hu _ ⟨ht, Set.mem_univ _⟩) hp).congr' ?_
  filter_upwards [hh, hk, hM] with a ha hka hMa
  have hm : ⌊t / k a⌋₊ ≤ M a := Nat.floor_le_of_le ((div_le_iff₀ hka).2 (ht.2.trans hMa))
  rw [timeInterp_natCast_mul_gridPoint ha hka hm]

section Complete

variable [CompleteSpace E] {w : ℝ → EuclideanSpace ℝ (Fin n) → E} {i : Fin n}

/-- The space identity for `s ≥ 0`. -/
private theorem sub_eq_integral_of_nonneg [l.NeBot] (hh : ∀ᶠ a in l, 0 < h a)
    (hh0 : Tendsto h l (𝓝 0))
    (hU : TendstoUniformlyOn (fun a (p : ℝ × EuclideanSpace ℝ (Fin n)) ↦
      timeInterp (h a) (k a) (M a) (v a) p.1 p.2) (uncurry u) l (Icc 0 T ×ˢ Set.univ))
    (hW : TendstoUniformlyOn (fun a (p : ℝ × EuclideanSpace ℝ (Fin n)) ↦
      timeInterp (h a) (k a) (M a) (fun m ↦ fwdQuotFun (h a) (Pi.single i 1) (v a m)) p.1 p.2)
        (uncurry w) l (Icc 0 T ×ˢ Set.univ))
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : EuclideanSpace ℝ (Fin n)) {s : ℝ} (hs : 0 ≤ s) :
    u t (x + s • EuclideanSpace.single i 1) - u t x =
      ∫ σ in 0..s, w t (x + σ • EuclideanSpace.single i 1) := by
  set e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
  have hu : ContinuousOn (uncurry u) (Icc 0 T ×ˢ Set.univ) :=
    continuousOn_of_tendstoUniformlyOn_timeInterp hU
  have hw : ContinuousOn (uncurry w) (Icc 0 T ×ˢ Set.univ) :=
    continuousOn_of_tendstoUniformlyOn_timeInterp hW
  have hline : Continuous fun σ : ℝ ↦ ((t, x + σ • e) : ℝ × EuclideanSpace ℝ (Fin n)) := by
    fun_prop
  have hmem (σ : ℝ) : ((t, x + σ • e) : ℝ × EuclideanSpace ℝ (Fin n)) ∈ Icc 0 T ×ˢ Set.univ :=
    ⟨ht, Set.mem_univ _⟩
  -- The left side is the limit of the increments of the interpolants over `⌊s/h⌋` cells.
  have hhs := tendsto_natFloor_div_mul hs hh0 hh
  have hL := (hU.tendsto_comp (hu _ (hmem s)) (tendsto_nhdsWithin_iff.2
    ⟨(hline.tendsto s).comp hhs, Eventually.of_forall fun _ ↦
      hmem _⟩)).sub (hU.tendsto_at (hmem 0))
  simp only [comp_apply, uncurry_apply_pair, zero_smul, add_zero] at hL
  -- The right side is a Riemann sum of `σ ↦ w(t, x + σ eᵢ)` plus an error at most `s ε`.
  have hR := ((hw.comp hline.continuousOn fun σ _ ↦ hmem σ).mono (Set.subset_univ _) :
    ContinuousOn (fun σ ↦ w t (x + σ • e)) (Icc 0 s)).tendsto_smul_sum_range_floor hs hh hh0
  have herr : Tendsto (fun a ↦ h a • ∑ j ∈ range ⌊s / h a⌋₊,
      (timeInterp (h a) (k a) (M a) (fun m ↦ fwdQuotFun (h a) (Pi.single i 1) (v a m)) t
        (x + (j * h a) • e) - w t (x + (j * h a) • e))) l (𝓝 0) :=
    tendsto_smul_sum_range_floor_nhds_zero_of_norm_lt fun ε hε ↦
      (Metric.tendstoUniformlyOn_iff.1 hW ε hε).mono fun a ha j _ ↦ by
        rw [← dist_eq_norm, dist_comm]
        exact ha _ (hmem _)
  refine tendsto_nhds_unique hL ((add_zero (∫ σ in 0..s, w t (x + σ • e)) ▸ hR.add herr).congr
    fun a ↦ ?_)
  rw [timeInterp_add_natCast_mul_smul_single_sub, ← smul_add, ← sum_add_distrib]
  simp only [comp_apply, uncurry_apply_pair, add_sub_cancel, e]

/-- **The limit of the difference quotients integrates to the increments of the limit.** If the
space-time interpolants of `v a m` and of `D₊ᵢ (v a m)` converge uniformly on `[0, T] × ℝⁿ` to `u`
and `wᵢ` along a nontrivial filter, with eventually positive meshes tending to `0`, then
`u(t, x + s eᵢ) − u(t, x) = ∫₀ˢ wᵢ(t, x + σ eᵢ) dσ` for `t ∈ [0, T]`, every `x` and every `s`. -/
theorem sub_eq_integral_of_tendstoUniformlyOn_timeInterp [l.NeBot] (hh : ∀ᶠ a in l, 0 < h a)
    (hh0 : Tendsto h l (𝓝 0))
    (hU : TendstoUniformlyOn (fun a (p : ℝ × EuclideanSpace ℝ (Fin n)) ↦
      timeInterp (h a) (k a) (M a) (v a) p.1 p.2) (uncurry u) l (Icc 0 T ×ˢ Set.univ))
    (hW : TendstoUniformlyOn (fun a (p : ℝ × EuclideanSpace ℝ (Fin n)) ↦
      timeInterp (h a) (k a) (M a) (fun m ↦ fwdQuotFun (h a) (Pi.single i 1) (v a m)) p.1 p.2)
        (uncurry w) l (Icc 0 T ×ˢ Set.univ))
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    u t (x + s • EuclideanSpace.single i 1) - u t x =
      ∫ σ in 0..s, w t (x + σ • EuclideanSpace.single i 1) := by
  rcases le_total 0 s with hs | hs
  · exact sub_eq_integral_of_nonneg hh hh0 hU hW ht x hs
  -- For `s ≤ 0`, apply the case `−s ≥ 0` at the base point `x + s eᵢ`.
  have h := sub_eq_integral_of_nonneg hh hh0 hU hW ht (x + s • EuclideanSpace.single i 1)
    (neg_nonneg.2 hs)
  rw [add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero] at h
  have hc := intervalIntegral.integral_comp_add_left
    (fun τ ↦ w t (x + τ • EuclideanSpace.single i 1)) s (a := 0) (b := -s)
  simp only [add_zero, add_neg_cancel] at hc
  have hfun : (fun σ ↦ w t (x + s • EuclideanSpace.single i 1 + σ • EuclideanSpace.single i 1)) =
      fun σ ↦ w t (x + (s + σ) • EuclideanSpace.single i 1) := by
    ext σ
    rw [add_assoc, ← add_smul]
  rw [← neg_sub, h, hfun, hc, intervalIntegral.integral_symm, neg_neg]

/-- **The limit of the difference quotients is the partial derivative.** Under the hypotheses of
`sub_eq_integral_of_tendstoUniformlyOn_timeInterp`, `∂ᵢ u(t, x) = wᵢ(t, x)` for `t ∈ [0, T]`. -/
theorem hasDerivAt_of_tendstoUniformlyOn_timeInterp [l.NeBot] (hh : ∀ᶠ a in l, 0 < h a)
    (hh0 : Tendsto h l (𝓝 0))
    (hU : TendstoUniformlyOn (fun a (p : ℝ × EuclideanSpace ℝ (Fin n)) ↦
      timeInterp (h a) (k a) (M a) (v a) p.1 p.2) (uncurry u) l (Icc 0 T ×ˢ Set.univ))
    (hW : TendstoUniformlyOn (fun a (p : ℝ × EuclideanSpace ℝ (Fin n)) ↦
      timeInterp (h a) (k a) (M a) (fun m ↦ fwdQuotFun (h a) (Pi.single i 1) (v a m)) p.1 p.2)
        (uncurry w) l (Icc 0 T ×ˢ Set.univ))
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun r : ℝ ↦ u t (x + r • EuclideanSpace.single i 1)) (w t x) 0 := by
  have hw : ContinuousOn (uncurry w) (Icc 0 T ×ˢ Set.univ) :=
    continuousOn_of_tendstoUniformlyOn_timeInterp hW
  have hc : Continuous fun σ : ℝ ↦ w t (x + σ • EuclideanSpace.single i 1) :=
    hw.comp_continuous (by fun_prop : Continuous fun σ : ℝ ↦
      ((t, x + σ • EuclideanSpace.single i 1) : ℝ × EuclideanSpace ℝ (Fin n)))
      fun σ ↦ ⟨ht, Set.mem_univ _⟩
  have he : (fun s : ℝ ↦ u t (x + s • EuclideanSpace.single i 1)) =
      fun s ↦ u t x + ∫ σ in 0..s, w t (x + σ • EuclideanSpace.single i 1) :=
    funext fun s ↦ by
      rw [← sub_eq_integral_of_tendstoUniformlyOn_timeInterp hh hh0 hU hW ht x s]
      abel
  rw [he]
  simpa using ((hc.integral_hasStrictDerivAt 0 0).hasDerivAt).const_add (u t x)

end Complete

/-! ### Approximation uniformly in time -/

/-- **Approximation uniformly in time.** Let `φ` be continuous on `([0, T] × ℝⁿ) × Y`, with `Y`
proper, let `y c → x`, and let `ζ c m` approximate a function `ζ₀` continuous on `[0, T]` at the
times `m k c ∈ [0, T]`, uniformly in `m`. Then `φ (m k) (y c) (ζ c m)` approximates
`φ (m k) x (ζ₀ (m k))` within `ε > 0` at all these times, eventually in `c`. -/
theorem eventually_forall_norm_sub_lt_of_continuousOn {Y Z : Type*} [NormedAddCommGroup Y]
    [ProperSpace Y] [NormedAddCommGroup Z] {φ : ℝ → EuclideanSpace ℝ (Fin n) → Y → Z}
    (hφ : ContinuousOn (fun p : (ℝ × EuclideanSpace ℝ (Fin n)) × Y ↦ φ p.1.1 p.1.2 p.2)
      ((Icc 0 T ×ˢ Set.univ) ×ˢ Set.univ))
    {k : ι → ℝ} {y : ι → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hy : Tendsto y l (𝓝 x)) {ζ : ι → ℕ → Y} {ζ₀ : ℝ → Y} (hζ₀ : ContinuousOn ζ₀ (Icc 0 T))
    (hζ : ∀ ε > 0, ∀ᶠ c in l, ∀ m : ℕ, m * k c ∈ Icc 0 T → ‖ζ c m - ζ₀ (m * k c)‖ < ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ c in l, ∀ m : ℕ, m * k c ∈ Icc 0 T →
      ‖φ (m * k c) (y c) (ζ c m) - φ (m * k c) x (ζ₀ (m * k c))‖ < ε := by
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hζ₀
  set K := (Icc 0 T ×ˢ Metric.closedBall x 1) ×ˢ Metric.closedBall (0 : Y) (R + 1)
  have hK : IsCompact K :=
    (isCompact_Icc.prod (isCompact_closedBall x 1)).prod (isCompact_closedBall 0 (R + 1))
  obtain ⟨δ, hδ, hδφ⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous (hφ.mono fun p hp ↦ ⟨⟨hp.1.1, Set.mem_univ _⟩,
      Set.mem_univ _⟩)) ε hε
  filter_upwards [Metric.tendsto_nhds.1 hy (min δ 1) (by positivity), hζ (min δ 1) (by positivity)]
    with c hc hζc m hm
  have hζm := hζc m hm
  have hR' := hR _ hm
  rw [← dist_eq_norm]
  refine hδφ ((m * k c, y c), ζ c m)
    ⟨⟨hm, Metric.mem_closedBall.2 (hc.le.trans (min_le_right _ _))⟩, mem_closedBall_zero_iff.2 ?_⟩
    ((m * k c, x), ζ₀ (m * k c)) ⟨⟨hm, Metric.mem_closedBall_self zero_le_one⟩,
      mem_closedBall_zero_iff.2 (by linarith)⟩ ?_
  · have := norm_le_norm_add_norm_sub' (ζ c m) (ζ₀ (m * k c))
    linarith [min_le_right δ 1]
  · rw [Prod.dist_eq, Prod.dist_eq, dist_self, dist_eq_norm (ζ c m)]
    exact max_lt (max_lt hδ (hc.trans_le (min_le_left _ _))) (hζm.trans_le (min_le_left _ _))

/-- **Node values approximate the limit uniformly in time.** Let the meshes `h` be eventually
nonzero, the time steps `k` eventually positive with `T ≤ M k`, and let the space-time interpolants
of `v c` converge uniformly on `[0, T] × ℝⁿ` to `f`. At lattice points `h J` tending to `x`, the
node values `v c m (J c)` approximate `f (m k) x` within any `ε > 0` at all times
`m k ∈ [0, T]`, eventually in `c`. -/
theorem eventually_forall_norm_apply_sub_lt_of_tendstoUniformlyOn_timeInterp
    (hh : ∀ᶠ c in l, h c ≠ 0) (hk : ∀ᶠ c in l, 0 < k c) (hM : ∀ᶠ c in l, T ≤ M c * k c)
    {f : ℝ → EuclideanSpace ℝ (Fin n) → E}
    (hU : TendstoUniformlyOn (fun c (p : ℝ × EuclideanSpace ℝ (Fin n)) ↦
      timeInterp (h c) (k c) (M c) (v c) p.1 p.2) (uncurry f) l (Icc 0 T ×ˢ Set.univ))
    {J : ι → Fin n → ℤ} {x : EuclideanSpace ℝ (Fin n)}
    (hJ : Tendsto (fun c ↦ gridPoint (h c) (J c)) l (𝓝 x)) :
    ∀ ε > 0, ∀ᶠ c in l, ∀ m : ℕ, m * k c ∈ Icc 0 T → ‖v c m (J c) - f (m * k c) x‖ < ε := by
  intro ε hε
  rcases l.eq_or_neBot with rfl | _
  · exact eventually_bot
  have hf : ContinuousOn (uncurry f) (Icc 0 T ×ˢ Set.univ) :=
    continuousOn_of_tendstoUniformlyOn_timeInterp hU
  have h1 := eventually_forall_norm_sub_lt_of_continuousOn (φ := fun s y (_ : ℝ) ↦ f s y)
    (k := k) (hf.comp continuousOn_fst fun p hp ↦ hp.1) hJ (ζ := fun _ _ ↦ 0) (ζ₀ := fun _ ↦ 0)
    continuousOn_const (fun ε hε ↦ by simp [hε]) (half_pos hε)
  filter_upwards [h1, Metric.tendstoUniformlyOn_iff.1 hU (ε / 2) (half_pos hε), hh, hk, hM]
    with c h1c hUc hhc hkc hMc m hm
  have hmM : m ≤ M c := by
    have : (m : ℝ) * k c ≤ M c * k c := hm.2.trans hMc
    exact_mod_cast le_of_mul_le_mul_right this hkc
  have hnode :
      v c m (J c) = timeInterp (h c) (k c) (M c) (v c) (m * k c) (gridPoint (h c) (J c)) :=
    (timeInterp_natCast_mul_gridPoint hhc hkc hmM _ _).symm
  have h2 := hUc (m * k c, gridPoint (h c) (J c)) ⟨hm, Set.mem_univ _⟩
  rw [dist_comm, dist_eq_norm] at h2
  rw [hnode]
  calc _ = ‖(timeInterp (h c) (k c) (M c) (v c) (m * k c) (gridPoint (h c) (J c)) -
          f (m * k c) (gridPoint (h c) (J c))) +
        (f (m * k c) (gridPoint (h c) (J c)) - f (m * k c) x)‖ := by abel_nf
    _ < ε / 2 + ε / 2 := (norm_add_le _ _).trans_lt (add_lt_add h2 (h1c m hm))
    _ = ε := add_halves ε

end TauCeti.SymmetricHyperbolic.LatticeGrid
