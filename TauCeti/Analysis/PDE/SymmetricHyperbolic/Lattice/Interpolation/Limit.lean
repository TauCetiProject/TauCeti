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
import TauCeti.MeasureTheory.Integral.IntervalIntegral.RiemannSums

/-!
# Limits of space-time interpolants of lattice functions

Let `v a m` be lattice functions with meshes `h a → 0` and time steps `k a`, let
`U_a = timeInterp (h a) (k a) (M a) (v a)` be their space-time interpolants and `W_{a,i}` those of
the forward difference quotients `D₊ᵢ (v a m)`. If `U_a → u` and `W_{a,i} → wᵢ` uniformly on
`[0, T] × ℝⁿ`, then:

* if the meshes are eventually nonzero, the time steps eventually positive with `k a → 0` and the
  time nodes eventually cover the slab, `T ≤ M a k a`, the values `v a ⌊t/k⌋₊ (⌊x/h⌋)` at the
  lattice points `(⌊t/k⌋₊ k, h ⌊x/h⌋)` converge to `u(t, x)`; for positive meshes these are the
  lattice points nearest to `(t, x)` from below
  (`tendsto_apply_floor_of_tendstoUniformlyOn_timeInterp`);
* if the meshes are eventually positive, `u(t, x + s eᵢ) − u(t, x) = ∫₀ˢ wᵢ(t, x + σ eᵢ) dσ`
  (`sub_eq_integral_of_tendstoUniformlyOn_timeInterp`), so `wᵢ` is the partial derivative `∂ᵢ u`
  (`hasDerivAt_of_tendstoUniformlyOn_timeInterp`).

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

variable {n N : ℕ}

/-! ### Shift identities -/

/-- **Shift identity.** The increment of the interpolant over `q` cells in the direction `eᵢ` is
`h` times the sum of the interpolants of `D₊ᵢ v` over these cells. -/
theorem interp_add_natCast_mul_smul_single_sub (h : ℝ) (v : (Fin n → ℤ) → Fin N → ℝ) (i : Fin n)
    (q : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    interp h v (x + (q * h) • EuclideanSpace.single i 1) - interp h v x =
      h • ∑ l ∈ range q,
        interp h (fwdQuotFun h (Pi.single i 1) v) (x + (l * h) • EuclideanSpace.single i 1) := by
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  have he (y : EuclideanSpace ℝ (Fin n)) :
      y + WithLp.toLp 2 (fun j ↦ h * ((Pi.single i 1 : Fin n → ℤ) j : ℝ)) =
        y + h • EuclideanSpace.single i 1 := by
    congr 1
    ext j
    by_cases hj : j = i <;> simp [hj]
  have hstep (l : ℕ) : x + (l * h) • EuclideanSpace.single i 1 + h • EuclideanSpace.single i 1 =
      x + ((l + 1 : ℕ) * h) • EuclideanSpace.single i 1 := by
    rw [add_assoc, ← add_smul]
    push_cast
    ring_nf
  simp only [interp_fwdQuotFun, he, hstep, ← smul_sum, smul_smul, mul_inv_cancel₀ hh, one_smul]
  rw [sum_range_sub (fun l : ℕ ↦ interp h v (x + (l * h) • EuclideanSpace.single i 1)) q]
  simp

/-- **Shift identity in space and time.**
`U(t, x + q h eᵢ) − U(t, x) = h ∑_{l < q} Wᵢ(t, x + l h eᵢ)` for the space-time interpolant `U` of
`v m` and the space-time interpolant `Wᵢ` of `D₊ᵢ (v m)`. -/
theorem timeInterp_add_natCast_mul_smul_single_sub (h k : ℝ) (M : ℕ)
    (v : ℕ → (Fin n → ℤ) → Fin N → ℝ) (i : Fin n) (q : ℕ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    timeInterp h k M v t (x + (q * h) • EuclideanSpace.single i 1) - timeInterp h k M v t x =
      h • ∑ l ∈ range q, timeInterp h k M (fun m ↦ fwdQuotFun h (Pi.single i 1) (v m)) t
        (x + (l * h) • EuclideanSpace.single i 1) := by
  simp only [timeInterp_def, polygonalInterpolation_def, ← sum_sub_distrib, ← smul_sub,
    interp_add_natCast_mul_smul_single_sub, smul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ smul_comm _ _ _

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

/-- The lower time node `k ⌊t/k⌋₊` tends to `t ≥ 0` as the time step `k > 0` tends to `0`. -/
private theorem tendsto_natFloor_div_mul {k : ι → ℝ} (hk : ∀ᶠ a in l, 0 < k a)
    (hk0 : Tendsto k l (𝓝 0)) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun a ↦ (⌊t / k a⌋₊ : ℝ) * k a) l (𝓝 t) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (g := fun a ↦ |k a|) (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (hk.mono fun a ha ↦ ?_) (by simpa using hk0.abs)
  have h1 := (le_div_iff₀ ha).1 (Nat.floor_le (div_nonneg ht ha.le))
  have h2 := (div_lt_iff₀ ha).1 (Nat.lt_floor_add_one (t / k a))
  rw [Real.norm_eq_abs, abs_of_nonpos (by linarith), abs_of_pos ha]
  linarith

/-! ### Limits -/

variable {h k : ι → ℝ} {M : ι → ℕ} {v : ι → ℕ → (Fin n → ℤ) → Fin N → ℝ}
  {u : ℝ → EuclideanSpace ℝ (Fin n) → Fin N → ℝ} {T : ℝ}

/-- **The limit at lattice points.** If the space-time interpolants converge uniformly on
`[0, T] × ℝⁿ` to `u`, with meshes and time steps tending to `0` and `T ≤ M k`, then the values at
the lattice points `(⌊t/k⌋ k, h ⌊x/h⌋)` (`interpIndex`) converge to `u(t, x)`. -/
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
    hU.continuousOn (Frequently.of_forall fun a ↦
      (continuous_uncurry_timeInterp (h a) (k a) (M a) (v a)).continuousOn)
  have hp : Tendsto (fun a ↦ ((⌊t / k a⌋₊ : ℝ) * k a, gridPoint (h a) (interpIndex (h a) x))) l
      (𝓝[Icc 0 T ×ˢ Set.univ] (t, x)) :=
    tendsto_nhdsWithin_iff.2 ⟨(tendsto_natFloor_div_mul hk hk0 ht.1).prodMk_nhds
      (tendsto_gridPoint_interpIndex hh hh0 x), hk.mono fun a ha ↦
        ⟨⟨by positivity, (le_div_iff₀ ha).1 ((Nat.floor_le (div_nonneg ht.1 ha.le)).trans
          (div_le_div_of_nonneg_right ht.2 ha.le))⟩, Set.mem_univ _⟩⟩
  refine (hU.tendsto_comp (hu _ ⟨ht, Set.mem_univ _⟩) hp).congr' ?_
  filter_upwards [hh, hk, hM] with a ha hka hMa
  have hm : ⌊t / k a⌋₊ ≤ M a := Nat.floor_le_of_le ((div_le_iff₀ hka).2 (ht.2.trans hMa))
  have hg : gridPoint (h a) (interpIndex (h a) x) =
      WithLp.toLp 2 fun i ↦ h a * (interpIndex (h a) x i : ℝ) := by
    ext
    simp
  rw [hg, timeInterp_natCast_mul _ hka hm, interp_toLp_mul ha]

variable {w : ℝ → EuclideanSpace ℝ (Fin n) → Fin N → ℝ} {i : Fin n}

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
    hU.continuousOn (Frequently.of_forall fun a ↦
      (continuous_uncurry_timeInterp (h a) (k a) (M a) (v a)).continuousOn)
  have hw : ContinuousOn (uncurry w) (Icc 0 T ×ˢ Set.univ) :=
    hW.continuousOn (Frequently.of_forall fun _ ↦
      (continuous_uncurry_timeInterp _ _ _ _).continuousOn)
  have hline : Continuous fun σ : ℝ ↦ ((t, x + σ • e) : ℝ × EuclideanSpace ℝ (Fin n)) := by
    fun_prop
  have hmem (σ : ℝ) : ((t, x + σ • e) : ℝ × EuclideanSpace ℝ (Fin n)) ∈ Icc 0 T ×ˢ Set.univ :=
    ⟨ht, Set.mem_univ _⟩
  -- The left side is the limit of the increments of the interpolants over `⌊s/h⌋` cells.
  have hL := (hU.tendsto_comp (hu _ (hmem s)) (tendsto_nhdsWithin_iff.2
    ⟨(hline.tendsto s).comp (tendsto_natFloor_div_mul hh hh0 hs), Eventually.of_forall fun _ ↦
      hmem _⟩)).sub (hU.tendsto_at (hmem 0))
  simp only [comp_apply, uncurry_apply_pair, zero_smul, add_zero] at hL
  -- The right side is a Riemann sum of `σ ↦ w(t, x + σ eᵢ)` plus an error at most `s ε`.
  have hR := ((hw.comp hline.continuousOn fun σ _ ↦ hmem σ).mono (Set.subset_univ _) :
    ContinuousOn (fun σ ↦ w t (x + σ • e)) (Icc 0 s)).tendsto_smul_sum_range_floor hs hh hh0
  have herr : Tendsto (fun a ↦ h a • ∑ j ∈ range ⌊s / h a⌋₊,
      (timeInterp (h a) (k a) (M a) (fun m ↦ fwdQuotFun (h a) (Pi.single i 1) (v a m)) t
        (x + (j * h a) • e) - w t (x + (j * h a) • e))) l (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ((Metric.tendstoUniformlyOn_iff.1 hW (ε / (s + 1))
      (by positivity)).and hh).mono fun a ⟨ha, hpos⟩ ↦ ?_
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hpos.le]
    have hsum : ‖∑ j ∈ range ⌊s / h a⌋₊, (timeInterp (h a) (k a) (M a)
        (fun m ↦ fwdQuotFun (h a) (Pi.single i 1) (v a m)) t (x + (j * h a) • e) -
          w t (x + (j * h a) • e))‖ ≤ ⌊s / h a⌋₊ * (ε / (s + 1)) := by
      refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ _ fun j _ ↦ ?_).trans_eq
        (by rw [card_range, nsmul_eq_mul]))
      rw [← dist_eq_norm, dist_comm]
      exact (ha _ (hmem _)).le
    have h1 : h a * (⌊s / h a⌋₊ * (ε / (s + 1))) ≤ s * (ε / (s + 1)) := by
      rw [← mul_assoc, mul_comm (h a)]
      gcongr
      exact (le_div_iff₀ hpos).1 (Nat.floor_le (div_nonneg hs hpos.le))
    have h2 : s * (ε / (s + 1)) < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
    exact ((mul_le_mul_of_nonneg_left hsum hpos.le).trans h1).trans_lt h2
  refine tendsto_nhds_unique hL ((add_zero (∫ σ in 0..s, w t (x + σ • e)) ▸ hR.add herr).congr
    fun a ↦ ?_)
  rw [timeInterp_add_natCast_mul_smul_single_sub, ← smul_add, ← sum_add_distrib]
  simp only [comp_apply, uncurry_apply_pair, add_sub_cancel]
  rfl

/-- **The limit of the difference quotients integrates to the increments of the limit.** If the
space-time interpolants of `v a m` and of `D₊ᵢ (v a m)` converge uniformly on `[0, T] × ℝⁿ` to `u`
and `wᵢ`, with positive meshes tending to `0`, then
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
    hW.continuousOn (Frequently.of_forall fun _ ↦
      (continuous_uncurry_timeInterp _ _ _ _).continuousOn)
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

end TauCeti.SymmetricHyperbolic.LatticeGrid
