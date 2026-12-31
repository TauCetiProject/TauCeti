/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Basic
public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Friedrichs.Scheme
public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Lattice.Interpolation.Limit
import TauCeti.Analysis.Normed.Module.RCLike.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.RiemannSums
import TauCeti.Topology.Instances.Matrix

/-!
# The limit of Friedrichs' scheme satisfies the integrated equation

Run Friedrichs' scheme with the coefficients and sources of a linear system sampled at the lattice
points `(m k, h j)`, `k = μ h`, `μ > 0`, where `Aⁱ`, `B` and `F` are continuous on the slab
`[0, T] × ℝⁿ`. Let `u` and `wᵢ` be uniform limits on `[0, T] × ℝⁿ` of the space-time interpolants
of its iterates and of their forward difference quotients, as `h → 0`, where the number `M` of
time steps eventually covers the slab, `T ≤ M k`. Then
`u(t, x) = u(0, x) + ∫₀ᵗ (F − ∑ᵢ Aⁱ wᵢ − B u)(s, x) ds` for `t ∈ [0, T]`
(`eq_add_integral_of_tendstoUniformlyOn_friedrichsIter`). For `t > 0` the coverage forces the
meshes to be eventually positive.

At the lattice point `j = ⌊x/h⌋` the scheme reads (`friedrichsIter_succ_apply_sub`)
`(u^{m+1} − u^m)(j)/k = (2nμ)⁻¹ ∑ᵢ (D₊ᵢu^m(j) − D₊ᵢu^m(j − eᵢ))
  − ∑ᵢ aᵢ ½ (D₊ᵢu^m(j) + D₊ᵢu^m(j − eᵢ)) − b u^m(j) + g^m(j)`.
Every term is a node value of the interpolants or a sample of a continuous function, so the bracket
converges to `(F − ∑ᵢ Aⁱ wᵢ − B u)(m k, x)` uniformly in `m`; the first sum tends to `0` because
both of its terms tend to `wᵢ`. Summing over `m < ⌊t/k⌋` gives a Riemann sum
(`ContinuousOn.tendsto_smul_sum_range_floor`) on the right, and `u^{⌊t/k⌋}(j) − u^0(j)` on the left,
which tends to `u(t, x) − u(0, x)` (`tendsto_apply_floor_of_tendstoUniformlyOn_timeInterp`).

## References

* F. John, *Partial Differential Equations*, 4th ed., Springer, 1982, Ch. 5 §3 (b).
-/

public section

open Filter Function Matrix Set
open scoped Topology

namespace TauCeti.SymmetricHyperbolic.LatticeGrid

variable {n N : ℕ} {ι : Type*} {l : Filter ι} {T : ℝ} {h : ι → ℝ} {M : ι → ℕ}

/-! ### The bracket and the time identity -/

variable {S : LinearSystem n N} {F u : ℝ → EuclideanSpace ℝ (Fin n) → Fin N → ℝ}
  {w : Fin n → ℝ → EuclideanSpace ℝ (Fin n) → Fin N → ℝ} {μ : ℝ}
  {a : ι → ℕ → Fin n → (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ}
  {b : ι → ℕ → (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ} {g : ι → ℕ → State n N}

/-- The estimate of the bracket from the estimates of its terms. -/
private theorem norm_bracket_sub_lt {μ ε : ℝ} (hμ : 0 < μ) {d d' w : Fin n → Fin N → ℝ}
    {A A' : Fin n → Matrix (Fin N) (Fin N) ℝ} {B B' : Matrix (Fin N) (Fin N) ℝ}
    {v v' f f' : Fin N → ℝ} (hd : ∀ i, ‖d i - w i‖ < ε) (hd' : ∀ i, ‖d' i - w i‖ < ε)
    (hA : ∀ i, ‖A i *ᵥ ((1 / 2 : ℝ) • (d i + d' i)) - A' i *ᵥ w i‖ < ε)
    (hB : ‖B *ᵥ v - B' *ᵥ v'‖ < ε) (hf : ‖f - f'‖ < ε) :
    ‖((2 * n * μ)⁻¹ • ∑ i, (d i - d' i) - ∑ i, A i *ᵥ ((1 / 2 : ℝ) • (d i + d' i)) - B *ᵥ v + f) -
      (f' - ∑ i, A' i *ᵥ w i - B' *ᵥ v')‖ < ε * (μ⁻¹ + n + 3) := by
  have hε : 0 < ε := (norm_nonneg _).trans_lt hf
  have h1 : ‖(2 * n * μ)⁻¹ • ∑ i, ((d i - w i) - (d' i - w i))‖ ≤ μ⁻¹ * ε := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
      (norm_sub_le _ _).trans (add_le_add (hd i).le (hd' i).le))) (by positivity)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rcases eq_or_ne (n : ℝ) 0 with h0 | h0
    · simp only [h0, mul_zero, zero_mul, _root_.inv_zero]
      positivity
    · exact le_of_eq (by field_simp; ring)
  have h2 : ‖∑ i, (A i *ᵥ ((1 / 2 : ℝ) • (d i + d' i)) - A' i *ᵥ w i)‖ ≤ n * ε := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ (hA i).le).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc _ = ‖(2 * n * μ)⁻¹ • ∑ i, ((d i - w i) - (d' i - w i)) -
        ∑ i, (A i *ᵥ ((1 / 2 : ℝ) • (d i + d' i)) - A' i *ᵥ w i) - (B *ᵥ v - B' *ᵥ v') +
        (f - f')‖ := by
        congr 1
        simp only [Finset.sum_sub_distrib, sub_sub_sub_cancel_right]
        abel
    _ ≤ μ⁻¹ * ε + n * ε + ε + ε := (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
        (add_le_add ((norm_sub_le _ _).trans (add_le_add h1 h2)) hB.le)) hf.le)
    _ < ε * (μ⁻¹ + n + 3) := by nlinarith

/-- A matrix field continuous on `[0, T] × ℝⁿ`, applied to vectors, is continuous on
`[0, T] × (ℝⁿ × ℝᴺ)`. -/
private theorem continuousOn_mulVec_of_continuousOn
    {P : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin N) (Fin N) ℝ}
    (hP : ContinuousOn (uncurry P) (Icc 0 T ×ˢ univ)) :
    ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) × (Fin N → ℝ) ↦ P q.1 q.2.1 *ᵥ q.2.2)
      (Icc 0 T ×ˢ univ) :=
  (hP.comp (f := fun q : ℝ × EuclideanSpace ℝ (Fin n) × (Fin N → ℝ) ↦ (q.1, q.2.1))
    (continuous_fst.prodMk continuous_snd.fst).continuousOn
    fun q (hq : q ∈ Icc 0 T ×ˢ univ) ↦ ⟨hq.1, mem_univ _⟩).matrix_mulVec
    continuous_snd.snd.continuousOn

/-- Points `y c → x` paired with values `ζ c m` that approximate `ζ₀ (m k)` uniformly in `m`
approximate the pairs `(x, ζ₀ (m k))` uniformly in `m`. -/
private theorem eventually_forall_dist_prodMk_lt {k : ι → ℝ} {y : ι → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hy : Tendsto y l (𝓝 x)) {ζ : ι → ℕ → Fin N → ℝ}
    {ζ₀ : ℝ → Fin N → ℝ}
    (hζ : ∀ δ > 0, ∀ᶠ c in l, ∀ m : ℕ, m * k c ∈ Icc 0 T → ‖ζ c m - ζ₀ (m * k c)‖ < δ) :
    ∀ δ > 0, ∀ᶠ c in l, ∀ m : ℕ, m * k c ∈ Icc 0 T → dist (y c, ζ c m) (x, ζ₀ (m * k c)) < δ :=
  fun δ hδ ↦ ((Metric.tendsto_nhds.1 hy δ hδ).and (hζ δ hδ)).mono fun c hc m hm ↦ by
    rw [Prod.dist_eq, dist_eq_norm (ζ c m)]
    exact max_lt hc.1 (hc.2 m hm)

/-- **The bracket converges uniformly in time.** For lattice data `V` whose space-time
interpolants, and those of their forward difference quotients, converge to `u` and `wᵢ`, the
bracket of the scheme at the lattice point `j = ⌊x/h⌋` approximates
`(F − ∑ᵢ Aⁱ wᵢ − B u)(m k, x)` uniformly in `m`. -/
private theorem eventually_norm_bracket_sub_lt (hμ : 0 < μ) (hh : ∀ᶠ c in l, 0 < h c)
    (hh0 : Tendsto h l (𝓝 0)) (hM : ∀ᶠ c in l, T ≤ M c * (μ * h c))
    (ha : ∀ c m i j, a c m i j = S.A i (m * (μ * h c)) (gridPoint (h c) j))
    (hb : ∀ c m j, b c m j = S.B (m * (μ * h c)) (gridPoint (h c) j))
    (hg : ∀ c m j, g c m j = F (m * (μ * h c)) (gridPoint (h c) j))
    (hA : ∀ i, ContinuousOn (uncurry (S.A i)) (Icc 0 T ×ˢ univ))
    (hB : ContinuousOn (uncurry S.B) (Icc 0 T ×ˢ univ))
    (hF : ContinuousOn (uncurry F) (Icc 0 T ×ˢ univ)) {V : ι → ℕ → (Fin n → ℤ) → Fin N → ℝ}
    (hU : TendstoUniformlyOn (fun c (p : ℝ × EuclideanSpace ℝ (Fin n)) ↦
      timeInterp (h c) (μ * h c) (M c) (V c) p.1 p.2) (uncurry u) l (Icc 0 T ×ˢ univ))
    (hW : ∀ i, TendstoUniformlyOn (fun c (p : ℝ × EuclideanSpace ℝ (Fin n)) ↦
      timeInterp (h c) (μ * h c) (M c) (fun m ↦ fwdQuotFun (h c) (Pi.single i 1) (V c m)) p.1
        p.2) (uncurry (w i)) l (Icc 0 T ×ˢ univ))
    (x : EuclideanSpace ℝ (Fin n)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ c in l, ∀ m : ℕ, m * (μ * h c) ∈ Icc 0 T →
      ‖((2 * n * μ)⁻¹ • ∑ i, (fwdQuotFun (h c) (Pi.single i 1) (V c m) (interpIndex (h c) x) -
          fwdQuotFun (h c) (Pi.single i 1) (V c m) (interpIndex (h c) x - Pi.single i 1)) -
        ∑ i, a c m i (interpIndex (h c) x) *ᵥ ((1 / 2 : ℝ) •
          (fwdQuotFun (h c) (Pi.single i 1) (V c m) (interpIndex (h c) x) +
            fwdQuotFun (h c) (Pi.single i 1) (V c m) (interpIndex (h c) x - Pi.single i 1))) -
        b c m (interpIndex (h c) x) *ᵥ V c m (interpIndex (h c) x) + g c m (interpIndex (h c) x)) -
        (F (m * (μ * h c)) x - ∑ i, S.A i (m * (μ * h c)) x *ᵥ w i (m * (μ * h c)) x -
          S.B (m * (μ * h c)) x *ᵥ u (m * (μ * h c)) x)‖ < ε := by
  rcases l.eq_or_neBot with rfl | _
  · exact eventually_bot
  have hk : ∀ᶠ c in l, 0 < μ * h c := hh.mono fun c hc ↦ mul_pos hμ hc
  have hh' : ∀ᶠ c in l, h c ≠ 0 := hh.mono fun c hc ↦ hc.ne'
  have hJ := tendsto_gridPoint_interpIndex hh' hh0 x
  have hcont {f : ℝ → EuclideanSpace ℝ (Fin n) → Fin N → ℝ}
      (hf : ContinuousOn (uncurry f) (Icc 0 T ×ˢ univ)) : ContinuousOn (fun s ↦ f s x) (Icc 0 T) :=
    hf.comp (Continuous.continuousOn (by fun_prop :
      Continuous fun s : ℝ ↦ ((s, x) : ℝ × EuclideanSpace ℝ (Fin n)))) fun s hs ↦ ⟨hs, mem_univ _⟩
  have hu : ContinuousOn (uncurry u) (Icc 0 T ×ˢ univ) :=
    continuousOn_of_tendstoUniformlyOn_timeInterp hU
  have hw (i : Fin n) : ContinuousOn (uncurry (w i)) (Icc 0 T ×ˢ univ) :=
    continuousOn_of_tendstoUniformlyOn_timeInterp (hW i)
  -- Node values: `V` and its difference quotients at `j` and `j − eᵢ` approximate `u` and `wᵢ`.
  have eU := eventually_forall_norm_apply_sub_lt_of_tendstoUniformlyOn_timeInterp hh' hk hM hU hJ
  have eW (i : Fin n) :=
    eventually_forall_norm_apply_sub_lt_of_tendstoUniformlyOn_timeInterp hh' hk hM (hW i) hJ
  have eW' (i : Fin n) :=
    eventually_forall_norm_apply_sub_lt_of_tendstoUniformlyOn_timeInterp hh' hk hM (hW i)
      (tendsto_gridPoint_interpIndex_sub_single hh' hh0 x i)
  set ε' := ε / (μ⁻¹ + n + 3)
  have hε' : 0 < ε' := by positivity
  -- Coefficient terms: the sampled `Aⁱ`, `B`, `F` applied to these values approximate the limits.
  have eA (i : Fin n) := eventually_forall_norm_sub_lt_of_continuousOn (k := fun c ↦ μ * h c)
    (φ := fun s q ↦ S.A i s q.1 *ᵥ q.2) (continuousOn_mulVec_of_continuousOn (hA i))
    (y₀ := fun s ↦ (x, w i s x)) (continuousOn_const.prodMk (hcont (hw i)))
    (y := fun c m ↦ (gridPoint (h c) (interpIndex (h c) x), (1 / 2 : ℝ) •
      (fwdQuotFun (h c) (Pi.single i 1) (V c m) (interpIndex (h c) x) +
        fwdQuotFun (h c) (Pi.single i 1) (V c m) (interpIndex (h c) x - Pi.single i 1))))
    (eventually_forall_dist_prodMk_lt hJ (ζ₀ := fun s ↦ w i s x) fun δ hδ ↦
      (((eW i) δ hδ).and ((eW' i) δ hδ)).mono fun c hc m hm ↦
      one_div (2 : ℝ) ▸ norm_two_inv_smul_add_sub_lt (hc.1 m hm) (hc.2 m hm)) hε'
  have eB := eventually_forall_norm_sub_lt_of_continuousOn (k := fun c ↦ μ * h c)
    (φ := fun s q ↦ S.B s q.1 *ᵥ q.2) (continuousOn_mulVec_of_continuousOn hB)
    (y₀ := fun s ↦ (x, u s x)) (continuousOn_const.prodMk (hcont hu))
    (y := fun c m ↦ (gridPoint (h c) (interpIndex (h c) x), V c m (interpIndex (h c) x)))
    (eventually_forall_dist_prodMk_lt hJ (ζ₀ := fun s ↦ u s x) eU) hε'
  have eF := eventually_forall_norm_sub_lt_of_continuousOn (k := fun c ↦ μ * h c)
    (y₀ := fun _ ↦ x) (y := fun c _ ↦ gridPoint (h c) (interpIndex (h c) x)) hF
    continuousOn_const (fun δ hδ ↦ (Metric.tendsto_nhds.1 hJ δ hδ).mono fun _ hc _ _ ↦ hc) hε'
  -- Combination: the bracket estimate with `ε' = ε / (μ⁻¹ + n + 3)` for every term.
  filter_upwards [eventually_all.2 eA, eB, eF, eventually_all.2 fun i ↦ eW i ε' hε',
    eventually_all.2 fun i ↦ eW' i ε' hε'] with c hAc hBc hFc hWc hW'c m hm
  simp only [ha, hb, hg]
  have hε'' : ε' * (μ⁻¹ + n + 3) = ε := by
    simp only [ε']
    field_simp
  exact hε'' ▸ norm_bracket_sub_lt hμ (hWc · m hm) (hW'c · m hm) (hAc · m hm) (hBc m hm)
    (hFc m hm)

/-- **The time identity for the limit of Friedrichs' scheme.** Let `n ≥ 1` and let the scheme be
run with coefficients and sources sampled from `Aⁱ`, `B`, `F` at the lattice points `(m k, h j)`,
`k = μ h`, `μ > 0`, where `Aⁱ`, `B` and `F` are continuous on `[0, T] × ℝⁿ`. If the space-time
interpolants with `M` time steps, where eventually `T ≤ M k`, of its iterates and of their forward
difference quotients converge uniformly on `[0, T] × ℝⁿ` to `u` and `wᵢ` as `h → 0`, then for
`t ∈ [0, T]` `u(t, x) = u(0, x) + ∫₀ᵗ (F − ∑ᵢ Aⁱ wᵢ − B u)(s, x) ds`. For `t > 0` the meshes
are eventually positive, since `t ≤ M k`. -/
theorem eq_add_integral_of_tendstoUniformlyOn_friedrichsIter [l.NeBot] (hn : n ≠ 0)
    (hμ : 0 < μ) (hh0 : Tendsto h l (𝓝 0)) (hM : ∀ᶠ c in l, T ≤ M c * (μ * h c))
    (ha : ∀ c m i j, a c m i j = S.A i (m * (μ * h c)) (gridPoint (h c) j))
    (hb : ∀ c m j, b c m j = S.B (m * (μ * h c)) (gridPoint (h c) j))
    (hg : ∀ c m j, g c m j = F (m * (μ * h c)) (gridPoint (h c) j))
    (hA : ∀ i, ContinuousOn (uncurry (S.A i)) (Icc 0 T ×ˢ univ))
    (hB : ContinuousOn (uncurry S.B) (Icc 0 T ×ˢ univ))
    (hF : ContinuousOn (uncurry F) (Icc 0 T ×ˢ univ)) {v₀ : ι → State n N}
    (hU : TendstoUniformlyOn (fun c (p : ℝ × EuclideanSpace ℝ (Fin n)) ↦
      timeInterp (h c) (μ * h c) (M c)
        (fun m ↦ ⇑(friedrichsIter (h c) (μ * h c) (a c) (b c) (g c) (v₀ c) m)) p.1 p.2)
      (uncurry u) l (Icc 0 T ×ˢ univ))
    (hW : ∀ i, TendstoUniformlyOn (fun c (p : ℝ × EuclideanSpace ℝ (Fin n)) ↦
      timeInterp (h c) (μ * h c) (M c) (fun m ↦ fwdQuotFun (h c) (Pi.single i 1)
        ⇑(friedrichsIter (h c) (μ * h c) (a c) (b c) (g c) (v₀ c) m)) p.1 p.2)
      (uncurry (w i)) l (Icc 0 T ×ˢ univ))
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : EuclideanSpace ℝ (Fin n)) :
    u t x = u 0 x + ∫ s in 0..t, (F s x - ∑ i, S.A i s x *ᵥ w i s x - S.B s x *ᵥ u s x) := by
  rcases ht.1.eq_or_lt with rfl | htpos
  · simp
  -- For `t > 0` the time range `T ≤ M k` forces positive meshes.
  have hh : ∀ᶠ c in l, 0 < h c := hM.mono fun c hc ↦
    pos_of_mul_pos_right (pos_of_mul_pos_right (htpos.trans_le (ht.2.trans hc)) (by positivity))
      hμ.le
  have hk : ∀ᶠ c in l, 0 < μ * h c := hh.mono fun c hc ↦ mul_pos hμ hc
  have hk0 : Tendsto (fun c ↦ μ * h c) l (𝓝 0) := by simpa using hh0.const_mul μ
  have hh' : ∀ᶠ c in l, h c ≠ 0 := hh.mono fun c hc ↦ hc.ne'
  have hu : ContinuousOn (uncurry u) (Icc 0 T ×ˢ univ) :=
    continuousOn_of_tendstoUniformlyOn_timeInterp hU
  have hw (i : Fin n) : ContinuousOn (uncurry (w i)) (Icc 0 T ×ˢ univ) :=
    continuousOn_of_tendstoUniformlyOn_timeInterp (hW i)
  have hline : MapsTo (fun s : ℝ ↦ (s, x)) (Icc 0 t) (Icc 0 T ×ˢ univ) :=
    fun s hs ↦ ⟨⟨hs.1, hs.2.trans ht.2⟩, mem_univ _⟩
  have hcx := (by fun_prop : Continuous fun s : ℝ ↦ ((s, x) : ℝ × EuclideanSpace ℝ (Fin n)))
  have hmv {P : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin N) (Fin N) ℝ}
      {f : ℝ → EuclideanSpace ℝ (Fin n) → Fin N → ℝ}
      (hP : ContinuousOn (uncurry P) (Icc 0 T ×ˢ univ))
      (hf : ContinuousOn (uncurry f) (Icc 0 T ×ˢ univ)) :
      ContinuousOn (fun s ↦ P s x *ᵥ f s x) (Icc 0 t) :=
    (hP.comp hcx.continuousOn hline).matrix_mulVec (hf.comp hcx.continuousOn hline)
  have hG : ContinuousOn (fun s ↦ F s x - ∑ i, S.A i s x *ᵥ w i s x - S.B s x *ᵥ u s x)
      (Icc 0 t) := ((hF.comp hcx.continuousOn hline).sub
        (continuousOn_finsetSum _ fun i _ ↦ hmv (hA i) (hw i))).sub (hmv hB hu)
  -- The brackets differ from the Riemann sums of `F − ∑ᵢ Aⁱ wᵢ − B u` by `o(1)`.
  have herr := tendsto_smul_sum_range_floor_nhds_zero_of_norm_lt fun ε hε ↦
    ((eventually_norm_bracket_sub_lt hμ hh hh0 hM ha hb hg hA hB hF hU hW x hε).and hk).mono
      fun c ⟨hc, hkc⟩ m hm ↦ hc m ⟨by positivity, ((le_div_iff₀ hkc).1 ((Nat.cast_le.2 hm.le).trans
        (Nat.floor_le (div_nonneg ht.1 hkc.le)))).trans ht.2⟩
  have hL := (tendsto_apply_floor_of_tendstoUniformlyOn_timeInterp hh' hh0 hk hk0 hM hU ht x).sub
    (tendsto_apply_floor_of_tendstoUniformlyOn_timeInterp hh' hh0 hk hk0 hM hU
      ⟨le_rfl, ht.1.trans ht.2⟩ x)
  have key := tendsto_nhds_unique hL (((hG.tendsto_smul_sum_range_floor ht.1 hk hk0).add
    herr).congr' (hh.mono fun c hc ↦ ?_))
  · rw [add_zero] at key
    rw [← key]
    abel
  rw [← smul_add, ← Finset.sum_add_distrib]
  simp only [add_sub_cancel, zero_div, Nat.floor_zero]
  rw [Finset.smul_sum, Finset.sum_congr rfl fun m _ ↦ (friedrichsIter_succ_apply_sub hn hc.ne'
    hμ.ne' (a c) (b c) (g c) (v₀ c) m (interpIndex (h c) x)).symm, Finset.sum_range_sub
      (fun m ↦ friedrichsIter (h c) (μ * h c) (a c) (b c) (g c) (v₀ c) m (interpIndex (h c) x))]

end TauCeti.SymmetricHyperbolic.LatticeGrid
