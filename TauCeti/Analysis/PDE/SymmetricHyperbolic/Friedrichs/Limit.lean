/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Basic
public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Friedrichs.Scheme
public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Lattice.Interpolation.Limit
import Mathlib.Topology.Instances.Matrix
import TauCeti.MeasureTheory.Integral.IntervalIntegral.RiemannSums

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

At the lattice point `j = ⌊x/h⌋` the scheme reads (`friedrichsOp_eq`)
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

open Filter Function Matrix Metric Set
open scoped Topology

namespace TauCeti.SymmetricHyperbolic.LatticeGrid

variable {n N : ℕ} {ι : Type*} {l : Filter ι} {T : ℝ}

/-! ### Approximation uniformly in time -/

/-- A function continuous on the slab, evaluated at points `y c → x` and at arguments `ζ c m`
approximating a continuous `ζ₀` uniformly in time, is approximated uniformly in time. -/
private theorem eventually_norm_sub_lt {Y Z : Type*} [NormedAddCommGroup Y] [ProperSpace Y]
    [NormedAddCommGroup Z] {φ : ℝ → EuclideanSpace ℝ (Fin n) → Y → Z}
    (hφ : ContinuousOn (fun p : (ℝ × EuclideanSpace ℝ (Fin n)) × Y ↦ φ p.1.1 p.1.2 p.2)
      ((Icc 0 T ×ˢ univ) ×ˢ univ))
    {k : ι → ℝ} {y : ι → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hy : Tendsto y l (𝓝 x)) {ζ : ι → ℕ → Y} {ζ₀ : ℝ → Y} (hζ₀ : ContinuousOn ζ₀ (Icc 0 T))
    (hζ : ∀ ε > 0, ∀ᶠ c in l, ∀ m : ℕ, m * k c ∈ Icc 0 T → ‖ζ c m - ζ₀ (m * k c)‖ < ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ c in l, ∀ m : ℕ, m * k c ∈ Icc 0 T →
      ‖φ (m * k c) (y c) (ζ c m) - φ (m * k c) x (ζ₀ (m * k c))‖ < ε := by
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hζ₀
  set K := (Icc 0 T ×ˢ closedBall x 1) ×ˢ closedBall (0 : Y) (R + 1)
  have hK : IsCompact K :=
    (isCompact_Icc.prod (isCompact_closedBall x 1)).prod (isCompact_closedBall 0 (R + 1))
  obtain ⟨δ, hδ, hδφ⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous (hφ.mono fun p hp ↦ ⟨⟨hp.1.1, mem_univ _⟩,
      mem_univ _⟩)) ε hε
  filter_upwards [Metric.tendsto_nhds.1 hy (min δ 1) (by positivity), hζ (min δ 1) (by positivity)]
    with c hc hζc m hm
  have hζm := hζc m hm
  have hR' := hR _ hm
  rw [← dist_eq_norm]
  refine hδφ ((m * k c, y c), ζ c m)
    ⟨⟨hm, mem_closedBall.2 (hc.le.trans (min_le_right _ _))⟩, mem_closedBall_zero_iff.2 ?_⟩
    ((m * k c, x), ζ₀ (m * k c)) ⟨⟨hm, mem_closedBall_self zero_le_one⟩,
      mem_closedBall_zero_iff.2 (by linarith)⟩ ?_
  · have := norm_le_norm_add_norm_sub' (ζ c m) (ζ₀ (m * k c))
    linarith [min_le_right δ 1]
  · rw [Prod.dist_eq, Prod.dist_eq, dist_self, dist_eq_norm (ζ c m)]
    exact max_lt (max_lt hδ (hc.trans_le (min_le_left _ _))) (hζm.trans_le (min_le_left _ _))

variable {h k : ι → ℝ} {M : ι → ℕ}

/-- The node values of space-time interpolants converging uniformly on `[0, T] × ℝⁿ` to `f`,
at lattice points tending to `x`, approximate `f (m k) x` uniformly in time. -/
private theorem eventually_norm_apply_sub_lt (hh : ∀ᶠ c in l, h c ≠ 0)
    (hk : ∀ᶠ c in l, 0 < k c) (hM : ∀ᶠ c in l, T ≤ M c * k c)
    {v : ι → ℕ → (Fin n → ℤ) → Fin N → ℝ} {f : ℝ → EuclideanSpace ℝ (Fin n) → Fin N → ℝ}
    (hU : TendstoUniformlyOn (fun c (p : ℝ × EuclideanSpace ℝ (Fin n)) ↦
      timeInterp (h c) (k c) (M c) (v c) p.1 p.2) (uncurry f) l (Icc 0 T ×ˢ univ))
    {J : ι → Fin n → ℤ} {x : EuclideanSpace ℝ (Fin n)}
    (hJ : Tendsto (fun c ↦ gridPoint (h c) (J c)) l (𝓝 x)) :
    ∀ ε > 0, ∀ᶠ c in l, ∀ m : ℕ, m * k c ∈ Icc 0 T → ‖v c m (J c) - f (m * k c) x‖ < ε := by
  intro ε hε
  rcases l.eq_or_neBot with rfl | _
  · exact eventually_bot
  have hf : ContinuousOn (uncurry f) (Icc 0 T ×ˢ univ) :=
    hU.continuousOn (Frequently.of_forall fun c ↦
      (continuous_uncurry_timeInterp (h c) (k c) (M c) (v c)).continuousOn)
  have h1 := eventually_norm_sub_lt (φ := fun s y (_ : Fin N → ℝ) ↦ f s y) (k := k)
    (hf.comp continuousOn_fst fun p hp ↦ hp.1) hJ (ζ := fun _ _ ↦ 0) (ζ₀ := fun _ ↦ 0)
    continuousOn_const (fun ε hε ↦ by simp [hε]) (half_pos hε)
  filter_upwards [h1, Metric.tendstoUniformlyOn_iff.1 hU (ε / 2) (half_pos hε), hh, hk, hM]
    with c h1c hUc hhc hkc hMc m hm
  have hmM : m ≤ M c := by
    have : (m : ℝ) * k c ≤ M c * k c := hm.2.trans hMc
    exact_mod_cast le_of_mul_le_mul_right this hkc
  have hnode :
      v c m (J c) = timeInterp (h c) (k c) (M c) (v c) (m * k c) (gridPoint (h c) (J c)) := by
    have hg : gridPoint (h c) (J c) = WithLp.toLp 2 fun i ↦ h c * (J c i : ℝ) := by
      ext
      simp
    rw [hg, timeInterp_natCast_mul _ hkc hmM, interp_toLp_mul hhc]
  have h2 := hUc (m * k c, gridPoint (h c) (J c)) ⟨hm, mem_univ _⟩
  rw [dist_comm, dist_eq_norm] at h2
  rw [hnode]
  calc _ = ‖(timeInterp (h c) (k c) (M c) (v c) (m * k c) (gridPoint (h c) (J c)) -
          f (m * k c) (gridPoint (h c) (J c))) +
        (f (m * k c) (gridPoint (h c) (J c)) - f (m * k c) x)‖ := by abel_nf
    _ < ε / 2 + ε / 2 := (norm_add_le _ _).trans_lt (add_lt_add h2 (h1c m hm))
    _ = ε := add_halves ε

/-! ### One step of the scheme -/

/-- **One step of Friedrichs' scheme at a lattice point**, with `k = μ h`:
`u^{m+1}(j) − u^m(j) = k [(2nμ)⁻¹ ∑ᵢ (D₊ᵢu^m(j) − D₊ᵢu^m(j − eᵢ))
  − ∑ᵢ aᵢ ½ (D₊ᵢu^m(j) + D₊ᵢu^m(j − eᵢ)) − b u^m(j) + g^m(j)]`. -/
private theorem friedrichsIter_succ_apply_sub (hn : n ≠ 0) {h μ : ℝ} (hh : h ≠ 0) (hμ : μ ≠ 0)
    (a : ℕ → Fin n → (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ)
    (b : ℕ → (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ) (g : ℕ → State n N) (v₀ : State n N)
    (m : ℕ) (j : Fin n → ℤ) :
    friedrichsIter h (μ * h) a b g v₀ (m + 1) j - friedrichsIter h (μ * h) a b g v₀ m j =
      (μ * h) • ((2 * n * μ)⁻¹ • ∑ i, (fwdQuotFun h (Pi.single i 1)
          ⇑(friedrichsIter h (μ * h) a b g v₀ m) j - fwdQuotFun h (Pi.single i 1)
          ⇑(friedrichsIter h (μ * h) a b g v₀ m) (j - Pi.single i 1)) -
        ∑ i, a m i j *ᵥ ((1 / 2 : ℝ) • (fwdQuotFun h (Pi.single i 1)
          ⇑(friedrichsIter h (μ * h) a b g v₀ m) j + fwdQuotFun h (Pi.single i 1)
          ⇑(friedrichsIter h (μ * h) a b g v₀ m) (j - Pi.single i 1))) -
        b m j *ᵥ friedrichsIter h (μ * h) a b g v₀ m j + g m j) := by
  rw [friedrichsIter_succ, friedrichsStep_apply]
  simp only [fwdQuotFun_apply, sub_add_cancel]
  set v := friedrichsIter h (μ * h) a b g v₀ m
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hv : ∑ _i : Fin n, (n : ℝ)⁻¹ • v j = v j := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul, mul_inv_cancel₀ hn', one_smul]
  have hterm (i : Fin n) : (2 * n : ℝ)⁻¹ • (v (j + Pi.single i 1) + v (j - Pi.single i 1)) -
      (μ * h / (2 * h)) • (a m i j *ᵥ (v (j + Pi.single i 1) - v (j - Pi.single i 1))) -
      (n : ℝ)⁻¹ • v j =
      (μ * h) • ((2 * n * μ)⁻¹ • (h⁻¹ • (v (j + Pi.single i 1) - v j) -
        h⁻¹ • (v j - v (j - Pi.single i 1))) - a m i j *ᵥ ((1 / 2 : ℝ) •
          (h⁻¹ • (v (j + Pi.single i 1) - v j) + h⁻¹ • (v j - v (j - Pi.single i 1))))) := by
    simp only [mulVec_smul, mulVec_add, mulVec_sub]
    match_scalars <;> field_simp <;> ring
  calc _ = ∑ i, ((2 * n : ℝ)⁻¹ • (v (j + Pi.single i 1) + v (j - Pi.single i 1)) -
          (μ * h / (2 * h)) • (a m i j *ᵥ (v (j + Pi.single i 1) - v (j - Pi.single i 1))) -
          (n : ℝ)⁻¹ • v j) + (μ * h) • (g m j - b m j *ᵥ v j) := by
        simp only [Finset.sum_sub_distrib, hv]
        abel
    _ = _ := by
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.smul_sum, Finset.sum_sub_distrib,
        ← Finset.smul_sum]
      module

/-! ### The bracket and the time identity -/

variable {S : LinearSystem n N} {F u : ℝ → EuclideanSpace ℝ (Fin n) → Fin N → ℝ}
  {w : Fin n → ℝ → EuclideanSpace ℝ (Fin n) → Fin N → ℝ} {μ : ℝ}
  {a : ι → ℕ → Fin n → (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ}
  {b : ι → ℕ → (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ} {g : ι → ℕ → State n N}

/-- The lattice point `⌊x/h⌋ − eᵢ` next to `x` also tends to `x`. -/
private theorem tendsto_gridPoint_interpIndex_sub_single (hh : ∀ᶠ c in l, h c ≠ 0)
    (hh0 : Tendsto h l (𝓝 0)) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    Tendsto (fun c ↦ gridPoint (h c) (interpIndex (h c) x - Pi.single i 1)) l (𝓝 x) := by
  have h0 : Tendsto (fun c ↦ gridPoint (h c) (Pi.single i 1)) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa [norm_gridPoint_single] using hh0.abs
  simpa [gridPoint_sub] using (tendsto_gridPoint_interpIndex hh hh0 x).sub h0

/-- A matrix coefficient continuous on the slab acts continuously on vectors. -/
private theorem continuousOn_mulVec_prod
    {P : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin N) (Fin N) ℝ}
    (hP : ContinuousOn (uncurry P) (Icc 0 T ×ˢ univ)) :
    ContinuousOn (fun p : (ℝ × EuclideanSpace ℝ (Fin n)) × (Fin N → ℝ) ↦ P p.1.1 p.1.2 *ᵥ p.2)
      ((Icc 0 T ×ˢ univ) ×ˢ univ) :=
  (continuous_fst.matrix_mulVec continuous_snd).comp_continuousOn
    ((hP.comp continuousOn_fst fun p (hp : p ∈ (Icc 0 T ×ˢ univ) ×ˢ univ) ↦ hp.1).prodMk
      continuousOn_snd)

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
  have hu : ContinuousOn (uncurry u) (Icc 0 T ×ˢ univ) := hU.continuousOn
    (Frequently.of_forall fun c ↦ (continuous_uncurry_timeInterp _ _ _ _).continuousOn)
  have hw (i : Fin n) : ContinuousOn (uncurry (w i)) (Icc 0 T ×ˢ univ) := (hW i).continuousOn
    (Frequently.of_forall fun c ↦ (continuous_uncurry_timeInterp _ _ _ _).continuousOn)
  have eU := eventually_norm_apply_sub_lt hh' hk hM hU hJ
  have eW (i : Fin n) := eventually_norm_apply_sub_lt hh' hk hM (hW i) hJ
  have eW' (i : Fin n) := eventually_norm_apply_sub_lt hh' hk hM (hW i)
    (tendsto_gridPoint_interpIndex_sub_single hh' hh0 x i)
  set ε' := ε / (μ⁻¹ + n + 3)
  have hε' : 0 < ε' := by positivity
  have eA (i : Fin n) := eventually_norm_sub_lt (φ := fun s y ζ ↦ S.A i s y *ᵥ ζ)
    (continuousOn_mulVec_prod (hA i)) hJ (hcont (hw i))
    (ζ := fun c m ↦ (1 / 2 : ℝ) • (fwdQuotFun (h c) (Pi.single i 1) (V c m) (interpIndex (h c) x)
      + fwdQuotFun (h c) (Pi.single i 1) (V c m) (interpIndex (h c) x - Pi.single i 1)))
    (fun δ hδ ↦ (((eW i) δ hδ).and ((eW' i) δ hδ)).mono fun c hc m hm ↦ by
      have := norm_add_le ((1 / 2 : ℝ) • (fwdQuotFun (h c) (Pi.single i 1) (V c m)
        (interpIndex (h c) x) - w i (m * (μ * h c)) x)) ((1 / 2 : ℝ) • (fwdQuotFun (h c)
          (Pi.single i 1) (V c m) (interpIndex (h c) x - Pi.single i 1) - w i (m * (μ * h c)) x))
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num)] at this
      calc _ = _ := by congr 1; module
        _ < δ := this.trans_lt (by linarith [(hc.1 m hm), (hc.2 m hm)])) hε'
  have eB := eventually_norm_sub_lt (φ := fun s y ζ ↦ S.B s y *ᵥ ζ) (continuousOn_mulVec_prod hB)
    hJ (hcont hu) eU hε'
  have eF := eventually_norm_sub_lt (φ := fun s y (_ : Fin N → ℝ) ↦ F s y) (k := fun c ↦ μ * h c)
    (hF.comp continuousOn_fst fun p hp ↦ hp.1) hJ (ζ := fun _ _ ↦ 0) (ζ₀ := fun _ ↦ 0)
    continuousOn_const (fun δ hδ ↦ by simp [hδ]) hε'
  filter_upwards [eventually_all.2 eA, eB, eF, eventually_all.2 fun i ↦ eW i ε' hε',
    eventually_all.2 fun i ↦ eW' i ε' hε'] with c hAc hBc hFc hWc hW'c m hm
  simp only [ha, hb, hg]
  have hε'' : ε' * (μ⁻¹ + n + 3) = ε := by
    simp only [ε']
    field_simp
  exact hε'' ▸ norm_bracket_sub_lt hμ (hWc · m hm) (hW'c · m hm) (hAc · m hm) (hBc m hm)
    (hFc m hm)

/-- The summed brackets differ from the Riemann sums of `F − ∑ᵢ Aⁱ wᵢ − B u` by `o(1)`. -/
private theorem tendsto_smul_sum_bracket_sub (hμ : 0 < μ) (hh : ∀ᶠ c in l, 0 < h c)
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
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun c ↦ (μ * h c) • ∑ m ∈ Finset.range ⌊t / (μ * h c)⌋₊,
      (((2 * n * μ)⁻¹ • ∑ i, (fwdQuotFun (h c) (Pi.single i 1) (V c m) (interpIndex (h c) x) -
          fwdQuotFun (h c) (Pi.single i 1) (V c m) (interpIndex (h c) x - Pi.single i 1)) -
        ∑ i, a c m i (interpIndex (h c) x) *ᵥ ((1 / 2 : ℝ) •
          (fwdQuotFun (h c) (Pi.single i 1) (V c m) (interpIndex (h c) x) +
            fwdQuotFun (h c) (Pi.single i 1) (V c m) (interpIndex (h c) x - Pi.single i 1))) -
        b c m (interpIndex (h c) x) *ᵥ V c m (interpIndex (h c) x) + g c m (interpIndex (h c) x)) -
        (F (m * (μ * h c)) x - ∑ i, S.A i (m * (μ * h c)) x *ᵥ w i (m * (μ * h c)) x -
          S.B (m * (μ * h c)) x *ᵥ u (m * (μ * h c)) x))) l (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ((eventually_norm_bracket_sub_lt hμ hh hh0 hM ha hb hg
    hA hB hF hU hW x (ε := ε / (t + 1)) (by have := ht.1; positivity)).and hh).mono
      fun c ⟨hc, hpos⟩ ↦ ?_
  have hkc : 0 < μ * h c := mul_pos hμ hpos
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hkc.le]
  have hq : (⌊t / (μ * h c)⌋₊ : ℝ) * (μ * h c) ≤ t :=
    (le_div_iff₀ hkc).1 (Nat.floor_le (div_nonneg ht.1 hkc.le))
  have hsum := (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun m hm ↦ (hc m
    ⟨by positivity, ((mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_range.1 hm).le)
      hkc.le).trans hq).trans ht.2⟩).le).trans_eq (by rw [Finset.card_range, nsmul_eq_mul]))
  have h1 : μ * h c * (⌊t / (μ * h c)⌋₊ * (ε / (t + 1))) ≤ t * (ε / (t + 1)) := by
    rw [← mul_assoc, mul_comm (μ * h c)]
    exact mul_le_mul_of_nonneg_right hq (by have := ht.1; positivity)
  have h2 : t * (ε / (t + 1)) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ (by linarith [ht.1])]
    nlinarith
  exact ((mul_le_mul_of_nonneg_left hsum hkc.le).trans h1).trans_lt h2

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
  have hu : ContinuousOn (uncurry u) (Icc 0 T ×ˢ univ) := hU.continuousOn
    (Frequently.of_forall fun c ↦ (continuous_uncurry_timeInterp _ _ _ _).continuousOn)
  have hw (i : Fin n) : ContinuousOn (uncurry (w i)) (Icc 0 T ×ˢ univ) := (hW i).continuousOn
    (Frequently.of_forall fun c ↦ (continuous_uncurry_timeInterp _ _ _ _).continuousOn)
  have hline : MapsTo (fun s : ℝ ↦ (s, x)) (Icc 0 t) (Icc 0 T ×ˢ univ) :=
    fun s hs ↦ ⟨⟨hs.1, hs.2.trans ht.2⟩, mem_univ _⟩
  have hcx := (by fun_prop : Continuous fun s : ℝ ↦ ((s, x) : ℝ × EuclideanSpace ℝ (Fin n)))
  have hmv {P : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin N) (Fin N) ℝ}
      {f : ℝ → EuclideanSpace ℝ (Fin n) → Fin N → ℝ}
      (hP : ContinuousOn (uncurry P) (Icc 0 T ×ˢ univ))
      (hf : ContinuousOn (uncurry f) (Icc 0 T ×ˢ univ)) :
      ContinuousOn (fun s ↦ P s x *ᵥ f s x) (Icc 0 t) :=
    (continuous_fst.matrix_mulVec continuous_snd).comp_continuousOn
      ((hP.comp hcx.continuousOn hline).prodMk (hf.comp hcx.continuousOn hline))
  have hG : ContinuousOn (fun s ↦ F s x - ∑ i, S.A i s x *ᵥ w i s x - S.B s x *ᵥ u s x)
      (Icc 0 t) := ((hF.comp hcx.continuousOn hline).sub
        (continuousOn_finsetSum _ fun i _ ↦ hmv (hA i) (hw i))).sub (hmv hB hu)
  have herr := tendsto_smul_sum_bracket_sub hμ hh hh0 hM ha hb hg hA hB hF hU hW ht x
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
