/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Friedrichs.Compactness
public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Friedrichs.Limit
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Algebra.Order.Floor.Semifield
import TauCeti.Analysis.Calculus.FDeriv.Slab
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import TauCeti.Analysis.PDE.SymmetricHyperbolic.Lattice.Restriction.Coefficients
import TauCeti.Analysis.PDE.SymmetricHyperbolic.Lattice.Restriction.HigherNorm
import TauCeti.Data.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# Existence for symmetric hyperbolic systems with `A⁰ = 1`

Let `A⁰ = 1`, let the `Aʲ` be symmetric, let the coefficients be `C_b^∞` and the data `u₀` and
`F` smooth with compact support. Then the system has a classical solution on `[0, T]` with
`u(0) = u₀` which vanishes outside a ball (`exists_isClassicalSolution_of_A0_eq_one`).

The solution is a uniform limit, along a subsequence, of Friedrichs' scheme with the meshes
`h_l = 1/(l + 1)`, the time steps `k_l = μ h_l` and the mesh ratio `μ = 1/(n N C + 1)`, where `C`
bounds the entries of the `Aʲ`; this `μ` satisfies the CFL condition. The coefficients and data
sampled at the lattice points satisfy the hypotheses of the compactness theorem
`exists_strictMono_tendstoUniformlyOn_friedrichsIter`, so along a subsequence the space-time
interpolants of the iterates and of their difference quotients converge uniformly on
`[0, T + 1] × ℝⁿ` to `u` and `wᵢ`. The limit satisfies
`u(t, x) = u(0, x) + ∫₀ᵗ (F − ∑ᵢ Aⁱ wᵢ − B u)(s, x) ds`
(`eq_add_integral_of_tendstoUniformlyOn_friedrichsIter`) and `∂ᵢ u = wᵢ`
(`hasDerivAt_of_tendstoUniformlyOn_timeInterp`), so it is a classical solution
(`LinearSystem.isClassicalSolution_of_eq_add_integral`).

## References

* F. John, *Partial Differential Equations*, 4th ed., Springer, 1982, Ch. 5 §3 (b).
-/

public section

open Filter Function Matrix Set
open scoped ContDiff Topology

namespace TauCeti.SymmetricHyperbolic

variable {n N : ℕ}

/-! ### A classical solution from the integrated equation -/

/-- **A classical solution from the integrated equation.** Let `A⁰ = 1` and let
`u(t, x) = u(0, x) + ∫₀ᵗ (F − ∑ᵢ Aⁱ wᵢ − B u)(s, x) ds` with `∂ᵢ u = wᵢ` for `t ∈ [0, T']`, where
the coefficients, `F`, `u` and the `wᵢ` are continuous on `[0, T'] × ℝⁿ`. Then `u` is a classical
solution of `L u = F` on `[0, T]` for every `T < T'`: it is `C¹` on the closed slab by
`TauCeti.contDiffOn_uncurry_Icc_of_eq_add_integral`, and the equation holds because
`∂ₜ u = F − ∑ᵢ Aⁱ wᵢ − B u` by the fundamental theorem of calculus. -/
theorem LinearSystem.isClassicalSolution_of_eq_add_integral {S : LinearSystem n N}
    {F u : ℝ → EuclideanSpace ℝ (Fin n) → Fin N → ℝ}
    {w : Fin n → ℝ → EuclideanSpace ℝ (Fin n) → Fin N → ℝ} {T T' : ℝ}
    (hA0 : ∀ t ∈ Ioo 0 T, ∀ x, S.A0 t x = 1) (hTT : T < T')
    (hA : ∀ i, ContinuousOn (uncurry (S.A i)) (Icc 0 T' ×ˢ univ))
    (hB : ContinuousOn (uncurry S.B) (Icc 0 T' ×ˢ univ))
    (hF : ContinuousOn (uncurry F) (Icc 0 T' ×ˢ univ))
    (hu : ContinuousOn (uncurry u) (Icc 0 T' ×ˢ univ))
    (hw : ∀ i, ContinuousOn (uncurry (w i)) (Icc 0 T' ×ˢ univ))
    (hint : ∀ t ∈ Icc 0 T', ∀ x, u t x = u 0 x +
      ∫ s in 0..t, (F s x - ∑ i, S.A i s x *ᵥ w i s x - S.B s x *ᵥ u s x))
    (hder : ∀ t ∈ Icc 0 T', ∀ x i,
      HasDerivAt (fun r : ℝ ↦ u t (x + r • EuclideanSpace.single i 1)) (w i t x) 0) :
    S.IsClassicalSolution F T u := by
  set G : ℝ → EuclideanSpace ℝ (Fin n) → Fin N → ℝ :=
    fun s x ↦ F s x - ∑ i, S.A i s x *ᵥ w i s x - S.B s x *ᵥ u s x with hG
  have hGc : ContinuousOn (uncurry G) (Icc 0 T' ×ˢ univ) :=
    (hF.sub (continuousOn_finsetSum _ fun i _ ↦
      (continuous_fst.matrix_mulVec continuous_snd).comp_continuousOn ((hA i).prodMk (hw i)))).sub
      ((continuous_fst.matrix_mulVec continuous_snd).comp_continuousOn (hB.prodMk hu))
  have hC1 := contDiffOn_uncurry_Icc_of_eq_add_integral hTT hint hder hGc hw
  refine (S.isClassicalSolution_iff F T u).2 ⟨hC1, fun t ht x ↦ ?_⟩
  have htT' : t ∈ Ioo 0 T' := ⟨ht.1, ht.2.trans hTT⟩
  have hc : ContinuousOn (fun s ↦ G s x) (Icc 0 T') :=
    hGc.comp (Continuous.continuousOn (by fun_prop :
      Continuous fun s : ℝ ↦ ((s, x) : ℝ × EuclideanSpace ℝ (Fin n)))) fun s hs ↦ ⟨hs, mem_univ _⟩
  have hdt : HasDerivAt (fun s ↦ u s x) (G t x) t :=
    ((intervalIntegral.integral_hasDerivAt_right
      ((hc.mono (Icc_subset_Icc_right htT'.2.le)).intervalIntegrable_of_Icc ht.1.le)
      ((hc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t htT')
      (hc.continuousAt (Icc_mem_nhds htT'.1 htT'.2))).const_add (u 0 x)).congr_of_eventuallyEq
      (eventually_of_mem (Ioo_mem_nhds htT'.1 htT'.2) fun s hs ↦
        hint s (Ioo_subset_Icc_self hs) x)
  have hd : DifferentiableAt ℝ (uncurry u) (t, x) :=
    (hC1.differentiableOn one_ne_zero (t, x) ⟨Ioo_subset_Icc_self ht, mem_univ _⟩).differentiableAt
      (prod_mem_nhds (Icc_mem_nhds ht.1 ht.2) univ_mem)
  have hdx : DifferentiableAt ℝ (u t) x :=
    hd.comp (f := fun y ↦ (t, y)) x ((differentiableAt_const _).prodMk differentiableAt_id)
  have hfd (i : Fin n) : fderiv ℝ (u t) x (EuclideanSpace.single i 1) = w i t x := by
    have hl : HasLineDerivAt ℝ (u t) (w i t x) x (EuclideanSpace.single i 1) :=
      hder t (Ioo_subset_Icc_self htT') x i
    rw [← DifferentiableAt.lineDeriv_eq_fderiv hdx, hl.lineDeriv]
  rw [LinearSystem.apply_def, hA0 t ht x, one_mulVec, hdt.deriv]
  simp only [hfd, hG]
  abel

/-! ### Sampling smooth coefficients and data -/

/-- The CFL condition for the mesh ratio `μ = 1/(n N K + 1)` when the entries of `A` are
bounded by `K`: then `|ξ ⬝ᵥ A ξ| ≤ N K (ξ ⬝ᵥ ξ)` and `n μ N K ≤ 1`. -/
private theorem cfl_of_abs_le {K : ℝ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : ∀ p q, |A p q| ≤ K) (ξ : Fin N → ℝ) :
    n * (n * N * K + 1)⁻¹ * |ξ ⬝ᵥ (A *ᵥ ξ)| ≤ ξ ⬝ᵥ ξ := by
  rcases N.eq_zero_or_pos with rfl | hN
  · simp
  have hK : 0 ≤ K := (abs_nonneg _).trans (hA ⟨0, hN⟩ ⟨0, hN⟩)
  have hAξ : |ξ ⬝ᵥ (A *ᵥ ξ)| ≤ N * K * (ξ ⬝ᵥ ξ) :=
    abs_dotProduct_le_mul_dotProduct_self_of_dotProduct_self_le (by positivity)
      ((dotProduct_self_mulVec_le_of_abs_le hA ξ).trans_eq (by simp only [Fintype.card_fin]; ring))
  have hξ := dotProduct_self_nonneg ξ
  have hD : (0 : ℝ) < n * N * K + 1 := by positivity
  calc (n : ℝ) * (n * N * K + 1)⁻¹ * |ξ ⬝ᵥ (A *ᵥ ξ)|
      ≤ n * (n * N * K + 1)⁻¹ * (N * K * (ξ ⬝ᵥ ξ)) := by gcongr
    _ = n * N * K / (n * N * K + 1) * (ξ ⬝ᵥ ξ) := by rw [div_eq_mul_inv]; ring
    _ ≤ 1 * (ξ ⬝ᵥ ξ) := by gcongr; rw [div_le_one hD]; linarith
    _ = ξ ⬝ᵥ ξ := one_mul _

/-- The entries of the time slices of a smooth matrix coefficient are smooth. -/
private theorem contDiff_entry {P : ℝ × EuclideanSpace ℝ (Fin n) → Matrix (Fin N) (Fin N) ℝ}
    (hP : ContDiff ℝ ∞ fun p ↦ of.symm (P p)) (t : ℝ) (p q : Fin N) (k : ℕ) :
    ContDiff ℝ k fun y ↦ P (t, y) p q :=
  ((contDiff_pi.1 (contDiff_pi.1 hP p) q).comp (contDiff_const.prodMk contDiff_id)).of_le
    (by exact_mod_cast le_top)

/-- The derivatives of an entry of a time slice of a smooth matrix coefficient are bounded by
the joint derivatives of the coefficient. -/
private theorem norm_iteratedFDeriv_entry_le
    {P : ℝ × EuclideanSpace ℝ (Fin n) → Matrix (Fin N) (Fin N) ℝ}
    (hP : ContDiff ℝ ∞ fun p ↦ of.symm (P p)) (m : ℕ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (p q : Fin N) :
    ‖iteratedFDeriv ℝ m (fun y ↦ P (t, y) p q) x‖ ≤
      ‖iteratedFDeriv ℝ m (fun p ↦ of.symm (P p)) (t, x)‖ := by
  set L : (Fin N → Fin N → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) q).comp
      (ContinuousLinearMap.proj (φ := fun _ : Fin N ↦ Fin N → ℝ) p)
  have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun v ↦ by
    simpa [L] using (norm_le_pi_norm (v p) q).trans (norm_le_pi_norm v p)
  have hs : ContDiff ℝ ∞ fun y ↦ of.symm (P (t, y)) :=
    hP.comp (contDiff_const.prodMk contDiff_id)
  calc ‖iteratedFDeriv ℝ m (fun y ↦ P (t, y) p q) x‖
      = ‖iteratedFDeriv ℝ m (L ∘ fun y ↦ of.symm (P (t, y))) x‖ := rfl
    _ ≤ ‖L‖ * ‖iteratedFDeriv ℝ m (fun y ↦ of.symm (P (t, y))) x‖ :=
      L.norm_iteratedFDeriv_comp_left hs.contDiffAt (by exact_mod_cast le_top)
    _ ≤ 1 * ‖iteratedFDeriv ℝ m (fun p ↦ of.symm (P p)) (t, x)‖ := by
      gcongr
      exact hP.contDiffAt.norm_iteratedFDeriv_prod_right_le m (by exact_mod_cast le_top)
    _ = _ := one_mul _

/-- Smooth compactly supported data vanish outside a ball and have derivatives up to order `r`
bounded by one constant. -/
private theorem exists_ball_and_bound {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E → G} (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) (r : ℕ) :
    ∃ R ≥ 0, ∃ C, (∀ y, f y ≠ 0 → ‖y‖ ≤ R) ∧ ∀ k ≤ r, ∀ y, ‖iteratedFDeriv ℝ k f y‖ ≤ C := by
  obtain ⟨R, hR⟩ := hfc.isCompact.isBounded.subset_closedBall 0
  choose C hC using fun k : ℕ ↦ (hf.continuous_iteratedFDeriv (m := k)
    (by exact_mod_cast le_top)).bounded_above_of_compact_support (hfc.iteratedFDeriv k)
  refine ⟨max R 0, le_max_right _ _, ∑ k ∈ Finset.range (r + 1), |C k|, fun y hy ↦ ?_,
    fun k hk y ↦ (hC k y).trans ((le_abs_self _).trans
      (Finset.single_le_sum (fun k _ ↦ abs_nonneg (C k)) (Finset.mem_range.2 (by omega))))⟩
  exact (mem_closedBall_zero_iff.1 (hR (subset_tsupport f hy))).trans (le_max_left _ _)

/-- A point of norm greater than `√n R` lies outside the cube `‖x‖_∞ ≤ R`. -/
private theorem exists_lt_abs_of_sqrt_mul_lt_norm {R : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : √n * R < ‖x‖) : ∃ i, R < |x i| := by
  rcases lt_or_ge R 0 with hR | hR
  · rcases n.eq_zero_or_pos with rfl | hn
    · simp [Subsingleton.elim x 0] at hx
    · exact ⟨⟨0, hn⟩, hR.trans_le (abs_nonneg _)⟩
  by_contra! H
  refine hx.not_ge ((PiLp.norm_le_sqrt_card_mul_norm_ofLp x).trans ?_)
  rw [Fintype.card_fin]
  gcongr
  exact (pi_norm_le_iff_of_nonneg hR).2 fun i ↦ by simpa using H i

/-! ### The limit of the scheme -/

open LatticeGrid

/-- The uniform limits of the scheme run with sampled coefficients, sources and initial values
form a classical solution with initial value `u₀`. -/
private theorem isClassicalSolution_of_tendstoUniformlyOn {ι : Type*} {l : Filter ι} [l.NeBot]
    (hn : n ≠ 0) {S : LinearSystem n N} (hA0 : ∀ t x, S.A0 t x = 1)
    {F u : ℝ → EuclideanSpace ℝ (Fin n) → Fin N → ℝ} {u₀ : EuclideanSpace ℝ (Fin n) → Fin N → ℝ}
    {w : Fin n → ℝ → EuclideanSpace ℝ (Fin n) → Fin N → ℝ} {μ T : ℝ} (hμ : 0 < μ) (hT : 0 ≤ T)
    {h : ι → ℝ} (hh : ∀ c, 0 < h c) (hh0 : Tendsto h l (𝓝 0))
    {a : ι → ℕ → Fin n → (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ}
    {b : ι → ℕ → (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ} {g : ι → ℕ → State n N}
    {v₀ : ι → State n N}
    (ha : ∀ c m i j, a c m i j = S.A i (m * (μ * h c)) (gridPoint (h c) j))
    (hb : ∀ c m j, b c m j = S.B (m * (μ * h c)) (gridPoint (h c) j))
    (hg : ∀ c m j, g c m j = F (m * (μ * h c)) (gridPoint (h c) j))
    (hv₀ : ∀ c j, v₀ c j = u₀ (gridPoint (h c) j))
    (hA : ∀ i, Continuous (uncurry (S.A i))) (hB : Continuous (uncurry S.B))
    (hF : Continuous (uncurry F)) (hu₀ : Continuous u₀)
    (hU : TendstoUniformlyOn (fun c (p : ℝ × EuclideanSpace ℝ (Fin n)) ↦
      timeInterp (h c) (μ * h c) ⌈(T + 1) / (μ * h c)⌉₊
        (fun m ↦ ⇑(friedrichsIter (h c) (μ * h c) (a c) (b c) (g c) (v₀ c) m)) p.1 p.2)
      (uncurry u) l (Icc 0 (T + 1) ×ˢ univ))
    (hW : ∀ i, TendstoUniformlyOn (fun c (p : ℝ × EuclideanSpace ℝ (Fin n)) ↦
      timeInterp (h c) (μ * h c) ⌈(T + 1) / (μ * h c)⌉₊ (fun m ↦ fwdQuotFun (h c) (Pi.single i 1)
        ⇑(friedrichsIter (h c) (μ * h c) (a c) (b c) (g c) (v₀ c) m)) p.1 p.2)
      (uncurry (w i)) l (Icc 0 (T + 1) ×ˢ univ)) :
    S.IsClassicalSolution F T u ∧ u 0 = u₀ := by
  have hk (c : ι) : 0 < μ * h c := mul_pos hμ (hh c)
  have hk0 : Tendsto (fun c ↦ μ * h c) l (𝓝 0) := by simpa using hh0.const_mul μ
  have hM : ∀ᶠ c in l, T + 1 ≤ ⌈(T + 1) / (μ * h c)⌉₊ * (μ * h c) :=
    Eventually.of_forall fun c ↦ le_ceil_div_mul (hk c)
  have hu := hU.continuousOn
    (Frequently.of_forall fun c ↦ (continuous_uncurry_timeInterp _ _ _ _).continuousOn)
  have hw (i : Fin n) := (hW i).continuousOn
    (Frequently.of_forall fun c ↦ (continuous_uncurry_timeInterp _ _ _ _).continuousOn)
  have hu0 : u 0 = u₀ := funext fun x ↦ by
    refine tendsto_nhds_unique (tendsto_apply_floor_of_tendstoUniformlyOn_timeInterp
      (Eventually.of_forall fun c ↦ (hh c).ne') hh0 (Eventually.of_forall hk) hk0 hM hU
      ⟨le_rfl, by linarith⟩ x) ?_
    simpa only [zero_div, Nat.floor_zero, friedrichsIter_zero, hv₀, Function.comp_def] using
      (hu₀.tendsto x).comp
        (tendsto_gridPoint_interpIndex (Eventually.of_forall fun c ↦ (hh c).ne') hh0 x)
  refine ⟨LinearSystem.isClassicalSolution_of_eq_add_integral (fun t _ x ↦ hA0 t x)
    (lt_add_one T) (fun i ↦ (hA i).continuousOn) hB.continuousOn hF.continuousOn hu hw
    (fun t ht x ↦ eq_add_integral_of_tendstoUniformlyOn_friedrichsIter hn hμ hh0 hM ha hb hg
      (fun i ↦ (hA i).continuousOn) hB.continuousOn hF.continuousOn hU hW ht x)
    (fun t ht x i ↦ hasDerivAt_of_tendstoUniformlyOn_timeInterp
      (Eventually.of_forall hh) hh0 hU (hW i) ht x), hu0⟩

/-- Existence under explicit bounds: a mesh ratio satisfying the CFL condition, bounds of order
at most `n + 3` on the entries of the coefficients and on the data, and data vanishing outside
the cube `‖x‖_∞ ≤ R`. -/
private theorem exists_isClassicalSolution_of_bounds (hn : n ≠ 0) {S : LinearSystem n N}
    (hA0 : ∀ t x, S.A0 t x = 1) (hsymm : ∀ j t x, (S.A j t x).IsSymm)
    (hAs : ∀ j, ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (S.A j p.1 p.2))
    (hBs : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (S.B p.1 p.2))
    {μ K C₀ C₁ R T : ℝ} (hμ : 0 < μ)
    (hcfl : ∀ j t x (ξ : Fin N → ℝ), n * μ * |ξ ⬝ᵥ (S.A j t x *ᵥ ξ)| ≤ ξ ⬝ᵥ ξ)
    (hAK : ∀ j t p q, ∀ k ≤ n + 3, ∀ x, ‖iteratedFDeriv ℝ k (fun y ↦ S.A j t y p q) x‖ ≤ K)
    (hBK : ∀ t p q, ∀ k ≤ n + 3, ∀ x, ‖iteratedFDeriv ℝ k (fun y ↦ S.B t y p q) x‖ ≤ K)
    {u₀ : EuclideanSpace ℝ (Fin n) → Fin N → ℝ} (hu₀ : ContDiff ℝ ∞ u₀)
    (hu₀C : ∀ k ≤ n + 3, ∀ x, ‖iteratedFDeriv ℝ k u₀ x‖ ≤ C₀)
    {F : ℝ → EuclideanSpace ℝ (Fin n) → Fin N → ℝ} (hF : ContDiff ℝ ∞ (uncurry F))
    (hFC : ∀ t, ∀ k ≤ n + 3, ∀ x, ‖iteratedFDeriv ℝ k (F t) x‖ ≤ C₁) (hR : 0 ≤ R)
    (hu₀R : ∀ x, u₀ x ≠ 0 → ∀ i, |x i| ≤ R) (hFR : ∀ t x, F t x ≠ 0 → ∀ i, |x i| ≤ R)
    (hT : 0 ≤ T) :
    ∃ u : ℝ → EuclideanSpace ℝ (Fin n) → Fin N → ℝ, S.IsClassicalSolution F T u ∧ u 0 = u₀ ∧
      ∃ R, ∀ t ∈ Icc 0 T, ∀ x, R < ‖x‖ → u t x = 0 := by
  set h : ℕ → ℝ := fun l ↦ 1 / ((l : ℝ) + 1)
  have hh (l : ℕ) : h l ∈ Ioc 0 1 :=
    ⟨by positivity, by rw [div_le_one (by positivity)]; linarith [l.cast_nonneg (α := ℝ)]⟩
  have hFs (t : ℝ) : ContDiff ℝ (n + 3 : ℕ) (F t) :=
    (hF.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)
  obtain ⟨φ, hφ, u, w, -, -, hsupp, hU, hW⟩ := exists_strictMono_tendstoUniformlyOn_friedrichsIter
    (T := T) (R := R) (h := h) (J := fun l ↦ ⌊R / h l⌋)
    (a := fun l m i j ↦ S.A i (m * (μ * h l)) (gridPoint (h l) j))
    (b := fun l m j ↦ S.B (m * (μ * h l)) (gridPoint (h l) j))
    (g := fun l m ↦ Finsupp.ofSupportFinite _
      (finite_support_comp_gridPoint (hh l).1 (hFR (m * (μ * h l)))))
    (u₀ := fun l ↦ Finsupp.ofSupportFinite _ (finite_support_comp_gridPoint (hh l).1 hu₀R))
    hn hμ hh (fun _ _ i _ ↦ hsymm i _ _) (fun _ _ i _ ξ ↦ hcfl i _ _ ξ)
    (fun l m γ hγ i j ξ ↦ dotProduct_self_fwdQuotFunPow_comp_gridPoint_mulVec_le
      (fun p q ↦ contDiff_entry (hAs i) _ p q _) (fun p q ↦ hAK i _ p q _ hγ) (h l) j ξ)
    (fun l m γ hγ j ξ ↦ dotProduct_self_fwdQuotFunPow_comp_gridPoint_mulVec_le
      (fun p q ↦ contDiff_entry hBs _ p q _) (fun p q ↦ hBK _ p q _ hγ) (h l) j ξ)
    (fun l ↦ higherGridNorm_ofSupportFinite_comp_gridPoint_le_of_le_one (hh l).1 (hh l).2 hR
      hu₀R (hu₀.of_le (by simp)) hu₀C)
    (fun l m ↦ higherGridNorm_ofSupportFinite_comp_gridPoint_le_of_le_one (hh l).1 (hh l).2 hR
      (hFR _) (hFs _) (hFC _))
    (fun l ↦ by nlinarith [Int.sub_floor_div_mul_nonneg R (hh l).1])
    (fun l ↦ abs_le_floor_of_mem_support_ofSupportFinite_comp_gridPoint (hh l).1 hu₀R)
    (fun l m ↦ abs_le_floor_of_mem_support_ofSupportFinite_comp_gridPoint (hh l).1 (hFR _))
  obtain ⟨hcl, hu0⟩ := isClassicalSolution_of_tendstoUniformlyOn (l := atTop) hn hA0 hμ hT
    (h := fun c ↦ h (φ c)) (fun c ↦ (hh (φ c)).1)
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
    (fun _ _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun i ↦ (hAs i).continuous) hBs.continuous hF.continuous hu₀.continuous hU
    (fun i ↦ by simpa only [coe_fwdQuot] using hW i)
  exact ⟨u, hcl, hu0, √n * (R + 3 + (T + 1) / μ), fun t _ x hx ↦
    (hsupp t x _ (exists_lt_abs_of_sqrt_mul_lt_norm hx).choose_spec).1⟩

/-- **Existence for `A⁰ = 1`.** For a system with `n ≥ 1`, `A⁰ = 1`, symmetric `Aʲ`,
coefficients `C_b^∞` (smooth with bounded derivatives of every order) and smooth compactly
supported data `u₀` and `F`, there is a classical solution of `L u = F` on `[0, T]`, `T > 0`, with
`u(0) = u₀` which vanishes outside a ball. It is constructed as a uniform limit, along a
subsequence, of Friedrichs' scheme with the mesh ratio `μ = 1/(n N C + 1)`, which satisfies the
CFL condition when `C` bounds the entries of the `Aʲ`. -/
theorem exists_isClassicalSolution_of_A0_eq_one [NeZero n] {S : LinearSystem n N}
    (hA0 : ∀ t x, S.A0 t x = 1) (hsymm : ∀ j t x, (S.A j t x).IsSymm)
    (hAs : ∀ j, ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin n) =>
      Matrix.of.symm (S.A j p.1 p.2))
    (hBs : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin n) => Matrix.of.symm (S.B p.1 p.2))
    (hbd : ∀ m : ℕ, ∃ C, ∀ p : ℝ × EuclideanSpace ℝ (Fin n),
      (∀ j, ‖iteratedFDeriv ℝ m (fun q : ℝ × EuclideanSpace ℝ (Fin n) =>
        Matrix.of.symm (S.A j q.1 q.2)) p‖ ≤ C) ∧
      ‖iteratedFDeriv ℝ m (fun q : ℝ × EuclideanSpace ℝ (Fin n) =>
        Matrix.of.symm (S.B q.1 q.2)) p‖ ≤ C)
    {u₀ : EuclideanSpace ℝ (Fin n) → Fin N → ℝ} (hu₀ : ContDiff ℝ ∞ u₀)
    (hu₀c : HasCompactSupport u₀) {F : ℝ → EuclideanSpace ℝ (Fin n) → Fin N → ℝ}
    (hF : ContDiff ℝ ∞ (uncurry F)) (hFc : HasCompactSupport (uncurry F)) {T : ℝ} (hT : 0 < T) :
    ∃ u : ℝ → EuclideanSpace ℝ (Fin n) → Fin N → ℝ, S.IsClassicalSolution F T u ∧ u 0 = u₀ ∧
      ∃ R, ∀ t ∈ Icc 0 T, ∀ x, R < ‖x‖ → u t x = 0 := by
  choose C hC using hbd
  set K := ∑ m ∈ Finset.range (n + 4), |C m|
  have hCK (m : ℕ) (hm : m ≤ n + 3) : C m ≤ K := (le_abs_self _).trans
    (Finset.single_le_sum (fun m _ ↦ abs_nonneg (C m)) (Finset.mem_range.2 (by omega)))
  have hC0 : 0 ≤ C 0 := (norm_nonneg _).trans (hC 0 0).2
  obtain ⟨R₀, hR₀, C₀, hu₀R, hu₀C⟩ := exists_ball_and_bound hu₀ hu₀c (n + 3)
  obtain ⟨R₁, -, C₁, hFR, hFC⟩ := exists_ball_and_bound hF hFc (n + 3)
  have habs (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) : |x i| ≤ ‖x‖ := by
    simpa using PiLp.norm_apply_le x i
  exact exists_isClassicalSolution_of_bounds (NeZero.ne n) hA0 hsymm hAs hBs
    (μ := (n * N * C 0 + 1)⁻¹) (by positivity)
    (fun j t x ξ ↦ cfl_of_abs_le (fun p q ↦ by
      simpa using (norm_iteratedFDeriv_entry_le (hAs j) 0 t x p q).trans ((hC 0 (t, x)).1 j)) ξ)
    (fun j t p q k hk x ↦ (norm_iteratedFDeriv_entry_le (hAs j) k t x p q).trans
      (((hC k (t, x)).1 j).trans (hCK k hk)))
    (fun t p q k hk x ↦ (norm_iteratedFDeriv_entry_le hBs k t x p q).trans
      ((hC k (t, x)).2.trans (hCK k hk)))
    hu₀ hu₀C hF (fun t k hk x ↦ (hF.contDiffAt.norm_iteratedFDeriv_prod_right_le k
      (by exact_mod_cast le_top)).trans (hFC k hk (t, x))) (le_max_of_le_left hR₀)
    (fun x hx i ↦ ((habs x i).trans (hu₀R x hx)).trans (le_max_left _ _))
    (fun t x hx i ↦ (((habs x i).trans (norm_snd_le ((t, x) : ℝ × _))).trans
      (hFR (t, x) hx)).trans (le_max_right _ _)) hT.le

end TauCeti.SymmetricHyperbolic
