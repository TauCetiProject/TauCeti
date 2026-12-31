/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Friedrichs.Compactness
public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Friedrichs.Limit
public import TauCeti.Analysis.PDE.SymmetricHyperbolic.IntegralEquation
import TauCeti.Algebra.Order.Floor.Semifield
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.ContDiff.Matrix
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
`u(0) = u₀` which vanishes outside a ball (`exists_isClassicalSolution_of_A0_eq_one`). The proof
uses only derivatives up to order `n + 3`, which the energy estimates of the scheme need, so the
theorem holds for coefficients and data of class `C^(n+3)` with bounded derivatives up to that
order (`exists_isClassicalSolution_of_A0_eq_one_of_contDiff`).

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

/-! ### The limit of the scheme -/

open LatticeGrid

/-- **The limit of the scheme is a classical solution.** Let `n ≥ 1` and `A⁰ = 1` on
`(0, T) × ℝⁿ`, and run Friedrichs' scheme with eventually positive meshes `h c`, `h → 0`, time
steps `k = μ h`, `μ > 0`, and with coefficients, sources and initial values sampled at the
lattice points from `Aⁱ`, `B`, `F` continuous on `[0, T + 1] × ℝⁿ` and continuous `u₀`. If the
space-time interpolants with `⌈(T + 1)/k⌉₊` time steps of the iterates and of their forward
difference quotients converge uniformly on `[0, T + 1] × ℝⁿ` to `u` and `wᵢ`, then `u` is a
classical solution of `L u = F` on `[0, T]` with `u(0) = u₀`. This identifies every subsequential
limit given by `exists_strictMono_tendstoUniformlyOn_friedrichsIter`. -/
theorem isClassicalSolution_and_apply_zero_of_tendstoUniformlyOn_friedrichsIter
    {ι : Type*} {l : Filter ι} [l.NeBot] (hn : n ≠ 0) {S : LinearSystem n N}
    {F u : ℝ → EuclideanSpace ℝ (Fin n) → Fin N → ℝ} {u₀ : EuclideanSpace ℝ (Fin n) → Fin N → ℝ}
    {w : Fin n → ℝ → EuclideanSpace ℝ (Fin n) → Fin N → ℝ} {μ T : ℝ}
    (hA0 : ∀ t ∈ Ioo 0 T, ∀ x, S.A0 t x = 1) (hμ : 0 < μ) (hT : 0 ≤ T)
    {h : ι → ℝ} (hh : ∀ᶠ c in l, 0 < h c) (hh0 : Tendsto h l (𝓝 0))
    {a : ι → ℕ → Fin n → (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ}
    {b : ι → ℕ → (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ} {g : ι → ℕ → State n N}
    {v₀ : ι → State n N}
    (ha : ∀ c m i j, a c m i j = S.A i (m * (μ * h c)) (gridPoint (h c) j))
    (hb : ∀ c m j, b c m j = S.B (m * (μ * h c)) (gridPoint (h c) j))
    (hg : ∀ c m j, g c m j = F (m * (μ * h c)) (gridPoint (h c) j))
    (hv₀ : ∀ c j, v₀ c j = u₀ (gridPoint (h c) j))
    (hA : ∀ i, ContinuousOn (uncurry (S.A i)) (Icc 0 (T + 1) ×ˢ univ))
    (hB : ContinuousOn (uncurry S.B) (Icc 0 (T + 1) ×ˢ univ))
    (hF : ContinuousOn (uncurry F) (Icc 0 (T + 1) ×ˢ univ)) (hu₀ : Continuous u₀)
    (hU : TendstoUniformlyOn (fun c (p : ℝ × EuclideanSpace ℝ (Fin n)) ↦
      timeInterp (h c) (μ * h c) ⌈(T + 1) / (μ * h c)⌉₊
        (fun m ↦ ⇑(friedrichsIter (h c) (μ * h c) (a c) (b c) (g c) (v₀ c) m)) p.1 p.2)
      (uncurry u) l (Icc 0 (T + 1) ×ˢ univ))
    (hW : ∀ i, TendstoUniformlyOn (fun c (p : ℝ × EuclideanSpace ℝ (Fin n)) ↦
      timeInterp (h c) (μ * h c) ⌈(T + 1) / (μ * h c)⌉₊ (fun m ↦ fwdQuotFun (h c) (Pi.single i 1)
        ⇑(friedrichsIter (h c) (μ * h c) (a c) (b c) (g c) (v₀ c) m)) p.1 p.2)
      (uncurry (w i)) l (Icc 0 (T + 1) ×ˢ univ)) :
    S.IsClassicalSolution F T u ∧ u 0 = u₀ := by
  have hk : ∀ᶠ c in l, 0 < μ * h c := hh.mono fun c hc ↦ mul_pos hμ hc
  have hh' : ∀ᶠ c in l, h c ≠ 0 := hh.mono fun c hc ↦ hc.ne'
  have hk0 : Tendsto (fun c ↦ μ * h c) l (𝓝 0) := by simpa using hh0.const_mul μ
  have hM : ∀ᶠ c in l, T + 1 ≤ ⌈(T + 1) / (μ * h c)⌉₊ * (μ * h c) :=
    hk.mono fun c hc ↦ le_ceil_div_mul hc
  have hu := continuousOn_of_tendstoUniformlyOn_timeInterp hU
  have hw (i : Fin n) := continuousOn_of_tendstoUniformlyOn_timeInterp (hW i)
  have hu0 : u 0 = u₀ := funext fun x ↦ by
    refine tendsto_nhds_unique (tendsto_apply_floor_of_tendstoUniformlyOn_timeInterp hh' hh0 hk
      hk0 hM hU ⟨le_rfl, by linarith⟩ x) ?_
    simpa only [zero_div, Nat.floor_zero, friedrichsIter_zero, hv₀, Function.comp_def] using
      (hu₀.tendsto x).comp (tendsto_gridPoint_interpIndex hh' hh0 x)
  have hsub : Icc 0 T ×ˢ univ ⊆ Icc 0 (T + 1) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n))) :=
    prod_mono (Icc_subset_Icc_right (by linarith)) subset_rfl
  refine ⟨LinearSystem.isClassicalSolution_of_eq_add_integral hA0 (fun i ↦ (hA i).mono hsub)
    (hB.mono hsub) (hF.mono hsub) (hu.mono hsub) (fun i ↦ (hw i).mono hsub)
    (fun t ht x ↦ eq_add_integral_of_tendstoUniformlyOn_friedrichsIter hn hμ hh0 hM ha hb hg
      hA hB hF hU hW ⟨ht.1, by linarith [ht.2]⟩ x)
    (fun t ht x i ↦ hasDerivAt_of_tendstoUniformlyOn_timeInterp hh hh0 hU (hW i)
      ⟨ht.1, by linarith [ht.2]⟩ x), hu0⟩

/-- Existence under explicit bounds: a mesh ratio satisfying the CFL condition, bounds of order
at most `n + 3` on the entries of the coefficients and on the data, and data vanishing outside
the cube `‖x‖_∞ ≤ R`. -/
private theorem exists_isClassicalSolution_of_bounds (hn : n ≠ 0) {S : LinearSystem n N}
    (hA0 : ∀ t x, S.A0 t x = 1) (hsymm : ∀ j t x, (S.A j t x).IsSymm)
    (hAs : ∀ j, ContDiff ℝ (n + 3 : ℕ) fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      of.symm (S.A j p.1 p.2))
    (hBs : ContDiff ℝ (n + 3 : ℕ) fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (S.B p.1 p.2))
    {μ K C₀ C₁ R T : ℝ} (hμ : 0 < μ)
    (hcfl : ∀ j t x (ξ : Fin N → ℝ), n * μ * |ξ ⬝ᵥ (S.A j t x *ᵥ ξ)| ≤ ξ ⬝ᵥ ξ)
    (hAK : ∀ j t p q, ∀ k ≤ n + 3, ∀ x, ‖iteratedFDeriv ℝ k (fun y ↦ S.A j t y p q) x‖ ≤ K)
    (hBK : ∀ t p q, ∀ k ≤ n + 3, ∀ x, ‖iteratedFDeriv ℝ k (fun y ↦ S.B t y p q) x‖ ≤ K)
    {u₀ : EuclideanSpace ℝ (Fin n) → Fin N → ℝ} (hu₀ : ContDiff ℝ (n + 3 : ℕ) u₀)
    (hu₀C : ∀ k ≤ n + 3, ∀ x, ‖iteratedFDeriv ℝ k u₀ x‖ ≤ C₀)
    {F : ℝ → EuclideanSpace ℝ (Fin n) → Fin N → ℝ} (hF : ContDiff ℝ (n + 3 : ℕ) (uncurry F))
    (hFC : ∀ t, ∀ k ≤ n + 3, ∀ x, ‖iteratedFDeriv ℝ k (F t) x‖ ≤ C₁) (hR : 0 ≤ R)
    (hu₀R : ∀ x, u₀ x ≠ 0 → ∀ i, |x i| ≤ R) (hFR : ∀ t x, F t x ≠ 0 → ∀ i, |x i| ≤ R)
    (hT : 0 ≤ T) :
    ∃ u : ℝ → EuclideanSpace ℝ (Fin n) → Fin N → ℝ, S.IsClassicalSolution F T u ∧ u 0 = u₀ ∧
      ∃ R, ∀ t ∈ Icc 0 T, ∀ x, R < ‖x‖ → u t x = 0 := by
  set h : ℕ → ℝ := fun l ↦ 1 / ((l : ℝ) + 1)
  have hh (l : ℕ) : h l ∈ Ioc 0 1 :=
    ⟨by positivity, by rw [div_le_one (by positivity)]; linarith [l.cast_nonneg (α := ℝ)]⟩
  have hFs (t : ℝ) : ContDiff ℝ (n + 3 : ℕ) (F t) := hF.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨φ, hφ, u, w, -, -, hsupp, hU, hW⟩ := exists_strictMono_tendstoUniformlyOn_friedrichsIter
    (T := T) (R := R) (h := h) (J := fun l ↦ ⌊R / h l⌋)
    (a := fun l m i j ↦ S.A i (m * (μ * h l)) (gridPoint (h l) j))
    (b := fun l m j ↦ S.B (m * (μ * h l)) (gridPoint (h l) j))
    (g := fun l m ↦ Finsupp.ofSupportFinite _
      (finite_support_comp_gridPoint (hh l).1 (hFR (m * (μ * h l)))))
    (u₀ := fun l ↦ Finsupp.ofSupportFinite _ (finite_support_comp_gridPoint (hh l).1 hu₀R))
    hn hμ hh (fun _ _ i _ ↦ hsymm i _ _) (fun _ _ i _ ξ ↦ hcfl i _ _ ξ)
    (fun l m γ hγ i j ξ ↦ dotProduct_self_fwdQuotFunPow_comp_gridPoint_mulVec_le
      (fun p q ↦ ((hAs i).matrix_apply_prodMk _ p q).of_le (by exact_mod_cast hγ))
      (fun p q ↦ hAK i _ p q _ hγ) (h l) j ξ)
    (fun l m γ hγ j ξ ↦ dotProduct_self_fwdQuotFunPow_comp_gridPoint_mulVec_le
      (fun p q ↦ (hBs.matrix_apply_prodMk _ p q).of_le (by exact_mod_cast hγ))
      (fun p q ↦ hBK _ p q _ hγ) (h l) j ξ)
    (fun l ↦ higherGridNorm_ofSupportFinite_comp_gridPoint_le_of_le_one (hh l).1 (hh l).2 hR
      hu₀R hu₀ hu₀C)
    (fun l m ↦ higherGridNorm_ofSupportFinite_comp_gridPoint_le_of_le_one (hh l).1 (hh l).2 hR
      (hFR _) (hFs _) (hFC _))
    (fun l ↦ by nlinarith [Int.sub_floor_div_mul_nonneg R (hh l).1])
    (fun l ↦ abs_le_floor_of_mem_support_ofSupportFinite_comp_gridPoint (hh l).1 hu₀R)
    (fun l m ↦ abs_le_floor_of_mem_support_ofSupportFinite_comp_gridPoint (hh l).1 (hFR _))
  -- The coefficients are continuous: read entrywise through `Matrix.of.symm`.
  have hcont {P : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin N) (Fin N) ℝ}
      (hP : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (P p.1 p.2)) :
      Continuous (uncurry P) := continuous_matrix fun p q ↦ by
    simpa only [Function.comp_def, of_symm_apply, uncurry_def] using
      (continuous_apply q).comp ((continuous_apply p).comp hP)
  obtain ⟨hcl, hu0⟩ := isClassicalSolution_and_apply_zero_of_tendstoUniformlyOn_friedrichsIter
    (l := atTop) hn (fun t _ x ↦ hA0 t x) hμ hT (h := fun c ↦ h (φ c))
    (Eventually.of_forall fun c ↦ (hh (φ c)).1)
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
    (fun _ _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    (fun _ _ _ ↦ by simp only [Finsupp.ofSupportFinite_coe, Function.comp_apply])
    (fun _ _ ↦ by simp only [Finsupp.ofSupportFinite_coe, Function.comp_apply])
    (fun i ↦ (hcont (hAs i).continuous).continuousOn) (hcont hBs.continuous).continuousOn
    hF.continuous.continuousOn hu₀.continuous hU
    (fun i ↦ by simpa only [coe_fwdQuot] using hW i)
  refine ⟨u, hcl, hu0, √n * (R + 3 + (T + 1) / μ), fun t _ x hx ↦ ?_⟩
  obtain ⟨i, hi⟩ : ∃ i, R + 3 + (T + 1) / μ < ‖x i‖ := by
    by_contra! H
    exact hx.not_ge (by simpa only [Fintype.card_fin] using
      PiLp.norm_le_sqrt_card_mul_of_forall_norm_le H)
  exact (hsupp t x i (by rwa [Real.norm_eq_abs] at hi)).1

/-- **Existence for `A⁰ = 1` with finite regularity.** For a system with `n ≥ 1`, `A⁰ = 1`,
symmetric `Aʲ`, coefficients of class `C^(n+3)` with bounded derivatives of order at most `n + 3`,
and compactly supported data `u₀` and `F` of class `C^(n+3)`, there is a classical solution of
`L u = F` on `[0, T]` with `u(0) = u₀` which vanishes outside a ball. -/
theorem exists_isClassicalSolution_of_A0_eq_one_of_contDiff [NeZero n] {S : LinearSystem n N}
    (hA0 : ∀ t x, S.A0 t x = 1) (hsymm : ∀ j t x, (S.A j t x).IsSymm)
    (hAs : ∀ j, ContDiff ℝ (n + 3 : ℕ) fun p : ℝ × EuclideanSpace ℝ (Fin n) =>
      Matrix.of.symm (S.A j p.1 p.2))
    (hBs : ContDiff ℝ (n + 3 : ℕ) fun p : ℝ × EuclideanSpace ℝ (Fin n) =>
      Matrix.of.symm (S.B p.1 p.2))
    (hbd : ∀ m ≤ n + 3, ∃ C, ∀ p : ℝ × EuclideanSpace ℝ (Fin n),
      (∀ j, ‖iteratedFDeriv ℝ m (fun q : ℝ × EuclideanSpace ℝ (Fin n) =>
        Matrix.of.symm (S.A j q.1 q.2)) p‖ ≤ C) ∧
      ‖iteratedFDeriv ℝ m (fun q : ℝ × EuclideanSpace ℝ (Fin n) =>
        Matrix.of.symm (S.B q.1 q.2)) p‖ ≤ C)
    {u₀ : EuclideanSpace ℝ (Fin n) → Fin N → ℝ} (hu₀ : ContDiff ℝ (n + 3 : ℕ) u₀)
    (hu₀c : HasCompactSupport u₀) {F : ℝ → EuclideanSpace ℝ (Fin n) → Fin N → ℝ}
    (hF : ContDiff ℝ (n + 3 : ℕ) (uncurry F)) (hFc : HasCompactSupport (uncurry F)) (T : ℝ) :
    ∃ u : ℝ → EuclideanSpace ℝ (Fin n) → Fin N → ℝ, S.IsClassicalSolution F T u ∧ u 0 = u₀ ∧
      ∃ R, ∀ t ∈ Icc 0 T, ∀ x, R < ‖x‖ → u t x = 0 := by
  -- For `T < 0` the slab is empty and the constant `u₀` is a solution.
  rcases lt_or_ge T 0 with hT | hT
  · exact ⟨fun _ ↦ u₀, (S.isClassicalSolution_iff F T _).2 ⟨by simp [Icc_eq_empty_of_lt hT],
      fun t ht ↦ (lt_asymm (ht.1.trans ht.2) hT).elim⟩, rfl, 0,
      fun t ht ↦ ((ht.1.trans ht.2).not_gt hT).elim⟩
  -- One constant `K` bounds all derivatives of order at most `n + 3` of the coefficients.
  obtain ⟨K, hK⟩ : ∃ K, ∀ m ≤ n + 3, ∀ p : ℝ × EuclideanSpace ℝ (Fin n),
      (∀ j, ‖iteratedFDeriv ℝ m (fun q : ℝ × EuclideanSpace ℝ (Fin n) =>
        Matrix.of.symm (S.A j q.1 q.2)) p‖ ≤ K) ∧
      ‖iteratedFDeriv ℝ m (fun q : ℝ × EuclideanSpace ℝ (Fin n) =>
        Matrix.of.symm (S.B q.1 q.2)) p‖ ≤ K := by
    choose C hC using hbd
    obtain ⟨K, hK⟩ := Finite.exists_le fun m : Fin (n + 4) ↦
      C m (Nat.lt_succ_iff.1 m.isLt)
    exact ⟨K, fun m hm p ↦ ⟨fun j ↦ ((hC m hm p).1 j).trans
      (hK ⟨m, Nat.lt_succ_iff.2 hm⟩), (hC m hm p).2.trans
      (hK ⟨m, Nat.lt_succ_iff.2 hm⟩)⟩⟩
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 (Nat.zero_le _) 0).2
  obtain ⟨C₀, -, hu₀C⟩ := hu₀c.exists_bound_iteratedFDeriv_of_contDiff hu₀
  obtain ⟨C₁, -, hFC⟩ := hFc.exists_bound_iteratedFDeriv_of_contDiff hF
  obtain ⟨R₀, hR₀, hu₀R⟩ := hu₀c.isCompact.isBounded.exists_pos_norm_le
  obtain ⟨R₁, -, hFR⟩ := hFc.isCompact.isBounded.exists_pos_norm_le
  have habs (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) : |x i| ≤ ‖x‖ := by
    simpa using PiLp.norm_apply_le x i
  exact exists_isClassicalSolution_of_bounds (NeZero.ne n) hA0 hsymm hAs hBs
    (μ := (n * N * K + 1)⁻¹) (by positivity)
    (fun j t x ξ ↦ cfl_of_abs_le (fun p q ↦ by
      simpa using ((hAs j).contDiffAt.norm_iteratedFDeriv_matrix_apply_prodMk_le 0 (by simp)
        p q).trans ((hK 0 (Nat.zero_le _) (t, x)).1 j)) ξ)
    (fun j t p q k hk x ↦ ((hAs j).contDiffAt.norm_iteratedFDeriv_matrix_apply_prodMk_le k
      (by exact_mod_cast hk) p q).trans ((hK k hk (t, x)).1 j))
    (fun t p q k hk x ↦ (hBs.contDiffAt.norm_iteratedFDeriv_matrix_apply_prodMk_le k
      (by exact_mod_cast hk) p q).trans (hK k hk (t, x)).2)
    hu₀ hu₀C hF (fun t k hk x ↦ (hF.contDiffAt.norm_iteratedFDeriv_prod_right_le k
      (by exact_mod_cast hk)).trans (hFC k hk (t, x))) (le_max_of_le_left hR₀.le)
    (fun x hx i ↦ ((habs x i).trans (hu₀R x (subset_tsupport _ hx))).trans (le_max_left _ _))
    (fun t x hx i ↦ (((habs x i).trans (norm_snd_le ((t, x) : ℝ × _))).trans
      (hFR (t, x) (subset_tsupport _ hx))).trans (le_max_right _ _)) hT

/-- **Existence for `A⁰ = 1`.** For a system with `n ≥ 1`, `A⁰ = 1`, symmetric `Aʲ`,
coefficients `C_b^∞` (smooth with bounded derivatives of every order) and smooth compactly
supported data `u₀` and `F`, there is a classical solution of `L u = F` on `[0, T]`, `T > 0`, with
`u(0) = u₀` which vanishes outside a ball. -/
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
    (hF : ContDiff ℝ ∞ (uncurry F)) (hFc : HasCompactSupport (uncurry F)) {T : ℝ} (_hT : 0 < T) :
    ∃ u : ℝ → EuclideanSpace ℝ (Fin n) → Fin N → ℝ, S.IsClassicalSolution F T u ∧ u 0 = u₀ ∧
      ∃ R, ∀ t ∈ Icc 0 T, ∀ x, R < ‖x‖ → u t x = 0 :=
  exists_isClassicalSolution_of_A0_eq_one_of_contDiff hA0 hsymm
    (fun j ↦ (hAs j).of_le (by simp)) (hBs.of_le (by simp)) (fun m _ ↦ hbd m)
    (hu₀.of_le (by simp)) hu₀c (hF.of_le (by simp)) hFc T

end TauCeti.SymmetricHyperbolic
