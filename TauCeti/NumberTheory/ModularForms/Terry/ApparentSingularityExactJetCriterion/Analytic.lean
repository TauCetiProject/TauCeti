/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Terry.ApparentSingularityExactJetCriterion.Core
public import Mathlib.Analysis.Meromorphic.Order

/-!
# Analytic continuation for the exact apparent-singularity criterion

This module proves punctured-disc connectivity, initial-jet uniqueness, exhaustion of the actual
local solution space, coefficient extension and finite-jet removability criteria.
-/

open scoped BigOperators Manifold

namespace ModularForm
namespace ApparentSingularity

@[expose] public noncomputable section

private def rightHalfDisc (c : ℂ) (r : ℝ) : Set ℂ :=
  Metric.ball c r ∩ {z | c.re < z.re}

private def upperHalfDisc (c : ℂ) (r : ℝ) : Set ℂ :=
  Metric.ball c r ∩ {z | c.im < z.im}

private def leftHalfDisc (c : ℂ) (r : ℝ) : Set ℂ :=
  Metric.ball c r ∩ {z | z.re < c.re}

private def lowerHalfDisc (c : ℂ) (r : ℝ) : Set ℂ :=
  Metric.ball c r ∩ {z | z.im < c.im}

private theorem add_quarter_add_quarter_mul_I_mem_ball (c : ℂ) {r x y : ℝ}
    (hr : 0 < r) (hx : |x| = r / 4) (hy : |y| = r / 4) :
    c + (x : ℂ) + (y : ℂ) * Complex.I ∈ Metric.ball c r := by
  rw [Metric.mem_ball, dist_eq_norm]
  calc
    ‖c + (x : ℂ) + (y : ℂ) * Complex.I - c‖ =
        ‖(x : ℂ) + (y : ℂ) * Complex.I‖ := by ring_nf
    _ ≤ ‖(x : ℂ)‖ + ‖(y : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = |x| + |y| := by simp
    _ = r / 4 + r / 4 := by rw [hx, hy]
    _ < r := by linarith

private theorem isPreconnected_right_upper_left (c : ℂ) {r : ℝ} (hr : 0 < r) :
    IsPreconnected ((rightHalfDisc c r ∪ upperHalfDisc c r) ∪ leftHalfDisc c r) := by
  have hR : IsPreconnected (rightHalfDisc c r) :=
    (convex_ball c r).inter
      (convex_halfSpace_gt Complex.reCLM.isLinear c.re) |>.isPreconnected
  have hU : IsPreconnected (upperHalfDisc c r) :=
    (convex_ball c r).inter
      (convex_halfSpace_gt Complex.imCLM.isLinear c.im) |>.isPreconnected
  have hL : IsPreconnected (leftHalfDisc c r) :=
    (convex_ball c r).inter
      (convex_halfSpace_lt Complex.reCLM.isLinear c.re) |>.isPreconnected
  let q : ℝ := r / 4
  have hq : 0 < q := by dsimp [q]; linarith
  let pRU : ℂ := c + (q : ℂ) + (q : ℂ) * Complex.I
  let pUL : ℂ := c + ((-q : ℝ) : ℂ) + (q : ℂ) * Complex.I
  have hpRU_ball : pRU ∈ Metric.ball c r := by
    apply add_quarter_add_quarter_mul_I_mem_ball c hr
    · simp [q, abs_of_pos hq]
    · simp [q, abs_of_pos hq]
  have hpUL_ball : pUL ∈ Metric.ball c r := by
    dsimp [pUL]
    apply add_quarter_add_quarter_mul_I_mem_ball c hr
    · simp [q, abs_of_pos hq]
    · simp [q, abs_of_pos hq]
  have hpRU_R : pRU ∈ rightHalfDisc c r := by
    refine ⟨hpRU_ball, ?_⟩
    dsimp [pRU]
    simpa [Complex.mul_re, Complex.mul_im] using hq
  have hpRU_U : pRU ∈ upperHalfDisc c r := by
    refine ⟨hpRU_ball, ?_⟩
    dsimp [pRU]
    simpa [Complex.mul_re, Complex.mul_im] using hq
  have hpUL_U : pUL ∈ upperHalfDisc c r := by
    refine ⟨hpUL_ball, ?_⟩
    dsimp [pUL]
    simpa [Complex.mul_re, Complex.mul_im] using hq
  have hpUL_L : pUL ∈ leftHalfDisc c r := by
    refine ⟨hpUL_ball, ?_⟩
    dsimp [pUL]
    simpa [Complex.mul_re, Complex.mul_im] using hq
  have hRU : IsPreconnected (rightHalfDisc c r ∪ upperHalfDisc c r) :=
    IsPreconnected.union pRU hpRU_R hpRU_U hR hU
  exact IsPreconnected.union pUL (Or.inr hpUL_U) hpUL_L hRU hL

private theorem isPreconnected_four_halfDiscs (c : ℂ) {r : ℝ} (hr : 0 < r) :
    IsPreconnected (((rightHalfDisc c r ∪ upperHalfDisc c r) ∪ leftHalfDisc c r) ∪
      lowerHalfDisc c r) := by
  have hRUL := isPreconnected_right_upper_left c hr
  have hD : IsPreconnected (lowerHalfDisc c r) :=
    (convex_ball c r).inter
      (convex_halfSpace_lt Complex.imCLM.isLinear c.im) |>.isPreconnected
  let q : ℝ := r / 4
  have hq : 0 < q := by dsimp [q]; linarith
  let pRD : ℂ := c + (q : ℂ) + ((-q : ℝ) : ℂ) * Complex.I
  have hpRD_ball : pRD ∈ Metric.ball c r := by
    dsimp [pRD]
    apply add_quarter_add_quarter_mul_I_mem_ball c hr
    · simp [q, abs_of_pos hq]
    · simp [q, abs_of_pos hq]
  have hpRD_R : pRD ∈ rightHalfDisc c r := by
    refine ⟨hpRD_ball, ?_⟩
    dsimp [pRD]
    simpa [Complex.mul_re, Complex.mul_im] using hq
  have hpRD_D : pRD ∈ lowerHalfDisc c r := by
    refine ⟨hpRD_ball, ?_⟩
    dsimp [pRD]
    simpa [Complex.mul_re, Complex.mul_im] using hq
  exact IsPreconnected.union pRD (Or.inl (Or.inl hpRD_R)) hpRD_D hRUL hD

private theorem four_halfDiscs_eq_ball_diff_singleton (c : ℂ) (r : ℝ) :
    ((rightHalfDisc c r ∪ upperHalfDisc c r) ∪ leftHalfDisc c r) ∪ lowerHalfDisc c r =
      Metric.ball c r \ {c} := by
  ext z
  simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
  constructor
  · rintro (((hzR | hzU) | hzL) | hzD)
    · have hright := hzR.2
      change c.re < z.re at hright
      exact ⟨hzR.1, fun h ↦ by subst z; exact (lt_irrefl _ hright)⟩
    · have hupp := hzU.2
      change c.im < z.im at hupp
      exact ⟨hzU.1, fun h ↦ by subst z; exact (lt_irrefl _ hupp)⟩
    · have hleft := hzL.2
      change z.re < c.re at hleft
      exact ⟨hzL.1, fun h ↦ by subst z; exact (lt_irrefl _ hleft)⟩
    · have hdown := hzD.2
      change z.im < c.im at hdown
      exact ⟨hzD.1, fun h ↦ by subst z; exact (lt_irrefl _ hdown)⟩
  · rintro ⟨hzball, hzc⟩
    by_cases hRz : c.re < z.re
    · exact Or.inl (Or.inl (Or.inl ⟨hzball, hRz⟩))
    by_cases hLz : z.re < c.re
    · exact Or.inl (Or.inr ⟨hzball, hLz⟩)
    have hrez : z.re = c.re := le_antisymm (le_of_not_gt hRz) (le_of_not_gt hLz)
    by_cases hUz : c.im < z.im
    · exact Or.inl (Or.inl (Or.inr ⟨hzball, hUz⟩))
    by_cases hDz : z.im < c.im
    · exact Or.inr ⟨hzball, hDz⟩
    have himz : z.im = c.im := le_antisymm (le_of_not_gt hUz) (le_of_not_gt hDz)
    exact (hzc (Complex.ext hrez himz)).elim

/-- A complex punctured open disc is preconnected. The proof covers it by four convex open
half-discs and joins successive pieces at explicit quarter-radius diagonal points. -/
theorem isPreconnected_ball_diff_singleton_complex (c : ℂ) {r : ℝ} (hr : 0 < r) :
    IsPreconnected (Metric.ball c r \ {c}) := by
  rw [← four_halfDiscs_eq_ball_diff_singleton c r]
  exact isPreconnected_four_halfDiscs c hr

/-- Every adapted basis vector satisfies the constructed equation throughout the same punctured
neighbourhood. -/
theorem eventually_basis_satisfies_monicEquation {s : ℕ} (B : AdaptedBasis s) :
    ∀ᶠ z in nhdsWithin B.center {B.center}ᶜ, ∀ i,
      iteratedDeriv s (B.basis i) z +
        ∑ j, monicCoefficient B.basis j z * iteratedDeriv (j : ℕ) (B.basis i) z = 0 := by
  filter_upwards [eventually_wronskian_det_ne_zero B] with z hz
  exact fun i ↦ basis_satisfies_monicEquation_of_det_ne_zero B z hz i

/-- The vector of ordinary derivatives through order `s - 1`. -/
noncomputable def jetVector {s : ℕ} (f : ℂ → ℂ) (z : ℂ) : Fin s → ℂ :=
  fun j ↦ iteratedDeriv (j : ℕ) f z

/-- A scalar function obtained as a constant linear combination of the adapted basis. -/
noncomputable def basisCombination {s : ℕ} (B : AdaptedBasis s) (c : Fin s → ℂ) (z : ℂ) : ℂ :=
  ∑ i, c i * B.basis i z

/-- The coordinates whose basis combination has the prescribed initial jet. -/
noncomputable def initialJetCoordinates {s : ℕ} (B : AdaptedBasis s) (z : ℂ)
    (f : ℂ → ℂ) : Fin s → ℂ :=
  ((wronskianMatrix B.basis z).transpose⁻¹).mulVec (jetVector (s := s) f z)

theorem transpose_wronskian_mulVec_initialJetCoordinates {s : ℕ} (B : AdaptedBasis s)
    (z : ℂ) (hz : (wronskianMatrix B.basis z).det ≠ 0) (f : ℂ → ℂ) :
    (wronskianMatrix B.basis z).transpose.mulVec (initialJetCoordinates B z f) =
      jetVector (s := s) f z := by
  have hunit : IsUnit (wronskianMatrix B.basis z).transpose.det := by
    rw [Matrix.det_transpose]
    exact isUnit_iff_ne_zero.mpr hz
  rw [initialJetCoordinates, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]

/-- Ordinary derivatives commute with a finite constant basis combination. -/
theorem iteratedDeriv_basisCombination {s n : ℕ} (B : AdaptedBasis s) (c : Fin s → ℂ)
    (z : ℂ) (hB : ∀ i, ContDiffAt ℂ n (B.basis i) z) :
    iteratedDeriv n (basisCombination B c) z =
      ∑ i, c i * iteratedDeriv n (B.basis i) z := by
  change iteratedDeriv n (fun w ↦ ∑ i, c i * B.basis i w) z = _
  simpa only [iteratedDeriv_const_mul_field] using
    iteratedDeriv_fun_sum (I := Finset.univ)
      (fun i _ ↦ contDiffAt_const.mul (hB i))

/-- At a regular point, the inverse transposed Wronskian gives a basis combination with exactly
the prescribed full initial jet. -/
theorem jetVector_basisCombination_initialJetCoordinates {s : ℕ} (B : AdaptedBasis s)
    (z : ℂ) (hz : (wronskianMatrix B.basis z).det ≠ 0) (f : ℂ → ℂ)
    (hB : ∀ i, AnalyticAt ℂ (B.basis i) z) :
    jetVector (s := s) (basisCombination B (initialJetCoordinates B z f)) z =
      jetVector (s := s) f z := by
  ext j
  rw [jetVector, iteratedDeriv_basisCombination B]
  · have hmul := congrFun (transpose_wronskian_mulVec_initialJetCoordinates B z hz f) j
    simpa [Matrix.mulVec, dotProduct, wronskianMatrix, mul_comm] using hmul
  · exact fun i ↦ (hB i).contDiffAt

/-- A constant linear combination of an adapted basis is analytic on its full input disc. -/
theorem basisCombination_analyticOn_disc {s : ℕ} (B : AdaptedBasis s) (c : Fin s → ℂ) :
    AnalyticOnNhd ℂ (basisCombination B c) (Metric.ball B.center B.radius) := by
  intro z hz
  have hsum : AnalyticAt ℂ (∑ i : Fin s, fun w ↦ c i * B.basis i w) z := by
    apply Finset.analyticAt_sum
    intro i _
    exact analyticAt_const.mul (B.analyticOn_disc i z hz)
  apply hsum.congr
  exact Filter.Eventually.of_forall fun w ↦ by simp [basisCombination, Finset.sum_apply]

/-- The finite jet vector of an analytic scalar function is differentiable on its domain. -/
theorem differentiableOn_jetVector {s : ℕ} {f : ℂ → ℂ} {U : Set ℂ}
    (hf : AnalyticOnNhd ℂ f U) :
    DifferentiableOn ℂ (jetVector (s := s) f) U := by
  rw [differentiableOn_pi]
  intro j z hz
  change DifferentiableWithinAt ℂ (iteratedDeriv (j : ℕ) f) U z
  simpa only [iteratedDeriv_eq_iterate] using
    (((hf z hz).iterated_deriv (j : ℕ)).differentiableAt).differentiableWithinAt

/-- Companion matrix for the monic scalar equation `f⁽ˢ⁾ + ∑ j, a j f⁽ʲ⁾ = 0`. -/
noncomputable def scalarCompanionMatrix {s : ℕ} (a : Fin s → ℂ → ℂ) (z : ℂ) :
    Matrix (Fin s) (Fin s) ℂ := fun i j ↦
  if h : (i : ℕ) + 1 < s then
    if j = ⟨(i : ℕ) + 1, h⟩ then 1 else 0
  else
    -a j z

/-- The continuous first-order jet system associated to a monic scalar equation. -/
noncomputable def scalarCompanionSystem {s : ℕ} (a : Fin s → ℂ → ℂ) (z : ℂ) :
    (Fin s → ℂ) →L[ℂ] (Fin s → ℂ) :=
  ContinuousLinearMap.piEquivL ℂ (Fin s → ℂ) (fun _ : Fin s ↦ ℂ) (fun i ↦
    if h : (i : ℕ) + 1 < s then
      (ContinuousLinearMap.proj ⟨(i : ℕ) + 1, h⟩ : (Fin s → ℂ) →L[ℂ] ℂ)
    else
      ∑ j, (-a j z) • (ContinuousLinearMap.proj j : (Fin s → ℂ) →L[ℂ] ℂ))

theorem scalarCompanionSystem_apply {s : ℕ} (a : Fin s → ℂ → ℂ) (z : ℂ)
    (v : Fin s → ℂ) (i : Fin s) :
    scalarCompanionSystem a z v i =
      if h : (i : ℕ) + 1 < s then v ⟨(i : ℕ) + 1, h⟩ else -∑ j, a j z * v j := by
  split_ifs with h
  · simp [scalarCompanionSystem, h]
  · simp [scalarCompanionSystem, h, Finset.sum_neg_distrib]

theorem scalarCompanionSystem_analyticAt {s : ℕ} {a : Fin s → ℂ → ℂ} {z : ℂ}
    (ha : ∀ j, AnalyticAt ℂ (a j) z) :
    AnalyticAt ℂ (scalarCompanionSystem a) z := by
  have hfamily : AnalyticAt ℂ (fun w ↦ fun i : Fin s ↦
      if h : (i : ℕ) + 1 < s then
        (ContinuousLinearMap.proj ⟨(i : ℕ) + 1, h⟩ : (Fin s → ℂ) →L[ℂ] ℂ)
      else
        ∑ j, (-a j w) • (ContinuousLinearMap.proj j : (Fin s → ℂ) →L[ℂ] ℂ)) z := by
    apply AnalyticAt.pi
    intro i
    split_ifs
    · exact analyticAt_const
    · have hsum : AnalyticAt ℂ (∑ j : Fin s, fun w ↦
          (-a j w) • (ContinuousLinearMap.proj j : (Fin s → ℂ) →L[ℂ] ℂ)) z := by
        apply Finset.analyticAt_sum
        intro j _
        exact (ha j).neg.smul analyticAt_const
      have heq : (fun w ↦ ∑ j,
          (-a j w) • (ContinuousLinearMap.proj j : (Fin s → ℂ) →L[ℂ] ℂ)) =
          ∑ j : Fin s, fun w ↦
            (-a j w) • (ContinuousLinearMap.proj j : (Fin s → ℂ) →L[ℂ] ℂ) := by
        funext w
        apply ContinuousLinearMap.ext
        intro v
        simp
      rw [heq]
      exact hsum
  exact ((ContinuousLinearMap.piEquivL ℂ (Fin s → ℂ) (fun _ : Fin s ↦ ℂ)).analyticAt _).comp
    hfamily

/-- A holomorphic scalar solution of the monic equation satisfies its companion jet system. -/
theorem hasDerivAt_jetVector_of_monicEquation {s : ℕ}
    (a : Fin s → ℂ → ℂ) (f : ℂ → ℂ) (z : ℂ) (hf : AnalyticAt ℂ f z)
    (heq : iteratedDeriv s f z + ∑ j, a j z * iteratedDeriv (j : ℕ) f z = 0) :
    HasDerivAt (jetVector (s := s) f)
      (scalarCompanionSystem a z (jetVector (s := s) f z)) z := by
  rw [hasDerivAt_pi]
  intro i
  have hd : HasDerivAt (iteratedDeriv (i : ℕ) f)
      (iteratedDeriv ((i : ℕ) + 1) f z) z := by
    rw [iteratedDeriv_succ, iteratedDeriv_eq_iterate]
    exact ((hf.iterated_deriv (i : ℕ)).differentiableAt).hasDerivAt
  rw [scalarCompanionSystem_apply]
  split_ifs with hi
  · simpa [jetVector] using hd
  · have his : (i : ℕ) + 1 = s := by omega
    have htop : iteratedDeriv s f z = -∑ j, a j z * iteratedDeriv (j : ℕ) f z := by
      exact eq_neg_of_add_eq_zero_left heq
    simpa [jetVector, his, htop] using hd

/-- A constant combination of common solutions of a monic scalar equation is again a solution. -/
theorem basisCombination_satisfies_monicEquation {s : ℕ} (B : AdaptedBasis s)
    (c : Fin s → ℂ) (a : Fin s → ℂ → ℂ) (z : ℂ)
    (hB : ∀ i, AnalyticAt ℂ (B.basis i) z)
    (heq : ∀ i, iteratedDeriv s (B.basis i) z +
      ∑ j, a j z * iteratedDeriv (j : ℕ) (B.basis i) z = 0) :
    iteratedDeriv s (basisCombination B c) z +
      ∑ j, a j z * iteratedDeriv (j : ℕ) (basisCombination B c) z = 0 := by
  have hderiv (n : ℕ) : iteratedDeriv n (basisCombination B c) z =
      ∑ i, c i * iteratedDeriv n (B.basis i) z :=
    iteratedDeriv_basisCombination B c z (fun i ↦ (hB i).contDiffAt)
  rw [hderiv s]
  simp_rw [hderiv]
  calc
    (∑ i, c i * iteratedDeriv s (B.basis i) z) +
        ∑ j, a j z * ∑ i, c i * iteratedDeriv (j : ℕ) (B.basis i) z =
      (∑ i, c i * iteratedDeriv s (B.basis i) z) +
        ∑ i, c i * ∑ j, a j z * iteratedDeriv (j : ℕ) (B.basis i) z := by
        congr 1
        calc
          ∑ j, a j z * ∑ i, c i * iteratedDeriv (j : ℕ) (B.basis i) z =
              ∑ j, ∑ i, a j z * (c i * iteratedDeriv (j : ℕ) (B.basis i) z) := by
                apply Finset.sum_congr rfl
                intro j _
                rw [Finset.mul_sum]
          _ = ∑ i, ∑ j, a j z * (c i * iteratedDeriv (j : ℕ) (B.basis i) z) :=
            Finset.sum_comm
          _ = ∑ i, c i * ∑ j, a j z * iteratedDeriv (j : ℕ) (B.basis i) z := by
                apply Finset.sum_congr rfl
                intro i _
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro j _
                ring
    _ =
      ∑ i, c i * (iteratedDeriv s (B.basis i) z +
        ∑ j, a j z * iteratedDeriv (j : ℕ) (B.basis i) z) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [mul_add]
    _ = 0 := by simp [heq]

/-- Native arbitrary-order initial-jet uniqueness, obtained by applying the general linear-system
uniqueness theorem to the jet vector. -/
theorem eqOn_of_jetSystem_of_eq_jet {s : ℕ} (hs : 0 < s)
    {A : ℂ → (Fin s → ℂ) →L[ℂ] (Fin s → ℂ)} {f g : ℂ → ℂ} {U : Set ℂ} {z₁ : ℂ}
    (hU : IsOpen U) (hU_conn : IsPreconnected U) (hz₁ : z₁ ∈ U)
    (hA : AnalyticAt ℂ A z₁)
    (hf : DifferentiableOn ℂ (jetVector (s := s) f) U)
    (hg : DifferentiableOn ℂ (jetVector (s := s) g) U)
    (hodef : ∀ᶠ z in nhds z₁,
      HasDerivAt (jetVector (s := s) f) (A z (jetVector (s := s) f z)) z)
    (hodeg : ∀ᶠ z in nhds z₁,
      HasDerivAt (jetVector (s := s) g) (A z (jetVector (s := s) g z)) z)
    (hjet : jetVector (s := s) f z₁ = jetVector (s := s) g z₁) : Set.EqOn f g U := by
  have hv : Set.EqOn (jetVector (s := s) f) (jetVector (s := s) g) U :=
    TauCeti.eqOn_of_hasDerivAt_clm_apply_add (b := fun _ ↦ 0)
      hU hU_conn hz₁ hA hf hg
      (hodef.mono fun z hz ↦ by simpa only [add_zero] using hz)
      (hodeg.mono fun z hz ↦ by simpa only [add_zero] using hz) hjet
  let i₀ : Fin s := ⟨0, hs⟩
  intro z hz
  have hcomponent := congrFun (hv hz) i₀
  simpa [jetVector, i₀] using hcomponent

/-- On a regular open preconnected domain, every analytic scalar solution is the unique constant
combination of a common analytic basis having the same initial jet. -/
theorem eqOn_basisCombination_of_monicEquation {s : ℕ} (hs : 0 < s)
    (B : AdaptedBasis s) {a : Fin s → ℂ → ℂ} {f : ℂ → ℂ} {U : Set ℂ} {z₁ : ℂ}
    (hU : IsOpen U) (hU_conn : IsPreconnected U) (hz₁ : z₁ ∈ U)
    (hU_disc : U ⊆ Metric.ball B.center B.radius)
    (hz₁_regular : (wronskianMatrix B.basis z₁).det ≠ 0)
    (ha : ∀ j, AnalyticOnNhd ℂ (a j) U)
    (hf : AnalyticOnNhd ℂ f U)
    (hfeq : ∀ z ∈ U, iteratedDeriv s f z +
      ∑ j, a j z * iteratedDeriv (j : ℕ) f z = 0)
    (hBeq : ∀ z ∈ U, ∀ i, iteratedDeriv s (B.basis i) z +
      ∑ j, a j z * iteratedDeriv (j : ℕ) (B.basis i) z = 0) :
    Set.EqOn f (basisCombination B (initialJetCoordinates B z₁ f)) U := by
  let c := initialJetCoordinates B z₁ f
  let g := basisCombination B c
  have hg : AnalyticOnNhd ℂ g U := fun z hz ↦
    basisCombination_analyticOn_disc B c z (hU_disc hz)
  have hA : AnalyticAt ℂ (scalarCompanionSystem a) z₁ :=
    scalarCompanionSystem_analyticAt (fun j ↦ ha j z₁ hz₁)
  have hodef : ∀ᶠ z in nhds z₁,
      HasDerivAt (jetVector (s := s) f)
        (scalarCompanionSystem a z (jetVector (s := s) f z)) z := by
    filter_upwards [hU.mem_nhds hz₁] with z hz
    exact hasDerivAt_jetVector_of_monicEquation a f z (hf z hz) (hfeq z hz)
  have hodeg : ∀ᶠ z in nhds z₁,
      HasDerivAt (jetVector (s := s) g)
        (scalarCompanionSystem a z (jetVector (s := s) g z)) z := by
    filter_upwards [hU.mem_nhds hz₁] with z hz
    apply hasDerivAt_jetVector_of_monicEquation a g z (hg z hz)
    exact basisCombination_satisfies_monicEquation B c a z
      (fun i ↦ B.analyticOn_disc i z (hU_disc hz)) (hBeq z hz)
  have hjet : jetVector (s := s) f z₁ = jetVector (s := s) g z₁ := by
    symm
    exact jetVector_basisCombination_initialJetCoordinates B z₁ hz₁_regular f
      (fun i ↦ B.analyticOn_disc i z₁ (hU_disc hz₁))
  exact eqOn_of_jetSystem_of_eq_jet hs hU hU_conn hz₁ hA
    (differentiableOn_jetVector hf) (differentiableOn_jetVector hg)
    hodef hodeg hjet

/-- On a sufficiently small punctured disc, the full analytic solution space of the constructed
monic equation is exactly the span of the adapted basis.  In particular every such solution is
the restriction of a function analytic across the apparent singularity. -/
theorem exists_puncturedDisc_full_solution_space {s : ℕ} (hs : 0 < s)
    (B : AdaptedBasis s) :
    ∃ r : ℝ, 0 < r ∧ r ≤ B.radius ∧
      (∀ c : Fin s → ℂ, ∀ z ∈ Metric.ball B.center r \ {B.center},
        iteratedDeriv s (basisCombination B c) z +
          ∑ j, monicCoefficient B.basis j z *
            iteratedDeriv (j : ℕ) (basisCombination B c) z = 0) ∧
      ∀ f : ℂ → ℂ, AnalyticOnNhd ℂ f (Metric.ball B.center r \ {B.center}) →
        (∀ z ∈ Metric.ball B.center r \ {B.center},
          iteratedDeriv s f z +
            ∑ j, monicCoefficient B.basis j z * iteratedDeriv (j : ℕ) f z = 0) →
        ∃ c : Fin s → ℂ,
          Set.EqOn f (basisCombination B c) (Metric.ball B.center r \ {B.center}) ∧
          AnalyticOnNhd ℂ (basisCombination B c) (Metric.ball B.center B.radius) := by
  obtain ⟨r, hr, hrB, hregular⟩ := exists_puncturedDisc_wronskian_det_ne_zero B
  let U : Set ℂ := Metric.ball B.center r \ {B.center}
  have hU_open : IsOpen U := Metric.isOpen_ball.sdiff isClosed_singleton
  have hU_conn : IsPreconnected U := isPreconnected_ball_diff_singleton_complex B.center hr
  have hU_disc : U ⊆ Metric.ball B.center B.radius := fun z hz ↦
    Metric.ball_subset_ball hrB hz.1
  have hdet : ∀ z ∈ U, (wronskianMatrix B.basis z).det ≠ 0 := by
    intro z hz
    exact hregular z hz.1 (by simpa using hz.2)
  have ha : ∀ j, AnalyticOnNhd ℂ (monicCoefficient B.basis j) U := by
    intro j z hz
    exact monicCoefficient_analyticAt_of_mem_disc_of_det_ne_zero B j
      (hU_disc hz) (hdet z hz)
  have hBeq : ∀ z ∈ U, ∀ i,
      iteratedDeriv s (B.basis i) z +
        ∑ j, monicCoefficient B.basis j z * iteratedDeriv (j : ℕ) (B.basis i) z = 0 := by
    intro z hz i
    exact basis_satisfies_monicEquation_of_det_ne_zero B z (hdet z hz) i
  have hcomb : ∀ c : Fin s → ℂ, ∀ z ∈ U,
      iteratedDeriv s (basisCombination B c) z +
        ∑ j, monicCoefficient B.basis j z *
          iteratedDeriv (j : ℕ) (basisCombination B c) z = 0 := by
    intro c z hz
    exact basisCombination_satisfies_monicEquation B c
      (monicCoefficient B.basis) z
      (fun i ↦ B.analyticOn_disc i z (hU_disc hz)) (hBeq z hz)
  let z₁ : ℂ := B.center + (r / 2 : ℝ)
  have hz₁_ball : z₁ ∈ Metric.ball B.center r := by
    rw [Metric.mem_ball, dist_eq_norm]
    simp only [z₁, add_sub_cancel_left]
    norm_cast
    rw [Real.norm_eq_abs, abs_of_pos (half_pos hr)]
    linarith
  have hz₁_ne : z₁ ≠ B.center := by
    intro h
    have h' : B.center + ((r / 2 : ℝ) : ℂ) = B.center + 0 := by
      simpa only [z₁, add_zero] using h
    have hc : ((r / 2 : ℝ) : ℂ) = 0 := by
      exact add_left_cancel h'
    have hrzero : r / 2 = 0 := by exact_mod_cast hc
    linarith
  have hz₁ : z₁ ∈ U := ⟨hz₁_ball, by simpa using hz₁_ne⟩
  refine ⟨r, hr, hrB, hcomb, ?_⟩
  intro f hf hfeq
  let c := initialJetCoordinates B z₁ f
  refine ⟨c, ?_, basisCombination_analyticOn_disc B c⟩
  exact eqOn_basisCombination_of_monicEquation hs B hU_open hU_conn hz₁ hU_disc
    (hdet z₁ hz₁) ha hf hfeq hBeq


/-- The holomorphic extension of the regular-singularly normalized `j`th coefficient. -/
noncomputable def monicCoefficientExtension {s : ℕ} (B : AdaptedBasis s)
    (j : Fin s) (z : ℂ) : ℂ :=
  regularizedCramerNumerator B j z / (regularizedWronskianMatrix B z).det

theorem monicCoefficientExtension_analyticAt {s : ℕ} (B : AdaptedBasis s)
    (j : Fin s) : AnalyticAt ℂ (monicCoefficientExtension B j) B.center := by
  apply (regularizedCramerNumerator_analyticAt B j).div
    (det_regularizedWronskianMatrix_analyticAt B)
  exact det_regularizedWronskianMatrix_center_ne_zero B

/-- The centre values of the extended coefficients satisfy the regularized Cramer system. -/
theorem monicCoefficientExtension_center_equation {s : ℕ} (B : AdaptedBasis s)
    (i : Fin s) :
    ∑ j, regularizedWronskianMatrix B B.center i j *
        monicCoefficientExtension B j B.center =
      -regularizedDerivative B i s B.center := by
  let R := regularizedWronskianMatrix B B.center
  let b : Fin s → ℂ := fun r ↦ -regularizedDerivative B r s B.center
  have hdet : R.det ≠ 0 := det_regularizedWronskianMatrix_center_ne_zero B
  have hcramer := congrFun (Matrix.mulVec_cramer R b) i
  have hdiv : (∑ j, R i j * Matrix.cramer R b j) / R.det = b i := by
    apply (div_eq_iff hdet).2
    simpa [Matrix.mulVec, dotProduct, mul_comm] using hcramer
  change (∑ j, R i j *
      (regularizedCramerNumerator B j B.center / R.det)) = b i
  rw [← hdiv, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_div_assoc]
  rfl

/-- The centre coefficients annihilate the falling-factorial jet at every adapted order. -/
theorem monicCoefficientExtension_center_root_equation {s : ℕ} (B : AdaptedBasis s)
    (i : Fin s) :
    (B.order i).descFactorial s +
        ∑ j, monicCoefficientExtension B j B.center *
          (B.order i).descFactorial (j : ℕ) = 0 := by
  have hsystem := monicCoefficientExtension_center_equation B i
  rw [regularizedDerivative_apply_center] at hsystem
  simp_rw [regularizedWronskianMatrix_apply_center] at hsystem
  have hscaled : B.leadingCoefficient i *
      ((B.order i).descFactorial s +
        ∑ j, monicCoefficientExtension B j B.center *
          (B.order i).descFactorial (j : ℕ)) = 0 := by
    rw [mul_add, Finset.mul_sum]
    calc
      B.leadingCoefficient i * (B.order i).descFactorial s +
          ∑ j, B.leadingCoefficient i *
            (monicCoefficientExtension B j B.center *
              (B.order i).descFactorial (j : ℕ)) =
        (B.order i).descFactorial s * B.leadingCoefficient i +
          ∑ j, (fallingFactorialMatrix B.order i j * B.leadingCoefficient i) *
            monicCoefficientExtension B j B.center := by
              apply congrArg₂ (· + ·)
              · ring
              · apply Finset.sum_congr rfl
                intro j _
                change _ = (((B.order i).descFactorial (j : ℕ) : ℂ) * _) * _
                ring
      _ = 0 := by rw [hsystem]; ring
  exact (mul_eq_zero.mp hscaled).resolve_left (B.leadingCoefficient_ne_zero i)

/-- The indicial polynomial read directly from the centre values of the normalized Cramer
coefficients. -/
noncomputable def coefficientIndicialPolynomial {s : ℕ} (B : AdaptedBasis s) : Polynomial ℂ :=
  fallingFactorial s + ∑ j, Polynomial.C (monicCoefficientExtension B j B.center) *
    fallingFactorial (j : ℕ)

theorem coefficientIndicialPolynomial_apply_order {s : ℕ} (B : AdaptedBasis s)
    (i : Fin s) :
    (coefficientIndicialPolynomial B).eval (B.order i : ℂ) = 0 := by
  rw [coefficientIndicialPolynomial, Polynomial.eval_add]
  change Polynomial.eval (B.order i : ℂ) (fallingFactorial s) +
    (Polynomial.evalRingHom (B.order i : ℂ))
      (∑ j, Polynomial.C (monicCoefficientExtension B j B.center) *
        fallingFactorial (j : ℕ)) = 0
  rw [map_sum]
  simp_rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    fallingFactorial_eq_descPochhammer,
    descPochhammer_eval_eq_descFactorial]
  exact monicCoefficientExtension_center_root_equation B i

theorem coefficientIndicialPolynomial_monic {s : ℕ} (B : AdaptedBasis s) :
    (coefficientIndicialPolynomial B).Monic := by
  apply (fallingFactorial_monic s).add_of_left
  rw [Polynomial.degree_eq_natDegree (fallingFactorial_monic s).ne_zero,
    fallingFactorial_natDegree]
  refine (Polynomial.degree_sum_le _ _).trans_lt ?_
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe s)).2 ?_
  intro j _
  calc
    (Polynomial.C (monicCoefficientExtension B j B.center) *
        fallingFactorial (j : ℕ)).degree ≤
        (Polynomial.C (monicCoefficientExtension B j B.center)).degree +
          (fallingFactorial (j : ℕ)).degree := Polynomial.degree_mul_le _ _
    _ ≤ (j : WithBot ℕ) := by
      simpa only [zero_add] using add_le_add Polynomial.degree_C_le
        (le_of_eq ((Polynomial.degree_eq_natDegree
          (fallingFactorial_monic (j : ℕ)).ne_zero).trans
            (congrArg WithBot.some (fallingFactorial_natDegree (j : ℕ)))))
    _ < (s : WithBot ℕ) := by
      change WithBot.some (j : ℕ) < WithBot.some s
      exact WithBot.coe_lt_coe.2 j.isLt

/-- The Cramer coefficient extensions recover exactly the product over the adapted orders. -/
theorem coefficientIndicialPolynomial_eq_indicialPolynomial {s : ℕ} (B : AdaptedBasis s) :
    coefficientIndicialPolynomial B = indicialPolynomial B.order := by
  have hinjective : Function.Injective (fun i : Fin s ↦ (B.order i : ℂ)) := by
    intro i j hij
    apply B.order_strictMono.injective
    exact Nat.cast_injective hij
  have hproductMonic : (indicialPolynomial B.order).Monic := by
    rw [indicialPolynomial]
    exact Polynomial.monic_prod_X_sub_C (fun i : Fin s ↦ (B.order i : ℂ)) Finset.univ
  have hdvd : indicialPolynomial B.order ∣ coefficientIndicialPolynomial B := by
    rw [indicialPolynomial]
    apply Fintype.prod_dvd_of_coprime (Polynomial.pairwise_coprime_X_sub_C hinjective)
    intro i
    rw [Polynomial.dvd_iff_isRoot]
    exact coefficientIndicialPolynomial_apply_order B i
  apply Polynomial.eq_of_monic_of_dvd_of_natDegree_le hproductMonic
    (coefficientIndicialPolynomial_monic B) hdvd
  rw [indicialPolynomial, Polynomial.natDegree_finsetProd_X_sub_C_eq_card]
  simp only [Finset.card_univ, Fintype.card_fin]
  rw [coefficientIndicialPolynomial]
  refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
  · rw [fallingFactorial_natDegree]
  · apply Polynomial.natDegree_sum_le_of_forall_le
    intro j _
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [fallingFactorial_natDegree]
    simp only [Polynomial.natDegree_C, zero_add]
    exact j.isLt.le

/-- On the punctured neighbourhood, the extension is the regular-singular normalization of the
actual Cramer coefficient. -/
theorem eventually_pow_mul_monicCoefficient_eq_extension {s : ℕ}
    (B : AdaptedBasis s) (j : Fin s) :
    ∀ᶠ z in nhdsWithin B.center {B.center}ᶜ,
      (z - B.center) ^ (s - (j : ℕ)) * monicCoefficient B.basis j z =
        monicCoefficientExtension B j z := by
  have hR : ∀ᶠ z in nhds B.center, (regularizedWronskianMatrix B z).det ≠ 0 :=
    (det_regularizedWronskianMatrix_analyticAt B).continuousAt.eventually_ne
      (det_regularizedWronskianMatrix_center_ne_zero B)
  filter_upwards [
    (eventually_cramerNumerator_factorization B j).filter_mono nhdsWithin_le_nhds,
    (eventually_wronskian_det_factorization B).filter_mono nhdsWithin_le_nhds,
    hR.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hc hw hRz hz
  have ht : z - B.center ≠ 0 := sub_ne_zero.mpr hz
  let T := ∑ k : Fin s, (k : ℕ)
  let S := ∑ i, B.order i
  let d := s - (j : ℕ)
  have hc' : (z - B.center) ^ T *
      ((z - B.center) ^ d * cramerNumerator B.basis j z) =
        (z - B.center) ^ S * regularizedCramerNumerator B j z := by
    rw [cramerColumnOrder_eq] at hc
    simpa only [T, S, d, pow_add, mul_assoc] using hc
  have hW : (wronskianMatrix B.basis z).det ≠ 0 := by
    intro hzero
    have hright : (z - B.center) ^ S * (regularizedWronskianMatrix B z).det ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ ht) hRz
    apply hright
    rw [← hw, hzero, mul_zero]
  have hcrossScaled :
      (z - B.center) ^ (T + S) *
          (((z - B.center) ^ d * cramerNumerator B.basis j z) *
            (regularizedWronskianMatrix B z).det) =
        (z - B.center) ^ (T + S) *
          (regularizedCramerNumerator B j z * (wronskianMatrix B.basis z).det) := by
    calc
      _ = ((z - B.center) ^ T *
            ((z - B.center) ^ d * cramerNumerator B.basis j z)) *
          ((z - B.center) ^ S * (regularizedWronskianMatrix B z).det) := by
            rw [pow_add]
            ring
      _ = ((z - B.center) ^ S * regularizedCramerNumerator B j z) *
          ((z - B.center) ^ T * (wronskianMatrix B.basis z).det) := by
            rw [hc', hw]
      _ = _ := by
            rw [pow_add]
            ring
  have hcross :
      ((z - B.center) ^ d * cramerNumerator B.basis j z) *
          (regularizedWronskianMatrix B z).det =
        regularizedCramerNumerator B j z * (wronskianMatrix B.basis z).det :=
    mul_left_cancel₀ (pow_ne_zero _ ht) hcrossScaled
  rw [monicCoefficient, monicCoefficientExtension]
  field_simp [hW, hRz]
  simpa only [d] using hcross.trans (mul_comm _ _)

theorem monicCoefficientExtension_center_eq_zero_of_analyticAt {s : ℕ}
    (B : AdaptedBasis s) (j : Fin s)
    (h : AnalyticAt ℂ (monicCoefficient B.basis j) B.center) :
    monicCoefficientExtension B j B.center = 0 := by
  let lhs : ℂ → ℂ := fun z ↦
    (z - B.center) ^ (s - (j : ℕ)) * monicCoefficient B.basis j z
  have hpos : 0 < s - (j : ℕ) := Nat.sub_pos_of_lt j.isLt
  have hlhs : Filter.Tendsto lhs (nhdsWithin B.center {B.center}ᶜ) (nhds 0) := by
    have hc : ContinuousAt lhs B.center :=
      ((continuousAt_id.sub continuousAt_const).pow _).mul h.continuousAt
    have hle : nhdsWithin B.center {B.center}ᶜ ≤ nhds B.center := nhdsWithin_le_nhds
    have ht := hc.tendsto.mono_left hle
    have hval : lhs B.center = 0 := by simp [lhs, hpos.ne']
    simpa only [hval] using ht
  have hrhs : Filter.Tendsto (monicCoefficientExtension B j)
      (nhdsWithin B.center {B.center}ᶜ)
      (nhds (monicCoefficientExtension B j B.center)) :=
    (monicCoefficientExtension_analyticAt B j).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  exact (tendsto_nhds_unique_of_eventuallyEq hlhs hrhs
    (eventually_pow_mul_monicCoefficient_eq_extension B j)).symm

private theorem orders_eq_indices_of_extension_center_zero {s : ℕ} (B : AdaptedBasis s)
    (hzero : ∀ j, monicCoefficientExtension B j B.center = 0) :
    ∀ i, B.order i = i := by
  have hcoefficient : coefficientIndicialPolynomial B = fallingFactorial s := by
    rw [coefficientIndicialPolynomial]
    simp [hzero]
  have hpoly : fallingFactorial s = indicialPolynomial B.order :=
    hcoefficient.symm.trans (coefficientIndicialPolynomial_eq_indicialPolynomial B)
  have hlt : ∀ i, B.order i < s := by
    intro i
    have heval := congrArg (Polynomial.eval (B.order i : ℂ)) hpoly
    rw [indicialPolynomial_apply_order] at heval
    rw [fallingFactorial_eq_descPochhammer,
      descPochhammer_eval_eq_descFactorial] at heval
    have hnat : (B.order i).descFactorial s = 0 := by exact_mod_cast heval
    exact Nat.descFactorial_eq_zero_iff_lt.mp hnat
  let g : Fin s → Fin s := fun i ↦ ⟨B.order i, hlt i⟩
  have hg : StrictMono g := fun _ _ hij ↦ B.order_strictMono hij
  intro i
  exact congrArg Fin.val (congrFun hg.eq_id i)

/-- Pointwise analyticity of all ordinary coefficients is equivalent to consecutive orders. -/
theorem all_monicCoefficient_analyticAt_iff {s : ℕ} (B : AdaptedBasis s) :
    (∀ j, AnalyticAt ℂ (monicCoefficient B.basis j) B.center) ↔
      ∀ i, B.order i = i := by
  constructor
  · intro hall
    have hzero : ∀ j, monicCoefficientExtension B j B.center = 0 :=
      fun j ↦ monicCoefficientExtension_center_eq_zero_of_analyticAt B j (hall j)
    exact orders_eq_indices_of_extension_center_zero B hzero
  · intro horder j
    have hdet : (wronskianMatrix B.basis B.center).det ≠ 0 := by
      have htri : (wronskianMatrix B.basis B.center).IsUpperTriangular := by
        intro i k hki
        apply B.lowerJet_eq_zero
        simpa [horder i] using hki
      rw [htri.det_ne_zero_iff]
      intro i
      change iteratedDeriv i (B.basis i) B.center ≠ 0
      simpa [horder i] using B.leadingJet_ne_zero i
    exact (cramerNumerator_analyticAt B j).div B.wronskian_det_analyticAt hdet

/-- A nonconsecutive adapted order sequence prevents pointwise coefficient analyticity. -/
theorem exists_monicCoefficient_not_analyticAt_of_nonconsecutive {s : ℕ}
    (B : AdaptedBasis s) (horder : ∃ i, B.order i ≠ i) :
    ∃ j, ¬AnalyticAt ℂ (monicCoefficient B.basis j) B.center := by
  by_contra h
  have hall : ∀ j, AnalyticAt ℂ (monicCoefficient B.basis j) B.center := by
    intro j
    by_contra hj
    exact h ⟨j, hj⟩
  obtain ⟨i, hi⟩ := horder
  exact hi ((all_monicCoefficient_analyticAt_iff B).mp hall i)

/-- Every Cramer coefficient is meromorphic at the apparent singularity. -/
theorem monicCoefficient_meromorphicAt {s : ℕ} (B : AdaptedBasis s) (j : Fin s) :
    MeromorphicAt (monicCoefficient B.basis j) B.center := by
  have h := (cramerNumerator_analyticAt B j).meromorphicAt.div
    B.wronskian_det_analyticAt.meromorphicAt
  apply h.congr
  exact Filter.Eventually.of_forall fun z ↦ rfl

/-- A coefficient with nonnegative meromorphic order has zero regular-singular residue.
Only the punctured germ is used, so its assigned value at the centre is irrelevant. -/
theorem monicCoefficientExtension_center_eq_zero_of_order_nonneg {s : ℕ}
    (B : AdaptedBasis s) (j : Fin s)
    (h : 0 ≤ meromorphicOrderAt (monicCoefficient B.basis j) B.center) :
    monicCoefficientExtension B j B.center = 0 := by
  obtain ⟨c, hc⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg
    (monicCoefficient_meromorphicAt B j) h
  have hpos : 0 < s - (j : ℕ) := Nat.sub_pos_of_lt j.isLt
  have hpower : Filter.Tendsto (fun z : ℂ ↦ (z - B.center) ^ (s - (j : ℕ)))
      (nhdsWithin B.center {B.center}ᶜ) (nhds 0) := by
    have hcontinuous : ContinuousAt (fun z : ℂ ↦ (z - B.center) ^ (s - (j : ℕ)))
        B.center := (continuousAt_id.sub continuousAt_const).pow _
    simpa [hpos.ne'] using hcontinuous.tendsto.mono_left
      (nhdsWithin_le_nhds (a := B.center) (s := {B.center}ᶜ))
  have hlhs : Filter.Tendsto
      (fun z ↦ (z - B.center) ^ (s - (j : ℕ)) * monicCoefficient B.basis j z)
      (nhdsWithin B.center {B.center}ᶜ) (nhds 0) := by
    simpa only [zero_mul] using hpower.mul hc
  have hrhs := (monicCoefficientExtension_analyticAt B j).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (a := B.center) (s := {B.center}ᶜ))
  exact (tendsto_nhds_unique_of_eventuallyEq hlhs hrhs
    (eventually_pow_mul_monicCoefficient_eq_extension B j)).symm

/-- All coefficient germs have nonnegative order exactly for consecutive adapted orders. -/
theorem all_monicCoefficient_order_nonneg_iff {s : ℕ} (B : AdaptedBasis s) :
    (∀ j, 0 ≤ meromorphicOrderAt (monicCoefficient B.basis j) B.center) ↔
      ∀ i, B.order i = i := by
  constructor
  · intro hall
    have hzero : ∀ j, monicCoefficientExtension B j B.center = 0 :=
      fun j ↦ monicCoefficientExtension_center_eq_zero_of_order_nonneg B j (hall j)
    exact orders_eq_indices_of_extension_center_zero B hzero
  · intro horder j
    exact ((all_monicCoefficient_analyticAt_iff B).mpr horder j).meromorphicOrderAt_nonneg

/-- Removability means an analytic extension of each coefficient's punctured germ. -/
theorem all_monicCoefficient_removable_iff {s : ℕ} (B : AdaptedBasis s) :
    (∀ j, ∃ g : ℂ → ℂ, AnalyticAt ℂ g B.center ∧
      monicCoefficient B.basis j =ᶠ[nhdsWithin B.center {B.center}ᶜ] g) ↔
      ∀ i, B.order i = i := by
  rw [← all_monicCoefficient_order_nonneg_iff B]
  exact forall_congr' fun j ↦
    (monicCoefficient_meromorphicAt B j).meromorphicOrderAt_nonneg_iff.symm

/-- A nonconsecutive adapted order sequence produces an actual nonremovable meromorphic pole. -/
theorem exists_monicCoefficient_pole_of_nonconsecutive {s : ℕ}
    (B : AdaptedBasis s) (horder : ∃ i, B.order i ≠ i) :
    ∃ j, MeromorphicAt (monicCoefficient B.basis j) B.center ∧
      meromorphicOrderAt (monicCoefficient B.basis j) B.center < 0 := by
  have h : ¬∀ j, 0 ≤ meromorphicOrderAt (monicCoefficient B.basis j) B.center := by
    intro hall
    obtain ⟨i, hi⟩ := horder
    exact hi ((all_monicCoefficient_order_nonneg_iff B).mp hall i)
  push Not at h
  obtain ⟨j, hj⟩ := h
  exact ⟨j, monicCoefficient_meromorphicAt B j, hj⟩

/-- Exact finite jet data used by the determinant and coefficient computations. -/
noncomputable def jetMatrix {s N : ℕ} (f : Fin s → ℂ → ℂ) (z₀ : ℂ) :
    Matrix (Fin s) (Fin (N + 1)) ℂ :=
  fun i n ↦ iteratedDeriv n (f i) z₀ / (n : ℕ).factorial

/-- A finite Taylor bound determined solely by the displayed adapted orders.  The extra `s`
allows the same finite table to retain the order-`s` derivatives used by the scalar equation. -/
def finiteJetBound {s : ℕ} (ν : Fin s → ℕ) : ℕ :=
  (∑ i, ν i) + s

theorem order_le_finiteJetBound {s : ℕ} (ν : Fin s → ℕ) (i : Fin s) :
    ν i ≤ finiteJetBound ν := by
  have hi : ν i ≤ ∑ k, ν k := by
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  exact hi.trans (Nat.le_add_right _ _)

/-- The leading determinant computed from a finite Taylor table. -/
noncomputable def finiteJetLeadingDet {s : ℕ} (ν : Fin s → ℕ)
    (J : Matrix (Fin s) (Fin (finiteJetBound ν + 1)) ℂ) : ℂ :=
  (∏ i, J i ⟨ν i, Nat.lt_succ_of_le (order_le_finiteJetBound ν i)⟩) *
    (fallingFactorialMatrix ν).det

/-- The complete exact output needed for the indicial and removability decisions is finite:
the order list, its leading determinant, and its indicial product. -/
structure FiniteJetOutput (s : ℕ) where
  /-- The strictly increasing leading Taylor orders of the adapted basis. -/
  order : Fin s → ℕ
  /-- The determinant of the leading coefficient matrix recovered from the finite jet table. -/
  leadingDet : ℂ
  /-- The indicial polynomial whose roots are the displayed leading orders. -/
  indicial : Polynomial ℂ
  /-- Whether the leading orders are consecutive, equivalently whether the singularity removes. -/
  removable : Prop

/-- Read the exact singularity data from a displayed order list and its bounded Taylor table. -/
noncomputable def finiteJetOutput {s : ℕ} (ν : Fin s → ℕ)
    (J : Matrix (Fin s) (Fin (finiteJetBound ν + 1)) ℂ) : FiniteJetOutput s where
  order := ν
  leadingDet := finiteJetLeadingDet ν J
  indicial := indicialPolynomial ν
  removable := ∀ i, ν i = i

theorem AdaptedBasis.finiteJetLeadingDet_eq {s : ℕ} (B : AdaptedBasis s) :
    finiteJetLeadingDet B.order
        (jetMatrix (N := finiteJetBound B.order) B.basis B.center) =
      (regularizedWronskianMatrix B B.center).det := by
  rw [det_regularizedWronskianMatrix_center]
  congr 1

/-- The bounded Taylor table recovers the exact leading determinant, indicial polynomial, and
removability decision.  In particular this is an exact procedure, not a numerical rank test. -/
theorem AdaptedBasis.finiteJetOutput_spec {s : ℕ} (B : AdaptedBasis s) :
    let out := finiteJetOutput B.order
      (jetMatrix (N := finiteJetBound B.order) B.basis B.center)
    out.leadingDet = (regularizedWronskianMatrix B B.center).det ∧
      out.indicial = coefficientIndicialPolynomial B ∧
      (out.removable ↔ ∀ j, ∃ g : ℂ → ℂ, AnalyticAt ℂ g B.center ∧
        monicCoefficient B.basis j =ᶠ[nhdsWithin B.center {B.center}ᶜ] g) := by
  dsimp only [finiteJetOutput]
  refine ⟨B.finiteJetLeadingDet_eq, ?_, ?_⟩
  · exact (coefficientIndicialPolynomial_eq_indicialPolynomial B).symm
  · exact (all_monicCoefficient_removable_iff B).symm

/-- The square evaluation matrix through order `s - 1`. -/
noncomputable def evaluationMatrix {s : ℕ} (f : Fin s → ℂ → ℂ) (z₀ : ℂ) :
    Matrix (Fin s) (Fin s) ℂ := wronskianMatrix f z₀

theorem evaluationMatrix_det_eq_wronskian {s : ℕ} (f : Fin s → ℂ → ℂ) (z₀ : ℂ) :
    (evaluationMatrix f z₀).det = (wronskianMatrix f z₀).det := rfl

theorem AdaptedBasis.evaluationMatrix_apply_eq_zero {s : ℕ} (B : AdaptedBasis s)
    (i j : Fin s) (hj : (j : ℕ) < B.order i) :
    evaluationMatrix B.basis B.center i j = 0 := by
  exact B.lowerJet_eq_zero i hj

theorem AdaptedBasis.order_lt_of_evaluation_det_ne_zero {s : ℕ} (B : AdaptedBasis s)
    (hdet : (evaluationMatrix B.basis B.center).det ≠ 0) (i : Fin s) : B.order i < s := by
  by_contra hi
  apply hdet
  apply Matrix.det_eq_zero_of_row_eq_zero i
  intro j
  apply B.evaluationMatrix_apply_eq_zero
  exact j.isLt.trans_le (Nat.le_of_not_gt hi)

theorem AdaptedBasis.order_eq_index_of_evaluation_det_ne_zero {s : ℕ} (B : AdaptedBasis s)
    (hdet : (evaluationMatrix B.basis B.center).det ≠ 0) (i : Fin s) :
    B.order i = i := by
  let g : Fin s → Fin s := fun j ↦ ⟨B.order j, B.order_lt_of_evaluation_det_ne_zero hdet j⟩
  have hg : StrictMono g := fun _ _ hij ↦ B.order_strictMono hij
  have hgi := congrFun hg.eq_id i
  exact congrArg Fin.val hgi

/-- The centre evaluation map is invertible exactly for the consecutive order sequence. -/
theorem AdaptedBasis.evaluation_det_ne_zero_iff {s : ℕ} (B : AdaptedBasis s) :
    (evaluationMatrix B.basis B.center).det ≠ 0 ↔ ∀ i, B.order i = i := by
  constructor
  · exact fun hdet i ↦ B.order_eq_index_of_evaluation_det_ne_zero hdet i
  · intro horder
    have htri : (evaluationMatrix B.basis B.center).IsUpperTriangular := by
      intro i j hji
      apply B.evaluationMatrix_apply_eq_zero
      simpa [horder i] using hji
    rw [htri.det_ne_zero_iff]
    intro i
    change iteratedDeriv i (B.basis i) B.center ≠ 0
    simpa [horder i] using B.leadingJet_ne_zero i

/-- Removability is equivalent to invertibility of the initial-jet evaluation map. -/
theorem all_monicCoefficient_removable_iff_evaluation_det_ne_zero {s : ℕ}
    (B : AdaptedBasis s) :
    (∀ j, ∃ g : ℂ → ℂ, AnalyticAt ℂ g B.center ∧
      monicCoefficient B.basis j =ᶠ[nhdsWithin B.center {B.center}ᶜ] g) ↔
      (evaluationMatrix B.basis B.center).det ≠ 0 :=
  (all_monicCoefficient_removable_iff B).trans B.evaluation_det_ne_zero_iff.symm

/-- Removability is equivalently nonvanishing of the ordinary Wronskian at the centre. -/
theorem all_monicCoefficient_removable_iff_wronskian_det_ne_zero {s : ℕ}
    (B : AdaptedBasis s) :
    (∀ j, ∃ g : ℂ → ℂ, AnalyticAt ℂ g B.center ∧
      monicCoefficient B.basis j =ᶠ[nhdsWithin B.center {B.center}ᶜ] g) ↔
      (wronskianMatrix B.basis B.center).det ≠ 0 := by
  simpa only [evaluationMatrix_det_eq_wronskian] using
    all_monicCoefficient_removable_iff_evaluation_det_ne_zero B

theorem AdaptedBasis.index_le_order {s : ℕ} (B : AdaptedBasis s) (i : Fin s) :
    (i : ℕ) ≤ B.order i := by
  induction h : i.val generalizing i with
  | zero => exact Nat.zero_le _
  | succ n ih =>
      let j : Fin s := ⟨n, by omega⟩
      have hji : j < i := by
        change n < i.val
        omega
      have hprev : n ≤ B.order j := by
        simpa [j] using ih j rfl
      have hlt := B.order_strictMono hji
      omega

theorem AdaptedBasis.sum_index_le_sum_order {s : ℕ} (B : AdaptedBasis s) :
    (∑ i : Fin s, (i : ℕ)) ≤ ∑ i, B.order i :=
  Finset.sum_le_sum fun i _ ↦ B.index_le_order i

/-- The exact order predicted for the Wronskian of an adapted basis. -/
def wronskianOrder {s : ℕ} (ν : Fin s → ℕ) : ℕ :=
  (∑ i, ν i) - s * (s - 1) / 2

theorem sum_fin_val (s : ℕ) :
    (∑ i : Fin s, (i : ℕ)) = s * (s - 1) / 2 := by
  rw [Finset.sum_fin_eq_sum_range]
  calc
    (∑ i ∈ Finset.range s, if h : i < s then (⟨i, h⟩ : Fin s).val else 0) =
        ∑ i ∈ Finset.range s, i := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [Finset.mem_range.mp hi]
    _ = s * (s - 1) / 2 := Finset.sum_range_id s

/-- The exact Wronskian order is the adapted-order sum minus the universal derivative shift. -/
theorem AdaptedBasis.wronskian_order_eq {s : ℕ} (B : AdaptedBasis s) :
    analyticOrderAt (fun z ↦ (wronskianMatrix B.basis z).det) B.center =
      wronskianOrder B.order := by
  let T := ∑ i : Fin s, (i : ℕ)
  let S := ∑ i, B.order i
  have hle : T ≤ S := B.sum_index_le_sum_order
  have hnat : T + (S - T) = S := Nat.add_sub_of_le hle
  have hcast : (T : ℕ∞) + (S - T : ℕ∞) = (S : ℕ∞) := by
    exact_mod_cast hnat
  rw [wronskianOrder, ← sum_fin_val s]
  change analyticOrderAt (fun z ↦ (wronskianMatrix B.basis z).det) B.center =
    (S - T : ℕ∞)
  exact (ENat.addLECancellable_natCast T).inj_right.mp
    (B.wronskian_order_add_index_sum.trans hcast.symm)

end
end ApparentSingularity
end ModularForm
