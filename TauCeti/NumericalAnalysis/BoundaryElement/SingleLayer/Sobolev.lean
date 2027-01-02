/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Fractional.Boundary
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.HHalf
public import TauCeti.NumericalAnalysis.BoundaryElement.LayerPotential
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lp
import TauCeti.Analysis.PDE.Caccioppoli.Functional
import TauCeti.Analysis.PDE.FundamentalSolution.InnerProductSpace.Sobolev
import TauCeti.Analysis.Sobolev.LipschitzDomain.SurfaceMeasure.Growth
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Integral.DistRpow
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Integral.SchurTest.Factorized
import TauCeti.MeasureTheory.Measure.Hausdorff.Energy
import TauCeti.MeasureTheory.Measure.Typeclasses.Finite
import TauCeti.Topology.MetricSpace.Bounded

/-!
# The single-layer potential in the energy space

Let `Φ = TauCeti.laplaceFundamentalSolution F` be the fundamental solution of the Laplace equation
in the plane or in space, `m = dim F ∈ {2, 3}`, and `S φ x = ∫ Φ(x - y) φ y dσ(y)` the single-layer
potential (`TauCeti.singleLayerPotential`) of a density `φ` on the boundary `Γ` of a bounded
Lipschitz domain `Ω` with surface measure `σ`. For `φ ∈ L²(Γ)` the potential has finite energy: it
lies in `H¹(U)` for every bounded open set `U`, also when `U` meets `Γ`, and

* `‖S φ‖_{H¹(U)} ≤ C ‖φ‖_{H^{-1/2}(Γ)}`, where `H^{-1/2}(Γ)` is the dual of the space
  `H^{1/2}(Γ)` of traces of `H¹(Ω)` (`TauCeti.HMinusHalf`);
* `∫_U ⟪∇ S φ, ∇χ⟫ = ∫_Γ φ χ dσ` for every `C¹` function `χ` with compact support in `U`.

Since `S φ` belongs to `H¹` across `Γ`, its traces from both sides agree. The weak equation contains
the jump `-φ` of its normal derivative. The estimate in the norm of `H^{-1/2}(Γ)` is what allows the
single-layer potential to be extended by density from `L²(Γ)` to `H^{-1/2}(Γ)`, the space in which
the first-kind integral equation `S φ = g` on `Γ` is posed.

## The proof

*Densities in `L²`.* The gradient of `S φ` is `-∫ φ y G(x - y) dσ(y)` with
`G = TauCeti.divergenceKernel volume` of size `‖z‖^(1 - m)`. This kernel is not integrable over the
surface, whose dimension is `m - 1`, so the usual form of Schur's test does not apply. The kernel
is the geometric mean of `‖z‖^(-(m - 2 + ε))`, integrable over the surface, and `‖z‖^(-(m - ε))`,
integrable over bounded sets of `F`, and the factorized form of Schur's test gives the `L²(U)`
bound. Only the growth `σ(B(x, r)) ≤ C rᵅ`, `α > m - 2`, is used. The weak derivative and the
weak equation follow from those of `Φ` and `G` by Fubini's theorem.

*The bound by the dual norm.* For bounded `f` on a ball `B`, symmetry of `Φ` gives
`∫_B S φ f = ∫_Γ φ S_B f dσ`, where the volume potential `S_B f` is continuous and in `H¹(Ω)` with
norm at most a multiple of `‖f‖_{L²(B)}`, by the first part applied to Lebesgue measure on `B`.
Hence `‖S φ‖_{L²(B)} ≤ C ‖φ‖_{H^{-1/2}(Γ)}`. The weak equation says that `-Δ S φ` is the functional
`v ↦ ∫_Γ φ v dσ` on `H¹₀(B)`, which is bounded by `‖φ‖_{H^{-1/2}(Γ)} ‖v‖_{H¹(Ω)}`, and the interior
energy estimate (`TauCeti.W1p.exists_norm_restrictL_le_mul_norm_value_add`) bounds the gradient.

## Main declarations

* `TauCeti.exists_w1p_value_gradient_ae_eq_singleLayerPotential`: for a measure `σ` with the growth
  `C rᵅ`, `α > m - 2`, carried by a bounded set, the potential of `φ ∈ L²(σ)` lies in `H¹(U)` with
  norm at most a multiple of `‖φ‖_{L²(σ)}`.
* `TauCeti.integral_inner_neg_integral_smul_divergenceKernel_sub_gradient`: the weak equation
  `-Δ S φ = φ σ`, for an integrable density with respect to an arbitrary measure.
* `TauCeti.exists_singleLayerPotential_mem_W1p`: the single-layer potential of `φ ∈ L²(∂Ω)` on a
  bounded Lipschitz domain, with the bound by the norm of `φ` in `H^{-1/2}(∂Ω)`.

## References

* S. A. Sauter, C. Schwab, *Boundary Element Methods*, Springer, 2011, Theorems 3.1.16 and 3.3.1.
* M. Costabel, *Boundary integral operators on Lipschitz domains: elementary results*,
  SIAM J. Math. Anal. 19 (1988), 613–626, Theorem 1.
-/

public section

noncomputable section

namespace TauCeti

open Bornology Filter InnerProductSpace MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient NNReal RealInnerProductSpace Topology

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {σ : Measure F} {K : Set F} {U : Opens F}

/-! ### Potentials of square-integrable densities -/

section Kernel

variable {C : ℝ≥0} {α R : ℝ}

omit [BorelSpace F] in
/-- A measure carried by a bounded set `K` whose balls centred in `K` have the growth `C rᵅ` is
finite. -/
private theorem isFiniteMeasure_of_growth (hK : IsBounded K) (hσ : σ Kᶜ = 0) (hR : 0 < R)
    (hball : ∀ x ∈ K, ∀ r, 0 < r → r ≤ R → σ (closedBall x r) ≤ C * ENNReal.ofReal (r ^ α)) :
    IsFiniteMeasure σ := by
  refine hK.isCompact_closure.isFiniteMeasure_of_measure_closedBall_lt_top
    (measure_mono_null (compl_subset_compl.2 subset_closure) hσ) (half_pos hR) fun x hx ↦ ?_
  obtain ⟨y, hy, hxy⟩ := mem_closure_iff.1 hx (R / 2) (half_pos hR)
  calc σ (closedBall x (R / 2)) ≤ σ (closedBall y R) :=
        measure_mono (closedBall_subset_closedBall' (by linarith))
    _ ≤ C * ENNReal.ofReal (R ^ α) := hball y hy R hR le_rfl
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top

/-- **The `L²` estimate for the kernel `‖x - y‖^(1 - m)`** between a measure `σ` with the growth
`C rᵅ`, `α > m - 2`, and Lebesgue measure on a bounded open set, `m = dim F ≥ 2`. Schur's test
applies to the factorization `1 - m = -(m - 2 + ε)/2 - (m - ε)/2`: the kernel
`‖x - y‖^(-(m - 2 + ε))` has bounded integrals against `σ`, and `‖x - y‖^(-(m - ε))` against
Lebesgue measure on bounded sets. -/
private theorem exists_setLIntegral_sq_lintegral_enorm_sub_rpow_mul_le
    (hF : 2 ≤ finrank ℝ F) (hK : IsBounded K) (hσ : σ Kᶜ = 0)
    (hα : (finrank ℝ F : ℝ) - 2 < α) (hR : 0 < R)
    (hball : ∀ x ∈ K, ∀ r, 0 < r → r ≤ R → σ (closedBall x r) ≤ C * ENNReal.ofReal (r ^ α))
    (hU : IsBounded (U : Set F)) :
    ∃ M : ℝ≥0, ∀ g : F → ℝ≥0∞, AEMeasurable g σ →
      ∫⁻ x in U, (∫⁻ y, ‖x - y‖ₑ ^ (1 - (finrank ℝ F : ℝ)) * g y ∂σ) ^ 2 ≤
        M * ∫⁻ y, g y ^ 2 ∂σ := by
  have := isFiniteMeasure_of_growth hK hσ hR hball
  have hm : (2 : ℝ) ≤ finrank ℝ F := Nat.ofNat_le_cast.2 hF
  set m : ℝ := (finrank ℝ F : ℝ)
  set ε : ℝ := min 1 ((α - (m - 2)) / 2)
  have hε : 0 < ε := lt_min one_pos (by linarith)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεα : ε ≤ (α - (m - 2)) / 2 := min_le_right _ _
  -- The rows: the growth bound holds at every scale and centre.
  obtain ⟨C', hC'⟩ := exists_measure_closedBall_le_of_forall_mem hσ ENNReal.coe_ne_top
    (by linarith) hR hball
  obtain ⟨A, hA⟩ : ∃ A : ℝ≥0, ∀ x : F, ∫⁻ y, ‖x - y‖ₑ ^ (-(m - 2 + ε)) ∂σ ≤ A := by
    have hfin := measure_univ_add_mul_two_rpow_mul_inv_ne_top (μ := σ)
      (ENNReal.coe_ne_top (r := C')) (show m - 2 + ε < α by linarith)
    refine ⟨(σ univ + C' * 2 ^ (m - 2 + ε) * (1 - 2 ^ (m - 2 + ε - α))⁻¹).toNNReal, fun x ↦ ?_⟩
    rw [ENNReal.coe_toNNReal hfin]
    simp_rw [← eDist_eq_eNorm_sub]
    exact lintegral_edist_rpow_neg_le (by linarith) fun r hr _ ↦ by
      rw [ENNReal.ofReal_rpow_of_pos hr]
      exact hC' x r hr
  -- The columns: `U` lies in a ball of fixed radius about every point of `K`.
  obtain ⟨D, hD⟩ := (hU.union hK).subset_closedBall 0
  obtain ⟨B, hB⟩ : ∃ B : ℝ≥0, ∀ y ∈ K, ∫⁻ x in U, ‖x - y‖ₑ ^ (-(m - ε)) ≤ B := by
    refine ⟨(m * volume.real (ball (0 : F) 1) *
      ((2 * max D 0) ^ (m + -(m - ε)) / (m + -(m - ε)))).toNNReal, fun y hy ↦ ?_⟩
    have hsub : (U : Set F) ⊆ closedBall y (2 * max D 0) := fun x hx ↦ by
      have h1 : ‖x‖ ≤ D := by simpa using hD (Or.inl hx)
      have h2 : ‖y‖ ≤ D := by simpa using hD (Or.inr hy)
      rw [mem_closedBall, dist_eq_norm]
      linarith [norm_sub_le x y, le_max_left D 0]
    refine (lintegral_mono_set hsub).trans_eq ?_
    simp_rw [← eDist_eq_eNorm_sub, edist_comm _ y, eDist_eq_eNorm_sub]
    exact setLIntegral_closedBall_enorm_sub_rpow (by linarith) (by positivity) y
  have hKae : ∀ᵐ y ∂σ, y ∈ K := by simpa using measure_eq_zero_iff_ae_notMem.1 hσ
  have hmeas (s : ℝ) : Measurable (Function.uncurry fun x y : F ↦ ‖x - y‖ₑ ^ s) := by fun_prop
  refine ⟨A * B, fun g hg ↦ ?_⟩
  rw [ENNReal.coe_mul]
  have h := lintegral_rpow_lintegral_mul_le_of_le_rpow_mul_rpow (μ := volume.restrict U) (ν := σ)
    (k := fun x y ↦ ‖x - y‖ₑ ^ (1 - m)) (a := fun x y ↦ ‖x - y‖ₑ ^ (-(m - 2 + ε)))
    (b := fun x y ↦ ‖x - y‖ₑ ^ (-(m - ε))) (p := 2) (q := 2)
    (ae_of_all _ fun x ↦ ((hmeas _).comp measurable_prodMk_left).aemeasurable)
    (hmeas _).aemeasurable hg Real.HolderConjugate.two_two
    (ae_of_all _ fun x ↦ ae_of_all _ fun y ↦ ?_) (ae_of_all _ hA) (hKae.mono hB)
  · simpa only [show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_two] using h
  · rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
    rcases eq_or_ne ‖x - y‖ₑ 0 with h0 | h0
    · rw [h0, ENNReal.zero_rpow_of_neg (y := _ * _) (by linarith),
        ENNReal.zero_rpow_of_neg (y := _ * _) (by linarith)]
      simp
    · rw [← ENNReal.rpow_add _ _ h0 eNorm_ne_top]
      exact le_of_eq (by ring_nf)

/-- For a density `φ ∈ L²(σ)` and a kernel `k` of size `‖z‖^(1 - m)` on bounded sets, the integral
of `‖φ y k(x - y)‖` over `y` is almost everywhere in `U` at most a function `P`, whose square has
integral at most a multiple of `‖φ‖²`. -/
private theorem exists_lintegral_enorm_smul_comp_sub_le {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (hF : 2 ≤ finrank ℝ F) (hK : IsBounded K) (hσ : σ Kᶜ = 0)
    (hα : (finrank ℝ F : ℝ) - 2 < α) (hR : 0 < R)
    (hball : ∀ x ∈ K, ∀ r, 0 < r → r ≤ R → σ (closedBall x r) ≤ C * ENNReal.ofReal (r ^ α))
    (hU : IsBounded (U : Set F)) {k : F → V}
    (hkD : ∀ D : ℝ, ∃ c : ℝ≥0, ∀ z, ‖z‖ ≤ D → ‖k z‖ₑ ≤ c * ‖z‖ₑ ^ (1 - (finrank ℝ F : ℝ))) :
    ∃ M : ℝ≥0, ∀ φ : F → ℝ, MemLp φ 2 σ → ∃ P : F → ℝ≥0∞,
      (∀ᵐ x ∂volume.restrict (U : Set F), ∫⁻ y, ‖φ y • k (x - y)‖ₑ ∂σ ≤ P x) ∧
        ∫⁻ x in U, P x ^ 2 ≤ (M * eLpNorm φ 2 σ) ^ 2 := by
  obtain ⟨M, hM⟩ := exists_setLIntegral_sq_lintegral_enorm_sub_rpow_mul_le hF hK hσ hα hR hball hU
  obtain ⟨D, hD⟩ := (hU.union hK).subset_closedBall 0
  obtain ⟨c, hc⟩ := hkD (D + D)
  have hKae : ∀ᵐ y ∂σ, y ∈ K := by simpa using measure_eq_zero_iff_ae_notMem.1 hσ
  refine ⟨c * NNReal.sqrt M, fun φ hφ ↦
    ⟨fun x ↦ c * ∫⁻ y, ‖x - y‖ₑ ^ (1 - (finrank ℝ F : ℝ)) * ‖φ y‖ₑ ∂σ, ?_, ?_⟩⟩
  · filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with x hx
    rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    refine lintegral_mono_ae (hKae.mono fun y hy ↦ ?_)
    have hxy : ‖x - y‖ ≤ D + D := (norm_sub_le x y).trans (add_le_add
      (by simpa using hD (Or.inl hx)) (by simpa using hD (Or.inr hy)))
    rw [eNorm_smul, mul_comm, ← mul_assoc]
    gcongr
    exact hc _ hxy
  · have h2 := lintegral_enorm_pow_eq_eLpNorm_pow two_ne_zero hφ.aestronglyMeasurable
    rw [Nat.cast_ofNat] at h2
    have hs : ((NNReal.sqrt M : ℝ≥0) : ℝ≥0∞) ^ 2 = M := by
      rw [← ENNReal.coe_pow, NNReal.sq_sqrt]
    simp_rw [mul_pow]
    rw [lintegral_const_mul' _ _ (by finiteness), ENNReal.coe_mul, mul_pow, hs, mul_assoc, ← h2]
    gcongr
    exact hM _ hφ.aestronglyMeasurable.eNorm

/-- **Potentials of square-integrable densities.** If `k` is at most a multiple of `‖z‖^(1 - m)` on
bounded sets and `σ` has the growth `C rᵅ`, `α > m - 2`, then for `φ ∈ L²(σ)` the function
`(x, y) ↦ φ y k(x - y)` is integrable on `U × F`, and the potential `x ↦ ∫ φ y k(x - y) dσ(y)` is
in `L²(U)`, with norm at most a multiple of the norm of `φ`. -/
private theorem exists_memLp_integral_smul_comp_sub {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (hF : 2 ≤ finrank ℝ F) (hK : IsBounded K) (hσ : σ Kᶜ = 0)
    (hα : (finrank ℝ F : ℝ) - 2 < α) (hR : 0 < R)
    (hball : ∀ x ∈ K, ∀ r, 0 < r → r ≤ R → σ (closedBall x r) ≤ C * ENNReal.ofReal (r ^ α))
    (hU : IsBounded (U : Set F)) {k : F → V} (hk : StronglyMeasurable k)
    (hkD : ∀ D : ℝ, ∃ c : ℝ≥0, ∀ z, ‖z‖ ≤ D → ‖k z‖ₑ ≤ c * ‖z‖ₑ ^ (1 - (finrank ℝ F : ℝ))) :
    ∃ M : ℝ≥0, ∀ φ : F → ℝ, MemLp φ 2 σ →
      Integrable (fun p : F × F ↦ φ p.2 • k (p.1 - p.2)) ((volume.restrict U).prod σ) ∧
        eLpNorm (fun x ↦ ∫ y, φ y • k (x - y) ∂σ) 2 (volume.restrict U) ≤ M * eLpNorm φ 2 σ := by
  have := isFiniteMeasure_of_growth hK hσ hR hball
  obtain ⟨M, hM⟩ := exists_lintegral_enorm_smul_comp_sub_le hF hK hσ hα hR hball hU hkD
  refine ⟨M, fun φ hφ ↦ ?_⟩
  obtain ⟨P, hP, hP2⟩ := hM φ hφ
  have hmeas : AEStronglyMeasurable (fun p : F × F ↦ φ p.2 • k (p.1 - p.2))
      ((volume.restrict U).prod σ) :=
    hφ.aestronglyMeasurable.comp_snd.smul
      (hk.comp_measurable measurable_sub).aestronglyMeasurable
  have hMφ : (M * eLpNorm φ 2 σ) ^ 2 < ⊤ :=
    ENNReal.pow_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top hφ.eLpNorm_lt_top)
  refine ⟨⟨hmeas, ?_⟩, ?_⟩
  · -- On the set `U` of finite measure, `P ≤ 1 + P²` is integrable.
    rw [HasFiniteIntegral, lintegral_prod _ hmeas.eNorm]
    calc ∫⁻ x in U, ∫⁻ y, ‖φ y • k (x - y)‖ₑ ∂σ ≤ ∫⁻ x in U, (1 + P x ^ 2) := by
          refine lintegral_mono_ae (hP.mono fun x hx ↦ hx.trans ?_)
          rcases le_total (P x) 1 with h1 | h1
          · exact h1.trans le_self_add
          · exact (le_self_pow₀ h1 two_ne_zero).trans le_add_self
      _ = volume (U : Set F) + ∫⁻ x in U, P x ^ 2 := by
          rw [lintegral_add_left measurable_const, setLIntegral_one]
      _ < ⊤ := ENNReal.add_lt_top.2 ⟨hU.measure_lt_top, hP2.trans_lt hMφ⟩
  · have hf : AEStronglyMeasurable (fun x ↦ ∫ y, φ y • k (x - y) ∂σ) (volume.restrict U) :=
      hmeas.integral_prod_right'
    refine (ENNReal.pow_right_strictMono two_ne_zero).le_iff_le.1 ?_
    calc eLpNorm (fun x ↦ ∫ y, φ y • k (x - y) ∂σ) 2 (volume.restrict U) ^ 2
        = ∫⁻ x in U, ‖∫ y, φ y • k (x - y) ∂σ‖ₑ ^ 2 :=
          (lintegral_enorm_pow_eq_eLpNorm_pow two_ne_zero hf).symm
      _ ≤ ∫⁻ x in U, P x ^ 2 := lintegral_mono_ae (hP.mono fun x hx ↦ by
          gcongr
          exact (eNorm_integral_le_lintegral_eNorm _).trans hx)
      _ ≤ _ := hP2

/-- **Fubini's theorem for a potential** paired over `U` with a bounded function `h`. -/
private theorem setIntegral_inner_integral_smul_comp_sub {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] [SFinite σ] {k : F → V} {φ : F → ℝ}
    (hi : Integrable (fun p : F × F ↦ φ p.2 • k (p.1 - p.2)) ((volume.restrict U).prod σ))
    {h : F → V} (hh : AEStronglyMeasurable h (volume.restrict U)) {B : ℝ} (hB : ∀ x, ‖h x‖ ≤ B) :
    ∫ x in U, ⟪h x, ∫ y, φ y • k (x - y) ∂σ⟫ =
      ∫ y, φ y * (∫ x in U, ⟪h x, k (x - y)⟫) ∂σ := by
  have hint : Integrable (Function.uncurry fun x y ↦ ⟪h x, φ y • k (x - y)⟫)
      ((volume.restrict U).prod σ) :=
    (hi.norm.const_mul B).mono' (hh.comp_fst.inner hi.aestronglyMeasurable)
      (ae_of_all _ fun p ↦ (norm_inner_le_norm _ _).trans (by gcongr; exact hB _))
  calc _ = ∫ x in U, ∫ y, ⟪h x, φ y • k (x - y)⟫ ∂σ :=
        integral_congr_ae (hi.prod_right_ae.mono fun x hx ↦ (integral_inner hx _).symm)
    _ = ∫ y, (∫ x in U, ⟪h x, φ y • k (x - y)⟫) ∂σ := integral_integral_swap hint
    _ = _ := by simp_rw [inner_smul_right, integral_const_mul]

/-- The bound `‖G z‖ ≤ c ‖z‖^(1 - m)` of the divergence kernel, in extended norms. At the origin the
right side is `∞` for `m ≥ 2`. -/
private theorem exists_enorm_divergenceKernel_le :
    ∃ c : ℝ≥0, ∀ z : F, ‖divergenceKernel volume z‖ₑ ≤ c * ‖z‖ₑ ^ (1 - (finrank ℝ F : ℝ)) := by
  refine ⟨((finrank ℝ F : ℝ) * volume.real (ball (0 : F) 1))⁻¹.toNNReal, fun z ↦ ?_⟩
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  rw [← ofReal_norm z, ENNReal.ofReal_rpow_of_pos (norm_pos_iff.2 hz), ENNReal.ofNNReal_toNNReal,
    ← ENNReal.ofReal_mul (by positivity), ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (norm_divergenceKernel_le volume z)

/-- The integrands of the single-layer potential and of its gradient are integrable on `U × F`, and
the two potentials are bounded from `L²(σ)` to `L²(U)`. -/
private theorem exists_memLp_singleLayer (hF : finrank ℝ F = 2 ∨ finrank ℝ F = 3)
    (hK : IsBounded K) (hσ : σ Kᶜ = 0) (hα : (finrank ℝ F : ℝ) - 2 < α) (hR : 0 < R)
    (hball : ∀ x ∈ K, ∀ r, 0 < r → r ≤ R → σ (closedBall x r) ≤ C * ENNReal.ofReal (r ^ α))
    (hU : IsBounded (U : Set F)) :
    ∃ M : ℝ≥0, ∀ φ : F → ℝ, MemLp φ 2 σ →
      (Integrable (fun p : F × F ↦ φ p.2 • laplaceFundamentalSolution F (p.1 - p.2))
          ((volume.restrict U).prod σ) ∧
        Integrable (fun p : F × F ↦ φ p.2 • divergenceKernel volume (p.1 - p.2))
          ((volume.restrict U).prod σ)) ∧
      eLpNorm (fun x ↦ ∫ y, φ y • laplaceFundamentalSolution F (x - y) ∂σ) 2 (volume.restrict U) ≤
          M * eLpNorm φ 2 σ ∧
        eLpNorm (fun x ↦ ∫ y, φ y • divergenceKernel volume (x - y) ∂σ) 2 (volume.restrict U) ≤
          M * eLpNorm φ 2 σ := by
  have hF2 : 2 ≤ finrank ℝ F := by omega
  obtain ⟨M₁, hM₁⟩ := exists_memLp_integral_smul_comp_sub hF2 hK hσ hα hR hball hU
    measurable_laplaceFundamentalSolution.stronglyMeasurable
    (exists_enorm_laplaceFundamentalSolution_le (by omega))
  obtain ⟨M₂, hM₂⟩ := exists_memLp_integral_smul_comp_sub hF2 hK hσ hα hR hball hU
    (measurable_divergenceKernel volume).stronglyMeasurable
    (fun _ ↦ exists_enorm_divergenceKernel_le.imp fun _ h z _ ↦ h z)
  refine ⟨max M₁ M₂, fun φ hφ ↦ ⟨⟨(hM₁ φ hφ).1, (hM₂ φ hφ).1⟩, (hM₁ φ hφ).2.trans ?_,
    (hM₂ φ hφ).2.trans ?_⟩⟩
  · gcongr
    exact le_max_left _ _
  · gcongr
    exact le_max_right _ _

/-- **The weak derivative of the single-layer potential** of a square-integrable density on a
bounded open set. -/
private theorem hasWeakFDerivOn_singleLayerPotential (hF : finrank ℝ F = 2 ∨ finrank ℝ F = 3)
    [SFinite σ] {φ : F → ℝ}
    (hΦ : Integrable (fun p : F × F ↦ φ p.2 • laplaceFundamentalSolution F (p.1 - p.2))
      ((volume.restrict U).prod σ))
    (hG : Integrable (fun p : F × F ↦ φ p.2 • divergenceKernel volume (p.1 - p.2))
      ((volume.restrict U).prod σ)) :
    HasWeakFDerivOn volume U (fun x ↦ ∫ y, φ y • laplaceFundamentalSolution F (x - y) ∂σ)
      fun x ↦ innerSL ℝ (-∫ y, φ y • divergenceKernel volume (x - y) ∂σ) := by
  refine hasWeakFDerivOn_iff.2 fun v ↦ ?_
  have hGi : IntegrableOn (fun x ↦ innerSL ℝ (-∫ y, φ y • divergenceKernel volume (x - y) ∂σ) v)
      U := hG.integral_prod_left.neg.inner_const v
  refine (hasWeakLineDerivOn_iff (IntegrableOn.locallyIntegrableOn hΦ.integral_prod_left)
    hGi.locallyIntegrableOn).2 fun ψ hψ hψc hψs ↦ ?_
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
  have hd (x : F) : lineDeriv ℝ ψ x v = fderiv ℝ ψ x v :=
    (hψ1.differentiable one_ne_zero x).lineDeriv_eq_fderiv
  -- Off `U` the function `ψ` and its derivative vanish.
  have h0 (x : F) (hx : x ∉ (U : Set F)) : ψ x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ hx (hψs h)
  have h0' (x : F) (hx : x ∉ (U : Set F)) : fderiv ℝ ψ x v = 0 := by
    rw [fderiv_of_notMem_tsupport (𝕜 := ℝ) fun h ↦ hx (hψs h), zero_apply]
  obtain ⟨M, -, hM, hM'⟩ := hψ1.exists_abs_le_and_norm_gradient_le hψc
  have hL := setIntegral_inner_integral_smul_comp_sub hΦ (h := fun x ↦ fderiv ℝ ψ x v)
    (B := M * ‖v‖) ((hψ1.continuous_fderiv one_ne_zero).clm_apply
      continuous_const).aestronglyMeasurable fun x ↦ ((fderiv ℝ ψ x).le_opNorm v).trans (by
        gcongr
        simpa [gradient] using hM' x)
  have hR := setIntegral_inner_integral_smul_comp_sub hG (h := fun x ↦ ψ x • v)
    (B := M * ‖v‖) (hψ.continuous.smul continuous_const).aestronglyMeasurable fun x ↦ by
      rw [norm_smul]
      gcongr
      exact hM x
  have hkey (y : F) : ∫ x in U, ⟪fderiv ℝ ψ x v, laplaceFundamentalSolution F (x - y)⟫ =
      ∫ x in U, ⟪ψ x • v, divergenceKernel volume (x - y)⟫ := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by simp [h0' x hx],
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by simp [h0 x hx]]
    simpa [real_inner_smul_left, real_inner_comm, mul_comm] using
      integral_fderiv_mul_laplaceFundamentalSolution_sub hF hψ1 hψc y v
  simp_rw [hkey, ← hR] at hL
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (U : Set F)) (f := fun x ↦
      lineDeriv ℝ ψ x v • _) fun x hx ↦ by rw [hd, h0' x hx, zero_smul],
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (U : Set F)) (f := fun x ↦
      ψ x • _) fun x hx ↦ by rw [h0 x hx, zero_smul], ← integral_neg]
  simpa [hd, real_inner_smul_left, real_inner_comm, mul_comm] using hL

/-- **The single-layer potential of a square-integrable density lies in `H¹` of bounded sets**, in
the plane and in space: for a measure `σ` carried by a bounded set `K` whose balls centred in `K` of
radius `0 < r ≤ R` have mass at most `C rᵅ`, with `α > m - 2`, and a density `φ ∈ L²(σ)`, the
potential `S φ` is the value of an element `u` of `W^{1,2}(U)` on every bounded open set `U`, with
weak gradient `-∫ φ y G(x - y) dσ(y)`, `G = TauCeti.divergenceKernel volume`, and the norm of `u` is
at most a multiple of the `L²(σ)` norm of `φ`. No distance between `U` and `K` is needed. -/
theorem exists_w1p_value_gradient_ae_eq_singleLayerPotential
    (hF : finrank ℝ F = 2 ∨ finrank ℝ F = 3) (hK : IsBounded K) (hσ : σ Kᶜ = 0)
    (hα : (finrank ℝ F : ℝ) - 2 < α) (hR : 0 < R)
    (hball : ∀ x ∈ K, ∀ r, 0 < r → r ≤ R → σ (closedBall x r) ≤ C * ENNReal.ofReal (r ^ α))
    (hU : IsBounded (U : Set F)) :
    ∃ M : ℝ≥0, ∀ φ : F → ℝ, MemLp φ 2 σ → ∃ u : W1p volume U 2,
      W1p.value u =ᵐ[volume.restrict U] singleLayerPotential σ φ ∧
      W1p.gradient u =ᵐ[volume.restrict U]
        (fun x ↦ -∫ y, φ y • divergenceKernel volume (x - y) ∂σ) ∧
      ‖u‖ₑ ≤ M * eLpNorm φ 2 σ := by
  have := isFiniteMeasure_of_growth hK hσ hR hball
  obtain ⟨M, hM⟩ := exists_memLp_singleLayer hF hK hσ hα hR hball hU
  refine ⟨M + M, fun φ hφ ↦ ?_⟩
  obtain ⟨⟨hΦ, hG⟩, hΦM, hGM⟩ := hM φ hφ
  have hS : singleLayerPotential σ φ =
      fun x ↦ ∫ y, φ y • laplaceFundamentalSolution F (x - y) ∂σ := by
    ext x
    simp_rw [singleLayerPotential_def, smul_eq_mul, mul_comm]
  have htop : M * eLpNorm φ 2 σ < ⊤ := ENNReal.mul_lt_top ENNReal.coe_lt_top hφ.eLpNorm_lt_top
  have hSL : MemLp (singleLayerPotential σ φ) 2 (volume.restrict U) :=
    hS ▸ (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (hΦM.trans_lt htop)
  have hGL : MemLp (fun x ↦ -∫ y, φ y • divergenceKernel volume (x - y) ∂σ) 2
      (volume.restrict U) :=
    ((memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (hGM.trans_lt htop)).neg
  obtain ⟨u, hu, hu'⟩ := W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hSL
    ((innerSL ℝ (E := F)).comp_memLp' hGL) (hS ▸ hasWeakFDerivOn_singleLayerPotential hF hΦ hG)
  have hu'' : W1p.gradient u =ᵐ[volume.restrict U]
      fun x ↦ -∫ y, φ y • divergenceKernel volume (x - y) ∂σ :=
    hu'.trans (ae_of_all _ fun x ↦ (toDual ℝ F).symm_apply_apply _)
  refine ⟨u, hu, hu'', (W1p.enorm_le_enorm_value_add_enorm_gradient u).trans ?_⟩
  rw [Lp.eNorm_def, Lp.eNorm_def, eLpNorm_congr_ae hu, eLpNorm_congr_ae hu'', hS,
    ENNReal.coe_add, add_mul]
  exact add_le_add hΦM ((eLpNorm_neg (f := fun x ↦ ∫ y, φ y • divergenceKernel volume (x - y) ∂σ)
    ..).trans_le hGM)

/-- For an integrable density `φ`, `(x, y) ↦ φ y G(x - y)` is integrable on `s × F` for every
bounded set `s`, since the integral of `‖G(x - y)‖` over `x ∈ s` is bounded in `y`. -/
private theorem integrable_smul_divergenceKernel_prod [Nontrivial F] [SFinite σ] {φ : F → ℝ}
    (hφ : Integrable φ σ) {s : Set F} (hs : IsBounded s) :
    Integrable (fun p : F × F ↦ φ p.2 • divergenceKernel volume (p.1 - p.2))
      ((volume.restrict s).prod σ) := by
  have hm : (1 : ℝ) ≤ finrank ℝ F := Nat.one_le_cast.2 finrank_pos
  have : IsFiniteMeasure (volume.restrict s) := isFiniteMeasure_restrict.2 hs.measure_lt_top.ne
  obtain ⟨c, hc⟩ := exists_enorm_divergenceKernel_le (F := F)
  set v : ℝ≥0∞ := volume (ball (0 : F) 1)
  set A : ℝ≥0∞ := volume.restrict s univ + v * 2 ^ ((finrank ℝ F : ℝ) - 1) *
    (1 - 2 ^ ((finrank ℝ F : ℝ) - 1 - finrank ℝ F))⁻¹
  have hA : A ≠ ⊤ :=
    measure_univ_add_mul_two_rpow_mul_inv_ne_top measure_ball_lt_top.ne (sub_one_lt _)
  have hG (y : F) : ∫⁻ x in s, ‖divergenceKernel volume (x - y)‖ₑ ≤ c * A := by
    have h : ∫⁻ x in s, edist y x ^ (-((finrank ℝ F : ℝ) - 1)) ≤ A :=
      lintegral_edist_rpow_neg_le (by linarith) fun r hr _ ↦ by
        refine (Measure.restrict_apply_le _ _).trans_eq ?_
        rw [Measure.addHaar_closedBall _ y hr.le, mul_comm, ENNReal.ofReal_pow hr.le,
          ENNReal.rpow_natCast]
    calc ∫⁻ x in s, ‖divergenceKernel volume (x - y)‖ₑ
        ≤ ∫⁻ x in s, c * edist y x ^ (-((finrank ℝ F : ℝ) - 1)) := lintegral_mono fun x ↦ by
          rw [edist_comm, eDist_eq_eNorm_sub, neg_sub]
          exact hc _
      _ ≤ c * A := by
          rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top]
          gcongr
  have hmeas : AEStronglyMeasurable (fun p : F × F ↦ φ p.2 • divergenceKernel volume (p.1 - p.2))
      ((volume.restrict s).prod σ) :=
    hφ.aestronglyMeasurable.comp_snd.smul ((measurable_divergenceKernel volume).comp
      measurable_sub).aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod_symm _ hmeas.eNorm]
  refine lt_of_le_of_lt (lintegral_mono (g := fun y ↦ ‖φ y‖ₑ * (c * A)) fun y ↦ ?_) ?_
  · simp_rw [eNorm_smul]
    rw [lintegral_const_mul' _ _ eNorm_ne_top]
    gcongr
    exact hG y
  · rw [lintegral_mul_const' _ _ (by finiteness)]
    exact ENNReal.mul_lt_top hφ.hasFiniteIntegral (by finiteness)

/-- **The weak equation of the single-layer potential** `-Δ S φ = φ σ`:
`∫ ⟪-∫ φ y G(x - y) dσ(y), ∇χ x⟫ dx = ∫ φ χ dσ` for every measure `σ`, every integrable density `φ`
and every `C¹` function `χ` with compact support, where `G = TauCeti.divergenceKernel volume`. In
the plane and in space `-∫ φ y G(x - y) dσ(y)` is the gradient of `S φ`. -/
theorem integral_inner_neg_integral_smul_divergenceKernel_sub_gradient [Nontrivial F] {φ : F → ℝ}
    (hφ : Integrable φ σ) {χ : F → ℝ} (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ) :
    ∫ x, ⟪-∫ y, φ y • divergenceKernel volume (x - y) ∂σ, ∇ χ x⟫ = ∫ y, φ y * χ y ∂σ := by
  -- The density vanishes outside a set on which `σ` is `σ`-finite.
  wlog hfin : SFinite σ generalizing σ
  · have hf := hφ.aefinStronglyMeasurable
    have h0 := (ae_restrict_iff' hf.measurableSet.compl).1 hf.ae_eq_zero_compl
    have hG (x : F) : ∫ y in hf.sigmaFiniteSet, φ y • divergenceKernel volume (x - y) ∂σ =
        ∫ y, φ y • divergenceKernel volume (x - y) ∂σ :=
      setIntegral_eq_integral_of_ae_compl_eq_zero (h0.mono fun y hy hys ↦ by simp [hy hys])
    have hχ' : ∫ y in hf.sigmaFiniteSet, φ y * χ y ∂σ = ∫ y, φ y * χ y ∂σ :=
      setIntegral_eq_integral_of_ae_compl_eq_zero (h0.mono fun y hy hys ↦ by simp [hy hys])
    have h := this (hφ.restrict (s := hf.sigmaFiniteSet)) inferInstance
    simpa only [hG, hχ'] using h
  obtain ⟨r, hr⟩ := hχc.isCompact.isBounded.subset_ball 0
  obtain ⟨B, -, -, hB⟩ := hχ.exists_abs_le_and_norm_gradient_le hχc
  have h0 (x : F) (hx : x ∉ ball (0 : F) r) : ∇ χ x = 0 := by
    rw [gradient, fderiv_of_notMem_tsupport (𝕜 := ℝ) fun h ↦ hx (hr h), map_zero]
  have h := setIntegral_inner_integral_smul_comp_sub (U := ⟨ball 0 r, isOpen_ball⟩)
    (integrable_smul_divergenceKernel_prod hφ isBounded_ball)
    (hχ.continuous_gradient one_ne_zero).aestronglyMeasurable hB
  have hkey (y : F) : ∫ x in ball 0 r, ⟪∇ χ x, divergenceKernel volume (x - y)⟫ = -χ y := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [h0 x hx, inner_zero_left]]
    simpa [inner_gradient_left] using hχ.integral_fderiv_apply_divergenceKernel_sub hχc y
  simp_rw [Opens.coe_mk, hkey, mul_neg, integral_neg] at h
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
    rw [h0 x hx, inner_zero_left]] at h
  simp_rw [inner_neg_left, integral_neg, real_inner_comm (∇ χ _)]
  rw [h, neg_neg]

/-- **The single-layer potential is symmetric** between `σ` and Lebesgue measure on `U`:
`∫_U S φ f = ∫ φ S_U f dσ` for `φ ∈ L²(σ)` and bounded `f`, where `S_U` is the volume potential on
`U`. -/
private theorem setIntegral_singleLayerPotential_mul (hF : finrank ℝ F = 2 ∨ finrank ℝ F = 3)
    (hK : IsBounded K) (hσ : σ Kᶜ = 0) (hα : (finrank ℝ F : ℝ) - 2 < α) (hR : 0 < R)
    (hball : ∀ x ∈ K, ∀ r, 0 < r → r ≤ R → σ (closedBall x r) ≤ C * ENNReal.ofReal (r ^ α))
    (hU : IsBounded (U : Set F)) {φ : F → ℝ} (hφ : MemLp φ 2 σ) {f : F → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict U)) {B : ℝ} (hB : ∀ x, ‖f x‖ ≤ B) :
    ∫ x in U, singleLayerPotential σ φ x * f x =
      ∫ y, φ y * singleLayerPotential (volume.restrict U) f y ∂σ := by
  have := isFiniteMeasure_of_growth hK hσ hR hball
  obtain ⟨M, hM⟩ := exists_memLp_singleLayer hF hK hσ hα hR hball hU
  have h := setIntegral_inner_integral_smul_comp_sub (hM φ hφ).1.1 hf hB
  simpa [singleLayerPotential_def, laplaceFundamentalSolution_sub_comm, mul_comm] using h

end Kernel

/-! ### The energy estimate on a Lipschitz domain -/

section Lipschitz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Opens F}

variable [Nontrivial F] {C : ℝ≥0} {α R : ℝ}

/-- **The trace of a volume potential.** For a bounded density `f` on a bounded open set `U`, the
volume potential `S_U f` is the value of an element `w` of `H¹(Ω)` with trace `S_U f` on `∂Ω`, and
the norm of `w` is at most a multiple of the `L²(U)` norm of `f`. -/
private theorem exists_w1p_frontierTrace_ae_eq_singleLayerPotential
    (hF : finrank ℝ F = 2 ∨ finrank ℝ F = 3) (hΩ : (Ω : Set F).IsLipschitzDomain E)
    (hb : IsBounded (Ω : Set F)) (hU : IsBounded (U : Set F)) :
    ∃ M : ℝ≥0, ∀ f : F → ℝ, MemLp f ⊤ (volume.restrict U) → ∃ w : W1p volume Ω 2,
      W1p.frontierTraceOfIsLipschitzDomain ENNReal.ofNat_ne_top hΩ hb w
        =ᵐ[(μHE[finrank ℝ F - 1] : Measure F).restrict (frontier (Ω : Set F))]
          singleLayerPotential (volume.restrict U) f ∧
      ‖w‖ₑ ≤ M * eLpNorm f 2 (volume.restrict U) := by
  have : IsFiniteMeasure (volume.restrict (U : Set F)) :=
    isFiniteMeasure_restrict.2 hU.measure_lt_top.ne
  -- Lebesgue measure on `U` is carried by the compact set `closure U` and has the growth `r^m`.
  have hUσ : (volume.restrict (U : Set F)) (closure (U : Set F))ᶜ = 0 := by
    rw [Measure.restrict_apply isClosed_closure.measurableSet.compl,
      (disjoint_compl_left.mono_right subset_closure).inter_eq, measure_empty]
  have hUball : ∀ x ∈ closure (U : Set F), ∀ r, 0 < r → r ≤ 1 → volume.restrict (U : Set F)
      (closedBall x r) ≤ (volume (ball (0 : F) 1)).toNNReal *
        ENNReal.ofReal (r ^ (finrank ℝ F : ℝ)) := fun x _ r hr _ ↦ by
    rw [ENNReal.coe_toNNReal measure_ball_lt_top.ne, Real.rpow_natCast, mul_comm,
      ← Measure.addHaar_closedBall _ x hr.le]
    exact Measure.restrict_apply_le _ _
  have hUα : (finrank ℝ F : ℝ) - 2 < finrank ℝ F := by linarith
  obtain ⟨M, hM⟩ := exists_w1p_value_gradient_ae_eq_singleLayerPotential hF hU.closure
    hUσ hUα one_pos hUball hb
  refine ⟨M, fun f hf ↦ ?_⟩
  obtain ⟨w, hw, -, hwM⟩ := hM f (hf.mono_exponent le_top)
  exact ⟨w, W1p.frontierTraceOfIsLipschitzDomain_ae_eq_of_continuousOn ENNReal.ofNat_ne_top hΩ hb
    (continuous_singleLayerPotential hF hU.isCompact_closure hUσ hUα one_pos hUball
      hf).continuousOn hw, hwM⟩

/-- **The `L²` bound of the single-layer potential by the dual norm**, by duality: the pairing of
`S φ` with a bounded function `f` on `U` is the pairing of `φ` with the trace of the volume
potential of `f`, whose `H¹(Ω)` norm is at most a multiple of the `L²(U)` norm of `f`. -/
private theorem exists_norm_value_le_mul_norm_ofL2 (hF : finrank ℝ F = 2 ∨ finrank ℝ F = 3)
    (hΩ : (Ω : Set F).IsLipschitzDomain E) (hb : IsBounded (Ω : Set F))
    (hα : (finrank ℝ F : ℝ) - 2 < α) (hR : 0 < R)
    (hball : ∀ x ∈ frontier (Ω : Set F), ∀ r, 0 < r → r ≤ R →
      ((μHE[finrank ℝ F - 1] : Measure F).restrict (frontier (Ω : Set F))) (closedBall x r) ≤
        C * ENNReal.ofReal (r ^ α)) (hU : IsBounded (U : Set F)) :
    ∃ M : ℝ≥0, ∀ (φ : Lp ℝ 2 ((μHE[finrank ℝ F - 1] : Measure F).restrict (frontier (Ω : Set F))))
      (u : W1p volume U 2), W1p.value u =ᵐ[volume.restrict U] singleLayerPotential
        ((μHE[finrank ℝ F - 1] : Measure F).restrict (frontier (Ω : Set F))) φ →
      ‖W1p.value u‖ ≤ M * ‖HMinusHalf.ofL2 (mu := volume) hΩ hb φ‖ := by
  have hK := hb.isCompact_frontier.isBounded
  have hσ : ((μHE[finrank ℝ F - 1] : Measure F).restrict (frontier (Ω : Set F)))
      (frontier (Ω : Set F))ᶜ = 0 := by
    rw [← boundaryMeasure_def, boundaryMeasure_compl_frontier]
  obtain ⟨M, hM⟩ := exists_w1p_frontierTrace_ae_eq_singleLayerPotential hF hΩ hb hU
  refine ⟨M, fun φ u hu ↦ ?_⟩
  set N := ‖HMinusHalf.ofL2 (mu := volume) hΩ hb φ‖
  -- It suffices to pair with simple functions, which are dense in `L²(U)`.
  have hpair : ∀ f : Lp ℝ 2 (volume.restrict (U : Set F)), ⟪W1p.value u, f⟫ ≤ M * N * ‖f‖ := by
    intro f
    refine (Lp.simpleFunc.denseRange (p := 2) ENNReal.ofNat_ne_top).induction_on
      (p := fun f ↦ ⟪W1p.value u, f⟫ ≤ M * N * ‖f‖) f
      (isClosed_le (by fun_prop) (by fun_prop)) fun f ↦ ?_
    set g := Lp.simpleFunc.toSimpleFunc f
    have hgf : g =ᵐ[volume.restrict (U : Set F)] f := Lp.simpleFunc.toSimpleFunc_eq_toFun f
    obtain ⟨B, hB⟩ := g.exists_forall_norm_le
    obtain ⟨w, hw, hwM⟩ := hM g (memLp_top_of_bound g.aestronglyMeasurable B (ae_of_all _ hB))
    have hwM' : ‖w‖ ≤ M * ‖(f : Lp ℝ 2 (volume.restrict (U : Set F)))‖ := by
      rw [eLpNorm_congr_ae hgf, ← Lp.eNorm_def] at hwM
      simpa using ENNReal.toReal_mono (by finiteness) hwM
    calc ⟪W1p.value u, (f : Lp ℝ 2 (volume.restrict (U : Set F)))⟫
        = ∫ x in U, singleLayerPotential ((μHE[finrank ℝ F - 1] : Measure F).restrict
            (frontier (Ω : Set F))) φ x * g x := by
          rw [L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [hu, hgf] with x h1 h2
          rw [h1, h2]
          simp [mul_comm]
      _ = HMinusHalf.ofL2 (mu := volume) hΩ hb φ (HHalf.ofW1p w) := by
          rw [setIntegral_singleLayerPotential_mul hF hK hσ hα hR hball hU (Lp.memLp φ)
            g.aestronglyMeasurable hB, HMinusHalf.ofL2_apply, HHalf.traceL_ofW1p]
          exact integral_congr_ae (hw.mono fun x hx ↦ by simp only [hx])
      _ ≤ N * ‖HHalf.ofW1p w‖ :=
          (le_abs_self _).trans ((HMinusHalf.ofL2 (mu := volume) hΩ hb φ).le_opNorm _)
      _ ≤ N * (M * ‖(f : Lp ℝ 2 (volume.restrict (U : Set F)))‖) := by
          gcongr
          exact (HHalf.norm_ofW1p_le w).trans hwM'
      _ = _ := by ring
  have h := hpair (W1p.value u)
  rw [real_inner_self_eq_norm_sq, sq] at h
  rcases (norm_nonneg (W1p.value u)).eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  · exact le_of_mul_le_mul_right h h0

/-- **The weak equation of the single-layer potential in the trace space**: for `v ∈ H¹₀(U)`,
`Ω ⊆ U`, `∫_U ⟪∇ S φ, ∇v⟫` is the value of the functional `φ` at the trace of `v` on `∂Ω`. -/
private theorem inner_gradient_eq_ofL2
    [IsFiniteMeasure ((μHE[finrank ℝ F - 1] : Measure F).restrict (frontier (Ω : Set F)))]
    (hΩ : (Ω : Set F).IsLipschitzDomain E) (hb : IsBounded (Ω : Set F)) (hΩU : Ω ≤ U)
    (φ : Lp ℝ 2 ((μHE[finrank ℝ F - 1] : Measure F).restrict (frontier (Ω : Set F))))
    {u : W1p volume U 2} (hu : W1p.gradient u =ᵐ[volume.restrict U] fun x ↦
      -∫ y, φ y • divergenceKernel volume (x - y)
        ∂(μHE[finrank ℝ F - 1] : Measure F).restrict (frontier (Ω : Set F)))
    {v : W1p volume U 2} (hv : v ∈ w1p0Submodule volume U 2) :
    ⟪W1p.gradient u, W1p.gradient v⟫ =
      HMinusHalf.ofL2 (mu := volume) hΩ hb φ (HHalf.ofW1p (W1p.restrictL hΩU v)) := by
  -- Both sides are continuous in `v`, so it suffices to take a test function.
  refine w1p0Submodule_subset_of_isClosed (s := {v | ⟪W1p.gradient u, W1p.gradient v⟫ =
    HMinusHalf.ofL2 (mu := volume) hΩ hb φ (HHalf.ofW1p (W1p.restrictL hΩU v))})
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun χ ↦ ?_) hv
  have hχ : ContDiff ℝ 1 (χ : F → ℝ) := χ.contDiff.of_le (by simp)
  rw [mem_ofPred_eq, HMinusHalf.ofL2_apply, HHalf.traceL_ofW1p]
  calc ⟪W1p.gradient u, W1p.gradient (W1p.ofTestFunctionₗ volume U 2 χ)⟫
      = ∫ x in U, ⟪W1p.gradient u x, ∇ (χ : F → ℝ) x⟫ := by
        rw [L2.inner_def, W1p.setIntegral_inner_gradient_ofTestFunctionₗ]
    _ = ∫ x in U, ⟪-∫ y, φ y • divergenceKernel volume (x - y)
          ∂(μHE[finrank ℝ F - 1] : Measure F).restrict (frontier (Ω : Set F)),
          ∇ (χ : F → ℝ) x⟫ := integral_congr_ae (hu.mono fun x hx ↦ by
          simp only [hx])
    _ = ∫ x, ⟪-∫ y, φ y • divergenceKernel volume (x - y)
          ∂(μHE[finrank ℝ F - 1] : Measure F).restrict (frontier (Ω : Set F)),
          ∇ (χ : F → ℝ) x⟫ :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          rw [inner_gradient_right, fderiv_of_notMem_tsupport (𝕜 := ℝ)
            fun h ↦ hx (χ.tsupport_subset h)]
          simp
    _ = _ := integral_inner_neg_integral_smul_divergenceKernel_sub_gradient
          ((Lp.memLp φ).integrable one_le_two) hχ χ.hasCompactSupport
    _ = _ := by
        refine integral_congr_ae ?_
        filter_upwards [W1p.frontierTraceOfIsLipschitzDomain_ae_eq_of_continuousOn (p := 2)
          ENNReal.ofNat_ne_top hΩ hb hχ.continuous.continuousOn
          (W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) hΩU χ)] with x hx
        rw [hx]

/-- **The energy estimate of the single-layer potential**: on a bounded open set `U`, the
`H¹` norm of `S φ` is at most a multiple of the norm of the functional `φ` on the trace space
`H^{1/2}(∂Ω)`. In a larger ball `B` that contains `Ω`, `-Δ S φ` is this functional applied to the
trace, so the interior energy estimate bounds the norm of `S φ` by its `L²(B)` norm and the norm of
the functional. -/
private theorem exists_w1p_norm_le_mul_norm_ofL2 (hF : finrank ℝ F = 2 ∨ finrank ℝ F = 3)
    (hΩ : (Ω : Set F).IsLipschitzDomain E) (hb : IsBounded (Ω : Set F))
    (hα : (finrank ℝ F : ℝ) - 2 < α) (hR : 0 < R)
    (hball : ∀ x ∈ frontier (Ω : Set F), ∀ r, 0 < r → r ≤ R →
      ((μHE[finrank ℝ F - 1] : Measure F).restrict (frontier (Ω : Set F))) (closedBall x r) ≤
        C * ENNReal.ofReal (r ^ α)) (hU : IsBounded (U : Set F)) :
    ∃ M : ℝ, ∀ φ : Lp ℝ 2 ((μHE[finrank ℝ F - 1] : Measure F).restrict (frontier (Ω : Set F))),
      ∃ u : W1p volume U 2,
        W1p.value u =ᵐ[volume.restrict U] singleLayerPotential
          ((μHE[finrank ℝ F - 1] : Measure F).restrict (frontier (Ω : Set F))) φ ∧
        W1p.gradient u =ᵐ[volume.restrict U] (fun x ↦ -∫ y, φ y • divergenceKernel volume (x - y)
          ∂(μHE[finrank ℝ F - 1] : Measure F).restrict (frontier (Ω : Set F))) ∧
        ‖u‖ ≤ M * ‖HMinusHalf.ofL2 (mu := volume) hΩ hb φ‖ := by
  have hK := hb.isCompact_frontier.isBounded
  have hσ : ((μHE[finrank ℝ F - 1] : Measure F).restrict (frontier (Ω : Set F)))
      (frontier (Ω : Set F))ᶜ = 0 := by
    rw [← boundaryMeasure_def, boundaryMeasure_compl_frontier]
  obtain ⟨ρ, hρ⟩ := (hU.closure.union hb).subset_ball 0
  set B : Opens F := ⟨ball 0 ρ, isOpen_ball⟩
  have hUB : U ≤ B := fun x hx ↦ hρ (Or.inl (subset_closure hx))
  have hΩB : Ω ≤ B := fun x hx ↦ hρ (Or.inr hx)
  have := isFiniteMeasure_of_growth hK hσ hR hball
  obtain ⟨M₀, hM₀⟩ := exists_w1p_value_gradient_ae_eq_singleLayerPotential (U := B) hF hK hσ hα hR
    hball isBounded_ball
  obtain ⟨c, hc⟩ := exists_norm_value_le_mul_norm_ofL2 (U := B) hF hΩ hb hα hR hball isBounded_ball
  obtain ⟨M, hM0, hM⟩ := W1p.exists_norm_restrictL_le_mul_norm_value_add (mu := volume) hUB
    hU.isCompact_closure (subset_union_left.trans hρ)
  refine ⟨M * (c + 1), fun φ ↦ ?_⟩
  obtain ⟨u, hu, hu', -⟩ := hM₀ φ (Lp.memLp φ)
  have hsub := SetLike.coe_subset_coe.2 hUB
  refine ⟨W1p.restrictL hUB u,
    (W1p.value_restrictL_ae hUB u).trans (ae_restrict_of_ae_restrict_of_subset hsub hu),
    (W1p.gradient_restrictL_ae hUB u).trans (ae_restrict_of_ae_restrict_of_subset hsub hu'),
    (hM u (N := ‖HMinusHalf.ofL2 (mu := volume) hΩ hb φ‖₊) fun v hv ↦ ?_).trans ?_⟩
  · rw [inner_gradient_eq_ofL2 hΩ hb hΩB φ hu' hv, coe_nnNorm]
    refine ((le_abs_self _).trans
      ((HMinusHalf.ofL2 (mu := volume) hΩ hb φ).le_opNorm _)).trans ?_
    gcongr
    exact (HHalf.norm_ofW1p_le _).trans (W1p.norm_restrictL_le hΩB v)
  · rw [mul_assoc, add_mul, one_mul, coe_nnNorm]
    gcongr
    exact hc φ u hu

end Lipschitz

/-- **The single-layer potential on a Lipschitz boundary has finite energy**, in the plane and in
space: for a bounded Lipschitz domain `Ω` and a density `φ ∈ L²(∂Ω)`, the potential `S φ` is the
value of an element `u` of `H¹(U)` on every bounded open set `U`, also when `U` meets `∂Ω`, so its
trace does not jump across `∂Ω`. The `H¹` norm of `u` is at most a multiple of the norm of `φ` in
`H^{-1/2}(∂Ω)`, the dual of the trace space `H^{1/2}(∂Ω)`, and `-Δ u = φ σ` holds weakly in `U`:
`∫_U ⟪∇u, ∇χ⟫ = ∫ φ χ dσ` for every `C¹` function `χ` with support in `U`, which says that
the conormal derivative jumps by `-φ`. -/
theorem exists_singleLayerPotential_mem_W1p {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω U : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0} (hE : finrank ℝ E = 1 ∨ finrank ℝ E = 2)
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) (hU : IsBounded (U : Set (WithLp 2 (ℝ × E)))) :
    ∃ C : ℝ, ∀ φ : Lp ℝ 2 ((μHE[finrank ℝ (WithLp 2 (ℝ × E)) - 1] :
        Measure (WithLp 2 (ℝ × E))).restrict (frontier (Ω : Set (WithLp 2 (ℝ × E))))),
      ∃ u : W1p volume U 2,
        W1p.value u =ᵐ[volume.restrict U]
          singleLayerPotential (boundaryMeasure (Ω : Set (WithLp 2 (ℝ × E)))) φ ∧
        ‖u‖ ≤ C * ‖HMinusHalf.ofL2 (mu := volume) hΩ.isLipschitzDomain hb φ‖ ∧
        ∀ χ : WithLp 2 (ℝ × E) → ℝ, ContDiff ℝ 1 χ →
          tsupport χ ⊆ (U : Set (WithLp 2 (ℝ × E))) →
          ∫ x in U, ⟪W1p.gradient u x, ∇ χ x⟫ =
            ∫ y, φ y * χ y ∂boundaryMeasure (Ω : Set (WithLp 2 (ℝ × E))) := by
  have hfin : finrank ℝ (WithLp 2 (ℝ × E)) = finrank ℝ E + 1 := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × E)).finrank_eq, finrank_prod, finrank_self, add_comm]
  have hF : finrank ℝ (WithLp 2 (ℝ × E)) = 2 ∨ finrank ℝ (WithLp 2 (ℝ × E)) = 3 := by omega
  have hα : (finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) - 2 < finrank ℝ E := by
    rw [hfin]
    push_cast
    linarith
  have hK := hb.isCompact_frontier
  obtain ⟨C, R, hR, hball⟩ := hΩ.exists_boundaryMeasure_closedBall_le hK
  have hσ := boundaryMeasure_compl_frontier (Ω : Set (WithLp 2 (ℝ × E)))
  rw [boundaryMeasure_def] at hball hσ ⊢
  obtain ⟨M, hM⟩ := exists_w1p_norm_le_mul_norm_ofL2 hF hΩ.isLipschitzDomain hb hα hR hball hU
  refine ⟨M, fun φ ↦ ?_⟩
  obtain ⟨u, hu, hu', huM⟩ := hM φ
  refine ⟨u, hu, huM, fun χ hχ hχU ↦ ?_⟩
  have hχc : HasCompactSupport χ :=
    hU.isCompact_closure.of_isClosed_subset (isClosed_tsupport χ) (hχU.trans subset_closure)
  have := isFiniteMeasure_of_growth hK.isBounded hσ hR hball
  rw [← integral_inner_neg_integral_smul_divergenceKernel_sub_gradient
    ((Lp.memLp φ).integrable one_le_two) hχ hχc]
  refine (integral_congr_ae (hu'.mono fun x hx ↦ congrArg (⟪·, ∇ χ x⟫) hx)).trans
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_)
  rw [gradient, fderiv_of_notMem_tsupport (𝕜 := ℝ) fun h ↦ hx (hχU h), map_zero, inner_zero_right]

end TauCeti
