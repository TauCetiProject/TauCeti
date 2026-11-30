/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.FundamentalSolution.CutoffPotential
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Basic
public import TauCeti.Analysis.PDE.FundamentalSolution.Planar.Basic
public import TauCeti.Topology.FilledIn
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import TauCeti.Analysis.Analytic.Uniqueness
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Distribution.LinearEquiv
import TauCeti.Analysis.Distribution.Support
import TauCeti.Analysis.Distribution.TestFunction.Convergence
import TauCeti.Analysis.InnerProductSpace.Harmonic.Analytic
import TauCeti.Analysis.InnerProductSpace.Harmonic.Deriv
import TauCeti.Analysis.InnerProductSpace.Harmonic.Real
import TauCeti.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Distribution
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Multipole
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Potential
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.DistributionalLaplacian
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.Multipole
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.Potential

/-!
# Lax–Malgrange harmonic orthogonality

Let `E` be a finite-dimensional real inner product space, `Ω ⊆ E` an open set, `K ⊆ Ω` a compact
set that is filled in `Ω` (`TauCeti.IsFilledIn K Ω`), `F` a real normed space, and `T : 𝓓'(Ω, F)` a
distribution with `dsupport T ⊆ K` that annihilates every test function agreeing near `K` with a
function harmonic on `Ω`.

For any locally integrable kernel `G : E → ℝ` that is harmonic on `{0}ᶜ` and admits exterior
multipole approximation by globally harmonic functions (and, for support confinement and harmonic
orthogonality, is symmetric and solves `-Δ (G ⋆ φ) = φ`), scalarizing `T` with continuous linear
functionals `ℓ : StrongDual ℝ F` reduces to `F = ℝ`:

* at every `x₀ ∉ Ω`, all iterated derivatives of `T.kernelPotentialOfSupport hG` vanish;
* outside a large ball, `T.kernelPotentialOfSupport hG` vanishes by exterior multipole
  approximation;
* unique continuation forces `T.kernelPotentialOfSupport hG` to vanish on `Kᶜ`, confining
  `dsupport (G ⋆ (χ T))` to `K`;
* testing `-Δ (G ⋆ (χ T)) = χ T` against a cutoff of any `h` harmonic near `K` shows that `T` also
  annihilates every test agreeing near `K` with `h`.

Combining this fundamental-solution argument in dimension `2` (via `TauCeti.planarNewtonianKernel`)
and dimensions `d ≥ 3` (via `TauCeti.newtonianKernel d`) with direct arguments in dimensions `0`
and `1` (`InnerProductSpace.exists_harmonicOnNhd_real_of_isFilledIn`) yields the dimension-free
Lax–Malgrange harmonic orthogonality theorem
`Distribution.apply_eq_zero_of_isFilledIn_of_harmonicOnNhd`.

## Main declarations

* `TauCeti.HasExteriorMultipoleApprox`, `TauCeti.hasExteriorMultipoleApprox_iff`,
  `TauCeti.hasExteriorMultipoleApprox_planarNewtonianKernel`,
  `TauCeti.hasExteriorMultipoleApprox_newtonianKernel`: exterior multipole approximation by
  globally harmonic functions, proved for the planar and Euclidean Newtonian kernels.
* `Distribution.kernelPotentialOfSupport_eq_zero_of_isFilledIn`,
  `Distribution.dsupport_convolutionOfSupport_subset_of_isFilledIn`,
  `Distribution.apply_eq_zero_of_isFilledIn_of_harmonicOnNhd_of_fundamentalSolution`: unique
  continuation, support confinement, and harmonic orthogonality for any real normed space `F`
  given a fundamental solution with exterior multipole approximation.
* `Distribution.apply_eq_zero_of_isFilledIn_of_harmonicOnNhd`: dimension-free Lax–Malgrange
  harmonic orthogonality for every finite-dimensional real inner product space `E` and every real
  normed space `F`.

## References

* P. D. Lax, *A stability theorem for solutions of abstract differential equations, and its
  application to the study of the local behavior of solutions of elliptic equations*, Comm. Pure
  Appl. Math. **9** (1956), 747–766.
* B. Malgrange, *Existence et approximation des solutions des équations aux dérivées partielles et
  des équations de convolution*, Ann. Inst. Fourier **6** (1955–1956), 271–355.
* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, 2nd ed., §4.4.
-/

public section

noncomputable section

open Bornology ContinuousLinearMap Filter Function InnerProductSpace Laplacian
open LineDeriv MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff Convolution Distributions Pointwise Topology

namespace TauCeti

/-- A scalar kernel `G : E → ℝ` admits exterior multipole approximation if there is `c ∈ (0, 1)`
such that for every pole `x ≠ 0`, `y ↦ G (x - y)` and all of its iterated derivatives are
uniformly approximated on `closedBall 0 (c * ‖x‖)` by globally harmonic functions. -/
def HasExteriorMultipoleApprox {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (G : E → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ x : E, x ≠ 0 →
    ∃ P : ℕ → E → ℝ, (∀ N z, HarmonicAt (P N) z) ∧
      ∀ k : ℕ, TendstoUniformlyOn (fun N ↦ iteratedFDeriv ℝ k (P N))
        (iteratedFDeriv ℝ k fun y ↦ G (x - y)) atTop (closedBall 0 (c * ‖x‖))

/-- Characterization of `HasExteriorMultipoleApprox` in terms of the radius fraction `c ∈ (0, 1)`
and globally harmonic uniform approximants on `closedBall 0 (c * ‖x‖)`. -/
theorem hasExteriorMultipoleApprox_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {G : E → ℝ} :
    HasExteriorMultipoleApprox G ↔
      ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ x : E, x ≠ 0 →
        ∃ P : ℕ → E → ℝ, (∀ N z, HarmonicAt (P N) z) ∧
          ∀ k : ℕ, TendstoUniformlyOn (fun N ↦ iteratedFDeriv ℝ k (P N))
            (iteratedFDeriv ℝ k fun y ↦ G (x - y)) atTop (closedBall 0 (c * ‖x‖)) :=
  Iff.rfl

/-- The planar Newtonian kernel admits exterior multipole approximation. -/
theorem hasExteriorMultipoleApprox_planarNewtonianKernel :
    HasExteriorMultipoleApprox planarNewtonianKernel :=
  hasExteriorMultipoleApprox_iff.2 ⟨1 / 2, by norm_num, by norm_num, fun x hx ↦
    ⟨(planarMultipoleSeries x).partialSum,
      fun N z ↦ harmonicAt_planarMultipoleSeries_partialSum x N z,
      fun k ↦ tendstoUniformlyOn_iteratedFDeriv_planarMultipoleSeries_partialSum
        (by linarith [norm_pos_iff.2 hx]) k⟩⟩

/-- Every Euclidean Newtonian kernel `newtonianKernel n` admits exterior multipole
approximation. -/
theorem hasExteriorMultipoleApprox_newtonianKernel (n : ℕ) :
    HasExteriorMultipoleApprox (newtonianKernel n) := by
  obtain ⟨c, hc0, hc1, h⟩ :=
    exists_harmonicAt_mem_polynomialsDegLE_tendstoUniformlyOn_iteratedFDeriv_newtonianKernel_sub n
  exact hasExteriorMultipoleApprox_iff.2
    ⟨c, hc0, hc1, fun x hx ↦ let ⟨P, hP, _, hlim⟩ := h x hx; ⟨P, hP, hlim⟩⟩

end TauCeti

namespace Distribution

section FilledIn

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Opens E}

/-- At any point `x₀ ∉ Ω`, if a scalar distribution `T` vanishes on tests agreeing near `K` with
functions harmonic on `Ω`, then `T.kernelPotentialOfSupport hG` vanishes on a neighbourhood of
`x₀`. -/
private theorem eventuallyEq_zero_kernelPotentialOfSupport_of_notMem
    {T : 𝓓'(Ω, ℝ)} {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω) (hTK : dsupport T ⊆ K)
    {G : E → ℝ} (hG : HarmonicOnNhd G {0}ᶜ)
    (hT : ∀ (H : E → ℝ) (ψ : 𝓓(Ω, ℝ)), HarmonicOnNhd H Ω → ((ψ : E → ℝ) =ᶠ[𝓝ˢ K] H) → T ψ = 0)
    {x₀ : E} (hx₀ : x₀ ∉ (Ω : Set E)) :
    T.kernelPotentialOfSupport hG =ᶠ[𝓝 x₀] 0 := by
  obtain ⟨χ, hχ1, -⟩ := TestFunction.exists_eventually_eq_one (n := ⊤) hK hKΩ
  have hχT : ∀ᶠ y in 𝓝ˢ (dsupport T), χ y = 1 := hχ1.filter_mono (nhdsSet_mono hTK)
  have hx₀χ : x₀ ∉ tsupport (χ : E → ℝ) := fun h ↦ hx₀ (χ.tsupport_subset h)
  have hx₀T : x₀ ∉ dsupport T := fun h ↦ hx₀ (hKΩ (hTK h))
  have hcT : IsCompact (dsupport T) := hK.of_isClosed_subset isClosed_dsupport hTK
  have han : AnalyticAt ℝ (T.kernelPotentialOfSupport hG) x₀ :=
    (harmonicOnNhd_kernelPotentialOfSupport hcT (hTK.trans hKΩ) hG x₀ hx₀T).analyticAt
  rw [han.eventuallyEq_zero_iff_forall_iteratedFDeriv_eq_zero]
  intro k
  ext m
  have hcx : ContDiffAt ℝ k (T.kernelPotentialOfSupport hG) x₀ :=
    ((contDiffOn_kernelPotentialOfSupport hcT (hTK.trans hKΩ) hG).contDiffAt
      (isClosed_dsupport.isOpen_compl.mem_nhds hx₀T)).of_le (by simp)
  rw [← hcx.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv le_rfl m]
  let H : E → ℝ := fun y ↦ iteratedFDerivAlong ℝ (List.ofFn m) G (x₀ - y)
  have hH : HarmonicOnNhd H {x₀}ᶜ := hG.iteratedFDerivAlong_sub_right (List.ofFn m) x₀
  let ψ : 𝓓(Ω, ℝ) :=
    ⟨fun y ↦ χ y * H y,
      (lsmul ℝ ℝ).flip.contDiff_of_tsupport_subset_right
        ((hH.mono (subset_compl_singleton_iff.2 hx₀)).contDiffOn_of_isOpen Ω.isOpen)
        χ.contDiff.contDiffOn Ω.isOpen χ.tsupport_subset,
      χ.hasCompactSupport.mul_right,
      (tsupport_smul_subset_left (χ : E → ℝ) H).trans χ.tsupport_subset⟩
  rw [iteratedFDerivAlong_kernelPotentialOfSupport_eq T hχT hG hx₀χ (List.ofFn m)
    (φ := ψ) (fun _ ↦ rfl), zero_apply]
  refine hT H ψ (hH.mono (subset_compl_singleton_iff.2 hx₀)) ?_
  filter_upwards [hχ1] with y hy
  change χ y * H y = H y
  simp [hy]

/-- Outside a sufficiently large ball, if `T` vanishes on tests agreeing near `K` with harmonic
functions on `Ω` and `G` admits exterior multipole approximation by globally harmonic functions,
then `T.kernelPotentialOfSupport hG` vanishes identically. -/
private theorem exists_radius_kernelPotentialOfSupport_eq_zero {T : 𝓓'(Ω, ℝ)} {K : Set E}
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) (hTK : dsupport T ⊆ K) {G : E → ℝ}
    (hG : HarmonicOnNhd G {0}ᶜ) (hmp : HasExteriorMultipoleApprox G)
    (hT : ∀ (H : E → ℝ) (ψ : 𝓓(Ω, ℝ)), HarmonicOnNhd H Ω → ((ψ : E → ℝ) =ᶠ[𝓝ˢ K] H) → T ψ = 0) :
    ∃ R > 0, ∀ x : E, R < ‖x‖ → T.kernelPotentialOfSupport hG x = 0 := by
  obtain ⟨χ, hχ1, -⟩ := TestFunction.exists_eventually_eq_one (n := ⊤) hK hKΩ
  have hχT : ∀ᶠ y in 𝓝ˢ (dsupport T), χ y = 1 := hχ1.filter_mono (nhdsSet_mono hTK)
  obtain ⟨R₀, hR₀⟩ := χ.hasCompactSupport.isBounded.subset_closedBall 0
  set R₁ : ℝ := max R₀ 1
  have hR₁_pos : 0 < R₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hχR₁ : tsupport (χ : E → ℝ) ⊆ closedBall 0 R₁ :=
    hR₀.trans (closedBall_subset_closedBall (le_max_left _ _))
  obtain ⟨c, hc0, hc1, hmp⟩ := hasExteriorMultipoleApprox_iff.1 hmp
  refine ⟨(R₁ + 1) / c, div_pos (by linarith) hc0, fun x hx ↦ ?_⟩
  have hcx : R₁ + 1 < c * ‖x‖ := by rw [mul_comm]; exact (div_lt_iff₀ hc0).1 hx
  have hnorm_pos : 0 < ‖x‖ := lt_trans (div_pos (by linarith) hc0) hx
  have hx0 : x ≠ 0 := norm_pos_iff.1 hnorm_pos
  have hx_gt : R₁ < ‖x‖ := by linarith [mul_lt_of_lt_one_left hnorm_pos hc1]
  have hxχ : x ∉ tsupport (χ : E → ℝ) :=
    fun h ↦ hx_gt.not_ge (mem_closedBall_zero_iff.1 (hχR₁ h))
  have hχx : tsupport (χ : E → ℝ) ⊆ {x}ᶜ := subset_compl_singleton_iff.2 hxχ
  obtain ⟨P, hPharm, hPlim⟩ := hmp x hx0
  have hPsmooth (N : ℕ) : ContDiffOn ℝ ∞ (P N) {x}ᶜ :=
    HarmonicOnNhd.contDiffOn_of_isOpen (fun z _ ↦ hPharm N z) isOpen_compl_singleton
  let mkTest (g : E → ℝ) (hg : ContDiffOn ℝ ∞ g {x}ᶜ) : 𝓓(Ω, ℝ) :=
    ⟨fun y ↦ χ y * g y,
      (lsmul ℝ ℝ).flip.contDiff_of_tsupport_subset_right hg χ.contDiff.contDiffOn
        isOpen_compl_singleton hχx,
      χ.hasCompactSupport.mul_right,
      (tsupport_smul_subset_left (χ : E → ℝ) g).trans χ.tsupport_subset⟩
  let Pφ (N : ℕ) : 𝓓(Ω, ℝ) := mkTest (P N) (hPsmooth N)
  let Gφ : 𝓓(Ω, ℝ) := mkTest (fun y ↦ G (x - y)) (hG.contDiffOn_sub_right x)
  have htend : Tendsto Pφ atTop (𝓝 Gφ) := by
    refine TestFunction.tendsto_of_tendstoUniformly_iteratedFDeriv χ.hasCompactSupport
      χ.tsupport_subset (fun N ↦ (tsupport_smul_subset_left (χ : E → ℝ) (P N)).trans Subset.rfl)
      fun k _ ↦ ?_
    have hχb (j : ℕ) : ∃ M : ℝ, 0 ≤ M ∧
        (j ∈ Finset.range (k + 1) → ∀ y, ‖iteratedFDeriv ℝ j (χ : E → ℝ) y‖ ≤ M) := by
      by_cases hj : j ∈ Finset.range (k + 1)
      · obtain ⟨M, hM⟩ := (χ.hasCompactSupport.iteratedFDeriv j).exists_bound_of_continuous
          (χ.contDiff.continuous_iteratedFDeriv (by simp))
        exact ⟨max M 0, le_max_right _ _, fun _ y ↦ (hM y).trans (le_max_left _ _)⟩
      · exact ⟨0, le_rfl, fun h ↦ absurd h hj⟩
    choose M hM0 hM using hχb
    set C : ℝ := ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * M j + 1
    have hC : 0 < C := add_pos_of_nonneg_of_pos
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (hM0 j)) zero_lt_one
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have hev : ∀ᶠ N in atTop, ∀ j ∈ Finset.range (k + 1), ∀ y ∈ tsupport (χ : E → ℝ),
        ‖iteratedFDeriv ℝ (k - j) (P N) y -
          iteratedFDeriv ℝ (k - j) (fun z ↦ G (x - z)) y‖ < ε / C := by
      rw [Filter.eventually_all_finset]
      intro j _
      simpa [dist_eq_norm, norm_sub_rev] using
        Metric.tendstoUniformlyOn_iff.1
          ((hPlim (k - j)).mono (hχR₁.trans (closedBall_subset_closedBall (by linarith))))
          (ε / C) (div_pos hε hC)
    filter_upwards [hev] with N hN y
    rw [dist_eq_norm, norm_sub_rev,
      ← iteratedFDeriv_sub_apply ((Pφ N).contDiff.contDiffAt.of_le (by simp))
        (Gφ.contDiff.contDiffAt.of_le (by simp))]
    by_cases hy : y ∈ tsupport (χ : E → ℝ)
    · have hsub : ((Pφ N : E → ℝ) - (Gφ : E → ℝ)) =
          fun z ↦ χ z • (P N - fun w ↦ G (x - w)) z := by
        ext z
        change χ z * P N z - χ z * G (x - z) = χ z * (P N z - G (x - z))
        rw [mul_sub]
      have hle := TauCeti.norm_iteratedFDeriv_smul_le_of_isOpen isOpen_compl_singleton
        χ.contDiff.contDiffOn ((hPsmooth N).sub (hG.contDiffOn_sub_right x)) (hχx hy)
        (k := k) (by exact_mod_cast le_top)
      rw [hsub]
      refine (hle.trans ?_).trans_lt
        ((mul_lt_mul_of_pos_right (lt_add_one _) (div_pos hε hC)).trans_eq
          (mul_div_cancel₀ ε hC.ne'))
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      rw [← Pi.sub_def, iteratedFDeriv_sub_apply
          (((hPsmooth N).contDiffAt (isOpen_compl_singleton.mem_nhds (hχx hy))).of_le (by simp))
          (((hG.contDiffOn_sub_right x).contDiffAt
            (isOpen_compl_singleton.mem_nhds (hχx hy))).of_le (by simp)),
        mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hM j hj y) (hN j hj y hy).le (norm_nonneg _) (hM0 j))
        (Nat.cast_nonneg _)
    · have h0 : ((Pφ N : E → ℝ) - (Gφ : E → ℝ)) =ᶠ[𝓝 y] 0 := by
        filter_upwards [(isClosed_tsupport (χ : E → ℝ)).isOpen_compl.mem_nhds hy] with z hz
        change χ z * P N z - χ z * G (x - z) = 0
        simp [image_eq_zero_of_notMem_tsupport hz]
      simp [(h0.iteratedFDeriv ℝ k).eq_of_nhds, hε]
  have hzero (N : ℕ) : T (Pφ N) = 0 := by
    refine hT (P N) (Pφ N) (fun z _ ↦ hPharm N z) ?_
    filter_upwards [hχ1] with y hy
    change χ y * P N y = P N y
    simp [hy]
  rw [kernelPotentialOfSupport_eq_kernelPotentialPairing T hχT hG hxχ,
    kernelPotentialPairing_eq T hG hxχ (φ := Gφ) fun _ ↦ rfl]
  exact tendsto_nhds_unique (((T.continuous.tendsto _).comp htend).congr hzero) tendsto_const_nhds

private theorem kernelPotentialOfSupport_eq_zero_of_isFilledIn_real {T : 𝓓'(Ω, ℝ)} {K : Set E}
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) (hfill : IsFilledIn K Ω) (hTK : dsupport T ⊆ K)
    {G : E → ℝ} (hG : HarmonicOnNhd G {0}ᶜ) (hmp : HasExteriorMultipoleApprox G)
    (hT : ∀ (H : E → ℝ) (ψ : 𝓓(Ω, ℝ)), HarmonicOnNhd H Ω → ((ψ : E → ℝ) =ᶠ[𝓝ˢ K] H) → T ψ = 0)
    {x : E} (hx : x ∈ Kᶜ) :
    T.kernelPotentialOfSupport hG x = 0 := by
  have hcT : IsCompact (dsupport T) := hK.of_isClosed_subset isClosed_dsupport hTK
  have han : AnalyticOnNhd ℝ (T.kernelPotentialOfSupport hG) (connectedComponentIn Kᶜ x) :=
    ((harmonicOnNhd_kernelPotentialOfSupport hcT (hTK.trans hKΩ) hG).analyticOnNhd).mono
      ((connectedComponentIn_subset Kᶜ x).trans (compl_subset_compl.2 hTK))
  by_cases hxH : x ∈ filledHull K
  · -- A bounded component of `Kᶜ` cannot stay inside `Ω` since `K` is filled in `Ω`.
    obtain ⟨x₀, hx₀Ω, hx₀C⟩ := hfill.compl_inter_connectedComponentIn_nonempty hKΩ ⟨hxH, hx⟩
    exact han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_connectedComponentIn
      hx₀C (eventuallyEq_zero_kernelPotentialOfSupport_of_notMem hK hKΩ hTK hG hT hx₀Ω)
      (mem_connectedComponentIn hx)
  · -- An unbounded component of `Kᶜ` escapes every closed ball, reaching the multipole region.
    obtain ⟨R, _, hRzero⟩ := exists_radius_kernelPotentialOfSupport_eq_zero hK hKΩ hTK hG hmp hT
    obtain ⟨x₀, hx₀C, hx₀R⟩ := not_subset.1 fun hsub ↦
      mt mem_filledHull_iff.2 hxH (isBounded_closedBall.subset hsub)
    have hev : T.kernelPotentialOfSupport hG =ᶠ[𝓝 x₀] 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
        (not_le.1 (mt mem_closedBall_zero_iff.2 hx₀R))] with z hz using hRzero z hz
    exact han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_connectedComponentIn
      hx₀C hev (mem_connectedComponentIn hx)

private theorem dsupport_mapCLM_subset_and_vanishes
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Opens E}
    {T : 𝓓'(Ω, F)} {K : Set E} (hTK : dsupport T ⊆ K)
    (hT : ∀ (H : E → ℝ) (ψ : 𝓓(Ω, ℝ)), HarmonicOnNhd H Ω → ((ψ : E → ℝ) =ᶠ[𝓝ˢ K] H) →
      T ψ = 0)
    (ℓ : F →L[ℝ] ℝ) :
    dsupport (mapCLM ℓ T) ⊆ K ∧
      ∀ (H : E → ℝ) (ψ : 𝓓(Ω, ℝ)), HarmonicOnNhd H Ω → ((ψ : E → ℝ) =ᶠ[𝓝ˢ K] H) →
        mapCLM ℓ T ψ = 0 :=
  ⟨(dsupport_comp_subset T (map_zero ℓ)).trans hTK,
    fun H ψ hH hψ ↦ by simp [hT H ψ hH hψ]⟩

/-- **Unique continuation for off-support kernel potentials on filled compact sets.** For any real
normed space `F`, if `T : 𝓓'(Ω, F)` has `dsupport T ⊆ K` for a compact set `K ⊆ Ω` filled in `Ω`,
`T` vanishes on every test agreeing near `K` with a function harmonic on `Ω`, and `G` is a kernel
harmonic on `{0}ᶜ` with exterior multipole approximation by globally harmonic functions, then
`T.kernelPotentialOfSupport hG` vanishes throughout `Kᶜ`. -/
theorem kernelPotentialOfSupport_eq_zero_of_isFilledIn {T : 𝓓'(Ω, F)} {K : Set E}
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) (hfill : IsFilledIn K Ω) (hTK : dsupport T ⊆ K)
    {G : E → ℝ} (hG : HarmonicOnNhd G {0}ᶜ) (hmp : HasExteriorMultipoleApprox G)
    (hT : ∀ (H : E → ℝ) (ψ : 𝓓(Ω, ℝ)), HarmonicOnNhd H Ω → ((ψ : E → ℝ) =ᶠ[𝓝ˢ K] H) → T ψ = 0)
    {x : E} (hx : x ∈ Kᶜ) :
    T.kernelPotentialOfSupport hG x = 0 := by
  refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun ℓ ↦ ?_
  obtain ⟨hTKℓ, hTℓ⟩ := dsupport_mapCLM_subset_and_vanishes hTK hT ℓ
  rw [← kernelPotentialOfSupport_mapCLM ℓ (hK.of_isClosed_subset isClosed_dsupport hTK)
    (hTK.trans hKΩ) hG fun hx' ↦ hx (hTK hx')]
  exact kernelPotentialOfSupport_eq_zero_of_isFilledIn_real hK hKΩ hfill hTKℓ hG hmp hTℓ hx

/-- **Support confinement of the distributional kernel potential.** Under the hypotheses of
`kernelPotentialOfSupport_eq_zero_of_isFilledIn`, for any real normed space `F`,
`dsupport (T.convolutionOfSupport hG_loc) ⊆ K`. -/
theorem dsupport_convolutionOfSupport_subset_of_isFilledIn [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsLocallyFiniteMeasure μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
    {T : 𝓓'(Ω, F)} {K : Set E}
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) (hfill : IsFilledIn K Ω) (hTK : dsupport T ⊆ K)
    {G : E → ℝ} (hG_loc : LocallyIntegrable G μ) (hG : HarmonicOnNhd G {0}ᶜ)
    (hG_symm : ∀ x y, G (x - y) = G (y - x)) (hmp : HasExteriorMultipoleApprox G)
    (hT : ∀ (H : E → ℝ) (ψ : 𝓓(Ω, ℝ)), HarmonicOnNhd H Ω → ((ψ : E → ℝ) =ᶠ[𝓝ˢ K] H) → T ψ = 0) :
    dsupport (T.convolutionOfSupport (Ω' := ⊤) hG_loc) ⊆ K := by
  rw [← disjoint_compl_left_iff_subset]
  refine IsVanishingOn.disjoint_dsupport (fun φ hφ ↦ ?_) hK.isClosed.isOpen_compl
  refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun ℓ ↦ ?_
  obtain ⟨hsuppℓ, hTℓ⟩ := dsupport_mapCLM_subset_and_vanishes hTK hT ℓ
  have hcT : IsCompact (dsupport T) := hK.of_isClosed_subset isClosed_dsupport hTK
  have hcℓ : IsCompact (dsupport (mapCLM ℓ T)) := hK.of_isClosed_subset isClosed_dsupport hsuppℓ
  rw [← mapCLM_apply, mapCLM_convolutionOfSupport ℓ hcT (hTK.trans hKΩ) hG_loc,
    convolutionOfSupport_apply_eq_integral_smul_kernelPotentialOfSupport hcℓ (hsuppℓ.trans hKΩ)
      hG_loc hG hG_symm (Set.disjoint_left.2 fun _ hz hzT ↦ hφ hz (hsuppℓ hzT))]
  refine integral_eq_zero_of_ae (ae_of_all _ fun x ↦ ?_)
  by_cases hx : x ∈ tsupport (φ : E → ℝ)
  · simp [kernelPotentialOfSupport_eq_zero_of_isFilledIn_real hK hKΩ hfill hsuppℓ hG hmp hTℓ
      (hφ hx)]
  · simp [image_eq_zero_of_notMem_tsupport hx]

/-- **Lax–Malgrange harmonic orthogonality from a fundamental solution.** For any real normed space
`F`, if `E` admits a symmetric locally integrable fundamental solution `G` of `-Δ` that is harmonic
away from `0` and has exterior multipole approximation by globally harmonic functions, then any
distribution `T : 𝓓'(Ω, F)` supported in a filled-in compact set `K ⊆ Ω` that annihilates tests
agreeing near `K` with global harmonic functions on `Ω` also annihilates every test agreeing near
`K` with a function harmonic near `K`. -/
theorem apply_eq_zero_of_isFilledIn_of_harmonicOnNhd_of_fundamentalSolution [MeasurableSpace E]
    [BorelSpace E] {μ : Measure E} [IsLocallyFiniteMeasure μ] [μ.IsAddLeftInvariant]
    [μ.IsNegInvariant] {T : 𝓓'(Ω, F)} {K : Set E}
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) (hfill : IsFilledIn K Ω) (hTK : dsupport T ⊆ K)
    {G : E → ℝ} (hG_loc : LocallyIntegrable G μ) (hG : HarmonicOnNhd G {0}ᶜ)
    (hG_symm : ∀ x y, G (x - y) = G (y - x))
    (hG_lap : ∀ φ : 𝓓((⊤ : Opens E), ℝ), Δ (G ⋆[lsmul ℝ ℝ, μ] (φ : E → ℝ)) = -(φ : E → ℝ))
    (hmp : HasExteriorMultipoleApprox G)
    (hT : ∀ (H : E → ℝ) (ψ : 𝓓(Ω, ℝ)), HarmonicOnNhd H Ω → ((ψ : E → ℝ) =ᶠ[𝓝ˢ K] H) → T ψ = 0)
    {h : E → ℝ} (hh : HarmonicOnNhd h K) {ψ : 𝓓(Ω, ℝ)} (hψ : (ψ : E → ℝ) =ᶠ[𝓝ˢ K] h) :
    T ψ = 0 := by
  have hcT : IsCompact (dsupport T) := hK.of_isClosed_subset isClosed_dsupport hTK
  let W := T.convolutionOfSupport (Ω' := ⊤) hG_loc
  have hWK : dsupport W ⊆ K :=
    dsupport_convolutionOfSupport_subset_of_isFilledIn hK hKΩ hfill hTK hG_loc hG hG_symm hmp hT
  -- Cut `h` off inside `Ω ∩ {y | HarmonicAt h y}`.
  let U : Set E := {y | HarmonicAt h y}
  have hUo : IsOpen U := isOpen_setOfPred_harmonicAt (f := h)
  have hU_cd : ContDiffOn ℝ ∞ h U := HarmonicOnNhd.contDiffOn_of_isOpen (fun _ hy ↦ hy) hUo
  obtain ⟨g, hg, hgc, hgsupp, -, hgh⟩ :=
    (hU_cd.mono inter_subset_right).exists_contDiff_eventuallyEq_on_isCompact hK
      (Ω.isOpen.inter hUo) (subset_inter hKΩ hh)
  let θ : 𝓓(Ω, ℝ) := ⟨g, hg, hgc, hgsupp.trans inter_subset_left⟩
  let θ' : 𝓓((⊤ : Opens E), ℝ) := TestFunction.monoCLM ℝ θ
  have hθh : (θ : E → ℝ) =ᶠ[𝓝ˢ K] h := eventually_nhdsSet_iff_forall.2 hgh
  -- Near `K ⊇ dsupport W`, `Δθ = Δh = 0`, so `W (Δθ) = 0`.
  have hΔ0 : ((laplacianCLM ℝ E _ θ' : 𝓓((⊤ : Opens E), ℝ)) : E → ℝ) =ᶠ[𝓝ˢ (dsupport W)]
      (0 : 𝓓((⊤ : Opens E), ℝ)) := by
    refine Filter.EventuallyEq.filter_mono ?_ (nhdsSet_mono hWK)
    obtain ⟨V, hVo, hKV, hθV⟩ := mem_nhdsSet_iff_exists.1 hθh
    filter_upwards [(hVo.inter hUo).mem_nhdsSet.2 (subset_inter hKV hh)] with y ⟨hyV, hyU⟩
    have hev_y : (θ' : E → ℝ) =ᶠ[𝓝 y] h := by
      rw [show (θ' : E → ℝ) = θ from TestFunction.coe_monoCLM_of_le le_rfl (le_top : Ω ≤ ⊤) θ]
      exact Filter.eventuallyEq_iff_exists_mem.2 ⟨V, hVo.mem_nhds hyV, hθV⟩
    rw [TestFunction.laplacianCLM_apply, ((harmonicAt_congr_nhds hev_y.symm).1 hyU).2.self_of_nhds,
      FunLike.coe_zero, Pi.zero_apply]
  have hW0 : laplacianCLM ℝ E _ W θ' = 0 := by
    rw [Distribution.laplacianCLM_apply_apply,
      Distribution.map_eq_map_of_eventuallyEq W hΔ0, map_zero]
  have hθ0 : T θ = 0 := by
    have hpois :=
      laplacianCLM_convolutionOfSupport_apply_monoCLM hG_loc hG_lap hcT (hTK.trans hKΩ) θ
    rw [show TestFunction.monoCLM ℝ θ = θ' from rfl, hW0] at hpois
    exact neg_eq_zero.1 hpois.symm
  have hψ_eq : (ψ : E → ℝ) =ᶠ[𝓝ˢ (dsupport T)] θ :=
    (hψ.trans hθh.symm).filter_mono (nhdsSet_mono hTK)
  rw [Distribution.map_eq_map_of_eventuallyEq T hψ_eq, hθ0]

end FilledIn

section DimensionFree

/-- Transport scalar Lax–Malgrange orthogonality along a linear isometry equivalence. -/
private theorem apply_eq_zero_of_isFilledIn_of_harmonicOnNhd_of_linearIsometryEquiv
    {E E' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
    (e : E ≃ₗᵢ[ℝ] E') {Ω : Opens E} {T : 𝓓'(Ω, ℝ)} {K : Set E}
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) (hfill : IsFilledIn K Ω) (hTK : dsupport T ⊆ K)
    (hT : ∀ (H : E → ℝ) (ψ : 𝓓(Ω, ℝ)), HarmonicOnNhd H Ω → ((ψ : E → ℝ) =ᶠ[𝓝ˢ K] H) → T ψ = 0)
    {h : E → ℝ} (hh : HarmonicOnNhd h K) {ψ : 𝓓(Ω, ℝ)} (hψ : (ψ : E → ℝ) =ᶠ[𝓝ˢ K] h)
    (hE' : ∀ {Ω' : Opens E'} {T' : 𝓓'(Ω', ℝ)} {K' : Set E'},
      IsCompact K' → K' ⊆ Ω' → IsFilledIn K' Ω' → dsupport T' ⊆ K' →
      (∀ (H' : E' → ℝ) (ψ' : 𝓓(Ω', ℝ)),
        HarmonicOnNhd H' Ω' → ((ψ' : E' → ℝ) =ᶠ[𝓝ˢ K'] H') → T' ψ' = 0) →
      ∀ {h' : E' → ℝ}, HarmonicOnNhd h' K' → ∀ {ψ' : 𝓓(Ω', ℝ)},
        ((ψ' : E' → ℝ) =ᶠ[𝓝ˢ K'] h') → T' ψ' = 0) :
    T ψ = 0 := by
  let Ω' : Opens E' := ⟨e '' (Ω : Set E), e.toHomeomorph.isOpenMap _ Ω.isOpen⟩
  let K' : Set E' := e '' K
  let e_cle : E' ≃L[ℝ] E := e.symm.toContinuousLinearEquiv
  have hmaps : MapsTo e_cle Ω' Ω := by rintro _ ⟨x, hx, rfl⟩; simpa [e_cle] using hx
  have hmaps_symm : MapsTo e_cle.symm Ω Ω' := fun x hx ↦ ⟨x, hx, rfl⟩
  let T' : 𝓓'(Ω', ℝ) := transportCLM e_cle hmaps T
  have hT'K' : dsupport T' ⊆ K' :=
    (dsupport_transportCLM_subset e_cle hmaps T).trans fun y hy ↦
      ⟨e.symm y, hTK hy, e.apply_symm_apply y⟩
  have hT' : ∀ (H' : E' → ℝ) (ψ' : 𝓓(Ω', ℝ)),
      HarmonicOnNhd H' Ω' → ((ψ' : E' → ℝ) =ᶠ[𝓝ˢ K'] H') → T' ψ' = 0 := by
    intro H' ψ' hH' hψ'
    rw [transportCLM_apply]
    refine hT (H' ∘ e) (e_cle.transportTestFunction ℝ hmaps ψ')
      (fun x hx ↦ (harmonicAt_comp_linearIsometryEquiv_right_iff e).2 (hH' (e x) ⟨x, hx, rfl⟩)) ?_
    have hcoe : ((e_cle.transportTestFunction ℝ hmaps ψ' : 𝓓(Ω, ℝ)) : E → ℝ) = ψ' ∘ e :=
      funext fun _ ↦ by simp [e_cle]
    rw [hcoe]
    exact hψ'.comp_tendsto (e.continuous.tendsto_nhdsSet (mapsTo_image e K))
  have hh' : HarmonicOnNhd (h ∘ e.symm) K' := by
    rintro _ ⟨x, hx, rfl⟩
    simpa using (harmonicAt_comp_linearIsometryEquiv_right_iff e.symm).2 (by simpa using hh x hx)
  let ψ' : 𝓓(Ω', ℝ) := e_cle.symm.transportTestFunction ℝ hmaps_symm ψ
  have hψ' : (ψ' : E' → ℝ) =ᶠ[𝓝ˢ K'] (h ∘ e.symm) := by
    have hcoe : (ψ' : E' → ℝ) = ψ ∘ e.symm := funext fun _ ↦ by simp [ψ', e_cle]
    rw [hcoe]
    exact hψ.comp_tendsto
      (e.symm.continuous.tendsto_nhdsSet (by rintro _ ⟨x, hx, rfl⟩; simpa using hx))
  have hfill' : IsFilledIn K' Ω' := by
    convert e.toHomeomorph.isFilledIn_image.2 hfill
    · simp
    · exact Set.image_congr fun _ _ ↦ by simp
  have hzero : T' ψ' = 0 := hE' (hK.image e.continuous) (image_mono hKΩ)
    hfill' hT'K' hT' hh' hψ'
  rwa [transportCLM_apply, e_cle.transportTestFunction_transportTestFunction_symm] at hzero

/-- Scalar Lax–Malgrange harmonic orthogonality in every finite dimension. -/
private theorem apply_eq_zero_of_isFilledIn_of_harmonicOnNhd_real
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω : Opens E} {T : 𝓓'(Ω, ℝ)} {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hfill : IsFilledIn K Ω) (hTK : dsupport T ⊆ K)
    (hT : ∀ (H : E → ℝ) (ψ : 𝓓(Ω, ℝ)), HarmonicOnNhd H Ω → ((ψ : E → ℝ) =ᶠ[𝓝ˢ K] H) → T ψ = 0)
    {h : E → ℝ} (hh : HarmonicOnNhd h K) {ψ : 𝓓(Ω, ℝ)} (hψ : (ψ : E → ℝ) =ᶠ[𝓝ˢ K] h) :
    T ψ = 0 := by
  match hd : Module.finrank ℝ E with
  | 0 =>
    have : Subsingleton E := Module.finrank_zero_iff.1 hd
    rcases K.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · rw [Distribution.eq_zero_of_dsupport_subset_empty hTK, zero_apply]
    · have hKu : K = univ := Subsingleton.eq_univ_of_nonempty ⟨x₀, hx₀⟩
      have hΩu : (Ω : Set E) = univ := univ_subset_iff.1 (hKu ▸ hKΩ)
      exact hT h ψ (by rwa [hΩu, ← hKu]) hψ
  | 1 =>
    obtain ⟨e₀⟩ := TauCeti.nonempty_linearIsometryEquiv_of_finrank_eq_one (𝕜 := ℝ) hd
    exact apply_eq_zero_of_isFilledIn_of_harmonicOnNhd_of_linearIsometryEquiv e₀.symm hK hKΩ hfill
      hTK
      hT hh hψ fun {Ω' T' K'} _ hK'Ω' hfill' _ hT' {h'} hh' {ψ'} hψ' ↦ by
        obtain ⟨H', hH', hH'eq⟩ :=
          exists_harmonicOnNhd_real_of_isFilledIn Ω'.isOpen hK'Ω' hfill' hh'
        exact hT' H' ψ' hH' (hψ'.trans hH'eq.symm)
  | 2 =>
    let e : E ≃ₗᵢ[ℝ] ℂ :=
      ((stdOrthonormalBasis ℝ E).reindex (finCongr hd)).repr.trans
        Complex.orthonormalBasisOneI.repr.symm
    exact apply_eq_zero_of_isFilledIn_of_harmonicOnNhd_of_linearIsometryEquiv e hK hKΩ hfill hTK
      hT hh hψ fun {Ω' T' K'} hK' hK'Ω' hfill' hT'K' hT' {h'} hh' {ψ'} hψ' ↦
        apply_eq_zero_of_isFilledIn_of_harmonicOnNhd_of_fundamentalSolution hK' hK'Ω' hfill'
          hT'K' locallyIntegrable_planarNewtonianKernel harmonicOnNhd_planarNewtonianKernel
          planarNewtonianKernel_sub_comm
          (fun φ ↦ laplacian_planarNewtonianKernel_convolution (φ.contDiff.of_le (by simp))
            φ.hasCompactSupport)
          hasExteriorMultipoleApprox_planarNewtonianKernel hT' hh' hψ'
  | d + 3 =>
    let e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 3)) :=
      ((stdOrthonormalBasis ℝ E).reindex (finCongr hd)).repr
    exact apply_eq_zero_of_isFilledIn_of_harmonicOnNhd_of_linearIsometryEquiv e hK hKΩ hfill hTK
      hT hh hψ fun {Ω' T' K'} hK' hK'Ω' hfill' hT'K' hT' {h'} hh' {ψ'} hψ' ↦
        apply_eq_zero_of_isFilledIn_of_harmonicOnNhd_of_fundamentalSolution hK' hK'Ω' hfill'
          hT'K' (locallyIntegrable_newtonianKernel (d + 3))
          (harmonicOnNhd_newtonianKernel (d + 3)) (newtonianKernel_sub_comm (d + 3))
          (fun φ ↦ laplacian_newtonianKernel_convolution (by omega) (by omega)
            (φ.contDiff.of_le (by simp)) φ.hasCompactSupport)
          (hasExteriorMultipoleApprox_newtonianKernel (d + 3)) hT' hh' hψ'

/-- **Lax–Malgrange harmonic orthogonality.** Let `E` be any finite-dimensional real inner product
space, `F` any real normed space, and `T : 𝓓'(Ω, F)` a distribution supported in a compact set
`K ⊆ Ω` that is filled in `Ω`. If `T` vanishes on every test function agreeing near `K` with a
function harmonic on `Ω`, then `T` also vanishes on every test function agreeing near `K` with a
function harmonic near `K`. -/
theorem apply_eq_zero_of_isFilledIn_of_harmonicOnNhd
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Opens E} {T : 𝓓'(Ω, F)} {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hfill : IsFilledIn K Ω) (hTK : dsupport T ⊆ K)
    (hT : ∀ (H : E → ℝ) (ψ : 𝓓(Ω, ℝ)), HarmonicOnNhd H Ω → ((ψ : E → ℝ) =ᶠ[𝓝ˢ K] H) → T ψ = 0)
    {h : E → ℝ} (hh : HarmonicOnNhd h K) {ψ : 𝓓(Ω, ℝ)} (hψ : (ψ : E → ℝ) =ᶠ[𝓝ˢ K] h) :
    T ψ = 0 := by
  refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun ℓ ↦ ?_
  obtain ⟨hTKℓ, hTℓ⟩ := dsupport_mapCLM_subset_and_vanishes hTK hT ℓ
  rw [← mapCLM_apply]
  exact apply_eq_zero_of_isFilledIn_of_harmonicOnNhd_real hK hKΩ hfill hTKℓ hTℓ hh hψ

end DimensionFree

end Distribution
