/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.ModularForms.CongruenceSubgroups.FriedrichsLaplacian
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.SpectrumParts
import TauCeti.Analysis.Complex.ModularForms.CongruenceSubgroups.CompactSupport
import TauCeti.Analysis.Complex.ModularForms.CongruenceSubgroups.CuspCutoff
import TauCeti.Analysis.Complex.UpperHalfPlane.Laplacian.ZeroEnergy
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Group.FundamentalDomain.InvariantLIntegral

/-!
# The kernel of the hyperbolic Laplacian of `Γ \ ℍ`

Let `Δ = Subgroup.friedrichsLaplacian Γ` be the self-adjoint hyperbolic Laplacian on
`L²(Γ \ ℍ, μ_Γ)`, for a subgroup `Γ ≤ SL(2, ℤ)`.

* If `Δ u = 0`, then `u` is almost everywhere equal to a constant, whatever `Γ` is. By construction
  `u` is a limit in `L²` of periodized test functions whose Dirichlet energies tend to
  `⟪Δ u, u⟫ = 0`. A compact subset of `ℍ` meets boundedly many translates of a fundamental domain,
  so the lifts to `ℍ` converge in `L²` with energies tending to zero on every compact set, and the
  limit is constant.
* If `Γ` has finite index, so that `Γ \ ℍ` has finite area, then every constant lies in the domain
  of `Δ` and is annihilated by it. The cutoffs `χ_n = TauCeti.ModularGroup.cuspCutoff n` descend to
  smooth functions with compact support on `Γ \ ℍ`; they tend to `1` in `L²`, and `Δ χ_n` tends to
  `0` in `L²` because `|Δ χ_n| ≤ C / (n + 1)`. Since `Δ` is closed, `1` is in its domain and
  `Δ 1 = 0`. In particular the Friedrichs extension imposes no condition in the cusps that would
  exclude the constants.

So for `Γ` of finite index the kernel of `Δ` is the line of the constants, and `0` is an eigenvalue.

## Main declarations

* `Subgroup.exists_ae_eq_const_of_friedrichsLaplacian_eq_zero`: `Δ u = 0` implies that `u` is
  constant almost everywhere.
* `Subgroup.const_mem_domain_friedrichsLaplacian`, `Subgroup.friedrichsLaplacian_const`: for `Γ` of
  finite index, the constants lie in the domain of `Δ`, and `Δ c = 0`.
* `Subgroup.friedrichsLaplacian_eq_zero_iff`: for `Γ` of finite index, `Δ u = 0` exactly when `u`
  is constant almost everywhere.
* `Subgroup.ker_friedrichsLaplacian`, `Subgroup.finrank_ker_friedrichsLaplacian`: the kernel is the
  line spanned by the constant function `1`.
* `Subgroup.zero_mem_pointSpectrum_friedrichsLaplacian`: `0` is an eigenvalue of `Δ`.

## References

* H. Iwaniec, *Spectral Methods of Automorphic Forms*, second edition, Graduate Studies in
  Mathematics 53, American Mathematical Society, 2002, §4.1.
-/

public section

open MeasureTheory MulAction Set Filter Topology TopologicalSpace TauCeti.UpperHalfPlane
open UpperHalfPlane hiding I
open scoped MatrixGroups InnerProductSpace Distributions ENNReal CompactlySupported

namespace Subgroup

variable (Γ : Subgroup SL(2, ℤ))

/-! ### The kernel consists of constants -/

/-- The Dirichlet integrand of the lift to `ℍ` of a function on `Γ \ ℍ` is invariant. -/
private theorem dirichletIntegrand_comp_quotientMk_smul {p : orbitRel.Quotient Γ ℍ → ℂ}
    (hp : ContDiffOn ℝ 1 ((fun z ↦ p (Quotient.mk (orbitRel Γ ℍ) z)) ∘ ofComplex)
      upperHalfPlaneSet) (g : Γ.map sl2zToPSL2R) (z : ℍ) :
    dirichletIntegrand (fun z ↦ p (Quotient.mk (orbitRel Γ ℍ) z))
        (fun z ↦ p (Quotient.mk (orbitRel Γ ℍ) z)) (g • z) =
      dirichletIntegrand (fun z ↦ p (Quotient.mk (orbitRel Γ ℍ) z))
        (fun z ↦ p (Quotient.mk (orbitRel Γ ℍ) z)) z := by
  have hd := (hp.contDiffAt_coe_upperHalfPlane ((g : PSL(2, ℝ)) • z)).differentiableAt one_ne_zero
  have h := dirichletIntegrand_comp_psl_smul (g : PSL(2, ℝ)) hd hd
  have hinv : (fun τ : ℍ ↦ p (Quotient.mk (orbitRel Γ ℍ) ((g : PSL(2, ℝ)) • τ))) =
      fun τ ↦ p (Quotient.mk (orbitRel Γ ℍ) τ) :=
    funext fun τ ↦ congrArg p (Γ.quotientMk_smul g τ)
  rw [hinv] at h
  exact h.symm

/-- The energy of the periodization of a test function over a fundamental domain is
`re ⟪Δ u, u⟫`. -/
private theorem setLIntegral_dirichletIntegrand_eq (φ : 𝓓(TauCeti.upperHalfPlaneOpens, ℂ))
    {s : Set ℍ} (hs : IsFundamentalDomain (Γ.map sl2zToPSL2R) s) :
    ∫⁻ z in s, ‖dirichletIntegrand
        (fun z ↦ Γ.periodize (restrictTestFunction φ) (Quotient.mk (orbitRel Γ ℍ) z))
        (fun z ↦ Γ.periodize (restrictTestFunction φ) (Quotient.mk (orbitRel Γ ℍ) z)) z‖ₑ =
      ENNReal.ofReal (RCLike.re ⟪Γ.periodizeLp (hyperbolicLaplacianTestFunction φ),
        Γ.periodizeLp (restrictTestFunction φ)⟫_ℂ) := by
  rw [← ofReal_integral_norm_eq_lintegral_eNorm (Γ.integrableOn_dirichletIntegrand_periodize
      (restrictTestFunction φ).hasCompactSupport
      (contDiffOn_two_restrictTestFunction_comp_ofComplex φ) hs),
    ← periodizedLaplacian_apply, Γ.inner_periodizedLaplacian_self φ hs, RCLike.re_to_complex,
    Complex.ofReal_re]
  simp only [norm_dirichletIntegrand_self]

/-- The squared `L²` distance from a periodization, as an integral over a fundamental domain. -/
private theorem setLIntegral_enorm_periodize_sub_sq (h : C_c(ℍ, ℂ)) (u : Lp ℂ 2 Γ.quotientVolume)
    {s : Set ℍ} (hs : IsFundamentalDomain (Γ.map sl2zToPSL2R) s) :
    ∫⁻ z in s, ‖Γ.periodize h (Quotient.mk (orbitRel Γ ℍ) z) -
        u (Quotient.mk (orbitRel Γ ℍ) z)‖ₑ ^ 2 = ‖Γ.periodizeLp h - u‖ₑ ^ 2 := by
  have hae : (fun x ↦ ‖Γ.periodize h x - u x‖ₑ ^ 2) =ᵐ[Γ.quotientVolume]
      fun x ↦ ‖(Γ.periodizeLp h - u : Lp ℂ 2 Γ.quotientVolume) x‖ₑ ^ 2 := by
    filter_upwards [Γ.coeFn_periodizeLp h, Lp.coeFn_sub (Γ.periodizeLp h) u] with x h1 h2
    rw [h2, Pi.sub_apply, h1]
  have hm : AEMeasurable (fun x ↦ ‖Γ.periodize h x - u x‖ₑ ^ 2) Γ.quotientVolume :=
    ((Lp.aestronglyMeasurable _).eNorm.pow_const 2).congr hae.symm
  rw [← Γ.lintegral_quotientVolume hs hm, lintegral_congr_ae hae,
    ← TauCeti.eLpNorm_two_sq_eq_lintegral (Lp.aestronglyMeasurable _), Lp.eNorm_def]

/-- **The kernel of the hyperbolic Laplacian of `Γ \ ℍ` consists of constants**: if `Δ u = 0`, then
`u` is almost everywhere equal to a constant. -/
theorem exists_ae_eq_const_of_friedrichsLaplacian_eq_zero {u : Γ.friedrichsLaplacian.domain}
    (hu : Γ.friedrichsLaplacian u = 0) :
    ∃ c : ℂ, ∀ᵐ x ∂Γ.quotientVolume, (u : Lp ℂ 2 Γ.quotientVolume) x = c := by
  obtain ⟨φ, hφ, hE⟩ := Γ.exists_seq_tendsto_inner_friedrichsLaplacian u
  rw [hu, inner_zero_left] at hE
  obtain ⟨s, -, -, hs⟩ := exists_isFundamentalDomain (Γ.map sl2zToPSL2R)
  have hC1 (n : ℕ) : ContDiffOn ℝ 1 ((fun z ↦ Γ.periodize (restrictTestFunction (φ n))
      (Quotient.mk (orbitRel Γ ℍ) z)) ∘ ofComplex) upperHalfPlaneSet :=
    (contDiffOn_periodize (restrictTestFunction (φ n)).hasCompactSupport
      (contDiffOn_two_restrictTestFunction_comp_ofComplex (φ n))).of_le one_le_two
  -- An invariant integrand whose integral over `s` tends to `0` does so on every compact set.
  have key {F : ℕ → ℍ → ℝ≥0∞} (hFm : ∀ n, AEMeasurable (F n))
      (hF : ∀ n (g : Γ.map sl2zToPSL2R) z, F n (g • z) = F n z)
      (h0 : Tendsto (fun n ↦ ∫⁻ z in s, F n z) atTop (𝓝 0)) (K : Set ℍ) (hK : IsCompact K) :
      Tendsto (fun n ↦ ∫⁻ z in K, F n z) atTop (𝓝 0) := by
    obtain ⟨N, hN⟩ := hs.exists_forall_setLIntegral_le hK hK.measurableSet
    have h1 := ENNReal.Tendsto.const_mul h0 (Or.inr (ENNReal.natCast_ne_top N))
    rw [mul_zero] at h1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ ↦ zero_le)
      fun n ↦ hN (F n) (hFm n) (hF n)
  refine (exists_ae_eq_const_of_tendsto_dirichletIntegrand (l := atTop)
    (Γ.locallyIntegrable_comp_quotientMk ((Lp.memLp (u : Lp ℂ 2 Γ.quotientVolume)).locallyIntegrable
      one_le_two)) hC1 (key (fun n ↦ ?_) (fun n g z ↦ ?_) ?_)
    (key (fun n ↦ ?_) (fun n g z ↦ ?_) ?_)).imp fun c hc ↦ Γ.ae_quotientMk_iff.1 hc
  · exact (((continuous_of_contDiffOn_comp_ofComplex (hC1 n)).aestronglyMeasurable.sub
      ((Lp.aestronglyMeasurable (u : Lp ℂ 2 Γ.quotientVolume)).comp_quasiMeasurePreserving
        Γ.quasiMeasurePreserving_quotientMk)).eNorm).pow_const 2
  · simp only [quotientMk_smul]
  · simp only [Γ.setLIntegral_enorm_periodize_sub_sq _ _ hs]
    have h1 := (hφ.sub_const (u : Lp ℂ 2 Γ.quotientVolume)).eNorm
    rw [sub_self, eNorm_zero] at h1
    simpa using ENNReal.Tendsto.pow (n := 2) h1
  · exact (continuous_dirichletIntegrand (hC1 n) (hC1 n)).aestronglyMeasurable.eNorm
  · rw [Γ.dirichletIntegrand_comp_quotientMk_smul (hC1 n)]
  · simp only [Γ.setLIntegral_dirichletIntegrand_eq _ hs]
    have h1 := ENNReal.tendsto_ofReal ((RCLike.continuous_re.tendsto _).comp hE)
    simpa using h1

/-! ### Constants on a quotient of finite area -/

section FiniteIndex

variable [Γ.FiniteIndex]

/-- The cutoffs in the cusp, as functions on `Γ \ ℍ`. -/
private noncomputable def quotientCutoff (n : ℕ) : orbitRel.Quotient Γ ℍ → ℂ :=
  Quotient.lift (fun z ↦ (TauCeti.ModularGroup.cuspCutoff n z : ℂ)) <| by
    rintro _ z ⟨γ, rfl⟩
    exact congrArg _ (TauCeti.ModularGroup.cuspCutoff_smul n (γ : SL(2, ℤ)) z)

/-- The cutoffs in the cusp are periodizations of test functions. -/
private theorem exists_periodize_eq_quotientCutoff (n : ℕ) :
    ∃ φ : 𝓓(TauCeti.upperHalfPlaneOpens, ℂ),
      Γ.periodize (restrictTestFunction φ) = quotientCutoff Γ n := by
  refine exists_periodize_restrictTestFunction_eq
    (TauCeti.ModularGroup.isSmoothOnUpperHalfPlane_cuspCutoff n)
    (.of_support_subset_isCompact
      (Γ.isCompact_image_orbitHeight_le (Real.exp (2 * ((n : ℝ) + 1)))) fun x hx ↦ ?_)
  induction x using Quotient.inductionOn with | _ z =>
  refine ⟨z, ?_, rfl⟩
  by_contra hz
  refine hx (Complex.ofReal_eq_zero.2 (TauCeti.ModularGroup.cuspCutoff_eq_zero ?_))
  exact ((Real.lt_log_iff_exp_lt (TauCeti.ModularGroup.orbitHeight_pos z)).2 (not_le.1 hz)).le

/-- The periodized test functions given by the cutoffs in the cusp tend to `1` in `L²`, and their
hyperbolic Laplacians tend to `0` in `L²`. -/
private theorem exists_seq_tendsto_const_one :
    ∃ φ : ℕ → 𝓓(TauCeti.upperHalfPlaneOpens, ℂ),
      Tendsto (fun n ↦ Γ.periodizeLp (restrictTestFunction (φ n))) atTop
        (𝓝 (Lp.const 2 Γ.quotientVolume (1 : ℂ))) ∧
      Tendsto (fun n ↦ Γ.periodizeLp (hyperbolicLaplacianTestFunction (φ n))) atTop (𝓝 0) := by
  choose φ hφ using Γ.exists_periodize_eq_quotientCutoff
  refine ⟨φ, ?_, ?_⟩
  · -- Dominated convergence.
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hae (n : ℕ) : (fun x ↦ ‖(Γ.periodizeLp (restrictTestFunction (φ n)) -
        Lp.const 2 Γ.quotientVolume (1 : ℂ) : Lp ℂ 2 Γ.quotientVolume) x‖ ^ 2) =ᵐ[Γ.quotientVolume]
          fun x ↦ ‖quotientCutoff Γ n x - 1‖ ^ 2 := by
      filter_upwards [Γ.coeFn_periodizeLp (restrictTestFunction (φ n)),
        Lp.coeFn_sub (Γ.periodizeLp (restrictTestFunction (φ n)))
          (Lp.const 2 Γ.quotientVolume (1 : ℂ)),
        Lp.coeFn_const (p := 2) (μ := Γ.quotientVolume) (1 : ℂ)] with x h1 h2 h3
      rw [h2, Pi.sub_apply, h1, h3, hφ, Function.const_apply]
    have hsq : Tendsto (fun n ↦ ‖Γ.periodizeLp (restrictTestFunction (φ n)) -
        Lp.const 2 Γ.quotientVolume (1 : ℂ)‖ ^ 2) atTop (𝓝 0) := by
      have h := tendsto_integral_of_dominated_convergence (μ := Γ.quotientVolume)
        (F := fun n x ↦ ‖quotientCutoff Γ n x - 1‖ ^ 2) (f := fun _ ↦ (0 : ℝ)) (fun _ ↦ 1)
        (fun n ↦ (((Lp.aestronglyMeasurable _).norm.pow 2).congr (hae n)))
        (integrable_const _) (fun n ↦ .of_forall fun x ↦ ?_) (.of_forall fun x ↦ ?_)
      · rw [integral_zero] at h
        refine h.congr fun n ↦ ?_
        rw [← integral_congr_ae (hae n), Lp.integral_norm_sq_eq_norm_sq]
      · induction x using Quotient.inductionOn with | _ z =>
        have h0 := TauCeti.ModularGroup.cuspCutoff_nonneg n z
        have h1 := TauCeti.ModularGroup.cuspCutoff_le_one n z
        have h2 : ‖quotientCutoff Γ n (Quotient.mk _ z) - 1‖ =
            |TauCeti.ModularGroup.cuspCutoff n z - 1| := by
          rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, Complex.ofReal_one]
          rfl
        rw [Real.norm_of_nonneg (by positivity), h2, sq_abs]
        nlinarith
      · induction x using Quotient.inductionOn with | _ z =>
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop
          ⌈Real.log (TauCeti.ModularGroup.orbitHeight z)⌉₊] with n hn
        have h1 : quotientCutoff Γ n (Quotient.mk _ z) = 1 := by
          refine (congrArg Complex.ofReal (TauCeti.ModularGroup.cuspCutoff_eq_one ?_)).trans
            Complex.ofReal_one
          exact (Nat.ceil_le.1 hn).trans (by linarith)
        simp [h1]
    simpa using hsq.sqrt
  · obtain ⟨C, hC0, hC⟩ := TauCeti.ModularGroup.exists_norm_hyperbolicLaplacian_cuspCutoff_le
    have hbound (n : ℕ) : ∀ᵐ x ∂Γ.quotientVolume,
        ‖Γ.periodizeLp (hyperbolicLaplacianTestFunction (φ n)) x‖ ≤ C / (n + 1) := by
      filter_upwards [Γ.coeFn_periodizeLp (hyperbolicLaplacianTestFunction (φ n))] with x hx
      rw [hx]
      induction x using Quotient.inductionOn with | _ z =>
      have h := congrFun (hyperbolicLaplacian_periodize (Γ := Γ)
        (restrictTestFunction (φ n)).hasCompactSupport
        (contDiffOn_two_restrictTestFunction_comp_ofComplex (φ n))) z
      rw [hφ] at h
      rw [coe_hyperbolicLaplacianTestFunction]
      exact (congrArg norm h).symm.trans_le (hC n z)
    refine squeeze_zero_norm (fun n ↦ Lp.norm_le_of_ae_bound (by positivity) (hbound n)) ?_
    have h := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul C).const_mul
      ((measureUnivNNReal Γ.quotientVolume ^ (2 : ℝ≥0∞).toReal⁻¹ : NNReal) : ℝ)
    simpa [div_eq_mul_inv] using h

private theorem const_one_mem_graph_friedrichsLaplacian :
    (Lp.const 2 Γ.quotientVolume (1 : ℂ), (0 : Lp ℂ 2 Γ.quotientVolume)) ∈
      Γ.friedrichsLaplacian.graph := by
  obtain ⟨φ, h1, h2⟩ := Γ.exists_seq_tendsto_const_one
  refine Γ.isSelfAdjoint_friedrichsLaplacian.isClosed.mem_of_tendsto (h1.prodMk_nhds h2)
    (.of_forall fun n ↦ ?_)
  exact (LinearPMap.mem_graph_iff _).2
    ⟨_, rfl, Γ.friedrichsLaplacian_periodizeLp_restrictTestFunction (φ n)⟩

private theorem smul_const_one (c : ℂ) :
    c • Lp.const 2 Γ.quotientVolume (1 : ℂ) = Lp.const 2 Γ.quotientVolume c := by
  simpa using ((Lp.constₗ 2 Γ.quotientVolume ℂ).map_smul c (1 : ℂ)).symm

private theorem const_mem_graph_friedrichsLaplacian (c : ℂ) :
    (Lp.const 2 Γ.quotientVolume c, (0 : Lp ℂ 2 Γ.quotientVolume)) ∈
      Γ.friedrichsLaplacian.graph := by
  have h := Γ.friedrichsLaplacian.graph.smul_mem c Γ.const_one_mem_graph_friedrichsLaplacian
  rwa [Prod.smul_mk, smul_zero, smul_const_one] at h

/-- **Constants lie in the domain of the hyperbolic Laplacian of `Γ \ ℍ`** for `Γ` of finite
index. -/
theorem const_mem_domain_friedrichsLaplacian (c : ℂ) :
    Lp.const 2 Γ.quotientVolume c ∈ Γ.friedrichsLaplacian.domain :=
  LinearPMap.mem_domain_of_mem_graph (Γ.const_mem_graph_friedrichsLaplacian c)

/-- **The hyperbolic Laplacian of `Γ \ ℍ` annihilates the constants**, for `Γ` of finite index. -/
@[simp]
theorem friedrichsLaplacian_const (c : ℂ) :
    Γ.friedrichsLaplacian ⟨_, Γ.const_mem_domain_friedrichsLaplacian c⟩ = 0 :=
  ((LinearPMap.image_iff _).2 (Γ.const_mem_graph_friedrichsLaplacian c)).symm

/-- **The kernel of the hyperbolic Laplacian of `Γ \ ℍ` consists of the constants**, for `Γ` of
finite index: `Δ u = 0` exactly when `u` is almost everywhere equal to a constant. -/
theorem friedrichsLaplacian_eq_zero_iff {u : Γ.friedrichsLaplacian.domain} :
    Γ.friedrichsLaplacian u = 0 ↔
      ∃ c : ℂ, ∀ᵐ x ∂Γ.quotientVolume, (u : Lp ℂ 2 Γ.quotientVolume) x = c := by
  refine ⟨Γ.exists_ae_eq_const_of_friedrichsLaplacian_eq_zero, fun ⟨c, hc⟩ ↦ ?_⟩
  have hu : u = ⟨_, Γ.const_mem_domain_friedrichsLaplacian c⟩ :=
    Subtype.ext (Lp.ext (EventuallyEq.trans hc (Lp.coeFn_const _ _ c).symm))
  rw [hu, friedrichsLaplacian_const]

/-- **The kernel of the hyperbolic Laplacian of `Γ \ ℍ` is the line of the constants**, for `Γ` of
finite index. -/
theorem ker_friedrichsLaplacian :
    Γ.friedrichsLaplacian.ker = ℂ ∙ Lp.const 2 Γ.quotientVolume (1 : ℂ) := by
  refine le_antisymm (fun u hu ↦ ?_) ?_
  · obtain ⟨y, rfl, hy⟩ := LinearPMap.mem_ker_iff.1 hu
    obtain ⟨c, hc⟩ := Γ.exists_ae_eq_const_of_friedrichsLaplacian_eq_zero hy
    refine Submodule.mem_span_singleton.2 ⟨c, ?_⟩
    exact (Γ.smul_const_one c).trans
      (Lp.ext (EventuallyEq.trans hc (Lp.coeFn_const _ _ c).symm)).symm
  · rw [Submodule.span_singleton_le_iff_mem]
    exact LinearPMap.mem_ker_iff.2 ⟨_, rfl, Γ.friedrichsLaplacian_const 1⟩

private theorem const_one_ne_zero : Lp.const 2 Γ.quotientVolume (1 : ℂ) ≠ 0 := by
  intro h
  have h1 := Lp.coeFn_const (p := 2) (μ := Γ.quotientVolume) (1 : ℂ)
  rw [h] at h1
  obtain ⟨x, hx, hx'⟩ := (h1.and (Lp.coeFn_zero ℂ 2 Γ.quotientVolume)).exists
  rw [hx'] at hx
  simp at hx

/-- **The eigenvalue `0` of the hyperbolic Laplacian of `Γ \ ℍ` is simple**, for `Γ` of finite
index: its kernel is one-dimensional. -/
theorem finrank_ker_friedrichsLaplacian :
    Module.finrank ℂ Γ.friedrichsLaplacian.ker = 1 := by
  rw [ker_friedrichsLaplacian, finrank_span_singleton Γ.const_one_ne_zero]

/-- **`0` is an eigenvalue of the hyperbolic Laplacian of `Γ \ ℍ`**, for `Γ` of finite index. -/
theorem zero_mem_pointSpectrum_friedrichsLaplacian :
    0 ∈ Γ.friedrichsLaplacian.pointSpectrum :=
  LinearPMap.mem_pointSpectrum_iff_exists.2
    ⟨⟨_, Γ.const_mem_domain_friedrichsLaplacian 1⟩,
      Γ.const_one_ne_zero, by simp⟩

end FiniteIndex

end Subgroup
