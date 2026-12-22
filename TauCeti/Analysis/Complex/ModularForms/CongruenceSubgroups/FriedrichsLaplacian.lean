/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.ModularForms.CongruenceSubgroups.PeriodizedLaplacian
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# The self-adjoint hyperbolic Laplacian of `Γ \ ℍ`

For a subgroup `Γ ≤ SL(2, ℤ)`, the periodizations of the test functions on `ℍ` are dense in
`L²(Γ \ ℍ, μ_Γ)` (`Subgroup.dense_domain_periodizedLaplacian`). The hyperbolic Laplacian
`Δ = -y² (∂ₓ² + ∂ᵧ²)` on these periodizations, `Subgroup.periodizedLaplacian Γ`, is therefore a
densely defined nonnegative symmetric operator, and its Friedrichs extension
`Subgroup.friedrichsLaplacian Γ` is a nonnegative self-adjoint operator on `L²(Γ \ ℍ, μ_Γ)`: the
hyperbolic Laplacian of the orbifold `Γ \ ℍ`. It applies in particular to the congruence quotients
`Γ₀(N) \ ℍ`. No condition is needed at the elliptic points: a periodization is smooth on `ℍ` and
invariant, which is what smoothness on the orbifold means.

Density is proved by unfolding. If `u ∈ L²(Γ \ ℍ, μ_Γ)` is orthogonal to every periodization, then
the lift of `u` to `ℍ`, a locally integrable function, integrates to zero against every test
function on `ℍ`, hence vanishes almost everywhere.

The operator is not zero, whatever `Γ` is (`Subgroup.exists_friedrichsLaplacian_ne_zero`). Around a
point `z₀` choose a test function `φ` equal to `y²` near `z₀`, with support so small that it meets
the orbit of `z₀` only in `z₀`. Since `Δ y² = -2 y²`, the periodization of `Δ φ` takes at the orbit
of `z₀` the value `-2 (im z₀)²` multiplied by the order of the stabilizer of `z₀`.

## Main declarations

* `Subgroup.dense_domain_periodizedLaplacian`: the periodized test functions are dense in
  `L²(Γ \ ℍ, μ_Γ)`.
* `Subgroup.friedrichsLaplacian`: the hyperbolic Laplacian of `Γ \ ℍ`, the Friedrichs extension of
  `Subgroup.periodizedLaplacian Γ`, which it extends
  (`Subgroup.periodizedLaplacian_le_friedrichsLaplacian`,
  `Subgroup.friedrichsLaplacian_periodizeLp`).
* `Subgroup.isSelfAdjoint_friedrichsLaplacian`, `Subgroup.dense_domain_friedrichsLaplacian`,
  `Subgroup.re_inner_friedrichsLaplacian_self_nonneg`: it is self-adjoint, densely defined and
  nonnegative.
* `Subgroup.re_inner_friedrichsLaplacian_self_pos_iff`: `0 < re ⟪Δ u, u⟫` exactly when `Δ u ≠ 0`.
* `Subgroup.exists_friedrichsLaplacian_ne_zero`: `Δ u ≠ 0` for some periodized test function `u`.

## References

* H. Iwaniec, *Spectral Methods of Automorphic Forms*, second edition, Graduate Studies in
  Mathematics 53, American Mathematical Society, 2002, §4.1.
* G. Teschl, *Mathematical Methods in Quantum Mechanics*, 2nd ed., AMS (2014), §2.3.
-/

public section

noncomputable section

open MeasureTheory MulAction Set Filter Topology TopologicalSpace TauCeti.UpperHalfPlane
open UpperHalfPlane hiding I
open scoped MatrixGroups ComplexConjugate InnerProductSpace Distributions ContDiff

namespace Subgroup

variable (Γ : Subgroup SL(2, ℤ))

/-! ### Density of the periodized test functions -/

/-- A locally integrable function on `ℍ` that integrates to zero against every smooth compactly
supported function vanishes almost everywhere. -/
private theorem ae_eq_zero_of_integral_mul_testFunction {v : ℍ → ℂ} (hv : LocallyIntegrable v)
    (h : ∀ φ : 𝓓(TauCeti.upperHalfPlaneOpens, ℂ), ∫ z, v z * conj (φ z) = 0) :
    ∀ᵐ z : ℍ, v z = 0 := by
  have hemb := UpperHalfPlane.measurableEmbedding_coe
  have hloc : LocallyIntegrableOn (v ∘ ofComplex) upperHalfPlaneSet
      ((volume : Measure ℍ).map UpperHalfPlane.coe) := by
    refine (locallyIntegrableOn_iff
      isOpen_upperHalfPlaneSet.isLocallyClosed).mpr fun K hKU hK ↦ ?_
    rw [hemb.integrableOn_map_iff]
    have hcomp : (v ∘ ofComplex) ∘ UpperHalfPlane.coe = v := by
      funext z
      simp
    rw [hcomp]
    exact hv.integrableOn_isCompact (isOpenEmbedding_coe.isInducing.isCompact_preimage' hK
      fun w hw ↦ ⟨⟨w, hKU hw⟩, rfl⟩)
  have hae := isOpen_upperHalfPlaneSet.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc
    fun g hg hgc hgs ↦ by
      rw [hemb.integral_map]
      let φ : 𝓓(TauCeti.upperHalfPlaneOpens, ℂ) :=
        ⟨fun w ↦ (g w : ℂ), Complex.ofRealCLM.contDiff.comp hg,
          hgc.comp_left Complex.ofReal_zero,
          (_root_.closure_mono (Function.support_comp_subset Complex.ofReal_zero g)).trans
            (hgs.trans_eq TauCeti.coe_upperHalfPlaneOpens.symm)⟩
      refine Eq.trans (integral_congr_ae (ae_of_all _ fun z ↦ ?_)) (h φ)
      have hφ : φ z = (g z : ℂ) := rfl
      simp [hφ, mul_comm]
  rw [hemb.ae_map_iff] at hae
  filter_upwards [hae] with z hz
  simpa using hz z.im_pos

/-- **The periodized test functions are dense in `L²(Γ \ ℍ, μ_Γ)`.** A class orthogonal to all of
them lifts to a function on `ℍ` that, by the unfolding identity `Subgroup.integral_mul_periodize`,
integrates to zero against every test function. -/
theorem dense_domain_periodizedLaplacian :
    Dense (Γ.periodizedLaplacian.domain : Set (Lp ℂ 2 Γ.quotientVolume)) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro u hu
  have hloc : LocallyIntegrable u Γ.quotientVolume := (Lp.memLp u).locallyIntegrable one_le_two
  rw [Lp.eq_zero_iff_ae_eq_zero]
  refine Γ.ae_quotientMk_iff.mp (ae_eq_zero_of_integral_mul_testFunction
    (Γ.locallyIntegrable_comp_quotientMk hloc) fun φ ↦ ?_)
  have h0 := (Submodule.mem_orthogonal _ _).mp hu _
    (Γ.periodizeLp_restrictTestFunction_mem_domain φ)
  rw [L2.inner_def] at h0
  have hconj := Γ.integral_mul_periodize hloc (h := fun z ↦ conj (restrictTestFunction φ z))
    ((restrictTestFunction φ).hasCompactSupport.comp_left (map_zero _))
    (Complex.continuous_conj.comp (restrictTestFunction φ).continuous)
  simp only [restrictTestFunction_apply] at hconj
  rw [← hconj, ← h0]
  refine integral_congr_ae ?_
  filter_upwards [Γ.coeFn_periodizeLp (restrictTestFunction φ)] with x hx
  rw [hx, RCLike.inner_apply, ← periodize_conj]
  simp only [restrictTestFunction_apply]

/-! ### The Friedrichs extension -/

/-- **The hyperbolic Laplacian of `Γ \ ℍ`**: the nonnegative self-adjoint operator on
`L²(Γ \ ℍ, μ_Γ)` that is the Friedrichs extension of `Δ = -y² (∂ₓ² + ∂ᵧ²)` on the periodizations
of the test functions on `ℍ`, `Subgroup.periodizedLaplacian Γ`. -/
def friedrichsLaplacian : Lp ℂ 2 Γ.quotientVolume →ₗ.[ℂ] Lp ℂ 2 Γ.quotientVolume :=
  LinearPMap.friedrichsExtension Γ.isSymmetricBoundedBelow_periodizedLaplacian
    Γ.dense_domain_periodizedLaplacian

/-- `Subgroup.friedrichsLaplacian Γ` is the Friedrichs extension of
`Subgroup.periodizedLaplacian Γ`. -/
theorem friedrichsLaplacian_eq_friedrichsExtension :
    Γ.friedrichsLaplacian =
      LinearPMap.friedrichsExtension Γ.isSymmetricBoundedBelow_periodizedLaplacian
        Γ.dense_domain_periodizedLaplacian :=
  (rfl)

/-- **The hyperbolic Laplacian of `Γ \ ℍ` is self-adjoint.** -/
theorem isSelfAdjoint_friedrichsLaplacian : IsSelfAdjoint Γ.friedrichsLaplacian :=
  LinearPMap.isSelfAdjoint_friedrichsExtension _ _

/-- The hyperbolic Laplacian of `Γ \ ℍ` is densely defined. -/
theorem dense_domain_friedrichsLaplacian :
    Dense (Γ.friedrichsLaplacian.domain : Set (Lp ℂ 2 Γ.quotientVolume)) :=
  Γ.isSelfAdjoint_friedrichsLaplacian.dense_domain

/-- The hyperbolic Laplacian of `Γ \ ℍ` extends the Laplacian on periodized test functions. -/
theorem periodizedLaplacian_le_friedrichsLaplacian :
    Γ.periodizedLaplacian ≤ Γ.friedrichsLaplacian :=
  LinearPMap.le_friedrichsExtension _ _

/-- The periodization of a test function on `ℍ` lies in the domain of the hyperbolic Laplacian of
`Γ \ ℍ`. -/
theorem periodizeLp_mem_domain_friedrichsLaplacian (φ : 𝓓(TauCeti.upperHalfPlaneOpens, ℂ)) :
    Γ.periodizeLp (restrictTestFunction φ) ∈ Γ.friedrichsLaplacian.domain :=
  Γ.periodizedLaplacian_le_friedrichsLaplacian.1 (Γ.periodizeLp_restrictTestFunction_mem_domain φ)

/-- On the periodization of a test function `φ` on `ℍ`, the hyperbolic Laplacian of `Γ \ ℍ` is the
periodization of `Δ φ = -y² (∂ₓ² + ∂ᵧ²) φ`. -/
@[simp]
theorem friedrichsLaplacian_periodizeLp (φ : 𝓓(TauCeti.upperHalfPlaneOpens, ℂ)) :
    Γ.friedrichsLaplacian ⟨_, Γ.periodizeLp_mem_domain_friedrichsLaplacian φ⟩ =
      Γ.periodizeLp (hyperbolicLaplacianTestFunction φ) := by
  rw [← periodizedLaplacian_apply]
  exact (Γ.periodizedLaplacian_le_friedrichsLaplacian.2 rfl).symm

/-- **The hyperbolic Laplacian of `Γ \ ℍ` is nonnegative**: `0 ≤ re ⟪Δ u, u⟫` on its domain. -/
theorem re_inner_friedrichsLaplacian_self_nonneg (u : Γ.friedrichsLaplacian.domain) :
    0 ≤ RCLike.re ⟪Γ.friedrichsLaplacian u, (u : Lp ℂ 2 Γ.quotientVolume)⟫_ℂ := by
  have h := LinearPMap.mul_norm_sq_le_re_inner_friedrichsExtension
    Γ.isSymmetricBoundedBelow_periodizedLaplacian Γ.dense_domain_periodizedLaplacian u
  rwa [zero_mul] at h

/-- The quadratic form of the hyperbolic Laplacian of `Γ \ ℍ` is positive at `u` exactly when
`Δ u ≠ 0`. -/
theorem re_inner_friedrichsLaplacian_self_pos_iff {u : Γ.friedrichsLaplacian.domain} :
    0 < RCLike.re ⟪Γ.friedrichsLaplacian u, (u : Lp ℂ 2 Γ.quotientVolume)⟫_ℂ ↔
      Γ.friedrichsLaplacian u ≠ 0 := by
  rw [(Γ.re_inner_friedrichsLaplacian_self_nonneg u).lt_iff_ne', ne_eq,
    Γ.isSelfAdjoint_friedrichsLaplacian.isFormalAdjoint.re_inner_apply_eq_zero_iff_apply_eq_zero
      Γ.dense_domain_friedrichsLaplacian Γ.re_inner_friedrichsLaplacian_self_nonneg]

/-! ### The Laplacian is not zero -/

/-- Around every point `z₀` of `ℍ`, inside any given neighbourhood, there is a test function with
`Δ φ (z₀) = -2 (im z₀)²`, namely a cutoff of `y²`. -/
private theorem exists_testFunction_hyperbolicLaplacian_eq {z₀ : ℍ} {U : Set ℍ} (hU : U ∈ 𝓝 z₀) :
    ∃ φ : 𝓓(TauCeti.upperHalfPlaneOpens, ℂ), tsupport (restrictTestFunction φ) ⊆ U ∧
      hyperbolicLaplacianTestFunction φ z₀ = -2 * (z₀.im : ℂ) ^ 2 := by
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (isOpenEmbedding_coe.isOpenMap.image_mem_nhds hU)
  let b : ContDiffBump (z₀ : ℂ) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hsub : tsupport (fun w : ℂ ↦ (b w : ℂ) * (w.im : ℂ) ^ 2) ⊆ Metric.closedBall (z₀ : ℂ) r :=
    (tsupport_mul_subset_left.trans
      (_root_.closure_mono (Function.support_comp_subset Complex.ofReal_zero b))).trans
        b.tsupport_eq.subset
  let φ : 𝓓(TauCeti.upperHalfPlaneOpens, ℂ) :=
    ⟨fun w ↦ (b w : ℂ) * (w.im : ℂ) ^ 2,
      (Complex.ofRealCLM.contDiff.comp b.contDiff).mul
        ((Complex.ofRealCLM.contDiff.comp Complex.imCLM.contDiff).pow 2),
      .of_isClosed_subset (isCompact_closedBall _ _) (isClosed_tsupport _) hsub,
      hsub.trans <| hrU.trans <| by
        rintro _ ⟨z, -, rfl⟩
        exact TauCeti.mem_upperHalfPlaneOpens.mpr z.im_pos⟩
  have hφ (w : ℂ) : φ w = (b w : ℂ) * (w.im : ℂ) ^ 2 := rfl
  refine ⟨φ, ?_, ?_⟩
  · have hclosed : IsClosed (UpperHalfPlane.coe ⁻¹' Metric.closedBall (z₀ : ℂ) r) :=
      Metric.isClosed_closedBall.preimage UpperHalfPlane.continuous_coe
    refine (closure_minimal (fun z hz ↦ ?_) hclosed).trans fun z hz ↦ ?_
    · refine hsub (subset_tsupport _ ?_)
      simpa [hφ] using hz
    · obtain ⟨w, hw, hwz⟩ := hrU hz
      rwa [← UpperHalfPlane.ext hwz]
  · have hcongr : restrictTestFunction φ ∘ ofComplex =ᶠ[𝓝 (z₀ : ℂ)]
        (fun τ : ℍ ↦ (τ.im : ℂ) ^ (2 : ℂ)) ∘ ofComplex := by
      filter_upwards [b.eventuallyEq_one, isOpen_upperHalfPlaneSet.mem_nhds z₀.im_pos] with w hw hw0
      have hbw : b w = 1 := hw
      simp [hφ, hbw, ofComplex_apply_of_im_pos (show 0 < w.im from hw0)]
    rw [hyperbolicLaplacianTestFunction_apply, hyperbolicLaplacian_congr_nhds hcongr,
      hyperbolicLaplacian_im_cpow, ← Complex.cpow_ofNat]
    norm_num

/-- **The hyperbolic Laplacian of `Γ \ ℍ` is not zero**: it is nonzero at the periodization of some
test function on `ℍ`. -/
theorem exists_friedrichsLaplacian_ne_zero :
    ∃ φ : 𝓓(TauCeti.upperHalfPlaneOpens, ℂ),
      Γ.friedrichsLaplacian ⟨_, Γ.periodizeLp_mem_domain_friedrichsLaplacian φ⟩ ≠ 0 := by
  let z₀ : ℍ := UpperHalfPlane.I
  obtain ⟨U, hU, hUs⟩ :=
    ProperlyDiscontinuousSMul.exists_nhds_image_smul_eq_self (Γ.map sl2zToPSL2R) z₀
  obtain ⟨φ, hφU, hφ⟩ := exists_testFunction_hyperbolicLaplacian_eq hU
  refine ⟨φ, fun h0 ↦ ?_⟩
  rw [friedrichsLaplacian_periodizeLp, periodizeLp_eq_zero_iff] at h0
  have h1 := congrFun h0 (Quotient.mk (orbitRel Γ ℍ) z₀)
  have hfin := ProperlyDiscontinuousSMul.finite_stabilizer' (Γ.map sl2zToPSL2R) z₀
  -- Only the stabilizer of `z₀` contributes to the orbit sum at `z₀`.
  have hterm (g : Γ.map sl2zToPSL2R) : hyperbolicLaplacianTestFunction φ (g • z₀) =
      ({g | g • z₀ = z₀} : Set (Γ.map sl2zToPSL2R)).indicator
        (fun _ ↦ -2 * (z₀.im : ℂ) ^ 2) g := by
    by_cases hg : g • z₀ = z₀
    · rw [indicator_of_mem (show g ∈ {g | g • z₀ = z₀} from hg), hg, hφ]
    · rw [indicator_of_notMem (show g ∉ {g | g • z₀ = z₀} from hg),
        hyperbolicLaplacianTestFunction_apply]
      exact hyperbolicLaplacian_eq_zero_of_notMem_tsupport fun hmem ↦
        hg (hUs g ⟨g • z₀, ⟨z₀, mem_of_mem_nhds hU, rfl⟩, hφU hmem⟩)
  rw [periodize_mk, Pi.zero_apply, tsum_congr hterm, ← tsum_subtype, tsum_const,
    smul_eq_zero] at h1
  have : Finite {g : Γ.map sl2zToPSL2R | g • z₀ = z₀} := hfin
  have : Nonempty {g : Γ.map sl2zToPSL2R | g • z₀ = z₀} := ⟨⟨1, one_smul _ _⟩⟩
  rcases h1 with h1 | h1
  · exact Nat.card_pos.ne' h1
  · simp [z₀.im_pos.ne'] at h1

end Subgroup
