/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import TauCeti.Analysis.Complex.ModularForms.CongruenceSubgroups.Periodization
public import TauCeti.Analysis.Complex.UpperHalfPlane.Topology
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Friedrichs.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Smoothness

/-!
# The hyperbolic Laplacian on periodized test functions in `L²(Γ \ ℍ)`

For a subgroup `Γ ≤ SL(2, ℤ)`, this file realizes the hyperbolic Laplacian
`Δ = -y² (∂ₓ² + ∂ᵧ²)` as a partial linear operator `Subgroup.periodizedLaplacian Γ` on the Hilbert
space `L²(Γ \ ℍ, μ_Γ)`, where `μ_Γ` is the hyperbolic measure `Subgroup.quotientVolume`. Its
domain consists of the periodizations of the test functions `𝓓(ℍ, ℂ)`, the smooth functions with
compact support in the upper half-plane; these periodizations serve as the compactly supported
smooth functions of the orbifold `Γ \ ℍ`. On the periodization of `φ` it acts as the
periodization of `Δ φ`, which is the Laplacian of the periodization of `φ`
(`Subgroup.hyperbolicLaplacian_periodize`).

The operator is well defined on `L²` classes. A periodization is continuous, and `μ_Γ` charges
every nonempty open set, so a periodization vanishing almost everywhere vanishes everywhere, and
then so does its Laplacian. The operator is symmetric and nonnegative
(`Subgroup.isSymmetricBoundedBelow_periodizedLaplacian`). This is the hypothesis of the Friedrichs
construction `LinearPMap.friedrichsExtension`, which, once the domain is known to be dense in
`L²(Γ \ ℍ, μ_Γ)`, produces the nonnegative self-adjoint Laplacian of `Γ \ ℍ`; density is not
proved here. The quadratic form `⟪Δ u, u⟫` is the Dirichlet energy of `u` over a fundamental
domain (`Subgroup.inner_periodizedLaplacian_self`).

## Main declarations

* `TauCeti.UpperHalfPlane.restrictTestFunction`: a test function on `ℍ` as a compactly supported
  continuous function on `ℍ`.
* `TauCeti.UpperHalfPlane.hyperbolicLaplacianTestFunction`: the hyperbolic Laplacian of a test
  function, as a compactly supported continuous function on `ℍ`.
* `Subgroup.periodizeLp`: periodization `C_c(ℍ, ℂ) → L²(Γ \ ℍ, μ_Γ)`.
* `Subgroup.periodizedLaplacian`: the hyperbolic Laplacian on periodized test functions, with
  `Subgroup.mem_domain_periodizedLaplacian_iff` and `Subgroup.periodizedLaplacian_apply`.
* `Subgroup.isSymmetricBoundedBelow_periodizedLaplacian`: it is symmetric and nonnegative.
* `Subgroup.inner_periodizedLaplacian_self`: the energy identity in `L²(Γ \ ℍ, μ_Γ)`.

## References

* H. Iwaniec, *Spectral Methods of Automorphic Forms*, second edition, Graduate Studies in
  Mathematics 53, American Mathematical Society, 2002, §§1.2 and 4.1.
* G. Teschl, *Mathematical Methods in Quantum Mechanics*, 2nd ed., AMS (2014), §2.3.
-/

public section

noncomputable section

open MeasureTheory MulAction Set TopologicalSpace TauCeti.UpperHalfPlane
open UpperHalfPlane hiding I
open Complex (I)
open scoped MatrixGroups ComplexConjugate InnerProductSpace Distributions CompactlySupported

namespace TauCeti.UpperHalfPlane

variable {n : ℕ∞}

/-- A test function on `ℍ`, read on `ℍ`, has compact support. -/
private theorem hasCompactSupport_comp_coe (φ : 𝓓^{n}(upperHalfPlaneOpens, ℂ)) :
    HasCompactSupport (φ ∘ ((↑) : ℍ → ℂ)) := by
  have hsub : tsupport φ ⊆ range ((↑) : ℍ → ℂ) := fun w hw ↦
    ⟨⟨w, mem_upperHalfPlaneOpens.mp (φ.tsupport_subset hw)⟩, rfl⟩
  refine HasCompactSupport.intro (K := ((↑) : ℍ → ℂ) ⁻¹' tsupport φ)
    (isOpenEmbedding_coe.isInducing.isCompact_preimage' φ.hasCompactSupport.isCompact hsub)
    fun z hz ↦ image_eq_zero_of_notMem_tsupport (f := φ) (x := (z : ℂ)) hz

/-- **A test function on `ℍ` as a compactly supported continuous function on `ℍ`**: the
restriction `z ↦ φ z` of a test function `φ ∈ 𝓓^{n}(ℍ, ℂ)`, whose support is a compact subset
of the upper half-plane. -/
def restrictTestFunction : 𝓓^{n}(upperHalfPlaneOpens, ℂ) →ₗ[ℂ] C_c(ℍ, ℂ) where
  toFun φ := ⟨⟨φ ∘ (↑), φ.continuous.comp continuous_coe⟩, hasCompactSupport_comp_coe φ⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem restrictTestFunction_apply (φ : 𝓓^{n}(upperHalfPlaneOpens, ℂ)) (z : ℍ) :
    restrictTestFunction φ z = φ z :=
  (rfl)

/-- The restriction of a test function of class `Cⁿ` on `ℍ` is of class `Cⁿ` on `ℍ`: read through
`ofComplex`, it is the test function itself on the upper half-plane. -/
theorem contDiffOn_restrictTestFunction_comp_ofComplex (φ : 𝓓^{n}(upperHalfPlaneOpens, ℂ)) :
    ContDiffOn ℝ n (restrictTestFunction φ ∘ ofComplex) upperHalfPlaneSet :=
  φ.contDiff.contDiffOn.congr fun w hw ↦ by
    simp [ofComplex_apply_of_im_pos (show 0 < w.im from hw)]

/-- The restriction of a smooth test function on `ℍ` is of class `C²` on `ℍ`. -/
private theorem contDiffOn_two_restrictTestFunction_comp_ofComplex
    (φ : 𝓓(upperHalfPlaneOpens, ℂ)) :
    ContDiffOn ℝ 2 (restrictTestFunction φ ∘ ofComplex) upperHalfPlaneSet :=
  (contDiffOn_restrictTestFunction_comp_ofComplex φ).of_le (by simp)

/-- **The hyperbolic Laplacian of a test function on `ℍ`**, as a compactly supported continuous
function on `ℍ`: `Δ φ = -y² (∂ₓ² + ∂ᵧ²) φ` for a smooth `φ` with compact support in `ℍ`. -/
def hyperbolicLaplacianTestFunction : 𝓓(upperHalfPlaneOpens, ℂ) →ₗ[ℂ] C_c(ℍ, ℂ) where
  toFun φ :=
    ⟨⟨hyperbolicLaplacian (restrictTestFunction φ),
      continuous_hyperbolicLaplacian (contDiffOn_two_restrictTestFunction_comp_ofComplex φ)⟩,
      (restrictTestFunction φ).hasCompactSupport.hyperbolicLaplacian⟩
  map_add' φ ψ := by
    ext z
    rw [CompactlySupportedContinuousMap.add_apply]
    simp only [CompactlySupportedContinuousMap.coe_mk, ContinuousMap.coe_mk, map_add,
      CompactlySupportedContinuousMap.coe_add]
    exact hyperbolicLaplacian_add
      ((contDiffOn_two_restrictTestFunction_comp_ofComplex φ).contDiffAt_coe_upperHalfPlane z)
      ((contDiffOn_two_restrictTestFunction_comp_ofComplex ψ).contDiffAt_coe_upperHalfPlane z)
  map_smul' c φ := by
    ext z
    rw [CompactlySupportedContinuousMap.smul_apply]
    simp only [CompactlySupportedContinuousMap.coe_mk, ContinuousMap.coe_mk, map_smul,
      CompactlySupportedContinuousMap.coe_smul, RingHom.id_apply, smul_eq_mul]
    exact hyperbolicLaplacian_const_smul c
      ((contDiffOn_two_restrictTestFunction_comp_ofComplex φ).contDiffAt_coe_upperHalfPlane z)

@[simp]
theorem hyperbolicLaplacianTestFunction_apply (φ : 𝓓(upperHalfPlaneOpens, ℂ)) (z : ℍ) :
    hyperbolicLaplacianTestFunction φ z = hyperbolicLaplacian (restrictTestFunction φ) z :=
  (rfl)

theorem coe_hyperbolicLaplacianTestFunction (φ : 𝓓(upperHalfPlaneOpens, ℂ)) :
    ⇑(hyperbolicLaplacianTestFunction φ) = hyperbolicLaplacian (restrictTestFunction φ) :=
  (rfl)

end TauCeti.UpperHalfPlane

namespace Subgroup

variable (Γ : Subgroup SL(2, ℤ))

/-- **Periodization into `L²(Γ \ ℍ)`**: the `L²` class of the periodization of a compactly
supported continuous function on `ℍ` (`Subgroup.memLp_periodize`). -/
def periodizeLp : C_c(ℍ, ℂ) →ₗ[ℂ] Lp ℂ 2 Γ.quotientVolume where
  toFun h := MemLp.toLp _ (Γ.memLp_periodize h.hasCompactSupport h.continuous 2)
  map_add' h₁ h₂ := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (Filter.EventuallyEq.of_eq
      (periodize_add h₁.hasCompactSupport h₂.hasCompactSupport))
  map_smul' c h := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (Filter.EventuallyEq.of_eq
      (periodize_const_smul c h.hasCompactSupport))

/-- The `L²` class `Subgroup.periodizeLp Γ h` is represented by the periodization of `h`. -/
theorem coeFn_periodizeLp (h : C_c(ℍ, ℂ)) :
    Γ.periodizeLp h =ᵐ[Γ.quotientVolume] Γ.periodize h :=
  MemLp.coeFn_toLp (Γ.memLp_periodize h.hasCompactSupport h.continuous 2)

/-- The `L²` class of the periodization of a compactly supported continuous function vanishes only
if the periodization vanishes everywhere: the periodization is continuous, and the measure of
`Γ \ ℍ` charges every nonempty open set. -/
theorem periodizeLp_eq_zero_iff {h : C_c(ℍ, ℂ)} :
    Γ.periodizeLp h = 0 ↔ Γ.periodize h = 0 := by
  rw [Lp.eq_zero_iff_ae_eq_zero]
  exact ((Γ.coeFn_periodizeLp h).congr_left).trans
    ((continuous_periodize h.hasCompactSupport h.continuous).ae_eq_iff_eq _ continuous_const)

/-- The periodization of a test function on `ℍ` has vanishing hyperbolic Laplacian whenever it
vanishes: if `periodize φ = 0`, then `periodize (Δ φ) = Δ (periodize φ) = 0`. -/
private theorem periodize_hyperbolicLaplacianTestFunction_eq_zero
    {φ : 𝓓(TauCeti.upperHalfPlaneOpens, ℂ)} (hφ : Γ.periodize (restrictTestFunction φ) = 0) :
    Γ.periodize (hyperbolicLaplacianTestFunction φ) = 0 := by
  have hΔ := hyperbolicLaplacian_periodize (Γ := Γ) (restrictTestFunction φ).hasCompactSupport
    (contDiffOn_two_restrictTestFunction_comp_ofComplex φ)
  simp only [hφ, Pi.zero_apply, hyperbolicLaplacian_const] at hΔ
  funext x
  induction x using Quotient.inductionOn with | _ z =>
  exact (congrFun hΔ z).symm

/-- The periodizations of the test functions on `ℍ`, as `L²` classes. -/
private abbrev testLp : 𝓓(TauCeti.upperHalfPlaneOpens, ℂ) →ₗ[ℂ] Lp ℂ 2 Γ.quotientVolume :=
  Γ.periodizeLp ∘ₗ restrictTestFunction

/-- The periodizations of the hyperbolic Laplacians of the test functions on `ℍ`, as `L²`
classes. -/
private abbrev laplacianLp : 𝓓(TauCeti.upperHalfPlaneOpens, ℂ) →ₗ[ℂ] Lp ℂ 2 Γ.quotientVolume :=
  Γ.periodizeLp ∘ₗ hyperbolicLaplacianTestFunction

private theorem ker_testLp_le_ker_laplacianLp :
    LinearMap.ker (testLp Γ) ≤ LinearMap.ker (laplacianLp Γ) := fun φ hφ ↦ by
  rw [LinearMap.mem_ker, LinearMap.comp_apply, periodizeLp_eq_zero_iff] at hφ ⊢
  exact Γ.periodize_hyperbolicLaplacianTestFunction_eq_zero hφ

/-- **The hyperbolic Laplacian of `Γ \ ℍ` on periodized test functions.** The partial linear
operator on `L²(Γ \ ℍ, μ_Γ)` whose domain consists of the periodizations of the test functions
`φ ∈ 𝓓(ℍ, ℂ)`, sending the periodization of `φ` to the periodization of its hyperbolic Laplacian
`Δ φ = -y² (∂ₓ² + ∂ᵧ²) φ` (`Subgroup.periodizedLaplacian_apply`). It is well defined because a
periodization vanishing almost everywhere vanishes identically, and then so does its Laplacian. -/
def periodizedLaplacian : Lp ℂ 2 Γ.quotientVolume →ₗ.[ℂ] Lp ℂ 2 Γ.quotientVolume where
  domain := LinearMap.range (testLp Γ)
  toFun := (LinearMap.ker (testLp Γ)).liftQ (laplacianLp Γ) (ker_testLp_le_ker_laplacianLp Γ) ∘ₗ
    (testLp Γ).quotKerEquivRange.symm.toLinearMap

/-- The domain of `Subgroup.periodizedLaplacian Γ` consists of the periodizations of the test
functions on `ℍ`. -/
theorem mem_domain_periodizedLaplacian_iff {u : Lp ℂ 2 Γ.quotientVolume} :
    u ∈ Γ.periodizedLaplacian.domain ↔
      ∃ φ : 𝓓(TauCeti.upperHalfPlaneOpens, ℂ), Γ.periodizeLp (restrictTestFunction φ) = u :=
  Iff.rfl

/-- The periodization of a test function on `ℍ` lies in the domain of
`Subgroup.periodizedLaplacian Γ`. -/
theorem periodizeLp_restrictTestFunction_mem_domain (φ : 𝓓(TauCeti.upperHalfPlaneOpens, ℂ)) :
    Γ.periodizeLp (restrictTestFunction φ) ∈ Γ.periodizedLaplacian.domain :=
  ⟨φ, rfl⟩

/-- **The action of `Subgroup.periodizedLaplacian Γ`**: on the periodization of a test function
`φ` on `ℍ` it is the periodization of `Δ φ`. -/
@[simp]
theorem periodizedLaplacian_apply (φ : 𝓓(TauCeti.upperHalfPlaneOpens, ℂ)) :
    Γ.periodizedLaplacian ⟨_, Γ.periodizeLp_restrictTestFunction_mem_domain φ⟩ =
      Γ.periodizeLp (hyperbolicLaplacianTestFunction φ) := by
  -- the operator is defined by its underlying linear map on the domain, which `change` exposes
  change (LinearMap.ker (testLp Γ)).liftQ (laplacianLp Γ) (ker_testLp_le_ker_laplacianLp Γ)
    ((testLp Γ).quotKerEquivRange.symm ⟨testLp Γ φ, LinearMap.mem_range_self _ φ⟩) = _
  rw [LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply, Submodule.liftQ_apply,
    LinearMap.comp_apply]

/-- Every vector of the domain of `Subgroup.periodizedLaplacian Γ` is the periodization of a test
function, on which the operator acts by `Subgroup.periodizedLaplacian_apply`. -/
theorem exists_periodizedLaplacian_eq (u : Γ.periodizedLaplacian.domain) :
    ∃ φ : 𝓓(TauCeti.upperHalfPlaneOpens, ℂ), Γ.periodizeLp (restrictTestFunction φ) = u ∧
      Γ.periodizedLaplacian u = Γ.periodizeLp (hyperbolicLaplacianTestFunction φ) := by
  obtain ⟨u, φ, rfl⟩ := u
  exact ⟨φ, rfl, Γ.periodizedLaplacian_apply φ⟩

/-- The `L²` inner product of two periodizations is the integral over `Γ \ ℍ` of the product of the
second with the conjugate of the first. -/
theorem inner_periodizeLp (h₁ h₂ : C_c(ℍ, ℂ)) :
    ⟪Γ.periodizeLp h₁, Γ.periodizeLp h₂⟫_ℂ =
      ∫ x, Γ.periodize h₂ x * conj (Γ.periodize h₁ x) ∂Γ.quotientVolume := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Γ.coeFn_periodizeLp h₁, Γ.coeFn_periodizeLp h₂] with x hx₁ hx₂
  rw [hx₁, hx₂, RCLike.inner_apply]

/-- **The hyperbolic Laplacian of `Γ \ ℍ` is symmetric on periodized test functions**:
`⟪Δ u, v⟫ = ⟪u, Δ v⟫` on the domain of `Subgroup.periodizedLaplacian Γ`. -/
theorem isFormalAdjoint_periodizedLaplacian :
    Γ.periodizedLaplacian.IsFormalAdjoint Γ.periodizedLaplacian := by
  intro u v
  obtain ⟨φ, hφ, hu⟩ := Γ.exists_periodizedLaplacian_eq u
  obtain ⟨ψ, hψ, hv⟩ := Γ.exists_periodizedLaplacian_eq v
  have hCφ := contDiffOn_two_restrictTestFunction_comp_ofComplex φ
  have hCψ := contDiffOn_two_restrictTestFunction_comp_ofComplex ψ
  rw [hu, hv, ← hφ, ← hψ, inner_periodizeLp, inner_periodizeLp]
  exact (integral_periodize_hyperbolicLaplacian_mul_conj_eq_integral_mul_conj_periodize Γ
    (restrictTestFunction ψ).hasCompactSupport hCψ (restrictTestFunction φ).hasCompactSupport
      hCφ).symm

/-- **The energy identity in `L²(Γ \ ℍ)`.** For a test function `φ` on `ℍ` with periodization
`u`, and any fundamental domain `s` of the effective image of `Γ`, the quadratic form `⟪Δ u, u⟫`
is the Dirichlet energy `∫_s (|∂ₓ u|² + |∂ᵧ u|²) dx dy = ∫_s y² (|∂ₓ u|² + |∂ᵧ u|²) dμ` of the
lift of `u` to `ℍ` over `s`. -/
theorem inner_periodizedLaplacian_self (φ : 𝓓(TauCeti.upperHalfPlaneOpens, ℂ)) {s : Set ℍ}
    (hs : IsFundamentalDomain (Γ.map sl2zToPSL2R) s) :
    ⟪Γ.periodizedLaplacian ⟨_, Γ.periodizeLp_restrictTestFunction_mem_domain φ⟩,
        Γ.periodizeLp (restrictTestFunction φ)⟫_ℂ =
      ((∫ z in s, z.im ^ 2 *
        (‖fderiv ℝ ((fun z ↦ Γ.periodize (restrictTestFunction φ)
          (Quotient.mk (orbitRel Γ ℍ) z)) ∘ ofComplex) z 1‖ ^ 2 +
          ‖fderiv ℝ ((fun z ↦ Γ.periodize (restrictTestFunction φ)
            (Quotient.mk (orbitRel Γ ℍ) z)) ∘ ofComplex) z I‖ ^ 2) : ℝ) : ℂ) := by
  rw [periodizedLaplacian_apply, inner_periodizeLp, ← Complex.conj_ofReal,
    ← integral_periodize_hyperbolicLaplacian_mul_conj_self
      (restrictTestFunction φ).hasCompactSupport
      (contDiffOn_two_restrictTestFunction_comp_ofComplex φ) hs,
    ← integral_conj, coe_hyperbolicLaplacianTestFunction]
  simp_rw [map_mul, Complex.conj_conj, mul_comm]

/-- **The hyperbolic Laplacian of `Γ \ ℍ` is nonnegative on periodized test functions**:
`0 ≤ re ⟪Δ u, u⟫` on the domain of `Subgroup.periodizedLaplacian Γ`. -/
theorem re_inner_periodizedLaplacian_self_nonneg (u : Γ.periodizedLaplacian.domain) :
    0 ≤ RCLike.re ⟪Γ.periodizedLaplacian u, (u : Lp ℂ 2 Γ.quotientVolume)⟫_ℂ := by
  obtain ⟨s, -, -, hs⟩ := exists_isFundamentalDomain (Γ.map sl2zToPSL2R)
  obtain ⟨φ, hφ, hu⟩ := Γ.exists_periodizedLaplacian_eq u
  rw [hu, ← hφ, ← Γ.periodizedLaplacian_apply φ, Γ.inner_periodizedLaplacian_self φ hs,
    RCLike.re_to_complex, Complex.ofReal_re]
  exact integral_nonneg fun z ↦ by positivity

/-- **The hyperbolic Laplacian of `Γ \ ℍ` on periodized test functions is symmetric and bounded
below by `0`**, the hypothesis of the Friedrichs construction
`LinearPMap.friedrichsExtension`. -/
theorem isSymmetricBoundedBelow_periodizedLaplacian :
    Γ.periodizedLaplacian.IsSymmetricBoundedBelow 0 where
  isFormalAdjoint := Γ.isFormalAdjoint_periodizedLaplacian
  mul_norm_sq_le_re_inner u := by
    rw [zero_mul]
    exact Γ.re_inner_periodizedLaplacian_self_nonneg u

end Subgroup
