/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.ModularForms.CongruenceSubgroups.Periodization
public import TauCeti.Analysis.Complex.UpperHalfPlane.Laplacian.TestFunction
public import TauCeti.NumberTheory.ModularForms.AutomorphicGreen.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Laplacian.PointPair.FundamentalSolution
import TauCeti.Analysis.SpecialFunctions.Hyperbolic.Pow
import TauCeti.MeasureTheory.Integral.DominatedConvergence

/-!
# The point source of the automorphic Green function of level `N`

For `1 < re s` the automorphic Green function `G_{N,s}(z, w) = ∑_γ g_s(z, γ w)` of level `N`
(`TauCeti.UpperHalfPlane.automorphicGreen`) is an eigenfunction of the hyperbolic Laplacian
`Δ = -y² (∂ₓ² + ∂ᵧ²)` with eigenvalue `s (1 - s)` off the orbit `Γ₀(N) z`. This file computes its
source on the orbit. On the quotient `Γ₀(N) \ ℍ` with the hyperbolic measure `μ_N`, in the sense of
distributions,

`(Δ - s (1 - s)) G_{N,s}(z, ·) = -4π δ_{Γ₀(N) z}`.

The test functions are the periodizations `u(Γ₀(N) w) = ∑_γ φ(γ w)` of smooth functions `φ` with
compact support in `ℍ`, the smooth functions of compact support of the orbifold `Γ₀(N) \ ℍ`. For
them `Δ u` is the periodization of `Δ φ` (`Subgroup.hyperbolicLaplacian_periodize`), and the
statement is

`∫ G_{N,s}(z, w) (Δ u - s (1 - s) u)(w) dμ_N(w) = -4π u(z)`.

The point `z` may be elliptic; the orders of the stabilizers are accounted for by the orbit sum
`u(z)`. This is the identity that a kernel of `-4π (Δ - s (1 - s))⁻¹` satisfies on test functions.

## The argument

The orbit series converges uniformly on compact subsets of `ℍ` after finitely many terms are
removed, with majorant a multiple of the convergent series `∑_γ (cosh d(z, γ w₀)) ^ (-re s)`. The
finitely many remaining terms are locally integrable, their singularities being logarithmic. So
`G_{N,s}(z, ·)` is locally integrable and may be integrated term by term against a continuous
function with compact support. Each term contributes `-4π φ(γ⁻¹ z)` by the source of a single
point-pair invariant
(`TauCeti.UpperHalfPlane.integral_pointPairInvariant_mul_hyperbolicLaplacian_sub`). Unfolding
(`Subgroup.integral_mul_periodize`) passes from `ℍ` to the quotient.

## Main definitions

* `TauCeti.UpperHalfPlane.automorphicGreenQuotient`: `G_{N,s}(z, ·)` as a function on
  `Γ₀(N) \ ℍ`.

## Main results

* `TauCeti.UpperHalfPlane.exists_summable_forall_norm_pointPairInvariant_smul_le`: uniform
  convergence of the Green series on compact sets, up to finitely many terms.
* `TauCeti.UpperHalfPlane.locallyIntegrable_automorphicGreen_right`,
  `TauCeti.UpperHalfPlane.locallyIntegrable_automorphicGreenQuotient`: local integrability of
  `G_{N,s}(z, ·)` on `ℍ` and on `Γ₀(N) \ ℍ`.
* `TauCeti.UpperHalfPlane.hasSum_integral_pointPairInvariant_smul_mul`: termwise integration.
* `TauCeti.UpperHalfPlane.integral_automorphicGreen_mul_hyperbolicLaplacian_sub`: the point sources
  of `G_{N,s}(z, ·)` on `ℍ`.
* `TauCeti.UpperHalfPlane.integral_automorphicGreenQuotient_mul_periodize_hyperbolicLaplacian_sub`:
  the point source of `G_{N,s}(z, ·)` on `Γ₀(N) \ ℍ`.

## References

* B. Gross and D. Zagier, *Heegner points and derivatives of L-series*, Invent. Math. 84 (1986),
  Chapter II, §2, (2.10)–(2.13).
* H. Iwaniec, *Spectral Methods of Automorphic Forms*, second edition, Graduate Studies in
  Mathematics 53, American Mathematical Society, 2002, §§1.9 and 5.1 (the automorphic Green
  function, normalized there without the factor `-4π`).
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory MulAction Set Topology
open UpperHalfPlane hiding I
open scoped CompactlySupported Distributions MatrixGroups Real

open TauCeti.CongruenceSubgroup

namespace TauCeti.UpperHalfPlane

variable {N : ℕ} {s : ℂ}

/-! ### Convergence on compact sets -/

/-- **Uniform convergence of the Green series on compact sets.** For `1 < re s` and a compact set
`K ⊆ ℍ`, all but finitely many terms `g_s(z, γ w)` of the Green series are bounded, uniformly in
`w ∈ K`, by the terms of a convergent series. The exceptions are needed because `g_s(z, γ ·)` is
unbounded near `γ⁻¹ z`. -/
theorem exists_summable_forall_norm_pointPairInvariant_smul_le (N : ℕ) (hs : 1 < s.re) (z : ℍ)
    {K : Set ℍ} (hK : IsCompact K) :
    ∃ a : Gamma0Projective N → ℝ, Summable a ∧
      ∀ᶠ γ : Gamma0Projective N in cofinite, ∀ w ∈ K,
        ‖pointPairInvariant s z ((γ : PSL(2, ℤ)) • w)‖ ≤ a γ := by
  have hν : -1 < (s - 1).re := by simp; linarith
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall z
  obtain ⟨C, hC0, hC⟩ := (Complex.isBigO_legendreQ_rpow_Ici hν (Real.one_lt_cosh.2 one_ne_zero)
    ).exists_pos
  rw [isBigOWith_principal] at hC
  refine ⟨fun γ ↦ 2 * (C * (Real.exp (s.re * R) *
    Real.cosh (dist z ((γ : PSL(2, ℤ)) • z)) ^ (-s.re))),
    (((summable_cosh_dist_smul_rpow_neg N z z hs).mul_left _).mul_left _).mul_left _, ?_⟩
  -- Off the finite set where `d(z, γ z) ≤ R + 1`, the points `γ w` are at distance `≥ 1` from `z`.
  filter_upwards [(finite_setOf_dist_smul_le N z z (R + 1)).compl_mem_cofinite] with γ hγ w hw
  have hγ' : R + 1 < dist z ((γ : PSL(2, ℤ)) • z) := not_le.1 hγ
  have hw' : dist ((γ : PSL(2, ℤ)) • w) ((γ : PSL(2, ℤ)) • z) ≤ R := by
    rw [dist_smul]
    exact hR hw
  have hone : 1 ≤ dist z ((γ : PSL(2, ℤ)) • w) := by
    linarith [dist_triangle z ((γ : PSL(2, ℤ)) • w) ((γ : PSL(2, ℤ)) • z)]
  have hQ := hC (Real.cosh (dist z ((γ : PSL(2, ℤ)) • w))) <| mem_Ici.2 <| by
    rwa [Real.cosh_le_cosh, abs_one, abs_of_nonneg dist_nonneg]
  rw [Real.norm_of_nonneg (by positivity), Complex.sub_re, Complex.one_re, sub_add_cancel] at hQ
  have hexp := Real.cosh_dist_rpow_le_exp_mul_cosh_dist_rpow ((γ : PSL(2, ℤ)) • w)
    ((γ : PSL(2, ℤ)) • z) z (-s.re)
  rw [abs_neg, abs_of_pos (by linarith), dist_comm _ z, dist_comm _ z] at hexp
  rw [pointPairInvariant_def, norm_mul, norm_neg, Complex.norm_two]
  gcongr
  refine hQ.trans ?_
  gcongr
  refine hexp.trans ?_
  gcongr

/-- The terms of the Green series are locally integrable. -/
private theorem locallyIntegrable_pointPairInvariant_smul (hs : 0 < s.re) (z : ℍ)
    (γ : PSL(2, ℤ)) : LocallyIntegrable fun w ↦ pointPairInvariant s z (γ • w) := by
  simp_rw [pointPairInvariant_smul_right]
  exact locallyIntegrable_pointPairInvariant_right hs _

/-- The integrals of the absolute values of the terms of the Green series over a compact set
converge. -/
private theorem summable_setIntegral_norm_pointPairInvariant_smul (N : ℕ) (hs : 1 < s.re) (z : ℍ)
    {K : Set ℍ} (hK : IsCompact K) :
    Summable fun γ : Gamma0Projective N ↦
      ∫ w in K, ‖pointPairInvariant s z ((γ : PSL(2, ℤ)) • w)‖ := by
  obtain ⟨a, ha, hle⟩ := exists_summable_forall_norm_pointPairInvariant_smul_le N hs z hK
  refine (ha.mul_right (volume.real K)).of_norm_bounded_eventually (hle.mono fun γ hγ ↦ ?_)
  exact norm_setIntegral_le_of_norm_le_const hK.measure_lt_top fun w hw ↦ by
    simpa only [norm_norm] using hγ w hw

/-- **The automorphic Green function is locally integrable** in its second variable, for
`1 < re s`. -/
theorem locallyIntegrable_automorphicGreen_right (N : ℕ) (hs : 1 < s.re) (z : ℍ) :
    LocallyIntegrable (automorphicGreen N s z) :=
  locallyIntegrable_iff.2 fun _ hK ↦ integrable_of_hasSum_of_summable_integral_norm
    (fun γ : Gamma0Projective N ↦
      (locallyIntegrable_pointPairInvariant_smul (by linarith) z γ).integrableOn_isCompact hK)
    (summable_setIntegral_norm_pointPairInvariant_smul N hs z hK)
    (ae_of_all _ fun w ↦ hasSum_automorphicGreen N hs z w)

/-- The automorphic Green function is locally integrable in its first variable, for `1 < re s`. -/
theorem locallyIntegrable_automorphicGreen_left (N : ℕ) (hs : 1 < s.re) (w : ℍ) :
    LocallyIntegrable fun z ↦ automorphicGreen N s z w := by
  simpa only [automorphicGreen_comm N s _ w] using locallyIntegrable_automorphicGreen_right N hs w

/-! ### The point sources on `ℍ` -/

/-- **Termwise integration of the Green series.** For `1 < re s`, the automorphic Green function may
be integrated term by term against a continuous function with compact support. -/
theorem hasSum_integral_pointPairInvariant_smul_mul (N : ℕ) (hs : 1 < s.re) (z : ℍ) {h : ℍ → ℂ}
    (hh : HasCompactSupport h) (hc : Continuous h) :
    HasSum (fun γ : Gamma0Projective N ↦ ∫ w, pointPairInvariant s z ((γ : PSL(2, ℤ)) • w) * h w)
      (∫ w, automorphicGreen N s z w * h w) := by
  have hint (γ : Gamma0Projective N) :
      Integrable fun w ↦ pointPairInvariant s z ((γ : PSL(2, ℤ)) • w) * h w := by
    simpa only [smul_eq_mul] using (locallyIntegrable_pointPairInvariant_smul (by linarith) z
      γ).integrable_smul_right_of_hasCompactSupport hc hh
  obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support hh
  have hK : IsCompact (tsupport h) := hh
  have hsum : Summable fun γ : Gamma0Projective N ↦
      ∫ w, ‖pointPairInvariant s z ((γ : PSL(2, ℤ)) • w) * h w‖ := by
    refine ((summable_setIntegral_norm_pointPairInvariant_smul N hs z hK).mul_right C)
      |>.of_nonneg_of_le (fun γ ↦ integral_nonneg fun w ↦ norm_nonneg _) fun γ ↦ ?_
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport h) fun w hw ↦ by
      simp [image_eq_zero_of_notMem_tsupport hw], ← integral_mul_const]
    refine integral_mono (hint γ).norm.integrableOn (((locallyIntegrable_pointPairInvariant_smul
      (by linarith) z γ).integrableOn_isCompact hK).norm.mul_const C) fun w ↦ ?_
    simp only [norm_mul]
    gcongr
    exact hC w
  have key := hasSum_integral_of_summable_integral_norm hint hsum
  simpa only [tsum_mul_right, ← automorphicGreen_def] using key

/-- `Δ φ - s (1 - s) φ` for a test function `φ`, as a compactly supported continuous function. -/
private def shiftedLaplacian (s : ℂ) (φ : 𝓓(upperHalfPlaneOpens, ℂ)) : C_c(ℍ, ℂ) :=
  hyperbolicLaplacianTestFunction φ - (s * (1 - s)) • restrictTestFunction φ

private theorem shiftedLaplacian_apply (s : ℂ) (φ : 𝓓(upperHalfPlaneOpens, ℂ)) (w : ℍ) :
    shiftedLaplacian s φ w =
      hyperbolicLaplacian (restrictTestFunction φ) w - s * (1 - s) * φ w := by
  simp [shiftedLaplacian]

/-- **The point sources of the automorphic Green function on `ℍ`.** For `1 < re s` and a smooth
function `φ` with compact support in `ℍ`,
`∫ G_{N,s}(z, w) (Δ φ - s (1 - s) φ)(w) dμ(w) = -4π ∑_{γ ∈ Γ₀(N) / {±1}} φ(γ z)`: in the sense of
distributions, `(Δ - s (1 - s)) G_{N,s}(z, ·) = -4π ∑_γ δ_{γ z}`. -/
theorem integral_automorphicGreen_mul_hyperbolicLaplacian_sub (N : ℕ) (hs : 1 < s.re) (z : ℍ)
    (φ : 𝓓(upperHalfPlaneOpens, ℂ)) :
    ∫ w, automorphicGreen N s z w *
        (hyperbolicLaplacian (restrictTestFunction φ) w - s * (1 - s) * φ w) =
      -4 * π * ∑' γ : Gamma0Projective N, φ ((γ : PSL(2, ℤ)) • z : ℍ) := by
  have hsum := hasSum_integral_pointPairInvariant_smul_mul N hs z
    (shiftedLaplacian s φ).hasCompactSupport (shiftedLaplacian s φ).continuous
  simp_rw [pointPairInvariant_smul_right, shiftedLaplacian_apply,
    integral_pointPairInvariant_mul_hyperbolicLaplacian_sub (by linarith : 0 < s.re)] at hsum
  rw [← hsum.tsum_eq, tsum_mul_left, ← (Equiv.inv (Gamma0Projective N)).tsum_eq]
  simp

/-! ### The point source on `Γ₀(N) \ ℍ` -/

/-- **The automorphic Green function on the quotient**: for `z : ℍ`, the function
`Γ₀(N) w ↦ G_{N,s}(z, w)` on `Γ₀(N) \ ℍ`, well defined since `G_{N,s}(z, ·)` is invariant under
`Γ₀(N)` (`TauCeti.UpperHalfPlane.automorphicGreen_smul_right`). -/
def automorphicGreenQuotient (N : ℕ) (s : ℂ) (z : ℍ) :
    orbitRel.Quotient (CongruenceSubgroup.Gamma0 N) ℍ → ℂ :=
  Quotient.lift (automorphicGreen N s z) <| by
    rintro _ w ⟨γ, rfl⟩
    exact automorphicGreen_smul_right γ.property s z w

@[simp]
theorem automorphicGreenQuotient_mk (N : ℕ) (s : ℂ) (z w : ℍ) :
    automorphicGreenQuotient N s z (Quotient.mk _ w) = automorphicGreen N s z w :=
  (rfl)

/-- **The automorphic Green function is locally integrable on `Γ₀(N) \ ℍ`** for the hyperbolic
measure, for `1 < re s`. -/
theorem locallyIntegrable_automorphicGreenQuotient (N : ℕ) (hs : 1 < s.re) (z : ℍ) :
    LocallyIntegrable (automorphicGreenQuotient N s z)
      (CongruenceSubgroup.Gamma0 N).quotientVolume :=
  Subgroup.locallyIntegrable_of_comp_quotientMk _
    (locallyIntegrable_automorphicGreen_right N hs z)

/-- **The point source of the automorphic Green function on `Γ₀(N) \ ℍ`.** Let `1 < re s`, let `φ`
be a smooth function with compact support in `ℍ`, and let `u` be its periodization to `Γ₀(N) \ ℍ`,
so that `Δ u` is the periodization of `Δ φ`. Then
`∫ G_{N,s}(z, w) (Δ u - s (1 - s) u)(w) dμ_N(w) = -4π u(z)` for the hyperbolic measure `μ_N` of
`Γ₀(N) \ ℍ`: in the sense of distributions, `(Δ - s (1 - s)) G_{N,s}(z, ·) = -4π δ_{Γ₀(N) z}`. -/
theorem integral_automorphicGreenQuotient_mul_periodize_hyperbolicLaplacian_sub (N : ℕ)
    (hs : 1 < s.re) (z : ℍ) (φ : 𝓓(upperHalfPlaneOpens, ℂ)) :
    ∫ x, automorphicGreenQuotient N s z x *
        ((CongruenceSubgroup.Gamma0 N).periodize
            (hyperbolicLaplacian (restrictTestFunction φ)) x -
          s * (1 - s) * (CongruenceSubgroup.Gamma0 N).periodize (restrictTestFunction φ) x)
        ∂(CongruenceSubgroup.Gamma0 N).quotientVolume =
      -4 * π * (CongruenceSubgroup.Gamma0 N).periodize (restrictTestFunction φ)
        (Quotient.mk _ z) := by
  have hφ := (restrictTestFunction φ).hasCompactSupport
  have hsmul : HasCompactSupport ((-(s * (1 - s))) • ⇑(restrictTestFunction φ)) :=
    ((-(s * (1 - s))) • restrictTestFunction φ).hasCompactSupport
  have hψ : ⇑(shiftedLaplacian s φ) = hyperbolicLaplacian (restrictTestFunction φ) +
      (-(s * (1 - s))) • ⇑(restrictTestFunction φ) := by
    ext w
    simp [shiftedLaplacian_apply, sub_eq_add_neg]
  have hper (x) : (CongruenceSubgroup.Gamma0 N).periodize (shiftedLaplacian s φ) x =
      (CongruenceSubgroup.Gamma0 N).periodize (hyperbolicLaplacian (restrictTestFunction φ)) x -
        s * (1 - s) * (CongruenceSubgroup.Gamma0 N).periodize (restrictTestFunction φ) x := by
    rw [hψ, Subgroup.periodize_add hφ.hyperbolicLaplacian hsmul,
      Subgroup.periodize_const_smul _ hφ]
    simp [sub_eq_add_neg]
  simp_rw [← hper]
  rw [Subgroup.integral_mul_periodize _ (locallyIntegrable_automorphicGreenQuotient N hs z)
    (shiftedLaplacian s φ).hasCompactSupport (shiftedLaplacian s φ).continuous,
    periodize_Gamma0_mk]
  simp only [automorphicGreenQuotient_mk, restrictTestFunction_apply, shiftedLaplacian_apply,
    integral_automorphicGreen_mul_hyperbolicLaplacian_sub N hs z φ]

end TauCeti.UpperHalfPlane
