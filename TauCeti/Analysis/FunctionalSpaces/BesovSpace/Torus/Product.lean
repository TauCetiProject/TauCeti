/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Torus.Duality
public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Torus.Multiplication
public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Torus.Paraproduct
public import TauCeti.Analysis.FunctionalSpaces.TimeWeighted
import Mathlib.Analysis.Normed.Group.Tannery
import TauCeti.Analysis.Fourier.Torus.FourierCoeff
import TauCeti.Analysis.Fourier.Torus.ProductSpectrum
import TauCeti.Analysis.Fourier.Torus.Uniqueness

/-!
# The product of periodic Besov elements of negative and positive regularity

Let `α < 0 < β` with `α + β > 0`, and let `1/r = 1/p₁ + 1/p₂`. This file defines the product
`u v ∈ B^α_{r,q₁}(𝕋ᵈ)` of `u ∈ B^α_{p₁,q₁}(𝕋ᵈ)` and `v ∈ B^β_{p₂,q₂}(𝕋ᵈ)`, where `u` need not be a
function, and proves `‖u v‖ ≤ C ‖u‖ ‖v‖` with `C` independent of the exponents. For
`p₁ = p₂ = r = q₁ = q₂ = ∞` this is the product `𝒞^α(𝕋ᵈ) × 𝒞^β(𝕋ᵈ) → 𝒞^α(𝕋ᵈ)` on the
Hölder–Zygmund scale `𝒞^s = B^s_{∞,∞}`, which gives a meaning to the products of distributions and
functions in singular stochastic equations on the torus. It is the periodic counterpart of
`TauCeti.BesovSpace.smulL` on `ℝᵈ`.

The product is Bony's decomposition `T_u v + T_v u + R(u, v)`. The first and the last term lie in
`B^{α+β}_{r,q₁}(𝕋ᵈ)`, since `α < 0` and `α + β > 0`, and `T_v u` lies in `B^α_{r,q₁}(𝕋ᵈ)` since `v`
is a function in `L^{p₂}(𝕋ᵈ)`. The decomposition depends on a smooth cutoff function `χ` and a gap
`N`, but the product does not: for every smooth dyadic partition `ψ`, it is the limit of the
products `S_M u · S_M v` of the low-frequency cut-offs `S_M = ∑_{k < M} ψₖ(D)`. On Fourier
coefficients the product is the convolution `(u v)(n) = ∑ₘ u(m) v(n - m)` whenever this series
converges absolutely, and if `u` is a function in `L^{p₃}(𝕋ᵈ)` with `1/p₃ + 1/p₂ ≤ 1`, the product
is the pointwise product.

## Main declarations

* `TauCeti.UnitAddTorus.BesovSpace.smulL`: the product, as a continuous bilinear map.
* `TauCeti.UnitAddTorus.BesovSpace.tendsto_mFourierCoeff_lowPassLp_smul_lowPassLp` and
  `TauCeti.UnitAddTorus.BesovSpace.smulL_eq_iff`: the product is the limit of `S_M u · S_M v`, and
  is characterized by it, for the cut-offs of the bump function that defines the Besov spaces.
* `TauCeti.UnitAddTorus.BesovSpace.tendsto_mFourierCoeff_dyadicLowPassLp_smul_dyadicLowPassLp` and
  `TauCeti.UnitAddTorus.BesovSpace.smulL_eq_iff_of_isDyadicPartition`: the same for the cut-offs of
  an arbitrary smooth dyadic partition.
* `TauCeti.UnitAddTorus.BesovSpace.smulL_bumpEquiv`: the product does not depend on the bump
  function that defines the Besov spaces.
* `TauCeti.UnitAddTorus.BesovSpace.smulL_eq_paraproductNegCLM_add`: Bony's decomposition of the
  product, for every smooth cutoff function and every admissible gap `N`.
* `TauCeti.UnitAddTorus.BesovSpace.exists_norm_smulL_le`: the operator norm is bounded uniformly in
  the exponents.
* `TauCeti.UnitAddTorus.BesovSpace.hasSum_coeff_smulL`: the convolution formula, with the products
  by monomials (`TauCeti.UnitAddTorus.BesovSpace.coeff_smulL_monomial_left`,
  `TauCeti.UnitAddTorus.BesovSpace.coeff_smulL_monomial_right`) and by smooth functions
  (`TauCeti.UnitAddTorus.BesovSpace.coeff_smulL_eq_coeff_smulLeftCLM`) as special cases.
* `TauCeti.UnitAddTorus.BesovSpace.coeff_smulL_eq_mFourierCoeff_lpSMul`: if `u` is a function in
  `L^{p₃}(𝕋ᵈ)` with `1/p₃ + 1/p₂ ≤ 1`, the product `u v` is the pointwise product.
* `TauCeti.UnitAddTorus.BesovSpace.exists_norm_timeWeighted_bilinear_smulL_apply_apply_le`: the
  product of time-weighted continuous functions with values in the two spaces.

## References

* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011, Section 2.8.
* G. Da Prato and A. Debussche, *Strong solutions to the stochastic quantization equations*, Ann.
  Probab. **31** (2003), 1900–1916.
* J.-C. Mourrat and H. Weber, *Global well-posedness of the dynamic `Φ⁴` model in the plane*, Ann.
  Probab. **45** (2017), 2398–2476.
-/

public section

noncomputable section

open Filter MeasureTheory Topology
open scoped ENNReal FourierTransform

namespace TauCeti.UnitAddTorus.BesovSpace

open _root_.UnitAddTorus

variable {d : Type*} [Fintype d]

-- The periodic Besov spaces live on `Lᵖ` for the product of the Haar probability measures on the
-- circle factors, the volume this scope gives; use it here as well.
open scoped TauCeti.UnitAddTorus.Haar

variable {φ : ContDiffBump (0 : EuclideanSpace ℝ d)} {α β : ℝ} {p₁ p₂ r q₁ q₂ : ℝ≥0∞}
  [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ r)] [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)]
  [p₁.HolderTriple p₂ r] {ψ : ℕ → EuclideanSpace ℝ d → ℝ} {χ : EuclideanSpace ℝ d → ℝ} {ρ R : ℝ}

/-! ### Construction of the product -/

variable (r) in
/-- The sum `T_u v + T_v u + R(u, v)` of Bony's decomposition with gap `N`, for the dyadic partition
of a cutoff function. -/
private def bonySum (h : IsDyadicTelescope χ ρ R ψ) {N : ℕ} (hN : R ≤ 2 ^ N * ρ) (hα : α < 0)
    (hαβ : 0 < α + β) :
    BesovSpace φ α p₁ q₁ →L[ℂ] BesovSpace φ β p₂ q₂ →L[ℂ] BesovSpace φ α r q₁ :=
  haveI : p₂.HolderTriple p₁ r := .symm
  let ι : BesovSpace φ (α + β) r q₁ →L[ℂ] BesovSpace φ α r q₁ :=
    inclusion φ r (by linarith) le_rfl
  let κ : BesovSpace φ β p₂ q₂ →L[ℂ] BesovSpace φ β p₂ ∞ := inclusion φ p₂ le_rfl le_top
  let T : BesovSpace φ α p₁ q₁ →L[ℂ] BesovSpace φ β p₂ ∞ →L[ℂ] BesovSpace φ (α + β) r q₁ :=
    paraproductNegCLM r q₁ h hN hα
  let T' : Lp ℂ p₂ (volume : Measure (UnitAddTorus d)) →L[ℂ] BesovSpace φ α p₁ q₁ →L[ℂ]
    BesovSpace φ α r q₁ := paraproductLpCLM r h hN
  let S : BesovSpace φ α p₁ q₁ →L[ℂ] BesovSpace φ β p₂ ∞ →L[ℂ] BesovSpace φ (α + β) r q₁ :=
    resonantCLM r q₁ h.isDyadicPartition.toIsDyadicFamily N hαβ
  ((ContinuousLinearMap.compL ℂ _ _ _ ι).comp T).bilinearComp (.id ℂ _) κ +
    (T'.comp (toLpCLM φ p₂ q₂ (by linarith))).flip +
    ((ContinuousLinearMap.compL ℂ _ _ _ ι).comp S).bilinearComp (.id ℂ _) κ

private theorem bonySum_apply [p₂.HolderTriple p₁ r] (h : IsDyadicTelescope χ ρ R ψ) {N : ℕ}
    (hN : R ≤ 2 ^ N * ρ) (hα : α < 0) (hαβ : 0 < α + β) (u : BesovSpace φ α p₁ q₁)
    (v : BesovSpace φ β p₂ q₂) :
    bonySum r h hN hα hαβ u v =
      inclusion φ r (by linarith) le_rfl
          (paraproductNegCLM r q₁ h hN hα u (inclusion φ p₂ le_rfl le_top v)) +
        paraproductLpCLM r h hN (toLpCLM φ p₂ q₂ (by linarith) v) u +
        inclusion φ r (by linarith) le_rfl
          (resonantCLM r q₁ h.isDyadicPartition.toIsDyadicFamily N hαβ u
            (inclusion φ p₂ le_rfl le_top v)) :=
  (rfl)

private theorem tendsto_bonySum (h : IsDyadicTelescope χ ρ R ψ) {N : ℕ} (hN : R ≤ 2 ^ N * ρ)
    (hα : α < 0) (hαβ : 0 < α + β) (u : BesovSpace φ α p₁ q₁) (v : BesovSpace φ β p₂ q₂)
    (n : d → ℤ) :
    Tendsto (fun M ↦ mFourierCoeff
      (dyadicLowPassLp h.isDyadicPartition.toIsDyadicFamily p₁ M u.coeff •
        dyadicLowPassLp h.isDyadicPartition.toIsDyadicFamily p₂ M v.coeff :
      Lp ℂ r (volume : Measure (UnitAddTorus d))) n) atTop
      (𝓝 ((bonySum r h hN hα hαβ u v).coeff n)) := by
  have : p₂.HolderTriple p₁ r := .symm
  have hβ : 0 < β := by linarith
  set v' : BesovSpace φ β p₂ ∞ := inclusion φ p₂ le_rfl le_top v
  have hv' : v'.coeff = v.coeff := coeff_inclusion ..
  have h₁ := (Pi.hasSum.1 (hasSum_paraproductNegCLM (r := r) (q := q₁) h hN hα u v')
    n).tendsto_sum_nat
  have h₂ := (Pi.hasSum.1 (hasSum_paraproductLpCLM (r := r) h hN (toLpCLM φ p₂ q₂ hβ v) u)
    n).tendsto_sum_nat
  have h₃ := tendsto_mFourierCoeff_sum_resonantCLM (r := r) (q := q₁)
    h.isDyadicPartition.toIsDyadicFamily N hαβ u v' n
  rw [mFourierCoeff_toLpCLM] at h₂
  rw [hv'] at h₁ h₃
  rw [bonySum_apply, coeff_add, coeff_add, coeff_inclusion, coeff_inclusion]
  refine ((h₁.add h₂).add h₃).congr fun M ↦ ?_
  rw [dyadicLowPassLp_smul_dyadicLowPassLp _ N]
  simp only [← mFourierCoeffCLM_apply, map_add, map_sum, Lp.lpSMul_comm (dyadicLowPassLp _ p₂ _ _)]

variable (r) in
/-- **The product of periodic Besov elements of negative and positive regularity.** Let
`α < 0 < α + β` and `1/r = 1/p₁ + 1/p₂`. For `u ∈ B^α_{p₁,q₁}(𝕋ᵈ)` and `v ∈ B^β_{p₂,q₂}(𝕋ᵈ)`, the
product `u v ∈ B^α_{r,q₁}(𝕋ᵈ)` is the coefficientwise limit of the products `S_M u · S_M v` of the
low-frequency cut-offs
(`TauCeti.UnitAddTorus.BesovSpace.tendsto_mFourierCoeff_lowPassLp_smul_lowPassLp`), and
`(u, v) ↦ u v` is a continuous bilinear map. For `p₁ = p₂ = r = q₁ = q₂ = ∞` this is the product
`𝒞^α(𝕋ᵈ) × 𝒞^β(𝕋ᵈ) → 𝒞^α(𝕋ᵈ)` on the Hölder–Zygmund scale. -/
def smulL (hα : α < 0) (hαβ : 0 < α + β) :
    BesovSpace φ α p₁ q₁ →L[ℂ] BesovSpace φ β p₂ q₂ →L[ℂ] BesovSpace φ α r q₁ :=
  bonySum r φ.isDyadicTelescope_inhomogeneousLittlewoodPaley
    φ.exists_rOut_lt_two_pow_mul_rIn.choose_spec.le hα hαβ

/-- **The product is the limit of the products of the low-frequency cut-offs:** the Fourier
coefficients of `S_M u · S_M v` converge to those of `u v`. -/
theorem tendsto_mFourierCoeff_lowPassLp_smul_lowPassLp (hα : α < 0) (hαβ : 0 < α + β)
    (u : BesovSpace φ α p₁ q₁) (v : BesovSpace φ β p₂ q₂) (n : d → ℤ) :
    Tendsto (fun M ↦ mFourierCoeff (lowPassLp φ p₁ M u.coeff • lowPassLp φ p₂ M v.coeff :
      Lp ℂ r (volume : Measure (UnitAddTorus d))) n) atTop
      (𝓝 ((smulL r hα hαβ u v).coeff n)) := by
  rw [smulL]
  simpa only [dyadicLowPassLp_inhomogeneousLittlewoodPaley] using
    tendsto_bonySum φ.isDyadicTelescope_inhomogeneousLittlewoodPaley _ hα hαβ u v n

variable (φ) in
/-- **The product estimate.** For `α < 0 < α + β` there is `C ≥ 0`, depending only on `φ`, `α` and
`β`, such that `‖u v‖ ≤ C ‖u‖ ‖v‖` for all exponents with `1/r = 1/p₁ + 1/p₂`, all
`u ∈ B^α_{p₁,q₁}(𝕋ᵈ)` and all `v ∈ B^β_{p₂,q₂}(𝕋ᵈ)`. -/
theorem exists_norm_smulL_le (hα : α < 0) (hαβ : 0 < α + β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p₁ p₂ r q₁ q₂ : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ r)]
      [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] [p₁.HolderTriple p₂ r],
      ‖smulL (φ := φ) (p₁ := p₁) (p₂ := p₂) (q₁ := q₁) (q₂ := q₂) r hα hαβ‖ ≤ C := by
  have hβ : 0 < β := by linarith
  have h := φ.isDyadicTelescope_inhomogeneousLittlewoodPaley
  set N := φ.exists_rOut_lt_two_pow_mul_rIn.choose
  have hN : φ.rOut ≤ 2 ^ N * φ.rIn := φ.exists_rOut_lt_two_pow_mul_rIn.choose_spec.le
  obtain ⟨C₁, hC₁, h₁⟩ := exists_norm_paraproductNegCLM_le h φ hN hα β
  obtain ⟨C₂, hC₂, h₂⟩ := exists_norm_paraproductLpCLM_le h φ hN α
  obtain ⟨C₃, hC₃, h₃⟩ := exists_norm_resonantCLM_le h.isDyadicPartition.toIsDyadicFamily φ N hαβ
  set K : ℝ := (1 - 2 ^ (-β))⁻¹
  have hK : 0 ≤ K := inv_nonneg.2 <| sub_nonneg.2 <|
    Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)
  refine ⟨C₁ + C₂ * K + C₃, by positivity, fun {p₁ p₂ r q₁ q₂} _ _ _ _ _ _ ↦
    ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun u v ↦ ?_⟩
  have : p₂.HolderTriple p₁ r := .symm
  rw [smulL, bonySum_apply h hN]
  set v' : BesovSpace φ β p₂ ∞ := inclusion φ p₂ le_rfl le_top v
  have hv' : ‖v'‖ ≤ ‖v‖ := norm_inclusion_le _ _ v
  have hn₁ := (norm_inclusion_le (by linarith : α ≤ α + β) (le_refl q₁)
    (paraproductNegCLM r q₁ h hN hα u v')).trans <|
      ((paraproductNegCLM r q₁ h hN hα).le_opNorm₂ u v').trans
        (by gcongr; exact h₁ : _ ≤ C₁ * ‖u‖ * ‖v‖)
  have hn₂ : ‖paraproductLpCLM r h hN (toLpCLM φ p₂ q₂ hβ v) u‖ ≤ C₂ * (K * ‖v‖) * ‖u‖ :=
    ((paraproductLpCLM r h hN).le_opNorm₂ (toLpCLM φ p₂ q₂ hβ v) u).trans <| by
      gcongr
      exacts [h₂, ((toLpCLM φ p₂ q₂ hβ).le_opNorm v).trans (by gcongr; exact norm_toLpCLM_le hβ)]
  have hn₃ := (norm_inclusion_le (by linarith : α ≤ α + β) (le_refl q₁)
    (resonantCLM r q₁ h.isDyadicPartition.toIsDyadicFamily N hαβ u v')).trans <|
      ((resonantCLM r q₁ h.isDyadicPartition.toIsDyadicFamily N hαβ).le_opNorm₂ u v').trans
        (by gcongr; exact h₃ : _ ≤ C₃ * ‖u‖ * ‖v‖)
  refine norm_add₃_le.trans ((add_le_add_three hn₁ hn₂ hn₃).trans_eq ?_)
  ring

/-! ### The product on Fourier coefficients -/

/-- **The product is the convolution of the Fourier coefficients** whenever this makes sense: if
the series `∑ₘ u(m) v(n - m)` converges absolutely, its sum is the `n`-th coefficient of `u v`. -/
theorem hasSum_coeff_smulL (hα : α < 0) (hαβ : 0 < α + β) (u : BesovSpace φ α p₁ q₁)
    (v : BesovSpace φ β p₂ q₂) {n : d → ℤ}
    (h : Summable fun m ↦ u.coeff m * v.coeff (n - m)) :
    HasSum (fun m ↦ u.coeff m * v.coeff (n - m)) ((smulL r hα hαβ u v).coeff n) := by
  have key (M : ℕ) : ∑' m, mFourierCoeff (lowPassLp φ p₁ (M + 1) u.coeff) m *
      mFourierCoeff (lowPassLp φ p₂ (M + 1) v.coeff) (n - m) =
      mFourierCoeff (lowPassLp φ p₁ (M + 1) u.coeff • lowPassLp φ p₂ (M + 1) v.coeff :
        Lp ℂ r (volume : Measure (UnitAddTorus d))) n :=
    (hasSum_mFourierCoeff_lpSMul (summable_of_forall_lt_norm_latticePoint fun _ ↦
      mFourierCoeff_lowPassLp_succ_eq_zero _) _ n).tsum_eq
  -- The coefficients of the cut-offs are bounded by those of `u` and `v`, and converge to them.
  have hlim := tendsto_tsum_of_dominated_convergence
    (f := fun M m ↦ mFourierCoeff (lowPassLp φ p₁ (M + 1) u.coeff) m *
      mFourierCoeff (lowPassLp φ p₂ (M + 1) v.coeff) (n - m)) h.norm
    (fun m ↦ (tendsto_const_nhds (x := u.coeff m * v.coeff (n - m))).congr' <| by
      filter_upwards [(tendsto_add_atTop_nat 1).eventually
        (eventually_mFourierCoeff_lowPassLp_eq φ p₁ u.coeff m),
        (tendsto_add_atTop_nat 1).eventually
        (eventually_mFourierCoeff_lowPassLp_eq φ p₂ v.coeff (n - m))] with M h₁ h₂
      rw [h₁, h₂])
    (.of_forall (f := atTop) fun M m ↦ by
      rw [norm_mul, norm_mul]
      gcongr <;> exact norm_mFourierCoeff_lowPassLp_le _ _ _)
  simp only [key] at hlim
  rw [tendsto_nhds_unique ((tendsto_mFourierCoeff_lowPassLp_smul_lowPassLp hα hαβ u v n).comp
    (tendsto_add_atTop_nat 1)) hlim]
  exact h.hasSum

/-- **The product with the monomial `eₘ` on the left** shifts the frequencies by `m`. For `m = 0`
this is the product with the constant function `1`. -/
@[simp]
theorem coeff_smulL_monomial_left (hα : α < 0) (hαβ : 0 < α + β) (m : d → ℤ)
    (v : BesovSpace φ β p₂ q₂) (n : d → ℤ) :
    (smulL r hα hαβ (monomial φ α p₁ q₁ m) v).coeff n = v.coeff (n - m) := by
  have h : HasSum (fun k ↦ (monomial φ α p₁ q₁ m).coeff k * v.coeff (n - k)) (v.coeff (n - m)) := by
    convert hasSum_single (f := fun k ↦ (monomial φ α p₁ q₁ m).coeff k * v.coeff (n - k)) m
      fun k hk ↦ by simp [hk] using 1
    simp
  exact (hasSum_coeff_smulL hα hαβ _ v h.summable).unique h

/-- **The product with the monomial `eₘ` on the right** shifts the frequencies by `m`. For `m = 0`
this is the product with the constant function `1`. -/
@[simp]
theorem coeff_smulL_monomial_right (hα : α < 0) (hαβ : 0 < α + β) (u : BesovSpace φ α p₁ q₁)
    (m n : d → ℤ) :
    (smulL r hα hαβ u (monomial φ β p₂ q₂ m)).coeff n = u.coeff (n - m) := by
  have h : HasSum (fun k ↦ u.coeff k * (monomial φ β p₂ q₂ m).coeff (n - k))
      (u.coeff (n - m)) := by
    convert hasSum_single (f := fun k ↦ u.coeff k * (monomial φ β p₂ q₂ m).coeff (n - k)) (n - m)
      fun k hk ↦ by
        rw [coeff_monomial, Pi.single_eq_of_ne (fun h ↦ hk (by rw [← h, sub_sub_cancel])),
          mul_zero] using 1
    simp
  exact (hasSum_coeff_smulL hα hαβ u _ h.summable).unique h

/-- **The product extends the multiplication by smooth functions.** If `v` has the Fourier
coefficients of a smooth function `g`, then `u v` is the product `g u` of
`TauCeti.UnitAddTorus.BesovSpace.smulLeftCLM`. -/
theorem coeff_smulL_eq_coeff_smulLeftCLM (hα : α < 0) (hαβ : 0 < α + β)
    (u : BesovSpace φ α p₁ q₁) {v : BesovSpace φ β p₂ q₂} (g : smoothFunctions d)
    (hv : v.coeff = mFourierCoeff (g : UnitAddTorus d → ℂ)) :
    (smulL r hα hαβ u v).coeff = (smulLeftCLM φ α p₁ q₁ g u).coeff := by
  funext n
  have h : HasSum (fun m ↦ u.coeff m * v.coeff (n - m)) ((smulLeftCLM φ α p₁ q₁ g u).coeff n) := by
    refine ((Equiv.subLeft n).hasSum_iff.2 (hasSum_coeff_smulLeftCLM g u n)).congr_fun fun m ↦ ?_
    simp [hv, mul_comm]
  exact (hasSum_coeff_smulL hα hαβ u v h.summable).unique h

/-! ### The product of functions -/

/-- Against a trigonometric polynomial `h`, each Fourier coefficient of `S_M f · h` is eventually
equal to that of `f h`. -/
private theorem eventually_mFourierCoeff_lowPassLp_smul_eq
    (φ : ContDiffBump (0 : EuclideanSpace ℝ d)) {p p' r : ℝ≥0∞} [Fact (1 ≤ p)]
    [Fact (1 ≤ p')] [p.HolderTriple p' r] (f : Lp ℂ p (volume : Measure (UnitAddTorus d)))
    {h : Lp ℂ p' (volume : Measure (UnitAddTorus d))} {R : ℝ}
    (hh : ∀ m, R < ‖latticePoint m‖ → mFourierCoeff h m = 0) (n : d → ℤ) :
    ∀ᶠ M in atTop,
      mFourierCoeff (lowPassLp φ p M (mFourierCoeff f) • h :
        Lp ℂ r (volume : Measure (UnitAddTorus d))) n =
      mFourierCoeff (f • h : Lp ℂ r (volume : Measure (UnitAddTorus d))) n := by
  have : p'.HolderTriple p r := .symm
  have hs := summable_of_forall_lt_norm_latticePoint hh
  filter_upwards [(eventually_all_finset (finite_setOf_norm_latticePoint_le R).toFinset).2 fun m _ ↦
    eventually_mFourierCoeff_lowPassLp_eq φ p (mFourierCoeff f) (n - m)] with M hM
  rw [Lp.lpSMul_comm _ h, Lp.lpSMul_comm f h]
  refine (hasSum_mFourierCoeff_lpSMul hs _ n).unique
    ((hasSum_mFourierCoeff_lpSMul hs f n).congr_fun fun m ↦ ?_)
  rcases lt_or_ge R ‖latticePoint m‖ with hm | hm
  · rw [hh m hm, zero_mul, zero_mul]
  · rw [hM m (by simpa using hm)]

/-- The coefficients of `S_M f · S_M v` converge to those of the pointwise product of `f` and
`v`, for `f ∈ L^{p₃}(𝕋ᵈ)` and `v` of positive regularity. -/
private theorem tendsto_mFourierCoeff_lowPassLp_smul_toLpCLM {r₀ p₃ : ℝ≥0∞} [Fact (1 ≤ p₃)]
    [Fact (1 ≤ r₀)] [p₃.HolderTriple p₂ r₀] (hβ : 0 < β) (v : BesovSpace φ β p₂ q₂)
    (f : Lp ℂ p₃ (volume : Measure (UnitAddTorus d))) (n : d → ℤ) :
    Tendsto (fun M ↦ mFourierCoeff (lowPassLp φ p₃ M (mFourierCoeff f) •
      lowPassLp φ p₂ M v.coeff : Lp ℂ r₀ (volume : Measure (UnitAddTorus d))) n) atTop
      (𝓝 (mFourierCoeff (f • toLpCLM φ p₂ q₂ hβ v :
        Lp ℂ r₀ (volume : Measure (UnitAddTorus d))) n)) := by
  set g := toLpCLM φ p₂ q₂ hβ v
  set A := ∫ x, ‖𝓕⁻ (fun ξ ↦ (φ ξ : ℂ)) x‖
  have hdiff (f' : Lp ℂ p₃ (volume : Measure (UnitAddTorus d)))
      (a b : Lp ℂ p₂ (volume : Measure (UnitAddTorus d))) :
      dist (mFourierCoeff (f' • a : Lp ℂ r₀ (volume : Measure (UnitAddTorus d))) n)
        (mFourierCoeff (f' • b : Lp ℂ r₀ (volume : Measure (UnitAddTorus d))) n) ≤
        ‖f'‖ * dist a b := by
    have h : mFourierCoeff (f' • a : Lp ℂ r₀ (volume : Measure (UnitAddTorus d))) n -
        mFourierCoeff (f' • b : Lp ℂ r₀ (volume : Measure (UnitAddTorus d))) n =
        mFourierCoeff (f' • (a - b) : Lp ℂ r₀ (volume : Measure (UnitAddTorus d))) n := by
      simp only [← mFourierCoeffCLM_apply, ← Lp.lpSMulₗ_apply_apply ℂ, map_sub]
    rw [dist_eq_norm, dist_eq_norm, h]
    exact (norm_mFourierCoeff_le_norm _ n).trans (Lp.norm_smul_le _ _)
  have hx := tendsto_iff_dist_tendsto_zero.1 (tendsto_lowPassLp hβ v)
  have hy : Tendsto (fun M ↦ A * ‖f‖ * dist (lowPassLp φ p₂ M v.coeff) g) atTop (𝓝 0) := by
    simpa using hx.const_mul (A * ‖f‖)
  have hz : Tendsto (fun M ↦ ‖f‖ * dist (lowPassLp φ p₂ M v.coeff) g) atTop (𝓝 0) := by
    simpa using hx.const_mul ‖f‖
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  -- Compare `S_M v` and `g` with a fixed trigonometric polynomial `S_{K+1} v`.
  obtain ⟨K, hK₁, hK₂⟩ := (((tendsto_add_atTop_nat 1).eventually
    (hy.eventually_lt_const (by positivity : 0 < ε / 3))).and
    ((tendsto_add_atTop_nat 1).eventually
      (hz.eventually_lt_const (by positivity : 0 < ε / 3)))).exists
  filter_upwards [hy.eventually_lt_const (by positivity : 0 < ε / 3),
    eventually_mFourierCoeff_lowPassLp_smul_eq (r := r₀) φ f
      (fun _ ↦ mFourierCoeff_lowPassLp_succ_eq_zero (p := p₂) (m := K) v.coeff) n] with M hM₁ hM₂
  have h₁ := (hdiff (lowPassLp φ p₃ M (mFourierCoeff f)) (lowPassLp φ p₂ M v.coeff)
    (lowPassLp φ p₂ (K + 1) v.coeff)).trans (mul_le_mul (norm_lowPassLp_mFourierCoeff_le M f)
      (dist_triangle_right _ _ g) dist_nonneg
      (mul_nonneg (integral_nonneg fun _ ↦ norm_nonneg _) (norm_nonneg f)))
  have h₂ := hdiff f (lowPassLp φ p₂ (K + 1) v.coeff) g
  rw [hM₂] at h₁
  refine (dist_triangle _ _ _).trans_lt ((add_le_add h₁ h₂).trans_lt ?_)
  rw [mul_add]
  linarith

/-- **The product of two functions is their pointwise product.** Let `u ∈ B^α_{p₁,q₁}(𝕋ᵈ)` have
the Fourier coefficients of a function `f ∈ L^{p₃}(𝕋ᵈ)`, and let `1/r₀ = 1/p₃ + 1/p₂ ≤ 1`, so that
the products of functions in `L^{p₃}(𝕋ᵈ)` and `L^{p₂}(𝕋ᵈ)` are integrable. Then `u v` has the
Fourier coefficients of the pointwise product, an element of `L^{r₀}(𝕋ᵈ)`, of `f` with the function
`toLpCLM φ p₂ q₂ _ v ∈ L^{p₂}(𝕋ᵈ)` of `v`. -/
theorem coeff_smulL_eq_mFourierCoeff_lpSMul (r₀ : ℝ≥0∞) {p₃ : ℝ≥0∞} [Fact (1 ≤ p₃)]
    [Fact (1 ≤ r₀)] [p₃.HolderTriple p₂ r₀] (hα : α < 0) (hαβ : 0 < α + β)
    {u : BesovSpace φ α p₁ q₁} (v : BesovSpace φ β p₂ q₂)
    {f : Lp ℂ p₃ (volume : Measure (UnitAddTorus d))} (hf : u.coeff = mFourierCoeff f) :
    (smulL r hα hαβ u v).coeff = mFourierCoeff (f • toLpCLM φ p₂ q₂ (by linarith) v :
      Lp ℂ r₀ (volume : Measure (UnitAddTorus d))) := by
  refine funext fun n ↦ tendsto_nhds_unique
    ((tendsto_mFourierCoeff_lowPassLp_smul_lowPassLp hα hαβ u v n).comp (tendsto_add_atTop_nat 1))
    (((tendsto_mFourierCoeff_lowPassLp_smul_toLpCLM (r₀ := r₀) (by linarith) v f n).comp
      (tendsto_add_atTop_nat 1)).congr fun M ↦ ?_)
  -- The cut-offs of `u` in `L^{p₁}` and of `f` in `L^{p₃}` have the same Fourier coefficients.
  refine (hasSum_mFourierCoeff_lpSMul (summable_of_forall_lt_norm_latticePoint fun _ ↦
    mFourierCoeff_lowPassLp_succ_eq_zero _) _ n).unique
    ((hasSum_mFourierCoeff_lpSMul (summable_of_forall_lt_norm_latticePoint fun _ ↦
      mFourierCoeff_lowPassLp_succ_eq_zero _) _ n).congr_fun fun m ↦ ?_)
  simp only [mFourierCoeff_lowPassLp_succ, hf]

/-! ### Arbitrary dyadic partitions -/

/-- **The product is the limit of the products of the low-frequency cut-offs of any smooth dyadic
partition.** For every smooth dyadic partition `ψ`, with cut-offs `S_M = ∑_{k < M} ψₖ(D)`, the
Fourier coefficients of `S_M u · S_M v` converge to those of `u v`. -/
theorem tendsto_mFourierCoeff_dyadicLowPassLp_smul_dyadicLowPassLp (hψ : IsDyadicPartition ψ)
    (hα : α < 0) (hαβ : 0 < α + β) (u : BesovSpace φ α p₁ q₁) (v : BesovSpace φ β p₂ q₂)
    (n : d → ℤ) :
    Tendsto (fun M ↦ mFourierCoeff (dyadicLowPassLp hψ.toIsDyadicFamily p₁ M u.coeff •
      dyadicLowPassLp hψ.toIsDyadicFamily p₂ M v.coeff :
        Lp ℂ r (volume : Measure (UnitAddTorus d))) n) atTop
      (𝓝 ((smulL r hα hαβ u v).coeff n)) := by
  -- Lower both regularities by `ε = (α + β) / 4`, so that the cut-offs converge in norm.
  obtain ⟨ε, hε⟩ : ∃ ε, ε = (α + β) / 4 := ⟨_, rfl⟩
  have hα' : α - ε < 0 := by linarith
  have hαβ' : 0 < (α - ε) + (β - ε) := by linarith
  have hβ' : 0 < β - ε := by linarith
  have hα₁ : α - ε < α := by linarith
  have hβ₁ : β - ε < β := by linarith
  obtain ⟨u', hu', hu⟩ := exists_coeff_eq_dyadicLowPassLp_and_tendsto hψ hα₁ u
  obtain ⟨v', hv', hv⟩ := exists_coeff_eq_dyadicLowPassLp_and_tendsto hψ hβ₁ v
  have hlim : Tendsto (fun M ↦ (smulL r hα' hαβ' (u' M) (v' M)).coeff n) atTop
      (𝓝 ((smulL r hα' hαβ' (inclusion φ p₁ hα₁.le le_rfl u)
        (inclusion φ p₂ hβ₁.le le_rfl v)).coeff n)) := by
    simpa only [coeffCLM_apply, Function.comp_def, Function.uncurry_apply_pair] using
      (((coeffCLM φ (α - ε) r q₁ n).continuous.comp (smulL r hα' hαβ').continuous₂).tendsto _).comp
        (hu.prodMk_nhds hv)
  -- The product does not depend on the regularities.
  have hlow := tendsto_mFourierCoeff_lowPassLp_smul_lowPassLp (r := r) hα' hαβ'
    (inclusion φ p₁ hα₁.le le_rfl u) (inclusion φ p₂ hβ₁.le le_rfl v) n
  rw [coeff_inclusion, coeff_inclusion] at hlow
  rw [tendsto_nhds_unique hlow
    (tendsto_mFourierCoeff_lowPassLp_smul_lowPassLp hα hαβ u v n)] at hlim
  refine hlim.congr fun M ↦ ?_
  have hv'' : toLpCLM φ p₂ q₂ hβ' (v' M) = dyadicLowPassLp hψ.toIsDyadicFamily p₂ M v.coeff :=
    eq_of_mFourierCoeff_eq <| by rw [mFourierCoeff_toLpCLM, hv']
  rw [coeff_smulL_eq_mFourierCoeff_lpSMul r hα' hαβ' (v' M) (hu' M), hv'']

/-- **Characterization of the product by any smooth dyadic partition:** `u v = w` exactly when the
Fourier coefficients of `S_M u · S_M v` converge to those of `w`, where `S_M` are the low-frequency
cut-offs of a smooth dyadic partition. -/
theorem smulL_eq_iff_of_isDyadicPartition (hψ : IsDyadicPartition ψ) (hα : α < 0)
    (hαβ : 0 < α + β) {u : BesovSpace φ α p₁ q₁} {v : BesovSpace φ β p₂ q₂}
    {w : BesovSpace φ α r q₁} :
    smulL r hα hαβ u v = w ↔
      ∀ n, Tendsto (fun M ↦ mFourierCoeff (dyadicLowPassLp hψ.toIsDyadicFamily p₁ M u.coeff •
        dyadicLowPassLp hψ.toIsDyadicFamily p₂ M v.coeff :
          Lp ℂ r (volume : Measure (UnitAddTorus d))) n) atTop (𝓝 (w.coeff n)) :=
  ⟨fun h n ↦ h ▸ tendsto_mFourierCoeff_dyadicLowPassLp_smul_dyadicLowPassLp hψ hα hαβ u v n,
    fun h ↦ ext <| funext fun n ↦ tendsto_nhds_unique
      (tendsto_mFourierCoeff_dyadicLowPassLp_smul_dyadicLowPassLp hψ hα hαβ u v n) (h n)⟩

/-- **Characterization of the product:** `u v = w` exactly when the Fourier coefficients of
`S_M u · S_M v` converge to those of `w`, where `S_M` are the cut-offs of the bump function that
defines the Besov spaces. -/
theorem smulL_eq_iff (hα : α < 0) (hαβ : 0 < α + β) {u : BesovSpace φ α p₁ q₁}
    {v : BesovSpace φ β p₂ q₂} {w : BesovSpace φ α r q₁} :
    smulL r hα hαβ u v = w ↔
      ∀ n, Tendsto (fun M ↦ mFourierCoeff (lowPassLp φ p₁ M u.coeff • lowPassLp φ p₂ M v.coeff :
        Lp ℂ r (volume : Measure (UnitAddTorus d))) n) atTop (𝓝 (w.coeff n)) := by
  simpa only [dyadicLowPassLp_inhomogeneousLittlewoodPaley] using
    smulL_eq_iff_of_isDyadicPartition (u := u) (v := v) (w := w)
      φ.isDyadicPartition_inhomogeneousLittlewoodPaley hα hαβ

/-- **The product does not depend on the bump function that defines the Besov spaces:** it commutes
with the isomorphisms `TauCeti.UnitAddTorus.BesovSpace.bumpEquiv`, which are the identity on Fourier
coefficients. -/
theorem smulL_bumpEquiv (hα : α < 0) (hαβ : 0 < α + β) (φ' : ContDiffBump (0 : EuclideanSpace ℝ d))
    (u : BesovSpace φ α p₁ q₁) (v : BesovSpace φ β p₂ q₂) :
    smulL r hα hαβ (bumpEquiv φ φ' α p₁ q₁ u) (bumpEquiv φ φ' β p₂ q₂ v) =
      bumpEquiv φ φ' α r q₁ (smulL r hα hαβ u v) := by
  rw [smulL_eq_iff_of_isDyadicPartition φ.isDyadicPartition_inhomogeneousLittlewoodPaley]
  simpa only [coeff_bumpEquiv] using tendsto_mFourierCoeff_dyadicLowPassLp_smul_dyadicLowPassLp
    φ.isDyadicPartition_inhomogeneousLittlewoodPaley hα hαβ u v

/-- **Bony's decomposition of the product, for an arbitrary cutoff.** Let `ψ` be the dyadic
partition of a smooth cutoff function which is `1` on the ball of radius `ρ` and `0` outside the
ball of radius `R`. For every gap `N` with `R ≤ 2^N ρ`, the product `u v` is the sum of the
paraproducts `T_u v` and `T_v u` and of the resonant part `R(u, v)` formed with the blocks of `ψ`.
-/
theorem smulL_eq_paraproductNegCLM_add [p₂.HolderTriple p₁ r] (h : IsDyadicTelescope χ ρ R ψ)
    {N : ℕ} (hN : R ≤ 2 ^ N * ρ) (hα : α < 0) (hαβ : 0 < α + β) (u : BesovSpace φ α p₁ q₁)
    (v : BesovSpace φ β p₂ q₂) :
    smulL r hα hαβ u v =
      inclusion φ r (by linarith) le_rfl
          (paraproductNegCLM r q₁ h hN hα u (inclusion φ p₂ le_rfl le_top v)) +
        paraproductLpCLM r h hN (toLpCLM φ p₂ q₂ (by linarith) v) u +
        inclusion φ r (by linarith) le_rfl
          (resonantCLM r q₁ h.isDyadicPartition.toIsDyadicFamily N hαβ u
            (inclusion φ p₂ le_rfl le_top v)) :=
  ((smulL_eq_iff_of_isDyadicPartition h.isDyadicPartition hα hαβ).2
    (tendsto_bonySum h hN hα hαβ u v)).trans (bonySum_apply h hN hα hαβ u v)

/-! ### Time-weighted spaces -/

variable (φ) in
/-- **The product estimate in time-weighted spaces.** For `α < 0 < α + β` there is `C ≥ 0`,
depending only on `φ`, `α` and `β`, such that for all exponents with `1/r = 1/p₁ + 1/p₂`, all
`T, η₁, η₂ : ℝ`, all `u ∈ C_{η₁}((0, T]; B^α_{p₁,q₁}(𝕋ᵈ))` and all
`v ∈ C_{η₂}((0, T]; B^β_{p₂,q₂}(𝕋ᵈ))`, the pointwise product `t ↦ u t v t` in
`C_{η₁ + η₂}((0, T]; B^α_{r,q₁}(𝕋ᵈ))` satisfies
`sup_{0 < t ≤ T} t^{η₁ + η₂} ‖u t v t‖ ≤ C ‖u‖ ‖v‖`. -/
theorem exists_norm_timeWeighted_bilinear_smulL_apply_apply_le (hα : α < 0) (hαβ : 0 < α + β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p₁ p₂ r q₁ q₂ : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ r)]
      [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] [p₁.HolderTriple p₂ r] (T η₁ η₂ : ℝ)
      (u : TimeWeighted T η₁ (BesovSpace φ α p₁ q₁))
      (v : TimeWeighted T η₂ (BesovSpace φ β p₂ q₂)),
      ‖TimeWeighted.bilinear T η₁ η₂ (smulL r hα hαβ) u v‖ ≤ C * ‖u‖ * ‖v‖ := by
  obtain ⟨C, hC, h⟩ := exists_norm_smulL_le φ hα hαβ
  refine ⟨C, hC, fun {p₁ p₂ r q₁ q₂} _ _ _ _ _ _ T η₁ η₂ u v ↦ ?_⟩
  refine (TimeWeighted.norm_bilinear_apply_apply_le _ u v).trans ?_
  gcongr
  exact h

end TauCeti.UnitAddTorus.BesovSpace
