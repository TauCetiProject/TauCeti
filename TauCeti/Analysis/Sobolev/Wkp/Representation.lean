/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.PolynomialApproximation.Representation
public import TauCeti.Analysis.Sobolev.Wkp.AveragedTaylor
import TauCeti.Analysis.Calculus.IteratedFDeriv.DirectionList
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.Exponent
import TauCeti.Analysis.Sobolev.Wkp.MeyersSerrin
import TauCeti.MeasureTheory.Integral.RieszPotential.Bounded

/-!
# The Sobolev representation formula for Sobolev functions

Let `Ω ⊆ ℝⁿ`, `n ≥ 1`, be a bounded open set, star-convex about every point of the topological
support of a compactly supported `C^m` cutoff `ψ` of integral one. For every
`u ∈ W^{m+1,p}(Ω)`, `1 ≤ p ≤ ∞`, and almost every `x ∈ Ω`, the error of the averaged Taylor
polynomial `Q^m u` of degree `m` is an integral of the top weak derivative against the
representation kernel `k_ψ` (`TauCeti.representationKernel`):

`u x - Q^m u (x) = (1/m!) ∫_Ω k_ψ(x, z) (D^(m+1) u)(z)⟨x - z⟩^(m+1) dz`.

For functions that are `C^(m+1)` on `Ω` this holds at every point of `Ω`
(`TauCeti.sub_averagedTaylorPolynomialLp_eq_setIntegral_representationKernel`). Since
`|k_ψ(x, z)| ≤ C ‖x - z‖^(-n)` on the bounded set `Ω`, the right-hand side is an integral operator
with a kernel of size `C ‖x - z‖^(m+1-n)`, which is bounded on `Lᵖ(Ω)`
(`TauCeti.integralOperatorLpOfRieszBound`). For finite `p` the formula therefore extends from the
smooth representatives, which are dense by Meyers–Serrin, to all of `W^{m+1,p}(Ω)`; the case
`p = ∞` follows by viewing `u` in `W^{m+1,1}(Ω)`.

## Main declarations

* `TauCeti.Wkp.value_sub_averagedTaylorPolynomialLp_ae_eq_setIntegral_representationKernel`: the
  representation formula for every `u ∈ W^{m+1,p}(Ω)`, almost everywhere on `Ω`.

## References

* S. C. Brenner, L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer (2008), Proposition 4.2.8.
-/

public section

noncomputable section

open MeasureTheory Set Metric Module Filter Function TopologicalSpace
open TauCeti.IteratedGradient (fullContractL contDiff_fullContractL norm_fullContractL_le
  fullContractL_iteratedGradientChain_eq_iteratedFDerivAlong)
open scoped ENNReal Nat

namespace TauCeti.Wkp

variable {ι : Type*} [Fintype ι] {μ : Measure (EuclideanSpace ℝ ι)} [μ.IsAddHaarMeasure]
  {Ω : Opens (EuclideanSpace ℝ ι)} {p : ℝ≥0∞} [Fact (1 ≤ p)] {m : ℕ}
  {ψ : EuclideanSpace ℝ ι → ℝ}

/-- The operator kernel of the representation formula, `G ↦ (1/m!) k_ψ(x, z) G⟨x - z⟩^(m+1)`. -/
private def kernelL (ψ : EuclideanSpace ℝ ι → ℝ) (m : ℕ) (x z : EuclideanSpace ℝ ι) :
    IteratedGradient (EuclideanSpace ℝ ι) m →L[ℝ] ℝ :=
  ((m ! : ℝ)⁻¹ * representationKernel ψ x z) • fullContractL m (x - z)

private theorem kernelL_apply (x z : EuclideanSpace ℝ ι)
    (G : IteratedGradient (EuclideanSpace ℝ ι) m) :
    kernelL ψ m x z G = (m ! : ℝ)⁻¹ * representationKernel ψ x z * fullContractL m (x - z) G :=
  (rfl)

private theorem aestronglyMeasurable_kernelL (hψ : Measurable ψ)
    (ν : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) :
    AEStronglyMeasurable (uncurry (kernelL ψ m)) ν := by
  have hk := stronglyMeasurable_uncurry_representationKernel hψ
  have hc : Continuous fun q : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      fullContractL m (q.1 - q.2) :=
    (contDiff_fullContractL (n := 0) m).continuous.comp (by fun_prop)
  exact ((stronglyMeasurable_const.mul hk).smul hc.stronglyMeasurable).aestronglyMeasurable

/-- For a Sobolev class with a representative `f` that is `C^(m+1)` on `Ω`, integrating the top
weak derivative against the operator kernel gives the error of the averaged Taylor polynomial at
every point of `Ω`. -/
private theorem setIntegral_kernelL_eq_of_contDiffOn (hψ : ContDiff ℝ m ψ)
    (hc : HasCompactSupport ψ)
    (hstar : ∀ y ∈ tsupport ψ, StarConvex ℝ y (Ω : Set (EuclideanSpace ℝ ι)))
    (hψ1 : ∫ y, ψ y ∂μ = 1) (u : Wkp μ Ω p (m + 1)) {f : EuclideanSpace ℝ ι → ℝ}
    (hf : ContDiffOn ℝ (m + 1) f Ω) (hu : (value (m + 1) u : EuclideanSpace ℝ ι → ℝ)
      =ᵐ[μ.restrict Ω] f) {x : EuclideanSpace ℝ ι} (hx : x ∈ (Ω : Set (EuclideanSpace ℝ ι))) :
    ∫ z in Ω, kernelL ψ m x z (iteratedGradient m u z) ∂μ =
      f x - (averagedTaylorPolynomialLp (μ.restrict Ω) p m ψ hψ hc (value (m + 1) u) :
        EuclideanSpace ℝ ι → ℝ) x := by
  rw [sub_averagedTaylorPolynomialLp_eq_setIntegral_representationKernel Ω.isOpen hf hψ hc hstar
    hψ1 hu hx, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [iteratedGradient_ae_eq_of_contDiffOn m u hf hu,
    ae_restrict_mem Ω.isOpen.measurableSet] with z hz hzΩ
  have hfz : ContDiffAt ℝ (m + 1) f z := hf.contDiffAt (Ω.isOpen.mem_nhds hzΩ)
  rw [kernelL_apply, hz, fullContractL_iteratedGradientChain_eq_iteratedFDerivAlong m
    (by exact_mod_cast hfz), ← List.ofFn_const,
    hfz.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv (by exact_mod_cast le_rfl), mul_assoc]

variable [Nonempty ι]

/-- On a bounded domain containing the support of `ψ`, with `|ψ| ≤ M`, the operator kernel of the
representation formula is at most `(1/m!) M (diam Ω)^n / n · ‖x - z‖^(m+1-n)`. -/
private theorem norm_kernelL_le (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ ι)))
    {M : ℝ} (hM : ∀ y, ‖ψ y‖ ≤ M) (hsΩ : tsupport ψ ⊆ Ω) :
    ∀ x ∈ (Ω : Set (EuclideanSpace ℝ ι)), ∀ z ∈ (Ω : Set (EuclideanSpace ℝ ι)), x ≠ z →
      ‖kernelL ψ m x z‖ ≤
        (m ! : ℝ)⁻¹ * (M * diam (Ω : Set (EuclideanSpace ℝ ι)) ^ finrank ℝ (EuclideanSpace ℝ ι) /
          finrank ℝ (EuclideanSpace ℝ ι)) *
        ‖x - z‖ ^ ((m : ℝ) + 1 - finrank ℝ (EuclideanSpace ℝ ι)) := by
  intro x hx z _ hxz
  set n := finrank ℝ (EuclideanSpace ℝ ι)
  have hsupp : support ψ ⊆ closedBall x (diam (Ω : Set (EuclideanSpace ℝ ι))) := fun y hy ↦
    mem_closedBall.2 (dist_le_diam_of_mem hb (hsΩ (subset_tsupport _ hy)) hx)
  have hk := abs_representationKernel_le hM diam_nonneg hsupp hxz.symm
  have hr : 0 < ‖x - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hxz)
  rw [kernelL, norm_smul, Real.norm_eq_abs, abs_mul, abs_inv, Nat.abs_cast]
  calc
    _ ≤ (m ! : ℝ)⁻¹ * |representationKernel ψ x z| * ‖x - z‖ ^ (m + 1) := by
      gcongr
      exact norm_fullContractL_le m (x - z)
    _ ≤ (m ! : ℝ)⁻¹ * (M * diam (Ω : Set (EuclideanSpace ℝ ι)) ^ n / n / ‖x - z‖ ^ n) *
        ‖x - z‖ ^ (m + 1) := by gcongr
    _ = _ := by
      rw [Real.rpow_sub hr, Real.rpow_natCast,
        show (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
      ring

/-- The representation formula for finite exponents, from the smooth case by Meyers–Serrin
density and the boundedness of the representation operator on `Lᵖ(Ω)`. -/
private theorem setIntegral_kernelL_ae_eq_of_ne_top
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ ι))) (hψ : ContDiff ℝ m ψ)
    (hc : HasCompactSupport ψ)
    (hstar : ∀ y ∈ tsupport ψ, StarConvex ℝ y (Ω : Set (EuclideanSpace ℝ ι)))
    (hψ1 : ∫ y, ψ y ∂μ = 1) (hp : p ≠ ∞) (u : Wkp μ Ω p (m + 1)) :
    ∀ᵐ x ∂μ.restrict Ω, ∫ z in Ω, kernelL ψ m x z (iteratedGradient m u z) ∂μ =
      value (m + 1) u x - (averagedTaylorPolynomialLp (μ.restrict Ω) p m ψ hψ hc
        (value (m + 1) u) : EuclideanSpace ℝ ι → ℝ) x := by
  rcases (Ω : Set (EuclideanSpace ℝ ι)).eq_empty_or_nonempty with hΩ | hΩ
  · filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    simp [hΩ] at hx
  have hsΩ : tsupport ψ ⊆ Ω := fun y hy ↦ (hstar y hy).mem hΩ
  obtain ⟨M, hM⟩ := hψ.continuous.bounded_above_of_compact_support hc
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hC : 0 ≤ (m ! : ℝ)⁻¹ * (M * diam (Ω : Set (EuclideanSpace ℝ ι)) ^
      finrank ℝ (EuclideanSpace ℝ ι) / finrank ℝ (EuclideanSpace ℝ ι)) := by positivity
  -- The representation operator `D^(m+1) u ↦ (x ↦ ∫_Ω K(x, z) D^(m+1) u(z) dz)` on `Lᵖ(Ω)`.
  set T := integralOperatorLpOfRieszBound (μ := μ) Ω.isOpen.measurableSet hb (kernelL ψ m) p
    (aestronglyMeasurable_kernelL hψ.continuous.measurable _) (α := (m : ℝ) + 1) (by positivity) hC
    (norm_kernelL_le hb hM hsΩ)
  have hT : ∀ g, ⇑(T g) =ᵐ[μ.restrict Ω] fun x ↦ ∫ z in Ω, kernelL ψ m x z (g z) ∂μ :=
    fun g ↦ coeFn_integralOperatorLpOfRieszBound g
  set Q := averagedTaylorPolynomialL (μ := μ) (p := p) hb (m + 1) m ψ hψ hc
  -- The defect of the formula, as a continuous linear map `W^{m+1,p}(Ω) → Lᵖ(Ω)`.
  set Φ : Wkp μ Ω p (m + 1) →L[ℝ] Lp ℝ p (μ.restrict Ω) :=
    valueL (m + 1) - (valueL (m + 1)).comp Q - T.comp (iteratedGradientL m)
  have hΦ : ∀ v, ⇑(Φ v) =ᵐ[μ.restrict Ω] fun x ↦ value (m + 1) v x -
      (averagedTaylorPolynomialLp (μ.restrict Ω) p m ψ hψ hc (value (m + 1) v) :
        EuclideanSpace ℝ ι → ℝ) x - ∫ z in Ω, kernelL ψ m x z (iteratedGradient m v z) ∂μ := by
    intro v
    have hv : Φ v = value (m + 1) v - value (m + 1) (Q v) - T (iteratedGradient m v) := by
      simp only [Φ, sub_apply, ContinuousLinearMap.comp_apply]
      rw [valueL_apply, valueL_apply, iteratedGradientL_apply]
    rw [hv]
    filter_upwards [Lp.coeFn_sub (value (m + 1) v - value (m + 1) (Q v)) (T (iteratedGradient m v)),
      Lp.coeFn_sub (value (m + 1) v) (value (m + 1) (Q v)),
      value_averagedTaylorPolynomialL_ae hb (m + 1) m ψ hψ hc v, hT (iteratedGradient m v)]
      with x h₁ h₂ h₃ h₄
    rw [h₁, Pi.sub_apply, h₂, Pi.sub_apply, h₃, h₄]
  -- `Φ` vanishes on the classes with smooth representatives, which are dense.
  have hu : Φ u = 0 := by
    refine (isClosed_eq Φ.continuous continuous_const).closure_subset_iff.2 ?_
      (dense_contDiffOn_representatives (mu := μ) (Omega := Ω) hp (m + 1) u)
    rintro v ⟨f, hf, hv⟩
    refine Lp.eq_zero_iff_ae_eq_zero.2 ?_
    filter_upwards [hΦ v, hv, ae_restrict_mem Ω.isOpen.measurableSet] with x h₁ h₂ hx
    rw [h₁, setIntegral_kernelL_eq_of_contDiffOn hψ hc hstar hψ1 v (hf.of_le (by simp)) hv hx, h₂]
    simp
  filter_upwards [hΦ u, Lp.eq_zero_iff_ae_eq_zero.1 hu] with x h₁ h₂
  rw [h₁, Pi.zero_apply] at h₂
  linarith

/-- **The Sobolev representation formula** (Brenner–Scott, Proposition 4.2.8). Let `Ω` be a
bounded open subset of a positive-dimensional Euclidean space, star-convex about every point of the
topological support of a compactly supported `C^m` cutoff `ψ` of integral one. For every
`u ∈ W^{m+1,p}(Ω)`, `1 ≤ p ≤ ∞`, and almost every `x ∈ Ω`, the error of the averaged Taylor
polynomial of degree `m` of `u` is
`(1/m!) ∫_Ω k_ψ(x, z) (D^(m+1) u)(z)⟨x - z⟩^(m+1) dz`, where `k_ψ` is
`TauCeti.representationKernel ψ` and `D^(m+1) u` is the top weak derivative. -/
theorem value_sub_averagedTaylorPolynomialLp_ae_eq_setIntegral_representationKernel
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ ι))) (hψ : ContDiff ℝ m ψ)
    (hc : HasCompactSupport ψ)
    (hstar : ∀ y ∈ tsupport ψ, StarConvex ℝ y (Ω : Set (EuclideanSpace ℝ ι)))
    (hψ1 : ∫ y, ψ y ∂μ = 1) (u : Wkp μ Ω p (m + 1)) :
    (fun x ↦ value (m + 1) u x - (averagedTaylorPolynomialLp (μ.restrict Ω) p m ψ hψ hc
        (value (m + 1) u) : EuclideanSpace ℝ ι → ℝ) x) =ᵐ[μ.restrict Ω]
      fun x ↦ (m ! : ℝ)⁻¹ * ∫ z in Ω, representationKernel ψ x z *
        fullContractL m (x - z) (iteratedGradient m u z) ∂μ := by
  -- View `u` in `W^{m+1,1}(Ω)`, where the finite-exponent case applies.
  have : IsFiniteMeasure (μ.restrict (Ω : Set (EuclideanSpace ℝ ι))) :=
    isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  have h1p : (1 : ℝ≥0∞) ≤ p := Fact.out
  filter_upwards [setIntegral_kernelL_ae_eq_of_ne_top hb hψ hc hstar hψ1 ENNReal.one_ne_top
    (ofExponentLEL h1p (m + 1) u), value_ofExponentLEL_ae h1p (m + 1) u] with x h₁ h₂
  rw [← h₂, ← averagedTaylorPolynomialLp_ofExponentLEL h1p, ← value_ofExponentLEL, ← h₁,
    ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [iteratedGradient_ofExponentLEL_ae h1p m u] with z hz
  rw [kernelL_apply, hz, mul_assoc]

end TauCeti.Wkp
