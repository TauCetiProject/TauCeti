/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.PartialMean
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Integral
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Unipotent.Cocompact

/-!
# Constant terms of theta integrals along an isotropic splitting

Let `Θ = (ω, θ)` be a theta kernel for framed hermitian spaces `V` and `S`
(`TauCeti.FramedHermitianSpace.ThetaKernel`), `D` a rational isotropic splitting of `V` over `V₀`
along `p`, with unipotent elements `n(c, b)` (`TauCeti.IsotropicSplitting.adelicUnipotent`) and
centre elements `z_D(M)` (`TauCeti.IsotropicSplitting.adelicCenter`), and `ν` a finite measure on
`G(σ)`. The constant term along `D` at `g` of a function `F` on `G(s)` is the mean over
`c ∈ M_{n₀ × p}(𝔸) / M_{n₀ × p}(E)` of its Fourier coefficient at `0` along the centre
(`TauCeti.IsotropicSplitting.centerCoeff`) at `n(x₀⁻¹ c, 0) g`.

For a target-bounded datum `φ` (`TauCeti.FramedHermitianSpace.ThetaKernel.IsTargetBounded`), the
kernel `θ(ω(k, h) φ)` is bounded along the unipotent radical, and the constant term of the theta
integral `I(φ)(k) = ∫ θ(ω(k, h) φ) dν(h)` is the integral over `h` of the constant terms of the
kernels `k ↦ θ(ω(k, h) φ)`. For the kernel of a pair, the constant term of each kernel is expanded
over the rational matrices in
`TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.ConstantTerm`.

## Main results

* `TauCeti.IsotropicSplitting.exists_norm_le_adelicUnipotent_mul`: for a target-bounded datum `φ`
  and `g ∈ G(s)`, `θ(ω(n(c, b) g, h) φ)` is bounded uniformly in `c`, `b` and `h`.
* `TauCeti.IsotropicSplitting.quotientMean_centerCoeff_zero_thetaIntegral`: the constant term of
  the theta integral of a target-bounded datum is the integral of the constant terms of the
  kernels.

## Attribution

Adapted from the bound and the Fubini step of `New.Exchange.integral_thetaIntegral_lineRadical` in
`src/Lib/SiegelWeil/Tower/ConstantTerm.lean` of leanprover-community/riemann-hypothesis at
`bc0e48a9c6` (https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, descended
from https://github.com/lsernau/grh-lean). There the kernel is that of a pair, the splitting is
along one line and the mean over the radical is an integral against the product of the quotient
probability measures; here the kernel is any theta kernel, `p` is any finite type, and the means
are the iterated means over the compact quotients.
-/

public section

noncomputable section

open Matrix MeasureTheory NumberField
open scoped NumberField.AdeleRing

namespace TauCeti.IsotropicSplitting

open FramedHermitianSpace GlobalNumberFields

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n n₀ p t : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p] [Fintype t]
  [DecidableEq t] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {σ : t → ℤˣ} {V : FramedHermitianSpace E s}
  {V₀ : FramedHermitianSpace E s₀} (D : IsotropicSplitting V.gram V₀.gram p) {j : Eˣ}
  (hj : star (j : E) = -j) {S : FramedHermitianSpace E σ} {X : Type*} [NormedAddCommGroup X]
  [NormedSpace ℂ X] {Θ : ThetaKernel V S X} {φ : X}

/-- **Kernels of target-bounded data are bounded along the unipotent radical.** For a theta kernel
`Θ` of `V` and `S`, a target-bounded datum `φ` and `g ∈ G(s)`, the kernel `θ(ω(n(c, b) g, h) φ)` is
bounded uniformly in the adelic matrices `c`, `b` and in `h ∈ G(σ)`. -/
theorem exists_norm_le_adelicUnipotent_mul (hφ : Θ.IsTargetBounded φ)
    (g : adelicUnitaryGroup E s) :
    ∃ C : ℝ, ∀ (c : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E])
      (b : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) (h : adelicUnitaryGroup E σ),
      ‖Θ.θ (Θ.ω (D.adelicUnipotent hj c b * g, h) φ)‖ ≤ C := by
  -- A rational point moves `n(c, b)` into a fixed compact set.
  obtain ⟨K, hK, hcover⟩ := D.exists_isCompact_adelicUnipotent_mul_mem hj
  obtain ⟨C, hC⟩ := hφ.exists_norm_le_of_isCompact (hK.image (continuous_mul_const g))
  refine ⟨C, fun c b h ↦ ?_⟩
  obtain ⟨y, z, hγ, hmem⟩ := hcover c b
  exact hC _ hγ _ ⟨_, hmem, mul_assoc _ _ g⟩ h

/-- **The constant term of a theta integral is the integral of the constant terms of the
kernels.** For a theta kernel `Θ` of `V` and `S`, a finite measure `ν` on `G(σ)`, a target-bounded
datum `φ` and `g ∈ G(s)`, the mean over `c ∈ M_{n₀ × p}(𝔸) / M_{n₀ × p}(E)` of the Fourier
coefficient at `0` along the centre of the theta integral `I(φ)(k) = ∫ θ(ω(k, h) φ) dν(h)`, at
`n(x₀⁻¹ c, 0) g`, is the integral over `h` of the same mean for the kernel `k ↦ θ(ω(k, h) φ)`. -/
theorem quotientMean_centerCoeff_zero_thetaIntegral [MeasurableSpace (adelicUnitaryGroup E σ)]
    [OpensMeasurableSpace (adelicUnitaryGroup E σ)] (ν : Measure (adelicUnitaryGroup E σ))
    [IsFiniteMeasure ν] (hφ : Θ.IsTargetBounded φ) (g : adelicUnitaryGroup E s) :
    (principalMatrixProdSubgroup E n₀ p).quotientMean (fun c ↦
        D.centerCoeff 0 (Θ.thetaIntegral ν φ) (D.adelicUnipotent hj
          ((V₀.frame.1 : Matrix n₀ n₀ (InfiniteAdeleRing E))⁻¹ * c.1,
            (V₀.frame.2 : Matrix n₀ n₀ 𝔸ᶠ[E])⁻¹ * c.2) 0 * g)) =
      ∫ h, (principalMatrixProdSubgroup E n₀ p).quotientMean (fun c ↦
        D.centerCoeff 0 (fun k ↦ Θ.θ (Θ.ω (k, h) φ)) (D.adelicUnipotent hj
          ((V₀.frame.1 : Matrix n₀ n₀ (InfiniteAdeleRing E))⁻¹ * c.1,
            (V₀.frame.2 : Matrix n₀ n₀ 𝔸ᶠ[E])⁻¹ * c.2) 0 * g)) ∂ν := by
  -- `N c = n(x₀⁻¹ c, 0) g`, kept opaque.
  obtain ⟨N, hN_def⟩ : ∃ N : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E] →
      adelicUnitaryGroup E s, ∀ c, N c = D.adelicUnipotent hj
        ((V₀.frame.1 : Matrix n₀ n₀ (InfiniteAdeleRing E))⁻¹ * c.1,
          (V₀.frame.2 : Matrix n₀ n₀ 𝔸ᶠ[E])⁻¹ * c.2) 0 * g := ⟨_, fun _ ↦ rfl⟩
  simp only [← hN_def]
  have hN : Continuous N := by
    simp only [funext hN_def]
    exact ((D.continuous_adelicUnipotent hj).comp (((continuous_const.matrix_mul
      continuous_fst).prodMk (continuous_const.matrix_mul continuous_snd)).prodMk
        continuous_const)).mul continuous_const
  have hΓ (h : adelicUnitaryGroup E σ) (γ) (hγ : γ ∈ V.rationalPoints) (k) :
      Θ.θ (Θ.ω (γ * k, h) φ) = Θ.θ (Θ.ω (k, h) φ) :=
    Θ.theta_omega_rationalPoints_mul hγ k h φ
  -- The kernel `K M c h = θ(ω(z_D(M) N c, h) φ)` along the radical is continuous, invariant under
  -- the rational points of the centre, and bounded, since `z_D(M) n(x₀⁻¹ c, 0)` is a unipotent
  -- element.
  obtain ⟨K, hK_def⟩ : ∃ K : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E] →
      Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E] → adelicUnitaryGroup E σ → ℂ,
      ∀ M c h, K M c h = Θ.θ (Θ.ω (D.adelicCenter M * N c, h) φ) := ⟨_, fun _ _ _ ↦ rfl⟩
  have hK : Continuous fun x : (Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) ×
      (Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E]) × adelicUnitaryGroup E σ ↦
      K x.1 x.2.1 x.2.2 := by
    simp only [hK_def]
    fun_prop
  have hK_per (c h M) : ∀ γ ∈ principalMatrixProdSubgroup E p p, K (M + γ) c h = K M c h :=
    fun γ hγ ↦ by
      simp only [hK_def, D.apply_adelicCenter_add_mul (f := fun k ↦ Θ.θ (Θ.ω (k, h) φ)) (hΓ h)
        (N c) M hγ]
  obtain ⟨C, hC⟩ := D.exists_norm_le_adelicUnipotent_mul hj hφ g
  have hK_le (M c h) : ‖K M c h‖ ≤ C := by
    obtain ⟨c', b', hcb⟩ : ∃ c' b', D.adelicCenter M * D.adelicUnipotent hj
        ((V₀.frame.1 : Matrix n₀ n₀ (InfiniteAdeleRing E))⁻¹ * c.1,
          (V₀.frame.2 : Matrix n₀ n₀ 𝔸ᶠ[E])⁻¹ * c.2) 0 = D.adelicUnipotent hj c' b' :=
      ⟨_, _, by
        rw [D.adelicCenter_eq_adelicUnipotent_smul hj]
        exact D.adelicUnipotent_mul_adelicUnipotent hj _ _ _ _⟩
    rw [hK_def, hN_def, ← mul_assoc, hcb]
    exact hC c' b' h
  have hG (c h) : D.centerCoeff 0 (fun k ↦ Θ.θ (Θ.ω (k, h) φ)) (N c) =
      (principalMatrixProdSubgroup E p p).quotientMean fun M ↦ K M c h := by
    simp only [centerCoeff_zero, hK_def]
  -- Exchange the mean over the centre, at each `c`, with the integral over `h`.
  have h_inner (c) : D.centerCoeff 0 (Θ.thetaIntegral ν φ) (N c) =
      ∫ h, D.centerCoeff 0 (fun k ↦ Θ.θ (Θ.ω (k, h) φ)) (N c) ∂ν := by
    simp only [centerCoeff_zero, ThetaKernel.thetaIntegral_def, hG, ← hK_def]
    exact AddSubgroup.quotientMean_integral _ ν (F := fun M h ↦ K M c h)
      (hK.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)))
      (fun M h γ hγ ↦ hK_per c h M γ hγ) (integrable_const C) (fun M h ↦ hK_le M c h)
  -- Then exchange the mean over `c`, under which the coefficients are periodic.
  simp only [h_inner]
  refine AddSubgroup.quotientMean_integral _ ν ?_ (fun c h γ hγ ↦ ?_) (integrable_const C) ?_
  · simp only [Function.uncurry_def, hG]
    exact AddSubgroup.continuous_quotientMean _ (fun x M γ hγ ↦ hK_per x.1 x.2 M γ hγ)
      (hK.comp (continuous_snd.prodMk continuous_fst))
  · simp only [hN_def]
    exact D.centerCoeff_zero_adelicUnipotent_add hj (f := fun k ↦ Θ.θ (Θ.ω (k, h) φ)) (hΓ h) c hγ g
  · exact fun c h ↦ hG c h ▸ AddSubgroup.norm_quotientMean_le _ fun M ↦ hK_le M c h

end TauCeti.IsotropicSplitting
