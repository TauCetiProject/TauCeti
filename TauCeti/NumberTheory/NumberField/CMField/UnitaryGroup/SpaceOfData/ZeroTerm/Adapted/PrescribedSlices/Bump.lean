/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.DualPair.ExchangeSection
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.PrescribedSlices
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.Analysis.Matrix.ContDiff
import TauCeti.Topology.Algebra.Support

/-!
# Real slices given by a bump function on frames

Let `D` be a base-adapted splitting of a framed hermitian space `V` over `V₀` along `b`, and `U` a
framed hermitian space on the same index type `b`, so that the real slices of `Hom(V, U)` along `D`
are functions of a family `x = (x_w)_w` of square matrices, one for each infinite place. For a bump
function `σ` on `r × b` frames that is `1` at a frame `X` with a left inverse, and exponents `N_w`,
there is a Fock vector with finite moments whose slice at `x` is a positive multiple of
`∏_w σ(X x_w) |det x_w|^{2 N_w} v`, and whose slice at `0` for the splitting `D` with its frames
exchanged is `v`.

## Main results

* `IsBaseAdapted.exists_hasFiniteMoments_homSource_mixedModel_slice_eq_bump`, in the namespace
  `TauCeti.IsotropicSplitting`: this vector exists.

## References

Ported from `New.Exchange.exists_isSchwartzVector_realSlice_bump` in
`src/New/Determinant/Exchange/RealVectors.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). The source has the frame `X = (1, 0)` and a
bump function on families of frames; here `X` is any frame with a left inverse, and the bump
function on families is a product over the places.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix MeasureTheory NumberField
open scoped Matrix.Norms.Frobenius NumberField.AdeleRing

namespace TauCeti

/-- For a bump function `σ` on frames that is `1` at a frame `X` with a left inverse, some positive
multiple of `∏_w σ(X x_w) |det x_w|^{2 N_w}` is a smooth function with compact support and integral
one of the family `x` of square matrices, for the measure `π^{-n} dx`. -/
private theorem exists_pos_smul_prod_bump {T r b : Type*} [Fintype T] [Fintype r] [Fintype b]
    [DecidableEq b] {X : Matrix r b ℂ} {L : Matrix b r ℂ} (hL : L * X = 1) {σ : Matrix r b ℂ → ℝ}
    (hσ : ContDiff ℝ (⊤ : ℕ∞) σ) (hσ_supp : HasCompactSupport σ) (hσ_nonneg : ∀ Y, 0 ≤ σ Y)
    (hσ_one : σ X = 1) (N : T → ℕ) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ τ : (T × b × b → ℂ) → ℂ, ContDiff ℝ (⊤ : ℕ∞) τ ∧ HasCompactSupport τ ∧
      ∫ a, τ a ∂Fock.measure _ = 1 ∧ ∀ a, τ a = (κ * ∏ w,
        (σ (X * curryCLE ℂ T b b a w) *
          ‖(curryCLE ℂ T b b a w).det‖ ^ (2 * N w)) : ℝ) := by
  let f (w : T) (x : Matrix b b ℂ) : ℝ := σ (X * x) * ‖x.det‖ ^ (2 * N w)
  let F (a : T × b × b → ℂ) : ℝ := ∏ w, f w (curryCLE ℂ T b b a w)
  have hf (w : T) : ContDiff ℝ (⊤ : ℕ∞) (f w) := by
    have h_entry (i j : b) : ContDiff ℝ (⊤ : ℕ∞) fun x : Matrix b b ℂ ↦ x i j :=
      (entryLinearMap ℝ ℂ i j).toContinuousLinearMap.contDiff
    have h_det : ContDiff ℝ (⊤ : ℕ∞) fun x : Matrix b b ℂ ↦ x.det := .matrix_det h_entry
    simp only [f, pow_mul]
    exact (hσ.comp (contDiff_frobenius_mul.comp (contDiff_const.prodMk contDiff_id))).mul
      ((h_det.norm_sq ℝ).pow _)
  have hf_supp (w : T) : HasCompactSupport (f w) := by
    -- `x = L (X x)` is recovered from the frame `X x` in the support of `σ`.
    refine .of_support_subset_isCompact
      (hσ_supp.image (continuous_const.matrix_mul continuous_id : Continuous fun Y ↦ L * Y))
      fun x hx ↦ ⟨X * x, subset_tsupport _ (left_ne_zero_of_mul hx), ?_⟩
    dsimp only
    rw [← Matrix.mul_assoc, hL, Matrix.one_mul]
  have hF : ContDiff ℝ (⊤ : ℕ∞) F :=
    contDiff_prod fun w _ ↦ (hf w).comp
      (contDiff_pi.1 ((curryCLE ℂ T b b).contDiff.restrict_scalars ℝ) w)
  have hF_supp : HasCompactSupport F :=
    (HasCompactSupport.fintype_prod hf_supp).comp_homeomorph (curryCLE ℂ T b b).toHomeomorph
  have hF_pos : 0 < ∫ a, F a ∂Fock.measure (T × b × b) := by
    refine hF.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hF_supp
      (fun a ↦ Finset.prod_nonneg fun w _ ↦ mul_nonneg (hσ_nonneg _) (by positivity))
      (x := (curryCLE ℂ T b b).symm fun _ ↦ 1) ?_
    simp [F, f, hσ_one]
  refine ⟨(∫ a, F a ∂Fock.measure (T × b × b))⁻¹, inv_pos.2 hF_pos,
    fun a ↦ ((∫ a, F a ∂Fock.measure (T × b × b))⁻¹ * F a : ℝ),
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hF),
    hF_supp.mul_left.comp_left Complex.ofReal_zero, ?_,
    fun a ↦ by simp only [F, f]⟩
  rw [integral_complex_ofReal, integral_const_mul, inv_mul_cancel₀ hF_pos.ne', Complex.ofReal_one]

namespace IsotropicSplitting

open FramedHermitianSpace ReproducingModel WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] [DecidableEq (InfinitePlace E)]
  {n n₀ b r : Type*} [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype b]
  [DecidableEq b] [Fintype r] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {s' : b → ℤˣ}
  {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀} {Φ : CMType E} (W : WeilData Φ)
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  {D : IsotropicSplitting V.gram V₀.gram b} (hD : IsBaseAdapted V V₀ D)
  (U : FramedHermitianSpace E s')
  (μ : Measure (((b × b → InfiniteAdeleRing E) × (b × b → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (b × b)).rationalVectors.range))
  [IsProbabilityMeasure μ] [μ.IsAddRightInvariant]
  {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ} {θ₀ : W.spaceOfData (pairSigns s' s₀) →L[ℂ] ℂ}
  (hθ : IsLatticeInvariant (V.hom U).rationalVectors θ)
  {ν₀ : Measure (((b × n₀ → InfiniteAdeleRing E) × (b × n₀ → 𝔸ᶠ[E])) ⧸
    (V₀.hom U).rationalVectors.range)}
  [IsProbabilityMeasure ν₀] [ν₀.IsAddRightInvariant]
  (hθ₀ : IsThetaFunctional (V₀.hom U).rationalVectors ν₀ θ₀)
  (hT0 : (D.homSource U).slice W μ θ θ₀ 0 ≠ 0)
  (hT'0 : (D.swap.homSource U).slice W μ θ θ₀ 0 ≠ 0)

/-- **Real slices given by a bump function on frames.** Let `σ ≥ 0` be a smooth function with
compact support on `r × b` frames, equal to `1` at a frame `X` with a left inverse `L`, let `N_w`
be exponents at the infinite places and `v` a Fock vector with finite moments. There are `κ > 0`
and a Fock vector `Λ` with finite moments whose real slice at the family `x` of square matrices,
for the splitting of `Hom(V, U)` induced by `D`, is `κ ∏_w σ(X x_w) |det x_w|^{2 N_w} v`, and whose
real slice at `0` for the splitting induced by `D` with its frames exchanged is `v`. -/
theorem IsBaseAdapted.exists_hasFiniteMoments_homSource_mixedModel_slice_eq_bump {X : Matrix r b ℂ}
    {L : Matrix b r ℂ} (hL : L * X = 1) {σ : Matrix r b ℂ → ℝ} (hσ : ContDiff ℝ (⊤ : ℕ∞) σ)
    (hσ_supp : HasCompactSupport σ) (hσ_nonneg : ∀ Y, 0 ≤ σ Y) (hσ_one : σ X = 1)
    (N : InfinitePlace E → ℕ)
    {v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns s' s₀))}
    (hv : Fock.HasFiniteMoments v) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ Λ, Fock.HasFiniteMoments Λ ∧
      ((isAdapted_homSource D.swap U hD.swap).mixedModel W h₄ h₇
        ((D.swap.homSource U).isMixedLaw_slice W μ hθ hθ₀) hT'0).slice 0 Λ = v ∧
      ∀ a, ((isAdapted_homSource D U hD).mixedModel W h₄ h₇
        ((D.homSource U).isMixedLaw_slice W μ hθ hθ₀) hT0).slice a Λ =
          ((κ * ∏ w, (σ (X * curryCLE ℂ (InfinitePlace E) b b a w) *
            ‖(curryCLE ℂ (InfinitePlace E) b b a w).det‖ ^ (2 * N w)) : ℝ) : ℂ) • v := by
  obtain ⟨κ, hκ, τ, hτ, hτ_supp, hτ_int, h_eq⟩ :=
    exists_pos_smul_prod_bump hL hσ hσ_supp hσ_nonneg hσ_one N
  obtain ⟨Λ, hΛ, hΛ₀, h_slice⟩ :=
    hD.exists_hasFiniteMoments_homSource_mixedModel_slice_eq W h₄ h₇ U μ hθ hθ₀
    hT0 hT'0 hτ hτ_supp hτ_int hv
  exact ⟨κ, hκ, Λ, hΛ, hΛ₀, fun a ↦ by rw [h_slice, h_eq]⟩

end IsotropicSplitting

end TauCeti
