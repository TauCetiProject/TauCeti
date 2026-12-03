/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.Fourier.RieszTransform.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Basic
import TauCeti.Analysis.Distribution.TemperedDistribution.Deriv
import TauCeti.Analysis.Fourier.Postcomposition
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Complexification
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Multilinear
import TauCeti.Analysis.PDE.Incompressible.Fourier
import TauCeti.Analysis.Sobolev.WeakDeriv.TemperedDistribution

/-!
# The gradient of a solenoidal field in terms of its vorticity

Let `E` be a finite-dimensional real inner product space, and let `u ∈ L²(E; E)` be solenoidal with
weak derivative `U ∈ L²`, so that `u ∈ H¹_σ`. Its vorticity tensor is `Ω = U - U†`, with entries
`Ωⱼₐ = ∂ₐuⱼ - ∂ⱼuₐ` in an orthonormal basis. Since `div u = 0`, `Δuⱼ = ∑ₐ ∂ₐ Ωⱼₐ`, so the
derivative of `u` is recovered from `Ω` by operators of order zero:

`∂ₖuⱼ = ∂ₖ Δ⁻¹ ∑ₐ ∂ₐ Ωⱼₐ = -∑ₐ Rₖ Rₐ Ωⱼₐ`,

where `Rₖ` is the Riesz transform with symbol `-i ξₖ / ‖ξ‖`. On the Fourier side this is the
identity `ξₖ ûⱼ = ∑ₐ (ξₖ ξₐ / ‖ξ‖²) (ξₐ ûⱼ - ξⱼ ûₐ)`, which holds because `∑ₐ ξₐ ûₐ = 0`.

The Riesz transforms are bounded on `Lᵖ` for `1 < p < ∞`, so the gradient of a solenoidal field
is controlled by its vorticity in every such `Lᵖ`:

`‖∇u‖_p ≤ C ‖Ω‖_p`,

with `C` depending only on `E` and `p`. In particular `∇u ∈ Lᵖ` whenever `Ω ∈ Lᵖ`. The hypothesis
`u ∈ L²` excludes the nonzero linear fields `u x = A x` with `A` symmetric and traceless, which are
solenoidal and irrotational. The Riesz transforms are not bounded on `L^∞`; at `p = ∞` the
corresponding estimate is the logarithmic one of Beale, Kato and Majda
(`TauCeti.exists_lpNorm_weakFDeriv_top_le_mul_posLog`).

Pointwise norms of operators are operator norms. Entries of real fields are regarded as complex
functions, so that the Riesz transforms act on them.

## Main statements

* `TauCeti.IsSolenoidalOn.compLp_weakFDeriv_eq_neg_sum_rieszTransform`: the identity
  `⟪e, U v⟫ = -∑ₖ R_v Rₖ ⟪e, Ω bₖ⟫` for an orthonormal basis `bₖ` and vectors `e`, `v`.
* `TauCeti.exists_eLpNorm_weakFDeriv_le_eLpNorm_sub_adjoint`: the bound
  `‖U‖_p ≤ C ‖U - U†‖_p` for `1 < p < ∞`.
* `TauCeti.IsSolenoidalOn.memLp_weakFDeriv_of_memLp_sub_adjoint`: `U ∈ Lᵖ` whenever `U - U† ∈ Lᵖ`.

## References

* A. J. Majda and A. L. Bertozzi, *Vorticity and Incompressible Flow*, Cambridge University
  Press (2002), Chapter 2 (the Biot–Savart law, and the velocity gradient as a singular integral
  of the vorticity).
* E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Princeton
  University Press (1970), Chapter III, §1 (the Riesz transforms on `Lᵖ`).
-/

public section

noncomputable section

open ContinuousLinearMap MeasureTheory
open scoped ENNReal NNReal FourierTransform InnerProductSpace RealInnerProductSpace Real

namespace TauCeti

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Fintype ι]
  {u : Lp E 2 (volume : Measure E)} {U : E → E →L[ℝ] E}

/-- A solenoidal field on the Fourier side, in the coordinates of an orthonormal basis:
`∑ₖ ⟪ξ, bₖ⟫ ûₖ(ξ) = 0` for almost every `ξ`. -/
private theorem IsSolenoidalOn.ae_sum_inner_mul_fourier_eq_zero (hdiv : IsSolenoidalOn volume ⊤ u)
    (b : OrthonormalBasis ι ℝ E) :
    ∀ᵐ ξ, ∑ k, (⟪ξ, b k⟫ : ℂ) * 𝓕 ((Complex.ofRealCLM ∘L innerSL ℝ (b k)).compLp u) ξ = 0 := by
  filter_upwards [mem_solenoidalLp_two_iff_ae_inner_fourier_eq_zero.1
      (mem_solenoidalLp_iff.2 hdiv),
    ae_all_iff.2 fun k ↦ Lp.coeFn_fourier_ofRealCLM_comp_innerSL_compLp (b k) u] with ξ h₁ h₂
  rw [← h₁, b.inner_toLp_ofReal_eq_sum ξ]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [h₂ k]

/-- **The derivative of a solenoidal field in terms of its vorticity.** Let `u ∈ L²(E; E)` be
solenoidal with weak derivative `U ∈ L²`. For every orthonormal basis `bₖ` and all vectors `e` and
`v`, the entry `⟪e, U v⟫ = ∂_v ⟪e, u⟫` is `-∑ₖ R_v Rₖ ⟪e, Ω bₖ⟫`, where `Ω = U - U†` has entries
`⟪e, Ω bₖ⟫ = ⟪e, U bₖ⟫ - ⟪bₖ, U e⟫`. For `e = bⱼ` and `v = bₖ` this is `∂ₖuⱼ = -∑ₐ Rₖ Rₐ Ωⱼₐ`.
The entries are regarded as complex functions. -/
theorem IsSolenoidalOn.compLp_weakFDeriv_eq_neg_sum_rieszTransform
    (hdiv : IsSolenoidalOn volume ⊤ u) (hU : HasWeakFDerivOn volume ⊤ u U)
    (hU₂ : MemLp U 2 volume) (b : OrthonormalBasis ι ℝ E) (e v : E) :
    ((Complex.ofRealCLM ∘L innerSL ℝ e) ∘L apply ℝ E v).compLp (hU₂.toLp U) =
      -∑ k, rieszTransform ℂ v (rieszTransform ℂ (b k)
        (((Complex.ofRealCLM ∘L innerSL ℝ e) ∘L apply ℝ E (b k)).compLp (hU₂.toLp U) -
          ((Complex.ofRealCLM ∘L innerSL ℝ (b k)) ∘L apply ℝ E e).compLp (hU₂.toLp U))) := by
  -- The components `f w = ⟪w, u⟫` and the entries `g w y = ⟪w, U y⟫ = ∂_y f w`.
  set f : E → Lp ℂ 2 (volume : Measure E) := fun w ↦ (Complex.ofRealCLM ∘L innerSL ℝ w).compLp u
  set g : E → E → Lp ℂ 2 (volume : Measure E) := fun w y ↦
    ((Complex.ofRealCLM ∘L innerSL ℝ w) ∘L apply ℝ E y).compLp (hU₂.toLp U)
  have hg (w y : E) : (𝓕 (g w y) : Lp ℂ 2 (volume : Measure E)) =ᵐ[volume]
      fun ξ ↦ (2 * π * Complex.I * ⟪ξ, y⟫) • 𝓕 (f w) ξ :=
    Lp.coeFn_fourier_of_lineDerivOp_eq
      (hU.lineDerivOp_toTemperedDistribution_compLp_eq hU₂ (Complex.ofRealCLM ∘L innerSL ℝ w) y)
  simp only [rieszTransform_rieszTransform_apply, Finset.sum_neg_distrib, neg_neg]
  suffices h : 𝓕 (g e v) = ∑ k, (hessianSymbolLp v (b k) • (𝓕 (g e (b k)) - 𝓕 (g (b k) e)) :
      Lp ℂ 2 (volume : Measure E)) by
    simp only [← FourierTransform.fourier_sub, ← Lp.fourier_fourierMultiplierCLM,
      ← FourierTransform.fourier_sum] at h
    simpa only [FourierTransform.fourierInv_fourier_eq] using congrArg 𝓕⁻ h
  apply Lp.ext
  filter_upwards [hg e v, ae_all_iff.2 fun k ↦ hg e (b k), ae_all_iff.2 fun k ↦ hg (b k) e,
    Lp.coeFn_fun_finsetSum Finset.univ fun k ↦ (hessianSymbolLp v (b k) •
      (𝓕 (g e (b k)) - 𝓕 (g (b k) e)) : Lp ℂ 2 (volume : Measure E)),
    ae_all_iff.2 fun k ↦ Lp.coeFn_lpSMul (r := 2) (hessianSymbolLp v (b k))
      (𝓕 (g e (b k)) - 𝓕 (g (b k) e)),
    ae_all_iff.2 fun k ↦ Lp.coeFn_sub (𝓕 (g e (b k))) (𝓕 (g (b k) e)),
    ae_all_iff.2 fun k ↦ coeFn_hessianSymbolLp v (b k), hdiv.ae_sum_inner_mul_fourier_eq_zero b]
    with ξ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  simp only [h₁, h₄, h₅, Pi.smul_apply', h₆, Pi.sub_apply, h₂, h₃, h₇, smul_eq_mul,
    hessianSymbol_apply]
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp
  -- `∑ₖ ⟪ξ, bₖ⟫² = ‖ξ‖²`.
  have hnorm : ∑ k, (⟪ξ, b k⟫ : ℂ) * ⟪ξ, b k⟫ = (‖ξ‖ : ℂ) ^ 2 := by
    have h := b.sum_inner_mul_inner ξ ξ
    simp only [real_inner_comm ξ, real_inner_self_eq_norm_sq] at h
    exact_mod_cast (by simpa only [real_inner_comm ξ] using h)
  calc 2 * π * Complex.I * ⟪ξ, v⟫ * 𝓕 (f e) ξ
      = 2 * π * Complex.I * ⟪ξ, v⟫ / (‖ξ‖ : ℂ) ^ 2 *
          ((∑ k, (⟪ξ, b k⟫ : ℂ) * ⟪ξ, b k⟫) * 𝓕 (f e) ξ -
            ⟪ξ, e⟫ * ∑ k, (⟪ξ, b k⟫ : ℂ) * 𝓕 (f (b k)) ξ) := by
        rw [hnorm, h₈]
        field_simp
        ring
    _ = _ := by
        rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        push_cast
        ring

/-- The antisymmetrized entry `⟪e, U w⟫ - ⟪w, U e⟫ = ⟪e, (U - U†) w⟫` of `U` has `Lᵖ` norm at most
that of `U - U†`, for unit vectors `e` and `w`. -/
private theorem eLpNorm_compLp_sub_compLp_le {p : ℝ≥0∞} (hU₂ : MemLp U 2 volume) {e w : E}
    (he : ‖e‖ = 1) (hw : ‖w‖ = 1) :
    eLpNorm (((Complex.ofRealCLM ∘L innerSL ℝ e) ∘L apply ℝ E w).compLp (hU₂.toLp U) -
        ((Complex.ofRealCLM ∘L innerSL ℝ w) ∘L apply ℝ E e).compLp (hU₂.toLp U)) p volume ≤
      eLpNorm (fun x ↦ U x - adjoint (U x)) p volume := by
  refine eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_
  filter_upwards [Lp.coeFn_sub
      (((Complex.ofRealCLM ∘L innerSL ℝ e) ∘L apply ℝ E w).compLp (hU₂.toLp U))
      (((Complex.ofRealCLM ∘L innerSL ℝ w) ∘L apply ℝ E e).compLp (hU₂.toLp U)),
    ((Complex.ofRealCLM ∘L innerSL ℝ e) ∘L apply ℝ E w).coeFn_compLp (hU₂.toLp U),
    ((Complex.ofRealCLM ∘L innerSL ℝ w) ∘L apply ℝ E e).coeFn_compLp (hU₂.toLp U),
    hU₂.coeFn_toLp] with x hsub h₁ h₂ hx
  have hentry : ⟪e, U x w⟫ - ⟪w, U x e⟫ = ⟪e, (U x - adjoint (U x)) w⟫ := by
    rw [sub_apply, inner_sub_right, adjoint_inner_right, real_inner_comm (U x e)]
  simp only [hsub, Pi.sub_apply, h₁, h₂, hx, comp_apply, apply_apply, innerSL_apply_apply,
    Complex.ofRealCLM_apply, ← Complex.ofReal_sub, hentry, Complex.norm_real]
  refine (norm_inner_le_norm _ _).trans ?_
  simpa [he, hw] using (U x - adjoint (U x)).le_opNorm w

/-- The `Lᵖ` bound for one entry of the derivative, from the Riesz-transform identity. -/
private theorem eLpNorm_inner_weakFDeriv_le {p : ℝ≥0∞} (hp : 1 ≤ p) {C : ℝ≥0}
    (hC : ∀ (v : E) (f : Lp ℂ 2 (volume : Measure E)),
      eLpNorm (rieszTransform ℂ v f) p volume ≤ C * ‖v‖₊ * eLpNorm f p volume)
    (hdiv : IsSolenoidalOn volume ⊤ u) (hU : HasWeakFDerivOn volume ⊤ u U)
    (hU₂ : MemLp U 2 volume) (b : OrthonormalBasis ι ℝ E) {e v : E} (he : ‖e‖ = 1)
    (hv : ‖v‖ = 1) :
    eLpNorm (fun x ↦ ⟪e, U x v⟫) p volume ≤
      Fintype.card ι * (C * C) * eLpNorm (fun x ↦ U x - adjoint (U x)) p volume := by
  set Ω : E → E →L[ℝ] E := fun x ↦ U x - adjoint (U x)
  set ω : ι → Lp ℂ 2 (volume : Measure E) := fun k ↦
    ((Complex.ofRealCLM ∘L innerSL ℝ e) ∘L apply ℝ E (b k)).compLp (hU₂.toLp U) -
      ((Complex.ofRealCLM ∘L innerSL ℝ (b k)) ∘L apply ℝ E e).compLp (hU₂.toLp U)
  have hω (k : ι) : eLpNorm (ω k) p volume ≤ eLpNorm Ω p volume :=
    eLpNorm_compLp_sub_compLp_le hU₂ he (b.norm_eq_one k)
  have hR (k : ι) : eLpNorm (rieszTransform ℂ v (rieszTransform ℂ (b k) (ω k))) p volume ≤
      C * C * eLpNorm Ω p volume := by
    have hv' : ‖v‖₊ = 1 := Subtype.ext hv
    have hb' : ‖b k‖₊ = 1 := Subtype.ext (b.norm_eq_one k)
    calc _ ≤ C * ‖v‖₊ * (C * ‖b k‖₊ * eLpNorm (ω k) p volume) :=
          (hC v _).trans (by gcongr; exact hC (b k) (ω k))
      _ ≤ C * C * eLpNorm Ω p volume := by
          simp only [hv', hb', ENNReal.coe_one, mul_one]
          rw [← mul_assoc]
          gcongr
          exact hω k
  have hid := hdiv.compLp_weakFDeriv_eq_neg_sum_rieszTransform hU hU₂ b e v
  calc eLpNorm (fun x ↦ ⟪e, U x v⟫) p volume
      = eLpNorm (((Complex.ofRealCLM ∘L innerSL ℝ e) ∘L apply ℝ E v).compLp (hU₂.toLp U)) p
          volume := by
        refine eLpNorm_congr_norm_ae ((innerSL ℝ e ∘L apply ℝ E v).continuous
          |>.comp_aestronglyMeasurable hU₂.aestronglyMeasurable) (Lp.aestronglyMeasurable _) ?_
        filter_upwards [((Complex.ofRealCLM ∘L innerSL ℝ e) ∘L apply ℝ E v).coeFn_compLp
          (hU₂.toLp U), hU₂.coeFn_toLp] with x h₁ hx
        simp [h₁, hx]
    _ = eLpNorm (∑ k, ⇑(rieszTransform ℂ v (rieszTransform ℂ (b k) (ω k)))) p volume := by
        rw [hid, eLpNorm_congr_ae (Lp.coeFn_neg _), eLpNorm_neg]
        exact eLpNorm_congr_ae (Lp.coeFn_finsetSum _ _)
    _ ≤ ∑ k, eLpNorm (rieszTransform ℂ v (rieszTransform ℂ (b k) (ω k))) p volume :=
        eLpNorm_sum_le hp
    _ ≤ ∑ _k : ι, C * C * eLpNorm Ω p volume := Finset.sum_le_sum fun k _ ↦ hR k
    _ = Fintype.card ι * (C * C) * eLpNorm Ω p volume := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

/-- **The `Lᵖ` bound for the gradient of a solenoidal field by its vorticity.** For
`1 < p < ∞` there is a constant `C`, depending only on `E` and `p`, such that every solenoidal
`u ∈ L²(E; E)` with weak derivative `U ∈ L²` satisfies `‖U‖_p ≤ C ‖U - U†‖_p`. The pointwise
norms are operator norms. -/
theorem exists_eLpNorm_weakFDeriv_le_eLpNorm_sub_adjoint {p : ℝ≥0∞} (hp : 1 < p)
    (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ {u : Lp E 2 (volume : Measure E)} {U : E → E →L[ℝ] E},
      IsSolenoidalOn volume ⊤ u → HasWeakFDerivOn volume ⊤ u U → MemLp U 2 volume →
      eLpNorm U p volume ≤ C * eLpNorm (fun x ↦ U x - adjoint (U x)) p volume := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · -- In dimension zero every operator vanishes.
    refine ⟨0, fun {u U} _ _ hU₂ ↦ ?_⟩
    refine (eLpNorm_mono_ae_real (g := 0) hU₂.aestronglyMeasurable
      (.of_forall fun x ↦ ?_)).trans ?_
    · simp [Subsingleton.elim (U x) 0]
    · simp
  obtain ⟨C, hC⟩ := exists_eLpNorm_rieszTransform_le (E := E) (F := ℂ) hp hp_top
  set b := stdOrthonormalBasis ℝ E
  refine ⟨Module.finrank ℝ E ^ 3 * (C * C), fun {u U} hdiv hU hU₂ ↦ ?_⟩
  set Ω : E → E →L[ℝ] E := fun x ↦ U x - adjoint (U x)
  -- `‖U x‖` is at most the sum of the absolute values of the entries `⟪bⱼ, U x bₗ⟫`, and each entry
  -- is bounded by `eLpNorm_inner_weakFDeriv_le`.
  calc eLpNorm U p volume
      ≤ eLpNorm (∑ l, ∑ j, fun x ↦ ‖⟪b j, U x (b l)⟫‖) p volume := by
        refine eLpNorm_mono_ae_real hU₂.aestronglyMeasurable (.of_forall fun x ↦ ?_)
        simpa using (U x).opNorm_le_sum_sum_norm_inner_orthonormalBasis b b
    _ ≤ ∑ l, eLpNorm (∑ j, fun x ↦ ‖⟪b j, U x (b l)⟫‖) p volume := eLpNorm_sum_le hp.le
    _ ≤ ∑ l, ∑ j, eLpNorm (fun x ↦ ‖⟪b j, U x (b l)⟫‖) p volume :=
        Finset.sum_le_sum fun l _ ↦ eLpNorm_sum_le hp.le
    _ ≤ ∑ _l : Fin (Module.finrank ℝ E), ∑ _j : Fin (Module.finrank ℝ E),
          Module.finrank ℝ E * (C * C) * eLpNorm Ω p volume := by
        gcongr with l _ j _
        rw [eLpNorm_norm (fun x ↦ ⟪b j, U x (b l)⟫) ((innerSL ℝ (b j) ∘L apply ℝ E (b l)).continuous
          |>.comp_aestronglyMeasurable hU₂.aestronglyMeasurable)]
        simpa only [Fintype.card_fin] using eLpNorm_inner_weakFDeriv_le hp.le hC hdiv hU hU₂ b
          (b.norm_eq_one j) (b.norm_eq_one l)
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

/-- **The gradient of a solenoidal field is in `Lᵖ` when its vorticity is.** For `1 < p < ∞`, if
`u ∈ L²(E; E)` is solenoidal with weak derivative `U ∈ L²` and `U - U† ∈ Lᵖ`, then `U ∈ Lᵖ`. -/
theorem IsSolenoidalOn.memLp_weakFDeriv_of_memLp_sub_adjoint {p : ℝ≥0∞} (hp : 1 < p)
    (hp_top : p ≠ ∞) (hdiv : IsSolenoidalOn volume ⊤ u) (hU : HasWeakFDerivOn volume ⊤ u U)
    (hU₂ : MemLp U 2 volume) (hΩ : MemLp (fun x ↦ U x - adjoint (U x)) p volume) :
    MemLp U p volume := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_weakFDeriv_le_eLpNorm_sub_adjoint (E := E) hp hp_top
  exact (hC hdiv hU hU₂).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hΩ)

end TauCeti
