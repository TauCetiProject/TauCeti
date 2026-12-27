/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.Sobolev.WeakDeriv.TemperedDistribution
import TauCeti.MeasureTheory.Function.Lp.FiniteDimensional
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
import TauCeti.MeasureTheory.Function.LpSeminorm.OperatorField.Basic

/-!
# The div–curl estimate on the whole space

Let `E` be a finite-dimensional real inner product space and `V` a real normed space. A
`V`-valued one-form on `E` is a map `u : E → E →L[ℝ] V`; its derivative is
`U : E → E →L[ℝ] E →L[ℝ] V`, with `U x v w = ∂ᵥ (u w)`. In an orthonormal basis `bₖ` of `E`, the
divergence and the exterior derivative of `u` are

`div u = ∑ₖ ∂ₖ uₖ = ∑ₖ U (bₖ) (bₖ)` and `du (v, w) = ∂ᵥ (u w) - ∂_w (u v) = (U - U.flip) v w`.

Since `Δ uⱼ = ∂ⱼ (div u) + ∑ₖ ∂ₖ (du)ₖⱼ`, the whole derivative is recovered from the divergence and
the exterior derivative by operators of order zero:

`∂ᵢ uⱼ = -Rᵢ Rⱼ (div u) - ∑ₖ Rᵢ Rₖ (du)ₖⱼ`,

where `Rᵢ` is the Riesz transform with symbol `-i ξᵢ / ‖ξ‖`. On the Fourier side this is the
identity `ξᵢ ûⱼ = (ξᵢ ξⱼ / ‖ξ‖²) ∑ₖ ξₖ ûₖ + ∑ₖ (ξᵢ ξₖ / ‖ξ‖²) (ξₖ ûⱼ - ξⱼ ûₖ)`. As the Riesz
transforms are bounded on `Lᵖ` for `1 < p < ∞`, the derivative of a one-form is controlled in
every such `Lᵖ` by its divergence and its exterior derivative:

`‖∇u‖_p ≤ C (‖div u‖_p + ‖du‖_p)`,

with `C` depending only on `E`, `V` and `p`, when `V` is finite-dimensional. This is the basic
elliptic estimate for the div–curl system `div u = f`, `du = ω`, and for connections in Coulomb
gauge, for which `div A = 0` and `dA = F - A ∧ A`, with `F` the curvature. The estimate is proved
for `u ∈ L²` with derivative in `L²`, which includes smooth compactly supported one-forms, and it
passes to `Lᵖ` limits of their derivatives. So it holds on the closure of the compactly supported
`C¹` one-forms in the norm `‖∇u‖_p`, which contains the homogeneous Sobolev spaces of one-forms in
which these are dense.

For divergence-free vector fields this is the estimate of the gradient by the vorticity,
`TauCeti.exists_eLpNorm_weakFDeriv_le_eLpNorm_sub_adjoint`, which is deduced from the estimate
here.

## Main statements

* `TauCeti.HasWeakFDerivOn.compLp_eq_neg_rieszTransform_sub_sum_rieszTransform`: the identity
  `∂ᵥ (u e) = -Rᵥ Rₑ (div u) - ∑ₖ Rᵥ Rₖ (du (bₖ, e))`, for the scalar components `ℓ ∘ u`.
* `TauCeti.exists_eLpNorm_weakFDeriv_le_eLpNorm_sum_add_eLpNorm_sub_flip`: the bound
  `‖U‖_p ≤ C (‖div u‖_p + ‖du‖_p)` for `1 < p < ∞`, `u ∈ L²` and `U ∈ L²`.
* `TauCeti.exists_eLpNorm_fderiv_le_eLpNorm_sum_add_eLpNorm_sub_flip`: the bound for compactly
  supported `C¹` one-forms.
* `TauCeti.eLpNorm_le_eLpNorm_sum_add_eLpNorm_sub_flip_of_tendsto`: the bound passes to `Lᵖ`
  limits of derivatives.
* `TauCeti.exists_eLpNorm_le_eLpNorm_sum_add_eLpNorm_sub_flip_of_tendsto_fderiv`: the bound on the
  `Lᵖ` closure of the derivatives of compactly supported `C¹` one-forms.

## References

* E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Princeton
  University Press (1970), Chapter III, §1 (the Riesz transforms on `Lᵖ`).
* S.-J. Oh and D. Tataru, *The hyperbolic Yang–Mills equation for connections in an arbitrary
  topological class*, Comm. Math. Phys. 365 (2019), arXiv:1709.08604, Section 3 (the proof of
  Lemma 3.13).
-/

public section

noncomputable section

open ContinuousLinearMap MeasureTheory Filter Topology
open scoped ENNReal NNReal FourierTransform RealInnerProductSpace Real

namespace TauCeti

variable {E V ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {u : E → E →L[ℝ] V} {U : E → E →L[ℝ] E →L[ℝ] V}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The Fourier side of the div–curl identity at a frequency `ξ`, for the transforms `F w` of the
components: `ξᵥ F e = (ξᵥ ξₑ / ‖ξ‖²) ∑ₖ ξₖ F bₖ + ∑ₖ (ξᵥ ξₖ / ‖ξ‖²) (ξₖ F e - ξₑ F bₖ)`, with the
factors `2πi` of the derivatives. -/
private theorem mul_inner_eq_hessianSymbol_mul_sum_add_sum (b : OrthonormalBasis ι ℝ E)
    (ξ v e : E) (F : E → ℂ) :
    2 * π * Complex.I * ⟪ξ, v⟫ * F e =
      ↑(⟪ξ, v⟫ * ⟪ξ, e⟫ / ‖ξ‖ ^ 2) * ∑ k, 2 * π * Complex.I * ⟪ξ, b k⟫ * F (b k) +
        ∑ k, ↑(⟪ξ, v⟫ * ⟪ξ, b k⟫ / ‖ξ‖ ^ 2) *
          (2 * π * Complex.I * ⟪ξ, b k⟫ * F e - 2 * π * Complex.I * ⟪ξ, e⟫ * F (b k)) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp
  -- `∑ₖ ⟪ξ, bₖ⟫² = ‖ξ‖²`.
  have hnorm : ∑ k, (⟪ξ, b k⟫ : ℂ) * ⟪ξ, b k⟫ = (‖ξ‖ : ℂ) ^ 2 := by
    simp_rw [← sq]
    exact_mod_cast b.sum_sq_inner_left ξ
  have hξ' : (‖ξ‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hξ
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  calc 2 * π * Complex.I * ⟪ξ, v⟫ * F e
      = 2 * π * Complex.I * ⟪ξ, v⟫ / (‖ξ‖ : ℂ) ^ 2 *
          ((∑ k, (⟪ξ, b k⟫ : ℂ) * ⟪ξ, b k⟫) * F e) := by
        rw [hnorm]
        field_simp
    _ = _ := by
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        push_cast
        field_simp
        ring

-- `compLp` is given its scalar fields explicitly: otherwise elaboration has to unify the
-- `Semiring ℝ` instance of the composition with the one of a field that is still a metavariable,
-- which needs instances of `ℝ` that are not exposed.
/-- **The derivative of a one-form in terms of its divergence and its exterior derivative.** Let
`u ∈ L²(E; E →L[ℝ] V)` have weak derivative `U ∈ L²`, so that `U x v w = ∂ᵥ (u w)`, and let `ℓ`
be a real linear functional on `V`. For every orthonormal basis `bₖ` and all vectors `v` and `e`,
the scalar entry `ℓ (U v e) = ∂ᵥ (ℓ (u e))`, regarded as a complex function, is

`-Rᵥ Rₑ (∑ₖ ℓ (U bₖ bₖ)) - ∑ₖ Rᵥ R_{bₖ} (ℓ (U bₖ e) - ℓ (U e bₖ))`,

that is `-Rᵥ Rₑ (ℓ (div u)) - ∑ₖ Rᵥ R_{bₖ} (ℓ (du (bₖ, e)))`. For `v = bᵢ` and `e = bⱼ` this is
`∂ᵢ uⱼ = -Rᵢ Rⱼ (div u) - ∑ₖ Rᵢ Rₖ (du)ₖⱼ`. -/
theorem HasWeakFDerivOn.compLp_eq_neg_rieszTransform_sub_sum_rieszTransform
    (hU : HasWeakFDerivOn volume ⊤ u U) (hu : MemLp u 2 volume) (hU₂ : MemLp U 2 volume)
    (b : OrthonormalBasis ι ℝ E) (ℓ : V →L[ℝ] ℝ) (v e : E) :
    ((Complex.ofRealCLM ∘L ℓ ∘L apply ℝ V e) ∘L apply ℝ (E →L[ℝ] V) v).compLp (𝕜 := ℝ)
        (𝕜' := ℝ) (hU₂.toLp U) =
      -rieszTransform ℂ v (rieszTransform ℂ e (∑ k,
        ((Complex.ofRealCLM ∘L ℓ ∘L apply ℝ V (b k)) ∘L apply ℝ (E →L[ℝ] V) (b k)).compLp
          (𝕜 := ℝ) (𝕜' := ℝ) (hU₂.toLp U))) -
      ∑ k, rieszTransform ℂ v (rieszTransform ℂ (b k)
        (((Complex.ofRealCLM ∘L ℓ ∘L apply ℝ V e) ∘L apply ℝ (E →L[ℝ] V) (b k)).compLp
            (𝕜 := ℝ) (𝕜' := ℝ) (hU₂.toLp U) -
          ((Complex.ofRealCLM ∘L ℓ ∘L apply ℝ V (b k)) ∘L apply ℝ (E →L[ℝ] V) e).compLp
            (𝕜 := ℝ) (𝕜' := ℝ) (hU₂.toLp U))) := by
  -- The components `f w = ℓ (u w)` and the entries `g y w = ℓ (U y w) = ∂_y f w`.
  set f : E → Lp ℂ 2 (volume : Measure E) := fun w ↦
    (Complex.ofRealCLM ∘L ℓ ∘L apply ℝ V w).compLp (𝕜 := ℝ) (𝕜' := ℝ) (hu.toLp u)
  set g : E → E → Lp ℂ 2 (volume : Measure E) := fun y w ↦
    ((Complex.ofRealCLM ∘L ℓ ∘L apply ℝ V w) ∘L apply ℝ (E →L[ℝ] V) y).compLp (𝕜 := ℝ)
      (𝕜' := ℝ) (hU₂.toLp U)
  have hU' : HasWeakFDerivOn volume ⊤ (hu.toLp u) U :=
    hU.congr_ae (by simpa using hu.coeFn_toLp.symm)
  have hg (y w : E) : (𝓕 (g y w) : Lp ℂ 2 (volume : Measure E)) =ᵐ[volume]
      fun ξ ↦ (2 * π * Complex.I * ⟪ξ, y⟫) • 𝓕 (f w) ξ :=
    Lp.fourier_ae_eq_of_lineDerivOp_eq (Lp.fourier_toTemperedDistribution_eq (f w))
      (hU'.lineDerivOp_toTemperedDistribution_compLp_eq hU₂
        (Complex.ofRealCLM ∘L ℓ ∘L apply ℝ V w) y)
  simp only [rieszTransform_rieszTransform_apply, Finset.sum_neg_distrib, neg_neg,
    sub_neg_eq_add]
  suffices h : 𝓕 (g v e) = (hessianSymbolLp v e • ∑ k, 𝓕 (g (b k) (b k)) +
      ∑ k, hessianSymbolLp v (b k) • (𝓕 (g (b k) e) - 𝓕 (g e (b k))) :
        Lp ℂ 2 (volume : Measure E)) by
    simp only [← FourierTransform.fourier_sub, ← FourierTransform.fourier_sum,
      ← Lp.fourier_fourierMultiplierCLM, ← FourierTransform.fourier_add] at h
    simpa only [FourierTransform.fourierInv_fourier_eq] using congrArg 𝓕⁻ h
  apply Lp.ext
  filter_upwards [hg v e, ae_all_iff.2 fun k ↦ hg (b k) (b k), ae_all_iff.2 fun k ↦ hg (b k) e,
    ae_all_iff.2 fun k ↦ hg e (b k),
    Lp.coeFn_add (hessianSymbolLp v e • ∑ k, 𝓕 (g (b k) (b k)) : Lp ℂ 2 (volume : Measure E))
      (∑ k, hessianSymbolLp v (b k) • (𝓕 (g (b k) e) - 𝓕 (g e (b k)))),
    Lp.coeFn_lpSMul (r := 2) (hessianSymbolLp v e) (∑ k, 𝓕 (g (b k) (b k))),
    Lp.coeFn_fun_finsetSum Finset.univ fun k ↦ (𝓕 (g (b k) (b k)) : Lp ℂ 2 (volume : Measure E)),
    Lp.coeFn_fun_finsetSum Finset.univ fun k ↦ (hessianSymbolLp v (b k) •
      (𝓕 (g (b k) e) - 𝓕 (g e (b k))) : Lp ℂ 2 (volume : Measure E)),
    ae_all_iff.2 fun k ↦ Lp.coeFn_lpSMul (r := 2) (hessianSymbolLp v (b k))
      (𝓕 (g (b k) e) - 𝓕 (g e (b k))),
    ae_all_iff.2 fun k ↦ Lp.coeFn_sub (𝓕 (g (b k) e)) (𝓕 (g e (b k))),
    coeFn_hessianSymbolLp v e, ae_all_iff.2 fun k ↦ coeFn_hessianSymbolLp v (b k)]
    with ξ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂
  simp only [h₁, h₅, Pi.add_apply, h₆, Pi.smul_apply', h₇, h₈, h₉, h₁₀, Pi.sub_apply, h₂, h₃, h₄,
    h₁₁, h₁₂, smul_eq_mul, hessianSymbol_apply]
  exact mul_inner_eq_hessianSymbol_mul_sum_add_sum b ξ v e fun w ↦ 𝓕 (f w) ξ

/-- The entries `ℓ (U y w)` of an `L²` field of bilinear maps, as complex elements of `L²`. -/
private theorem coeFn_compLp_apply_apply (hU₂ : MemLp U 2 volume) (ℓ : V →L[ℝ] ℝ) (y w : E) :
    ∀ᵐ x ∂volume, ((Complex.ofRealCLM ∘L ℓ ∘L apply ℝ V w) ∘L apply ℝ (E →L[ℝ] V) y).compLp
      (𝕜 := ℝ) (𝕜' := ℝ) (hU₂.toLp U) x = (ℓ (U x y w) : ℂ) := by
  filter_upwards [((Complex.ofRealCLM ∘L ℓ ∘L apply ℝ V w) ∘L apply ℝ (E →L[ℝ] V) y).coeFn_compLp
    (𝕜 := ℝ) (𝕜' := ℝ) (hU₂.toLp U), MemLp.coeFn_toLp (E := E →L[ℝ] E →L[ℝ] V) hU₂]
    with x h₁ h₂
  simp [h₁, h₂]

/-- The triangle inequality for `Lᵖ` norms of elements `-a - ∑ₖ cₖ` of `L²`. -/
private theorem eLpNorm_neg_sub_sum_le {p : ℝ≥0∞} (hp : 1 ≤ p) (a : Lp ℂ 2 (volume : Measure E))
    (c : ι → Lp ℂ 2 (volume : Measure E)) :
    eLpNorm (-a - ∑ k, c k : Lp ℂ 2 (volume : Measure E)) p volume ≤
      eLpNorm a p volume + ∑ k, eLpNorm (c k) p volume := by
  rw [eLpNorm_congr_ae (Lp.coeFn_sub _ _)]
  refine (eLpNorm_sub_le hp).trans (add_le_add ?_ ?_)
  · rw [eLpNorm_congr_ae (Lp.coeFn_neg a), eLpNorm_neg]
  · rw [eLpNorm_congr_ae (Lp.coeFn_finsetSum _ _)]
    exact eLpNorm_sum_le hp

/-- The `Lᵖ` norm of a sum of elements of `L²` with entries `ℓ (U x (bₖ) (bₖ))` is bounded by
`‖ℓ‖` times that of the divergence `∑ₖ U (bₖ) (bₖ)`. -/
private theorem eLpNorm_sum_le_mul_eLpNorm_sum {p : ℝ≥0∞} (ℓ : V →L[ℝ] ℝ) (b : ι → E)
    {a : ι → Lp ℂ 2 (volume : Measure E)}
    (ha : ∀ k, ∀ᵐ x ∂volume, a k x = (ℓ (U x (b k) (b k)) : ℂ)) :
    eLpNorm (∑ k, a k : Lp ℂ 2 (volume : Measure E)) p volume ≤
      ‖ℓ‖₊ * eLpNorm (fun x ↦ ∑ k, U x (b k) (b k)) p volume := by
  rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Lp.aestronglyMeasurable _) ?_ p
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ a, ae_all_iff.2 ha] with x h₁ h₂
  rw [h₁]
  simp_rw [h₂]
  rw [← Complex.ofReal_sum, Complex.norm_real, ← map_sum]
  exact ℓ.le_opNorm _

/-- The `Lᵖ` norm of a difference of elements of `L²` with entries `ℓ (U x y w)` and
`ℓ (U x w y)`, for unit vectors `y` and `w`, is bounded by `‖ℓ‖` times that of the exterior
derivative `U - U.flip`. -/
private theorem eLpNorm_sub_le_mul_eLpNorm_sub_flip {p : ℝ≥0∞} (ℓ : V →L[ℝ] ℝ) {y w : E}
    (hy : ‖y‖ = 1) (hw : ‖w‖ = 1) {a c : Lp ℂ 2 (volume : Measure E)}
    (ha : ∀ᵐ x ∂volume, a x = (ℓ (U x y w) : ℂ)) (hc : ∀ᵐ x ∂volume, c x = (ℓ (U x w y) : ℂ)) :
    eLpNorm (a - c : Lp ℂ 2 (volume : Measure E)) p volume ≤
      ‖ℓ‖₊ * eLpNorm (fun x ↦ U x - (U x).flip) p volume := by
  rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (G := E →L[ℝ] E →L[ℝ] V)
    (Lp.aestronglyMeasurable (a - c)) ?_ p
  filter_upwards [Lp.coeFn_sub a c, ha, hc] with x h₁ h₂ h₃
  rw [h₁, Pi.sub_apply, h₂, h₃, ← Complex.ofReal_sub, Complex.norm_real, ← map_sub]
  refine (ℓ.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  calc ‖U x y w - U x w y‖ = ‖(U x - (U x).flip) y w‖ := by simp
    _ ≤ _ := ((U x - (U x).flip).le_opNorm₂ y w).trans_eq (by simp [hy, hw])

/-- The `Lᵖ` bound for one scalar entry `ℓ (U v e)` of the derivative, from the Riesz-transform
identity, for unit vectors `v` and `e`. -/
private theorem eLpNorm_apply_apply_le {p : ℝ≥0∞} (hp : 1 ≤ p) {C : ℝ≥0}
    (hC : ∀ (v w : E) (f : Lp ℂ 2 (volume : Measure E)),
      eLpNorm (rieszTransform ℂ v (rieszTransform ℂ w f)) p volume ≤
        C * ‖v‖₊ * ‖w‖₊ * eLpNorm f p volume)
    (hU : HasWeakFDerivOn volume ⊤ u U) (hu : MemLp u 2 volume) (hU₂ : MemLp U 2 volume)
    (b : OrthonormalBasis ι ℝ E) (ℓ : V →L[ℝ] ℝ) {v e : E} (hv : ‖v‖ = 1) (he : ‖e‖ = 1) :
    eLpNorm (fun x ↦ ℓ (U x v e)) p volume ≤ C * ‖ℓ‖₊ *
      (eLpNorm (fun x ↦ ∑ k, U x (b k) (b k)) p volume +
        Fintype.card ι * eLpNorm (fun x ↦ U x - (U x).flip) p volume) := by
  set g : E → E → Lp ℂ 2 (volume : Measure E) := fun y w ↦
    ((Complex.ofRealCLM ∘L ℓ ∘L apply ℝ V w) ∘L apply ℝ (E →L[ℝ] V) y).compLp (𝕜 := ℝ)
      (𝕜' := ℝ) (hU₂.toLp U)
  have hg (y w : E) : ∀ᵐ x ∂volume, g y w x = (ℓ (U x y w) : ℂ) :=
    coeFn_compLp_apply_apply hU₂ ℓ y w
  -- The divergence term `S` and the terms `D k` of the exterior derivative.
  set S : Lp ℂ 2 (volume : Measure E) := ∑ k, g (b k) (b k)
  set D : ι → Lp ℂ 2 (volume : Measure E) := fun k ↦ g (b k) e - g e (b k)
  have hS : eLpNorm S p volume ≤ ‖ℓ‖₊ * eLpNorm (fun x ↦ ∑ k, U x (b k) (b k)) p volume :=
    eLpNorm_sum_le_mul_eLpNorm_sum ℓ b fun k ↦ hg (b k) (b k)
  have hD (k : ι) :
      eLpNorm (D k) p volume ≤ ‖ℓ‖₊ * eLpNorm (fun x ↦ U x - (U x).flip) p volume :=
    eLpNorm_sub_le_mul_eLpNorm_sub_flip ℓ (b.norm_eq_one k) he (hg (b k) e) (hg e (b k))
  calc eLpNorm (fun x ↦ ℓ (U x v e)) p volume = eLpNorm (g v e) p volume := by
        refine eLpNorm_congr_norm_ae ((ℓ ∘L apply ℝ V e ∘L apply ℝ (E →L[ℝ] V) v).continuous
          |>.comp_aestronglyMeasurable hU₂.aestronglyMeasurable) (Lp.aestronglyMeasurable _) ?_
        filter_upwards [hg v e] with x hx
        rw [hx, Complex.norm_real]
    _ ≤ eLpNorm (rieszTransform ℂ v (rieszTransform ℂ e S)) p volume +
          ∑ k, eLpNorm (rieszTransform ℂ v (rieszTransform ℂ (b k) (D k))) p volume := by
        have hid : g v e = -rieszTransform ℂ v (rieszTransform ℂ e S) -
            ∑ k, rieszTransform ℂ v (rieszTransform ℂ (b k) (D k)) :=
          hU.compLp_eq_neg_rieszTransform_sub_sum_rieszTransform hu hU₂ b ℓ v e
        rw [hid]
        exact eLpNorm_neg_sub_sum_le hp _ _
    _ ≤ C * (‖ℓ‖₊ * eLpNorm (fun x ↦ ∑ k, U x (b k) (b k)) p volume) +
          ∑ _k : ι, C * (‖ℓ‖₊ * eLpNorm (fun x ↦ U x - (U x).flip) p volume) := by
        have hv' : ‖v‖₊ = 1 := NNReal.eq hv
        gcongr with k
        · have he' : ‖e‖₊ = 1 := NNReal.eq he
          exact (hC v e S).trans (by simp only [hv', he', ENNReal.coe_one, mul_one]; gcongr)
        · have hb : ‖b k‖₊ = 1 := NNReal.eq (b.norm_eq_one k)
          exact (hC v (b k) (D k)).trans
            (by simp only [hv', hb, ENNReal.coe_one, mul_one]; gcongr; exact hD k)
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

/-- **The div–curl estimate.** For `1 < p < ∞` there is a constant `C`, depending only on `E`,
`V` and `p`, such that every `V`-valued one-form `u ∈ L²` with weak derivative `U ∈ L²` satisfies

`‖U‖_p ≤ C (‖div u‖_p + ‖du‖_p)`,

where `div u = ∑ₖ U bₖ bₖ` for an orthonormal basis `bₖ` and `du = U - U.flip`. The pointwise
norms are operator norms. -/
theorem exists_eLpNorm_weakFDeriv_le_eLpNorm_sum_add_eLpNorm_sub_flip [FiniteDimensional ℝ V]
    {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ (b : OrthonormalBasis ι ℝ E) {u : E → E →L[ℝ] V}
      {U : E → E →L[ℝ] E →L[ℝ] V}, MemLp u 2 volume → HasWeakFDerivOn volume ⊤ u U →
      MemLp U 2 volume →
      eLpNorm U p volume ≤ C * (eLpNorm (fun x ↦ ∑ k, U x (b k) (b k)) p volume +
        eLpNorm (fun x ↦ U x - (U x).flip) p volume) := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_rieszTransform_rieszTransform_le (E := E) (F := ℂ) hp hp_top
  have : Fact (1 ≤ p) := ⟨hp.le⟩
  set c := Module.finBasis ℝ V
  set ℓ : Fin (Module.finrank ℝ V) → V →L[ℝ] ℝ := fun a ↦
    LinearMap.toContinuousLinearMap (c.coord a)
  set n := Fintype.card ι
  set M : ℝ≥0 := ∑ a, ‖c a‖₊ * ‖ℓ a‖₊
  refine ⟨n * n * M * C * (1 + n), fun b u U hu hU hU₂ ↦ ?_⟩
  set A := eLpNorm (fun x ↦ ∑ k, U x (b k) (b k)) p volume
  set B := eLpNorm (fun x ↦ U x - (U x).flip) p volume
  -- Each entry `ℓ a (U bₗ bⱼ)` is bounded by `eLpNorm_apply_apply_le`.
  have hentry (l j : ι) : ∑ a, ‖c a‖ₑ * eLpNorm (fun x ↦ c.coord a (U x (b l) (b j))) p volume ≤
      M * (C * (A + n * B)) := by
    calc _ ≤ ∑ a, (‖c a‖₊ : ℝ≥0∞) * (C * ‖ℓ a‖₊ * (A + n * B)) :=
          Finset.sum_le_sum fun a _ ↦ by
            rw [eNorm_eq_nnNorm]
            gcongr
            simpa only [ℓ, LinearMap.coe_toContinuousLinearMap'] using
              eLpNorm_apply_apply_le hp.le hC hU hu hU₂ b (ℓ a) (b.norm_eq_one l) (b.norm_eq_one j)
      _ = M * (C * (A + n * B)) := by
          simp only [M]
          push_cast
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun a _ ↦ by ring
  have hAB : A + n * B ≤ (1 + n) * (A + B) := by
    rw [mul_add]
    gcongr
    · exact le_mul_of_one_le_left' le_self_add
    · exact le_add_self
  -- Expand `U` in the orthonormal basis `b` twice, and its values in the basis `c`.
  have hUm : AEStronglyMeasurable U volume := hU₂.aestronglyMeasurable
  calc eLpNorm U p volume
      ≤ ∑ l, ∑ j, ∑ a, ‖c a‖ₑ * eLpNorm (fun x ↦ c.coord a (U x (b l) (b j))) p volume :=
        (hUm.eLpNorm_le_sum_eLpNorm_apply b hp.le).trans <| Finset.sum_le_sum fun l _ ↦
          ((hUm.apply_continuousLinearMap (b l)).eLpNorm_le_sum_eLpNorm_apply b hp.le).trans <|
            Finset.sum_le_sum fun j _ ↦ c.eLpNorm_le_sum_enorm_mul_eLpNorm_coord
              ((hUm.apply_continuousLinearMap (b l)).apply_continuousLinearMap (b j))
    _ ≤ ∑ _l : ι, ∑ _j : ι, M * (C * (A + n * B)) :=
        Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun j _ ↦ hentry l j
    _ ≤ _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        calc (n : ℝ≥0∞) * (n * (M * (C * (A + n * B))))
            ≤ n * (n * (M * (C * ((1 + n) * (A + B))))) := by gcongr
          _ = _ := by push_cast; ring

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- **The div–curl estimate passes to `Lᵖ` limits.** If the derivatives `W n` satisfy the div–curl
estimate with a constant `C` and converge to `U` in `Lᵖ`, `1 ≤ p`, then `U` satisfies it with the
same constant. -/
theorem eLpNorm_le_eLpNorm_sum_add_eLpNorm_sub_flip_of_tendsto {α : Type*} {l : Filter α}
    [l.NeBot] {p : ℝ≥0∞} (hp : 1 ≤ p) {μ : Measure E} (b : OrthonormalBasis ι ℝ E) {C : ℝ≥0}
    {W : α → E → E →L[ℝ] E →L[ℝ] V}
    (hW : ∀ n, eLpNorm (W n) p μ ≤ C * (eLpNorm (fun x ↦ ∑ k, W n x (b k) (b k)) p μ +
      eLpNorm (fun x ↦ W n x - (W n x).flip) p μ))
    (hlim : Tendsto (fun n ↦ eLpNorm (W n - U) p μ) l (𝓝 0)) :
    eLpNorm U p μ ≤ C * (eLpNorm (fun x ↦ ∑ k, U x (b k) (b k)) p μ +
      eLpNorm (fun x ↦ U x - (U x).flip) p μ) := by
  set A := eLpNorm (fun x ↦ ∑ k, U x (b k) (b k)) p μ
  set B := eLpNorm (fun x ↦ U x - (U x).flip) p μ
  set K : ℝ≥0∞ := C * (Fintype.card ι + 2) + 1
  have hK : K ≠ ∞ := by simp [K, ENNReal.mul_eq_top]
  set Ld : (E →L[ℝ] E →L[ℝ] V) →L[ℝ] V := ∑ k, apply ℝ V (b k) ∘L apply ℝ (E →L[ℝ] V) (b k)
  set Lc : (E →L[ℝ] E →L[ℝ] V) →L[ℝ] E →L[ℝ] E →L[ℝ] V :=
    .id ℝ _ - ((flipₗᵢ ℝ E E V).toContinuousLinearEquiv : (E →L[ℝ] E →L[ℝ] V) →L[ℝ] _)
  have hLd (T : E →L[ℝ] E →L[ℝ] V) : Ld T = ∑ k, T (b k) (b k) := by simp [Ld]
  have hLc (T : E →L[ℝ] E →L[ℝ] V) : Lc T = T - T.flip := by simp [Lc]
  have hLd_le (T : E →L[ℝ] E →L[ℝ] V) : ‖Ld T‖ ≤ Fintype.card ι * ‖T‖ := by
    rw [hLd]
    refine (norm_sum_le _ _).trans
      ((Finset.sum_le_sum fun k _ ↦ T.le_opNorm₂ (b k) (b k)).trans_eq ?_)
    simp [b.norm_eq_one]
  have hLc_le (T : E →L[ℝ] E →L[ℝ] V) : ‖Lc T‖ ≤ 2 * ‖T‖ := by
    rw [hLc, two_mul]
    exact (norm_sub_le (E := E →L[ℝ] E →L[ℝ] V) _ _).trans_eq (by rw [opNorm_flip])
  have key (n : α) : eLpNorm U p μ ≤ C * (A + B) + K * eLpNorm (W n - U) p μ := by
    set D := eLpNorm (W n - U) p μ
    have hA : eLpNorm (fun x ↦ ∑ k, W n x (b k) (b k)) p μ ≤ A + Fintype.card ι * D := by
      have h := Ld.eLpNorm_comp_le_eLpNorm_comp_add_mul_eLpNorm_sub (𝕜 := ℝ) (𝕜₂ := ℝ)
        (E := E →L[ℝ] E →L[ℝ] V) (f := W n) (g := U) (μ := μ) hp
      simp only [hLd] at h
      refine h.trans ?_
      gcongr
      rw [← ofReal_norm, ← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (opNorm_le_bound _ (Nat.cast_nonneg _) hLd_le)
    have hB : eLpNorm (fun x ↦ W n x - (W n x).flip) p μ ≤ B + 2 * D := by
      have h := Lc.eLpNorm_comp_le_eLpNorm_comp_add_mul_eLpNorm_sub (𝕜 := ℝ) (𝕜₂ := ℝ)
        (E := E →L[ℝ] E →L[ℝ] V) (F := E →L[ℝ] E →L[ℝ] V) (f := W n) (g := U) (μ := μ) hp
      simp only [hLc] at h
      refine h.trans ?_
      gcongr
      rw [← ofReal_norm, ← ENNReal.ofReal_ofNat]
      exact ENNReal.ofReal_le_ofReal (opNorm_le_bound _ zero_le_two hLc_le)
    calc eLpNorm U p μ = eLpNorm (W n - (W n - U)) p μ := by rw [sub_sub_cancel]
      _ ≤ eLpNorm (W n) p μ + D := eLpNorm_sub_le (E := E →L[ℝ] E →L[ℝ] V) hp
      _ ≤ C * ((A + Fintype.card ι * D) + (B + 2 * D)) + D := by
          gcongr
          exact (hW n).trans (by gcongr)
      _ = C * (A + B) + K * D := by
          simp only [K]
          ring
  have hlim' : Tendsto (fun n ↦ C * (A + B) + K * eLpNorm (W n - U) p μ) l
      (𝓝 (C * (A + B))) := by
    simpa using tendsto_const_nhds.add (ENNReal.Tendsto.const_mul hlim (Or.inr hK))
  exact ge_of_tendsto hlim' (.of_forall key)

/-- **The div–curl estimate for compactly supported `C¹` one-forms.** For `1 < p < ∞` there is a
constant `C`, depending only on `E`, `V` and `p`, such that every compactly supported `C¹` one-form
`u` on `E` with values in `V` satisfies `‖∇u‖_p ≤ C (‖div u‖_p + ‖du‖_p)`. -/
theorem exists_eLpNorm_fderiv_le_eLpNorm_sum_add_eLpNorm_sub_flip [FiniteDimensional ℝ V]
    {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ (b : OrthonormalBasis ι ℝ E) {u : E → E →L[ℝ] V}, ContDiff ℝ 1 u →
      HasCompactSupport u →
      eLpNorm (fderiv ℝ u) p volume ≤
        C * (eLpNorm (fun x ↦ ∑ k, fderiv ℝ u x (b k) (b k)) p volume +
          eLpNorm (fun x ↦ fderiv ℝ u x - (fderiv ℝ u x).flip) p volume) := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_weakFDeriv_le_eLpNorm_sum_add_eLpNorm_sub_flip (ι := ι)
    (V := V) (E := E) hp hp_top
  exact ⟨C, fun b u hu hsupp ↦ hC b (hu.continuous.memLp_of_hasCompactSupport hsupp)
    hu.contDiffOn.hasWeakFDerivOn_fderiv
    ((hu.continuous_fderiv one_ne_zero).memLp_of_hasCompactSupport (hsupp.fderiv (𝕜 := ℝ)))⟩

/-- **The div–curl estimate on the closure of the compactly supported `C¹` one-forms.** For
`1 < p < ∞` there is a constant `C`, depending only on `E`, `V` and `p`, such that
`‖U‖_p ≤ C (‖∑ₖ U bₖ bₖ‖_p + ‖U - U.flip‖_p)` for every orthonormal basis `bₖ` and every `Lᵖ`
limit `U` of the derivatives `∇uₙ` of compactly supported `C¹` one-forms `uₙ`. The two terms on
the right are the divergence and the exterior derivative of the limiting one-form. This is the
case of the derivative of an element of a homogeneous Sobolev space of one-forms in which such
one-forms are dense. -/
theorem exists_eLpNorm_le_eLpNorm_sum_add_eLpNorm_sub_flip_of_tendsto_fderiv
    [FiniteDimensional ℝ V] {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ (b : OrthonormalBasis ι ℝ E) {U : E → E →L[ℝ] E →L[ℝ] V}
      {u : ℕ → E → E →L[ℝ] V}, (∀ n, ContDiff ℝ 1 (u n)) → (∀ n, HasCompactSupport (u n)) →
      Tendsto (fun n ↦ eLpNorm (fderiv ℝ (u n) - U) p volume) atTop (𝓝 0) →
      eLpNorm U p volume ≤ C * (eLpNorm (fun x ↦ ∑ k, U x (b k) (b k)) p volume +
        eLpNorm (fun x ↦ U x - (U x).flip) p volume) := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_fderiv_le_eLpNorm_sum_add_eLpNorm_sub_flip (ι := ι) (V := V)
    (E := E) hp hp_top
  exact ⟨C, fun b U u hu hsupp hlim ↦
    eLpNorm_le_eLpNorm_sum_add_eLpNorm_sub_flip_of_tendsto hp.le b
      (fun n ↦ hC b (hu n) (hsupp n)) hlim⟩

end TauCeti
