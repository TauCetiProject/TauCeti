/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.IteratedGradient.Basic
public import TauCeti.Analysis.Sobolev.Local.Basic
public import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
public import TauCeti.MeasureTheory.Function.MemLpLoc.ChangeOfVariables

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Analysis.Complex.RealDeriv
import TauCeti.Analysis.Sobolev.Local.Haar
import TauCeti.Analysis.Sobolev.WeakDeriv.Haar

/-!
# Change of variables in local Sobolev classes

Let `E` be a finite-dimensional real normed space carrying a Borel additive Haar measure `volume`,
and let `Φ : E → E` be a `C¹` map on an open set `Ω ⊆ E`, with invertible derivative on a set
`U ⊆ Ω` and mapping `U` into `V`; `Φ` need not be injective, and neither `DΦ` nor `DΦ⁻¹` need be
bounded. Precomposition with `Φ` maps `TauCeti.MemWkpLoc p V k` into `TauCeti.MemWkpLoc p U k` for
`k ≤ 1`, for arbitrary sets `U` and `V` reaching their boundary; by the inverse function theorem
`Φ` maps `interior U` into `interior V` (`Set.MapsTo.interior_of_contDiffOn`). The local `Lᵖ`
conditions on `u ∘ Φ` and on its weak derivative `Du(Φ x) ∘ DΦ(x)` come from
`TauCeti.MemLpLoc.comp_contDiffOn_diffeo` and `TauCeti.MemLpLoc.comp_fderiv_contDiffOn_diffeo`,
and the weak derivative itself comes from the chain rule
`TauCeti.HasWeakFDerivOn.comp_contDiffOn_diffeo` on `interior U`.

In particular a `C¹` diffeomorphism of planar half-discs preserving the real axis and the upper
half-plane preserves the half-disc classes. General real-affine invariance at every order is
established in `TauCeti.MeasureTheory.Function.MemLpLoc.Haar`
(`TauCeti.MemLpLoc.comp_continuousLinearEquiv_add`) and `TauCeti.Analysis.Sobolev.Local.Haar`
(`TauCeti.MemWkpLoc.comp_continuousLinearEquiv_add`), and specialized below: the exponential map
`Real.exp` carries `ℝ` into `(0, ∞)` with unbounded derivative (`TauCeti.MemWkpLoc.comp_exp`), the
covering `z ↦ z²` maps `ℂ ∖ {0}` onto itself (`TauCeti.MemWkpLoc.comp_sq`), the dilation
`z ↦ 2 z` scales the weak derivative of order `i` by `2 ^ i`, read on the iterated weak gradients
(`TauCeti.HasWeakFDerivOn.iteratedGradient_comp_two_mul`), and the reflection `z ↦ -conj z`
preserves the half-disc classes. The rotation `z ↦ i z` does not preserve the real axis
(`TauCeti.not_mapsTo_I_mul_setOf_im_eq_zero`), and does not preserve the half-disc classes; the
counterexample is in `TauCeti.Analysis.Sobolev.Local.Examples`.

Higher orders for nonlinear `Φ` need the multiplication of local Sobolev maps by smooth
coefficients and are not treated here.

## Main declarations

* `TauCeti.MemWkpLoc.comp_contDiffOn_diffeo`: invariance of the local classes of order at most one.
* `TauCeti.MemWkpLoc.comp_contDiffOn_diffeo_of_isOpen`: the open-domain form.
* `TauCeti.MemWkpLoc.comp_contDiffOn_diffeo_halfPlane`: the planar half-disc version.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Appendix B.1.
* W. P. Ziemer, *Weakly Differentiable Functions*, Graduate Texts in Mathematics 120, Springer,
  1989, Theorem 2.2.2 (bi-Lipschitz changes of variables).
* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
  Proposition 9.6.
-/

public noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped ComplexConjugate

namespace TauCeti

/-! ### Local Sobolev classes of order at most one -/

section Euclidean

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ENNReal} {Φ : E → E} {Ω U V : Set E} {k : ℕ}

/-- **Change of variables in local Sobolev classes of order at most one.** Let `Φ` be `C¹` on an
open set `Ω ⊇ U`, with invertible derivative on `U` and mapping `U` into `V`. Then precomposition
with `Φ` maps `MemWkpLoc p V k` into `MemWkpLoc p U k` for `k ≤ 1`. The map `Φ` need not be
injective, neither `DΦ` nor `DΦ⁻¹` need be bounded, and the sets `U` and `V` may reach their
boundaries, as half-discs do. On `interior U` the weak derivative of `u ∘ Φ` is given by
`TauCeti.HasWeakFDerivOn.comp_contDiffOn_diffeo`. -/
theorem MemWkpLoc.comp_contDiffOn_diffeo {u : E → F} (hk : k ≤ 1) (hu : MemWkpLoc p V k u)
    (hΩ : IsOpen Ω) (hΦ : ContDiffOn ℝ 1 Φ Ω)
    (hdet : ∀ x ∈ U, (fderiv ℝ Φ x).det ≠ 0) (hUΩ : U ⊆ Ω) (hmaps : MapsTo Φ U V) :
    MemWkpLoc p U k (fun x => u (Φ x)) := by
  have hint : MapsTo Φ (interior U) (interior V) :=
    hmaps.interior_of_contDiffOn (hΦ.mono hUΩ) le_rfl fun x hz =>
      ⟨(fderiv ℝ Φ x).toContinuousLinearEquivOfDetNeZero (hdet x (interior_subset hz)),
        ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ _⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hk with rfl | rfl
  · exact memWkpLoc_zero_iff.2
      (MemLpLoc.comp_contDiffOn_diffeo (memWkpLoc_zero_iff.1 hu) hΩ hΦ hdet hUΩ hmaps)
  · obtain ⟨hLp, D, hD, hD0⟩ := memWkpLoc_succ_iff.1 hu
    refine memWkpLoc_succ_iff.2 ⟨hLp.comp_contDiffOn_diffeo hΩ hΦ hdet hUΩ hmaps, _, ?_,
      memWkpLoc_zero_iff.2 (MemLpLoc.comp_fderiv_contDiffOn_diffeo (memWkpLoc_zero_iff.1 hD0)
        hΩ hΦ hdet hUΩ hmaps)⟩
    exact hD.comp_contDiffOn_diffeo (hΦ.mono (interior_subset.trans hUΩ))
      (fun x hx => hdet x (interior_subset hx)) (by simpa using hint)

/-- **Change of variables between open domains.** For open `U` and `V`, a `C¹` map with invertible
derivative on `U` and mapping `U` into `V` preserves the local classes of order at most one. -/
theorem MemWkpLoc.comp_contDiffOn_diffeo_of_isOpen {U V : Opens E} {u : E → F} (hk : k ≤ 1)
    (hu : MemWkpLoc p V k u) (hΦ : ContDiffOn ℝ 1 Φ U)
    (hdet : ∀ x ∈ (U : Set E), (fderiv ℝ Φ x).det ≠ 0) (hmaps : MapsTo Φ U V) :
    MemWkpLoc p U k (fun x => u (Φ x)) :=
  hu.comp_contDiffOn_diffeo hk U.isOpen hΦ hdet subset_rfl hmaps

end Euclidean

/-! ### Local Sobolev classes on planar sets -/

section Planar

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {p : ENNReal} {Φ : ℂ → ℂ} {Ω U V : Set ℂ} {k : ℕ}

/-- **Change of variables on half-discs.** Let `Φ` be `C¹` on an open set `U'`, with invertible
derivative on the closed upper part `U' ∩ {0 ≤ im}`, mapping it into `V'`, mapping the real axis
into itself and the upper half-plane into the closed upper half-plane. Then
precomposition with `Φ` maps the half-disc class `MemWkpLoc p (V' ∩ {0 ≤ im}) k` into
`MemWkpLoc p (U' ∩ {0 ≤ im}) k` for `k ≤ 1`. -/
theorem MemWkpLoc.comp_contDiffOn_diffeo_halfPlane {U' V' : Set ℂ} {u : ℂ → F} (hk : k ≤ 1)
    (hu : MemWkpLoc p (V' ∩ {z | 0 ≤ z.im}) k u) (hU' : IsOpen U') (hΦ : ContDiffOn ℝ 1 Φ U')
    (hdet : ∀ z ∈ U' ∩ {z | 0 ≤ z.im}, (fderiv ℝ Φ z).det ≠ 0)
    (hmaps : MapsTo Φ (U' ∩ {z | 0 ≤ z.im}) V') (hreal : ∀ z ∈ U', z.im = 0 → (Φ z).im = 0)
    (hupper : ∀ z ∈ U', 0 < z.im → 0 ≤ (Φ z).im) :
    MemWkpLoc p (U' ∩ {z | 0 ≤ z.im}) k (fun z => u (Φ z)) := by
  refine hu.comp_contDiffOn_diffeo hk hU' hΦ hdet inter_subset_left fun z hz => ?_
  refine ⟨hmaps hz, ?_⟩
  rcases (show 0 ≤ z.im from hz.2).lt_or_eq with h | h
  · exact hupper z hz.1 h
  · exact (hreal z hz.1 h.symm).ge

/-! ### Checks -/

/-- **A change of variables with unbounded derivative.** The exponential map carries `ℝ` into
`(0, ∞)`, so precomposition with it maps `MemWkpLoc p (Ioi 0) k` into `MemWkpLoc p univ k` for
`k ≤ 1`, although its derivative `eˣ` is unbounded on `ℝ`. -/
theorem MemWkpLoc.comp_exp {u : ℝ → F} (hk : k ≤ 1) (hu : MemWkpLoc p (Ioi 0) k u) :
    MemWkpLoc p univ k (fun x => u (Real.exp x)) := by
  refine hu.comp_contDiffOn_diffeo hk isOpen_univ Real.contDiff_exp.contDiffOn (fun x _ => ?_)
    subset_rfl fun x _ => Real.exp_pos x
  rw [(Real.hasDerivAt_exp x).hasFDerivAt.fderiv, ContinuousLinearMap.det_toSpanSingleton]
  exact (Real.exp_pos x).ne'

/-- **A non-injective change of variables.** The map `z ↦ z²` of `ℂ ∖ {0}` to itself identifies
`z` and `-z`, and its real derivative has Jacobian `4 ‖z‖² ≠ 0`; precomposition with it preserves
`MemWkpLoc p {0}ᶜ k` for `k ≤ 1`. -/
theorem MemWkpLoc.comp_sq {u : ℂ → F} (hk : k ≤ 1) (hu : MemWkpLoc p {0}ᶜ k u) :
    MemWkpLoc p {0}ᶜ k (fun z => u (z ^ 2)) := by
  refine hu.comp_contDiffOn_diffeo hk isOpen_compl_singleton (contDiff_id.pow 2).contDiffOn
    (fun z hz => ?_) subset_rfl fun z hz => pow_ne_zero 2 hz
  rw [(differentiableAt_pow 2).det_complexToReal_fderiv, deriv_pow_field]
  simpa using hz

/-- The dilation `z ↦ 2 z` carries `MemWkpLoc p (ball 0 2) k` to `MemWkpLoc p (ball 0 1) k`. -/
theorem MemWkpLoc.ball_one_comp_two_mul {u : ℂ → F}
    (hu : MemWkpLoc p (Metric.ball 0 2) k u) :
    MemWkpLoc p (Metric.ball 0 1) k (fun z => u (2 * z)) := by
  convert hu.comp_continuousLinearEquiv_add
    (LinearEquiv.smulOfNeZero ℝ ℂ 2 two_ne_zero).toContinuousLinearEquiv 0 ?_ using 2 with z
  · simp [Complex.real_smul]
  · intro z hz
    simp only [Metric.mem_ball, dist_zero_right, LinearEquiv.coe_toContinuousLinearEquiv',
      LinearEquiv.smulOfNeZero_apply, add_zero, norm_smul, Real.norm_ofNat] at hz ⊢
    linarith

/-- The dilation `z ↦ 2 z` scales the first weak derivative by `2`: if `Du` is a weak derivative
of `u` on `V`, then `z ↦ 2 • Du (2 z)` is a weak derivative of `z ↦ u (2 z)` on every open set
mapped into `V` by `z ↦ 2 z`. -/
theorem HasWeakFDerivOn.comp_two_mul {u : ℂ → F} {Du : ℂ → ℂ →L[ℝ] F} {U V : Opens ℂ}
    (hu : HasWeakFDerivOn volume V u Du) (hUV : MapsTo (2 * ·) (U : Set ℂ) V) :
    HasWeakFDerivOn volume U (fun z => u (2 * z)) (fun z => (2 : ℝ) • Du (2 * z)) := by
  set A : ℂ ≃L[ℝ] ℂ := (LinearEquiv.smulOfNeZero ℝ ℂ 2 two_ne_zero).toContinuousLinearEquiv
  have hA : ∀ z, A z = 2 * z := fun z => by simp [A, Complex.real_smul]
  have h := hu.comp_continuousLinearEquiv_add (μ := volume) (U := U) A 0 fun z hz => by
    simpa [hA] using hUV hz
  convert h using 2 with z
  · simp [hA]
  · ext v
    simp [hA, Complex.real_smul, ← map_smul]

/-- The dilation `z ↦ 2 z` scales the first weak derivative by `2`: if `Du` is a weak derivative
of `u` on `ball 0 2`, then `z ↦ 2 • Du (2 z)` is a weak derivative of `z ↦ u (2 z)` on
`ball 0 1`. -/
theorem HasWeakFDerivOn.ball_one_comp_two_mul {u : ℂ → F} {Du : ℂ → ℂ →L[ℝ] F}
    (hu : HasWeakFDerivOn volume ⟨Metric.ball 0 2, Metric.isOpen_ball⟩ u Du) :
    HasWeakFDerivOn volume ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ (fun z => u (2 * z))
      (fun z => (2 : ℝ) • Du (2 * z)) :=
  hu.comp_two_mul fun z hz => by
    simp only [Opens.coe_mk, Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_ofNat]
      at hz ⊢
    linarith

/-- **The dilation `z ↦ 2 z` scales the weak derivative of order `i + 1` by `2 ^ (i + 1)`.**
Let `u` be real with iterated weak gradients `G 0, …, G n` on `V`, in the form of
`TauCeti.memWkpLoc_succ_iff_exists_iteratedGradient`: the weak derivative of `u` is
`innerSL ℝ ∘ G 0`, and each `G (i + 1)` is the weak derivative of `G i`. Then on every open set
mapped into `V` by `z ↦ 2 z`, the map `z ↦ u (2 z)` has the iterated weak gradients
`z ↦ 2 ^ (i + 1) • G i (2 z)`. -/
theorem HasWeakFDerivOn.iteratedGradient_comp_two_mul {n : ℕ} {u : ℂ → ℝ}
    {G : (i : ℕ) → ℂ → IteratedGradient ℂ i} {U V : Opens ℂ}
    (h0 : HasWeakFDerivOn volume V u fun z => innerSL ℝ (G 0 z))
    (hG : ∀ i < n, HasWeakFDerivOn volume V (G i) (G (i + 1)))
    (hUV : MapsTo (2 * ·) (U : Set ℂ) V) :
    HasWeakFDerivOn volume U (fun z => u (2 * z))
        (fun z => innerSL ℝ ((2 : ℝ) ^ (0 + 1) • G 0 (2 * z))) ∧
      ∀ i < n, HasWeakFDerivOn volume U (fun z => (2 : ℝ) ^ (i + 1) • G i (2 * z))
        fun z => (2 : ℝ) ^ (i + 1 + 1) • G (i + 1) (2 * z) := by
  refine ⟨by simpa using h0.comp_two_mul hUV, fun i hi => ?_⟩
  simpa only [Pi.smul_def, smul_smul, ← pow_succ] using
    ((hG i hi).comp_two_mul hUV).const_smul ((2 : ℝ) ^ (i + 1))

/-- Complex conjugation preserves every local Sobolev class on sets it maps into one another. -/
theorem MemWkpLoc.comp_conj {u : ℂ → F} (hu : MemWkpLoc p V k u)
    (hmaps : MapsTo (conj ·) U V) : MemWkpLoc p U k (fun z => u (conj z)) := by
  simpa using hu.comp_continuousLinearEquiv_add Complex.conjCLE 0 (by simpa using hmaps)

/-- The reflection `z ↦ -conj z` across the imaginary axis preserves every local Sobolev class on
sets it maps into one another. -/
theorem MemWkpLoc.comp_neg_conj {u : ℂ → F} (hu : MemWkpLoc p V k u)
    (hmaps : MapsTo (fun z => -conj z) U V) : MemWkpLoc p U k (fun z => u (-conj z)) := by
  simpa using hu.comp_continuousLinearEquiv_add (Complex.conjCLE.trans
    (ContinuousLinearEquiv.neg ℝ)) 0 (by simpa using hmaps)

/-- The reflection `z ↦ -conj z` across the imaginary axis preserves the real axis and the upper
half-plane, hence the half-disc classes on the unit half-disc, at every order. -/
theorem MemWkpLoc.halfDisc_comp_neg_conj {u : ℂ → F}
    (hu : MemWkpLoc p (Metric.ball 0 1 ∩ {z | 0 ≤ z.im}) k u) :
    MemWkpLoc p (Metric.ball 0 1 ∩ {z | 0 ≤ z.im}) k (fun z => u (-conj z)) :=
  hu.comp_neg_conj fun z hz => by simpa using hz

end Planar

end TauCeti
