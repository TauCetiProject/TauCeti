/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.ForwardDiff
public import TauCeti.Analysis.Sobolev.WeakDeriv.Iterated.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Translation.Basic
import TauCeti.Analysis.Distribution.TestFunction.Translation
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.LpSeminorm.Multilinear
import TauCeti.MeasureTheory.Group.Integral
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral
import TauCeti.MeasureTheory.Integral.SegmentTranslation

/-!
# Forward differences along a weakly differentiable direction

An order `r` difference along `v` is controlled by the weak derivative of order `r` along
that same direction. This directional form of the Sobolev estimate for moduli of smoothness
requires neither transverse nor intermediate weak derivatives.

Taking a difference replaces one weak differentiation by a segment average.
If the segments from an open set `V` through `r` steps stay inside the derivative domain,
a uniform bound on the derivative seminorms on the corresponding translates of `S ⊆ V`
controls the difference seminorm on `S`. For periodic functions one can take a single
period cell. Testing against segment averages and applying Fubini and translation invariance
gives `TauCeti.HasWeakIteratedLineDerivOn.fwdDiff_smul`. Its order-one case yields the
fundamental theorem of calculus along lines,
`TauCeti.HasWeakLineDerivOn.ae_restrict_comp_add_sub_eq_intervalIntegral`.

## References

* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Chapter 2 (moduli of smoothness).
-/

public section

open MeasureTheory Set TopologicalSpace LineDeriv
open scoped ENNReal fwdDiff Distributions

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f g : E → F} {v : E}

/-- Weak directional differentiation on the whole space commutes with iterated forward
differences, even when the step and differentiation directions differ. -/
theorem HasWeakLineDerivOn.fwdDiff_iter (hfg : HasWeakLineDerivOn μ ⊤ f g v) (h : E) (r : ℕ) :
    HasWeakLineDerivOn μ ⊤ (Δ_[h]^[r] f) (Δ_[h]^[r] g) v := by
  induction r with
  | zero => exact hfg
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (ih.comp_add_right (h := h) (V := ⊤) (fun _ _ => Opens.mem_top _)).sub ih

variable [FiniteDimensional ℝ E] {Ω V : Opens E} {r : ℕ} {p : ℝ≥0∞}

/-- Taking a difference along the last direction lowers the order of a weak derivative
by one on any open set `V` whose step segments lie in `Ω`. The new derivative is the
integral of the original one along the step, multiplied by the step parameter.
No lower weak derivatives are assumed. -/
theorem HasWeakIteratedLineDerivOn.fwdDiff_smul {w : Fin r → E}
    (hfg : HasWeakIteratedLineDerivOn μ Ω f g (Fin.snoc w v)) (t : ℝ)
    (hseg : ∀ s ∈ Icc (0 : ℝ) 1, MapsTo (· + s • t • v) V Ω) :
    HasWeakIteratedLineDerivOn μ V (Δ_[t • v] f)
      (t • fun x => ∫ s in Ioc (0 : ℝ) 1, g (x + s • t • v)) w := by
  have := hfg.completeSpace
  have hf := hfg.locallyIntegrableOn
  have hg := hfg.locallyIntegrableOn_deriv
  have hsub : (V : Set E) ⊆ Ω := fun x hx => by simpa using hseg 0 (by simp) hx
  have hshift : MapsTo (· + t • v) V Ω := by simpa using hseg 1 (by simp)
  have hft := hf.comp_add_right_of_mapsTo hshift
  have havg := V.isOpen.isLocallyClosed.locallyIntegrableOn_setIntegral_comp_add_smul hseg hg
  refine hasWeakIteratedLineDerivOn_iff_testFunction.mpr ⟨this, ?_, havg.smul t, fun φ => ?_⟩
  · unfold fwdDiff
    simpa only [Pi.sub_def] using hft.sub (hf.mono_set hsub)
  obtain ⟨Φ, hΦ, hderiv⟩ := exists_testFunction_eq_intervalIntegral hseg φ
  let ψ : 𝓓(Ω, ℝ) := ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hsub⟩
  have hψ : (ψ : E → ℝ) = φ := TestFunction.coe_mk
  have hline : t • (∂_{v} Φ) = ψ - translateTestFunction hshift φ := by
    rw [← lineDerivOp_left_smul]
    ext y
    rw [TestFunction.lineDerivOp_apply, hderiv, IsSubApply.sub_apply, hψ,
      translateTestFunction_apply]
  -- Differentiate the test function identity in the remaining directions.
  have hdiff (y : E) : t • (∂^{Fin.snoc w v} Φ) y =
      (∂^{w} φ) y - (∂^{w} φ) (y - t • v) := by
    rw [iteratedLineDerivOp_succ_right, Fin.init_snoc, Fin.snoc_last,
      ← IsSMulApply.smul_apply, ← iteratedLineDerivOp_smul, hline]
    simp only [sub_eq_add_neg, iteratedLineDerivOp_add, iteratedLineDerivOp_neg,
      IsAddApply.add_apply, IsNegApply.neg_apply,
      TestFunction.iteratedLineDerivOp_apply_eq_iteratedFDeriv, hψ]
    rw [funext (translateTestFunction_apply hshift φ), iteratedFDeriv_comp_sub, sub_eq_add_neg]
  -- Pair with the weak derivative and transfer the segment average back to g.
  have hweak := congrArg (t • ·) (hfg.integral_iteratedLineDerivOp_smul_eq_neg_one_pow_smul Φ)
  rw [← integral_smul] at hweak
  simp only [← smul_assoc t (_ : ℝ) (_ : F), hdiff, hΦ] at hweak
  rw [φ.continuous.integral_intervalIntegral_comp_sub_smul_smul φ.hasCompactSupport
    (fun _ hx s hs => hseg s hs (φ.tsupport_subset hx)) hg] at hweak
  have hi : Integrable (fun y => (∂^{w} φ) (y - t • v) • f y) μ := by
    simpa using (translateTestFunction hshift (∂^{w} φ)).integrable_smul hf
  simp only [fwdDiff, Pi.smul_apply, smul_comm (_ : ℝ) t (_ : F), integral_smul]
  rw [Integrable.integral_smul_comp_add_sub_eq hi]
  simp only [pow_succ, mul_neg_one, neg_smul, smul_neg] at hweak
  simpa only [neg_neg, ← integral_neg, ← neg_smul, neg_sub, smul_assoc] using
    congrArg Neg.neg hweak

/-- For `1 ≤ p ≤ ∞`, suppose `S` lies in an open set `V` whose translates by `s • (t • v)`,
`0 ≤ s ≤ r`, lie in `Ω`. If the order `r` weak derivative along `v` has `Lᵖ` seminorm at most
`C` on each such translate of `S`, the order `r` difference with step `t • v` has
`Lᵖ(μ.restrict S)` seminorm at most `|t|^r C`. -/
theorem HasWeakIteratedLineDerivOn.eLpNorm_fwdDiff_iter_smul_restrict_le_of_forall
    (hfg : HasWeakIteratedLineDerivOn μ Ω f g (fun _ : Fin r => v))
    (t : ℝ) (hp : 1 ≤ p) {S : Set E} {C : ℝ≥0∞} (hS : S ⊆ V)
    (hseg : ∀ s ∈ Icc (0 : ℝ) r, MapsTo (· + s • t • v) V Ω)
    (hg : ∀ s ∈ Icc (0 : ℝ) r,
      eLpNorm (fun x => g (x + s • t • v)) p (μ.restrict S) ≤ C) :
    eLpNorm (Δ_[t • v]^[r] f) p (μ.restrict S) ≤ ‖t‖ₑ ^ r * C := by
  induction r generalizing Ω f g C with
  | zero =>
    have heq := ((hasWeakIteratedLineDerivOn_fin_zero_iff _).mp hfg).2.2
    have hsub : (V : Set E) ⊆ Ω := fun x hx => by simpa using hseg 0 (by simp) hx
    simp only [Function.iterate_zero_apply, pow_zero, one_mul]
    rw [eLpNorm_congr_ae (ae_restrict_of_ae_restrict_of_subset (hS.trans hsub) heq.symm)]
    simpa using hg 0 (by simp)
  | succ r ih =>
    -- The first difference is weakly differentiable on the union of the remaining translates.
    let W : Opens E := ⟨⋃ a ∈ Icc (0 : ℝ) r, (· + a • t • v) '' (V : Set E),
      isOpen_biUnion fun a _ => (Homeomorph.addRight (a • t • v)).isOpenMap _ V.isOpen⟩
    have hVW : ∀ a ∈ Icc (0 : ℝ) r, MapsTo (· + a • t • v) V W :=
      fun a ha _ hx => mem_biUnion ha (mem_image_of_mem _ hx)
    have hWΩ : ∀ s ∈ Icc (0 : ℝ) 1, MapsTo (· + s • t • v) W Ω := by
      intro s hs y hy
      obtain ⟨a, ha, x, hx, rfl⟩ := mem_iUnion₂.mp hy
      simp only [add_assoc, ← add_smul]
      exact hseg (a + s) ⟨add_nonneg ha.1 hs.1, by push_cast; exact add_le_add ha.2 hs.2⟩ hx
    have hgm := hfg.locallyIntegrableOn_deriv.aestronglyMeasurable
    rw [← Fin.snoc_init_self (fun _ : Fin (r + 1) => v)] at hfg
    rw [Function.iterate_succ_apply, pow_succ, mul_assoc]
    refine ih (hfg.fwdDiff_smul t hWΩ) hVW ?_
    intro a ha
    simp only [Pi.smul_apply, ← Pi.smul_def, eLpNorm_const_smul]
    refine mul_le_mul_right ?_ _
    have hm : AEStronglyMeasurable (fun z : E × ℝ => g (z.1 + a • t • v + z.2 • t • v))
        ((μ.restrict S).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
      simp_rw [add_right_comm _ (a • t • v)]
      have hmap := (measurePreserving_add_right μ (a • t • v)).restrict_preimage_emb
        (measurableEmbedding_addRight _) Ω
      refine (hgm.comp_measurePreserving hmap).comp_quasiMeasurePreserving
        (quasiMeasurePreserving_add_smul_prod fun s hs x hx => ?_)
      rw [mem_preimage, add_right_comm]
      exact hWΩ s hs (hVW a ha (hS hx))
    have hbound := hm.eLpNorm_integral_le_of_eLpNorm_le
      (F := fun x s => g (x + a • t • v + s • t • v)) (C := C) hp (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        simp only [add_assoc, ← add_smul]
        exact hg (a + s) ⟨add_nonneg ha.1 hs.1.le, by push_cast; exact add_le_add ha.2 hs.2⟩)
    simpa using hbound

/-- For `1 ≤ p ≤ ∞`, if `g` is the order `r` weak derivative of `f` along `v`, then
`‖Δ_{t v}^r f‖ₚ ≤ |t|^r ‖g‖ₚ`. This `Lᵖ` seminorm bound requires neither global integrability
of `f` nor intermediate weak derivatives. -/
theorem HasWeakIteratedLineDerivOn.eLpNorm_fwdDiff_iter_smul_le
    (hfg : HasWeakIteratedLineDerivOn μ ⊤ f g (fun _ : Fin r => v)) (t : ℝ) (hp : 1 ≤ p) :
    eLpNorm (Δ_[t • v]^[r] f) p μ ≤ ‖t‖ₑ ^ r * eLpNorm g p μ := by
  simpa using hfg.eLpNorm_fwdDiff_iter_smul_restrict_le_of_forall t hp
    (V := ⊤) (S := univ) (C := eLpNorm g p μ) (fun _ _ => Opens.mem_top _)
    (fun _ _ _ _ => Opens.mem_top _) (fun _ _ => by simp [eLpNorm_comp_add_right])

/-- For `1 ≤ p ≤ ∞`, if the diagonal evaluation of `D` at `h` gives the order `r` weak derivative
of `f` along `h`, the order `r` difference with step `h` has `Lᵖ` seminorm at most `‖h‖^r ‖D‖ₚ`.
Neither global integrability of `f` nor intermediate derivatives are required. -/
theorem HasWeakIteratedLineDerivOn.eLpNorm_fwdDiff_iter_le
    {D : E → E [×r]→L[ℝ] F} {h : E}
    (hD : HasWeakIteratedLineDerivOn μ ⊤ f (fun x => D x (fun _ => h)) (fun _ : Fin r => h))
    (hp : 1 ≤ p) :
    eLpNorm (Δ_[h]^[r] f) p μ ≤ ‖h‖ₑ ^ r * eLpNorm D p μ := by
  have hdiff := hD.eLpNorm_fwdDiff_iter_smul_le 1 hp
  simp only [one_smul, eNorm_one, one_pow, one_mul] at hdiff
  refine hdiff.trans ?_
  simpa using eLpNorm_continuousMultilinearMap_apply_const_le
    (μ := μ) (p := p) (H := D) (fun _ => h)

end TauCeti
