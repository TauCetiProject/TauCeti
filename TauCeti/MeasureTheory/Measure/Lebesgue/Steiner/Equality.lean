/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.Slicing.Equality
public import TauCeti.MeasureTheory.Measure.Lebesgue.Steiner.Basic
import TauCeti.Analysis.Calculus.IntervalIntegral.ParametricPrimitive
import TauCeti.Analysis.InnerProductSpace.Trace.Projection
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Trace
import TauCeti.Analysis.Convolution.Basic
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic
import TauCeti.Analysis.Distribution.TestFunction.Translation
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.InnerProductSpace.LinearIsometry
import TauCeti.Analysis.InnerProductSpace.UnitVector

/-!
# Equality in Steiner's inequality

Let `s` be a null-measurable set of finite volume in a finite-dimensional real inner product space
`E`, let `e` be a unit vector, write `L y = |{t | y + t • e ∈ s}|` for the lengths of the line
sections of `s` over the orthogonal hyperplane `(ℝ ∙ e)ᗮ`, and `D = {L > 0}`. The slicing theory
bounds the perimeter of `s` below by the supremum

`S = sup_φ (2 ∫_D √(1 - ‖φ‖²) + ∫ div φ · L)`

over test vector fields `φ` on `(ℝ ∙ e)ᗮ` with `‖φ‖ ≤ 1`
(`TauCeti.iSup_two_mul_setLIntegral_add_ofReal_integral_le_perimeter`). This supremum depends on
`s` only through `L`, which Steiner symmetrization preserves, and this file proves that it bounds
the perimeter of the Steiner symmetral `S_e s` from above:

`P(S_e s) ≤ S` (`TauCeti.perimeter_steinerSymmetrization_le_iSup`).

So `P(S_e s) ≤ S ≤ P(s)`, and a set with `P(S_e s) = P(s)` satisfies `P(s) ≤ S`, which forces
almost every line section of `s` to agree almost everywhere with an interval
(`TauCeti.ae_lineSection_ordConnected_of_perimeter_le_perimeter_steinerSymmetrization`, from
`TauCeti.ae_lineSection_ordConnected_of_perimeter_le_iSup`). This is the step of De Giorgi's proof
of rigidity in the isoperimetric inequality that turns equality of perimeters into the interval
structure of sections; perimeter nonincrease obtained by approximation
(`TauCeti.perimeter_steinerSymmetrization_le`) does not give it.

## Strategy

Up to a null set the symmetral is the region `{y + t • e | |t| < v y}` under the half-length
`v = L / 2`, and its perimeter is tested against vector fields `Φ` on `E` with `‖Φ‖ ≤ 1`. Along each
line, `div Φ` splits into the trace of the transverse part `P ∘ DΦ` of its derivative and the
normal derivative `∂_t ⟪e, Φ⟫`. For a smooth profile `c`, the Leibniz rule for
`y ↦ ∫ t in 0..c y, P Φ (y + t • e)` and `∫ div = 0` on the hyperplane turn the pairing with the
region under `c` into contributions of the two sheets `t = ± c y`: the normal components
`α = ± ⟪e, Φ (y ± c y • e)⟫` and the pairing of `c` with the divergence of the transverse fields
`β = P Φ (y ± c y • e)`, where `α² + ‖β‖² ≤ 1`.

For a mollification `c = ρ ⋆ v`, write `w = ρ ⋆ 1_D`. By Fubini each sheet contributes
`∫ α w + ∫ div β · c`, an average over translations of pairings `∫_D α + ∫ div β · v`, each at most
`S / 2`. The rest, `∫ (α₊ + α₋) (1 - w)`, is small: on `D` it is controlled by `‖1_D - w‖₁`, and
off `D`, where `v = 0`, the normal components on the two sheets differ by at most
`2 Lip(Φ) |c - v|`. The pairing depends `L¹`-continuously on the profile, and letting the radius of
the mollifier tend to zero gives `P(S_e s) ≤ S`.

## References

* F. Maggi, *Sets of Finite Perimeter and Geometric Variational Problems*, Cambridge University
  Press, 2012, Chapter 14 (Steiner's inequality) and §14.2.
* F. Cagnetti, M. Colombo, G. De Philippis, F. Maggi, *Rigidity of equality cases in Steiner's
  perimeter inequality*, Anal. PDE **7** (2014), §1.2 and Theorem A.
-/

public section

open MeasureTheory Set TestFunction Filter TopologicalSpace
open scoped ENNReal Distributions Topology

namespace TauCeti

section Leibniz

open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The trace of an operator splits into the trace of its compression to `(ℝ ∙ e)ᗮ` and its
diagonal entry along the unit vector `e`. -/
private theorem trace_eq_trace_compression_add_inner [FiniteDimensional ℝ E] (e : E)
    (he : ‖e‖ = 1) (T : E →ₗ[ℝ] E) :
    LinearMap.trace ℝ E T =
      LinearMap.trace ℝ (ℝ ∙ e)ᗮ
        (((ℝ ∙ e)ᗮ.orthogonalProjectionOnto : E →ₗ[ℝ] (ℝ ∙ e)ᗮ) ∘ₗ T ∘ₗ (ℝ ∙ e)ᗮ.subtype) +
        inner ℝ (T e) e := by
  have hw : Orthonormal ℝ (fun _ : Unit ↦ e) :=
    ⟨fun _ ↦ he, fun i j hij ↦ (hij (Subsingleton.elim i j)).elim⟩
  have hspan : Submodule.span ℝ (Set.range fun _ : Unit ↦ e) = ℝ ∙ e := by
    rw [Set.range_const]
  rw [LinearMap.trace_eq_trace_orthogonalProjectionOnto_comp_comp_subtype_add_orthogonal T (ℝ ∙ e),
    LinearMap.trace_orthogonalProjectionOnto_comp_comp_subtype_eq_sum_inner_of_span_eq T hw hspan,
    add_comm, Finset.univ_unique, Finset.sum_singleton, real_inner_comm]

variable [FiniteDimensional ℝ E]

/-- The trace commutes with interval integrals of continuous operator-valued functions. Stated for
a general space so that it applies to `(ℝ ∙ e)ᗮ`, where the instances needed to state
interval integrability of operator-valued functions are not found by instance search. -/
private theorem intervalIntegral_trace {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [FiniteDimensional ℝ H] {g : ℝ → H →L[ℝ] H} (hg : Continuous g) (a b : ℝ) :
    ∫ t in a..b, LinearMap.trace ℝ H (g t : H →ₗ[ℝ] H) =
      LinearMap.trace ℝ H ((∫ t in a..b, g t : H →L[ℝ] H) : H →ₗ[ℝ] H) := by
  simpa using (TauCeti.traceCLM ℝ H).intervalIntegral_comp_comm (hg.intervalIntegrable a b)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A function on `(ℝ ∙ e)ᗮ` that vanishes whenever the line through `y` in direction `e` misses
`tsupport f` inherits a compact support from `f`. -/
private theorem hasCompactSupport_of_forall_add_smul_notMem_tsupport {F G : Type*} [Zero F]
    [Zero G] (e : E) {f : E → F} (hf : HasCompactSupport f) {g : (ℝ ∙ e)ᗮ → G}
    (hg : ∀ y : (ℝ ∙ e)ᗮ, (∀ t : ℝ, (y : E) + t • e ∉ tsupport f) → g y = 0) :
    HasCompactSupport g :=
  HasCompactSupport.intro (f := g) (hf.isCompact.image (ℝ ∙ e)ᗮ.orthogonalProjectionOnto.continuous)
    fun y hy ↦ hg y fun t ht ↦ hy ⟨_, ht, Submodule.orthogonalProjectionOnto_add_smul y t⟩

omit [MeasurableSpace E] [BorelSpace E] in
/-- The transverse part of a test vector field `Φ` on `E`, evaluated on the graph
`y ↦ y + c y • e` of a smooth function `c` over `(ℝ ∙ e)ᗮ`, as a test vector field on
`(ℝ ∙ e)ᗮ`. -/
private noncomputable def transverseTestField (e : E) (Φ : 𝓓((⊤ : Opens E), E)) {c : (ℝ ∙ e)ᗮ → ℝ}
    (hc : ContDiff ℝ ∞ c) : 𝓓((⊤ : Opens (ℝ ∙ e)ᗮ), (ℝ ∙ e)ᗮ) :=
  ⟨fun y ↦ (ℝ ∙ e)ᗮ.orthogonalProjectionOnto (Φ ((y : E) + c y • e)), by
    have hline : ContDiff ℝ ∞ (fun y : (ℝ ∙ e)ᗮ ↦ (y : E) + c y • e) :=
      (ℝ ∙ e)ᗮ.subtypeL.contDiff.add (hc.smul contDiff_const)
    exact (ℝ ∙ e)ᗮ.orthogonalProjectionOnto.contDiff.comp (Φ.contDiff.comp hline),
    hasCompactSupport_of_forall_add_smul_notMem_tsupport e Φ.hasCompactSupport fun y hy ↦ by
      simp [image_eq_zero_of_notMem_tsupport (hy (c y))],
    subset_univ _⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The transverse test field evaluated at `y` is the projection of `Φ (y + c y • e)`. -/
private theorem transverseTestField_apply (e : E) (Φ : 𝓓((⊤ : Opens E), E)) {c : (ℝ ∙ e)ᗮ → ℝ}
    (hc : ContDiff ℝ ∞ c) (y : (ℝ ∙ e)ᗮ) :
    transverseTestField e Φ hc y = (ℝ ∙ e)ᗮ.orthogonalProjectionOnto (Φ ((y : E) + c y • e)) :=
  (rfl)

omit [MeasurableSpace E] [BorelSpace E] in
open scoped RealInnerProductSpace in
/-- Along the line through `y` in direction `e`, the divergence of `Φ` splits into the trace of the
transverse part of `DΦ` and the normal derivative `⟪e, DΦ e⟫`. -/
private theorem divergenceCLM_add_smul_eq (e : E) (he : ‖e‖ = 1) (Φ : 𝓓((⊤ : Opens E), E))
    (y : (ℝ ∙ e)ᗮ) (t : ℝ) :
    divergenceCLM Φ ((y : E) + t • e) =
      LinearMap.trace ℝ (ℝ ∙ e)ᗮ (((ℝ ∙ e)ᗮ.orthogonalProjectionOnto ∘L
        fderiv ℝ (Φ : E → E) ((y : E) + t • e) ∘L (ℝ ∙ e)ᗮ.subtypeL :
          (ℝ ∙ e)ᗮ →L[ℝ] (ℝ ∙ e)ᗮ) : (ℝ ∙ e)ᗮ →ₗ[ℝ] (ℝ ∙ e)ᗮ) +
        ⟪e, fderiv ℝ (Φ : E → E) ((y : E) + t • e) e⟫ := by
  rw [divergenceCLM_apply, trace_eq_trace_compression_add_inner e he, real_inner_comm]
  rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
open scoped RealInnerProductSpace in
/-- The fundamental theorem of calculus for the normal component `⟪e, Φ⟫` along a line. -/
private theorem intervalIntegral_inner_fderiv_eq (e : E) (Φ : 𝓓((⊤ : Opens E), E))
    (y : E) (b : ℝ) :
    ∫ t in 0..b, ⟪e, fderiv ℝ (Φ : E → E) (y + t • e) e⟫ = ⟪e, Φ (y + b • e)⟫ - ⟪e, Φ y⟫ := by
  have hΦ : ContDiff ℝ ∞ (Φ : E → E) := Φ.contDiff
  have hDc : Continuous (fderiv ℝ (Φ : E → E)) := hΦ.continuous_fderiv (by simp)
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ ↦ ⟪e, Φ (y + t • e)⟫)
      ⟪e, fderiv ℝ (Φ : E → E) (y + t • e) e⟫ t := by
    have h2 : HasDerivAt (fun t : ℝ ↦ Φ (y + t • e)) (fderiv ℝ (Φ : E → E) (y + t • e) e) t := by
      simpa [Function.comp_def] using
        ((hΦ.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t
        (((hasDerivAt_id t).smul_const e).const_add y)
    simpa using (hasDerivAt_const t e).inner ℝ h2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
    ((by fun_prop : Continuous fun t : ℝ ↦ ⟪e, fderiv ℝ (Φ : E → E) (y + t • e) e⟫)
      |>.intervalIntegrable _ _)]
  simp

omit [MeasurableSpace E] [BorelSpace E] in
/-- **The Leibniz rule for the transverse primitive.** For a smooth `c`, the primitive
`G y = ∫ t in 0..c y, P Φ (y + t • e)` of the transverse part of `Φ` is a test vector field on
`(ℝ ∙ e)ᗮ`, and its divergence is the integrated transverse trace plus the derivative of `c` in the
direction of the transverse field on the graph of `c`. -/
private theorem exists_divergenceCLM_primitive_eq (e : E) (Φ : 𝓓((⊤ : Opens E), E))
    {c : (ℝ ∙ e)ᗮ → ℝ} (hc : ContDiff ℝ ∞ c) :
    ∃ G : 𝓓((⊤ : Opens (ℝ ∙ e)ᗮ), (ℝ ∙ e)ᗮ), ∀ y, divergenceCLM G y =
      (∫ t in 0..c y, LinearMap.trace ℝ (ℝ ∙ e)ᗮ (((ℝ ∙ e)ᗮ.orthogonalProjectionOnto ∘L
        fderiv ℝ (Φ : E → E) ((y : E) + t • e) ∘L (ℝ ∙ e)ᗮ.subtypeL :
          (ℝ ∙ e)ᗮ →L[ℝ] (ℝ ∙ e)ᗮ) : (ℝ ∙ e)ᗮ →ₗ[ℝ] (ℝ ∙ e)ᗮ)) +
        fderiv ℝ c y (transverseTestField e Φ hc y) := by
  set P := (ℝ ∙ e)ᗮ.orthogonalProjectionOnto
  set f : (ℝ ∙ e)ᗮ → ℝ → (ℝ ∙ e)ᗮ := fun y t ↦ P (Φ ((y : E) + t • e))
  set f' : (ℝ ∙ e)ᗮ → ℝ → ((ℝ ∙ e)ᗮ →L[ℝ] (ℝ ∙ e)ᗮ) := fun y t ↦
    P ∘L fderiv ℝ (Φ : E → E) ((y : E) + t • e) ∘L (ℝ ∙ e)ᗮ.subtypeL
  have hΦ : ContDiff ℝ ∞ (Φ : E → E) := Φ.contDiff
  have hline : ContDiff ℝ ∞ (fun p : (ℝ ∙ e)ᗮ × ℝ ↦ (p.1 : E) + p.2 • e) :=
    ((ℝ ∙ e)ᗮ.subtypeL.contDiff.comp contDiff_fst).add (contDiff_snd.smul contDiff_const)
  have hfc : ContDiff ℝ ∞ (Function.uncurry f) := P.contDiff.comp (hΦ.comp hline)
  have hf' (y : (ℝ ∙ e)ᗮ) (t : ℝ) : HasFDerivAt (f · t) (f' y t) y :=
    P.hasFDerivAt.comp y (((hΦ.differentiable (by simp)) _).hasFDerivAt.comp y
      ((ℝ ∙ e)ᗮ.subtypeL.hasFDerivAt.add_const _))
  have hf'c : Continuous (Function.uncurry f') := by
    have : Continuous fun p : (ℝ ∙ e)ᗮ × ℝ ↦ f' p.1 p.2 :=
      continuous_const.clm_comp (((hΦ.continuous_fderiv (by simp)).comp'
        hline.continuous).clm_comp continuous_const)
    exact this
  have hGc : ContDiff ℝ ∞ (fun y ↦ ∫ t in 0..c y, f y t) :=
    (intervalIntegral.contDiff_parametric_primitive_of_contDiff hfc 0).comp
      (contDiff_id.prodMk hc)
  have hGs : HasCompactSupport (fun y ↦ ∫ t in 0..c y, f y t) :=
    hasCompactSupport_of_forall_add_smul_notMem_tsupport e Φ.hasCompactSupport fun y hy ↦ by
      simp [f, image_eq_zero_of_notMem_tsupport (hy _)]
  refine ⟨⟨fun y ↦ ∫ t in 0..c y, f y t, hGc, hGs, subset_univ _⟩, fun y ↦ ?_⟩
  have hd := intervalIntegral.hasFDerivAt_parametric_primitive_comp 0 hfc.continuous hf' hf'c
    ((hc.differentiable (by simp)) y).hasFDerivAt
  have htr := intervalIntegral_trace (g := f' y) (hf'c.comp (Continuous.prodMk_right y)) 0 (c y)
  rw [divergenceCLM_apply, ← TauCeti.traceCLM_apply, TestFunction.coe_mk, hd.fderiv, map_add,
    TauCeti.traceCLM_apply, TauCeti.traceCLM_apply, ← htr]
  exact congrArg₂ (· + ·) rfl (LinearMap.trace_smulRight _ _)

open scoped RealInnerProductSpace in
/-- **The divergence along the graph of a smooth function.** For a test vector field `Φ` on `E`
and a smooth `c : (ℝ ∙ e)ᗮ → ℝ`, integrating `div Φ` over the segments from `y` to `y + c y • e`
gives the flux of the normal component `⟪e, Φ⟫` through the graph and the base, plus the pairing of
`c` with the divergence of the transverse field along the graph. -/
private theorem integral_intervalIntegral_divergenceCLM_eq (e : E) (he : ‖e‖ = 1)
    (Φ : 𝓓((⊤ : Opens E), E)) {c : (ℝ ∙ e)ᗮ → ℝ} (hc : ContDiff ℝ ∞ c) :
    ∫ y : (ℝ ∙ e)ᗮ, ∫ t in 0..c y, divergenceCLM Φ ((y : E) + t • e) =
      (∫ y : (ℝ ∙ e)ᗮ, (⟪e, Φ ((y : E) + c y • e)⟫ - ⟪e, Φ y⟫)) +
        ∫ y, divergenceCLM (transverseTestField e Φ hc) y * c y := by
  obtain ⟨G, hG⟩ := exists_divergenceCLM_primitive_eq e Φ hc
  set b := transverseTestField e Φ hc
  have hDc : Continuous (fderiv ℝ (Φ : E → E)) := Φ.contDiff.continuous_fderiv (by simp)
  have hpoint (y : (ℝ ∙ e)ᗮ) : ∫ t in 0..c y, divergenceCLM Φ ((y : E) + t • e) =
      (divergenceCLM G y - fderiv ℝ c y (b y)) +
        (⟪e, Φ ((y : E) + c y • e)⟫ - ⟪e, Φ y⟫) := by
    have htr : Continuous fun t : ℝ ↦ LinearMap.trace ℝ (ℝ ∙ e)ᗮ
        (((ℝ ∙ e)ᗮ.orthogonalProjectionOnto ∘L fderiv ℝ (Φ : E → E) ((y : E) + t • e) ∘L
          (ℝ ∙ e)ᗮ.subtypeL : (ℝ ∙ e)ᗮ →L[ℝ] (ℝ ∙ e)ᗮ) : (ℝ ∙ e)ᗮ →ₗ[ℝ] (ℝ ∙ e)ᗮ) :=
      ((TauCeti.traceCLM ℝ (ℝ ∙ e)ᗮ).continuous.comp (continuous_const.clm_comp
        ((hDc.comp' (by fun_prop)).clm_comp continuous_const))).congr
        fun t ↦ TauCeti.traceCLM_apply _
    have hnc : Continuous fun t : ℝ ↦ ⟪e, fderiv ℝ (Φ : E → E) ((y : E) + t • e) e⟫ := by
      fun_prop
    simp_rw [divergenceCLM_add_smul_eq e he Φ y]
    rw [intervalIntegral.integral_add (htr.intervalIntegrable _ _) (hnc.intervalIntegrable _ _),
      intervalIntegral_inner_fderiv_eq e Φ y (c y), hG]
    ring
  -- Integrate over the hyperplane: `∫ div G = 0`, and integrate `∂ c` by parts against `b`.
  have hiG : Integrable (divergenceCLM G) :=
    (divergenceCLM G).continuous.integrable_of_hasCompactSupport (divergenceCLM G).hasCompactSupport
  have hiD : Integrable fun y ↦ fderiv ℝ c y (b y) :=
    ((hc.continuous_fderiv (by simp)).clm_apply b.continuous).integrable_of_hasCompactSupport
      (b.hasCompactSupport.mono (Function.support_subset_iff'.2 fun y hy ↦ by
        simp [Function.notMem_support.1 hy]))
  have hiA : Integrable fun y : (ℝ ∙ e)ᗮ ↦ ⟪e, Φ ((y : E) + c y • e)⟫ - ⟪e, Φ y⟫ :=
    ((continuous_const.inner (Φ.continuous.comp ((ℝ ∙ e)ᗮ.subtypeL.continuous.add
      (hc.continuous.smul continuous_const)))).sub (continuous_const.inner
        (Φ.continuous.comp (ℝ ∙ e)ᗮ.subtypeL.continuous))).integrable_of_hasCompactSupport
      (hasCompactSupport_of_forall_add_smul_notMem_tsupport e Φ.hasCompactSupport fun y hy ↦ by
        have h0 := hy 0
        rw [zero_smul, add_zero] at h0
        simp [image_eq_zero_of_notMem_tsupport (hy _), image_eq_zero_of_notMem_tsupport h0])
  have hIBP : ∫ y, divergenceCLM b y * c y = -∫ y, fderiv ℝ c y (b y) := by
    simpa [smul_eq_mul] using ((hc.of_le (by simp)).contDiffOn.hasWeakFDerivOn_fderiv
      (μ := volume) (Ω := ⊤)).integral_divergenceCLM_smul_eq_neg_integral b
  have hiGD : Integrable fun y ↦ divergenceCLM G y - fderiv ℝ c y (b y) := hiG.sub hiD
  simp_rw [hpoint]
  rw [integral_add hiGD hiA, integral_sub hiG hiD, integral_divergenceCLM_eq_zero, hIBP]
  ring

end Leibniz

section Mollification

open ContinuousLinearMap
open scoped Convolution

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H]

/-- Fubini for the pairing of a continuous compactly supported `ψ` with a mollification `ρ ⋆ u`,
written with translates of `ψ`, together with the integrability of the outer integrand. -/
private theorem integral_mul_normed_convolution_eq (ρ : ContDiffBump (0 : H)) {ψ u : H → ℝ}
    (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) (hu : Integrable u) :
    Integrable (fun t ↦ ρ.normed volume t * ∫ y, ψ (y + t) * u y) ∧
      ∫ x, ψ x * (ρ.normed volume ⋆[lsmul ℝ ℝ, volume] u) x =
        ∫ t, ρ.normed volume t * ∫ y, ψ (y + t) * u y := by
  have htr (t : H) : ∫ x, ψ x * u (x - t) = ∫ y, ψ (y + t) * u y := by
    simpa using (integral_add_right_eq_self (μ := volume) (fun x ↦ ψ x * u (x - t)) t).symm
  obtain ⟨C, hC⟩ := hψ.bounded_above_of_compact_support hψc
  refine ⟨?_, ?_⟩
  · have hprod := (ρ.integrable_normed (μ := volume).convolution_integrand (lsmul ℝ ℝ) hu).bdd_mul
      (hψ.comp continuous_fst).aestronglyMeasurable (.of_forall fun p ↦ hC p.1)
    refine hprod.integral_prod_right.congr (.of_forall fun t ↦ ?_)
    simp only [lsmul_apply, smul_eq_mul, Function.comp_apply]
    rw [← htr, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun x ↦ by ring)
  · rw [integral_mul_convolution_eq_integral_mul_integral_comp_sub hψ hψc ρ.integrable_normed
      ρ.hasCompactSupport_normed (hu.locallyIntegrable.locallyIntegrableOn univ)
      fun _ _ _ _ ↦ mem_univ _]
    simp_rw [htr]

/-- **One sheet of the mollified boundary.** Let `M` bound
`∫_D √(1 - ‖φ‖²) + ∫ div φ · v` over all test vector fields `φ` with `‖φ‖ ≤ 1`. If `α` is a
continuous compactly supported function and `β` a test vector field with `α² + ‖β‖² ≤ 1`, then
the pairings of `α` with the mollified indicator `ρ ⋆ 1_D` and of `div β` with the mollification
`ρ ⋆ v` add up to at most `M`: by Fubini this is an average of the same pairings for the
translates of `(α, β)`, each at most `M`. -/
private theorem integral_mul_convolution_indicator_add_le {D : Set H} (hD : MeasurableSet D)
    (hDfin : volume D ≠ ∞) {v : H → ℝ} (hv : Integrable v) {M : ℝ}
    (hM : ∀ φ : 𝓓((⊤ : Opens H), H), (∀ y, ‖φ y‖ ≤ 1) →
      (∫ y in D, √(1 - ‖φ y‖ ^ 2)) + ∫ y, divergenceCLM φ y * v y ≤ M)
    (ρ : ContDiffBump (0 : H)) {α : H → ℝ} (hα : Continuous α) (hαc : HasCompactSupport α)
    (β : 𝓓((⊤ : Opens H), H)) (hαβ : ∀ y, α y ^ 2 + ‖β y‖ ^ 2 ≤ 1) :
    (∫ y, α y * (ρ.normed volume ⋆[lsmul ℝ ℝ, volume] D.indicator 1) y) +
      ∫ y, divergenceCLM β y * (ρ.normed volume ⋆[lsmul ℝ ℝ, volume] v) y ≤ M := by
  have h1D : Integrable (D.indicator (1 : H → ℝ)) :=
    (integrableOn_const hDfin).integrable_indicator hD
  obtain ⟨hi₁, he₁⟩ := integral_mul_normed_convolution_eq ρ hα hαc h1D
  obtain ⟨hi₂, he₂⟩ := integral_mul_normed_convolution_eq ρ (divergenceCLM β).continuous
    (divergenceCLM β).hasCompactSupport hv
  -- For each translation `t`, the translated pair `(α (· + t), β (· + t))` is admissible.
  have hinner (t : H) :
      (∫ y, α (y + t) * D.indicator 1 y) + ∫ y, divergenceCLM β (y + t) * v y ≤ M := by
    let β' := translateTestFunction (h := -t) (V := ⊤) (Omega := ⊤) (mapsTo_univ _ _) β
    have hβ' (y : H) : β' y = β (y + t) := by
      simp only [β']
      rw [translateTestFunction_apply, sub_neg_eq_add]
    have hdiv (y : H) : divergenceCLM β' y = divergenceCLM β (y + t) := by
      simp only [β']
      rw [divergenceCLM_translateTestFunction, translateTestFunction_apply, sub_neg_eq_add]
    have hβ1 (y : H) : ‖β' y‖ ≤ 1 := by
      rw [hβ']
      nlinarith [hαβ (y + t), sq_nonneg (α (y + t)), norm_nonneg (β (y + t))]
    have hind : (fun y ↦ α (y + t) * D.indicator 1 y) = D.indicator fun y ↦ α (y + t) := by
      ext y
      by_cases hy : y ∈ D <;> simp [hy]
    have hle : ∫ y in D, α (y + t) ≤ ∫ y in D, √(1 - ‖β' y‖ ^ 2) := by
      refine setIntegral_mono_on ((hα.comp (continuous_id.add continuous_const))
        |>.integrable_of_hasCompactSupport (hαc.comp_homeomorph (Homeomorph.addRight t))
        |>.integrableOn) ((integrableOn_const hDfin (C := (1 : ℝ))).mono'
          (by fun_prop) (.of_forall fun y ↦ ?_)) hD fun y _ ↦ ?_
      · rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        exact Real.sqrt_le_one.mpr (by nlinarith [norm_nonneg (β' y)])
      · exact (le_abs_self _).trans (Real.abs_le_sqrt (by rw [hβ']; linarith [hαβ (y + t)]))
    calc (∫ y, α (y + t) * D.indicator 1 y) + ∫ y, divergenceCLM β (y + t) * v y
        = (∫ y in D, α (y + t)) + ∫ y, divergenceCLM β' y * v y := by
          rw [hind, integral_indicator hD]
          simp_rw [hdiv]
      _ ≤ (∫ y in D, √(1 - ‖β' y‖ ^ 2)) + ∫ y, divergenceCLM β' y * v y := by gcongr
      _ ≤ M := hM β' hβ1
  rw [he₁, he₂, ← integral_add hi₁ hi₂]
  calc ∫ t, ρ.normed volume t * (∫ y, α (y + t) * D.indicator 1 y) +
        ρ.normed volume t * ∫ y, divergenceCLM β (y + t) * v y
      ≤ ∫ t, ρ.normed volume t * M := by
        refine integral_mono (hi₁.add hi₂) (ρ.integrable_normed.mul_const M) fun t ↦ ?_
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (hinner t) (ρ.nonneg_normed t)
    _ = M := by rw [integral_mul_const, ρ.integral_normed, one_mul]

end Mollification

section Symmetral

open ContinuousLinearMap
open scoped Convolution RealInnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The pointwise error estimate for the two sheets: if the normal components `p`, `q` on the
sheets `t = ± c` have size at most one and differ by at most `2 K |c|`, and `w ∈ [0, 1]`, then
`(p - q) (1 - w)` is controlled by `|w - i|` where the profile is positive (`i = 1`), and by
`|c - v| = |c|` where it vanishes (`i = 0`, `v = 0`). -/
private theorem sub_mul_one_sub_le {p q w c v i K : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) (hK : 0 ≤ K)
    (hp : |p| ≤ 1) (hq : |q| ≤ 1) (hpq : |p - q| ≤ 2 * K * |c|) (hi : i = 1 ∨ i = 0 ∧ v = 0) :
    (p - q) * (1 - w) ≤ 2 * |w - i| + 2 * K * |c - v| := by
  have hmul : (p - q) * (1 - w) ≤ |p - q| * (1 - w) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith [hw.2])
  have htwo : |p - q| ≤ 2 := (abs_sub _ _).trans (by linarith)
  rcases hi with rfl | ⟨rfl, rfl⟩
  · rw [abs_of_nonpos (by linarith [hw.2] : w - 1 ≤ 0)]
    nlinarith [abs_nonneg (c - v), hw.2]
  · rw [sub_zero, sub_zero]
    nlinarith [abs_nonneg (p - q), abs_nonneg w, hw.1]

/-- **The pairing with a symmetric segment.** For a continuous `g : ℝ → ℝ` bounded by `C`,
changing the half-length of the symmetric interval from `b` to `a` changes `∫_{-a}^{a} g` by at
most `2 C |b - a|`. -/
private theorem intervalIntegral_neg_le_add {g : ℝ → ℝ} (hg : Continuous g) {C : ℝ}
    (hC : ∀ t, ‖g t‖ ≤ C) (a b : ℝ) :
    ∫ t in -a..a, g t ≤ (∫ t in -b..b, g t) + 2 * C * |b - a| := by
  have hi (p q : ℝ) : IntervalIntegrable g volume p q := hg.intervalIntegrable _ _
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (hi (-a) (-b)) (hi (-b) a)
  have hsplit' := intervalIntegral.integral_add_adjacent_intervals (hi (-b) b) (hi b a)
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := -a) (b := -b)
    fun t _ ↦ hC t
  have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := b) (b := a) fun t _ ↦ hC t
  have h3 : |-b - -a| = |b - a| := by rw [← abs_neg]; ring_nf
  rw [Real.norm_eq_abs, h3] at h1
  rw [Real.norm_eq_abs, abs_sub_comm] at h2
  rw [← hsplit, ← hsplit']
  linarith [le_abs_self (∫ t in -a..-b, g t), le_abs_self (∫ t in b..a, g t)]

/-- For a jointly continuous bounded `g`, the pairings `y ↦ ∫ t in -u y..u y, g y t` with the
symmetric segments under an integrable profile `u` are integrable. -/
private theorem integrable_intervalIntegral_neg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
    {g : H → ℝ → ℝ} (hg : Continuous (Function.uncurry g)) {C : ℝ} (hC : ∀ y t, ‖g y t‖ ≤ C)
    {u : H → ℝ} (hu : Integrable u) :
    Integrable fun y ↦ ∫ t in -u y..u y, g y t := by
  have hF : Continuous fun p : H × ℝ ↦ ∫ t in -p.2..p.2, g p.1 t := by
    have h1 := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (μ := volume) (a₀ := 0) (f := fun (p : H × ℝ) t ↦ g p.1 t)
      (hg.comp (continuous_fst.fst.prodMk continuous_snd)) continuous_snd
    have h2 := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (μ := volume) (a₀ := 0) (f := fun (p : H × ℝ) t ↦ g p.1 t)
      (hg.comp (continuous_fst.fst.prodMk continuous_snd)) continuous_snd.neg
    refine (h1.sub h2).congr fun p ↦ ?_
    exact intervalIntegral.integral_interval_sub_left ((hg.comp
      (Continuous.prodMk_right p.1)).intervalIntegrable _ _)
      ((hg.comp (Continuous.prodMk_right p.1)).intervalIntegrable _ _)
  refine ((hu.abs.const_mul (2 * C)).mono' (hF.comp_aestronglyMeasurable
    (aestronglyMeasurable_id.prodMk hu.aestronglyMeasurable)) (.of_forall fun y ↦ ?_))
  calc ‖∫ t in -u y..u y, g y t‖ ≤ C * |u y - -u y| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun t _ ↦ hC y t
    _ = 2 * C * |u y| := by
        rw [sub_neg_eq_add, ← two_mul, abs_mul, abs_two]
        ring

omit [MeasurableSpace E] [BorelSpace E] in
/-- The integrand `y ↦ ∫ t in 0..c y, div Φ (y + t • e)` is integrable for continuous `c`. -/
private theorem integrable_intervalIntegral_divergenceCLM (e : E) (Φ : 𝓓((⊤ : Opens E), E))
    [MeasurableSpace E] [BorelSpace E] {c : (ℝ ∙ e)ᗮ → ℝ} (hc : Continuous c) :
    Integrable fun y : (ℝ ∙ e)ᗮ ↦ ∫ t in 0..c y, divergenceCLM Φ ((y : E) + t • e) := by
  refine Continuous.integrable_of_hasCompactSupport ?_
    (hasCompactSupport_of_forall_add_smul_notMem_tsupport e (divergenceCLM Φ).hasCompactSupport
      fun y hy ↦ by simp [image_eq_zero_of_notMem_tsupport (hy _)])
  have hg : Continuous (Function.uncurry fun (y : (ℝ ∙ e)ᗮ) (t : ℝ) ↦
      divergenceCLM Φ ((y : E) + t • e)) :=
    (divergenceCLM Φ).continuous.comp (((ℝ ∙ e)ᗮ.subtypeL.continuous.comp continuous_fst).add
      (continuous_snd.smul continuous_const))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hg hc

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The normal component `y ↦ ⟪e, Φ (y + c y • e)⟫` of a test vector field on the graph of a
continuous `c` is continuous with compact support. -/
private theorem continuous_hasCompactSupport_inner_add_smul (e : E) (Φ : 𝓓((⊤ : Opens E), E))
    {c : (ℝ ∙ e)ᗮ → ℝ} (hc : Continuous c) :
    Continuous (fun y : (ℝ ∙ e)ᗮ ↦ ⟪e, Φ ((y : E) + c y • e)⟫) ∧
      HasCompactSupport (fun y : (ℝ ∙ e)ᗮ ↦ ⟪e, Φ ((y : E) + c y • e)⟫) :=
  ⟨continuous_const.inner (Φ.continuous.comp ((ℝ ∙ e)ᗮ.subtypeL.continuous.add
    (hc.smul continuous_const))),
    hasCompactSupport_of_forall_add_smul_notMem_tsupport e Φ.hasCompactSupport fun y hy ↦ by
      simp [image_eq_zero_of_notMem_tsupport (hy _)]⟩

/-- **The two sheets of a symmetric region.** For a smooth `c` and a continuous `w`, the pairing of
`div Φ` with the region `{y + t • e | |t| < c y}` is the sum of the contributions of the sheets
`t = c y` and `t = -c y`, each made of a normal component weighted by `w` and of the pairing of `c`
with the divergence of a transverse field, plus the normal components weighted by `1 - w`. -/
private theorem integral_intervalIntegral_neg_eq {e : E} (he : ‖e‖ = 1)
    (Φ : 𝓓((⊤ : Opens E), E)) {c w : (ℝ ∙ e)ᗮ → ℝ} (hc : ContDiff ℝ ∞ c) (hw : Continuous w) :
    ∫ y : (ℝ ∙ e)ᗮ, ∫ t in -c y..c y, divergenceCLM Φ ((y : E) + t • e) =
      ((∫ y : (ℝ ∙ e)ᗮ, ⟪e, Φ ((y : E) + c y • e)⟫ * w y) +
          ∫ y, divergenceCLM (transverseTestField e Φ hc) y * c y) +
        ((∫ y : (ℝ ∙ e)ᗮ, -⟪e, Φ ((y : E) + -c y • e)⟫ * w y) +
          ∫ y, divergenceCLM (transverseTestField e Φ hc.neg) y * c y) +
        ∫ y : (ℝ ∙ e)ᗮ,
          (⟪e, Φ ((y : E) + c y • e)⟫ + -⟪e, Φ ((y : E) + -c y • e)⟫) * (1 - w y) := by
  have hgc (y : (ℝ ∙ e)ᗮ) : Continuous fun t : ℝ ↦ divergenceCLM Φ ((y : E) + t • e) :=
    (divergenceCLM Φ).continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
  -- Split the symmetric interval at `0` and apply the Leibniz identity to both sheets.
  have hsplit (y : (ℝ ∙ e)ᗮ) : ∫ t in -c y..c y, divergenceCLM Φ ((y : E) + t • e) =
      (∫ t in 0..c y, divergenceCLM Φ ((y : E) + t • e)) -
        ∫ t in 0..-c y, divergenceCLM Φ ((y : E) + t • e) :=
    (intervalIntegral.integral_interval_sub_left ((hgc y).intervalIntegrable _ _)
      ((hgc y).intervalIntegrable _ _)).symm
  rw [integral_congr_ae (.of_forall hsplit), integral_sub
    (integrable_intervalIntegral_divergenceCLM e Φ hc.continuous)
    (integrable_intervalIntegral_divergenceCLM e Φ hc.neg.continuous),
    integral_intervalIntegral_divergenceCLM_eq e he Φ hc,
    integral_intervalIntegral_divergenceCLM_eq e he Φ hc.neg]
  obtain ⟨hpc, hps⟩ := continuous_hasCompactSupport_inner_add_smul e Φ hc.continuous
  obtain ⟨hmc, hms⟩ := continuous_hasCompactSupport_inner_add_smul e Φ hc.neg.continuous
  obtain ⟨h0c, h0s⟩ := continuous_hasCompactSupport_inner_add_smul e Φ (c := fun _ ↦ 0)
    continuous_const
  simp only [zero_smul, add_zero] at h0c h0s
  have hp := hpc.integrable_of_hasCompactSupport (μ := volume) hps
  have hm := hmc.integrable_of_hasCompactSupport (μ := volume) hms
  have h0 := h0c.integrable_of_hasCompactSupport (μ := volume) h0s
  have hpw : Integrable fun y : (ℝ ∙ e)ᗮ ↦ ⟪e, Φ ((y : E) + c y • e)⟫ * w y :=
    (hpc.mul hw).integrable_of_hasCompactSupport hps.mul_right
  have hmw : Integrable fun y : (ℝ ∙ e)ᗮ ↦ -⟪e, Φ ((y : E) + -c y • e)⟫ * w y :=
    (hmc.neg.mul hw).integrable_of_hasCompactSupport hms.neg.mul_right
  have hr : Integrable fun y : (ℝ ∙ e)ᗮ ↦
      (⟪e, Φ ((y : E) + c y • e)⟫ + -⟪e, Φ ((y : E) + -c y • e)⟫) * (1 - w y) :=
    ((hpc.add hmc.neg).mul (continuous_const.sub hw)).integrable_of_hasCompactSupport
      (hps.add hms.neg).mul_right
  have hsum : Integrable fun y : (ℝ ∙ e)ᗮ ↦
      ⟪e, Φ ((y : E) + c y • e)⟫ * w y + -⟪e, Φ ((y : E) + -c y • e)⟫ * w y := hpw.add hmw
  have hp0 : Integrable fun y : (ℝ ∙ e)ᗮ ↦ ⟪e, Φ ((y : E) + c y • e)⟫ - ⟪e, Φ y⟫ := hp.sub h0
  have hm0 : Integrable fun y : (ℝ ∙ e)ᗮ ↦ ⟪e, Φ ((y : E) + -c y • e)⟫ - ⟪e, Φ y⟫ := hm.sub h0
  have hnorm : (∫ y : (ℝ ∙ e)ᗮ, (⟪e, Φ ((y : E) + c y • e)⟫ - ⟪e, Φ y⟫)) -
      ∫ y : (ℝ ∙ e)ᗮ, (⟪e, Φ ((y : E) + -c y • e)⟫ - ⟪e, Φ y⟫) =
      ((∫ y : (ℝ ∙ e)ᗮ, ⟪e, Φ ((y : E) + c y • e)⟫ * w y) +
        ∫ y : (ℝ ∙ e)ᗮ, -⟪e, Φ ((y : E) + -c y • e)⟫ * w y) +
        ∫ y : (ℝ ∙ e)ᗮ, (⟪e, Φ ((y : E) + c y • e)⟫ + -⟪e, Φ ((y : E) + -c y • e)⟫) *
          (1 - w y) := by
    rw [← integral_sub hp0 hm0, ← integral_add hpw hmw,
      ← integral_add hsum hr]
    congr 1
    ext y
    ring
  have hneg : ∫ y, divergenceCLM (transverseTestField e Φ hc.neg) y * -c y =
      -∫ y, divergenceCLM (transverseTestField e Φ hc.neg) y * c y := by
    simp [mul_neg, integral_neg]
  rw [hneg]
  linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- For a `K`-Lipschitz `f`, the components along a unit vector `e` of `f` at the points
`x ± a • e` differ by at most `2 K |a|`. -/
private theorem abs_inner_sub_inner_le {e : E} (he : ‖e‖ = 1) {f : E → E} {K : NNReal}
    (hK : LipschitzWith K f) (x : E) (a : ℝ) :
    |⟪e, f (x + a • e)⟫ - ⟪e, f (x + -a • e)⟫| ≤ 2 * K * |a| := by
  have hd := hK.dist_le_mul (x + a • e) (x + -a • e)
  rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, he,
    mul_one, Real.norm_eq_abs, sub_neg_eq_add, ← two_mul, abs_mul, abs_two] at hd
  rw [← inner_sub_right]
  exact (abs_real_inner_le_norm _ _).trans (by rw [he, one_mul]; linarith)

/-- **The symmetric region under a mollified profile.** Let `M` bound
`∫_D √(1 - ‖φ‖²) + ∫ div φ · v` over the test vector fields `φ` on `(ℝ ∙ e)ᗮ` with `‖φ‖ ≤ 1`, where
`v` vanishes off `D`. For a test vector field `Φ` on `E` with `‖Φ‖ ≤ 1` and Lipschitz constant `K`,
and the mollifications `c = ρ ⋆ v` and `w = ρ ⋆ 1_D`, the pairing of `div Φ` with the region
`{y + t • e | |t| < c y}` is at most `2 M`, up to errors controlled by `‖w - 1_D‖₁` and `‖c - v‖₁`.
Each sheet `t = ± c y` contributes at most `M` by `integral_mul_convolution_indicator_add_le`.
Where `D` fails, the normal components of `Φ` on the two sheets nearly cancel, since `c` is small
there. -/
private theorem integral_intervalIntegral_neg_convolution_le {e : E} (he : ‖e‖ = 1)
    {D : Set (ℝ ∙ e)ᗮ} (hD : MeasurableSet D) (hDfin : volume D ≠ ⊤) {v : (ℝ ∙ e)ᗮ → ℝ}
    (hv : Integrable v) (hvD : ∀ y ∉ D, v y = 0) {M : ℝ}
    (hM : ∀ φ : 𝓓((⊤ : Opens (ℝ ∙ e)ᗮ), (ℝ ∙ e)ᗮ), (∀ y, ‖φ y‖ ≤ 1) →
      (∫ y in D, √(1 - ‖φ y‖ ^ 2)) + ∫ y, divergenceCLM φ y * v y ≤ M)
    (Φ : 𝓓((⊤ : Opens E), E)) (hΦ : ∀ x, ‖Φ x‖ ≤ 1) {K : NNReal} (hK : LipschitzWith K Φ)
    (ρ : ContDiffBump (0 : (ℝ ∙ e)ᗮ)) :
    ∫ y : (ℝ ∙ e)ᗮ, ∫ t in -(ρ.normed volume ⋆[lsmul ℝ ℝ, volume] v) y..
        (ρ.normed volume ⋆[lsmul ℝ ℝ, volume] v) y, divergenceCLM Φ ((y : E) + t • e) ≤
      2 * M +
        2 * (∫ y, |(ρ.normed volume ⋆[lsmul ℝ ℝ, volume] D.indicator 1) y - D.indicator 1 y|) +
        2 * K * ∫ y, |(ρ.normed volume ⋆[lsmul ℝ ℝ, volume] v) y - v y| := by
  set c := ρ.normed volume ⋆[lsmul ℝ ℝ, volume] v
  set w := ρ.normed volume ⋆[lsmul ℝ ℝ, volume] D.indicator (1 : (ℝ ∙ e)ᗮ → ℝ)
  have h1D : Integrable (D.indicator (1 : (ℝ ∙ e)ᗮ → ℝ)) :=
    (integrableOn_const hDfin).integrable_indicator hD
  have hcs : ContDiff ℝ ∞ c :=
    ρ.hasCompactSupport_normed.contDiff_convolution_left _ ρ.contDiff_normed hv.locallyIntegrable
  have hwc : Continuous w := (ρ.hasCompactSupport_normed.contDiff_convolution_left (n := 0) _
    ρ.contDiff_normed h1D.locallyIntegrable).continuous
  rw [integral_intervalIntegral_neg_eq he Φ hcs hwc]
  -- Each sheet contributes at most `M`.
  have hsq (x : E) : ⟪e, Φ x⟫ ^ 2 + ‖(ℝ ∙ e)ᗮ.orthogonalProjectionOnto (Φ x)‖ ^ 2 ≤ 1 := by
    rw [← Submodule.norm_coe, Submodule.coe_orthogonalProjectionOnto_orthogonal_singleton he,
      real_inner_comm, inner_sq_add_norm_sub_sq_eq_norm_sq _ he]
    nlinarith [hΦ x, norm_nonneg (Φ x)]
  obtain ⟨hpc, hps⟩ := continuous_hasCompactSupport_inner_add_smul e Φ hcs.continuous
  obtain ⟨hmc, hms⟩ := continuous_hasCompactSupport_inner_add_smul e Φ hcs.neg.continuous
  have hKp : (∫ y : (ℝ ∙ e)ᗮ, ⟪e, Φ ((y : E) + c y • e)⟫ * w y) +
      ∫ y, divergenceCLM (transverseTestField e Φ hcs) y * c y ≤ M :=
    integral_mul_convolution_indicator_add_le hD hDfin hv hM ρ hpc hps
      (transverseTestField e Φ hcs) fun y ↦ by simpa [transverseTestField_apply] using hsq _
  have hKm : (∫ y : (ℝ ∙ e)ᗮ, -⟪e, Φ ((y : E) + -c y • e)⟫ * w y) +
      ∫ y, divergenceCLM (transverseTestField e Φ hcs.neg) y * c y ≤ M :=
    integral_mul_convolution_indicator_add_le (α := fun y ↦ -⟪e, Φ ((y : E) + -c y • e)⟫) hD
      hDfin hv hM ρ hmc.neg hms.neg (transverseTestField e Φ hcs.neg) fun y ↦ by
        simpa [transverseTestField_apply] using hsq _
  -- Where `D` fails, `v = 0` and the two normal components nearly cancel.
  have hwI : Integrable w := ρ.integrable_normed.integrable_convolution (lsmul ℝ ℝ) h1D
  have hcI : Integrable c := ρ.integrable_normed.integrable_convolution (lsmul ℝ ℝ) hv
  have hI1 : Integrable fun y ↦ 2 * |w y - D.indicator 1 y| := ((hwI.sub h1D).abs).const_mul 2
  have hI2 : Integrable fun y ↦ 2 * K * |c y - v y| := ((hcI.sub hv).abs).const_mul _
  have herr : ∫ y : (ℝ ∙ e)ᗮ,
      (⟪e, Φ ((y : E) + c y • e)⟫ + -⟪e, Φ ((y : E) + -c y • e)⟫) * (1 - w y) ≤
      2 * (∫ y, |w y - D.indicator 1 y|) + 2 * K * ∫ y, |c y - v y| := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add hI1 hI2]
    refine integral_mono (((hpc.add hmc.neg).mul (continuous_const.sub hwc))
      |>.integrable_of_hasCompactSupport (hps.add hms.neg).mul_right) (hI1.add hI2) fun y ↦ ?_
    have hone (x : E) : |⟪e, Φ x⟫| ≤ 1 :=
      (abs_real_inner_le_norm e (Φ x)).trans (by rw [he, one_mul]; exact hΦ x)
    have hlip := abs_inner_sub_inner_le he hK (y : E) (c y)
    have hi : D.indicator 1 y = (1 : ℝ) ∨ D.indicator 1 y = (0 : ℝ) ∧ v y = 0 := by
      by_cases hy : y ∈ D
      · exact .inl (by simp [hy])
      · exact .inr ⟨by simp [hy], hvD y hy⟩
    have hw : w y ∈ Icc (0 : ℝ) 1 := ρ.normed_convolution_mem_Icc h1D.locallyIntegrable
      (.of_forall fun x ↦ by by_cases hx : x ∈ D <;> simp [hx]) y
    simpa [sub_eq_add_neg] using sub_mul_one_sub_le hw K.coe_nonneg (hone _) (hone _) hlip hi
  linarith

/-- Mollifications by normalized bumps with shrinking radii converge in `L¹`, read as real
integrals of absolute values. -/
private theorem tendsto_integral_abs_normed_convolution_sub {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
    {ρ : ℕ → ContDiffBump (0 : H)} (hρ : Tendsto (fun n ↦ (ρ n).rOut) atTop (𝓝 0)) {u : H → ℝ}
    (hu : Integrable u) :
    Tendsto (fun n ↦ ∫ y, |((ρ n).normed volume ⋆[lsmul ℝ ℝ, volume] u) y - u y|) atTop (𝓝 0) := by
  refine ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (tendsto_lintegral_enorm_normed_convolution_sub hρ hu)).congr fun n ↦ ?_
  have hm : AEStronglyMeasurable (fun y ↦ ((ρ n).normed volume ⋆[lsmul ℝ ℝ, volume] u) y - u y) :=
    ((ρ n).integrable_normed.integrable_convolution (lsmul ℝ ℝ) hu).aestronglyMeasurable.sub
      hu.aestronglyMeasurable
  rw [Function.comp_apply, ← integral_norm_eq_lintegral_eNorm hm]
  simp only [Real.norm_eq_abs]

/-- **The pairing with a symmetric region over the hyperplane.** Let `D ⊆ (ℝ ∙ e)ᗮ` be measurable
of finite volume and `v` integrable, vanishing off `D`. If `M` bounds
`∫_D √(1 - ‖φ‖²) + ∫ div φ · v` over all test vector fields `φ` on `(ℝ ∙ e)ᗮ` with `‖φ‖ ≤ 1`, then
for every test vector field `Φ` on `E` with `‖Φ‖ ≤ 1` the pairing of `div Φ` with the region
`{y + t • e | |t| < v y}` is at most `2 M`. The profile `v` is mollified, the mollified bound is
`integral_intervalIntegral_neg_convolution_le`, and the pairing depends `L¹`-continuously on the
profile. -/
private theorem integral_intervalIntegral_neg_le {e : E} (he : ‖e‖ = 1)
    {D : Set (ℝ ∙ e)ᗮ} (hD : MeasurableSet D) (hDfin : volume D ≠ ⊤) {v : (ℝ ∙ e)ᗮ → ℝ}
    (hv : Integrable v) (hvD : ∀ y ∉ D, v y = 0) {M : ℝ}
    (hM : ∀ φ : 𝓓((⊤ : Opens (ℝ ∙ e)ᗮ), (ℝ ∙ e)ᗮ), (∀ y, ‖φ y‖ ≤ 1) →
      (∫ y in D, √(1 - ‖φ y‖ ^ 2)) + ∫ y, divergenceCLM φ y * v y ≤ M)
    (Φ : 𝓓((⊤ : Opens E), E)) (hΦ : ∀ x, ‖Φ x‖ ≤ 1) :
    ∫ y : (ℝ ∙ e)ᗮ, ∫ t in -v y..v y, divergenceCLM Φ ((y : E) + t • e) ≤ 2 * M := by
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport Φ.hasCompactSupport Φ.contDiff
    (by simp)
  obtain ⟨C, hC⟩ := (divergenceCLM Φ).continuous.bounded_above_of_compact_support
    (divergenceCLM Φ).hasCompactSupport
  set g : (ℝ ∙ e)ᗮ → ℝ → ℝ := fun y t ↦ divergenceCLM Φ ((y : E) + t • e)
  have hg : Continuous (Function.uncurry g) :=
    (divergenceCLM Φ).continuous.comp (((ℝ ∙ e)ᗮ.subtypeL.continuous.comp continuous_fst).add
      (continuous_snd.smul continuous_const))
  have hgC (y : (ℝ ∙ e)ᗮ) (t : ℝ) : ‖g y t‖ ≤ C := hC _
  have hint {u : (ℝ ∙ e)ᗮ → ℝ} (hu : Integrable u) :
      Integrable fun y ↦ ∫ t in -u y..u y, g y t :=
    integrable_intervalIntegral_neg hg hgC hu
  have hlip (y : (ℝ ∙ e)ᗮ) (a b : ℝ) :
      ∫ t in -a..a, g y t ≤ (∫ t in -b..b, g y t) + 2 * C * |b - a| :=
    intervalIntegral_neg_le_add (hg.comp (Continuous.prodMk_right y)) (hgC y) a b
  -- Mollify `v` along a sequence of bumps with radii tending to zero.
  let ρ : ℕ → ContDiffBump (0 : (ℝ ∙ e)ᗮ) := fun n ↦
    ⟨1 / ((n : ℝ) + 1), 2 / ((n : ℝ) + 1), by positivity, by
      rw [div_lt_div_iff_of_pos_right (by positivity)]; norm_num⟩
  have hρ : Tendsto (fun n ↦ (ρ n).rOut) atTop (𝓝 0) := by
    simpa [ρ, div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
  have h1D : Integrable (D.indicator (1 : (ℝ ∙ e)ᗮ → ℝ)) :=
    (integrableOn_const hDfin).integrable_indicator hD
  have hδ₁ := tendsto_integral_abs_normed_convolution_sub hρ h1D
  have hδ₂ := tendsto_integral_abs_normed_convolution_sub hρ hv
  have hbound (n : ℕ) : ∫ y, ∫ t in -v y..v y, g y t ≤
      2 * M + 2 * (∫ y, |((ρ n).normed volume ⋆[lsmul ℝ ℝ, volume] D.indicator 1) y -
        D.indicator 1 y|) +
        2 * K * (∫ y, |((ρ n).normed volume ⋆[lsmul ℝ ℝ, volume] v) y - v y|) +
        2 * C * ∫ y, |((ρ n).normed volume ⋆[lsmul ℝ ℝ, volume] v) y - v y| := by
    have := integral_intervalIntegral_neg_convolution_le he hD hDfin hv hvD hM Φ hΦ hK (ρ n)
    set c := (ρ n).normed volume ⋆[lsmul ℝ ℝ, volume] v
    have hcI : Integrable c := (ρ n).integrable_normed.integrable_convolution (lsmul ℝ ℝ) hv
    have hcvI : Integrable fun y ↦ 2 * C * |c y - v y| := ((hcI.sub hv).abs).const_mul _
    have hmono : ∫ y, ∫ t in -v y..v y, g y t ≤
        (∫ y, ∫ t in -c y..c y, g y t) + 2 * C * ∫ y, |c y - v y| := by
      rw [← integral_const_mul, ← integral_add (hint hcI) hcvI]
      exact integral_mono (hint hv) ((hint hcI).add hcvI) fun y ↦ hlip y (v y) (c y)
    simp only [g] at hmono ⊢
    linarith
  simp only [g] at hbound
  refine ge_of_tendsto' (x := atTop) ?_ hbound
  have hlim := ((((hδ₁.const_mul 2).const_add (2 * M)).add (hδ₂.const_mul (2 * (K : ℝ)))).add
    (hδ₂.const_mul (2 * C)))
  simpa using hlim

/-- The pairing of `div Φ` with a Steiner symmetral, written in orthogonal line coordinates: on
almost every line the symmetral is the centred interval of half-length `|s_y| / 2`. -/
private theorem integral_divergenceCLM_mul_indicator_steinerSymmetrization (e : E)
    (he : ‖e‖ = 1) {s : Set E} (hs : NullMeasurableSet s volume) (hfin : volume s ≠ ⊤)
    (Φ : 𝓓((⊤ : Opens E), E)) :
    ∫ x, divergenceCLM Φ x * (steinerSymmetrization e he s).indicator 1 x =
      ∫ y : (ℝ ∙ e)ᗮ, ∫ t in -(volume.real {t : ℝ | (y : E) + t • e ∈ s} / 2)..
        volume.real {t : ℝ | (y : E) + t • e ∈ s} / 2, divergenceCLM Φ ((y : E) + t • e) := by
  set F := steinerSymmetrization e he s
  have hL := measurePreserving_orthogonalLineEquiv e he
  have hLe := (orthogonalLineEquiv e he).toHomeomorph.measurableEmbedding
  have hF : NullMeasurableSet F volume := nullMeasurableSet_steinerSymmetrization e he hs
  have hvolF : volume F ≠ ⊤ := by rw [volume_steinerSymmetrization e he hs]; exact hfin
  obtain ⟨C, hC⟩ := (divergenceCLM Φ).continuous.bounded_above_of_compact_support
    (divergenceCLM Φ).hasCompactSupport
  have hint : Integrable fun x ↦ divergenceCLM Φ x * F.indicator 1 x :=
    ((integrableOn_const hvolF).integrable_indicator₀ hF (f := fun _ ↦ (1 : ℝ))).bdd_mul
      (divergenceCLM Φ).continuous.aestronglyMeasurable (.of_forall hC)
  have hint' : Integrable (fun p ↦ divergenceCLM Φ (orthogonalLineEquiv e he p) *
      F.indicator 1 (orthogonalLineEquiv e he p)) (volume.prod volume) :=
    hL.integrable_comp_of_integrable hint
  rw [← hL.integral_comp hLe, integral_prod _ hint']
  refine integral_congr_ae ?_
  filter_upwards [ae_volume_lineSection_lt_top e he hs hfin] with y hy
  set r := volume.real {t : ℝ | (y : E) + t • e ∈ s} / 2
  have hr : 0 ≤ r := by positivity
  have hsec : {t : ℝ | (y : E) + t • e ∈ F} = Ioo (-r) r := by
    rw [lineSection_steinerSymmetrization, ← ENNReal.ofReal_toReal hy.ne,
      ← ENNReal.ofReal_toReal (a := 2) (by simp), ← ENNReal.ofReal_div_of_pos (by simp),
      Metric.eball_ofReal, Real.ball_eq_Ioo, zero_sub, zero_add]
    rfl
  have hind (t : ℝ) : divergenceCLM Φ (orthogonalLineEquiv e he (y, t)) *
      F.indicator 1 (orthogonalLineEquiv e he (y, t)) =
      (Ioo (-r) r).indicator (fun t ↦ divergenceCLM Φ ((y : E) + t • e)) t := by
    rw [orthogonalLineEquiv_apply, ← hsec]
    by_cases ht : (y : E) + t • e ∈ F <;> simp [ht]
  simp_rw [hind]
  rw [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith)]

/-- The real form of a bound `2 ∫_D √(1 - ‖φ‖²) + ∫ div φ · 2 v ≤ S` with `S` finite. -/
private theorem setIntegral_add_integral_le_toReal_div_two {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
    {D : Set H} {v : H → ℝ} {S : ℝ≥0∞} (hS : S ≠ ⊤) {φ : 𝓓((⊤ : Opens H), H)}
    (h : 2 * (∫⁻ y in D, ENNReal.ofReal √(1 - ‖φ y‖ ^ 2)) +
      ENNReal.ofReal (∫ y, divergenceCLM φ y * (2 * v y)) ≤ S) :
    (∫ y in D, √(1 - ‖φ y‖ ^ 2)) + ∫ y, divergenceCLM φ y * v y ≤ S.toReal / 2 := by
  have hA : ∫⁻ y in D, ENNReal.ofReal √(1 - ‖φ y‖ ^ 2) ≠ ⊤ :=
    ne_top_of_le_ne_top hS ((le_mul_of_one_le_left' (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans
      le_self_add |>.trans h)
  have hreal := ENNReal.toReal_mono hS h
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) hA) ENNReal.ofReal_ne_top,
    ENNReal.toReal_mul, ENNReal.toReal_ofNat,
    ← integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ Real.sqrt_nonneg _)
      (by fun_prop)] at hreal
  have hx := le_max_left (∫ y, divergenceCLM φ y * (2 * v y)) 0
  rw [← ENNReal.toReal_ofReal'] at hx
  have h2v : ∫ y, divergenceCLM φ y * (2 * v y) = 2 * ∫ y, divergenceCLM φ y * v y := by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun y ↦ by ring)
  linarith

/-- **A measurable half-length profile.** If the slicing supremum `S` is finite, the half-lengths
`|s_y| / 2` of the line sections agree a.e. with an integrable function `v` vanishing off a
measurable set `D` of finite volume, such that `∫_D √(1 - ‖φ‖²) + ∫ div φ · v ≤ S / 2` for every
test vector field `φ` on `(ℝ ∙ e)ᗮ` with `‖φ‖ ≤ 1`. -/
private theorem exists_profile_of_iSup_ne_top (e : E) (he : ‖e‖ = 1) {s : Set E}
    (hs : NullMeasurableSet s volume) (hfin : volume s ≠ ⊤) {S : ℝ≥0∞} (hS : S ≠ ⊤)
    (hJ : ∀ φ : 𝓓((⊤ : Opens (ℝ ∙ e)ᗮ), (ℝ ∙ e)ᗮ), (∀ y, ‖φ y‖ ≤ 1) →
      2 * (∫⁻ y in {y : (ℝ ∙ e)ᗮ | 0 < volume {t : ℝ | (y : E) + t • e ∈ s}},
        ENNReal.ofReal √(1 - ‖φ y‖ ^ 2)) +
      ENNReal.ofReal (∫ y : (ℝ ∙ e)ᗮ, divergenceCLM φ y *
        volume.real {t : ℝ | (y : E) + t • e ∈ s}) ≤ S) :
    ∃ D : Set (ℝ ∙ e)ᗮ, ∃ v : (ℝ ∙ e)ᗮ → ℝ, MeasurableSet D ∧ volume D ≠ ⊤ ∧ Integrable v ∧
      (∀ y ∉ D, v y = 0) ∧
      (∀ φ : 𝓓((⊤ : Opens (ℝ ∙ e)ᗮ), (ℝ ∙ e)ᗮ), (∀ y, ‖φ y‖ ≤ 1) →
        (∫ y in D, √(1 - ‖φ y‖ ^ 2)) + ∫ y, divergenceCLM φ y * v y ≤ S.toReal / 2) ∧
      ∀ᵐ y : (ℝ ∙ e)ᗮ ∂volume, volume.real {t : ℝ | (y : E) + t • e ∈ s} / 2 = v y := by
  -- A measurable version `L'` of the section lengths, its support `D'` and half-length `v`.
  set L : (ℝ ∙ e)ᗮ → ℝ≥0∞ := fun y ↦ volume {t : ℝ | (y : E) + t • e ∈ s}
  have hLm : AEMeasurable L := aemeasurable_volume_lineSection e he hs
  set L' := hLm.mk L
  have hLL' : L =ᵐ[volume] L' := hLm.ae_eq_mk
  set D' := {y : (ℝ ∙ e)ᗮ | 0 < L' y}
  have hD' : MeasurableSet D' := measurableSet_lt measurable_const hLm.measurable_mk
  have hDD' : {y : (ℝ ∙ e)ᗮ | 0 < L y} =ᵐ[volume] D' := by
    filter_upwards [hLL'] with y hy
    rw [hy]
    exact Iff.rfl
  set v : (ℝ ∙ e)ᗮ → ℝ := fun y ↦ (L' y).toReal / 2
  have hv : Integrable v := by
    refine (integrable_toReal_of_lintegral_ne_top hLm.measurable_mk.aemeasurable ?_).div_const 2
    rw [← lintegral_congr_ae hLL', ← volume_eq_lintegral_volume_lineSection e he hs]
    exact hfin
  have hvD (y : (ℝ ∙ e)ᗮ) (hy : y ∉ D') : v y = 0 := by
    simp only [D', mem_ofPred_eq, not_lt, nonpos_iff_eq_zero] at hy
    simp [v, hy]
  -- The supremum bounds the real-valued pairings.
  have hJ' (φ : 𝓓(⊤, (ℝ ∙ e)ᗮ)) (hφ : ∀ y, ‖φ y‖ ≤ 1) :
      2 * (∫⁻ y in D', ENNReal.ofReal √(1 - ‖φ y‖ ^ 2)) +
        ENNReal.ofReal (∫ y, divergenceCLM φ y * (2 * v y)) ≤ S := by
    refine le_trans (le_of_eq ?_) (hJ φ hφ)
    have h2 : ∫ y, divergenceCLM φ y * (2 * v y) =
        ∫ y : (ℝ ∙ e)ᗮ, divergenceCLM φ y * volume.real {t : ℝ | (y : E) + t • e ∈ s} := by
      refine integral_congr_ae ?_
      filter_upwards [hLL'] with y hy
      rw [measureReal_def, show volume {t : ℝ | (y : E) + t • e ∈ s} = L y from rfl, hy]
      ring
    rw [setLIntegral_congr hDD'.symm, h2]
  have hDfin : volume D' ≠ ⊤ := by
    intro h
    have h0 := hJ' 0 (by simp)
    exact hS (by simpa [h] using h0)
  have hM (φ : 𝓓((⊤ : Opens (ℝ ∙ e)ᗮ), (ℝ ∙ e)ᗮ)) (hφ : ∀ y, ‖φ y‖ ≤ 1) :
      (∫ y in D', √(1 - ‖φ y‖ ^ 2)) + ∫ y, divergenceCLM φ y * v y ≤ S.toReal / 2 :=
    setIntegral_add_integral_le_toReal_div_two hS (hJ' φ hφ)
  refine ⟨D', v, hD', hDfin, hv, hvD, hM, ?_⟩
  filter_upwards [hLL'] with y hy
  rw [measureReal_def, show volume {t : ℝ | (y : E) + t • e ∈ s} = L y from rfl, hy]

/-- **Steiner symmetrization and the slicing supremum.** For a null-measurable set `s` of finite
volume and a unit vector `e`, the perimeter of the Steiner symmetral `S_e s` is at most the
supremum over test vector fields `φ` on `(ℝ ∙ e)ᗮ` with `‖φ‖ ≤ 1` of
`2 ∫_D √(1 - ‖φ‖²) + ∫ div φ · L`, where `L` gives the lengths of the line sections of `s` along `e`
and `D = {L > 0}`. Together with
`TauCeti.iSup_two_mul_setLIntegral_add_ofReal_integral_le_perimeter`, which bounds the same
supremum by `P(s)`, this is the slice-by-slice comparison behind Steiner's inequality
`P(S_e s) ≤ P(s)`; it is what lets equality of perimeters constrain the sections of `s`
(`TauCeti.ae_lineSection_ordConnected_of_perimeter_le_perimeter_steinerSymmetrization`). -/
theorem perimeter_steinerSymmetrization_le_iSup (e : E) (he : ‖e‖ = 1) {s : Set E}
    (hs : NullMeasurableSet s volume) (hfin : volume s ≠ ⊤) :
    perimeter volume ⊤ (steinerSymmetrization e he s) ≤
      ⨆ (φ : 𝓓(⊤, (ℝ ∙ e)ᗮ)) (_ : ∀ y, ‖φ y‖ ≤ 1),
        2 * (∫⁻ y in {y : (ℝ ∙ e)ᗮ | 0 < volume {t : ℝ | (y : E) + t • e ∈ s}},
          ENNReal.ofReal √(1 - ‖φ y‖ ^ 2)) +
        ENNReal.ofReal (∫ y : (ℝ ∙ e)ᗮ, divergenceCLM φ y *
          volume.real {t : ℝ | (y : E) + t • e ∈ s}) := by
  set S := ⨆ (φ : 𝓓(⊤, (ℝ ∙ e)ᗮ)) (_ : ∀ y, ‖φ y‖ ≤ 1),
    2 * (∫⁻ y in {y : (ℝ ∙ e)ᗮ | 0 < volume {t : ℝ | (y : E) + t • e ∈ s}},
      ENNReal.ofReal √(1 - ‖φ y‖ ^ 2)) +
    ENNReal.ofReal (∫ y : (ℝ ∙ e)ᗮ, divergenceCLM φ y * volume.real {t : ℝ | (y : E) + t • e ∈ s})
  rcases eq_or_ne S ⊤ with hS | hS
  · rw [hS]
    exact le_top
  obtain ⟨D', v, hD', hDfin, hv, hvD, hM, hvL⟩ := exists_profile_of_iSup_ne_top e he hs hfin hS
    fun φ hφ ↦ le_iSup₂ (f := fun (φ : 𝓓(⊤, (ℝ ∙ e)ᗮ)) (_ : ∀ y, ‖φ y‖ ≤ 1) ↦
      2 * (∫⁻ y in {y : (ℝ ∙ e)ᗮ | 0 < volume {t : ℝ | (y : E) + t • e ∈ s}},
        ENNReal.ofReal √(1 - ‖φ y‖ ^ 2)) + ENNReal.ofReal (∫ y : (ℝ ∙ e)ᗮ, divergenceCLM φ y *
          volume.real {t : ℝ | (y : E) + t • e ∈ s})) φ hφ
  -- Test the perimeter of the symmetral against an admissible field `Φ` on `E`.
  rw [perimeter_def, totalVariationOn_le_iff]
  intro Φ hΦ
  have heq : ∫ y : (ℝ ∙ e)ᗮ, ∫ t in -(volume.real {t : ℝ | (y : E) + t • e ∈ s} / 2)..
      volume.real {t : ℝ | (y : E) + t • e ∈ s} / 2, divergenceCLM Φ ((y : E) + t • e) =
      ∫ y : (ℝ ∙ e)ᗮ, ∫ t in -v y..v y, divergenceCLM Φ ((y : E) + t • e) := by
    refine integral_congr_ae ?_
    filter_upwards [hvL] with y hy
    rw [hy]
  refine ENNReal.ofReal_le_of_le_toReal ?_
  rw [integral_divergenceCLM_mul_indicator_steinerSymmetrization e he hs hfin Φ, heq]
  linarith [integral_intervalIntegral_neg_le he hD' hDfin hv hvD hM Φ hΦ]

/-- **Equality in Steiner's inequality forces interval sections.** If a null-measurable set `s` of
finite volume and finite perimeter has perimeter at most that of its Steiner symmetral `S_e s`,
that is, if `P(S_e s) = P(s)` (Steiner's inequality `TauCeti.perimeter_steinerSymmetrization_le`
gives the other inequality), then almost every line section `{t | y + t • e ∈ s}` agrees almost
everywhere with an interval. -/
theorem ae_lineSection_ordConnected_of_perimeter_le_perimeter_steinerSymmetrization (e : E)
    (he : ‖e‖ = 1) {s : Set E} (hs : NullMeasurableSet s volume) (hfin : volume s ≠ ⊤)
    (hP : perimeter volume ⊤ s ≠ ⊤)
    (h : perimeter volume ⊤ s ≤ perimeter volume ⊤ (steinerSymmetrization e he s)) :
    ∀ᵐ y : (ℝ ∙ e)ᗮ ∂volume,
      ∃ I : Set ℝ, I.OrdConnected ∧ {t : ℝ | (y : E) + t • e ∈ s} =ᵐ[volume] I :=
  ae_lineSection_ordConnected_of_perimeter_le_iSup hs hfin hP e he
    (h.trans (perimeter_steinerSymmetrization_le_iSup e he hs hfin))

end Symmetral

end TauCeti
