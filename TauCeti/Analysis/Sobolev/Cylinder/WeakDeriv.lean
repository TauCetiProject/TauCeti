/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Cylinder.Periodization
public import TauCeti.Analysis.Sobolev.Cylinder.W1p
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import TauCeti.Analysis.Calculus.FDeriv.Periodization
import TauCeti.Analysis.Calculus.FDeriv.TranslateLimit
import TauCeti.Analysis.Normed.Operator.Compact.Estimate
import TauCeti.Analysis.Sobolev.Cylinder.Regularity
import TauCeti.Topology.ContinuousMap.Bounded.ToContinuousMap

/-!
# Weak derivatives of the elements of `W^{1,p}` of the cylinder

The Sobolev space `W^{1,p}(ℝ × S¹, V)` of the cylinder (`TauCeti.CylinderSobolev.W1p`) is the
closure of the jets `(ξ, ∂s ξ, ∂t ξ)` of test sections in `Lᵖ(ℝ × [0, 1], V × V × V)`. An element
is therefore an `Lᵖ` jet `(ξ, ξ_s, ξ_t)` on the strip, and for `2 < p < ∞` its value has a
continuous representative of period one in `t`, its image under the Sobolev embedding
(`TauCeti.CylinderSobolev.continuousValue`). This file shows that the two other components of the
jet are the weak derivatives of that representative on the whole plane, in the sense of
`TauCeti.HasWeakFDerivOn`, the notion used by interior elliptic regularity.

* **The weak derivative identity on the strip.** For a scalar test section `ψ` and a test section
  `ξ`, the integrals over the strip of `ψ ∂ₑξ + (∂ₑψ) ξ` in the two coordinate directions `e`
  vanish (`TauCeti.StripSobolev.integral_smul_fderiv_add_fderiv_smul_eq_zero`): in the direction
  `s` because `ξ` vanishes for `|s|` large, in the direction `t` by periodicity. Since `ψ` lies in
  every `Lᵖ`, the identity `∫ ψ ξ_e + ∫ (∂ₑψ) ξ = 0` passes from the jets of test sections to
  their closure `W^{1,p}` (`TauCeti.StripSobolev.integral_smul_add_eq_zero_of_mem_jetClosure`,
  `TauCeti.CylinderSobolev.integral_smul_add_eq_zero_of_mem_W1p`). For a complex vector space
  `V` it holds for complex test sections `ψ` as well, such as `φ(s) e^{-2πint}`, by splitting `ψ`
  into its real and imaginary parts
  (`TauCeti.CylinderSobolev.integral_complex_smul_add_eq_zero_of_mem_W1p`).
* **Weak derivatives on the plane.** Let `2 < p < ∞`, let `x = (ξ, ξ_s, ξ_t) ∈ W^{1,p}`, and let
  `g_s` and `g_t` be strongly measurable functions of period one in `t` agreeing with `ξ_s` and
  `ξ_t` on the strip, as given by
  `TauCeti.CylinderSobolev.exists_stronglyMeasurable_periodic_ae_eq`.
  The integral over the plane of a compactly supported function times a function of period one in
  `t` unfolds onto the strip, where it becomes an integral against the periodization of the
  compactly supported function, a scalar test section. Hence `g_s` and `g_t` are the weak partial
  derivatives of the continuous representative of `ξ` on `ℝ × ℝ`
  (`TauCeti.CylinderSobolev.hasWeakLineDerivOn_continuousValue_fst`,
  `TauCeti.CylinderSobolev.hasWeakLineDerivOn_continuousValue_snd`), and
  `z ↦ ds ⊗ g_s z + dt ⊗ g_t z` is its weak derivative
  (`TauCeti.CylinderSobolev.hasWeakFDerivOn_continuousValue`). In particular the continuous
  representative has a weak derivative on the plane which is locally `Lᵖ` and of period one in `t`
  (`TauCeti.CylinderSobolev.exists_hasWeakFDerivOn_continuousValue`).
* **The continuous representative determines the jet.** The components `ξ_s` and `ξ_t` being the
  weak derivatives of the continuous representative, the Sobolev embedding is injective
  (`TauCeti.CylinderSobolev.continuousValue_injective`), and when the representative is of class
  `C¹` the element is its classical jet (`TauCeti.CylinderSobolev.ae_eq_jet_continuousValue`), so
  the derivatives of a `C¹` map change by elements of `Lᵖ` when `ξ` is added to it
  (`TauCeti.CylinderSobolev.memLp_fderiv_add_continuousValue_sub`).
  So `ξ ↦ w + ξ` is an injection of `W^{1,p}` in the space of continuous maps
  (`TauCeti.CylinderSobolev.add_toContinuousMap_continuousValue_injective`), which is continuous for
  the compact-open topology
  (`TauCeti.CylinderSobolev.continuous_add_toContinuousMap_continuousValue`).
  By injectivity, an operator on `W^{1,p}` with closed range and a finite-dimensional kernel
  controls the norm together with the supremum of the continuous representative
  (`CylinderSobolev.exists_forall_norm_le_mul_norm_add_norm_continuousValue_of_isClosed_range`).
* **Limits of bounded families.** A `C²` map to which the `C¹` representatives of a bounded family
  in `W^{1,p}` converge pointwise, with their derivatives, represents an element of `W^{1,p}` with
  the same bound (`TauCeti.CylinderSobolev.exists_norm_le_continuousValue_eq_of_tendsto`). This
  identifies the locally uniform `C¹` limits of translates of maps `W_{a_i} + ξ_i`, for `W_R` of
  class `C²` jointly with `R` and a bounded family `ξ_i` in `W^{1,p}`, as translates of
  `W_c + η` with `η` in the same ball, where `a_i → c`
  (`TauCeti.CylinderSobolev.exists_norm_le_eq_add_continuousValue_of_tendstoLocallyUniformly`).

The nonlinear Floer section of a map of the cylinder is formed on increments in `W^{1,p}`, `p > 2`;
this file is the passage from such increments to the weak solutions of Cauchy–Riemann equations on
open subsets of the plane, to which interior elliptic bootstrapping applies.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Appendix B.1,
  on weak derivatives and Sobolev spaces on surfaces.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace TauCeti.CylinderSobolev

open StripSobolev (jet jet_apply stripMeasure integral_smul_fderiv_add_fderiv_smul_eq_zero
  integral_smul_add_eq_zero_of_mem_jetClosure)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The weak derivative identity on the strip.** For `x = (ξ, ξ_s, ξ_t)` in `W1p V p`, a scalar
test section `ψ` and a coordinate direction `e`, with `P` the component of the jet recording the
derivative in the direction `e`, `∫ ψ P(x) + ∫ (∂ₑψ) ξ = 0` over the strip: on test sections this
is integration by parts, the boundary terms in `t` cancelling by periodicity. -/
theorem integral_smul_add_eq_zero_of_mem_W1p [CompleteSpace V] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {x : Lp (V × V × V) p stripMeasure} (hx : x ∈ W1p V p) {ψ : ℝ × ℝ → ℝ}
    (hψ : ψ ∈ testSection ℝ) {e : ℝ × ℝ} (he : e = (1, 0) ∨ e = (0, 1))
    {P : V × V × V →L[ℝ] V} (hP : ∀ (ξ : ℝ × ℝ → V) z, P (jet ξ z) = fderiv ℝ ξ z e) :
    ∫ z, ψ z • P (x z) ∂stripMeasure + ∫ z, fderiv ℝ ψ z e • (x z).1 ∂stripMeasure = 0 := by
  obtain ⟨hψ2, hψper, -⟩ := mem_testSection_iff.1 hψ
  refine integral_smul_add_eq_zero_of_mem_jetClosure
    (by simpa only [jet_apply] using (memLp_jet hψ _).fst)
    ((memLp_jet hψ _).fderiv_apply_of_jet e) hP (fun ξ hξ ↦ ?_) hx
  obtain ⟨hξ2, hξper, R, hR⟩ := mem_testSection_iff.1 hξ
  exact integral_smul_fderiv_add_fderiv_smul_eq_zero (hψ2.of_le one_le_two) (hξ2.of_le one_le_two)
    hR (fun s ↦ by simpa using congrArg₂ (· • ·) (hψper s 0) (hξper s 0)) he

/-- **The weak derivative identity on the strip, for complex test sections.** For a complex normed
space `V`, `x = (ξ, ξ_s, ξ_t)` in `W1p V p`, a test section `ψ` with values in `ℂ` and a coordinate
direction `e`, with `P` the component of the jet recording the derivative in the direction `e`,
`∫ ψ P(x) + ∫ (∂ₑψ) ξ = 0` over the strip. It is the identity
`TauCeti.CylinderSobolev.integral_smul_add_eq_zero_of_mem_W1p` for the real and imaginary parts
of `ψ`. -/
theorem integral_complex_smul_add_eq_zero_of_mem_W1p {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [CompleteSpace V] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {x : Lp (V × V × V) p stripMeasure} (hx : x ∈ W1p V p) {ψ : ℝ × ℝ → ℂ}
    (hψ : ψ ∈ testSection ℂ) {e : ℝ × ℝ} (he : e = (1, 0) ∨ e = (0, 1))
    {P : V × V × V →L[ℝ] V} (hP : ∀ (ξ : ℝ × ℝ → V) z, P (jet ξ z) = fderiv ℝ ξ z e) :
    ∫ z, ψ z • P (x z) ∂stripMeasure + ∫ z, fderiv ℝ ψ z e • (x z).1 ∂stripMeasure = 0 := by
  obtain ⟨hψ2, hψper, R, hR⟩ := mem_testSection_iff.1 hψ
  have hψd : Differentiable ℝ ψ := hψ2.differentiable (by simp)
  -- The real and imaginary parts of `ψ` are real test sections.
  have hpart (L : ℂ →L[ℝ] ℝ) : (fun z ↦ L (ψ z)) ∈ testSection ℝ :=
    mem_testSection_iff.2 ⟨L.contDiff.comp hψ2, fun s t ↦ by simp [hψper],
      R, fun s t hs ↦ by simp [hR s t hs]⟩
  have hderiv (L : ℂ →L[ℝ] ℝ) (z : ℝ × ℝ) :
      fderiv ℝ (fun z ↦ L (ψ z)) z e = L (fderiv ℝ ψ z e) := by
    have h : HasFDerivAt (fun z ↦ L (ψ z)) (L.comp (fderiv ℝ ψ z)) z :=
      L.hasFDerivAt.comp z (hψd z).hasFDerivAt
    rw [h.fderiv, ContinuousLinearMap.comp_apply]
  have h₁ := integral_smul_add_eq_zero_of_mem_W1p hx (hpart Complex.reCLM) he hP
  have h₂ := integral_smul_add_eq_zero_of_mem_W1p hx (hpart Complex.imCLM) he hP
  simp only [hderiv] at h₁ h₂
  simp only [Complex.reCLM_apply, Complex.imCLM_apply] at h₁ h₂
  -- Split `ψ` into its real and imaginary parts, all four products being integrable by Hölder.
  have hsplit (c : ℂ) (w : V) : c • w = c.re • w + Complex.I • (c.im • w) := by
    conv_lhs => rw [← Complex.re_add_im c]
    rw [add_smul, mul_comm, mul_smul, Complex.coe_smul, Complex.coe_smul]
  set q := p.conjExponent
  have hψq : MemLp ψ q stripMeasure := by simpa only [jet_apply] using (memLp_jet hψ q).fst
  have hψeq : MemLp (fun z ↦ fderiv ℝ ψ z e) q stripMeasure :=
    (memLp_jet hψ q).fderiv_apply_of_jet e
  have hPx : MemLp (fun z ↦ P (x z)) p stripMeasure :=
    (Lp.memLp x).continuousLinearMap_comp P
  have hx₁ : MemLp (fun z ↦ (x z).1) p stripMeasure :=
    (Lp.memLp x).continuousLinearMap_comp (ContinuousLinearMap.fst ℝ V (V × V))
  have hint {f : ℝ × ℝ → ℂ} {g : ℝ × ℝ → V} (hf : MemLp f q stripMeasure)
      (hg : MemLp g p stripMeasure) (L : ℂ →L[ℝ] ℝ) :
      Integrable (fun z ↦ L (f z) • g z) stripMeasure :=
    memLp_one_iff_integrable.1 ((hf.continuousLinearMap_comp L).smul (r := 1) hg)
  have hI {f : ℝ × ℝ → ℂ} {g : ℝ × ℝ → V} (hf : MemLp f q stripMeasure)
      (hg : MemLp g p stripMeasure) :
      ∫ z, f z • g z ∂stripMeasure =
        ∫ z, (f z).re • g z ∂stripMeasure + Complex.I • ∫ z, (f z).im • g z ∂stripMeasure := by
    have hre : Integrable (fun z ↦ (f z).re • g z) stripMeasure := hint hf hg Complex.reCLM
    have him : Integrable (fun z ↦ Complex.I • ((f z).im • g z)) stripMeasure :=
      (hint hf hg Complex.imCLM).smul Complex.I
    simp_rw [hsplit (f _)]
    rw [integral_add hre him, integral_smul]
  rw [hI hψq hPx, hI hψeq hx₁, add_add_add_comm, ← smul_add, h₁, h₂, smul_zero, add_zero]

/-! ### Weak derivatives on the plane -/

section Plane

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- On the plane, the derivative component `P x` of `x ∈ W^{1,p}`, extended with period one in
`t`, is the weak derivative in the coordinate direction `e` of the continuous representative. -/
private lemma hasWeakLineDerivOn_continuousValue [CompleteSpace V] (hp : 2 < p) (hpt : p ≠ ∞)
    (x : W1p V p) {e : ℝ × ℝ} (he : e = (1, 0) ∨ e = (0, 1)) {P : V × V × V →L[ℝ] V}
    (hP : ∀ (ξ : ℝ × ℝ → V) z, P (jet ξ z) = fderiv ℝ ξ z e) {g : ℝ × ℝ → V}
    (hg : StronglyMeasurable g) (hgper : ∀ s t, g (s, t + 1) = g (s, t))
    (hgx : g =ᵐ[stripMeasure] fun z ↦ P ((x : Lp (V × V × V) p stripMeasure) z)) :
    HasWeakLineDerivOn volume ⊤ (continuousValue p x) g e := by
  have hp1 : 1 ≤ p := Fact.out
  lift p to ℝ≥0 using hpt
  have hgloc : MemLpLoc p univ g := memLpLoc_univ_of_periodic hg hgper (by exact_mod_cast hp1)
    ((P.comp_memLp' (Lp.memLp _)).ae_eq hgx.symm)
  have hgli : LocallyIntegrable g :=
    locallyIntegrableOn_univ.1 (hgloc.locallyIntegrableOn hp1 isOpen_univ.isLocallyClosed)
  have hu := (continuousValue p x).continuous
  refine hasWeakLineDerivOn_iff_testFunction.2 ⟨inferInstance,
    hu.locallyIntegrable.locallyIntegrableOn _, hgli.locallyIntegrableOn _, fun φ ↦ ?_⟩
  have hφ := φ.contDiff (n := ⊤)
  have hφc : HasCompactSupport (φ : ℝ × ℝ → ℝ) := φ.hasCompactSupport
  have hφ1 : ContDiff ℝ 1 (φ : ℝ × ℝ → ℝ) := hφ.of_le (by simp)
  have hφe : Continuous fun z ↦ fderiv ℝ (φ : ℝ × ℝ → ℝ) z e :=
    (hφ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hl : ∀ z, lineDeriv ℝ (φ : ℝ × ℝ → ℝ) z e = fderiv ℝ φ z e := fun z ↦
    ((hφ1.differentiable one_ne_zero) z).lineDeriv_eq_fderiv
  -- The periodization `ψ` of `φ` is a scalar test section of the cylinder.
  set ψ : ℝ × ℝ → ℝ := fun z ↦ ∑' n : ℤ, (φ : ℝ × ℝ → ℝ) (z.1, z.2 + n)
  have hψ : ψ ∈ testSection ℝ := tsum_add_intCast_mem_testSection (hφ.of_le (by simp)) hφc
  have hψe (z : ℝ × ℝ) :
      ∑' n : ℤ, fderiv ℝ (φ : ℝ × ℝ → ℝ) (z.1, z.2 + n) e = fderiv ℝ ψ z e :=
    (fderiv_tsum_add_intCast_apply (hφ1.differentiable one_ne_zero) hφc z e).symm
  -- On the strip, the continuous representative is the value of `x`.
  have hval : (continuousValue p x : ℝ × ℝ → V) =ᵐ[stripMeasure]
      fun z ↦ ((x : Lp (V × V × V) p stripMeasure) z).1 :=
    (valueL_ae_eq_continuousValue hp ENNReal.coe_ne_top x).symm.trans (coeFn_valueL x)
  simp_rw [hl]
  rw [integral_smul_eq_integral_tsum_smul hφe (hφc.fderiv_apply (𝕜 := ℝ) e)
      hu.locallyIntegrable (continuousValue_add_one hp ENNReal.coe_ne_top x),
    integral_smul_eq_integral_tsum_smul φ.continuous hφc hgli hgper]
  simp_rw [hψe]
  have e₁ : ∫ z, fderiv ℝ ψ z e • continuousValue p x z ∂stripMeasure =
      ∫ z, fderiv ℝ ψ z e • ((x : Lp (V × V × V) p stripMeasure) z).1 ∂stripMeasure :=
    integral_congr_ae (hval.mono fun z hz ↦ by simp only [hz])
  have e₂ : ∫ z, (∑' n : ℤ, (φ : ℝ × ℝ → ℝ) (z.1, z.2 + n)) • g z ∂stripMeasure =
      ∫ z, ψ z • P ((x : Lp (V × V × V) p stripMeasure) z) ∂stripMeasure :=
    integral_congr_ae (hgx.mono fun z hz ↦ by simp only [hz, ψ])
  rw [e₁, e₂]
  exact eq_neg_of_add_eq_zero_left
    ((add_comm _ _).trans (integral_smul_add_eq_zero_of_mem_W1p x.property hψ he hP))

variable [CompleteSpace V]

/-- **The weak `s`-derivative on the plane.** For `2 < p < ∞` and `x = (ξ, ξ_s, ξ_t) ∈ W^{1,p}`, a
strongly measurable function `g` of period one in `t` agreeing with `ξ_s` on the strip is the weak
derivative in the direction `s` of the continuous representative of `ξ`, on the whole plane. -/
theorem hasWeakLineDerivOn_continuousValue_fst (hp : 2 < p) (hpt : p ≠ ∞) (x : W1p V p)
    {g : ℝ × ℝ → V} (hg : StronglyMeasurable g) (hgper : ∀ s t, g (s, t + 1) = g (s, t))
    (hgx : g =ᵐ[stripMeasure] fun z ↦ ((x : Lp (V × V × V) p stripMeasure) z).2.1) :
    HasWeakLineDerivOn volume ⊤ (continuousValue p x) g (1, 0) :=
  hasWeakLineDerivOn_continuousValue hp hpt x (Or.inl rfl)
    (P := (ContinuousLinearMap.fst ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V)))
    (fun _ _ ↦ by simp [jet_apply]) hg hgper hgx

/-- **The weak `t`-derivative on the plane.** For `2 < p < ∞` and `x = (ξ, ξ_s, ξ_t) ∈ W^{1,p}`, a
strongly measurable function `g` of period one in `t` agreeing with `ξ_t` on the strip is the weak
derivative in the direction `t` of the continuous representative of `ξ`, on the whole plane. -/
theorem hasWeakLineDerivOn_continuousValue_snd (hp : 2 < p) (hpt : p ≠ ∞) (x : W1p V p)
    {g : ℝ × ℝ → V} (hg : StronglyMeasurable g) (hgper : ∀ s t, g (s, t + 1) = g (s, t))
    (hgx : g =ᵐ[stripMeasure] fun z ↦ ((x : Lp (V × V × V) p stripMeasure) z).2.2) :
    HasWeakLineDerivOn volume ⊤ (continuousValue p x) g (0, 1) :=
  hasWeakLineDerivOn_continuousValue hp hpt x (Or.inr rfl)
    (P := (ContinuousLinearMap.snd ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V)))
    (fun _ _ ↦ by simp [jet_apply]) hg hgper hgx

/-- **The weak derivative on the plane.** For `2 < p < ∞` and `x = (ξ, ξ_s, ξ_t) ∈ W^{1,p}`, let
`g_s` and `g_t` be strongly measurable functions of period one in `t` agreeing with `ξ_s` and
`ξ_t` on the strip. Then `z ↦ ds ⊗ g_s z + dt ⊗ g_t z` is the weak derivative of the continuous
representative of `ξ` on the whole plane. For a choice of `g_s` and `g_t` for which this weak
derivative is also locally `Lᵖ`, see
`TauCeti.CylinderSobolev.exists_hasWeakFDerivOn_continuousValue`. -/
theorem hasWeakFDerivOn_continuousValue (hp : 2 < p) (hpt : p ≠ ∞) (x : W1p V p)
    {gs gt : ℝ × ℝ → V} (hgs : StronglyMeasurable gs) (hgt : StronglyMeasurable gt)
    (hgsper : ∀ s t, gs (s, t + 1) = gs (s, t)) (hgtper : ∀ s t, gt (s, t + 1) = gt (s, t))
    (hgsx : gs =ᵐ[stripMeasure] fun z ↦ ((x : Lp (V × V × V) p stripMeasure) z).2.1)
    (hgtx : gt =ᵐ[stripMeasure] fun z ↦ ((x : Lp (V × V × V) p stripMeasure) z).2.2) :
    HasWeakFDerivOn volume ⊤ (continuousValue p x) (fun z ↦
      (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (gs z) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (gt z)) := by
  refine (Module.Basis.finTwoProd ℝ).hasWeakFDerivOn_of_forall
    ((continuousValue p x).continuous.locallyIntegrable.locallyIntegrableOn _) fun i ↦ ?_
  fin_cases i
  · simpa using hasWeakLineDerivOn_continuousValue_fst hp hpt x hgs hgsper hgsx
  · simpa using hasWeakLineDerivOn_continuousValue_snd hp hpt x hgt hgtper hgtx

/-- **`W^{1,p}` of the cylinder is weakly differentiable on the plane.** For `2 < p < ∞`, the
continuous representative of the value of `x = (ξ, ξ_s, ξ_t) ∈ W^{1,p}(ℝ × S¹, V)` has a weak
derivative `D` on the whole plane which is locally `Lᵖ`, of period one in `t`, and whose partial
derivatives `D z (1, 0)` and `D z (0, 1)` agree with `ξ_s` and `ξ_t` almost everywhere on the
strip. -/
theorem exists_hasWeakFDerivOn_continuousValue (hp : 2 < p) (hpt : p ≠ ∞) (x : W1p V p) :
    ∃ D : ℝ × ℝ → ℝ × ℝ →L[ℝ] V, HasWeakFDerivOn volume ⊤ (continuousValue p x) D ∧
      MemLpLoc p univ D ∧ (∀ s t, D (s, t + 1) = D (s, t)) ∧
      ∀ᵐ z ∂stripMeasure, D z (1, 0) = ((x : Lp (V × V × V) p stripMeasure) z).2.1 ∧
        D z (0, 1) = ((x : Lp (V × V × V) p stripMeasure) z).2.2 := by
  have hp1 : 1 ≤ p := Fact.out
  lift p to ℝ≥0 using hpt
  set y : Lp (V × V × V) p stripMeasure := x.val
  obtain ⟨gs, hgs, hgsper, hgsx⟩ := exists_stronglyMeasurable_periodic_ae_eq
    ((ContinuousLinearMap.fst ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V)) |>.compLp y)
  obtain ⟨gt, hgt, hgtper, hgtx⟩ := exists_stronglyMeasurable_periodic_ae_eq
    ((ContinuousLinearMap.snd ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V)) |>.compLp y)
  have hgsx' : gs =ᵐ[stripMeasure] fun z ↦ (y z).2.1 :=
    hgsx.trans (ContinuousLinearMap.coeFn_compLp _ y)
  have hgtx' : gt =ᵐ[stripMeasure] fun z ↦ (y z).2.2 :=
    hgtx.trans (ContinuousLinearMap.coeFn_compLp _ y)
  have hloc {g : ℝ × ℝ → V} (hg : StronglyMeasurable g) (hgper : ∀ s t, g (s, t + 1) = g (s, t))
      (f : Lp V p stripMeasure) (hgf : g =ᵐ[stripMeasure] f) : MemLpLoc p univ g :=
    memLpLoc_univ_of_periodic hg hgper (by exact_mod_cast hp1) ((Lp.memLp f).ae_eq hgf.symm)
  refine ⟨_, hasWeakFDerivOn_continuousValue hp ENNReal.coe_ne_top x hgs hgt hgsper hgtper hgsx'
    hgtx', ?_, fun s t ↦ by simp [hgsper, hgtper], ?_⟩
  · refine ((hloc hgs hgsper _ hgsx).clm_comp (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ℝ × ℝ) V
      (ContinuousLinearMap.fst ℝ ℝ ℝ))).add ((hloc hgt hgtper _ hgtx).clm_comp
      (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ℝ × ℝ) V (ContinuousLinearMap.snd ℝ ℝ ℝ))) |>.congr ?_
    intro z _
    ext <;> simp
  · filter_upwards [hgsx', hgtx'] with z hs ht
    simp [hs, ht]

/-- **An element with a `C¹` representative is its jet.** For `2 < p < ∞`, if the continuous
representative of `x ∈ W^{1,p}(ℝ × S¹, V)` is of class `C¹`, then `x` agrees almost everywhere on
the strip with the jet of the representative. -/
theorem ae_eq_jet_continuousValue (hp : 2 < p) (hpt : p ≠ ∞) (x : W1p V p)
    (hx : ContDiff ℝ 1 (continuousValue p x)) :
    (x : Lp (V × V × V) p stripMeasure) =ᵐ[stripMeasure] jet (continuousValue p x) := by
  obtain ⟨D, hD, -, -, hDx⟩ := exists_hasWeakFDerivOn_continuousValue hp hpt x
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hDeq : fderiv ℝ (continuousValue p x) =ᵐ[volume] D := by
    simpa using (hx.contDiffOn.hasWeakFDerivOn_fderiv (μ := volume) (Ω := ⊤)).ae_eq hD
  filter_upwards [fst_ae_eq_continuousValue hp hpt x, hDx, ae_restrict_of_ae hDeq] with z h₁ h₂ h₃
  rw [jet_apply, h₃, h₂.1, h₂.2, ← h₁]

/-- **Perturbing a `C¹` map by an element of `W^{1,p}` changes its derivatives by elements of
`Lᵖ`.** For `2 < p < ∞`, let `w` be a `C¹` map and `x ∈ W^{1,p}(ℝ × S¹, V)`. If `w + x` is of class
`C¹`, then in every direction `e` the difference `∂ₑ(w + x) - ∂ₑw` lies in `Lᵖ` on the strip. -/
theorem memLp_fderiv_add_continuousValue_sub (hp : 2 < p) (hpt : p ≠ ∞) {w : ℝ × ℝ → V}
    (hw : ContDiff ℝ 1 w) {x : W1p V p} (hx : ContDiff ℝ 1 fun z ↦ w z + continuousValue p x z)
    (e : ℝ × ℝ) :
    MemLp (fun z ↦ fderiv ℝ (fun z ↦ w z + continuousValue p x z) z e - fderiv ℝ w z e) p
      stripMeasure := by
  have hξ : ContDiff ℝ 1 (continuousValue p x) := by
    simpa only [add_sub_cancel_left] using hx.sub hw
  refine (((Lp.memLp (x : Lp (V × V × V) p stripMeasure)).ae_eq
    (ae_eq_jet_continuousValue hp hpt x hξ)).fderiv_apply_of_jet e).ae_eq (.of_forall fun z ↦ ?_)
  simp only
  rw [fderiv_fun_add (hw.differentiable one_ne_zero z) (hξ.differentiable one_ne_zero z),
    add_apply, add_sub_cancel_left]

/-- **The Sobolev embedding is injective.** For `2 < p < ∞`, an element of `W^{1,p}(ℝ × S¹, V)` is
determined by its continuous representative. -/
theorem continuousValue_injective (hp : 2 < p) (hpt : p ≠ ∞) :
    Function.Injective (continuousValue (V := V) p) :=
  (injective_iff_map_eq_zero _).2 fun x hx ↦ by
    have h := ae_eq_jet_continuousValue hp hpt x (by rw [hx]; exact contDiff_const)
    refine Subtype.ext (Lp.ext (h.trans ?_))
    filter_upwards [Lp.coeFn_zero (V × V × V) p stripMeasure] with z hz
    rw [Submodule.coe_zero, hz, hx, jet_apply]
    simp

/-- The map `ξ ↦ w + ξ` from `W^{1,p}(ℝ × S¹, V)` to the continuous maps, with the compact-open
topology, is continuous. -/
theorem continuous_add_toContinuousMap_continuousValue (w : C(ℝ × ℝ, V)) :
    Continuous fun x : W1p V p ↦ w + (continuousValue p x).toContinuousMap :=
  continuous_const.add (BoundedContinuousFunction.continuous_toContinuousMap.comp
    (continuousValue p).continuous)

/-- For `2 < p < ∞`, the map `ξ ↦ w + ξ` from `W^{1,p}(ℝ × S¹, V)` to the continuous maps is
injective. -/
theorem add_toContinuousMap_continuousValue_injective (hp : 2 < p) (hpt : p ≠ ∞)
    (w : C(ℝ × ℝ, V)) :
    Function.Injective fun x : W1p V p ↦ w + (continuousValue p x).toContinuousMap :=
  (add_right_injective w).comp
    (BoundedContinuousFunction.toContinuousMap_injective.comp (continuousValue_injective hp hpt))

/-- **Closed range and the supremum control the `W^{1,p}` norm.** For `2 < p < ∞`, a continuous
linear operator `T` on `W^{1,p}(ℝ × S¹, V)` with closed range and a finite-dimensional kernel
controls the norm together with the supremum of the continuous representative:
`‖x‖ ≤ c (‖T x‖ + sup ‖x‖)`. -/
theorem exists_forall_norm_le_mul_norm_add_norm_continuousValue_of_isClosed_range (hp : 2 < p)
    (hpt : p ≠ ∞) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {T : W1p V p →L[ℝ] F}
    (hT : IsClosed (T.range : Set F)) [FiniteDimensional ℝ T.ker] :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ x : W1p V p, ‖x‖ ≤ c * (‖T x‖ + ‖continuousValue p x‖) := by
  obtain ⟨C, P, hP, hC⟩ := ContinuousLinearMap.exists_compact_estimate_of_isClosed_range _ hT
  refine ContinuousLinearMap.exists_norm_le_mul_norm_add_norm_of_compact_estimate _ hP hC ?_
  rw [LinearMap.ker_eq_bot.2 (continuousValue_injective hp hpt)]
  exact disjoint_bot_right

/-- **Balls of `W^{1,p}` are closed under pointwise convergence of first jets.** For
`2 < p < ∞`, let `x_i ∈ W^{1,p}(ℝ × S¹, V)` have norm eventually at most `r` and `C¹` continuous
representatives, which converge pointwise, with their derivatives, to a `C²` map `f` and its
derivative. Then `f` is the continuous representative of an element of `W^{1,p}(ℝ × S¹, V)` of norm
at most `r`. -/
theorem exists_norm_le_continuousValue_eq_of_tendsto (hp : 2 < p) (hpt : p ≠ ∞) {ι : Type*}
    {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated] {x : ι → W1p V p} {r : ℝ}
    (hr : ∀ᶠ i in l, ‖x i‖ ≤ r) (hx : ∀ i, ContDiff ℝ 1 (continuousValue p (x i))) {f : ℝ × ℝ → V}
    (hf : ContDiff ℝ 2 f) (hlim : ∀ z, Tendsto (fun i ↦ continuousValue p (x i) z) l (𝓝 (f z)))
    (hdlim : ∀ z, Tendsto (fun i ↦ fderiv ℝ (continuousValue p (x i)) z) l (𝓝 (fderiv ℝ f z))) :
    ∃ y : W1p V p, ‖y‖ ≤ r ∧ ⇑(continuousValue p y) = f := by
  have hper (s t : ℝ) : f (s, t + 1) = f (s, t) :=
    tendsto_nhds_unique (hlim _) (by simpa only [continuousValue_add_one hp hpt] using hlim (s, t))
  have hr0 : 0 ≤ r := hr.exists.elim fun _ hi ↦ (norm_nonneg _).trans hi
  -- Fatou's lemma for the jets.
  have hle : eLpNorm (jet f) p stripMeasure ≤ ENNReal.ofReal r := by
    refine Lp.eLpNorm_le_of_ae_tendsto (u := l) (f := fun i ↦ jet (continuousValue p (x i)))
      (hr.mono fun i hi ↦ ?_) (fun i ↦ (StripSobolev.continuous_jet (hx i)).aestronglyMeasurable)
      (StripSobolev.continuous_jet (hf.of_le one_le_two)).aestronglyMeasurable
      (.of_forall fun z ↦ ?_)
    · rw [← eLpNorm_congr_ae (ae_eq_jet_continuousValue hp hpt (x i) (hx i))]
      refine (ENNReal.le_ofReal_iff_toReal_le (Lp.eLpNorm_ne_top _) hr0).2 ?_
      rwa [← Lp.norm_def]
    · simp only [jet_apply]
      have h (e : ℝ × ℝ) := ((ContinuousLinearMap.apply ℝ V e).continuous.tendsto _).comp (hdlim z)
      exact (hlim z).prodMk_nhds ((h (1, 0)).prodMk_nhds (h (0, 1)))
  have hj : MemLp (jet f) p stripMeasure :=
    (memLp_iff_eLpNorm_of_ne_zero (zero_lt_two.trans hp).ne').2 (hle.trans_lt ENNReal.ofReal_lt_top)
  refine ⟨⟨_, toLp_jet_mem_W1p hpt hf hper hj⟩, ?_,
    coe_continuousValue_eq_of_ae_eq_jet hp hpt hf.continuous hper _ hj.coeFn_toLp⟩
  rw [← Submodule.norm_coe, Lp.norm_toLp]
  exact ENNReal.toReal_le_of_le_ofReal hr0 hle

/-- **Limits of translated bounded families in `W^{1,p}`.** For `2 < p < ∞`, let `g i` be the
translates by `a i` of the maps `W_{a i} + ξ_i`, for maps `W_R` that are `C²` jointly with `R` and
`ξ_i` eventually in the ball of radius `r` of `W^{1,p}(ℝ × S¹, V)`. If `a i → c` and the `g i`
converge with their derivatives, locally uniformly, to a `C²` map `f`, then `f` is the translate by
`c` of `W_c + η` for some `η` in the same ball, and the continuous representatives of the `ξ_i`
converge to that of `η` along convergent families of points. -/
theorem exists_norm_le_eq_add_continuousValue_of_tendstoLocallyUniformly (hp : 2 < p)
    (hpt : p ≠ ∞) {ι : Type*} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {W : ℝ → ℝ × ℝ → V} (hW : ContDiff ℝ 2 (Function.uncurry W)) {ξ : ι → W1p V p} {r : ℝ}
    (hr : ∀ᶠ i in l, ‖ξ i‖ ≤ r) {a : ι → ℝ} {c : ℝ} (ha : Tendsto a l (𝓝 c))
    {g : ι → ℝ × ℝ → V} {f : ℝ × ℝ → V}
    (hgξ : ∀ i z, g i z = W (a i) (z + (a i, 0)) + continuousValue p (ξ i) (z + (a i, 0)))
    (hg : ∀ i, ContDiff ℝ 1 (g i)) (hf : ContDiff ℝ 2 f)
    (hlim : TendstoLocallyUniformly g f l)
    (hdlim : TendstoLocallyUniformly (fun i ↦ fderiv ℝ (g i)) (fderiv ℝ f) l) :
    ∃ η : W1p V p, ‖η‖ ≤ r ∧
      (f = fun z ↦ W c (z + (c, 0)) + continuousValue p η (z + (c, 0))) ∧
      ∀ (y : ι → ℝ × ℝ) (z : ℝ × ℝ), Tendsto y l (𝓝 z) →
        Tendsto (fun i ↦ continuousValue p (ξ i) (y i)) l (𝓝 (continuousValue p η z)) := by
  have hcv (i : ι) : ⇑(continuousValue p (ξ i)) = fun z ↦ g i (z - (a i, 0)) - W (a i) z :=
    funext fun z ↦ by rw [hgξ, sub_add_cancel, add_sub_cancel_left]
  have hWR (R : ℝ) : ContDiff ℝ 2 (W R) := hW.comp (contDiff_prodMk_right R)
  have hsh {n : ℕ∞} (b : ℝ) : ContDiff ℝ n fun z : ℝ × ℝ ↦ z - (b, 0) :=
    contDiff_id.sub contDiff_const
  obtain ⟨hlim₀, hlim₁⟩ := tendsto_comp_sub_sub_of_tendstoLocallyUniformly_fderiv
    (hW.of_le one_le_two) hg (hf.of_le one_le_two) hlim hdlim ha
    (ha.prodMk_nhds tendsto_const_nhds)
  obtain ⟨η, hηr, hη⟩ := exists_norm_le_continuousValue_eq_of_tendsto hp hpt hr
    (fun i ↦ hcv i ▸ ((hg i).comp (hsh (n := 1) _)).sub ((hWR _).of_le one_le_two))
    (f := fun z ↦ f (z - (c, 0)) - W c z) ((hf.comp (hsh (n := 2) _)).sub (hWR c))
    (fun z ↦ by simpa only [hcv] using hlim₀ (fun _ ↦ z) z tendsto_const_nhds)
    (fun z ↦ by simpa only [hcv] using hlim₁ z)
  refine ⟨η, hηr, funext fun z ↦ by simp [hη], fun y z hy ↦ ?_⟩
  simpa only [hcv, hη] using hlim₀ y z hy

end Plane

end TauCeti.CylinderSobolev
