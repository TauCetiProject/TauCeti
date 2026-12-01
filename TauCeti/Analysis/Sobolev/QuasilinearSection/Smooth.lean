/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.QuasilinearSection
public import TauCeti.Analysis.Calculus.FDeriv.BoundedContinuousFunction.Family
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Topology.MetricSpace.Equicontinuity
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.MeasureTheory.Function.Lp.BoundedContinuous

/-!
# Higher regularity of quasilinear sections

Let `S = TauCeti.quasilinearSection e A G w b` be the section
`x = (ξ, ξ_s, ξ_t) ↦ ξ_s + A(z, w + ξ) (b + ξ_t) - A(z, w) b + G(z, w + ξ) - G(z, w)` of a
quasilinear first-order operator `∂s u + A(z, u) ∂t u + G(z, u)` on a space `X` of `Lᵖ` jets with
continuous representatives `e`. It is `C¹`, with derivative the linearization
`TauCeti.quasilinearLinearization` (`TauCeti.hasStrictFDerivAt_quasilinearSection`). This file
shows that it is `C^(n+1)` when `A` is uniformly `C^(n+1)` in the value, and `A'` (paired with
`b`) and `G'` are uniformly `C^n`, uniformly in the domain point
(`TauCeti.contDiff_quasilinearSection`). The Sard–Smale theorem asks for this regularity of a
Fredholm section: it needs class `C^k` with `k` larger than the Fredholm index.

**The uniformity hypothesis.** A coefficient such as `A` is evaluated along `w + ξ`, where `ξ` is
bounded and continuous. Its uniform regularity in the value is expressed through the bundled map
`AF : V → (ℝ × ℝ →ᵇ (V →L[ℝ] V))`, `AF y z = A z (w z + y)`, into bounded continuous functions with
the sup norm, which is asked to be uniformly `C^(n+1)` (`TauCeti.UniformContDiffOn`). Likewise
`y ↦ (z ↦ (A' z (w z + y) ·) (b z))` and `y ↦ (z ↦ G' z (w z + y))` are asked to be Lipschitz and
uniformly `C^n`. Superposition by such a family is a `C^n` map of the bounded continuous functions
(`BoundedContinuousFunction.contDiff_diagCLM_comp`), so for instance `x ↦ A(z, w + e x)` is a
`C^(n+1)` map from `X` to bounded continuous functions, with derivative `h ↦ A'(z, w + e x) (e h)`.
The bound on `A'` and the uniform continuity of `A'` and `G'` in the value that the `C¹` theorem
needs follow from these hypotheses.

**The proof.** The derivative of `S` at `x` applied to `h = (η, η_s, η_t)` is
`η_s + A(u) η_t + (A'(u) η) b + G'(u) η + (A'(u) (e h)) ξ_t`, with `u = w + e x`. The first four
terms are products of the jet components of `h`, in `Lᵖ`, with the bounded continuous coefficients
`A(u)`, `(A'(u) ·) b` and `G'(u)`, which are `C^n` functions of `x`; the multiplication of `Lᵖ`
functions by bounded continuous ones is Hölder's inequality with exponents `∞` and `p`
(`ContinuousLinearMap.holderL`). The last term is the product of `ξ_t` with the derivative at `x`
of the `C^(n+1)` map `x ↦ A(u)`, applied to `h`. Hence the derivative of `S` is a `C^n` map from
`X` to the continuous linear maps `X →L[ℝ] Lᵖ`, and `S` is `C^(n+1)`.

## Main results

* `TauCeti.contDiff_quasilinearSection`: the quasilinear section is `C^(n+1)` when, along `w` and
  uniformly in the domain point, `A` is uniformly `C^(n+1)` in the value and `A'` (paired with
  `b`) and `G'` are Lipschitz and uniformly `C^n`.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Proposition
  3.5.3 and Appendix A.3, on the regularity of the nonlinear Cauchy–Riemann section that the
  Sard–Smale theorem requires.
* J. Appell and P. P. Zabrejko, *Nonlinear Superposition Operators*, Cambridge Tracts in
  Mathematics **95**, Cambridge University Press, 1990.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal BoundedContinuousFunction

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure (ℝ × ℝ)} {X : Submodule ℝ (Lp (V × V × V) p μ)}
  {e : X →L[ℝ] (ℝ × ℝ →ᵇ V)}

/-! ### Multiplication by bounded continuous coefficients and components of jets -/

variable (p μ) in
/-- Multiplication of `Lᵖ` functions by bounded continuous operator-valued functions,
`(Φ, g) ↦ (z ↦ Φ z (g z))`, as a continuous bilinear map. Its type is inferred from
`ContinuousLinearMap.holderL`, whose instance arguments on the space of continuous linear maps
`Lᵖ →L[ℝ] Lᵖ` are the ones that `ContinuousLinearMap.contDiff` unifies with; an explicit type
ascription elaborates them differently, and the module system then cannot unfold the real number
instances needed to identify the two. -/
private def mulL :=
  (ContinuousLinearMap.id ℝ (V →L[ℝ] V)).holderL μ ∞ p p ∘L
    (BoundedContinuousFunction.toLpTop μ ℝ : (ℝ × ℝ →ᵇ (V →L[ℝ] V)) →L[ℝ] _)

private theorem mulL_apply_ae (Φ : ℝ × ℝ →ᵇ (V →L[ℝ] V)) (g : Lp V p μ) :
    mulL p μ Φ g =ᵐ[μ] fun z ↦ Φ z (g z) := by
  simp only [mulL, ContinuousLinearMap.comp_apply, ContinuousLinearMap.holderL_apply_apply]
  filter_upwards [ContinuousLinearMap.coeFn_holder (ContinuousLinearMap.id ℝ (V →L[ℝ] V)) (r := p)
    (BoundedContinuousFunction.toLpTop μ ℝ Φ) g,
    BoundedContinuousFunction.coeFn_toLpTop (𝕜 := ℝ) μ Φ] with z h₁ h₂
  rw [h₁, h₂, ContinuousLinearMap.id_apply]

variable (X) in
/-- A component `L` of the jets in `X`, as a continuous linear map to `Lᵖ`. -/
private def jetL (L : V × V × V →L[ℝ] V) : X →L[ℝ] Lp V p μ :=
  L.compLpL p μ ∘L X.subtypeL

private theorem jetL_apply_ae (L : V × V × V →L[ℝ] V) (x : X) :
    jetL X L x =ᵐ[μ] fun z ↦ L ((x : Lp (V × V × V) p μ) z) :=
  L.coeFn_compLpL _

/-! ### The section is `C^(n+1)` -/

variable {A : ℝ × ℝ → V → V →L[ℝ] V} {G : ℝ × ℝ → V → V} {w : ℝ × ℝ → V}
  {A' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}

omit [NormedSpace ℝ V] in
/-- A family `F` whose bundled shifts `y ↦ (z ↦ F z (w z + y))` are uniformly continuous into
bounded continuous functions is uniformly continuous in the value, uniformly in the point. -/
private theorem uniformEquicontinuous_of_uniformContinuous {W : Type*} [NormedAddCommGroup W]
    {F : ℝ × ℝ → V → W} {Fb : V → ℝ × ℝ →ᵇ W} (hFb : ∀ y z, Fb y z = F z (w z + y))
    (hFbu : UniformContinuous Fb) : UniformEquicontinuous F := by
  refine Metric.uniformEquicontinuous_iff.2 fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hFbδ⟩ := Metric.uniformContinuous_iff.1 hFbu ε hε
  refine ⟨δ, hδ, fun y y' hyy' z ↦ ?_⟩
  have hd : dist (y - w z) (y' - w z) < δ := by rwa [dist_sub_right]
  have h := (BoundedContinuousFunction.dist_coe_le_dist z).trans_lt (hFbδ hd)
  rwa [hFb, hFb, add_sub_cancel, add_sub_cancel] at h

/-- The derivative of a bundled coefficient `y ↦ (z ↦ F z (w z + y))` is read off pointwise from
the derivative `F'` of `F` in the value. -/
private theorem apply_apply_eq_of_hasFDerivAt {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : ℝ × ℝ → V → W} {F' : ℝ × ℝ → V → V →L[ℝ] W} {Fb : V → ℝ × ℝ →ᵇ W}
    (hFb : ∀ y z, Fb y z = F z (w z + y)) (hF : ∀ z y, HasFDerivAt (F z) (F' z y) y)
    {D : V →L[ℝ] ℝ × ℝ →ᵇ W} {y : V} (hD : HasFDerivAt Fb D y) (η : V) (z : ℝ × ℝ) :
    D η z = F' z (w z + y) η := by
  have h₁ := (BoundedContinuousFunction.evalCLM ℝ z : (ℝ × ℝ →ᵇ W) →L[ℝ] W).hasFDerivAt.comp y hD
  have h₂ : HasFDerivAt (fun y ↦ F z (w z + y)) (F' z (w z + y)) y := by
    simpa [Function.comp_def] using (hF z (w z + y)).comp y ((hasFDerivAt_id y).const_add (w z))
  have h₃ : (BoundedContinuousFunction.evalCLM ℝ z ∘ Fb) = fun y ↦ F z (w z + y) := by
    funext y
    simp [hFb]
  rw [h₃] at h₁
  simpa using congrArg (· η) (h₁.unique h₂)

/-- If a bundled coefficient `y ↦ (z ↦ F z (w z + y))` has a uniformly continuous derivative, then
the derivative `F'` of `F` in the value is uniformly continuous in the value, uniformly in the
point. -/
private theorem uniformEquicontinuous_of_hasFDerivAt {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {F : ℝ × ℝ → V → W} {F' : ℝ × ℝ → V → V →L[ℝ] W} {Fb : V → ℝ × ℝ →ᵇ W}
    (hFb : ∀ y z, Fb y z = F z (w z + y)) (hF : ∀ z y, HasFDerivAt (F z) (F' z y) y)
    {D : V → V →L[ℝ] ℝ × ℝ →ᵇ W} (hD : ∀ y, HasFDerivAt Fb (D y) y)
    (hDu : UniformContinuous D) : UniformEquicontinuous F' := by
  refine Metric.uniformEquicontinuous_iff.2 fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hDδ⟩ := Metric.uniformContinuous_iff.1 hDu ε hε
  refine ⟨δ, hδ, fun y y' hyy' z ↦ ?_⟩
  have hd : dist (y - w z) (y' - w z) < δ := by rwa [dist_sub_right]
  refine lt_of_le_of_lt ?_ (hDδ hd)
  rw [dist_eq_norm, dist_eq_norm]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun η ↦ ?_
  have e₁ := apply_apply_eq_of_hasFDerivAt hFb hF (hD (y - w z)) η z
  have e₂ := apply_apply_eq_of_hasFDerivAt hFb hF (hD (y' - w z)) η z
  rw [add_sub_cancel] at e₁ e₂
  rw [sub_apply, ← e₁, ← e₂, ← sub_apply, ← sub_apply]
  exact (BoundedContinuousFunction.norm_coe_le_norm _ z).trans (ContinuousLinearMap.le_opNorm _ _)

/-- If a bundled coefficient `y ↦ (z ↦ F z (w z + y))` has derivatives bounded by `C`, then so is
the derivative `F'` of `F` in the value. -/
private theorem norm_le_of_hasFDerivAt {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : ℝ × ℝ → V → W} {F' : ℝ × ℝ → V → V →L[ℝ] W} {Fb : V → ℝ × ℝ →ᵇ W}
    (hFb : ∀ y z, Fb y z = F z (w z + y)) (hF : ∀ z y, HasFDerivAt (F z) (F' z y) y)
    {D : V → V →L[ℝ] ℝ × ℝ →ᵇ W} (hD : ∀ y, HasFDerivAt Fb (D y) y) {C : ℝ}
    (hDC : ∀ y, ‖D y‖ ≤ C) (z : ℝ × ℝ) (y : V) : ‖F' z y‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans (hDC 0)) fun η ↦ ?_
  have e₁ := apply_apply_eq_of_hasFDerivAt hFb hF (hD (y - w z)) η z
  rw [add_sub_cancel] at e₁
  rw [← e₁]
  exact (BoundedContinuousFunction.norm_coe_le_norm _ z).trans
    ((D _).le_of_opNorm_le (hDC _) η)

/-- The derivative of `x ↦ (z ↦ F z (w z + e x z))`, the superposition of a bundled coefficient
along `w + e x`, is `h ↦ (z ↦ F' z (w z + e x z) (e h z))`. -/
private theorem fderiv_diagCLM_comp_apply {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : ℝ × ℝ → V → W} {F' : ℝ × ℝ → V → V →L[ℝ] W} {Fb : V → ℝ × ℝ →ᵇ W}
    (hFb : ∀ y z, Fb y z = F z (w z + y)) (hF : ∀ z y, HasFDerivAt (F z) (F' z y) y)
    {CF : ℝ≥0} (hFbL : LipschitzWith CF Fb) {D : V → V →L[ℝ] ℝ × ℝ →ᵇ W}
    (hD : ∀ y, HasFDerivAt Fb (D y) y) (hDu : UniformContinuous D) (x h : X) (z : ℝ × ℝ) :
    fderiv ℝ (fun x : X ↦ BoundedContinuousFunction.diagCLM ℝ
      (BoundedContinuousFunction.comp Fb hFbL (e x))) x h z = F' z (w z + e x z) (e h z) := by
  obtain ⟨Φ, hΦ⟩ := BoundedContinuousFunction.exists_eq_comp (s := univ) hFbL
    (fun y _ ↦ hD y) hDu.continuous.continuousOn (f := e x) fun _ ↦ mem_univ _
  have hd : HasFDerivAt (fun x : X ↦ BoundedContinuousFunction.diagCLM ℝ
      (BoundedContinuousFunction.comp Fb hFbL (e x))) _ x :=
    (BoundedContinuousFunction.hasFDerivAt_diagCLM_comp hFbL hD hDu hΦ).comp x e.hasFDerivAt
  rw [hd.fderiv]
  simp [hΦ, apply_apply_eq_of_hasFDerivAt hFb hF (hD _)]

/-- The derivative of the quasilinear section at `x` is the sum of the products of the jet
components of `h` with the bounded continuous coefficients `A(u)`, `(A'(u) ·) b` and `G'(u)` along
`u = w + e x`, and of a continuous linear map `T` with `T h = (A'(u) (e h)) ξ_t`. -/
private theorem quasilinearLinearization_eq
    (hAc : Continuous (Function.uncurry A)) (hA'c : Continuous (Function.uncurry A'))
    (hG'c : Continuous (Function.uncurry G')) (hw : AEStronglyMeasurable w μ)
    {b : ℝ × ℝ →ᵇ V} {C : ℝ} {K L : ℝ≥0} (hAC : ∀ z y, ‖A z y‖ ≤ C)
    (hA'K : ∀ z y, ‖A' z y‖ ≤ K) (hG'K : ∀ z y, ‖G' z y‖ ≤ L)
    {ΨA ΨB ΨG' : ℝ × ℝ →ᵇ (V →L[ℝ] V)} {T : X →L[ℝ] Lp V p μ} {x : X}
    (hΨA : ∀ z, ΨA z = A z (w z + e x z))
    (hΨB : ∀ z, ΨB z = (A' z (w z + e x z)).flip (b z))
    (hΨG' : ∀ z, ΨG' z = G' z (w z + e x z))
    (hT : ∀ h, T h =ᵐ[μ] fun z ↦ A' z (w z + e x z) (e h z) ((x : Lp (V × V × V) p μ) z).2.2) :
    quasilinearLinearization e A A' G' w b x =
      jetL X ((ContinuousLinearMap.fst ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V))) +
        mulL p μ ΨA ∘L
          jetL X ((ContinuousLinearMap.snd ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V))) +
        mulL p μ ΨB ∘L jetL X (ContinuousLinearMap.fst ℝ V (V × V)) +
        mulL p μ ΨG' ∘L jetL X (ContinuousLinearMap.fst ℝ V (V × V)) + T := by
  ext1 h
  refine Lp.ext ?_
  set js := jetL X ((ContinuousLinearMap.fst ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V)))
    (p := p) (μ := μ)
  set jt := jetL X ((ContinuousLinearMap.snd ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V)))
    (p := p) (μ := μ)
  set j₁ := jetL X (ContinuousLinearMap.fst ℝ V (V × V)) (p := p) (μ := μ)
  filter_upwards [quasilinearLinearization_apply_ae hAc hA'c hG'c hw
      b.continuous.aestronglyMeasurable (fun z ↦ b.norm_coe_le_norm z) hAC hA'K hG'K x h,
    Lp.coeFn_add (js h + mulL p μ ΨA (jt h) + mulL p μ ΨB (j₁ h) + mulL p μ ΨG' (j₁ h)) (T h),
    Lp.coeFn_add (js h + mulL p μ ΨA (jt h) + mulL p μ ΨB (j₁ h)) (mulL p μ ΨG' (j₁ h)),
    Lp.coeFn_add (js h + mulL p μ ΨA (jt h)) (mulL p μ ΨB (j₁ h)),
    Lp.coeFn_add (js h) (mulL p μ ΨA (jt h)), jetL_apply_ae (p := p) (μ := μ) (X := X)
      ((ContinuousLinearMap.fst ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V))) h,
    mulL_apply_ae ΨA (jt h), jetL_apply_ae (p := p) (μ := μ) (X := X)
      ((ContinuousLinearMap.snd ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V))) h,
    mulL_apply_ae ΨB (j₁ h),
    jetL_apply_ae (p := p) (μ := μ) (X := X) (ContinuousLinearMap.fst ℝ V (V × V)) h,
    mulL_apply_ae ΨG' (j₁ h), hT h]
    with z hL h₁ h₂ h₃ h₄ hs hA ht hb h₀ hG hT'
  simp only [add_apply, ContinuousLinearMap.comp_apply]
  rw [hL, h₁, Pi.add_apply, h₂, Pi.add_apply, h₃, Pi.add_apply, h₄, Pi.add_apply, hs, hA, ht, hb,
    h₀, hG, hT']
  simp [hΨA, hΨB, hΨG', j₁, h₀]

/-- **The quasilinear section is `C^(n+1)`.** Let `e` give continuous representatives of the
values of the elements of `X`, and let `b` be bounded and continuous. Let the coefficients `A` and
`G` be differentiable in the value `y`, with derivatives `A'` and `G'`, let `A`, `A'`, `G`, `G'` be
continuous in `(z, y)`, and let `A` and `G'` be bounded. Suppose that, along `w` and
uniformly in the domain point, `A` is uniformly `C^(n+1)` in the value and `(A' ·) b` and `G'` are
uniformly `C^n`: the map `y ↦ (z ↦ A z (w z + y))` into bounded continuous functions with the sup
norm is uniformly `C^(n+1)`, and the maps `y ↦ (z ↦ (A' z (w z + y) ·) (b z))` and
`y ↦ (z ↦ G' z (w z + y))` are Lipschitz and uniformly `C^n`. Then the quasilinear section is
`C^(n+1)`. -/
theorem contDiff_quasilinearSection
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    (hAc : Continuous (Function.uncurry A)) (hGc : Continuous (Function.uncurry G))
    (hA'c : Continuous (Function.uncurry A')) (hG'c : Continuous (Function.uncurry G'))
    (hw : AEStronglyMeasurable w μ) {b : ℝ × ℝ →ᵇ V} {C : ℝ} {L : ℝ≥0}
    (hAC : ∀ z y, ‖A z y‖ ≤ C) (hA : ∀ z y, HasFDerivAt (A z) (A' z y) y)
    (hG : ∀ z y, HasFDerivAt (G z) (G' z y) y) (hG'K : ∀ z y, ‖G' z y‖ ≤ L) {n : ℕ}
    {AF : V → ℝ × ℝ →ᵇ (V →L[ℝ] V)} (hAF : ∀ y z, AF y z = A z (w z + y))
    (hAFn : UniformContDiffOn ℝ (n + 1) AF univ)
    {A'bF : V → ℝ × ℝ →ᵇ (V →L[ℝ] V)} (hA'bF : ∀ y z, A'bF y z = (A' z (w z + y)).flip (b z))
    {CA'b : ℝ≥0} (hA'bFL : LipschitzWith CA'b A'bF) (hA'bFn : UniformContDiffOn ℝ n A'bF univ)
    {G'F : V → ℝ × ℝ →ᵇ (V →L[ℝ] V)} (hG'F : ∀ y z, G'F y z = G' z (w z + y)) {CG' : ℝ≥0}
    (hG'FL : LipschitzWith CG' G'F) (hG'Fn : UniformContDiffOn ℝ n G'F univ) :
    ContDiff ℝ (n + 1) (quasilinearSection e A G w b) := by
  obtain ⟨-, DAF, hDAF, ⟨CD, hCD⟩, hDAFn⟩ := uniformContDiffOn_succ_iff.1 hAFn
  have hDAFd : ∀ y, HasFDerivAt AF (DAF y) y := fun y ↦ hDAF y (mem_univ y)
  have hDAFu := uniformContinuousOn_univ.1 hDAFn.uniformContinuousOn
  have hAFL : LipschitzWith CD.toNNReal AF := lipschitzWith_of_norm_hasFDerivAt_le hDAFd
    fun y ↦ (hCD y (mem_univ y)).trans (Real.le_coe_toNNReal CD)
  have hA'K (z : ℝ × ℝ) (y : V) : ‖A' z y‖ ≤ CD.toNNReal :=
    (norm_le_of_hasFDerivAt hAF hA hDAFd (fun y ↦ hCD y (mem_univ y)) z y).trans
      (Real.le_coe_toNNReal CD)
  have hA'u := uniformEquicontinuous_of_hasFDerivAt hAF hA hDAFd hDAFu
  have hG'u := uniformEquicontinuous_of_uniformContinuous hG'F
    (uniformContinuousOn_univ.1 hG'Fn.uniformContinuousOn)
  -- The coefficients along `w + e x`, as functions of `x`: `C^(n+1)` for `A`, `C^n` for the others.
  set ΨA := fun x : X ↦ BoundedContinuousFunction.diagCLM ℝ
    (BoundedContinuousFunction.comp AF hAFL (e x)) with hΨA_def
  have hΨA : ContDiff ℝ (n + 1) ΨA :=
    (BoundedContinuousFunction.contDiff_diagCLM_comp hAFL hAFn).comp e.contDiff
  have hΨB := (BoundedContinuousFunction.contDiff_diagCLM_comp hA'bFL hA'bFn).comp e.contDiff
  have hΨG' := (BoundedContinuousFunction.contDiff_diagCLM_comp hG'FL hG'Fn).comp e.contDiff
  refine contDiff_succ_iff_hasFDerivAt.2 ⟨quasilinearLinearization e A A' G' w b, ?_,
    fun x ↦ (hasStrictFDerivAt_quasilinearSection he hAc hGc hA'c hG'c hw
      b.continuous.aestronglyMeasurable (fun z ↦ b.norm_coe_le_norm z) hAC hA hA'K hA'u hG hG'K
      hG'u x).hasFDerivAt⟩
  have heq := fun x : X ↦ quasilinearLinearization_eq (e := e) (b := b) (x := x) hAc hA'c hG'c hw
    hAC hA'K hG'K (ΨA := ΨA x)
    (ΨB := BoundedContinuousFunction.diagCLM ℝ (BoundedContinuousFunction.comp A'bF hA'bFL (e x)))
    (ΨG' := BoundedContinuousFunction.diagCLM ℝ (BoundedContinuousFunction.comp G'F hG'FL (e x)))
    (T := (mulL p μ).flip (jetL X ((ContinuousLinearMap.snd ℝ V V).comp
      (ContinuousLinearMap.snd ℝ V (V × V))) x) ∘L fderiv ℝ ΨA x)
    (fun z ↦ by simp [hΨA_def, hAF]) (fun z ↦ by simp [hA'bF]) (fun z ↦ by simp [hG'F])
    (fun h ↦ by
      filter_upwards [mulL_apply_ae (fderiv ℝ ΨA x h) (jetL X ((ContinuousLinearMap.snd ℝ V V).comp
        (ContinuousLinearMap.snd ℝ V (V × V))) x), jetL_apply_ae (p := p) (μ := μ) (X := X)
        ((ContinuousLinearMap.snd ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V))) x]
        with z h₁ h₂
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
      rw [h₁, h₂, fderiv_diagCLM_comp_apply hAF hA hAFL hDAFd hDAFu]
      simp)
  rw [funext heq]
  have hm := (mulL (V := V) p μ).contDiff (n := n)
  have hT : ContDiff ℝ n fun x ↦ (mulL p μ).flip (jetL X ((ContinuousLinearMap.snd ℝ V V).comp
      (ContinuousLinearMap.snd ℝ V (V × V))) x) ∘L fderiv ℝ ΨA x :=
    ((mulL (V := V) p μ).flip ∘L jetL X ((ContinuousLinearMap.snd ℝ V V).comp
      (ContinuousLinearMap.snd ℝ V (V × V)))).contDiff.clm_comp (hΨA.fderiv_right le_rfl)
  exact (((contDiff_const.add ((hm.comp (hΨA.of_le (by simp))).clm_comp contDiff_const)).add
    ((hm.comp hΨB).clm_comp contDiff_const)).add ((hm.comp hΨG').clm_comp contDiff_const)).add hT

end TauCeti
