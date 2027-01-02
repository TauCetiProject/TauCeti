/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.QuasilinearSection
public import TauCeti.Analysis.Calculus.FDeriv.BoundedContinuousFunction.Family
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.MeasureTheory.Function.Lp.BoundedContinuous
import TauCeti.MeasureTheory.Function.Lp.Operator.LpMultiplication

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
needs follow from these hypotheses (`BoundedContinuousFunction.norm_le_of_hasFDerivAt`,
`BoundedContinuousFunction.uniformEquicontinuous_of_hasFDerivAt` and
`BoundedContinuousFunction.uniformEquicontinuous_of_uniformContinuous`).

**The proof.** The derivative of `S` at `x` applied to `h = (η, η_s, η_t)` is
`η_s + A(u) η_t + (A'(u) η) b + G'(u) η + (A'(u) (e h)) ξ_t`, with `u = w + e x`. The first four
terms are products of the jet components of `h`, in `Lᵖ`, with the bounded continuous coefficients
`A(u)`, `(A'(u) ·) b` and `G'(u)`, which are `C^n` functions of `x`; the multiplication of `Lᵖ`
functions by bounded continuous ones is the multiplication operator
`MeasureTheory.Lp.operatorMultiplication` after the class map `BoundedContinuousFunction.toLpTop`
into `L∞`. The last term is the product of `ξ_t` with the derivative at `x` of the `C^(n+1)` map
`x ↦ A(u)`, applied to `h`. Hence the derivative of `S` is a `C^n` map from
`X` to the continuous linear maps `X →L[ℝ] Lᵖ`, and `S` is `C^(n+1)`.

## Main results

* `TauCeti.contDiffAt_quasilinearLinearization`: for bounded coefficients `A`, `A'`, `G'` that are
  continuous in `(z, y)` on `U × V`, the linearization is a `C^n` function of `x` at a point if its
  coefficients along `w + e x` are, as functions of `x` with values in `L∞`. It does not ask the
  coefficients to be continuous in the domain point outside `U`.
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
open BoundedContinuousFunction (comp coeFn_toLpTop contDiff_diagCLM_comp diagCLM toLpTop)
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction Topology

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure (ℝ × ℝ)} {X : Submodule ℝ (Lp (V × V × V) p μ)}
  {e : X →L[ℝ] (ℝ × ℝ →ᵇ V)} {U : Set (ℝ × ℝ)}

/-! ### Components of jets -/

/-- The value component `ξ` of the jets `(ξ, ξ_s, ξ_t)` in `X`, as a continuous linear map to
`Lᵖ`. -/
private def jetV : X →L[ℝ] Lp V p μ :=
  (ContinuousLinearMap.fst ℝ V (V × V)).compLpL p μ ∘L X.subtypeL

/-- The `s`-derivative component `ξ_s` of the jets `(ξ, ξ_s, ξ_t)` in `X`, as a continuous linear
map to `Lᵖ`. -/
private def jetS : X →L[ℝ] Lp V p μ :=
  ((ContinuousLinearMap.fst ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V))).compLpL p μ ∘L
    X.subtypeL

/-- The `t`-derivative component `ξ_t` of the jets `(ξ, ξ_s, ξ_t)` in `X`, as a continuous linear
map to `Lᵖ`. -/
private def jetT : X →L[ℝ] Lp V p μ :=
  ((ContinuousLinearMap.snd ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V))).compLpL p μ ∘L
    X.subtypeL

private theorem jetV_apply_ae (x : X) :
    jetV x =ᵐ[μ] fun z ↦ ((x : Lp (V × V × V) p μ) z).1 :=
  ContinuousLinearMap.coeFn_compLpL _ _

private theorem jetS_apply_ae (x : X) :
    jetS x =ᵐ[μ] fun z ↦ ((x : Lp (V × V × V) p μ) z).2.1 :=
  ContinuousLinearMap.coeFn_compLpL _ _

private theorem jetT_apply_ae (x : X) :
    jetT x =ᵐ[μ] fun z ↦ ((x : Lp (V × V × V) p μ) z).2.2 :=
  ContinuousLinearMap.coeFn_compLpL _ _

/-! ### The section is `C^(n+1)` -/

variable {A : ℝ × ℝ → V → V →L[ℝ] V} {G : ℝ × ℝ → V → V} {w : ℝ × ℝ → V}
  {A' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}

/-- The shifts `y ↦ F z (w z + y)` of a family `F` with derivatives `F'` have derivatives
`F' z (w z + y)`. -/
private theorem hasFDerivAt_shift {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : ℝ × ℝ → V → W} {F' : ℝ × ℝ → V → V →L[ℝ] W} (hF : ∀ z y, HasFDerivAt (F z) (F' z y) y)
    (z : ℝ × ℝ) (y : V) : HasFDerivAt (fun y ↦ F z (w z + y)) (F' z (w z + y)) y := by
  simpa [Function.comp_def] using (hF z (w z + y)).comp y ((hasFDerivAt_id y).const_add (w z))

omit [NormedSpace ℝ V] in
/-- A family `F` is uniformly equicontinuous if its shifts `y ↦ F z (w z + y)` are. -/
private theorem uniformEquicontinuous_of_shift {W : Type*} [PseudoMetricSpace W]
    {F : ℝ × ℝ → V → W} (hF : UniformEquicontinuous fun z y ↦ F z (w z + y)) :
    UniformEquicontinuous F := by
  refine Metric.uniformEquicontinuous_iff.2 fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hFδ⟩ := Metric.uniformEquicontinuous_iff.1 hF ε hε
  exact ⟨δ, hδ, fun y y' hyy' z ↦ by
    simpa using hFδ (y - w z) (y' - w z) (by rwa [dist_sub_right]) z⟩

/-- The derivative of the quasilinear section at `x` is the sum of the jet component `ξ_s`, the
products of the jet components with the coefficients `A(u)`, `(A'(u) ·) b` and `G'(u)` along
`u = w + e x`, given in `L∞`, and of a continuous linear map `T` with `T h = (A'(u) (e h)) ξ_t`. -/
private theorem quasilinearLinearization_eq
    (hU : ∀ᵐ z ∂μ, z ∈ U) (hAc : ContinuousOn (Function.uncurry A) (U ×ˢ univ))
    (hA'c : ContinuousOn (Function.uncurry A') (U ×ˢ univ))
    (hG'c : ContinuousOn (Function.uncurry G') (U ×ˢ univ)) (hw : AEStronglyMeasurable w μ)
    {b : ℝ × ℝ → V} (hb : AEStronglyMeasurable b μ) {B C : ℝ} {K L : ℝ≥0} (hbB : ∀ z, ‖b z‖ ≤ B)
    (hAC : ∀ z y, ‖A z y‖ ≤ C) (hA'K : ∀ z y, ‖A' z y‖ ≤ K) (hG'K : ∀ z y, ‖G' z y‖ ≤ L)
    {ΨA ΨB ΨG' : Lp (V →L[ℝ] V) ∞ μ} {T : X →L[ℝ] Lp V p μ} {x : X}
    (hΨA : ΨA =ᵐ[μ] fun z ↦ A z (w z + e x z))
    (hΨB : ΨB =ᵐ[μ] fun z ↦ (A' z (w z + e x z)).flip (b z))
    (hΨG' : ΨG' =ᵐ[μ] fun z ↦ G' z (w z + e x z))
    (hT : ∀ h, T h =ᵐ[μ] fun z ↦ A' z (w z + e x z) (e h z) ((x : Lp (V × V × V) p μ) z).2.2) :
    quasilinearLinearization e A A' G' w b x =
      jetS + Lp.operatorMultiplication p ΨA ∘L jetT + Lp.operatorMultiplication p ΨB ∘L jetV +
        Lp.operatorMultiplication p ΨG' ∘L jetV + T := by
  ext1 h
  refine Lp.ext ?_
  filter_upwards [quasilinearLinearization_apply_ae (e := e) hU hAc hA'c hG'c hw hb hbB hAC
      hA'K hG'K x h,
    Lp.coeFn_add (jetS h + Lp.operatorMultiplication p ΨA (jetT h) +
      Lp.operatorMultiplication p ΨB (jetV h) + Lp.operatorMultiplication p ΨG' (jetV h)) (T h),
    Lp.coeFn_add (jetS h + Lp.operatorMultiplication p ΨA (jetT h) +
      Lp.operatorMultiplication p ΨB (jetV h)) (Lp.operatorMultiplication p ΨG' (jetV h)),
    Lp.coeFn_add (jetS h + Lp.operatorMultiplication p ΨA (jetT h))
      (Lp.operatorMultiplication p ΨB (jetV h)),
    Lp.coeFn_add (jetS h) (Lp.operatorMultiplication p ΨA (jetT h)), jetS_apply_ae h,
    Lp.operatorMultiplication_ae ΨA (jetT h), jetT_apply_ae h,
    Lp.operatorMultiplication_ae ΨB (jetV h), jetV_apply_ae h,
    Lp.operatorMultiplication_ae ΨG' (jetV h), hΨA, hΨB, hΨG', hT h]
    with z hL h₁ h₂ h₃ h₄ hs hA ht hb h₀ hG hΨA hΨB hΨG' hT'
  simp only [add_apply, ContinuousLinearMap.comp_apply]
  simp only [hL, h₁, h₂, h₃, h₄, hs, hA, ht, hb, hG, h₀, hT', hΨA, hΨB, hΨG', Pi.add_apply]
  simp

/-- **The linearization of the quasilinear section is as smooth as its coefficients.** Let `A`,
`A'`, `G'` be continuous in `(z, y)` on `U × V`, for `U` of full measure, and bounded, and let `b`
be measurable and bounded. Let the coefficients `A(u)`, `(A'(u) ·) b` and `G'(u)` of the
linearization at `x`, along `u = w + e x`, be given for `x` near `x₀` by `L∞` classes `ΨA x`, `ΨB x`
and `ΨG' x`, and let the functions `A'(u) (e h)` be given by `ΨA' x h`, for a continuous linear map
`ΨA' x`. If these four are `C^n` functions of `x` at `x₀`, then so is the linearization. -/
theorem contDiffAt_quasilinearLinearization
    (hU : ∀ᵐ z ∂μ, z ∈ U) (hAc : ContinuousOn (Function.uncurry A) (U ×ˢ univ))
    (hA'c : ContinuousOn (Function.uncurry A') (U ×ˢ univ))
    (hG'c : ContinuousOn (Function.uncurry G') (U ×ˢ univ)) (hw : AEStronglyMeasurable w μ)
    {b : ℝ × ℝ → V} (hb : AEStronglyMeasurable b μ) {B C : ℝ} {K L : ℝ≥0} (hbB : ∀ z, ‖b z‖ ≤ B)
    (hAC : ∀ z y, ‖A z y‖ ≤ C) (hA'K : ∀ z y, ‖A' z y‖ ≤ K) (hG'K : ∀ z y, ‖G' z y‖ ≤ L) {n : ℕ∞ω}
    {ΨA ΨB ΨG' : X → Lp (V →L[ℝ] V) ∞ μ} {ΨA' : X → X →L[ℝ] Lp (V →L[ℝ] V) ∞ μ} {x₀ : X}
    (hΨA : ∀ᶠ x in 𝓝 x₀, ΨA x =ᵐ[μ] fun z ↦ A z (w z + e x z))
    (hΨB : ∀ᶠ x in 𝓝 x₀, ΨB x =ᵐ[μ] fun z ↦ (A' z (w z + e x z)).flip (b z))
    (hΨG' : ∀ᶠ x in 𝓝 x₀, ΨG' x =ᵐ[μ] fun z ↦ G' z (w z + e x z))
    (hΨA' : ∀ᶠ x in 𝓝 x₀, ∀ h, ΨA' x h =ᵐ[μ] fun z ↦ A' z (w z + e x z) (e h z))
    (hA : ContDiffAt ℝ n ΨA x₀) (hB : ContDiffAt ℝ n ΨB x₀) (hG' : ContDiffAt ℝ n ΨG' x₀)
    (hA' : ContDiffAt ℝ n ΨA' x₀) :
    ContDiffAt ℝ n (quasilinearLinearization e A A' G' w b) x₀ := by
  set M := Lp.operatorMultiplication (𝕜 := ℝ) (E := V) (F := V) (μ := μ) p
  have hm {x : Lp (V →L[ℝ] V) ∞ μ} : ContDiffAt ℝ n M x := M.contDiff.contDiffAt
  have hc (T : X →L[ℝ] Lp V p μ) : ContDiffAt ℝ n (fun _ : X ↦ T) x₀ := contDiffAt_const
  have hT : ContDiffAt ℝ n (M.flip ∘L (jetT : X →L[ℝ] Lp V p μ)) x₀ :=
    (M.flip ∘L jetT).contDiff.contDiffAt
  refine ContDiffAt.congr_of_eventuallyEq ((((hc jetS).add
    ((hm.comp x₀ hA).clm_comp (hc jetT))).add ((hm.comp x₀ hB).clm_comp (hc jetV))).add
      ((hm.comp x₀ hG').clm_comp (hc jetV)) |>.add (hT.clm_comp hA')) ?_
  filter_upwards [hΨA, hΨB, hΨG', hΨA'] with x h₁ h₂ h₃ h₄
  refine quasilinearLinearization_eq hU hAc hA'c hG'c hw hb hbB hAC hA'K hG'K h₁ h₂ h₃
    fun h ↦ ?_
  simp only [M, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  filter_upwards [Lp.operatorMultiplication_ae (ΨA' x h) (jetT x), h₄ h, jetT_apply_ae x]
    with z h₅ h₆ h₇
  rw [h₅, h₆, h₇]

/-- **The quasilinear section is `C^(n+1)`.** Let `e` give continuous representatives of the
values of the elements of `X`, and let `b` be bounded and continuous. Let the coefficients `A` and
`G` be differentiable in the value `y`, with derivatives `A'` and `G'`, let `A`, `A'`, `G`, `G'` be
continuous in `(z, y)` on `U × V`, and let `A` and `G'` be bounded. Suppose that, along `w` and
uniformly in the domain point, `A` is uniformly `C^(n+1)` in the value and `(A' ·) b` and `G'` are
uniformly `C^n`: the map `y ↦ (z ↦ A z (w z + y))` into bounded continuous functions with the sup
norm is uniformly `C^(n+1)`, and the maps `y ↦ (z ↦ (A' z (w z + y) ·) (b z))` and
`y ↦ (z ↦ G' z (w z + y))` are Lipschitz and uniformly `C^n`. Then the quasilinear section is
`C^(n+1)`. -/
theorem contDiff_quasilinearSection
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    (hU : ∀ᵐ z ∂μ, z ∈ U) (hAc : ContinuousOn (Function.uncurry A) (U ×ˢ univ))
    (hGc : ContinuousOn (Function.uncurry G) (U ×ˢ univ))
    (hA'c : ContinuousOn (Function.uncurry A') (U ×ˢ univ))
    (hG'c : ContinuousOn (Function.uncurry G') (U ×ˢ univ))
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
  have hCD' (y : V) : ‖DAF y‖ ≤ CD.toNNReal := (hCD y (mem_univ y)).trans (Real.le_coe_toNNReal CD)
  have hAFL : LipschitzWith CD.toNNReal AF := lipschitzWith_of_norm_hasFDerivAt_le hDAFd hCD'
  have hAs := hasFDerivAt_shift (w := w) hA
  have hA'K (z : ℝ × ℝ) (y : V) : ‖A' z y‖ ≤ CD.toNNReal := by
    simpa only [add_sub_cancel] using
      BoundedContinuousFunction.norm_le_of_hasFDerivAt hAF hAs hDAFd hCD' z (y - w z)
  have hA'u := uniformEquicontinuous_of_shift
    (BoundedContinuousFunction.uniformEquicontinuous_of_hasFDerivAt hAF hAs hDAFd hDAFu)
  have hG'u := uniformEquicontinuous_of_shift
    (BoundedContinuousFunction.uniformEquicontinuous_of_uniformContinuous hG'F
      (uniformContinuousOn_univ.1 hG'Fn.uniformContinuousOn))
  -- The coefficients along `w + e x`, as functions of `x`: `C^(n+1)` for `A`, `C^n` for the others.
  have hΨA₀ := contDiff_diagCLM_comp hAFL hAFn
  set ΨA := fun x : X ↦ diagCLM ℝ (comp AF hAFL (e x)) with hΨA_def
  have hΨA : ContDiff ℝ (n + 1) ΨA := hΨA₀.comp e.contDiff
  have hΨB := (contDiff_diagCLM_comp hA'bFL hA'bFn).comp e.contDiff
  have hΨG' := (contDiff_diagCLM_comp hG'FL hG'Fn).comp e.contDiff
  have hdA (x h : X) (z : ℝ × ℝ) : fderiv ℝ ΨA x h z = A' z (w z + e x z) (e h z) := by
    rw [hΨA_def, fderiv_fun_comp x (hΨA₀.differentiable (by simp) _) e.differentiableAt, e.fderiv,
      ContinuousLinearMap.comp_apply,
      BoundedContinuousFunction.fderiv_diagCLM_comp_apply hAF hAs hAFL hDAFd hDAFu]
  refine contDiff_succ_iff_hasFDerivAt.2 ⟨quasilinearLinearization e A A' G' w b, ?_,
    fun x ↦ (hasStrictFDerivAt_quasilinearSection he hU hAc hGc hA'c hG'c hw
      b.continuous.aestronglyMeasurable (fun z ↦ b.norm_coe_le_norm z) hAC hA hA'K hA'u hG hG'K
      hG'u x).hasFDerivAt⟩
  have hι : ContDiff ℝ n (toLpTop μ ℝ : (ℝ × ℝ →ᵇ (V →L[ℝ] V)) →L[ℝ] Lp (V →L[ℝ] V) ∞ μ) :=
    ContinuousLinearMap.contDiff _
  refine contDiff_iff_contDiffAt.2 fun x₀ ↦ contDiffAt_quasilinearLinearization (b := b)
    (ΨA' := fun x ↦ toLpTop μ ℝ ∘L fderiv ℝ ΨA x) hU hAc hA'c hG'c hw
    b.continuous.aestronglyMeasurable (fun z ↦ b.norm_coe_le_norm z) hAC hA'K hG'K
    (.of_forall fun x ↦ (coeFn_toLpTop (𝕜 := ℝ) μ (ΨA x)).trans
      (.of_forall fun z ↦ by simp [hΨA_def, hAF]))
    (.of_forall fun x ↦ (coeFn_toLpTop (𝕜 := ℝ) μ (diagCLM ℝ (comp A'bF hA'bFL (e x)))).trans
      (.of_forall fun z ↦ by simp [hA'bF]))
    (.of_forall fun x ↦ (coeFn_toLpTop (𝕜 := ℝ) μ (diagCLM ℝ (comp G'F hG'FL (e x)))).trans
      (.of_forall fun z ↦ by simp [hG'F]))
    (.of_forall fun x h ↦ (coeFn_toLpTop (𝕜 := ℝ) μ (fderiv ℝ ΨA x h)).trans
      (.of_forall (hdA x h)))
    (hι.comp (hΨA.of_le (by simp))).contDiffAt (hι.comp hΨB).contDiffAt (hι.comp hΨG').contDiffAt
    (contDiff_const.clm_comp (hΨA.fderiv_right le_rfl)).contDiffAt

end TauCeti
