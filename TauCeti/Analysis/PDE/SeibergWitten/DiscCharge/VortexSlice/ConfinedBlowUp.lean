/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.DiscCharge.VortexSlice.Convergence
public import TauCeti.Analysis.PDE.SeibergWitten.ZeroSet.ConfinedBlowUp
import TauCeti.Analysis.Calculus.Equicontinuity
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic

/-!
# The Newton variance of the slices of confined blow-ups

In Taubes's analysis of Seiberg–Witten solutions near a pseudoholomorphic curve, the slices of the
cutoff current `Θ = i F_a + d(χ(|α|²) τ)` on the normal discs of the curve, dilated by the normal
scale, have Newton polynomials whose roots locate the local branches of the limiting curve. The
compact moment lemma (`TauCeti.SeibergWitten.exists_forall_abs_setIntegral_mul_sub_sum_roots_le`)
needs the Newton variance `∫ |P(W)|² dμ⁺` of the slices to be small. This file proves that it tends
to zero for the solutions whose blow-ups at the vortex scale `h = (2 r)^(-1/2)` are confined: first
on normal discs where the solutions are eventually in the vacuum `|α|² > c₀` outside a fixed
blown-up radius, then, deriving that vacuum condition, on every normal disc that is small
compared with balls about the centres on which localization and confinement hold.

* **The cutoff current of a pulled-back vortex.** On `V = ℂ_base × ℂ_normal`, the pullback
  `(b_ξ ∘ z, α_ξ ∘ z)` of a plane vortex `ξ` along the normal coordinate `z`
  (`TauCeti.SeibergWitten.normalConnection`) is the pullback of the plane pair
  `(TauCeti.Vortex.connectionForm ξ, TauCeti.Vortex.sectionValue ξ)` by the linear map `z`
  (`TauCeti.SeibergWitten.normalConnection_eq_compContinuousLinearMap`), so its cutoff current is
  the pullback of the cutoff current of `ξ`
  (`TauCeti.SeibergWitten.cutoffCurrent_normalConnection`).
  The cutoff current is gauge invariant, so on an affine disc `w ↦ c + L w` the slice of the gauge
  transform `(b_ξ ∘ z - Im (g⁻¹ dg), g · (α_ξ ∘ z))` is the cutoff current of `ξ` at `z(c + L w)`
  on `(z(L 1), z(L i))`
  (`TauCeti.SeibergWitten.sliceDensity_normalConnection_sub_phaseForm_mul`). On a normal disc, with
  `z(c) = 0` and `z ∘ L = id`, this is the plane-vortex slice `Θ_w(1, i)`.
* **Pairs converging to such a limit.** If pairs on `V` converge with their first derivatives,
  locally uniformly, to a gauge-transformed pulled-back vortex, and their sections stay in the
  vacuum `|α|² > c₀` on a normal disc outside a fixed radius, as far as the radius `R / ε i`, then
  the Newton variance of their slices along the normal disc dilated by scales `ε i → 0` tends to
  zero on the disc `B_R`
  (`tendsto_integral_norm_eval_newtonPolynomial_sq_posSliceMeasure_of_normalConnection`, in the
  namespace `TauCeti.SeibergWitten`). Outside that radius both the slices and the vortex slice
  vanish, since `χ = 1` on `(c₀, ∞)` and `|α_ξ| → 1` at infinity; this is the support hypothesis
  of the convergence of dilated slices to dilated vortex slices
  (`tendsto_integral_norm_eval_newtonPolynomial_sq_posSliceMeasure_sliceDensity_comp_inv_smul`,
  in the namespace `TauCeti.SeibergWitten`).
* **Confined blow-ups.** Under the hypotheses of the classification of confined blow-ups
  (`TauCeti.SeibergWitten.exists_strictMono_vortex_tendstoLocallyUniformly_radialGauge_rescale`), a
  subsequence of the solutions has this property for every normal disc: if the normalized spinors
  are in the vacuum on the normal disc through `x n + h n • c` between the radii `K' h n` and
  `h n R / ε n`, the Newton variance of the slices of the solutions themselves on the normal discs
  `W ↦ x n + h n • (c + L (ε n⁻¹ • W))`, of radius `h n / ε n` times that of `B_R`, tends to zero
  (`exists_strictMono_vortex_tendsto_integral_norm_eval_newtonPolynomial_sq_posSliceMeasure`, in
  the namespace `TauCeti.SeibergWitten`).
  The blown-up fields in radial gauge have the same slices as the blown-up fields, by gauge
  invariance, and those are the slices of the solutions along the blown-up discs
  (`TauCeti.SeibergWitten.sliceDensity_rescale`).
* **The vacuum condition.** If localization and confinement hold on balls of radii `δ n` about
  `x n` with `δ n / h n → ∞`, not only on the balls of radius `R h n`, the vacuum condition holds
  on every normal disc outside the blown-up radius `K₀ + M`, where `M h n` is the localization
  distance at the threshold `c₀`, as far as any blown-up radius `R n` for which the blown-up disc
  fits in the ball (`TauCeti.SeibergWitten.eventually_forall_lt_norm_sq_add_smul_add`). The radii
  `δ n` may shrink: near a curved curve the zeros stay within `O(h n)` of its tangent plane only on
  balls of radius `δ n` with `δ n ² = O(h n)`. So the Newton variance of the slices of the
  solutions on the normal discs of radius `h n R / ε n` tends to zero whenever these radii are
  small compared with `δ n`, with no vacuum hypothesis: see
  `exists_strictMono_vortex_tendsto_integral_norm_eval_newtonPolynomial_sq_posSliceMeasure_of_ball`
  in the namespace `TauCeti.SeibergWitten`.

## Main results

* `TauCeti.SeibergWitten.sliceDensity_normalConnection_sub_phaseForm_mul`: the slices of a
  gauge-transformed pulled-back vortex are the slices of the plane vortex.
* `tendsto_integral_norm_eval_newtonPolynomial_sq_posSliceMeasure_of_normalConnection`, in the
  namespace `TauCeti.SeibergWitten`: the Newton variance of the dilated slices of pairs converging
  to a gauge-transformed pulled-back vortex tends to zero.
* `exists_strictMono_vortex_tendsto_integral_norm_eval_newtonPolynomial_sq_posSliceMeasure`, in
  the namespace `TauCeti.SeibergWitten`: the same for the slices of confined large-parameter
  solutions on their dilated normal discs, on normal discs where the solutions of the subsequence
  are eventually in the vacuum between a fixed blown-up radius and `R / ε n`.
* `exists_strictMono_vortex_tendsto_integral_norm_eval_newtonPolynomial_sq_posSliceMeasure_of_ball`,
  in the namespace `TauCeti.SeibergWitten`: the same on every normal disc that is small compared
  with balls on which localization and confinement hold.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918.
* C. H. Taubes, *Gr ⇒ SW: from pseudo-holomorphic curves to Seiberg–Witten solutions*,
  J. Differential Geom. 51 (1999), 203–334.
-/

public section

noncomputable section

open CliffordAlgebra ContinuousAlternatingMap Complex Filter Metric Module MeasureTheory Set
  Polynomial
open scoped Topology ContDiff

namespace TauCeti.SeibergWitten

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {e : OrthonormalBasis (Fin 4) ℝ V} {χ : ℝ → ℝ} {ξ : ℂ → EuclideanSpace ℝ (Fin 4)}

/-! ### The cutoff current of a pulled-back vortex -/

variable (e) in
/-- The pulled-back connection `b_ξ ∘ z` is the pullback of the plane connection form `b_ξ` by the
normal coordinate `z`. -/
theorem normalConnection_eq_compContinuousLinearMap (ξ : ℂ → EuclideanSpace ℝ (Fin 4)) (y : V) :
    normalConnection e ξ y =
      (Vortex.connectionForm ξ (normalCoord e y)).compContinuousLinearMap (normalCoord e) := by
  ext v
  rw [show v = fun _ ↦ v 0 from funext fun i ↦ by rw [Subsingleton.elim i 0],
    normalConnection_apply, compContinuousLinearMap_apply]
  exact (Vortex.connectionForm_apply ξ _ _).symm

/-- **The cutoff current of a pulled-back vortex** is the pullback by the normal coordinate `z` of
the cutoff current of the plane field. -/
theorem cutoffCurrent_normalConnection (hξ : ContDiff ℝ 2 ξ) (hχ : ContDiff ℝ 1 χ)
    (hχ₀ : χ =ᶠ[𝓝 0] 0) (y : V) :
    cutoffCurrent χ (normalConnection e ξ) (Vortex.sectionValue ξ ∘ normalCoord e) y =
      (cutoffCurrent χ (Vortex.connectionForm ξ) (Vortex.sectionValue ξ)
        (normalCoord e y)).compContinuousLinearMap (normalCoord e) := by
  have h := cutoffCurrent_comp (f := normalCoord e) (y := y) (b := Vortex.connectionForm ξ)
    (Vortex.contDiff_sectionValue_of_contDiff hξ).contDiffAt
    ((Vortex.contDiff_connectionForm hξ).of_le one_le_two).contDiffAt hχ hχ₀
    (normalCoord e).contDiff.contDiffAt
  simp only [ContinuousLinearMap.fderiv] at h
  rwa [← funext (normalConnection_eq_compContinuousLinearMap e ξ)] at h

/-- **The slices of a gauge-transformed pulled-back vortex.** Let `g` be a `C²` function of unit
modulus. On an affine disc `w ↦ c + L w`, the slice density of the gauge transform
`(b_ξ ∘ z - Im (g⁻¹ dg), g · (α_ξ ∘ z))` of the pulled-back vortex is the cutoff current of `ξ` at
`z(c + L w)` on `(z(L 1), z(L i))`. -/
theorem sliceDensity_normalConnection_sub_phaseForm_mul (hξ : ContDiff ℝ 2 ξ) {g : V → ℂ}
    (hg : ContDiff ℝ 2 g) (hg₁ : ∀ y, ‖g y‖ = 1) (hχ : ContDiff ℝ 1 χ) (hχ₀ : χ =ᶠ[𝓝 0] 0)
    (c : V) (L : ℂ →L[ℝ] V) (w : ℂ) :
    sliceDensity χ (normalConnection e ξ - phaseForm g)
        (g * (Vortex.sectionValue ξ ∘ normalCoord e)) (fun w ↦ c + L w) w =
      cutoffCurrent χ (Vortex.connectionForm ξ) (Vortex.sectionValue ξ) (normalCoord e (c + L w))
        ![normalCoord e (L 1), normalCoord e (L I)] := by
  rw [sliceDensity_sub_phaseForm_mul hg₁ hg
      (((Vortex.contDiff_sectionValue_of_contDiff hξ).comp (normalCoord e).contDiff).differentiable
        two_ne_zero)
      ((contDiff_normalConnection hξ).differentiable two_ne_zero) hχ₀.self_of_nhds,
    sliceDensity_const_add_apply, cutoffCurrent_normalConnection hξ hχ hχ₀,
    compContinuousLinearMap_apply]
  congr 1
  funext i
  fin_cases i <;> simp

/-! ### Pairs converging to a gauge-transformed pulled-back vortex -/

/-- **The Newton variance of the slices of pairs converging to a pulled-back vortex.** Let `ξ` be a
smooth framed degree-`m` plane vortex with zero divisor `D`, `g` a `C²` function of unit modulus,
and let pairs `(b i, α i)` on `V` converge with their first derivatives, locally uniformly, to the
gauge transform `(b_ξ ∘ z - Im (g⁻¹ dg), g · (α_ξ ∘ z))` of the pullback of `ξ` along the normal
coordinate `z`. Let `χ` be a nondecreasing `C¹` cutoff vanishing near `0` and equal to `1` on
`(c₀, ∞)`, `c₀ < 1`, let `w ↦ c + L w` be a normal disc, `z(c) = 0` and `z(L w) = w`, and let
`ε i → 0` be positive scales and `R > 0`. Suppose that, eventually, `|α i|² > c₀` on that disc
outside the radius `K`, as far as the radius `R / ε i`. Then the Newton variance `∫ |P|² dμ⁺` of
the slices along the dilated discs `W ↦ c + L(ε i⁻¹ W)` on the closed disc of radius `R` tends to
zero. -/
theorem tendsto_integral_norm_eval_newtonPolynomial_sq_posSliceMeasure_of_normalConnection
    {ι : Type*} {l : Filter ι} {b : ι → V → V [⋀^Fin 1]→L[ℝ] ℝ} {α : ι → V → ℂ} (m : ℕ) {R : ℝ}
    (hR : 0 < R) (hα : ∀ i, ContDiff ℝ 2 (α i)) (hb : ∀ i, ContDiff ℝ 1 (b i))
    (hξ : ContDiff ℝ ∞ ξ) (hsol : ∀ z, Vortex.equation ξ z = 0)
    (hframe : Tendsto (fun z ↦ Vortex.sectionValue ξ z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹)
      (cocompact ℂ) (𝓝 1))
    {D : Multiset ℂ} (hD : IsZeroMultiplicity (Vortex.sectionValue ξ) (D.count ·)) {g : V → ℂ}
    (hg : ContDiff ℝ 2 g) (hg₁ : ∀ y, ‖g y‖ = 1) (hχ : ContDiff ℝ 1 χ) (hχ₀ : χ =ᶠ[𝓝 0] 0)
    (hχm : Monotone χ) {c₀ : ℝ} (hc₀ : c₀ < 1) (hχ₁ : EqOn χ 1 (Ioi c₀))
    (hαl : TendstoLocallyUniformly α (g * (Vortex.sectionValue ξ ∘ normalCoord e)) l)
    (hdαl : TendstoLocallyUniformly (fun i ↦ fderiv ℝ (α i))
      (fderiv ℝ (g * (Vortex.sectionValue ξ ∘ normalCoord e))) l)
    (hbl : TendstoLocallyUniformly b (normalConnection e ξ - phaseForm g) l)
    (hdbl : TendstoLocallyUniformly (fun i ↦ extDeriv (b i))
      (extDeriv (normalConnection e ξ - phaseForm g)) l)
    {c : V} (hc : normalCoord e c = 0) {L : ℂ →L[ℝ] V} (hL : ∀ w, normalCoord e (L w) = w)
    {ε : ι → ℝ} (hε : ∀ i, 0 < ε i) (hε₀ : Tendsto ε l (𝓝 0)) {K : ℝ}
    (hvac : ∀ᶠ i in l, ∀ w : ℂ, K < ‖w‖ → ε i * ‖w‖ ≤ R → c₀ < ‖α i (c + L w)‖ ^ 2) :
    Tendsto (fun i ↦ ∫ W, ‖(newtonPolynomial (fun k ↦
      ∫ W, W ^ k ∂posSliceMeasure
          (sliceDensity χ (b i) (α i) fun W ↦ c + L ((ε i)⁻¹ • W)) R -
        ∫ W, W ^ k ∂negSliceMeasure
          (sliceDensity χ (b i) (α i) fun W ↦ c + L ((ε i)⁻¹ • W)) R) m).eval W‖ ^ 2
      ∂posSliceMeasure (sliceDensity χ (b i) (α i) fun W ↦ c + L ((ε i)⁻¹ • W)) R) l (𝓝 0) := by
  have hξ₂ : ContDiff ℝ 2 ξ := hξ.of_le (by simp)
  have hs : ContDiff ℝ 2 (Vortex.sectionValue ξ ∘ normalCoord e) :=
    (Vortex.contDiff_sectionValue_of_contDiff hξ₂).comp (normalCoord e).contDiff
  have hb₀ : ContDiff ℝ 1 (normalConnection e ξ - phaseForm g) :=
    ((contDiff_normalConnection hξ₂).of_le one_le_two).sub (contDiff_iff_contDiffAt.2 fun y ↦
      contDiffAt_phaseForm hg.contDiffAt (norm_ne_zero_iff.1 (by simp [hg₁ y])) le_rfl)
  -- On the normal disc the slice of the limit is the slice of the plane vortex.
  have hvortex (w : ℂ) : sliceDensity χ (normalConnection e ξ - phaseForm g)
      (g * (Vortex.sectionValue ξ ∘ normalCoord e)) (fun w ↦ c + L w) w =
        cutoffCurrent χ (Vortex.connectionForm ξ) (Vortex.sectionValue ξ) w ![1, I] := by
    rw [sliceDensity_normalConnection_sub_phaseForm_mul hξ₂ hg hg₁ hχ hχ₀, map_add, hc, zero_add,
      hL, hL, hL]
  -- The vortex is in the vacuum `|α_ξ|² > c₀` outside a disc of radius `K₁`.
  obtain ⟨S, hS, hSvac⟩ := hasBasis_cocompact.eventually_iff.1
    ((Vortex.tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow hframe).eventually
      (lt_mem_nhds hc₀))
  obtain ⟨K₁, hK₁⟩ := hS.isBounded.subset_closedBall 0
  -- Outside the disc of radius `max K K₁`, as far as the radius `R / ε i`, both slices vanish.
  have hK : ∀ᶠ i in l, ∀ w : ℂ, max K K₁ < ‖w‖ → ε i * ‖w‖ ≤ R →
      sliceDensity χ (b i) (α i) (fun w ↦ c + L w) w =
        sliceDensity χ (normalConnection e ξ - phaseForm g)
          (g * (Vortex.sectionValue ξ ∘ normalCoord e)) (fun w ↦ c + L w) w := by
    filter_upwards [hvac] with i hi w hw hwR
    rw [max_lt_iff] at hw
    have hwS : w ∉ S := fun h ↦ by
      have := hK₁ h
      rw [mem_closedBall, dist_zero_right] at this
      linarith [hw.2]
    rw [hvortex, sliceDensity_const_add_apply,
      cutoffCurrent_eq_zero_of_lt (hα i).contDiffAt hχ₀ hχ₁
        (by rw [normSq_eq_norm_sq]; exact hi w hw.1 hwR),
      cutoffCurrent_eq_zero_of_lt (Vortex.contDiff_sectionValue_of_contDiff hξ₂).contDiffAt hχ₀
        hχ₁ (by rw [Vortex.normSq_sectionValue]; exact hSvac hwS), zero_apply, zero_apply]
  exact tendsto_integral_norm_eval_newtonPolynomial_sq_posSliceMeasure_sliceDensity_comp_inv_smul m
    hR hα hb (hg.mul hs) hb₀ hχ hχ₀ hχm hc₀ hχ₁ hαl hdαl hbl hdbl c L hξ hsol hframe hD hvortex hε
    hε₀ hK

/-- **The Newton variance of the slices of pairs converging to a pulled-back vortex, with spinor
coefficients.** The form of
`tendsto_integral_norm_eval_newtonPolynomial_sq_posSliceMeasure_of_normalConnection` taken by the
classification of confined blow-ups: the sections are the first coefficients `F i · 0` of maps
`F i : V → ℂ²`, the coefficients of spinors in a frame `(u₀, v₀)` whose first vector spans the
canonical line, and the pairs converge with their first iterated derivatives to the connection
`b_ξ ∘ z - Im (g⁻¹ dg)` and the coefficients `(g · (α_ξ ∘ z), 0)`. -/
theorem tendsto_integral_norm_eval_newtonPolynomial_sq_posSliceMeasure_of_iteratedFDeriv
    {ι : Type*} {l : Filter ι} {b : ι → V → V [⋀^Fin 1]→L[ℝ] ℝ} {F : ι → V → Fin 2 → ℂ} (m : ℕ)
    {R : ℝ} (hR : 0 < R) (hF : ∀ i, ContDiff ℝ 2 (F i)) (hb : ∀ i, ContDiff ℝ 1 (b i))
    (hξ : ContDiff ℝ ∞ ξ) (hsol : ∀ z, Vortex.equation ξ z = 0)
    (hframe : Tendsto (fun z ↦ Vortex.sectionValue ξ z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹)
      (cocompact ℂ) (𝓝 1))
    {D : Multiset ℂ} (hD : IsZeroMultiplicity (Vortex.sectionValue ξ) (D.count ·)) {g : V → ℂ}
    (hg : ContDiff ℝ 2 g) (hg₁ : ∀ y, ‖g y‖ = 1) (hχ : ContDiff ℝ 1 χ) (hχ₀ : χ =ᶠ[𝓝 0] 0)
    (hχm : Monotone χ) {c₀ : ℝ} (hc₀ : c₀ < 1) (hχ₁ : EqOn χ 1 (Ioi c₀))
    (hconvb : ∀ k ≤ 1, TendstoLocallyUniformly (fun i ↦ iteratedFDeriv ℝ k (b i))
      (iteratedFDeriv ℝ k (normalConnection e ξ - phaseForm g)) l)
    (hconvF : ∀ k ≤ 1, TendstoLocallyUniformly (fun i ↦ iteratedFDeriv ℝ k (F i))
      (iteratedFDeriv ℝ k fun z ↦ ![g z * Vortex.sectionValue ξ (normalCoord e z), 0]) l)
    {c : V} (hc : normalCoord e c = 0) {L : ℂ →L[ℝ] V} (hL : ∀ w, normalCoord e (L w) = w)
    {ε : ι → ℝ} (hε : ∀ i, 0 < ε i) (hε₀ : Tendsto ε l (𝓝 0)) {K : ℝ}
    (hvac : ∀ᶠ i in l, ∀ w : ℂ, K < ‖w‖ → ε i * ‖w‖ ≤ R → c₀ < ‖F i (c + L w) 0‖ ^ 2) :
    Tendsto (fun i ↦ ∫ W, ‖(newtonPolynomial (fun k ↦
      ∫ W, W ^ k ∂posSliceMeasure
          (sliceDensity χ (b i) (fun z ↦ F i z 0) fun W ↦ c + L ((ε i)⁻¹ • W)) R -
        ∫ W, W ^ k ∂negSliceMeasure
          (sliceDensity χ (b i) (fun z ↦ F i z 0) fun W ↦ c + L ((ε i)⁻¹ • W)) R) m).eval W‖ ^ 2
      ∂posSliceMeasure (sliceDensity χ (b i) (fun z ↦ F i z 0) fun W ↦ c + L ((ε i)⁻¹ • W)) R)
      l (𝓝 0) := by
  set F₀ : V → Fin 2 → ℂ := fun z ↦ ![g z * Vortex.sectionValue ξ (normalCoord e z), 0]
  have hF₀ : ContDiff ℝ 2 F₀ := by
    refine contDiff_pi.2 fun j ↦ ?_
    fin_cases j
    · exact hg.mul ((Vortex.contDiff_sectionValue_of_contDiff (hξ.of_le (by simp))).comp
        (normalCoord e).contDiff)
    · exact contDiff_const
  have hα₀ : g * (Vortex.sectionValue ξ ∘ normalCoord e) = fun z ↦ F₀ z 0 :=
    funext fun z ↦ by simp [F₀]
  -- The first coefficient, and its derivative (by `fderiv_apply`), are images of `F` and `DF`
  -- under linear maps; the derivative is the first iterated derivative, curried, and `d` is
  -- linear in the derivative.
  have hext (f : V → V [⋀^Fin 1]→L[ℝ] ℝ) :
      extDeriv f = alternatizeUncurryFinCLM ℝ V ℝ ∘ fderiv ℝ f :=
    funext fun _ ↦ (alternatizeUncurryFinCLM_apply _).symm
  refine tendsto_integral_norm_eval_newtonPolynomial_sq_posSliceMeasure_of_normalConnection m hR
    (fun i ↦ contDiff_pi.1 (hF i) 0) hb hξ hsol hframe hD hg hg₁ hχ hχ₀ hχm hc₀ hχ₁ ?_ ?_
    (tendstoLocallyUniformly_iteratedFDeriv_zero_iff.1 (hconvb 0 zero_le_one)) ?_ hc hL hε hε₀ hvac
  · rw [hα₀]
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℂ) 0).uniformContinuous
      |>.comp_tendstoLocallyUniformly
        (tendstoLocallyUniformly_iteratedFDeriv_zero_iff.1 (hconvF 0 zero_le_one))
  · rw [hα₀, funext fun z ↦ fderiv_apply ((hF₀.differentiable two_ne_zero) z) 0]
    simp only [fun i ↦ funext fun z ↦ fderiv_apply (((hF i).differentiable two_ne_zero) z) 0,
      fderiv_eq_continuousMultilinearCurryFin1_comp]
    exact (ContinuousLinearMap.compL ℝ V (Fin 2 → ℂ) ℂ
      (ContinuousLinearMap.proj 0)).uniformContinuous.comp_tendstoLocallyUniformly <|
        (continuousMultilinearCurryFin1 ℝ V _).isometry.uniformContinuous
          |>.comp_tendstoLocallyUniformly (hconvF 1 le_rfl)
  · simp only [hext, fderiv_eq_continuousMultilinearCurryFin1_comp]
    exact (alternatizeUncurryFinCLM ℝ V ℝ).uniformContinuous.comp_tendstoLocallyUniformly <|
      (continuousMultilinearCurryFin1 ℝ V _).isometry.uniformContinuous
        |>.comp_tendstoLocallyUniformly (hconvb 1 le_rfl)

/-! ### Confined blow-ups -/

section Classification

variable [Fact (finrank ℝ V = 4)]

-- The dimension `Fact` makes the oriented four-space finite-dimensional.
attribute [local instance] finiteDimensional_of_finrank_four

variable {J : AlmostComplexStructure V} {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  (hkl : 2 + 2 = finrank ℝ V) (he : e.toBasis.orientation = o) (h₀ : J (e 0) = e 1)
  (h₂₃ : J (e 2) = e 3) (hQ : ∀ v, Q v = -‖v‖ ^ 2)
  (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2)
  (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)) {u₀ : positiveHalfSpinors o ρ}
  (hu₀ : cliffordProjection o ρ J.kahlerForm u₀ = u₀) (hu₀₁ : ‖u₀‖ = 1)

include hkl he h₀ h₂₃ hQ h₂ hρ hu₀ hu₀₁ in
/-- **The Newton variance of the slices of confined blow-ups tends to zero.** Let
`(b n, α n u₀ + β n v₀)` be solutions at parameters `r n → ∞` with scales `h n`, blown up about
points `x n`, under the hypotheses of the classification of confined blow-ups
`exists_strictMono_vortex_tendstoLocallyUniformly_radialGauge_rescale`, and let `χ` be a
nondecreasing `C¹` cutoff vanishing near `0` and equal to `1` on `(c₀, ∞)`, `c₀ < 1`. Then there
are a subsequence `φ` and a smooth framed plane vortex `ξ` of degree `card s`, vanishing exactly
at the points of `s` with their multiplicities, such that the following holds for every normal disc
`w ↦ c + L w` (`z(c) = 0`, `z(L w) = w`) of `V`, positive scales `ε n → 0` and `R > 0`. If,
eventually, `|α (φ n)|² > c₀` on the blown-up disc `w ↦ x (φ n) + h (φ n) • (c + L w)` outside
the radius `K'`, as far as the radius `R / ε n`, then the Newton variance of degree `card s` of the
slices of `(b (φ n), α (φ n))` along the discs `W ↦ x (φ n) + h (φ n) • (c + L (ε n⁻¹ • W))` on
the closed disc of radius `R` tends to zero. -/
theorem exists_strictMono_vortex_tendsto_integral_norm_eval_newtonPolynomial_sq_posSliceMeasure
    (v₀ : positiveHalfSpinors o ρ) {h r : ℕ → ℝ} {x : ℕ → V}
    {b : ℕ → V → V [⋀^Fin 1]→L[ℝ] ℝ} {α β : ℕ → V → ℂ} {η : ℕ → V → ⋀[ℝ]^2 V} {K C K₀ : ℝ}
    (hh : ∀ n, 0 < h n) (hrh : ∀ n, h n ^ 2 * r n = 1 / 2) (hr : Tendsto r atTop atTop)
    (hb : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (b n)) (hα : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (α n))
    (hβ : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (β n))
    (hD : ∀ y, ∀ᶠ n in atTop, ∑ i,
      (covariantDeriv (b n) (α n) (x n + h n • y) (e i) • ρ (ι Q (e i)) (u₀ : W) +
        covariantDeriv (b n) (β n) (x n + h n • y) (e i) • ρ (ι Q (e i)) (v₀ : W)) = 0)
    (hF : ∀ y, ∀ᶠ n in atTop,
      (alternatingFormEquiv V 2).symm (-extDeriv (b n) (x n + h n • y)) +
          o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv (b n) (x n + h n • y))) =
        (r n / 4) • J.kahlerForm - (quadraticTwoForm o ρ hkl (((√(r n) : ℝ) : ℂ) •
          (α n (x n + h n • y) • u₀ + β n (x n + h n • y) • v₀)) : ⋀[ℝ]^2 V) -
          η n (x n + h n • y))
    (hη : ∀ y, Tendsto (fun n ↦ h n ^ 2 • η n (x n + h n • y)) atTop (𝓝 0))
    (hFb : ∀ R m, ∃ A, ∀ n, ∀ z ∈ ball (0 : V) R,
      ‖iteratedFDeriv ℝ m (extDeriv fun z ↦ h n • b n (x n + h n • z)) z‖ ≤ A)
    (hcovα : ∀ R m, ∃ A, ∀ n, ∀ z ∈ ball (0 : V) R,
      ‖iteratedCovariantDeriv (fun z ↦ h n • b n (x n + h n • z))
        (fun z ↦ α n (x n + h n • z)) m z‖ ≤ A)
    (hcovβ : ∀ R m, ∃ A, ∀ n, ∀ z ∈ ball (0 : V) R,
      ‖iteratedCovariantDeriv (fun z ↦ h n • b n (x n + h n • z))
        (fun z ↦ β n (x n + h n • z)) m z‖ ≤ A)
    (hα₁ : ∀ y, ∀ᶠ n in atTop, ‖α n (x n + h n • y)‖ ^ 2 ≤ 1 + K / r n)
    (hβ₁ : ∀ y, ∀ᶠ n in atTop, ‖β n (x n + h n • y)‖ ^ 2 ≤ K / r n)
    (hcurv : ∀ y, ∀ᶠ n in atTop, ‖extDeriv (b n) (x n + h n • y)‖ ≤ C * r n)
    (hloc : ∀ σ < 1, ∃ L, ∀ R, ∀ᶠ n in atTop, ∀ y ∈ ball (x n) (R * h n),
      ‖α n y‖ ^ 2 ≤ σ → ∃ w, α n w = 0 ∧ dist y w ≤ L * h n)
    (hconf : ∀ R, ∀ᶠ n in atTop, ∀ w ∈ ball (x n) (R * h n), α n w = 0 →
      ‖normalCoord e (w - x n)‖ ≤ K₀ * h n)
    (hχ : ContDiff ℝ 1 χ) (hχ₀ : χ =ᶠ[𝓝 0] 0) (hχm : Monotone χ) {c₀ : ℝ} (hc₀ : c₀ < 1)
    (hχ₁ : EqOn χ 1 (Ioi c₀)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ s : Multiset ℂ, ∃ ξ : ℂ → EuclideanSpace ℝ (Fin 4),
      ContDiff ℝ ∞ ξ ∧ (∀ z, Vortex.equation ξ z = 0) ∧
      Tendsto (fun z ↦ Vortex.sectionValue ξ z * ((z / (‖z‖ : ℂ)) ^ Multiset.card s)⁻¹)
        (cocompact ℂ) (𝓝 1) ∧
      IsZeroMultiplicity (Vortex.sectionValue ξ) (fun z ↦ s.count z) ∧
      ∀ (c : V) (L : ℂ →L[ℝ] V), normalCoord e c = 0 → (∀ w, normalCoord e (L w) = w) →
      ∀ ε : ℕ → ℝ, (∀ n, 0 < ε n) → Tendsto ε atTop (𝓝 0) → ∀ R : ℝ, 0 < R → ∀ K' : ℝ,
      (∀ᶠ n in atTop, ∀ w : ℂ, K' < ‖w‖ → ε n * ‖w‖ ≤ R →
        c₀ < ‖α (φ n) (x (φ n) + h (φ n) • (c + L w))‖ ^ 2) →
      Tendsto (fun n ↦ ∫ W, ‖(newtonPolynomial (fun k ↦
        ∫ W, W ^ k ∂posSliceMeasure (sliceDensity χ (b (φ n)) (α (φ n))
            fun W ↦ x (φ n) + h (φ n) • (c + L ((ε n)⁻¹ • W))) R -
          ∫ W, W ^ k ∂negSliceMeasure (sliceDensity χ (b (φ n)) (α (φ n))
            fun W ↦ x (φ n) + h (φ n) • (c + L ((ε n)⁻¹ • W))) R)
          (Multiset.card s)).eval W‖ ^ 2
        ∂posSliceMeasure (sliceDensity χ (b (φ n)) (α (φ n))
          fun W ↦ x (φ n) + h (φ n) • (c + L ((ε n)⁻¹ • W))) R) atTop (𝓝 0) := by
  obtain ⟨φ, hφ, s, ξ, hξ, hsol, hframe, hzero, g, hg, hg₁, hconvb, hconvα⟩ :=
    exists_strictMono_vortex_tendstoLocallyUniformly_radialGauge_rescale hkl he h₀ h₂₃ hQ h₂ hρ
      hu₀ hu₀₁ v₀ hh hrh hr hb hα hβ hD hF hη hFb hcovα hcovβ hα₁ hβ₁ hcurv hloc hconf
  refine ⟨φ, hφ, s, ξ, hξ, hsol, hframe, hzero, fun c L hc hL ε hε hε₀ R hR K' hvac ↦ ?_⟩
  -- The blown-up fields of the subsequence, and their transforms in radial gauge.
  set B : ℕ → V → V [⋀^Fin 1]→L[ℝ] ℝ := fun n z ↦ h (φ n) • b (φ n) (x (φ n) + h (φ n) • z)
  set A : ℕ → V → ℂ := fun n z ↦ α (φ n) (x (φ n) + h (φ n) • z)
  have hf (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) fun z : V ↦ x (φ n) + h (φ n) • z :=
    contDiff_const.add (contDiff_const_smul _)
  have hB (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (B n) := ((hb (φ n)).comp (hf n)).const_smul (h (φ n))
  have hA (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (A n) := (hα (φ n)).comp (hf n)
  have hu (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (radialGauge 0 (B n)) := contDiff_radialGauge 0 (hB n)
  set F : ℕ → V → Fin 2 → ℂ := fun n z j ↦
    radialGauge 0 (B n) z * ![α (φ n), β (φ n)] j (x (φ n) + h (φ n) • z)
  have hFc (n : ℕ) : ContDiff ℝ 2 (F n) := by
    refine contDiff_pi.2 fun j ↦ ?_
    fin_cases j
    · exact ((hu n).mul (hA n)).of_le (by simp)
    · exact ((hu n).mul ((hβ (φ n)).comp (hf n))).of_le (by simp)
  -- The sections of the subsequence stay in the vacuum on the normal disc.
  have hvac' : ∀ᶠ n in atTop, ∀ w : ℂ, K' < ‖w‖ → ε n * ‖w‖ ≤ R →
      c₀ < ‖F n (c + L w) 0‖ ^ 2 :=
    hvac.mono fun n hn w hw hwR ↦ by simpa [F, norm_radialGauge] using hn w hw hwR
  have hlim := tendsto_integral_norm_eval_newtonPolynomial_sq_posSliceMeasure_of_iteratedFDeriv
    (Multiset.card s) hR hFc
    (fun n ↦ (contDiff_radialConnection (r := ⊤) 0 ((hB n).of_le (by simp))).of_le (by simp)) hξ
    hsol hframe hzero (hg.of_le (by simp)) hg₁ hχ hχ₀ hχm hc₀ hχ₁ (fun k _ ↦ hconvb k)
    (fun k _ ↦ hconvα k) hc hL hε hε₀ hvac'
  -- In radial gauge the blown-up fields have the slices of the solutions on the blown-up discs.
  have hslice (n : ℕ) : sliceDensity χ (radialConnection 0 (B n)) (fun z ↦ F n z 0)
      (fun W ↦ c + L ((ε n)⁻¹ • W)) =
        sliceDensity χ (b (φ n)) (α (φ n)) fun W ↦ x (φ n) + h (φ n) • (c + L ((ε n)⁻¹ • W)) := by
    have hFA : (fun z ↦ F n z 0) = radialGauge 0 (B n) * A n := funext fun z ↦ by simp [F, A]
    rw [hFA, ← sub_phaseForm_radialGauge 0 ((hB n).of_le (by simp)),
      sliceDensity_sub_phaseForm_mul (norm_radialGauge 0 (B n)) ((hu n).of_le (by simp))
        ((hA n).differentiable (by simp)) ((hB n).differentiable (by simp)) hχ₀.self_of_nhds]
    exact sliceDensity_rescale ((hα _).of_le (by simp)) ((hb _).of_le (by simp)) hχ hχ₀ _ _
      (((contDiff_const.add (L.contDiff.comp (contDiff_const_smul _))).differentiable
        one_ne_zero : Differentiable ℝ fun W : ℂ ↦ c + L ((ε n)⁻¹ • W)))
  simpa only [hslice] using hlim

include hkl he h₀ h₂₃ hQ h₂ hρ hu₀ hu₀₁ in
/-- **The Newton variance of the slices of confined blow-ups tends to zero, from localization and
confinement on balls.** Let `(b n, α n u₀ + β n v₀)` be solutions at parameters `r n → ∞` with
scales `h n`, blown up about points `x n`, satisfying the hypotheses of
`exists_strictMono_vortex_tendsto_integral_norm_eval_newtonPolynomial_sq_posSliceMeasure` except
localization and confinement, which are required on balls of radii `δ n` about `x n`, large
compared with the scales: `δ n / h n → ∞`. That is, for every `σ < 1` there is `M` such that, for
all large `n`, every point of the ball with `|α n|² ≤ σ` lies within distance `M h n` of a zero of
`α n`, and every zero of `α n` in the ball lies within normal distance `K₀ h n` of `x n`. The radii
may shrink, so the zeros need only be confined near `x n`. Then there are a subsequence `φ` and a
smooth framed plane vortex `ξ` of degree `card s`, vanishing exactly at the points of `s` with
their multiplicities, such that, for every normal disc `w ↦ c + L w` (`z(c) = 0`, `z(L w) = w`),
every `R > 0` and all positive scales `ε n → 0` with `ε n δ (φ n) / h (φ n) → ∞`, the Newton
variance of degree `card s` of the slices of `(b (φ n), α (φ n))` along the discs
`W ↦ x (φ n) + h (φ n) • (c + L (ε n⁻¹ • W))` on the closed disc of radius `R` tends to zero. The
last condition says that these discs, of radius `h (φ n) R / ε n`, are small compared with the
balls. -/
theorem
    exists_strictMono_vortex_tendsto_integral_norm_eval_newtonPolynomial_sq_posSliceMeasure_of_ball
    (v₀ : positiveHalfSpinors o ρ) {h r : ℕ → ℝ} {x : ℕ → V}
    {b : ℕ → V → V [⋀^Fin 1]→L[ℝ] ℝ} {α β : ℕ → V → ℂ} {η : ℕ → V → ⋀[ℝ]^2 V} {K C K₀ : ℝ}
    {δ : ℕ → ℝ} (hh : ∀ n, 0 < h n) (hrh : ∀ n, h n ^ 2 * r n = 1 / 2) (hr : Tendsto r atTop atTop)
    (hb : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (b n)) (hα : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (α n))
    (hβ : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (β n))
    (hD : ∀ y, ∀ᶠ n in atTop, ∑ i,
      (covariantDeriv (b n) (α n) (x n + h n • y) (e i) • ρ (ι Q (e i)) (u₀ : W) +
        covariantDeriv (b n) (β n) (x n + h n • y) (e i) • ρ (ι Q (e i)) (v₀ : W)) = 0)
    (hF : ∀ y, ∀ᶠ n in atTop,
      (alternatingFormEquiv V 2).symm (-extDeriv (b n) (x n + h n • y)) +
          o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv (b n) (x n + h n • y))) =
        (r n / 4) • J.kahlerForm - (quadraticTwoForm o ρ hkl (((√(r n) : ℝ) : ℂ) •
          (α n (x n + h n • y) • u₀ + β n (x n + h n • y) • v₀)) : ⋀[ℝ]^2 V) -
          η n (x n + h n • y))
    (hη : ∀ y, Tendsto (fun n ↦ h n ^ 2 • η n (x n + h n • y)) atTop (𝓝 0))
    (hFb : ∀ R m, ∃ A, ∀ n, ∀ z ∈ ball (0 : V) R,
      ‖iteratedFDeriv ℝ m (extDeriv fun z ↦ h n • b n (x n + h n • z)) z‖ ≤ A)
    (hcovα : ∀ R m, ∃ A, ∀ n, ∀ z ∈ ball (0 : V) R,
      ‖iteratedCovariantDeriv (fun z ↦ h n • b n (x n + h n • z))
        (fun z ↦ α n (x n + h n • z)) m z‖ ≤ A)
    (hcovβ : ∀ R m, ∃ A, ∀ n, ∀ z ∈ ball (0 : V) R,
      ‖iteratedCovariantDeriv (fun z ↦ h n • b n (x n + h n • z))
        (fun z ↦ β n (x n + h n • z)) m z‖ ≤ A)
    (hα₁ : ∀ y, ∀ᶠ n in atTop, ‖α n (x n + h n • y)‖ ^ 2 ≤ 1 + K / r n)
    (hβ₁ : ∀ y, ∀ᶠ n in atTop, ‖β n (x n + h n • y)‖ ^ 2 ≤ K / r n)
    (hcurv : ∀ y, ∀ᶠ n in atTop, ‖extDeriv (b n) (x n + h n • y)‖ ≤ C * r n)
    (hδ : Tendsto (fun n ↦ δ n / h n) atTop atTop)
    (hloc : ∀ σ < 1, ∃ M, ∀ᶠ n in atTop, ∀ y ∈ ball (x n) (δ n),
      ‖α n y‖ ^ 2 ≤ σ → ∃ w, α n w = 0 ∧ dist y w ≤ M * h n)
    (hconf : ∀ᶠ n in atTop, ∀ w ∈ ball (x n) (δ n), α n w = 0 →
      ‖normalCoord e (w - x n)‖ ≤ K₀ * h n)
    (hχ : ContDiff ℝ 1 χ) (hχ₀ : χ =ᶠ[𝓝 0] 0) (hχm : Monotone χ) {c₀ : ℝ} (hc₀ : c₀ < 1)
    (hχ₁ : EqOn χ 1 (Ioi c₀)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ s : Multiset ℂ, ∃ ξ : ℂ → EuclideanSpace ℝ (Fin 4),
      ContDiff ℝ ∞ ξ ∧ (∀ z, Vortex.equation ξ z = 0) ∧
      Tendsto (fun z ↦ Vortex.sectionValue ξ z * ((z / (‖z‖ : ℂ)) ^ Multiset.card s)⁻¹)
        (cocompact ℂ) (𝓝 1) ∧
      IsZeroMultiplicity (Vortex.sectionValue ξ) (fun z ↦ s.count z) ∧
      ∀ (c : V) (L : ℂ →L[ℝ] V), normalCoord e c = 0 → (∀ w, normalCoord e (L w) = w) →
      ∀ ε : ℕ → ℝ, (∀ n, 0 < ε n) → Tendsto ε atTop (𝓝 0) →
      Tendsto (fun n ↦ ε n * δ (φ n) / h (φ n)) atTop atTop → ∀ R : ℝ, 0 < R →
      Tendsto (fun n ↦ ∫ W, ‖(newtonPolynomial (fun k ↦
        ∫ W, W ^ k ∂posSliceMeasure (sliceDensity χ (b (φ n)) (α (φ n))
            fun W ↦ x (φ n) + h (φ n) • (c + L ((ε n)⁻¹ • W))) R -
          ∫ W, W ^ k ∂negSliceMeasure (sliceDensity χ (b (φ n)) (α (φ n))
            fun W ↦ x (φ n) + h (φ n) • (c + L ((ε n)⁻¹ • W))) R)
          (Multiset.card s)).eval W‖ ^ 2
        ∂posSliceMeasure (sliceDensity χ (b (φ n)) (α (φ n))
          fun W ↦ x (φ n) + h (φ n) • (c + L ((ε n)⁻¹ • W))) R) atTop (𝓝 0) := by
  -- Since `δ n / h n → ∞`, the balls of radius `R h n` eventually lie in the balls of radius
  -- `δ n`, so localization and confinement hold on them.
  have hsub (R : ℝ) : ∀ᶠ n in atTop, ball (x n) (R * h n) ⊆ ball (x n) (δ n) :=
    (hδ.eventually_gt_atTop R).mono fun n hn ↦ ball_subset_ball ((lt_div_iff₀ (hh n)).1 hn).le
  obtain ⟨φ, hφ, s, ξ, hξ, hsol, hframe, hzero, H⟩ :=
    exists_strictMono_vortex_tendsto_integral_norm_eval_newtonPolynomial_sq_posSliceMeasure hkl he
      h₀ h₂₃ hQ h₂ hρ hu₀ hu₀₁ v₀ hh hrh hr hb hα hβ hD hF hη hFb hcovα hcovβ hα₁ hβ₁ hcurv
      (fun σ hσ ↦ (hloc σ hσ).imp fun _ hM R ↦ (hM.and (hsub R)).mono fun _ hn y hy ↦
        hn.1 y (hn.2 hy))
      (fun R ↦ (hconf.and (hsub R)).mono fun _ hn w hw ↦ hn.1 w (hn.2 hw)) hχ hχ₀ hχm hc₀ hχ₁
  refine ⟨φ, hφ, s, ξ, hξ, hsol, hframe, hzero, fun c L hc hL ε hε hε₀ hεδ R hR ↦ ?_⟩
  -- Localization at the threshold `c₀` and confinement give the vacuum on the blown-up normal
  -- discs, as far as the radius `R / ε n`, once these discs fit in the balls.
  obtain ⟨M, hM⟩ := hloc c₀ hc₀
  have hφt := hφ.tendsto_atTop
  have hfit : ∀ᶠ n in atTop,
      h (φ n) * ‖c‖ + ‖L‖ * (h (φ n) * (R / ε n)) + |M| * h (φ n) < δ (φ n) := by
    filter_upwards [hε₀.eventually (gt_mem_nhds one_pos),
      hεδ.eventually_gt_atTop (‖L‖ * R + (‖c‖ + |M|))] with n hε1 hn
    have hεn := hε n
    have hhn := hh (φ n)
    rw [lt_div_iff₀ hhn] at hn
    have hA : 0 ≤ h (φ n) * (‖c‖ + |M|) := by positivity
    have key : h (φ n) * ‖c‖ + ‖L‖ * (h (φ n) * (R / ε n)) + |M| * h (φ n) =
        (ε n * (h (φ n) * (‖c‖ + |M|)) + ‖L‖ * R * h (φ n)) / ε n := by
      field_simp
      ring
    rw [key, div_lt_iff₀ hεn]
    nlinarith [mul_le_mul_of_nonneg_right hε1.le hA]
  refine H c L hc hL ε hε hε₀ R hR (K₀ + M) ?_
  have hvac := eventually_forall_lt_norm_sq_add_smul_add (e := e) (R := fun n ↦ R / ε n)
    (fun n ↦ hh (φ n)) hc hL hfit (hφt.eventually hM) (hφt.eventually hconf)
  exact hvac.mono fun n hn w hw hwR ↦ hn w hw ((le_div_iff₀' (hε n)).2 hwR)

end Classification

end TauCeti.SeibergWitten
