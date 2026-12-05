/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.Holder
public import TauCeti.Analysis.InnerProductSpace.GelfandTriple
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Sobolev.Mollification.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Limit
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.Analysis.Sobolev.WeakDeriv.OperatorFactor
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity
import TauCeti.MeasureTheory.Function.Lp.Holder
import TauCeti.MeasureTheory.Function.Lp.Restriction

/-!
# A weak product rule in a Gelfand triple with a rough derivative

Let `V ↪ H ↪ V*` be a Gelfand triple, given by a continuous linear map `ι : V →L[ℝ] H` into a
real Hilbert space, and let `Ω ⊆ ℝ` be open. The mixed product rule
`TauCeti.HasWeakLineDerivOn.bilin` differentiates `t ↦ ⟪ι u t, ι w t⟫` when both `u` and `w` lie in
`L²(Ω; V)` and both derivatives lie in `L²(Ω; V*)`. This file allows the derivative of `u` to be
rougher, at the price of more integrability of `w`.

Let `X` be a second Banach space and `C` a subspace of `V × X`, which records which
elements of `V` and of `X` are "the same". Suppose that

* `u, w ∈ L²(Ω; V)`, with `ι u` essentially bounded;
* `ι.gelfandDual ∘ ι ∘ u` has the weak derivative `d + k` with `d ∈ L²(Ω; V*)`, while `k` is
  controlled only through `X`: `|k(t)(φ)| ≤ κ(t) ‖ψ‖` whenever `(φ, ψ) ∈ C`, with `κ ∈ Lᵖ(Ω)`;
* `ι.gelfandDual ∘ ι ∘ w` has the weak derivative `d' + ι.gelfandDual ∘ g` with
  `d' ∈ L²(Ω; V*)` and `g ∈ L¹(Ω; H)`;
* `(w(t), x(t)) ∈ C` for almost every `t`, with `x ∈ L^q(Ω; X)`, `1 / p + 1 / q = 1`, `q < ∞`.

Then `t ↦ ⟪ι u t, ι w t⟫` has the weak derivative `(d + k)(w) + d'(u) + ⟪g, ι u⟫` on `Ω`
(`TauCeti.HasWeakLineDerivOn.inner_of_gelfandDual_of_le_mul`), and this derivative is integrable
on `Ω` (`TauCeti.integrableOn_apply_add_of_le_mul`).

## Proof

Only `w` is mollified in time. For a compactly contained open `O ⊆ Ω` and mollifiers `ρₙ`, the
function `wₙ = ρₙ ⋆ w` is smooth with values in `V`, so the Leibniz rule with an operator-valued
factor (`TauCeti.HasWeakLineDerivOn.contDiffOn_clm_apply_deriv`), applied to the evaluation at
`wₙ(t)`, gives the weak derivative `(d + k)(wₙ) + (ρₙ ⋆ (d' + ι.gelfandDual ∘ g))(u)` of
`⟪ι u, ι wₙ⟫` on `O`. As `n → ∞`, the terms with `d`, `d'` and `g` converge in `L¹(O)` by Hölder's
inequality, as in `TauCeti.HasWeakLineDerivOn.bilin_self`. The term with `k` is the reason for `C`:
the pair `(wₙ(t), xₙ(t))`, with `xₙ = ρₙ ⋆ x`, is an average of points of `C`, so it lies in the
closure of `C`, where the bound on `k` still holds by continuity, and
`|k(t)(wₙ(t) - w(t))| ≤ κ(t) ‖xₙ(t) - x(t)‖`. The right side tends to `0` in `L¹(O)` because
`xₙ → x` in `L^q`. Closedness of weak derivatives under `L¹_loc` convergence
(`TauCeti.hasWeakLineDerivOn_of_tendsto_lintegral_enorm_sub`) then gives the rule.

For the Navier–Stokes equations, `V = H¹_σ`, `X = Lʳ`, and `C` is the set of pairs given by the
same field; `u` is the difference of a Leray–Hopf solution and a weak solution `w` in the
Prodi–Serrin class `L^q(Lʳ)`, and `k = -B(u, u)` is the convective term of the Leray–Hopf solution,
which is not in `L²((H¹_σ)*)` in dimension three.

## References

* J. Serrin, *The initial value problem for the Navier–Stokes equations*, in Nonlinear Problems,
  University of Wisconsin Press, 1963, 69–98.
* G. P. Galdi, *An introduction to the Navier–Stokes initial-boundary value problem*, in
  Fundamental Directions in Mathematical Fluid Mechanics, Birkhäuser, 2000, proof of Theorem 4.2.
-/

public section

open MeasureTheory Filter Set TopologicalSpace ContinuousLinearMap
open scoped Convolution ENNReal Topology InnerProductSpace

namespace TauCeti

/-- The Bochner integral of a function with values almost everywhere in a closed subspace lies in
that subspace. -/
private theorem integral_mem_of_ae_mem {α F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {S : Submodule ℝ F}
    (hS : IsClosed (S : Set F)) {g : α → F} (hg : ∀ᵐ x ∂μ, g x ∈ S) : ∫ x, g x ∂μ ∈ S := by
  classical
  have : CompleteSpace S := hS.completeSpace_coe
  set g' : α → S := fun x ↦ if h : g x ∈ S then ⟨g x, h⟩ else 0
  have hg' : (fun x ↦ S.subtypeₗᵢ (g' x)) =ᵐ[μ] g := by
    filter_upwards [hg] with x hx
    simp [g', hx]
  rw [← integral_congr_ae hg', S.subtypeₗᵢ.integral_comp_comm]
  exact (∫ x, g' x ∂μ).property

/-- A mollification commutes with a continuous linear map. -/
private theorem convolution_clm_apply {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (L : F →L[ℝ] G) {ρ : ℝ → ℝ} {f : ℝ → F} {t : ℝ}
    (h : ConvolutionExistsAt ρ f t (lsmul ℝ ℝ) volume) :
    (ρ ⋆[lsmul ℝ ℝ, volume] fun s ↦ L (f s)) t = L ((ρ ⋆[lsmul ℝ ℝ, volume] f) t) := by
  simp only [convolution_def, lsmul_apply, ← L.map_smul]
  exact L.integral_comp_comm h

/-- If `F n ≤ a n + (b n + (c n + e n))` almost everywhere and the integrals of `a n`, `b n`, `c n`
and `e n` tend to `0`, then so does the integral of `F n`. -/
private theorem tendsto_lintegral_of_ae_le_add {μ : Measure ℝ} {F a b c e : ℕ → ℝ → ℝ≥0∞}
    (ha : Tendsto (fun n ↦ ∫⁻ t, a n t ∂μ) atTop (𝓝 0))
    (hb : Tendsto (fun n ↦ ∫⁻ t, b n t ∂μ) atTop (𝓝 0))
    (hc : Tendsto (fun n ↦ ∫⁻ t, c n t ∂μ) atTop (𝓝 0))
    (he : Tendsto (fun n ↦ ∫⁻ t, e n t ∂μ) atTop (𝓝 0)) (ham : ∀ n, AEMeasurable (a n) μ)
    (hbm : ∀ n, AEMeasurable (b n) μ) (hcm : ∀ n, AEMeasurable (c n) μ)
    (hF : ∀ n, ∀ᵐ t ∂μ, F n t ≤ a n t + (b n t + (c n t + e n t))) :
    Tendsto (fun n ↦ ∫⁻ t, F n t ∂μ) atTop (𝓝 0) := by
  have hsum := ha.add (hb.add (hc.add he))
  simp only [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ bot_le)
    fun n ↦ (lintegral_mono_ae (hF n)).trans ?_
  rw [lintegral_add_left' (ham n), lintegral_add_left' (hbm n), lintegral_add_left' (hcm n)]

/-- Pairing a fixed function with the mollifications of another converges in `L¹(O)`, for an open
`O ⊆ Ω` of finite measure and normalized bumps whose supports shrink to `0`. The mollified function
is first extended by zero outside `Ω`. -/
private theorem tendsto_setLIntegral_enorm_bilin_convolution_sub {F G K : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] [NormedAddCommGroup K] [NormedSpace ℝ K] {p q : ℝ≥0∞}
    [ENNReal.HolderTriple p q 1] (hq : q ≠ ∞) (B : F →L[ℝ] G →L[ℝ] K)
    {Ω O : Opens ℝ} (hOμ : volume (O : Set ℝ) < ⊤) (hOΩ : (O : Set ℝ) ⊆ Ω)
    {φ : ℕ → ContDiffBump (0 : ℝ)} (hφ : Tendsto (fun n ↦ (φ n).rOut) atTop (𝓝 0)) {a : ℝ → F}
    {c : ℝ → G} (ha : MemLp a p (volume.restrict Ω)) (hc : MemLp c q (volume.restrict Ω)) :
    Tendsto (fun n ↦ ∫⁻ t in O, ‖B (a t) (((φ n).normed volume ⋆[lsmul ℝ ℝ, volume]
      (Ω : Set ℝ).indicator c) t) - B (a t) (c t)‖ₑ) atTop (𝓝 0) := by
  have : Fact (1 ≤ p) := ⟨ENNReal.HolderConjugate.one_le p q⟩
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  have hΩ : NullMeasurableSet (Ω : Set ℝ) volume := Ω.isOpen.measurableSet.nullMeasurableSet
  have hO : MeasurableSet (O : Set ℝ) := O.isOpen.measurableSet
  have hA := (memLp_indicator_iff_restrict hΩ).2 ha
  have hC := (memLp_indicator_iff_restrict hΩ).2 hc
  refine (tendsto_setLIntegral_enorm_bilin_sub (r := 1) B hOμ tendsto_const_nhds
    (tendsto_normedBumpLp hq hφ (hC.toLp _)) (fun _ ↦ hA.coeFn_toLp)
    (hA.coeFn_toLp_indicator_restrict hO hOΩ) (fun n ↦ normedBumpLp_ae_eq_convolution hq (φ n) hC)
    (hC.coeFn_toLp_indicator_restrict hO hOΩ)).congr fun n ↦
      setLIntegral_congr_fun hO fun t ht ↦ ?_
  rw [indicator_of_mem (hOΩ ht)]

/-- The integrands in `tendsto_setLIntegral_enorm_bilin_convolution_sub` are measurable. -/
private theorem aemeasurable_enorm_bilin_convolution_sub {F G K : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup K] [NormedSpace ℝ K] {p q : ℝ≥0∞} [Fact (1 ≤ q)]
    (B : F →L[ℝ] G →L[ℝ] K) {Ω O : Opens ℝ} (hOΩ : (O : Set ℝ) ⊆ Ω) {a : ℝ → F} {c : ℝ → G}
    (ha : MemLp a p (volume.restrict Ω)) (hc : MemLp c q (volume.restrict Ω))
    (φ : ContDiffBump (0 : ℝ)) :
    AEMeasurable (fun t ↦ ‖B (a t) ((φ.normed volume ⋆[lsmul ℝ ℝ, volume]
      (Ω : Set ℝ).indicator c) t) - B (a t) (c t)‖ₑ) (volume.restrict O) := by
  have hle : volume.restrict (O : Set ℝ) ≤ volume.restrict Ω := Measure.restrict_mono hOΩ le_rfl
  have hcl := ((memLp_indicator_iff_restrict Ω.isOpen.measurableSet.nullMeasurableSet).2
    hc).locallyIntegrable (Fact.out : 1 ≤ q)
  have haO := ha.aestronglyMeasurable.mono_measure hle
  exact ((B.aestronglyMeasurable_comp₂ haO
    ((φ.hasCompactSupport_normed (μ := volume)).continuous_convolution_left _
      φ.continuous_normed hcl).aestronglyMeasurable).sub
    (B.aestronglyMeasurable_comp₂ haO (hc.aestronglyMeasurable.mono_measure hle))).eNorm

variable {V H X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- If a pair of functions `(W, Y)` takes values almost everywhere in a closed subspace `C` of
`V × X`, then so does the pair of mollifications `(ρ ⋆ W, ρ ⋆ Y)`, at every point. -/
private theorem convolution_mem [CompleteSpace V] [CompleteSpace X] {C : Submodule ℝ (V × X)}
    (hC : IsClosed (C : Set (V × X))) {W : ℝ → V} {Y : ℝ → X} (hWY : ∀ᵐ s, (W s, Y s) ∈ C)
    (hW : LocallyIntegrable W) (hY : LocallyIntegrable Y) {ρ : ℝ → ℝ} (hρ : Continuous ρ)
    (hρc : HasCompactSupport ρ) (t : ℝ) :
    ((ρ ⋆[lsmul ℝ ℝ, volume] W) t, (ρ ⋆[lsmul ℝ ℝ, volume] Y) t) ∈ C := by
  rw [convolution_def, convolution_def,
    ← integral_pair (hρc.convolutionExists_left (lsmul ℝ ℝ) hρ hW t)
      (hρc.convolutionExists_left (lsmul ℝ ℝ) hρ hY t)]
  refine integral_mem_of_ae_mem hC ?_
  filter_upwards [(quasiMeasurePreserving_sub_left_of_right_invariant volume t).ae hWY] with s hs
  simpa only [lsmul_apply, Prod.smul_mk] using C.smul_mem (ρ s) hs

/-- The pointwise bound behind the convergence of the derivatives: the error splits into four
parts, and the part with the rough functional `k` is controlled through `C`. -/
private theorem enorm_add_apply_sub_le {C : Submodule ℝ (V × X)} {a k b b' : StrongDual ℝ V}
    {v v' u : V} {y y' : X} {c : ℝ} {g g' h : H} (hC : (v - v', y - y') ∈ C)
    (hk : ∀ z ∈ C, ‖k z.1‖ ≤ c * ‖z.2‖) :
    ‖(a + k) v + (b u + ⟪g, h⟫_ℝ) - ((a + k) v' + (b' u + ⟪g', h⟫_ℝ))‖ₑ ≤
      ‖a v - a v'‖ₑ + (‖c • y - c • y'‖ₑ + (‖b u - b' u‖ₑ + ‖⟪h, g⟫_ℝ - ⟪h, g'⟫_ℝ‖ₑ)) := by
  have hkz : ‖k v - k v'‖ₑ ≤ ‖c • y - c • y'‖ₑ := by
    rw [← map_sub]
    refine eNorm_le_iff_norm_le.2 ((hk _ hC).trans ?_)
    rw [← smul_sub, norm_smul, Real.norm_eq_abs]
    gcongr
    exact le_abs_self _
  have hsplit : (a + k) v + (b u + ⟪g, h⟫_ℝ) - ((a + k) v' + (b' u + ⟪g', h⟫_ℝ)) =
      (a v - a v') + ((k v - k v') + ((b u - b' u) + (⟪h, g⟫_ℝ - ⟪h, g'⟫_ℝ))) := by
    rw [real_inner_comm h g, real_inner_comm h g']
    simp only [add_apply]
    ring
  rw [hsplit]
  exact (eNorm_add_le _ _).trans (add_le_add le_rfl ((eNorm_add_le _ _).trans
    (add_le_add hkz (eNorm_add_le _ _))))

variable {ι : V →L[ℝ] H} {Ω : Opens ℝ} {C : Submodule ℝ (V × X)} {p q : ℝ≥0∞}
  [ENNReal.HolderTriple p q 1]
  {u w : ℝ → V} {d k d' : ℝ → StrongDual ℝ V} {g : ℝ → H} {x : ℝ → X} {κ : ℝ → ℝ}

/-- The rough part `k` of the derivative of `u` is measurable, since `d + k` and `d` are. -/
private theorem aestronglyMeasurable_of_hasWeakLineDerivOn
    (hu : HasWeakLineDerivOn volume Ω (fun t ↦ ι.gelfandDual (ι (u t))) (fun t ↦ d t + k t) 1)
    (hd : MemLp d 2 (volume.restrict Ω)) : AEStronglyMeasurable k (volume.restrict Ω) :=
  (hu.locallyIntegrableOn_deriv.aestronglyMeasurable.sub hd.aestronglyMeasurable).congr
    (.of_forall fun t ↦ by simp)

/-- **The derivative in the product rule with a rough factor is integrable.** In the setting of
`TauCeti.HasWeakLineDerivOn.inner_of_gelfandDual_of_le_mul`, the function
`(d + k)(w) + d'(u) + ⟪g, ι u⟫` is integrable on `Ω`. -/
theorem integrableOn_apply_add_of_le_mul
    (hu : HasWeakLineDerivOn volume Ω (fun t ↦ ι.gelfandDual (ι (u t))) (fun t ↦ d t + k t) 1)
    (huL : MemLp u 2 (volume.restrict Ω)) (hιu : MemLp (fun t ↦ ι (u t)) ∞ (volume.restrict Ω))
    (hwL : MemLp w 2 (volume.restrict Ω)) (hd : MemLp d 2 (volume.restrict Ω))
    (hd' : MemLp d' 2 (volume.restrict Ω)) (hg : IntegrableOn g Ω)
    (hx : MemLp x q (volume.restrict Ω)) (hκ : MemLp κ p (volume.restrict Ω))
    (hwx : ∀ᵐ t ∂volume.restrict Ω, (w t, x t) ∈ C)
    (hk : ∀ᵐ t ∂volume.restrict Ω, ∀ z ∈ C, ‖k t z.1‖ ≤ κ t * ‖z.2‖) :
    IntegrableOn (fun t ↦ (d t + k t) (w t) + (d' t (u t) + ⟪g t, ι (u t)⟫_ℝ)) Ω := by
  have hdw : IntegrableOn (fun t ↦ d t (w t)) Ω :=
    memLp_one_iff_integrable.1 ((ContinuousLinearMap.id ℝ (StrongDual ℝ V)).memLp_of_bilin 1 hd hwL)
  have hκx : Integrable (fun t ↦ κ t • x t) (volume.restrict Ω) :=
    memLp_one_iff_integrable.1 ((lsmul ℝ ℝ : ℝ →L[ℝ] X →L[ℝ] X).memLp_of_bilin 1 hκ hx)
  have hkw : IntegrableOn (fun t ↦ k t (w t)) Ω := by
    refine hκx.norm.mono' ((ContinuousLinearMap.id ℝ (StrongDual ℝ V)).aestronglyMeasurable_comp₂
      (aestronglyMeasurable_of_hasWeakLineDerivOn hu hd) hwL.aestronglyMeasurable) ?_
    filter_upwards [hwx, hk] with t hwxt hkt
    refine (hkt _ hwxt).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    gcongr
    exact le_abs_self _
  have hd'u : IntegrableOn (fun t ↦ d' t (u t)) Ω :=
    memLp_one_iff_integrable.1
      ((ContinuousLinearMap.id ℝ (StrongDual ℝ V)).memLp_of_bilin 1 hd' huL)
  have hgu : IntegrableOn (fun t ↦ ⟪g t, ι (u t)⟫_ℝ) Ω :=
    memLp_one_iff_integrable.1
      ((innerSL ℝ : H →L[ℝ] H →L[ℝ] ℝ).memLp_of_bilin 1 (memLp_one_iff_integrable.2 hg) hιu)
  exact ((hdw.add hkw).add (hd'u.add hgu)).congr (.of_forall fun t ↦ by simp)

/-- The Leibniz step for one mollification. If `W` has the weak derivative
`D' + ι.gelfandDual ∘ G` on `Ω` (in the Gelfand triple), and `O - tsupport ρ ⊆ Ω` for a
normalized bump `ρ`, then the pairing of `u` with `ρ ⋆ W` has the weak derivative
`(d + k)(ρ ⋆ W) + (ρ ⋆ D')(u) + ⟪ρ ⋆ G, ι u⟫` on `O`. -/
private theorem hasWeakLineDerivOn_inner_convolution [CompleteSpace V] [CompleteSpace H]
    {O : Opens ℝ}
    (hu : HasWeakLineDerivOn volume O (fun t ↦ ι.gelfandDual (ι (u t))) (fun t ↦ d t + k t) 1)
    {W : ℝ → V} {D' : ℝ → StrongDual ℝ V} {G : ℝ → H}
    (hind : HasWeakLineDerivOn volume Ω (fun t ↦ (ι.gelfandDual.comp ι) (W t))
      (fun t ↦ D' t + ι.gelfandDual (G t)) 1)
    (hW : LocallyIntegrable W) (hD' : LocallyIntegrable D') (hG : LocallyIntegrable G)
    (hjG : LocallyIntegrable fun s ↦ ι.gelfandDual (G s)) (φ : ContDiffBump (0 : ℝ))
    (hsupp : ∀ t ∈ (O : Set ℝ), ∀ s ∈ tsupport (φ.normed volume), t - s ∈ Ω) :
    HasWeakLineDerivOn volume O
      (fun t ↦ ⟪ι (u t), ι ((φ.normed volume ⋆[lsmul ℝ ℝ, volume] W) t)⟫_ℝ)
      (fun t ↦ (d t + k t) ((φ.normed volume ⋆[lsmul ℝ ℝ, volume] W) t) +
        ((φ.normed volume ⋆[lsmul ℝ ℝ, volume] D') t (u t) +
          ⟪(φ.normed volume ⋆[lsmul ℝ ℝ, volume] G) t, ι (u t)⟫_ℝ)) 1 := by
  set wn : ℝ → V := φ.normed volume ⋆[lsmul ℝ ℝ, volume] W
  have hwd : ContDiff ℝ 1 wn :=
    φ.hasCompactSupport_normed.contDiff_convolution_left _ (φ.contDiff_normed (n := 1)) hW
  have hΦ : ContDiff ℝ 1 fun t ↦ apply ℝ ℝ (wn t) := by
    have h := (ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := V)
      (F := StrongDual ℝ V →L[ℝ] ℝ) (n := 1) (apply ℝ ℝ)).comp hwd
    exact h
  refine ((hu.contDiffOn_clm_apply_deriv hΦ.contDiffOn).congr_ae
    (.of_forall fun t ↦ ?_)).congr_ae_deriv ?_
  · simp only [apply_apply, gelfandDual_apply]
  filter_upwards [ae_restrict_mem O.isOpen.measurableSet] with t ht
  -- The evaluation map is linear, so its composition with `wn` has derivative `wn'`.
  have hder : deriv (fun t ↦ apply ℝ ℝ (wn t)) t = apply ℝ ℝ (fderiv ℝ wn t 1) := by
    have hl := ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := V)
      (F := StrongDual ℝ V →L[ℝ] ℝ) (apply ℝ ℝ) (x := wn t)
    have h := HasFDerivAt.comp_hasDerivAt (F := V) (E := StrongDual ℝ V →L[ℝ] ℝ) t hl
      ((hwd.differentiable one_ne_zero) t).hasDerivAt
    rw [fderiv_apply_one_eq_deriv]
    exact h.deriv
  -- Mollification commutes with the weak derivative of `W`.
  have hconv := hind.convolution_eq_apply_fderiv_convolution hW φ.contDiff_normed
    φ.hasCompactSupport_normed (hsupp t ht)
  have hsplit : (φ.normed volume ⋆[lsmul ℝ ℝ, volume] fun s ↦ D' s + ι.gelfandDual (G s)) t =
      (φ.normed volume ⋆[lsmul ℝ ℝ, volume] D') t +
        ι.gelfandDual ((φ.normed volume ⋆[lsmul ℝ ℝ, volume] G) t) := by
    change (φ.normed volume ⋆[lsmul ℝ ℝ, volume] (D' + fun s ↦ ι.gelfandDual (G s))) t = _
    rw [ConvolutionExistsAt.distrib_add
      (φ.hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ) φ.continuous_normed hD' t)
      (φ.hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ) φ.continuous_normed hjG t),
      convolution_clm_apply _ (φ.hasCompactSupport_normed.convolutionExists_left
        (lsmul ℝ ℝ) φ.continuous_normed hG t)]
  have hkey := congrArg (fun L : StrongDual ℝ V ↦ L (u t)) (hsplit.symm.trans hconv)
  simp only [add_apply, gelfandDual_apply, comp_apply] at hkey
  simp only [hder, apply_apply, add_apply, gelfandDual_apply]
  rw [hkey, real_inner_comm]

/-- The convergence of the derivatives in the proof of
`TauCeti.HasWeakLineDerivOn.inner_of_gelfandDual_of_le_mul`. For an open `O ⊆ Ω` of finite measure
and normalized bumps `ρₙ` whose supports shrink to `0`, the derivatives
`(d + k)(ρₙ ⋆ w) + (ρₙ ⋆ d')(u) + ⟪ρₙ ⋆ g, ι u⟫` converge in `L¹(O)` to
`(d + k)(w) + d'(u) + ⟪g, ι u⟫`, where `w`, `d'` and `g` are extended by zero outside `Ω` before
they are mollified. The term with `k` converges because `(ρₙ ⋆ w, ρₙ ⋆ x)` lies in the closure
of `C`. -/
private theorem tendsto_setLIntegral_enorm_deriv_sub [CompleteSpace V] [CompleteSpace H]
    [CompleteSpace X] (hq : q ≠ ∞)
    {O : Opens ℝ} (hOμ : volume (O : Set ℝ) < ⊤) (hOΩ : (O : Set ℝ) ⊆ Ω)
    {φ : ℕ → ContDiffBump (0 : ℝ)} (hφ : Tendsto (fun n ↦ (φ n).rOut) atTop (𝓝 0))
    (huL : MemLp u 2 (volume.restrict Ω)) (hιu : MemLp (fun t ↦ ι (u t)) ∞ (volume.restrict Ω))
    (hwL : MemLp w 2 (volume.restrict Ω)) (hd : MemLp d 2 (volume.restrict Ω))
    (hd' : MemLp d' 2 (volume.restrict Ω)) (hg : IntegrableOn g Ω)
    (hx : MemLp x q (volume.restrict Ω)) (hκ : MemLp κ p (volume.restrict Ω))
    (hwx : ∀ᵐ t ∂volume.restrict Ω, (w t, x t) ∈ C)
    (hk : ∀ᵐ t ∂volume.restrict Ω, ∀ z ∈ C, ‖k t z.1‖ ≤ κ t * ‖z.2‖) :
    Tendsto (fun n ↦ ∫⁻ t in O, ‖(d t + k t) (((φ n).normed volume ⋆[lsmul ℝ ℝ, volume]
        (Ω : Set ℝ).indicator w) t) + (((φ n).normed volume ⋆[lsmul ℝ ℝ, volume]
          (Ω : Set ℝ).indicator d') t (u t) + ⟪((φ n).normed volume ⋆[lsmul ℝ ℝ, volume]
            (Ω : Set ℝ).indicator g) t, ι (u t)⟫_ℝ) -
        ((d t + k t) (w t) + (d' t (u t) + ⟪g t, ι (u t)⟫_ℝ))‖ₑ) atTop (𝓝 0) := by
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  -- The bound on `k` persists on the closure of `C`, by continuity.
  have hk' : ∀ᵐ t ∂volume.restrict Ω, ∀ z ∈ C.topologicalClosure, ‖k t z.1‖ ≤ κ t * ‖z.2‖ := by
    filter_upwards [hk] with t ht z hz
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hz
    have hcl : IsClosed {z : V × X | ‖k t z.1‖ ≤ κ t * ‖z.2‖} :=
      isClosed_le ((k t).continuous.comp continuous_fst).norm
        (continuous_const.mul continuous_snd.norm)
    exact closure_minimal (show (C : Set (V × X)) ⊆ {z | ‖k t z.1‖ ≤ κ t * ‖z.2‖} from ht) hcl hz
  have hΩ : NullMeasurableSet (Ω : Set ℝ) volume := Ω.isOpen.measurableSet.nullMeasurableSet
  have hWl : LocallyIntegrable ((Ω : Set ℝ).indicator w) :=
    ((memLp_indicator_iff_restrict hΩ).2 hwL).locallyIntegrable one_le_two
  have hYl : LocallyIntegrable ((Ω : Set ℝ).indicator x) :=
    ((memLp_indicator_iff_restrict hΩ).2 hx).locallyIntegrable Fact.out
  -- The pair `(w, x)`, extended by zero, takes its values in `C` or at `0`.
  have hWY : ∀ᵐ s, ((Ω : Set ℝ).indicator w s, (Ω : Set ℝ).indicator x s) ∈
      C.topologicalClosure := by
    filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).1 hwx] with s hs
    by_cases hsΩ : s ∈ (Ω : Set ℝ)
    · simpa [hsΩ] using C.le_topologicalClosure (hs hsΩ)
    · simp only [indicator_of_notMem hsΩ]
      exact zero_mem _
  -- The four parts of the error converge, by Hölder's inequality.
  refine tendsto_lintegral_of_ae_le_add
    (tendsto_setLIntegral_enorm_bilin_convolution_sub ENNReal.ofNat_ne_top
      (.id ℝ (StrongDual ℝ V)) hOμ hOΩ hφ hd hwL)
    (tendsto_setLIntegral_enorm_bilin_convolution_sub hq (lsmul ℝ ℝ : ℝ →L[ℝ] X →L[ℝ] X) hOμ hOΩ
      hφ hκ hx)
    (tendsto_setLIntegral_enorm_bilin_convolution_sub ENNReal.ofNat_ne_top
      (apply ℝ ℝ : V →L[ℝ] StrongDual ℝ V →L[ℝ] ℝ) hOμ hOΩ hφ huL hd')
    (tendsto_setLIntegral_enorm_bilin_convolution_sub ENNReal.one_ne_top
      (innerSL ℝ : H →L[ℝ] H →L[ℝ] ℝ) hOμ hOΩ hφ hιu (memLp_one_iff_integrable.2 hg))
    (fun n ↦ aemeasurable_enorm_bilin_convolution_sub _ hOΩ hd hwL (φ n))
    (fun n ↦ aemeasurable_enorm_bilin_convolution_sub _ hOΩ hκ hx (φ n))
    (fun n ↦ aemeasurable_enorm_bilin_convolution_sub _ hOΩ huL hd' (φ n)) fun n ↦ ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hOΩ hwx,
    ae_restrict_of_ae_restrict_of_subset hOΩ hk'] with t hwxt hkt
  simp only [id_apply, lsmul_apply, apply_apply]
  refine enorm_add_apply_sub_le ?_ hkt
  simpa only [Prod.mk_sub_mk] using C.topologicalClosure.sub_mem
    (convolution_mem C.isClosed_topologicalClosure hWY hWl hYl
      ((φ n).continuous_normed (μ := volume)) (φ n).hasCompactSupport_normed t)
    (C.le_topologicalClosure hwxt)

/-- **A weak product rule in a Gelfand triple with a rough derivative.** Let `ι : V →L[ℝ] H` with
`H` a Hilbert space, let `Ω ⊆ ℝ` be open, and let `C` be a subspace of `V × X` for a Banach space
`X`. Let `u, w ∈ L²(Ω; V)` with `ι u` essentially bounded, and suppose that

* `t ↦ ι.gelfandDual (ι (u t))` has the weak derivative `d + k` on `Ω`, with `d ∈ L²(Ω; V*)` and
  `|k(t)(φ)| ≤ κ(t) ‖ψ‖` for `(φ, ψ) ∈ C` and almost every `t`, where `κ ∈ Lᵖ(Ω)`;
* `t ↦ ι.gelfandDual (ι (w t))` has the weak derivative `d' + ι.gelfandDual ∘ g` on `Ω`, with
  `d' ∈ L²(Ω; V*)` and `g ∈ L¹(Ω; H)`;
* `(w(t), x(t)) ∈ C` for almost every `t`, where `x ∈ L^q(Ω; X)`, `1 / p + 1 / q = 1` and
  `q < ∞`.

Then `t ↦ ⟪ι u t, ι w t⟫` has the weak derivative `(d + k)(w) + d'(u) + ⟪g, ι u⟫` on `Ω`. No
integrability of `k` in `V*` beyond local integrability of `d + k` is assumed; its pairing with `w`
is integrable because of the bound through `X`. -/
theorem HasWeakLineDerivOn.inner_of_gelfandDual_of_le_mul [CompleteSpace V] [CompleteSpace H]
    [CompleteSpace X] (hq : q ≠ ∞)
    (hu : HasWeakLineDerivOn volume Ω (fun t ↦ ι.gelfandDual (ι (u t))) (fun t ↦ d t + k t) 1)
    (hw : HasWeakLineDerivOn volume Ω (fun t ↦ ι.gelfandDual (ι (w t)))
      (fun t ↦ d' t + ι.gelfandDual (g t)) 1)
    (huL : MemLp u 2 (volume.restrict Ω)) (hιu : MemLp (fun t ↦ ι (u t)) ∞ (volume.restrict Ω))
    (hwL : MemLp w 2 (volume.restrict Ω)) (hd : MemLp d 2 (volume.restrict Ω))
    (hd' : MemLp d' 2 (volume.restrict Ω)) (hg : IntegrableOn g Ω)
    (hx : MemLp x q (volume.restrict Ω)) (hκ : MemLp κ p (volume.restrict Ω))
    (hwx : ∀ᵐ t ∂volume.restrict Ω, (w t, x t) ∈ C)
    (hk : ∀ᵐ t ∂volume.restrict Ω, ∀ z ∈ C, ‖k t z.1‖ ≤ κ t * ‖z.2‖) :
    HasWeakLineDerivOn volume Ω (fun t ↦ ⟪ι (u t), ι (w t)⟫_ℝ)
      (fun t ↦ (d t + k t) (w t) + (d' t (u t) + ⟪g t, ι (u t)⟫_ℝ)) 1 := by
  have hΩ : NullMeasurableSet (Ω : Set ℝ) volume := Ω.isOpen.measurableSet.nullMeasurableSet
  have hlim : IntegrableOn (fun t ↦ ⟪ι (u t), ι (w t)⟫_ℝ) Ω :=
    (memLp_one_iff_integrable.1 ((ι.gelfandDual.comp ι).memLp_of_bilin 1 huL hwL)).congr
      (.of_forall fun t ↦ by simp)
  have hlim' := integrableOn_apply_add_of_le_mul hu huL hιu hwL hd hd' hg hx hκ hwx hk
  -- Extend `w` and the data of its derivative by zero outside `Ω`.
  have hWl : LocallyIntegrable ((Ω : Set ℝ).indicator w) :=
    ((memLp_indicator_iff_restrict hΩ).2 hwL).locallyIntegrable one_le_two
  have hD'l : LocallyIntegrable ((Ω : Set ℝ).indicator d') :=
    ((memLp_indicator_iff_restrict hΩ).2 hd').locallyIntegrable one_le_two
  have hGm : MemLp ((Ω : Set ℝ).indicator g) 1 volume :=
    (memLp_indicator_iff_restrict hΩ).2 (memLp_one_iff_integrable.2 hg)
  have hind : HasWeakLineDerivOn volume Ω
      (fun t ↦ (ι.gelfandDual.comp ι) ((Ω : Set ℝ).indicator w t))
      (fun t ↦ (Ω : Set ℝ).indicator d' t + ι.gelfandDual ((Ω : Set ℝ).indicator g t)) 1 := by
    refine (hw.congr_ae ?_).congr_ae_deriv ?_ <;>
    · filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with t ht
      simp [ht]
  -- Localize to an open set `O` with compact closure in `Ω`, and mollify `w` there.
  rw [hasWeakLineDerivOn_iff_forall_isCompact_closure]
  intro O hOc hOΩ
  have hOΩ' : (O : Set ℝ) ⊆ Ω := subset_closure.trans hOΩ
  have hOμ : volume (O : Set ℝ) < ⊤ := (measure_mono subset_closure).trans_lt hOc.measure_lt_top
  obtain ⟨φ, hφ, hsupp⟩ := ContDiffBump.exists_seq_sub_tsupport_subset (μ := volume) hOc hOΩ
  have hval : Tendsto (fun n ↦ ∫⁻ t in O, ‖⟪ι (u t), ι (((φ n).normed volume ⋆[lsmul ℝ ℝ, volume]
      (Ω : Set ℝ).indicator w) t)⟫_ℝ - ⟪ι (u t), ι (w t)⟫_ℝ‖ₑ) atTop (𝓝 0) := by
    simpa only [comp_apply, gelfandDual_apply] using
      tendsto_setLIntegral_enorm_bilin_convolution_sub ENNReal.ofNat_ne_top
        (ι.gelfandDual.comp ι) hOμ hOΩ' hφ huL hwL
  exact hasWeakLineDerivOn_of_tendsto_lintegral_enorm_sub
    (hlim.mono_set hOΩ').locallyIntegrableOn (hlim'.mono_set hOΩ').locallyIntegrableOn
    (fun n ↦ hasWeakLineDerivOn_inner_convolution (hu.mono hOΩ') hind hWl hD'l
      (hGm.locallyIntegrable le_rfl) ((ι.gelfandDual.comp_memLp' hGm).locallyIntegrable le_rfl)
      (φ n) (hsupp n)) hval
    (tendsto_setLIntegral_enorm_deriv_sub hq hOμ hOΩ' hφ huL hιu hwL hd hd' hg hx hκ hwx hk)

end TauCeti
