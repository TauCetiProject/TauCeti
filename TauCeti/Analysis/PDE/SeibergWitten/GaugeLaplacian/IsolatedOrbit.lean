/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.GaugeAction.Circle
public import TauCeti.Analysis.PDE.SeibergWitten.GaugeLaplacian.Sobolev
import TauCeti.Analysis.Calculus.FDeriv.Antilipschitz
import TauCeti.Analysis.PDE.SeibergWitten.GaugeLaplacian.NonlinearSlice

/-!
# Isolated gauge orbits in the zero set of a gauge-invariant equation

Let `M` be a compact connected Riemannian manifold modelled on `ℝⁿ`, without boundary, and `W → M` a
complex vector bundle with a smooth fibre metric. Let `n < 2 s`. The gauge transformations
`e^{i f} · (a, ψ) = (a - 2 df, e^{i f} ψ)`, `f ∈ H^(s + 1)`, act on the configurations
`(a, ψ) ∈ H^s(T*M) × H^s(W)`.

Let `Φ` be a map on these configurations whose zero set is invariant under gauge transformations,
such as the Seiberg–Witten map. Its zeros then come in gauge orbits. At a zero `p₀ = (a₀, ψ₀)` where
`Φ` is differentiable, its derivative `Φ'` vanishes on the tangent vectors
`d₀ f = (-2 df, f · i ψ₀)` to the orbit, so `Φ'` is not injective as soon as `d₀ ≠ 0`. What can be
injective is the gauge-fixed derivative `(d₀*, Φ')` at a configuration `p₀`, where
`d₀*(a, φ) = -2 d*a + ⟪i ψ₀, φ⟫` is the formal adjoint of the infinitesimal action
(`TauCeti.SeibergWitten.sobolevGaugeAdjoint`). If `(d₀*, Φ')` is bounded below, then every zero of
`Φ` near `p₀` is gauge equivalent to `p₀`. So if `p₀` is itself a zero, its gauge orbit is isolated
in the zero set of `Φ`.

For the proof, move a zero `p` near `p₀` into the slice `d₀*(p - p₀) = 0` by a gauge transformation
`e^{i f}` which depends continuously on `p`. The result `q = e^{i f} · p` is again a zero of `Φ`,
and it is close to `p₀`. So `q` is a zero of `q ↦ (d₀*(q - p₀), Φ q)` close to `p₀`. Since the
derivative of this map at `p₀` is bounded below, it has no zero near `p₀` other than possibly `p₀`
itself, so `q = p₀`.

The point `p₀ = (a₀, ψ₀)` may be reducible, that is, `ψ₀ = 0` is allowed. The constant gauge
transformations then fix `p₀`, but a local slice still exists.

If the one-forms of `p` and `p₀` are smooth, then `2 df` is their difference, so `f` is smooth by
elliptic regularity
(`TauCeti.SeibergWitten.exists_smoothToSobolev_eq_of_sobolevGaugeTransform_eq`). Hence the zeros
with smooth one-form near a configuration `p₀` with smooth one-form are equivalent to `p₀` under
smooth gauge transformations.

## Main results

* `TauCeti.SeibergWitten.eventually_exists_sobolevGaugeTransform_eq`: the zeros near `p₀` are gauge
  equivalent to `p₀`.
* `TauCeti.SeibergWitten.eventually_exists_sobolevCircleTransform_circleExp_eq`: the zeros near
  `p₀` with smooth one-form are equivalent to `p₀` under smooth gauge transformations `e^{i g}`.
* `TauCeti.SeibergWitten.eventually_exists_sobolevCircleTransform_circleExp_eq_of_equiv`: the same
  for an equation with a parameter, and with one-forms in an isomorphic space.

## References

* J. W. Morgan, *The Seiberg–Witten Equations and Applications to the Topology of Smooth
  Four-Manifolds*, Mathematical Notes 44, Princeton University Press, 1996, Chapter 4.
* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, §4.2.
-/

public section

noncomputable section

open Bundle Module Filter
open scoped Manifold ContDiff Topology

namespace TauCeti.SeibergWitten

open TauCeti.Manifold

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [FiniteDimensional ℝ F]
  {W : M → Type*} [TopologicalSpace (TotalSpace F W)] [∀ x, NormedAddCommGroup (W x)]
  [∀ x, InnerProductSpace ℝ (W x)] [∀ x, Module ℂ (W x)] [∀ x, IsScalarTower ℝ ℂ (W x)]
  [∀ x, ContinuousConstSMul ℂ (W x)] [FiberBundle F W] [VectorBundle ℝ F W] [VectorBundle ℂ F W]
  [ContMDiffVectorBundle ∞ F W 𝓘(ℝ, CoordinateSpace n)]
  {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
  (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (ℝ →L[ℝ] ℝ)
    fun x : M ↦ Trivial M ℝ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)
  (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) ((CoordinateSpace n →L[ℝ] ℝ) →L[ℝ] ℝ)
    fun x : M ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] Trivial M ℝ x) →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)
  (C : SquareChartPartition ν 𝓘(ℝ, CoordinateSpace n) (F →L[ℝ] ℝ)
    fun x : M ↦ W x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) {s : ℝ}

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ F W] [PreconnectedSpace M]
  (hs : finrank ℝ (CoordinateSpace n) < 2 * s) {p₀ : B.sobolevSpace s × C.sobolevSpace s}
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {Φ : B.sobolevSpace s × C.sobolevSpace s → Z}
  {Φ' : B.sobolevSpace s × C.sobolevSpace s →L[ℝ] Z}

/-- **Isolated gauge orbits.** Let `Φ` be a continuous map on the configurations of class `H^s`
with derivative `Φ'` at `p₀ = (a₀, ψ₀)`, and suppose that the gauge-fixed derivative `(d₀*, Φ')` is
bounded below. Then every `p` near `p₀` such that `Φ` vanishes at `e^{i g} · p` for all smooth `g`
is gauge equivalent to `p₀`. If the zero set of `Φ` is gauge invariant, these are the zeros of `Φ`
near `p₀`. -/
theorem eventually_exists_sobolevGaugeTransform_eq (hΦc : Continuous Φ) (hΦ : HasFDerivAt Φ Φ' p₀)
    (hΦ' : ∃ K, AntilipschitzWith K ((sobolevGaugeAdjoint A B C hs p₀.2).prod Φ')) :
    ∀ᶠ p in 𝓝 p₀,
      (∀ g : C^∞⟮I₀, M; ℝ⟯,
        Φ (sobolevGaugeTransform A B C hs (smoothToSobolev A (s + 1) g) p) = 0) →
      ∃ f, sobolevGaugeTransform A B C hs f p = p₀ := by
  have hT := (contDiff_sobolevGaugeTransform (k := 0) A B C hs).continuous
  obtain ⟨f, hf₀, hf, hslice⟩ := exists_continuousAt_sobolevGaugeTransform_sub_mem_ker A B C hs p₀
  -- The gauge-fixed map takes the value `0` at no point near `p₀` other than possibly `p₀`.
  have hG : HasFDerivAt (fun q ↦ (sobolevGaugeAdjoint A B C hs p₀.2 (q - p₀), Φ q))
      ((sobolevGaugeAdjoint A B C hs p₀.2).prod Φ') p₀ := by
    refine HasFDerivAt.prodMk ?_ hΦ
    simpa only [map_sub] using
      (sobolevGaugeAdjoint A B C hs p₀.2).hasFDerivAt.sub_const
        (sobolevGaugeAdjoint A B C hs p₀.2 p₀)
  have hiso := eventually_nhdsWithin_iff.1 (hG.eventually_ne hΦ' (c := 0))
  -- The map which moves `p` into the slice is continuous at `p₀`, and it fixes `p₀`.
  have hlim : Tendsto (fun p ↦ sobolevGaugeTransform A B C hs (f p) p) (𝓝 p₀) (𝓝 p₀) := by
    have h := hT.continuousAt.comp (hf.prodMk continuousAt_id)
    rw [ContinuousAt] at h
    simpa only [Function.comp_def, hf₀, id, sobolevGaugeTransform_zero] using h
  filter_upwards [hslice, hlim.eventually hiso] with p hp hp' hzero
  refine ⟨f p, by_contra fun hne ↦ hp' hne (Prod.ext hp ?_)⟩
  -- By density, `Φ` vanishes at `e^{i f} · p` for all `f` of class `H^(s + 1)`.
  exact (denseRange_smoothToSobolev A (s + 1)).induction_on
    (p := fun f ↦ Φ (sobolevGaugeTransform A B C hs f p) = 0) (f p)
    (isClosed_eq (hΦc.comp (hT.comp (.prodMk_left p))) continuous_const) hzero

/-- **Isolated smooth gauge orbits.** In the situation of
`TauCeti.SeibergWitten.eventually_exists_sobolevGaugeTransform_eq`, let the one-form of `p₀` be
smooth. Then every `p` near `p₀` with smooth one-form, such that `Φ` vanishes at `e^{i g} · p` for
all smooth `g`, is equivalent to `p₀` under a smooth gauge transformation `e^{i g}`. -/
theorem eventually_exists_sobolevCircleTransform_circleExp_eq (hΦc : Continuous Φ)
    (hΦ : HasFDerivAt Φ Φ' p₀)
    (hΦ' : ∃ K, AntilipschitzWith K ((sobolevGaugeAdjoint A B C hs p₀.2).prod Φ'))
    (hp₀ : p₀.1 ∈ Set.range (B.ofContMDiffSection s)) :
    ∀ᶠ p in 𝓝 p₀, p.1 ∈ Set.range (B.ofContMDiffSection s) →
      (∀ g : C^∞⟮I₀, M; ℝ⟯, Φ (sobolevCircleTransform B C s g.circleExp p) = 0) →
      ∃ g : C^∞⟮I₀, M; ℝ⟯, sobolevCircleTransform B C s g.circleExp p = p₀ := by
  simp only [sobolevCircleTransform_circleExp A B C hs]
  filter_upwards [eventually_exists_sobolevGaugeTransform_eq A B C hs hΦc hΦ hΦ']
    with p hp hp₁ hzero
  obtain ⟨f, hf⟩ := hp hzero
  obtain ⟨g, rfl⟩ := exists_smoothToSobolev_eq_of_sobolevGaugeTransform_eq A B C hs hf hp₁ hp₀
  exact ⟨g, hf⟩

/-- **Isolated gauge orbits for an equation with a parameter.** This is
`TauCeti.SeibergWitten.eventually_exists_sobolevCircleTransform_circleExp_eq` for an equation
`F((a, ψ), e) = 0` with a fixed parameter `e`, such as a perturbation, where `F` takes the one-form
`a` in a space `Y` isomorphic to `H^s(T*M)` under `J`, such as the Sobolev space of sections of the
bundle of alternating maps. -/
theorem eventually_exists_sobolevCircleTransform_circleExp_eq_of_equiv
    {Y E : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : Y ≃L[ℝ] B.sobolevSpace s) {F : (Y × C.sobolevSpace s) × E → Z}
    {D : (Y × C.sobolevSpace s) × E →L[ℝ] Z} {a : Y} {ψ : C.sobolevSpace s} {e : E}
    (hF : Continuous F) (hD : HasFDerivAt F D ((a, ψ), e))
    (hK : ∃ K, AntilipschitzWith K fun q : Y × C.sobolevSpace s ↦
      (sobolevGaugeAdjoint A B C hs ψ (J q.1, q.2), D (q, 0)))
    (ha : J a ∈ Set.range (B.ofContMDiffSection s)) :
    ∀ᶠ p in 𝓝 (J a, ψ), p.1 ∈ Set.range (B.ofContMDiffSection s) →
      (∀ g : C^∞⟮I₀, M; ℝ⟯, F ((J.symm (sobolevCircleTransform B C s g.circleExp p).1,
        (sobolevCircleTransform B C s g.circleExp p).2), e) = 0) →
      ∃ g : C^∞⟮I₀, M; ℝ⟯, sobolevCircleTransform B C s g.circleExp p = (J a, ψ) := by
  obtain ⟨Φ', hΦ, hΦ'⟩ := hD.exists_antilipschitzWith_prod_comp_symm (J.prodCongr (.refl ℝ _))
    (S := sobolevGaugeAdjoint A B C hs ψ) (by simpa only [ContinuousLinearEquiv.prodCongr_apply,
      ContinuousLinearEquiv.refl_apply] using hK)
  simp only [ContinuousLinearEquiv.prodCongr_symm, ContinuousLinearEquiv.prodCongr_apply,
    ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.refl_apply] at hΦ
  exact eventually_exists_sobolevCircleTransform_circleExp_eq A B C hs (by fun_prop) hΦ hΦ' ha

end TauCeti.SeibergWitten
