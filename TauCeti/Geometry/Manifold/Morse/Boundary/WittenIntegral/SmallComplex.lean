/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.WittenIntegral.EveryDegree
public import TauCeti.Geometry.Manifold.Riemannian.WittenLaplacian.SmallComplex
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Geometry.Manifold.Morse.Boundary.WittenIntegral.Estimates
import TauCeti.Geometry.Manifold.Morse.Boundary.WittenIntegral.Quasimode
import TauCeti.Geometry.Manifold.Riemannian.L2Form.Laplacian.Witten.Approximation
import TauCeti.LinearAlgebra.LinearIndependent.DiagonalDominance

/-!
# The Witten integration map is an isomorphism from the small complex to the Morse complex

Let `f` be a Morse function on a compact oriented Riemannian manifold `M` of positive dimension,
with a Morse–Smale adapted pseudo-gradient, and suppose that the metric is Euclidean near the
critical points, in Morse charts. For `ε > 0`, the small complex of Witten's
deformation `d_t = e^{-t f} d e^{t f}` is spanned by the eigenforms of the Witten Laplacian `Δ_t`
with eigenvalue at most `ε`. This file proves that for all large `t` the Witten integration map
`I_t(ω)(p) = ∫_{W^u(p)} e^{t f} ω` (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.wittenIntegral`)
restricts to a linear isomorphism from the small complex to the real Morse cochains, in every degree
(`IsMorseSmale.eventually_forall_bijective_domRestrict_wittenIntegral` in the namespace
`TauCeti.IsAdaptedPseudoGradient`). As `I_t` intertwines `d_t` with the Morse coboundary up to sign,
for every `t`
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.wittenIntegral_wittenExtDerivₗ`), this identifies the
small complex with the real Morse cochain complex. It is the comparison of Helffer and Sjöstrand for
a metric which is Euclidean near the critical points.

## The argument

The small complex has the dimension of the space of Morse cochains for large `t`
(`TauCeti.eventually_finrank_pointSpectralSubspace_wittenLaplacian_Iic_eq`), so it is enough to find
forms `α_p` in it, for `p` critical of index `k`, with linearly independent integrals `I_t(α_p)`.
Let `ψ_p` be the cut-off ground state at `p`
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.exists_quasimode`) and `α_p` a form of the small
complex exponentially close to it in a Sobolev norm
(`TauCeti.SquareChartPartition.exists_mem_pointSpectralSubspace_norm_ofContMDiffSection_sub_le`).

* On `W^u(q)` one has `f ≤ f(q)`, so `e^{-t f(q)} I_t` is bounded in a Sobolev norm, uniformly in
  `t ≥ 0`
  (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.exists_abs_unstableIntegral_expSMulEquiv_le`).
* So the entries `e^{-t f(q)} I_t(α_p)(q)` of the matrix of integrals are exponentially close to
  `e^{-t f(q)} I_t(ψ_p)(q)`, which vanishes for `q ≠ p` and is larger than the error for `q = p`.
* For large `t` the matrix has a dominant diagonal, so the integrals are linearly independent
  (`TauCeti.linearIndependent_of_norm_sub_le`).

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `IsMorseSmale.eventually_bijective_domRestrict_wittenIntegral`: in each degree, the Witten
  integration map is bijective from the small complex to the Morse cochains, for large `t`.
* `IsMorseSmale.eventually_forall_bijective_domRestrict_wittenIntegral`: this holds in all degrees
  at once.

## References

* E. Witten, *Supersymmetry and Morse theory*, J. Differential Geom. **17** (1982), 661–692, §2.
* B. Helffer and J. Sjöstrand, *Puits multiples en mécanique semi-classique IV: étude du complexe
  de Witten*, Comm. Partial Differential Equations **10** (1985), 245–340 (the isomorphism between
  the small complex and the Morse complex by integration over the unstable manifolds).
-/

public section

noncomputable section

open Bundle Filter Function Manifold MeasureTheory Module Set Topology
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M] [CompactSpace M] {k l : ℕ}
  {f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} {X : (x : M) → TangentSpace 𝓘(ℝ, CoordinateSpace n) x}
  {hX : IsAdaptedPseudoGradient (⇑f) X}

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)] [NeZero n]
  {𝔬 : MorseOrientation (⇑f) X} {hf : IsMorse 𝓘(ℝ, CoordinateSpace n) f}

/-- For large `t` the small complex contains forms indexed by the critical points of index `k` whose
Witten integrals are linearly independent Morse cochains. -/
private theorem IsMorseSmale.eventually_exists_linearIndependent_wittenIntegral
    (h : hX.IsMorseSmale)
    (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin (finrank ℝ (CoordinateSpace n))))
    (φ : ∀ x : criticalPoints 𝓘(ℝ, CoordinateSpace n) f, MorseChart (CoordinateSpace n) f x)
    (hφ : ∀ x, IsLocalRiemannianIsometry
      𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ (CoordinateSpace n)))) 𝓘(ℝ, CoordinateSpace n)
      ((φ x).euclideanChart (φ x).euclideanCoord))
    (hkl : k + l = finrank ℝ (CoordinateSpace n)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∃ α : {p : criticalPoints 𝓘(ℝ, CoordinateSpace n) f //
        manifoldMorseIndex 𝓘(ℝ, CoordinateSpace n) f p = k} →
          SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ k,
      (∀ p, α p ∈ Module.End.pointSpectralSubspace (wittenLaplacian o f t hkl) (Iic ε)) ∧
      LinearIndependent ℝ fun p ↦ h.wittenIntegral 𝔬 hf t (α p) := by
  classical
  have : NeZero (finrank ℝ (CoordinateSpace n)) := ⟨by simpa using NeZero.ne n⟩
  have := hf.finite_criticalPoints.to_subtype
  let J := {p : criticalPoints 𝓘(ℝ, CoordinateSpace n) f //
    manifoldMorseIndex 𝓘(ℝ, CoordinateSpace n) f p = k}
  have : Fintype J := Fintype.ofFinite _
  obtain ⟨κ, ⟨P⟩⟩ := exists_squareChartPartition (I := 𝓘(ℝ, CoordinateSpace n))
    (F := (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ)
    (V := fun x : M ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin k]→L[ℝ] Trivial M ℝ x) →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)
  -- The cut-off ground states, their approximations in the small complex, and the uniform bounds.
  choose g β c hc hΔ hoff hdiag using fun p : J ↦ h.exists_quasimode 𝔬 hf o hkl p (hφ p.val)
  set N := finrank ℝ (CoordinateSpace n) + 1
  have hs : (finrank ℝ (CoordinateSpace n) : ℝ) < 2 * (N * 2) := by
    simp only [N]
    push_cast
    linarith [(finrank ℝ (CoordinateSpace n)).cast_nonneg (α := ℝ)]
  choose C₁ _ happrox using fun p : J ↦
    P.exists_mem_pointSpectralSubspace_norm_ofContMDiffSection_sub_le o f (g p) hkl (hΔ p) hε N
  choose C₂ hC₂ hbound using fun q : J ↦ h.exists_abs_unstableIntegral_expSMulEquiv_le 𝔬 hf q P hs
  choose a ha hat using fun p : J ↦ hdiag p (c p / 2) (half_pos (hc p))
  have hsmall := eventually_all.2 fun p : J ↦ Real.eventually_mul_one_add_sq_pow_mul_exp_lt
    ((∑ q, C₂ q) * C₁ p) (2 * N + 1) (ha p) (half_lt_self (hc p))
  filter_upwards [hsmall, eventually_ge_atTop 0] with t hsm ht
  choose α hα hαle using fun p : J ↦ happrox p t ht
  refine ⟨α, hα, ?_⟩
  -- The integrals of the approximations differ little from those of the ground states.
  let ψ : J → SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ k := fun p ↦ expSMulEquiv k (g p) (-t) (β p)
  have hI (θ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ k) (q : J) :
      h.wittenIntegral 𝔬 hf t θ (.single q 1) =
        hX.unstableIntegral (𝔬.orientation q) q.property (expSMulEquiv k f t θ).val :=
    (h.wittenIntegral_single t θ q 1).trans (by simp)
  -- The coordinate functionals, scaled by the critical values.
  let ev (q : J) : ((J →₀ ℤ) →ₗ[ℤ] ℝ) →ₗ[ℝ] ℝ :=
    Real.exp (-(t * f q.val.val)) • LinearMap.applyₗ' ℝ (.single q 1)
  have hev (q : J) (θ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ k) :
      ev q (h.wittenIntegral 𝔬 hf t θ) = Real.exp (-(t * f q.val.val)) *
        hX.unstableIntegral (𝔬.orientation q) q.property (expSMulEquiv k f t θ).val := by
    simp only [ev, LinearMap.smul_apply, LinearMap.applyₗ'_apply_apply, smul_eq_mul, hI]
  refine linearIndependent_of_norm_sub_le ev (v' := fun p ↦ h.wittenIntegral 𝔬 hf t (ψ p))
    (r := fun p q ↦ C₂ q * (C₁ p * (1 + t ^ 2) ^ (2 * N + 1) * Real.exp (-c p * t)))
    (fun p q ↦ ?_) (fun p q hqp ↦ ?_) fun p ↦ ?_
  · rw [← map_sub, ← map_sub, hev, Real.norm_eq_abs, abs_mul, Real.abs_exp]
    exact (hbound q t ht _).trans (mul_le_mul_of_nonneg_left (hαle p) (hC₂ q))
  · rw [hev, unstableIntegral_eq_zero (𝔬.coord_mfderiv_chart q) hf fun y hy ↦ ?_, mul_zero]
    simp [ψ, coe_expSMulEquiv, hoff p q hqp y hy]
  · have h4 := hsm p
    rw [neg_mul (c p / 2)] at h4
    rw [← Finset.sum_mul, ← mul_assoc, ← mul_assoc, hev, Real.norm_eq_abs, abs_mul, Real.abs_exp]
    exact h4.trans_le (hat p t ht)

/-- **The Witten integration map is an isomorphism from the small complex to the Morse cochains, for
large `t`.** Let `f` be a Morse function on a compact, oriented, Hausdorff Riemannian manifold `M`
of positive dimension, modelled on `ℝⁿ`, with a Morse–Smale adapted pseudo-gradient and orientation
data `𝔬` of its unstable manifolds. Suppose that the metric is Euclidean near the critical points,
in Morse charts. Then for every `ε > 0` and all large `t`, the map
`I_t(ω)(p) = ∫_{W^u(p)} e^{t f} ω` is bijective from the span of the eigenforms of the Witten
Laplacian `Δ_t` on `k`-forms with eigenvalue at most `ε` to the real Morse cochains of degree
`k`. -/
theorem IsMorseSmale.eventually_bijective_domRestrict_wittenIntegral (h : hX.IsMorseSmale)
    (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin (finrank ℝ (CoordinateSpace n))))
    (φ : ∀ x : criticalPoints 𝓘(ℝ, CoordinateSpace n) f, MorseChart (CoordinateSpace n) f x)
    (hφ : ∀ x, IsLocalRiemannianIsometry
      𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ (CoordinateSpace n)))) 𝓘(ℝ, CoordinateSpace n)
      ((φ x).euclideanChart (φ x).euclideanCoord))
    (hkl : k + l = finrank ℝ (CoordinateSpace n)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, Bijective ((h.wittenIntegral 𝔬 hf t).domRestrict
      (Module.End.pointSpectralSubspace (wittenLaplacian o f t hkl) (Iic ε))) := by
  have := hf.finite_criticalPoints.to_subtype
  let J := {p : criticalPoints 𝓘(ℝ, CoordinateSpace n) f //
    manifoldMorseIndex 𝓘(ℝ, CoordinateSpace n) f p = k}
  have : Fintype J := Fintype.ofFinite _
  let e : (J → ℝ) ≃ₗ[ℝ] ((J →₀ ℤ) →ₗ[ℤ] ℝ) := Finsupp.llift ℝ ℤ ℝ J
  have : FiniteDimensional ℝ ((J →₀ ℤ) →ₗ[ℤ] ℝ) := e.finiteDimensional
  have hcard : finrank ℝ ((J →₀ ℤ) →ₗ[ℤ] ℝ) = Fintype.card J := by
    rw [← e.finrank_eq, finrank_fintype_fun_eq_card]
  have hncard : {x ∈ criticalPoints 𝓘(ℝ, CoordinateSpace n) f |
      manifoldMorseIndex 𝓘(ℝ, CoordinateSpace n) f x = k}.ncard = Fintype.card J := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
    exact (Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
      (· ∈ criticalPoints 𝓘(ℝ, CoordinateSpace n) f)
      (manifoldMorseIndex 𝓘(ℝ, CoordinateSpace n) f · = k))).symm
  -- The dimension count asks for charts with disjoint images, so restrict the given ones.
  obtain ⟨U, hU, hUdisj⟩ := hf.finite_criticalPoints.t2_separation
  let φ' (x : criticalPoints 𝓘(ℝ, CoordinateSpace n) f) : MorseChart (CoordinateSpace n) f x :=
    (φ x).restr (hU x).2 (hU x).1
  have hφ' (x) := (((φ x).isLocalRiemannianIsometry_euclideanChart_iff.1 (hφ x)).restr
    (hU x).2 (hU x).1).isLocalRiemannianIsometry_euclideanChart
  have hdisj : Pairwise fun x y ↦ Disjoint (range ((φ' x).euclideanChart (φ' x).euclideanCoord))
      (range ((φ' y).euclideanChart (φ' y).euclideanCoord)) := fun x y hxy ↦ by
    simp only [MorseBottChart.range_euclideanChart, φ', MorseChart.restr_source]
    exact (hUdisj x.property y.property (Subtype.coe_injective.ne hxy)).mono inter_subset_right
      inter_subset_right
  filter_upwards [h.eventually_exists_linearIndependent_wittenIntegral (𝔬 := 𝔬) (hf := hf) o φ hφ
      hkl hε,
    eventually_finrank_pointSpectralSubspace_wittenLaplacian_Iic_eq o f hf.finite_criticalPoints φ'
      hφ' hdisj hkl hε] with t ⟨α, hα, hli⟩ hfin
  have : FiniteDimensional ℝ
      (Module.End.pointSpectralSubspace (wittenLaplacian o f t hkl) (Iic ε)) :=
    finiteDimensional_pointSpectralSubspace_wittenLaplacian o f t hkl bddAbove_Iic
  have hsurj : Surjective ((h.wittenIntegral 𝔬 hf t).domRestrict
      (Module.End.pointSpectralSubspace (wittenLaplacian o f t hkl) (Iic ε))) := by
    rw [← LinearMap.range_eq_top, eq_top_iff,
      ← hli.span_eq_top_of_card_eq_finrank' hcard.symm, Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    exact ⟨⟨α p, hα p⟩, rfl⟩
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (hfin.trans (hncard.trans hcard.symm))).2 hsurj, hsurj⟩

/-- **The small complex is isomorphic to the Morse complex, for large `t`.** Under the hypotheses of
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.eventually_bijective_domRestrict_wittenIntegral`, for
all large `t` the Witten integration maps are bijective from the small complex to the real Morse
cochains in all degrees at once. They intertwine the Witten differential with the Morse coboundary
up to sign, by `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.wittenIntegral_wittenExtDerivₗ`. -/
theorem IsMorseSmale.eventually_forall_bijective_domRestrict_wittenIntegral (h : hX.IsMorseSmale)
    (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin (finrank ℝ (CoordinateSpace n))))
    (φ : ∀ x : criticalPoints 𝓘(ℝ, CoordinateSpace n) f, MorseChart (CoordinateSpace n) f x)
    (hφ : ∀ x, IsLocalRiemannianIsometry
      𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ (CoordinateSpace n)))) 𝓘(ℝ, CoordinateSpace n)
      ((φ x).euclideanChart (φ x).euclideanCoord)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∀ (k l : ℕ) (hkl : k + l = finrank ℝ (CoordinateSpace n)),
      Bijective ((h.wittenIntegral 𝔬 hf t).domRestrict
        (Module.End.pointSpectralSubspace (wittenLaplacian o f t hkl) (Iic ε))) := by
  filter_upwards [eventually_all.2 fun k : Fin (finrank ℝ (CoordinateSpace n) + 1) ↦
    h.eventually_bijective_domRestrict_wittenIntegral (𝔬 := 𝔬) (hf := hf) o φ hφ
      (Nat.add_sub_cancel' k.is_le) hε] with t ht k l hkl
  obtain rfl : l = finrank ℝ (CoordinateSpace n) - k := by omega
  exact ht ⟨k, by omega⟩

end IsAdaptedPseudoGradient

end TauCeti
