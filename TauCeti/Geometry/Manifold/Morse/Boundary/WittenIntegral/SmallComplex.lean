/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.WittenIntegral.EveryDegree
public import TauCeti.Geometry.Manifold.Morse.IsometricChart
public import TauCeti.Geometry.Manifold.Riemannian.WittenLaplacian.SmallComplex
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import TauCeti.Geometry.Manifold.Morse.Boundary.WittenIntegral.Quasimode
import TauCeti.Geometry.Manifold.Riemannian.L2Form.Laplacian.Witten.Approximation
import TauCeti.Geometry.Manifold.Riemannian.L2Form.Laplacian.Witten.Eigenbasis
import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.SquareChartPartition
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleDistribution.Embedding.Pullback

/-!
# The Witten integration map is an isomorphism from the small complex to the Morse complex

Let `f` be a Morse function on a compact oriented Riemannian manifold `M` of positive dimension,
with a Morse–Smale adapted pseudo-gradient, and suppose that the metric is Euclidean near the
critical points, in Morse charts with disjoint images. For `ε > 0`, the small complex of Witten's
deformation `d_t = e^{-t f} d e^{t f}` is spanned by the eigenforms of the Witten Laplacian `Δ_t`
with eigenvalue at most `ε`. This file proves that for all large `t` the Witten integration map
`I_t(ω)(p) = ∫_{W^u(p)} e^{t f} ω` (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.wittenIntegral`)
restricts to a linear isomorphism from the small complex to the real Morse cochains, in every degree
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.eventually_forall_bijective_wittenIntegral`). As
`I_t` intertwines `d_t` with the Morse coboundary up to sign, for every `t`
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
  `t ≥ 0`, by the closed graph theorem
  (`TauCeti.SquareChartPartition.exists_integral_norm_mpullback_apply_le`).
* So the entries `e^{-t f(q)} I_t(α_p)(q)` of the matrix of integrals are exponentially close to
  `e^{-t f(q)} I_t(ψ_p)(q)`, which vanishes for `q ≠ p` and is larger than the error for `q = p`.
* For large `t` the matrix has a dominant diagonal, and is invertible.

## Main results

* `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.eventually_bijective_wittenIntegral`: in each
  degree, the Witten integration map is bijective from the small complex to the Morse cochains, for
  large `t`.
* `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.eventually_forall_bijective_wittenIntegral`: this
  holds in all degrees at once.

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

/-- A polynomial times a faster exponential is eventually smaller than an exponential. -/
private theorem eventually_mul_pow_mul_exp_lt (K : ℝ) (N : ℕ) {a b c : ℝ} (ha : 0 < a)
    (hbc : b < c) :
    ∀ᶠ t in atTop, K * ((1 + t ^ 2) ^ N * Real.exp (-c * t)) < a * Real.exp (-(b * t)) := by
  have h1 : Tendsto (fun t : ℝ ↦ t ^ (2 * N) * Real.exp (-((c - b) * t))) atTop (𝓝 0) := by
    simpa [Real.exp_neg, div_eq_mul_inv] using
      (isLittleO_pow_exp_pos_mul_atTop (k := 2 * N) (sub_pos.2 hbc)).tendsto_div_nhds_zero
  have h2 := (h1.const_mul (|K| * 2 ^ N)).eventually (gt_mem_nhds (by simpa using ha))
  filter_upwards [h2, eventually_ge_atTop 1] with t ht ht1
  have hle : (1 + t ^ 2) ^ N ≤ 2 ^ N * t ^ (2 * N) := by
    rw [pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) N
  have hexp : Real.exp (-c * t) = Real.exp (-((c - b) * t)) * Real.exp (-(b * t)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc K * ((1 + t ^ 2) ^ N * Real.exp (-c * t))
      ≤ |K| * ((2 ^ N * t ^ (2 * N)) * Real.exp (-c * t)) := by
        gcongr
        exact le_abs_self K
    _ = |K| * 2 ^ N * (t ^ (2 * N) * Real.exp (-((c - b) * t))) * Real.exp (-(b * t)) := by
        rw [hexp]
        ring
    _ < a * Real.exp (-(b * t)) := by gcongr

/-- Cochains `v p` are linearly independent if, after scaling the coordinates by weights `w q`, they
are closer to cochains `v' p` supported at `p` than the size of the latter. The matrix of
coordinates has a dominant diagonal. -/
private theorem linearIndependent_of_abs_sub_le {J : Type*} [Fintype J]
    {v v' : J → (J →₀ ℤ) →ₗ[ℤ] ℝ} (w C err : J → ℝ)
    (h : ∀ p q, |w q * v' p (.single q 1) - w q * v p (.single q 1)| ≤ C q * err p)
    (h0 : ∀ p q, q ≠ p → v' p (.single q 1) = 0)
    (hlt : ∀ p, (∑ q, C q) * err p < |w p * v' p (.single p 1)|) : LinearIndependent ℝ v := by
  classical
  let L : ((J →₀ ℤ) →ₗ[ℤ] ℝ) →ₗ[ℝ] J → ℝ :=
    { toFun x q := w q * x (.single q 1)
      map_add' x y := by ext q; simp [mul_add]
      map_smul' r x := by ext q; simp [mul_left_comm] }
  have hdet : Matrix.det (fun p q ↦ L (v p) q) ≠ 0 := det_ne_zero_of_sum_row_lt_diag fun p ↦ by
    have h1 : ∑ q ∈ Finset.univ.erase p, ‖L (v p) q‖ ≤ ∑ q ∈ Finset.univ.erase p, C q * err p :=
      Finset.sum_le_sum fun q hq ↦ by
        have := h p q
        rwa [h0 p q (Finset.ne_of_mem_erase hq), mul_zero, zero_sub, abs_neg] at this
    have h2 : ∑ q ∈ Finset.univ.erase p, C q * err p + C p * err p = (∑ q, C q) * err p := by
      rw [Finset.sum_erase_add _ _ (Finset.mem_univ p), Finset.sum_mul]
    have h3 : |w p * v' p (.single p 1)| ≤
        |w p * v' p (.single p 1) - w p * v p (.single p 1)| + ‖L (v p) p‖ := by
      have := abs_add_le (w p * v' p (.single p 1) - w p * v p (.single p 1))
        (w p * v p (.single p 1))
      rwa [sub_add_cancel] at this
    linarith [h p p, hlt p]
  exact (Matrix.linearIndependent_rows_of_det_ne_zero hdet).of_comp L

namespace IsAdaptedPseudoGradient

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M] [CompactSpace M] {k l : ℕ}
  {f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} {X : (x : M) → TangentSpace 𝓘(ℝ, CoordinateSpace n) x}
  {hX : IsAdaptedPseudoGradient (⇑f) X}

/-- **The Witten integrals are bounded in Sobolev norm, uniformly in the parameter.** For
`dim M < 2 s`, the integral of `e^{t f} θ` over the unstable manifold of a critical point `q` is at
most `C e^{t f(q)} ‖θ‖_{H^s}`, for every `t ≥ 0`. -/
private theorem IsMorseSmale.exists_abs_unstableIntegral_expSMulEquiv_le (h : hX.IsMorseSmale)
    (𝔬 : MorseOrientation (⇑f) X) (hf : IsMorse 𝓘(ℝ, CoordinateSpace n) f)
    (q : {q : criticalPoints 𝓘(ℝ, CoordinateSpace n) f //
      manifoldMorseIndex 𝓘(ℝ, CoordinateSpace n) f q = k}) {κ : Type*} [Fintype κ]
    (P : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n)
      ((CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ)
      (fun x : M ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin k]→L[ℝ] Trivial M ℝ x) →L[ℝ]
        DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)) {s : ℝ}
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, 0 ≤ t → ∀ θ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ k,
      Real.exp (-(t * f q.val.val)) * |hX.unstableIntegral (𝔬.orientation q) q.property
        (expSMulEquiv k f t θ).val| ≤
        C * ‖P.ofContMDiffSection s (SmoothBundleForm.toContMDiffSection θ)‖ := by
  have hφ := 𝔬.coord_mfderiv_chart q
  set u := hX.unstableParam (𝔬.chart q)
  let b := finBasisOfFinrankEq ℝ ({i // (𝔬.chart q).weight i < 0} → ℝ)
    ((𝔬.chart q).finrank_negativeWeight_fun.trans q.property)
  obtain ⟨C, hC, hCθ⟩ := P.exists_integral_norm_mpullback_apply_le hs u b (μ := b.addHaar)
    fun θ hθ ↦ h.integrable_mpullback_unstableParam hφ hf q.property hθ b
  refine ⟨C, hC, fun t ht θ ↦ le_trans ?_ (hCθ θ)⟩
  have hint (η : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ k) :=
    h.integrable_mpullback_unstableParam hφ hf q.property (η.isSmoothForm.of_le (by simp)) b
  rw [abs_unstableIntegral _ b, ← Real.abs_exp, ← abs_mul, ← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans
    (integral_mono ((hint (expSMulEquiv k f t θ)).const_mul _).abs (hint θ).norm fun c ↦ ?_)
  have hval : mpullback 𝓘(ℝ, {i // (𝔬.chart q).weight i < 0} → ℝ) 𝓘(ℝ, CoordinateSpace n) u
      (expSMulEquiv k f t θ).val c b = Real.exp (t * f (u c)) *
        mpullback 𝓘(ℝ, {i // (𝔬.chart q).weight i < 0} → ℝ) 𝓘(ℝ, CoordinateSpace n) u
          θ.val c b := by
    refine (mpullback_apply u _ c b).trans ?_
    rw [coe_expSMulEquiv]
    exact congrArg (Real.exp (t * f (u c)) * ·) (mpullback_apply u θ.val c b).symm
  dsimp only
  rw [hval, ← mul_assoc, ← Real.exp_add, abs_mul, Real.abs_exp, Real.norm_eq_abs]
  -- The weight is at most `1`, as `f ≤ f q` on the unstable manifold of `q`.
  refine mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.2 ?_)
  have hle := hX.apply_le_of_mem_unstableSet (hX.unstableParam_mem_unstableSet hφ hf c)
  nlinarith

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
  have hsmall := eventually_all.2 fun p : J ↦ eventually_mul_pow_mul_exp_lt ((∑ q, C₂ q) * C₁ p)
    (2 * N + 1) (ha p) (half_lt_self (hc p))
  filter_upwards [hsmall, eventually_ge_atTop 0] with t hsm ht
  choose α hα hαle using fun p : J ↦ happrox p t ht
  refine ⟨α, hα, ?_⟩
  -- The integrals of the approximations differ little from those of the ground states.
  let ψ : J → SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ k := fun p ↦ expSMulEquiv k (g p) (-t) (β p)
  have hI (θ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ k) (q : J) :
      h.wittenIntegral 𝔬 hf t θ (.single q 1) =
        hX.unstableIntegral (𝔬.orientation q) q.property (expSMulEquiv k f t θ).val :=
    (h.wittenIntegral_single t θ q 1).trans (by simp)
  refine linearIndependent_of_abs_sub_le (v' := fun p ↦ h.wittenIntegral 𝔬 hf t (ψ p))
    (fun q ↦ Real.exp (-(t * f q.val.val))) C₂
    (fun p ↦ C₁ p * ((1 + t ^ 2) ^ (2 * N + 1) * Real.exp (-c p * t))) (fun p q ↦ ?_)
    (fun p q hqp ↦ ?_) fun p ↦ ?_
  · rw [← mul_sub, ← LinearMap.sub_apply, ← map_sub, hI, abs_mul, Real.abs_exp]
    refine (hbound q t ht _).trans (mul_le_mul_of_nonneg_left ?_ (hC₂ q))
    exact (hαle p).trans_eq (mul_assoc _ _ _)
  · rw [hI, unstableIntegral_eq_zero (𝔬.coord_mfderiv_chart q) hf fun y hy ↦ ?_]
    simp [ψ, coe_expSMulEquiv, hoff p q hqp y hy]
  · have h4 := hsm p
    rw [mul_assoc] at h4
    rw [hI, abs_mul, Real.abs_exp]
    exact h4.trans_le (hat p t ht)

/-- **The Witten integration map is an isomorphism from the small complex to the Morse cochains, for
large `t`.** Let `f` be a Morse function on a compact, oriented, Hausdorff Riemannian manifold `M`
of positive dimension, modelled on `ℝⁿ`, with a Morse–Smale adapted pseudo-gradient and orientation
data `𝔬` of its unstable manifolds. Suppose that the metric is Euclidean near the critical points,
in Morse charts with disjoint images. Then for every `ε > 0` and all large `t`, the map
`I_t(ω)(p) = ∫_{W^u(p)} e^{t f} ω` is bijective from the span of the eigenforms of the Witten
Laplacian `Δ_t` on `k`-forms with eigenvalue at most `ε` to the real Morse cochains of degree
`k`. -/
theorem IsMorseSmale.eventually_bijective_wittenIntegral (h : hX.IsMorseSmale)
    (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin (finrank ℝ (CoordinateSpace n))))
    (φ : ∀ x : criticalPoints 𝓘(ℝ, CoordinateSpace n) f, MorseChart (CoordinateSpace n) f x)
    (hφ : ∀ x, IsLocalRiemannianIsometry
      𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ (CoordinateSpace n)))) 𝓘(ℝ, CoordinateSpace n)
      ((φ x).euclideanChart (φ x).euclideanCoord))
    (hdisj : Pairwise fun x y ↦ Disjoint (range ((φ x).euclideanChart (φ x).euclideanCoord))
      (range ((φ y).euclideanChart (φ y).euclideanCoord)))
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
  filter_upwards [h.eventually_exists_linearIndependent_wittenIntegral (𝔬 := 𝔬) (hf := hf) o φ hφ
      hkl hε,
    eventually_finrank_pointSpectralSubspace_wittenLaplacian_Iic_eq o f hf.finite_criticalPoints φ
      hφ hdisj hkl hε] with t ⟨α, hα, hli⟩ hfin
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
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.eventually_bijective_wittenIntegral`, for all large
`t` the Witten integration maps are bijective from the small complex to the real Morse cochains in
all degrees at once. They intertwine the Witten differential with the Morse coboundary up to sign,
by `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.wittenIntegral_wittenExtDerivₗ`. -/
theorem IsMorseSmale.eventually_forall_bijective_wittenIntegral (h : hX.IsMorseSmale)
    (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin (finrank ℝ (CoordinateSpace n))))
    (φ : ∀ x : criticalPoints 𝓘(ℝ, CoordinateSpace n) f, MorseChart (CoordinateSpace n) f x)
    (hφ : ∀ x, IsLocalRiemannianIsometry
      𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ (CoordinateSpace n)))) 𝓘(ℝ, CoordinateSpace n)
      ((φ x).euclideanChart (φ x).euclideanCoord))
    (hdisj : Pairwise fun x y ↦ Disjoint (range ((φ x).euclideanChart (φ x).euclideanCoord))
      (range ((φ y).euclideanChart (φ y).euclideanCoord))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∀ (k l : ℕ) (hkl : k + l = finrank ℝ (CoordinateSpace n)),
      Bijective ((h.wittenIntegral 𝔬 hf t).domRestrict
        (Module.End.pointSpectralSubspace (wittenLaplacian o f t hkl) (Iic ε))) := by
  filter_upwards [eventually_all.2 fun k : Fin (finrank ℝ (CoordinateSpace n) + 1) ↦
    h.eventually_bijective_wittenIntegral (𝔬 := 𝔬) (hf := hf) o φ hφ hdisj
      (Nat.add_sub_cancel' k.is_le) hε] with t ht k l hkl
  obtain rfl : l = finrank ℝ (CoordinateSpace n) - k := by omega
  exact ht ⟨k, by omega⟩

end IsAdaptedPseudoGradient

end TauCeti
