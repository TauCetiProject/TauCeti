/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Vortex.ParameterDerivative
import TauCeti.Analysis.Fredholm.OrthogonalSplitting.IteratedDeriv
import TauCeti.Data.ENNReal.Mul
import TauCeti.Data.Nat.Choose.Sum
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Restrict

/-!
# Weighted estimates for the parameter derivatives of every order of the vortex splitting

At a smooth plane vortex `x` with `L∞` class `a`, the realization `L_a : H¹(ℂ)⁴ → L²(ℂ; ℝ⁴)` of the
gauge-fixed operator is Fredholm and onto, with kernel projection `π` along the `L²`-orthogonal
complement and right inverse `Q` with values in that complement. Along a curve of coefficients
`t ↦ a(t)`, such as the vortices of a curve of divisors, write `aⱼ`, `Qⱼ` and `πⱼ` for the `j`-th
derivatives of `a`, `Q` and `π` at `t₀`. Gluing plane vortices into solutions of the
four-dimensional equations uses these operators and their parameter derivatives of every finite
order on errors that decay exponentially away from the vortex cores, measured with the weight
`exp(c ρ)`, `ρ(z) = √(1 + |z|²)`, `|c| < 1/2`. The first and second derivatives are treated in
`TauCeti.Analysis.PDE.Vortex.ParameterDerivative` and
`TauCeti.Analysis.PDE.Vortex.SecondParameterDerivative`; this file proves the weighted `L²` and
weighted Sobolev estimates for the derivatives of every order. If `‖aⱼ‖∞ ≤ Mʲ` for `1 ≤ j ≤ n`, then

`‖exp(c ρ) Qₙ f‖₂ ≤ K Mⁿ ‖exp(c ρ) f‖₂`,  `‖exp(c ρ) πₙ e‖₂ ≤ K Mⁿ ‖exp(c ρ) e‖₂`

(`TauCeti.Vortex.exists_forall_eLpNorm_exp_mul_smul_iteratedDeriv_orthogonalRightInverse_le`,
`TauCeti.Vortex.exists_forall_eLpNorm_exp_mul_smul_iteratedDeriv_orthogonalKerProjection_le`),
with `K` depending only on the degree `m`, a radius `R₀` containing the zeros, `c` and `n`. They
hold uniformly over a window of divisors, collisions included. The normalization `‖aⱼ‖∞ ≤ Mʲ` is
the one preserved by reparametrizing the curve; bounds `Mⱼ` on the derivatives of the coefficient
give it with `M = maxⱼ Mⱼ^(1/j)`.

The proof is an induction on `n`, at the two rates `c` and `-c` together. The realization is
affine in the coefficient, so its `j`-th derivative is the zeroth-order operator `Z(aⱼ, ·)` for
`j ≥ 1`, which costs at most `‖Z‖ ‖aⱼ‖∞` in every weighted norm. Differentiating the identities of
the orthogonal splitting `n` times
(`TauCeti.Analysis.Fredholm.OrthogonalSplitting.IteratedDeriv`) expresses `Qₙ f` and `πₙ e`
through derivatives of lower order:

* the components orthogonal to the kernel are
  `-Q (∑_{i < n} (n choose i) Z(a_(n-i), Qᵢ f))` and `-Q (∑_{i < n} (n choose i) Z(a_(n-i), πᵢ e))`;
* the kernel components are determined by the pairings with kernel elements `k`,
  `⟪Qₙ f, k⟫ = -∑_{i < n} (n choose i) ⟪Qᵢ f, π_(n-i) k⟫` and `⟪πₙ e, k⟫ = ⟪e, πₙ k⟫`;
* on kernel elements, `πₙ k` itself is expressed through derivatives of lower order: its kernel
  component is `-∑_{i < n-1} (n choose i + 1) π_(i+1) (π_(n-1-i) k)`, from `π ∘ π = π`.

Moving the weight across the pairings at the rates `c` and `-c`
(`TauCeti.Vortex.eLpNorm_exp_mul_smul_sobolevFieldValues_le_of_abs_inner_le_sum_abs_inner`), as in
the first- and second-order estimates, closes the induction.

The induction uses nothing about the weight beyond its measurability. It is carried out for an
arbitrary weight `exp(c φ)`, from four inputs at the vortex: the costs `kc`, `kn` of `exp(± c φ)` on
the kernel and the costs `qc`, `qn` of `Q` in the weighted norms at the rates `c` and `-c`. This
gives `‖exp(c φ) Qₙ f‖₂ ≤ K Mⁿ ‖exp(c φ) f‖₂` and `‖exp(c φ) πₙ e‖₂ ≤ K Mⁿ ‖exp(c φ) e‖₂` with `K`
depending only on `n` and the four costs
(`exists_eLpNorm_exp_mul_smul_iteratedDeriv_orthogonalRightInverse_and_orthogonalKerProjection_le`).
The radial estimates above are its instance at `φ = ρ`, with the costs of a window of divisors;
the instance at the distance to the zeros, uniform over the whole moduli space, is in
`TauCeti.Analysis.PDE.Vortex.ParameterDerivative.ZeroCentred`.

**The weighted Sobolev estimates.** If moreover each `aⱼ`, `1 ≤ j ≤ n`, is the class of a smooth
field whose coordinates have derivatives bounded by `Mʲ` through order `k`, then

`‖exp(c ρ) Qₙ f‖_(H^(k+1)) ≤ K Mⁿ ‖exp(c ρ) f‖_(H^k)`,
`‖exp(c ρ) πₙ e‖_(H^(k+1)) ≤ K Mⁿ ‖exp(c ρ) e‖₂`

(`TauCeti.Vortex.exists_forall_norm_exp_mul_smul_iteratedDeriv_orthogonalRightInverse_le`,
`TauCeti.Vortex.exists_forall_norm_exp_mul_smul_iteratedDeriv_orthogonalKerProjection_le`), with
`K` depending only on `m`, `R₀`, a bound `B` on the derivatives of the vortex through order `k`,
`c`, `k` and `n`. Differentiating `L Q = 1` and `L π = 0` `n` times gives
`L_x (Qₙ f) = -∑_{i < n} (n choose i) Z(a_(n-i), Qᵢ f)` and the same with `πᵢ e` in place of
`Qᵢ f`. By induction on `n` the arguments `Qᵢ f` and `πᵢ e`, `i < n`, lie in weighted `H^(k+1)`, so
the right side lies in weighted `H^k`, and the weighted elliptic estimate for solutions of
`L_a y = -∑ⱼ Z(bⱼ, eⱼ)`
(`TauCeti.Vortex.exists_inclusionLp_ae_eq_of_sobolevGaugeFixedOperator_eq_neg_sum`),
with the weighted `L²` estimate of order `n`, concludes.

This induction, too, is carried out for an arbitrary weight `exp(c φ)`, from two inputs at the
vortex: a constant `K₁` of the weighted elliptic estimate for `L_x` with this weight, and a constant
`L` of the weighted `L²` estimates of the derivatives of order at most `n`
(`exists_norm_exp_mul_smul_iteratedDeriv_orthogonalRightInverse_and_orthogonalKerProjection_le`).
The radial estimates above are its instance at `φ = ρ`; the instance at the soft minimum of the
distances to the zeros, uniform over the whole moduli space, is in
`TauCeti.Analysis.PDE.Vortex.ParameterDerivative.ZeroCentred`.

## Main results

* `exists_eLpNorm_exp_mul_smul_iteratedDeriv_orthogonalRightInverse_and_orthogonalKerProjection_le`:
  the weighted estimates for the derivatives of every order of the orthogonal right inverses and
  kernel projections, for an arbitrary weight, from the costs of the weight on the kernel and on
  the right inverse.
* `TauCeti.Vortex.exists_forall_eLpNorm_exp_mul_smul_iteratedDeriv_orthogonalRightInverse_le`:
  the weighted estimate for the derivatives of every order of the orthogonal right inverses.
* `TauCeti.Vortex.exists_forall_eLpNorm_exp_mul_smul_iteratedDeriv_orthogonalKerProjection_le`:
  the same for the orthogonal kernel projections.
* `exists_norm_exp_mul_smul_iteratedDeriv_orthogonalRightInverse_and_orthogonalKerProjection_le`:
  the weighted Sobolev estimates for the derivatives of every order of the orthogonal right inverses
  and kernel projections, for an arbitrary weight, from the weighted elliptic estimate and the
  weighted `L²` estimates.
* `TauCeti.Vortex.exists_forall_norm_exp_mul_smul_iteratedDeriv_orthogonalRightInverse_le`:
  the weighted Sobolev estimate for the derivatives of every order of the orthogonal right inverses.
* `TauCeti.Vortex.exists_forall_norm_exp_mul_smul_iteratedDeriv_orthogonalKerProjection_le`:
  the same for the orthogonal kernel projections.

## References

* C. H. Taubes, *Gr ⇒ SW: from pseudo-holomorphic curves to Seiberg–Witten solutions*,
  J. Differential Geom. 51 (1999), 203–334.
-/

public section

noncomputable section

namespace TauCeti.Vortex

open Complex MeasureTheory Filter TopologicalSpace ContinuousLinearMap BesselPotentialSpace
open scoped ENNReal NNReal Topology RealInnerProductSpace ContDiff BesselPotentialSpace

local notation "μ⊤" => Measure.restrict (volume : Measure ℂ) ((⊤ : Opens ℂ) : Set ℂ)

variable {φ : ℂ → ℝ}

/-! ### The weighted norm of the derivatives of the realization -/

/-- **The complement component.** If `Q` costs at most `q` in the weighted norm at the rate `c`,
`‖bⱼ‖∞ ≤ Mʲ` for `1 ≤ j ≤ N` and `‖exp(c φ) yᵢ‖₂ ≤ Gᵢ Mⁱ N₀` for `i < N`, then

`‖exp(c φ) Q (∑_{i<N} C(N,i) Z(b_(N-i), yᵢ))‖₂ ≤ (∑_{i<N} C(N,i) q ‖Z‖ Gᵢ) Mᴺ N₀`,

where `C(N,i)` is the binomial coefficient. -/
private theorem eLpNorm_exp_mul_smul_sobolevFieldValues_sum_holderL_le
    (hφ : AEStronglyMeasurable φ μ⊤) {c : ℝ} {q : ℝ≥0}
    {Q : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤ →L[ℝ] (Fin 4 → W1p (volume : Measure ℂ) ⊤ 2)}
    (hQ : ∀ g, eLpNorm (fun z ↦ Real.exp (c * φ z) • sobolevFieldValues (Q g) z) 2 μ⊤ ≤
      q * eLpNorm (fun z ↦ Real.exp (c * φ z) • g z) 2 μ⊤)
    {N : ℕ} {b : ℕ → Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤} {M : ℝ≥0}
    (hb : ∀ j ∈ Finset.Icc 1 N, ‖b j‖₊ ≤ M ^ j)
    {y : ℕ → Fin 4 → W1p (volume : Measure ℂ) ⊤ 2} {G : ℕ → ℝ≥0} {N₀ : ℝ≥0∞}
    (hy : ∀ i < N, eLpNorm (fun z ↦ Real.exp (c * φ z) • sobolevFieldValues (y i) z) 2
      μ⊤ ≤ (G i * M ^ i : ℝ≥0) * N₀) :
    eLpNorm (fun z ↦ Real.exp (c * φ z) • sobolevFieldValues (Q (∑ i ∈ Finset.range N,
      N.choose i • gaugeFixedZerothOrder.holderL μ⊤ ∞ 2 2 (b (N - i))
        (sobolevFieldValues (y i)))) z) 2 μ⊤ ≤
      ((∑ i ∈ Finset.range N, N.choose i * (q * ‖gaugeFixedZerothOrder‖₊ * G i)) * M ^ N : ℝ≥0) *
        N₀ := by
  simp only [map_sum, map_nsmul]
  refine (Lp.eLpNorm_smul_sum_nsmul_le one_le_two _ _ _ _).trans
    (ENNReal.sum_natCast_mul_le_coe_mul _ (N - ·) (fun i ↦ i) (fun i hi ↦ ?_) fun i hi ↦ ?_)
  · exact Nat.sub_add_cancel (Finset.mem_range.1 hi).le
  have hi' := Finset.mem_range.1 hi
  refine (eLpNorm_exp_mul_smul_sobolevFieldValues_holderL_le hφ hQ _
    (hy i hi')).trans ?_
  gcongr
  exact hb _ (Finset.mem_Icc.2 ⟨by omega, by omega⟩)

/-! ### The induction step -/

/-- The derivatives `T_(n-i)`, `i < n`, of the realizations along `a` are the zeroth-order operators
`Z(a_(n-i), ·)`, inside the Leibniz sums of the orthogonal splitting. -/
private theorem sum_choose_smul_iteratedDeriv_sobolevGaugeFixedOperator_apply
    {a : ℝ → Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤} {t₀ : ℝ} {n : ℕ} (ha : ContDiffAt ℝ n a t₀)
    (y : ℕ → Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) :
    ∑ i ∈ Finset.range n, n.choose i •
        iteratedDeriv (n - i) (fun t ↦ sobolevGaugeFixedOperator (a t)) t₀ (y i) =
      ∑ i ∈ Finset.range n, n.choose i • gaugeFixedZerothOrder.holderL μ⊤ ∞ 2 2
        (iteratedDeriv (n - i) a t₀) (sobolevFieldValues (y i)) :=
  Finset.sum_congr rfl fun i hi ↦ by
    rw [iteratedDeriv_sobolevGaugeFixedOperator_comp_apply (ha.of_le (by norm_cast; omega))
      (by have := Finset.mem_range.1 hi; omega)]

/-- **The derivatives of the kernel projections on the kernel.** At a parameter `t₀` where the
realization `L_(a t₀)` is Fredholm and onto, with `‖aⱼ‖∞ ≤ Mʲ` for `1 ≤ j ≤ N + 1`, suppose that
`Q₀` costs at most `q` in the weighted norm at the rate `s`, and that the derivatives `πⱼ` of order
`j ≤ N` cost at most `Kⱼ Mʲ`. Then on the kernel of `L_(a t₀)` the derivative of order `N + 1`
costs at most a constant, depending only on `q` and the `Kⱼ`, times `M^(N+1)`: its kernel
component is `-∑_{i<N} C(N+1,i+1) π_(i+1) (π_(N-i) k)` and its complement component is
`-Q₀ (∑_{i ≤ N} C(N+1,i) Z(a_(N+1-i), πᵢ k))`. -/
private theorem eLpNorm_exp_mul_smul_iteratedDeriv_orthogonalKerProjection_le_of_mem_ker
    (hφ : AEStronglyMeasurable φ μ⊤) {a : ℝ → Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤} {t₀ : ℝ}
    (hT : (sobolevGaugeFixedOperator (a t₀)).IsFredholm)
    (hsurj : Function.Surjective (sobolevGaugeFixedOperator (a t₀))) {N : ℕ}
    (ha : ContDiffAt ℝ (N + 1) a t₀) {M : ℝ≥0}
    (hb : ∀ j ∈ Finset.Icc 1 (N + 1), ‖iteratedDeriv j a t₀‖₊ ≤ M ^ j) {s : ℝ} {q : ℝ≥0}
    (hq : ∀ g, eLpNorm (fun z ↦ Real.exp (s * φ z) • sobolevFieldValues
      (orthogonalRightInverse sobolevFieldValues (sobolevGaugeFixedOperator (a t₀)) g) z) 2 μ⊤ ≤
        q * eLpNorm (fun z ↦ Real.exp (s * φ z) • g z) 2 μ⊤)
    {K : ℕ → ℝ≥0} (hK : ∀ j < N + 1, ∀ e, eLpNorm (fun z ↦ Real.exp (s * φ z) •
      sobolevFieldValues (iteratedDeriv j (fun t ↦ orthogonalKerProjection sobolevFieldValues
        (sobolevGaugeFixedOperator (a t))) t₀ e) z) 2 μ⊤ ≤
          (K j * M ^ j : ℝ≥0) * eLpNorm (fun z ↦ Real.exp (s * φ z) •
            sobolevFieldValues e z) 2 μ⊤)
    {k : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2} (hk : k ∈ (sobolevGaugeFixedOperator (a t₀)).ker) :
    eLpNorm (fun z ↦ Real.exp (s * φ z) • sobolevFieldValues
      (iteratedDeriv (N + 1) (fun t ↦ orthogonalKerProjection sobolevFieldValues
        (sobolevGaugeFixedOperator (a t))) t₀ k) z) 2 μ⊤ ≤
      ((∑ i ∈ Finset.range N, (N + 1).choose (i + 1) * (K (i + 1) * K (N - i)) +
        ∑ i ∈ Finset.range (N + 1), (N + 1).choose i * (q * ‖gaugeFixedZerothOrder‖₊ * K i)) *
          M ^ (N + 1) : ℝ≥0) *
        eLpNorm (fun z ↦ Real.exp (s * φ z) • sobolevFieldValues k z) 2 μ⊤ := by
  have hd : ContDiffAt ℝ ((N + 1 : ℕ) : WithTop ℕ∞) (fun t ↦ sobolevGaugeFixedOperator (a t))
      t₀ := by
    exact_mod_cast contDiff_sobolevGaugeFixedOperator.contDiffAt.comp t₀ ha
  set P := fun j ↦ iteratedDeriv j (fun t ↦ orthogonalKerProjection sobolevFieldValues
    (sobolevGaugeFixedOperator (a t))) t₀
  set N₀ := eLpNorm (fun z ↦ Real.exp (s * φ z) • sobolevFieldValues k z) 2 μ⊤
  -- Split `P (N + 1) k` into its kernel and complement components.
  have h₁ := hT.orthogonalKerProjection_iteratedDeriv_orthogonalKerProjection_of_mem_ker
    sobolevFieldValues_injective hsurj hd hk
  have h₂ := hT.sub_orthogonalKerProjection_iteratedDeriv_orthogonalKerProjection_apply
    sobolevFieldValues_injective hsurj hd k
  rw [sum_choose_smul_iteratedDeriv_sobolevGaugeFixedOperator_apply (by exact_mod_cast ha)
    (fun i ↦ P i k)] at h₂
  have h₃ := sub_eq_iff_eq_add'.1 h₂
  rw [h₁] at h₃
  rw [h₃, map_add, map_neg, map_neg]
  refine (Lp.eLpNorm_smul_add_le one_le_two _ _ _).trans ?_
  rw [Lp.eLpNorm_smul_neg, Lp.eLpNorm_smul_neg, add_mul, ENNReal.coe_add, add_mul]
  refine add_le_add ?_ (eLpNorm_exp_mul_smul_sobolevFieldValues_sum_holderL_le hφ hq hb
    fun i hi ↦ hK i (by omega) k)
  -- The kernel component, through the derivatives of lower order.
  simp only [map_sum, map_nsmul]
  refine (Lp.eLpNorm_smul_sum_nsmul_le one_le_two _ _ _ _).trans
    (ENNReal.sum_natCast_mul_le_coe_mul _ (· + 1) (N - ·) (fun i hi ↦ ?_) fun i hi ↦ ?_)
  · have := Finset.mem_range.1 hi
    omega
  have hi' := Finset.mem_range.1 hi
  exact (hK _ (by omega) _).trans (ENNReal.coe_mul_le_coe_mul (hK _ (by omega) _))

/-- **The derivatives of the right inverses.** At a parameter `t₀` where the realization
`L_(a t₀)` is Fredholm and onto, with `‖aⱼ‖∞ ≤ Mʲ` for `1 ≤ j ≤ N`, `N ≠ 0`, suppose that the
weight costs at most `kc`, `kn` on the kernel at the rates `c`, `-c` and at most `qc` on `Q₀` at
the rate `c`, that the derivatives `Qⱼ`, `j < N`, cost at most `Kⱼ Mʲ` at the rate `c`, and that the
derivatives `πⱼ`, `1 ≤ j ≤ N`, cost at most `B Mʲ` on the kernel at the rate `-c`. Then `Q_N` costs
at most a constant, depending only on these, times `Mᴺ`. -/
private theorem eLpNorm_exp_mul_smul_iteratedDeriv_orthogonalRightInverse_le_of_le
    (hφ : AEStronglyMeasurable φ μ⊤) {a : ℝ → Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤} {t₀ : ℝ}
    (hT : (sobolevGaugeFixedOperator (a t₀)).IsFredholm)
    (hsurj : Function.Surjective (sobolevGaugeFixedOperator (a t₀))) {N : ℕ}
    (ha : ContDiffAt ℝ N a t₀) (hN : N ≠ 0) {M : ℝ≥0}
    (hb : ∀ j ∈ Finset.Icc 1 N, ‖iteratedDeriv j a t₀‖₊ ≤ M ^ j) {c : ℝ} {kc kn qc B : ℝ≥0}
    (hkc : ∀ k ∈ (sobolevGaugeFixedOperator (a t₀)).ker, eLpNorm (fun z ↦
      Real.exp (c * φ z) • sobolevFieldValues k z) 2 μ⊤ ≤
        kc * eLpNorm (sobolevFieldValues k) 2 μ⊤)
    (hkn : ∀ k ∈ (sobolevGaugeFixedOperator (a t₀)).ker, eLpNorm (fun z ↦
      Real.exp (-c * φ z) • sobolevFieldValues k z) 2 μ⊤ ≤
        kn * eLpNorm (sobolevFieldValues k) 2 μ⊤)
    (hqc : ∀ g, eLpNorm (fun z ↦ Real.exp (c * φ z) • sobolevFieldValues
      (orthogonalRightInverse sobolevFieldValues (sobolevGaugeFixedOperator (a t₀)) g) z) 2 μ⊤ ≤
        qc * eLpNorm (fun z ↦ Real.exp (c * φ z) • g z) 2 μ⊤)
    {K : ℕ → ℝ≥0} (hK : ∀ j < N, ∀ f, eLpNorm (fun z ↦ Real.exp (c * φ z) •
      sobolevFieldValues (iteratedDeriv j (fun t ↦ orthogonalRightInverse sobolevFieldValues
        (sobolevGaugeFixedOperator (a t))) t₀ f) z) 2 μ⊤ ≤
          (K j * M ^ j : ℝ≥0) * eLpNorm (fun z ↦ Real.exp (c * φ z) • f z) 2 μ⊤)
    (hB : ∀ j ∈ Finset.Icc 1 N, ∀ k ∈ (sobolevGaugeFixedOperator (a t₀)).ker,
      eLpNorm (fun z ↦ Real.exp (-c * φ z) • sobolevFieldValues
        (iteratedDeriv j (fun t ↦ orthogonalKerProjection sobolevFieldValues
          (sobolevGaugeFixedOperator (a t))) t₀ k) z) 2 μ⊤ ≤
        (B * M ^ j : ℝ≥0) * eLpNorm (fun z ↦ Real.exp (-c * φ z) •
          sobolevFieldValues k z) 2 μ⊤)
    (f : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) :
    eLpNorm (fun z ↦ Real.exp (c * φ z) • sobolevFieldValues
      (iteratedDeriv N (fun t ↦ orthogonalRightInverse sobolevFieldValues
        (sobolevGaugeFixedOperator (a t))) t₀ f) z) 2 μ⊤ ≤
      ((kc * ∑ i ∈ Finset.range N, N.choose i * (B * kn * K i) +
        ∑ i ∈ Finset.range N, N.choose i * (qc * ‖gaugeFixedZerothOrder‖₊ * K i)) * M ^ N : ℝ≥0) *
        eLpNorm (fun z ↦ Real.exp (c * φ z) • f z) 2 μ⊤ := by
  have hd : ContDiffAt ℝ N (fun t ↦ sobolevGaugeFixedOperator (a t)) t₀ :=
    contDiff_sobolevGaugeFixedOperator.contDiffAt.comp t₀ ha
  have := hT.finite_ker
  have hπ := isOrthogonalKerProjection_orthogonalKerProjection sobolevFieldValues_injective
    (sobolevGaugeFixedOperator (a t₀))
  set Q := fun j ↦ iteratedDeriv j (fun t ↦ orthogonalRightInverse sobolevFieldValues
    (sobolevGaugeFixedOperator (a t))) t₀
  set P := fun j ↦ iteratedDeriv j (fun t ↦ orthogonalKerProjection sobolevFieldValues
    (sobolevGaugeFixedOperator (a t))) t₀
  set N₀ := eLpNorm (fun z ↦ Real.exp (c * φ z) • f z) 2 μ⊤
  -- The kernel component, through `⟪Q_N f, k⟫ = -∑_{i<N} C(N,i) ⟪Qᵢ f, π_(N-i) k⟫`.
  refine (eLpNorm_exp_mul_smul_sobolevFieldValues_le_of_abs_inner_le_sum_abs_inner hπ hkc
    (s := Finset.range N) (q := fun i ↦ N.choose i * (B * M ^ (N - i) * kn))
    (e := fun k i ↦ (N.choose i : ℝ) • sobolevFieldValues (P (N - i) k))
    (A := fun i ↦ sobolevFieldValues (Q i f)) (fun k hk i hi ↦ ?_) (Q N f)
    fun k hk ↦ ?_).trans ?_
  · have hi' := Finset.mem_range.1 hi
    rw [Lp.eLpNorm_smul_const_smul, Real.eNorm_natCast]
    calc _ ≤ (N.choose i : ℝ≥0∞) * ((B * M ^ (N - i) : ℝ≥0) *
          (kn * eLpNorm (sobolevFieldValues k) 2 μ⊤)) := by
          gcongr
          exact (hB _ (Finset.mem_Icc.2 ⟨by omega, by omega⟩) k hk).trans
            (by gcongr; exact hkn k hk)
      _ = _ := by
          push_cast
          ring
  · rw [hT.inner_iteratedDeriv_orthogonalRightInverse_apply sobolevFieldValues_injective hsurj hd f
      hk, abs_neg]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_))
    rw [nsmul_eq_mul, real_inner_smul_left, real_inner_comm]
  -- The complement component, through `-Q₀ (∑_{i<N} C(N,i) Z(a_(N-i), Qᵢ f))`.
  rw [hT.sub_orthogonalKerProjection_iteratedDeriv_orthogonalRightInverse_apply
      sobolevFieldValues_injective hsurj hd hN f,
    sum_choose_smul_iteratedDeriv_sobolevGaugeFixedOperator_apply ha, map_neg,
    Lp.eLpNorm_smul_neg, add_mul, ENNReal.coe_add, add_mul]
  refine add_le_add ?_ (eLpNorm_exp_mul_smul_sobolevFieldValues_sum_holderL_le hφ hqc hb
    fun i hi ↦ hK i hi f)
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ENNReal.ofNNReal_finsetSum, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hi' := Finset.mem_range.1 hi
  calc _ ≤ (kc : ℝ≥0∞) * ((N.choose i * (B * M ^ (N - i) * kn) : ℝ≥0) *
        ((K i * M ^ i : ℝ≥0) * N₀)) := by
        gcongr
        exact hK i hi' f
    _ = _ := by
        rw [← pow_sub_mul_pow M hi'.le]
        push_cast
        ring

/-- **The derivatives of the kernel projections.** In the setting of
`eLpNorm_exp_mul_smul_iteratedDeriv_orthogonalRightInverse_le_of_le`, suppose that the derivatives
`πⱼ`, `j < N`, cost at most `Kⱼ Mʲ` at the rate `c`, and that `π_N` costs at most `B Mᴺ` on the
kernel at the rate `-c`. Then `π_N` costs at most a constant, depending only on these, times
`Mᴺ`. -/
private theorem eLpNorm_exp_mul_smul_iteratedDeriv_orthogonalKerProjection_le_of_le
    (hφ : AEStronglyMeasurable φ μ⊤) {a : ℝ → Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤} {t₀ : ℝ}
    (hT : (sobolevGaugeFixedOperator (a t₀)).IsFredholm)
    (hsurj : Function.Surjective (sobolevGaugeFixedOperator (a t₀))) {N : ℕ}
    (ha : ContDiffAt ℝ N a t₀) {M : ℝ≥0}
    (hb : ∀ j ∈ Finset.Icc 1 N, ‖iteratedDeriv j a t₀‖₊ ≤ M ^ j) {c : ℝ} {kc kn qc B : ℝ≥0}
    (hkc : ∀ k ∈ (sobolevGaugeFixedOperator (a t₀)).ker, eLpNorm (fun z ↦
      Real.exp (c * φ z) • sobolevFieldValues k z) 2 μ⊤ ≤
        kc * eLpNorm (sobolevFieldValues k) 2 μ⊤)
    (hkn : ∀ k ∈ (sobolevGaugeFixedOperator (a t₀)).ker, eLpNorm (fun z ↦
      Real.exp (-c * φ z) • sobolevFieldValues k z) 2 μ⊤ ≤
        kn * eLpNorm (sobolevFieldValues k) 2 μ⊤)
    (hqc : ∀ g, eLpNorm (fun z ↦ Real.exp (c * φ z) • sobolevFieldValues
      (orthogonalRightInverse sobolevFieldValues (sobolevGaugeFixedOperator (a t₀)) g) z) 2 μ⊤ ≤
        qc * eLpNorm (fun z ↦ Real.exp (c * φ z) • g z) 2 μ⊤)
    {K : ℕ → ℝ≥0} (hK : ∀ j < N, ∀ e, eLpNorm (fun z ↦ Real.exp (c * φ z) •
      sobolevFieldValues (iteratedDeriv j (fun t ↦ orthogonalKerProjection sobolevFieldValues
        (sobolevGaugeFixedOperator (a t))) t₀ e) z) 2 μ⊤ ≤
          (K j * M ^ j : ℝ≥0) * eLpNorm (fun z ↦ Real.exp (c * φ z) •
            sobolevFieldValues e z) 2 μ⊤)
    (hB : ∀ k ∈ (sobolevGaugeFixedOperator (a t₀)).ker,
      eLpNorm (fun z ↦ Real.exp (-c * φ z) • sobolevFieldValues
        (iteratedDeriv N (fun t ↦ orthogonalKerProjection sobolevFieldValues
          (sobolevGaugeFixedOperator (a t))) t₀ k) z) 2 μ⊤ ≤
        (B * M ^ N : ℝ≥0) * eLpNorm (fun z ↦ Real.exp (-c * φ z) •
          sobolevFieldValues k z) 2 μ⊤)
    (e : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) :
    eLpNorm (fun z ↦ Real.exp (c * φ z) • sobolevFieldValues
      (iteratedDeriv N (fun t ↦ orthogonalKerProjection sobolevFieldValues
        (sobolevGaugeFixedOperator (a t))) t₀ e) z) 2 μ⊤ ≤
      ((kc * (B * kn) +
        ∑ i ∈ Finset.range N, N.choose i * (qc * ‖gaugeFixedZerothOrder‖₊ * K i)) * M ^ N : ℝ≥0) *
        eLpNorm (fun z ↦ Real.exp (c * φ z) • sobolevFieldValues e z) 2 μ⊤ := by
  have hd : ContDiffAt ℝ N (fun t ↦ sobolevGaugeFixedOperator (a t)) t₀ :=
    contDiff_sobolevGaugeFixedOperator.contDiffAt.comp t₀ ha
  have := hT.finite_ker
  have hπ := isOrthogonalKerProjection_orthogonalKerProjection sobolevFieldValues_injective
    (sobolevGaugeFixedOperator (a t₀))
  set P := fun j ↦ iteratedDeriv j (fun t ↦ orthogonalKerProjection sobolevFieldValues
    (sobolevGaugeFixedOperator (a t))) t₀
  -- The kernel component, through the symmetry `⟪π_N e, k⟫ = ⟪e, π_N k⟫`.
  refine (eLpNorm_exp_mul_smul_sobolevFieldValues_le_of_abs_inner_le_sum_abs_inner hπ hkc
    (s := Finset.univ) (q := fun _ : Unit ↦ B * M ^ N * kn)
    (e := fun k _ ↦ sobolevFieldValues (P N k)) (A := fun _ ↦ sobolevFieldValues e)
    (fun k hk _ _ ↦ ?_) (P N e) fun k _ ↦ ?_).trans ?_
  · calc _ ≤ (B * M ^ N : ℝ≥0) * (kn * eLpNorm (sobolevFieldValues k) 2 μ⊤) :=
          (hB k hk).trans (by gcongr; exact hkn k hk)
      _ = _ := by
          push_cast
          ring
  · rw [hT.inner_iteratedDeriv_orthogonalKerProjection_apply_left_eq_right
      sobolevFieldValues_injective hsurj hd e k, real_inner_comm]
    simp only [Finset.univ_unique, Finset.sum_singleton]
    exact le_rfl
  -- The complement component, through `-Q₀ (∑_{i<N} C(N,i) Z(a_(N-i), πᵢ e))`.
  rw [hT.sub_orthogonalKerProjection_iteratedDeriv_orthogonalKerProjection_apply
      sobolevFieldValues_injective hsurj hd e,
    sum_choose_smul_iteratedDeriv_sobolevGaugeFixedOperator_apply ha, map_neg,
    Lp.eLpNorm_smul_neg, add_mul, ENNReal.coe_add, add_mul]
  refine add_le_add (le_of_eq ?_) (eLpNorm_exp_mul_smul_sobolevFieldValues_sum_holderL_le hφ hqc hb
    fun i hi ↦ hK i hi e)
  simp only [Finset.univ_unique, Finset.sum_singleton, ENNReal.coe_mul, ENNReal.coe_pow]
  ring

/-! ### The induction on the order -/

/-- The weighted estimates of order `n` with constant `K`, for the derivatives `Qₙ` and `πₙ` of the
orthogonal right inverses and kernel projections, along every curve of coefficients through a
vortex at which the weight `exp(c φ)` costs at most `kc` and `kn` on the kernel at the rates `c`
and `-c`, and at most `qc` and `qn` on the right inverse at those rates, in the volume restricted
to the plane. -/
private def IsIteratedDerivBound (n : ℕ) (kc kn qc qn K : ℝ≥0) : Prop :=
  ∀ {φ : ℂ → ℝ}, AEStronglyMeasurable φ μ⊤ → ∀ {m : ℕ} {x : ℂ → EuclideanSpace ℝ (Fin 4)},
    ContDiff ℝ ∞ x → (∀ z, equation x z = 0) →
    Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
    ∀ {a : ℝ → Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤} {t₀ : ℝ}, a t₀ =ᵐ[μ⊤] x →
    ContDiffAt ℝ n a t₀ → ∀ {M : ℝ≥0}, (∀ j ∈ Finset.Icc 1 n, ‖iteratedDeriv j a t₀‖₊ ≤ M ^ j) →
    ∀ {c : ℝ},
    (∀ k ∈ (sobolevGaugeFixedOperator (a t₀)).ker, eLpNorm (fun z ↦ Real.exp (c * φ z) •
      sobolevFieldValues k z) 2 μ⊤ ≤ kc * eLpNorm (sobolevFieldValues k) 2 μ⊤) →
    (∀ k ∈ (sobolevGaugeFixedOperator (a t₀)).ker, eLpNorm (fun z ↦ Real.exp (-c * φ z) •
      sobolevFieldValues k z) 2 μ⊤ ≤ kn * eLpNorm (sobolevFieldValues k) 2 μ⊤) →
    (∀ g, eLpNorm (fun z ↦ Real.exp (c * φ z) • sobolevFieldValues
      (orthogonalRightInverse sobolevFieldValues (sobolevGaugeFixedOperator (a t₀)) g) z) 2 μ⊤ ≤
        qc * eLpNorm (fun z ↦ Real.exp (c * φ z) • g z) 2 μ⊤) →
    (∀ g, eLpNorm (fun z ↦ Real.exp (-c * φ z) • sobolevFieldValues
      (orthogonalRightInverse sobolevFieldValues (sobolevGaugeFixedOperator (a t₀)) g) z) 2 μ⊤ ≤
        qn * eLpNorm (fun z ↦ Real.exp (-c * φ z) • g z) 2 μ⊤) →
    (∀ f, eLpNorm (fun z ↦ Real.exp (c * φ z) • sobolevFieldValues
      (iteratedDeriv n (fun t ↦ orthogonalRightInverse sobolevFieldValues
        (sobolevGaugeFixedOperator (a t))) t₀ f) z) 2 μ⊤ ≤
      (K * M ^ n : ℝ≥0) * eLpNorm (fun z ↦ Real.exp (c * φ z) • f z) 2 μ⊤) ∧
    ∀ e, eLpNorm (fun z ↦ Real.exp (c * φ z) • sobolevFieldValues
      (iteratedDeriv n (fun t ↦ orthogonalKerProjection sobolevFieldValues
        (sobolevGaugeFixedOperator (a t))) t₀ e) z) 2 μ⊤ ≤
      (K * M ^ n : ℝ≥0) * eLpNorm (fun z ↦ Real.exp (c * φ z) • sobolevFieldValues e z) 2 μ⊤

/-- The estimates of order `0` are those of the right inverse and of the kernel projection. -/
private theorem isIteratedDerivBound_zero (kc kn qc qn : ℝ≥0) :
    IsIteratedDerivBound 0 kc kn qc qn (qc + kc * kn) := by
  intro φ _ m x hx hsol hframe a t₀ hax _ M _ c hkc hkn hqc _
  refine ⟨fun f ↦ ?_, fun e ↦ ?_⟩
  · simp only [iteratedDeriv_zero, pow_zero, mul_one]
    exact (hqc f).trans (by gcongr; exact le_self_add)
  · simp only [iteratedDeriv_zero, pow_zero, mul_one]
    exact (eLpNorm_exp_mul_smul_orthogonalKerProjection_le hx hsol hframe hax hkc hkn e).trans
      (by gcongr; exact le_add_self)

/-- **The induction step.** The estimates of order `N + 1` at the rate `c` follow from those of
lower order at the rates `c` and `-c`; at the rate `-c` the roles of `kc` and `kn`, and of `qc` and
`qn`, are exchanged. -/
private theorem exists_isIteratedDerivBound_succ {N : ℕ}
    {K : ℕ → ℝ≥0 → ℝ≥0 → ℝ≥0 → ℝ≥0 → ℝ≥0}
    (hK : ∀ j < N + 1, ∀ kc kn qc qn, IsIteratedDerivBound j kc kn qc qn (K j kc kn qc qn))
    (kc kn qc qn : ℝ≥0) :
    ∃ K', IsIteratedDerivBound (N + 1) kc kn qc qn K' := by
  set Z := ‖gaugeFixedZerothOrder‖₊
  -- The constants of lower order at the rates `c` and `-c`.
  set Kc := fun j ↦ K j kc kn qc qn
  set Kn := fun j ↦ K j kn kc qn qc
  -- The constant for `π_(N+1)` on the kernel at the rate `-c`, and a common bound `B` for the
  -- derivatives `πⱼ`, `1 ≤ j ≤ N + 1`, on the kernel at that rate.
  set B := (∑ i ∈ Finset.range N, (N + 1).choose (i + 1) * (Kn (i + 1) * Kn (N - i)) +
    ∑ i ∈ Finset.range (N + 1), (N + 1).choose i * (qn * Z * Kn i)) +
      ∑ j ∈ Finset.range (N + 1), Kn j
  refine ⟨(kc * ∑ i ∈ Finset.range (N + 1), (N + 1).choose i * (B * kn * Kc i) +
      ∑ i ∈ Finset.range (N + 1), (N + 1).choose i * (qc * Z * Kc i)) +
    (kc * (B * kn) + ∑ i ∈ Finset.range (N + 1), (N + 1).choose i * (qc * Z * Kc i)), ?_⟩
  intro φ hφ m x hx hsol hframe a t₀ hax ha M hb c hkc hkn hqc hqn
  obtain ⟨hT, hsurj⟩ := isFredholm_and_surjective_sobolevGaugeFixedOperator hx hsol hframe hax
  have hb' (j : ℕ) (hj : j < N + 1) : ∀ i ∈ Finset.Icc 1 j, ‖iteratedDeriv i a t₀‖₊ ≤ M ^ i :=
    fun i hi ↦ hb i (Finset.Icc_subset_Icc_right hj.le hi)
  have ha' (j : ℕ) (hj : j < N + 1) : ContDiffAt ℝ j a t₀ := ha.of_le (by exact_mod_cast hj.le)
  have hIHc (j : ℕ) (hj : j < N + 1) :=
    hK j hj kc kn qc qn hφ hx hsol hframe hax (ha' j hj) (hb' j hj) hkc hkn hqc hqn
  have hIHn (j : ℕ) (hj : j < N + 1) :=
    hK j hj kn kc qn qc hφ hx hsol hframe hax (ha' j hj) (hb' j hj) (c := -c) hkn
      (by simpa only [neg_neg] using hkc) hqn (by simpa only [neg_neg] using hqc)
  have hB : ∀ j ∈ Finset.Icc 1 (N + 1), ∀ k ∈ (sobolevGaugeFixedOperator (a t₀)).ker,
      eLpNorm (fun z ↦ Real.exp (-c * φ z) • sobolevFieldValues
        (iteratedDeriv j (fun t ↦ orthogonalKerProjection sobolevFieldValues
          (sobolevGaugeFixedOperator (a t))) t₀ k) z) 2 μ⊤ ≤
        (B * M ^ j : ℝ≥0) * eLpNorm (fun z ↦ Real.exp (-c * φ z) •
          sobolevFieldValues k z) 2 μ⊤ := by
    intro j hj k hk
    rcases (Finset.mem_Icc.1 hj).2.lt_or_eq with hj' | rfl
    · refine ((hIHn j hj').2 k).trans ?_
      gcongr
      exact le_add_left (Finset.single_le_sum (f := Kn) (fun _ _ ↦ zero_le)
        (Finset.mem_range.2 hj'))
    · refine (eLpNorm_exp_mul_smul_iteratedDeriv_orthogonalKerProjection_le_of_mem_ker hφ hT hsurj
        (by exact_mod_cast ha) hb hqn (fun j hj e ↦ (hIHn j hj).2 e) hk).trans ?_
      gcongr
      exact le_self_add
  refine ⟨fun f ↦ ?_, fun e ↦ ?_⟩
  · refine (eLpNorm_exp_mul_smul_iteratedDeriv_orthogonalRightInverse_le_of_le hφ hT hsurj ha
      (Nat.succ_ne_zero N) hb hkc hkn hqc (fun j hj f ↦ (hIHc j hj).1 f) hB f).trans
      (mul_le_mul_left (ENNReal.coe_le_coe.2 (mul_le_mul_left le_self_add _)) _)
  · refine (eLpNorm_exp_mul_smul_iteratedDeriv_orthogonalKerProjection_le_of_le hφ hT hsurj ha hb
      hkc hkn hqc (fun j hj e ↦ (hIHc j hj).2 e)
      (hB (N + 1) (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩)) e).trans
      (mul_le_mul_left (ENNReal.coe_le_coe.2 (mul_le_mul_left le_add_self _)) _)

/-- The weighted estimates hold at every order, for all costs of the weight on the kernel and on the
right inverse. -/
private theorem exists_isIteratedDerivBound (n : ℕ) :
    ∀ kc kn qc qn : ℝ≥0, ∃ K, IsIteratedDerivBound n kc kn qc qn K := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro kc kn qc qn
    rcases n with _ | N
    · exact ⟨_, isIteratedDerivBound_zero kc kn qc qn⟩
    · choose! K hK using ih
      exact exists_isIteratedDerivBound_succ hK kc kn qc qn

/-! ### The weighted estimates of every order -/

/-- **The weighted estimates for the derivatives of every order of the vortex splitting, for every
weight.** For every order `n` and all costs `kc`, `kn`, `qc`, `qn` there is a constant `K` with the
following property. Let `φ` be a measurable weight and `x` a smooth plane vortex with the degree-`m`
end framing. Let `a` be a curve of `L∞` coefficients, `Cⁿ` at `t₀`, with `a t₀` the class of `x`
and `‖aⱼ‖∞ ≤ Mʲ` for `1 ≤ j ≤ n`, where `aⱼ` is the `j`-th derivative of `a` at `t₀`. Let `Q t` be
the right inverse of the realization `L_(a t)` with values `L²`-orthogonal to its kernel, and `π t`
the projection of `H¹(ℂ)⁴` onto that kernel along its `L²`-orthogonal complement. Suppose that at
`t₀` the weights `exp(c φ)` and `exp(-c φ)` cost at most `kc` and `kn` on the kernel, relative to
`‖·‖₂`, and that `Q` costs at most `qc` and `qn` in the weighted norms at the rates `c` and `-c`.
Then the `n`-th derivatives `Qₙ` and `πₙ` of `Q` and `π` at `t₀` satisfy

`‖exp(c φ) Qₙ f‖₂ ≤ K Mⁿ ‖exp(c φ) f‖₂`,  `‖exp(c φ) πₙ e‖₂ ≤ K Mⁿ ‖exp(c φ) e‖₂`

for every `f ∈ L²` and `e ∈ H¹(ℂ)⁴`, where either side may be infinite. The constant depends only on
`n` and on the four costs, not on the weight, the vortex or the curve. -/
theorem
    exists_eLpNorm_exp_mul_smul_iteratedDeriv_orthogonalRightInverse_and_orthogonalKerProjection_le
    (n : ℕ) (kc kn qc qn : ℝ≥0) :
    ∃ K : ℝ≥0, ∀ {φ : ℂ → ℝ}, AEStronglyMeasurable φ μ⊤ →
      ∀ {m : ℕ} {x : ℂ → EuclideanSpace ℝ (Fin 4)}, ContDiff ℝ ∞ x → (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      ∀ {a : ℝ → Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤} {t₀ : ℝ}, a t₀ =ᵐ[μ⊤] x →
      ContDiffAt ℝ n a t₀ → ∀ {M : ℝ≥0}, (∀ j ∈ Finset.Icc 1 n, ‖iteratedDeriv j a t₀‖₊ ≤ M ^ j) →
      ∀ {c : ℝ},
      (∀ k ∈ (sobolevGaugeFixedOperator (a t₀)).ker, eLpNorm (fun z ↦ Real.exp (c * φ z) •
        sobolevFieldValues k z) 2 μ⊤ ≤ kc * eLpNorm (sobolevFieldValues k) 2 μ⊤) →
      (∀ k ∈ (sobolevGaugeFixedOperator (a t₀)).ker, eLpNorm (fun z ↦ Real.exp (-c * φ z) •
        sobolevFieldValues k z) 2 μ⊤ ≤ kn * eLpNorm (sobolevFieldValues k) 2 μ⊤) →
      (∀ g, eLpNorm (fun z ↦ Real.exp (c * φ z) • sobolevFieldValues
        (orthogonalRightInverse sobolevFieldValues (sobolevGaugeFixedOperator (a t₀)) g) z) 2 μ⊤ ≤
          qc * eLpNorm (fun z ↦ Real.exp (c * φ z) • g z) 2 μ⊤) →
      (∀ g, eLpNorm (fun z ↦ Real.exp (-c * φ z) • sobolevFieldValues
        (orthogonalRightInverse sobolevFieldValues (sobolevGaugeFixedOperator (a t₀)) g) z) 2 μ⊤ ≤
          qn * eLpNorm (fun z ↦ Real.exp (-c * φ z) • g z) 2 μ⊤) →
      (∀ f, eLpNorm (fun z ↦ Real.exp (c * φ z) • sobolevFieldValues
        (iteratedDeriv n (fun t ↦ orthogonalRightInverse sobolevFieldValues
          (sobolevGaugeFixedOperator (a t))) t₀ f) z) 2 μ⊤ ≤
        K * M ^ n * eLpNorm (fun z ↦ Real.exp (c * φ z) • f z) 2 μ⊤) ∧
      ∀ e, eLpNorm (fun z ↦ Real.exp (c * φ z) • sobolevFieldValues
        (iteratedDeriv n (fun t ↦ orthogonalKerProjection sobolevFieldValues
          (sobolevGaugeFixedOperator (a t))) t₀ e) z) 2 μ⊤ ≤
        K * M ^ n * eLpNorm (fun z ↦ Real.exp (c * φ z) • sobolevFieldValues e z) 2 μ⊤ := by
  obtain ⟨K, hK⟩ := exists_isIteratedDerivBound n kc kn qc qn
  refine ⟨K, ?_⟩
  intro φ hφ m x hx hsol hframe a t₀ hax ha M hb c hkc hkn hqc hqn
  simpa only [ENNReal.coe_mul, ENNReal.coe_pow] using
    hK hφ hx hsol hframe hax ha hb hkc hkn hqc hqn

/-- **The weighted estimate for the derivatives of every order of the orthogonal right inverses,
uniformly over a window of divisors.** For every degree `m`, radius `R₀`, rate `|c| < 1/2` and
order `n` there is a constant `K` with the following property, where `ρ(z) = √(1 + |z|²)`. Let `x`
be a smooth plane vortex with the degree-`m` end framing whose zeros lie in the closed disc of
radius `R₀` and whose coordinates have bounded derivatives of every order. Let `a` be a curve of
`L∞` coefficients, `Cⁿ` at `t₀`, with `a t₀` the class of `x` and `‖aⱼ‖∞ ≤ Mʲ` for `1 ≤ j ≤ n`,
where `aⱼ` is the `j`-th derivative of `a` at `t₀`, and let `Q t` be the right inverse of the
realization `L_(a t)` with values `L²`-orthogonal to its kernel. Then the `n`-th derivative `Qₙ` of
`Q` at `t₀` satisfies

`‖exp(c ρ) Qₙ f‖₂ ≤ K Mⁿ ‖exp(c ρ) f‖₂`

for every `f ∈ L²`, where either side may be infinite. -/
theorem exists_forall_eLpNorm_exp_mul_smul_iteratedDeriv_orthogonalRightInverse_le
    (m : ℕ) (R₀ : ℝ) {c : ℝ} (hc : |c| < 1 / 2) (n : ℕ) :
    ∃ K : ℝ≥0, ∀ (x : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ), ContDiff ℝ ∞ x →
      (∀ i n, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C) →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (fun z ↦ D.count z) → (∀ b ∈ D, ‖b‖ ≤ R₀) →
      ∀ (a : ℝ → Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤) (t₀ : ℝ), a t₀ =ᵐ[μ⊤] x →
      ContDiffAt ℝ n a t₀ → ∀ M : ℝ≥0, (∀ j ∈ Finset.Icc 1 n, ‖iteratedDeriv j a t₀‖₊ ≤ M ^ j) →
      ∀ f : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤,
        eLpNorm (fun z ↦ Real.exp (c * √(1 + ‖z‖ ^ 2)) • sobolevFieldValues
          (iteratedDeriv n (fun t ↦ orthogonalRightInverse sobolevFieldValues
            (sobolevGaugeFixedOperator (a t))) t₀ f) z) 2 volume ≤
          K * M ^ n * eLpNorm (fun z ↦ Real.exp (c * √(1 + ‖z‖ ^ 2)) • f z) 2 volume := by
  obtain ⟨kc, kn, qc, qn, hest⟩ := exists_forall_ker_and_orthogonalRightInverse_le m R₀ hc
  obtain ⟨K, hK⟩ :=
    exists_eLpNorm_exp_mul_smul_iteratedDeriv_orthogonalRightInverse_and_orthogonalKerProjection_le
      n kc kn qc qn
  refine ⟨K, fun x D hx hbound hsol hframe hD hD₀ a t₀ hax ha M hb f ↦ ?_⟩
  obtain ⟨hkc, hkn, hqc, hqn⟩ := hest x D hx hbound hsol hframe hD hD₀ (a t₀) hax
  rw [← eLpNorm_restrict_coe_opens_top (volume : Measure ℂ),
    ← eLpNorm_restrict_coe_opens_top (volume : Measure ℂ)]
  exact (hK (by fun_prop) hx hsol hframe hax ha hb hkc hkn hqc hqn).1 f

/-- **The weighted estimate for the derivatives of every order of the orthogonal kernel
projections, uniformly over a window of divisors.** For every degree `m`, radius `R₀`, rate
`|c| < 1/2` and order `n` there is a constant `K` with the following property, where
`ρ(z) = √(1 + |z|²)`. Let `x` be a smooth plane vortex with the degree-`m` end framing whose zeros
lie in the closed disc of radius `R₀` and whose coordinates have bounded derivatives of every
order. Let `a` be a curve of `L∞` coefficients, `Cⁿ` at `t₀`, with `a t₀` the class of `x` and
`‖aⱼ‖∞ ≤ Mʲ` for `1 ≤ j ≤ n`, where `aⱼ` is the `j`-th derivative of `a` at `t₀`, and let `π t` be
the projection of `H¹(ℂ)⁴` onto the kernel of the realization `L_(a t)` along its
`L²`-orthogonal complement. Then the `n`-th derivative `πₙ` of `π` at `t₀` satisfies

`‖exp(c ρ) πₙ e‖₂ ≤ K Mⁿ ‖exp(c ρ) e‖₂`

for every `e ∈ H¹(ℂ)⁴`, where either side may be infinite. -/
theorem exists_forall_eLpNorm_exp_mul_smul_iteratedDeriv_orthogonalKerProjection_le
    (m : ℕ) (R₀ : ℝ) {c : ℝ} (hc : |c| < 1 / 2) (n : ℕ) :
    ∃ K : ℝ≥0, ∀ (x : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ), ContDiff ℝ ∞ x →
      (∀ i n, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C) →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (fun z ↦ D.count z) → (∀ b ∈ D, ‖b‖ ≤ R₀) →
      ∀ (a : ℝ → Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤) (t₀ : ℝ), a t₀ =ᵐ[μ⊤] x →
      ContDiffAt ℝ n a t₀ → ∀ M : ℝ≥0, (∀ j ∈ Finset.Icc 1 n, ‖iteratedDeriv j a t₀‖₊ ≤ M ^ j) →
      ∀ e : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2,
        eLpNorm (fun z ↦ Real.exp (c * √(1 + ‖z‖ ^ 2)) • sobolevFieldValues
          (iteratedDeriv n (fun t ↦ orthogonalKerProjection sobolevFieldValues
            (sobolevGaugeFixedOperator (a t))) t₀ e) z) 2 volume ≤
          K * M ^ n * eLpNorm (fun z ↦ Real.exp (c * √(1 + ‖z‖ ^ 2)) • sobolevFieldValues e z) 2
            volume := by
  obtain ⟨kc, kn, qc, qn, hest⟩ := exists_forall_ker_and_orthogonalRightInverse_le m R₀ hc
  obtain ⟨K, hK⟩ :=
    exists_eLpNorm_exp_mul_smul_iteratedDeriv_orthogonalRightInverse_and_orthogonalKerProjection_le
      n kc kn qc qn
  refine ⟨K, fun x D hx hbound hsol hframe hD hD₀ a t₀ hax ha M hb e ↦ ?_⟩
  obtain ⟨hkc, hkn, hqc, hqn⟩ := hest x D hx hbound hsol hframe hD hD₀ (a t₀) hax
  rw [← eLpNorm_restrict_coe_opens_top (volume : Measure ℂ),
    ← eLpNorm_restrict_coe_opens_top (volume : Measure ℂ)]
  exact (hK (by fun_prop) hx hsol hframe hax ha hb hkc hkn hqc hqn).2 e

/-! ### The weighted Sobolev estimates of every order -/

/-- **Leibniz's rule for `L Q = 1` along a curve of coefficients.** At a parameter `t₀` where the
realization `L_(a t₀)` is Fredholm and onto, for `n ≠ 0` the `n`-th derivative `Qₙ` of the
orthogonal right inverses satisfies `L_(a t₀) (Qₙ f) = -∑_{i<n} C(n,i) Z(a_(n-i), Qᵢ f)`. -/
private theorem sobolevGaugeFixedOperator_iteratedDeriv_orthogonalRightInverse_apply
    {a : ℝ → Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤} {t₀ : ℝ}
    (hT : (sobolevGaugeFixedOperator (a t₀)).IsFredholm)
    (hsurj : Function.Surjective (sobolevGaugeFixedOperator (a t₀))) {n : ℕ}
    (ha : ContDiffAt ℝ n a t₀) (hn : n ≠ 0) (f : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) :
    sobolevGaugeFixedOperator (a t₀) (iteratedDeriv n (fun t ↦ orthogonalRightInverse
        sobolevFieldValues (sobolevGaugeFixedOperator (a t))) t₀ f) =
      -∑ i ∈ Finset.range n, n.choose i • gaugeFixedZerothOrder.holderL μ⊤ ∞ 2 2
        (iteratedDeriv (n - i) a t₀) (sobolevFieldValues (iteratedDeriv i (fun t ↦
          orthogonalRightInverse sobolevFieldValues (sobolevGaugeFixedOperator (a t))) t₀ f)) := by
  have hd : ContDiffAt ℝ n (fun t ↦ sobolevGaugeFixedOperator (a t)) t₀ :=
    contDiff_sobolevGaugeFixedOperator.contDiffAt.comp t₀ ha
  have h := hT.sum_iteratedDeriv_apply_iteratedDeriv_orthogonalRightInverse_apply
    sobolevFieldValues_injective hsurj hd hn f
  rw [Finset.sum_range_succ_choose_nsmul, Nat.sub_self, iteratedDeriv_zero,
    sum_choose_smul_iteratedDeriv_sobolevGaugeFixedOperator_apply ha] at h
  exact eq_neg_of_add_eq_zero_right h

/-- **Leibniz's rule for `L π = 0` along a curve of coefficients.** At a parameter `t₀` where the
realization `L_(a t₀)` is Fredholm and onto, the `n`-th derivative `πₙ` of the orthogonal kernel
projections satisfies `L_(a t₀) (πₙ e) = -∑_{i<n} C(n,i) Z(a_(n-i), πᵢ e)`. -/
private theorem sobolevGaugeFixedOperator_iteratedDeriv_orthogonalKerProjection_apply
    {a : ℝ → Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤} {t₀ : ℝ}
    (hT : (sobolevGaugeFixedOperator (a t₀)).IsFredholm)
    (hsurj : Function.Surjective (sobolevGaugeFixedOperator (a t₀))) {n : ℕ}
    (ha : ContDiffAt ℝ n a t₀) (e : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) :
    sobolevGaugeFixedOperator (a t₀) (iteratedDeriv n (fun t ↦ orthogonalKerProjection
        sobolevFieldValues (sobolevGaugeFixedOperator (a t))) t₀ e) =
      -∑ i ∈ Finset.range n, n.choose i • gaugeFixedZerothOrder.holderL μ⊤ ∞ 2 2
        (iteratedDeriv (n - i) a t₀) (sobolevFieldValues (iteratedDeriv i (fun t ↦
          orthogonalKerProjection sobolevFieldValues (sobolevGaugeFixedOperator (a t))) t₀ e)) := by
  have hd : ContDiffAt ℝ n (fun t ↦ sobolevGaugeFixedOperator (a t)) t₀ :=
    contDiff_sobolevGaugeFixedOperator.contDiffAt.comp t₀ ha
  have h := hT.sum_iteratedDeriv_apply_iteratedDeriv_orthogonalKerProjection_apply
    sobolevFieldValues_injective hsurj hd e
  rw [Finset.sum_range_succ_choose_nsmul, Nat.sub_self, iteratedDeriv_zero,
    sum_choose_smul_iteratedDeriv_sobolevGaugeFixedOperator_apply ha] at h
  exact eq_neg_of_add_eq_zero_right h

/-- If the classes `bⱼ`, `1 ≤ j ≤ n`, have representatives whose coordinates are bounded by `Mʲ`,
with `M ≥ 0`, then `‖bⱼ‖∞ ≤ (2 M)ʲ`. -/
private theorem nnnorm_le_toNNReal_two_mul_pow {k n : ℕ}
    {b : ℕ → Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤} {β : ℕ → ℂ → EuclideanSpace ℝ (Fin 4)} {M : ℝ}
    (hM : 0 ≤ M) (hb : ∀ j ∈ Finset.Icc 1 n, b j =ᵐ[μ⊤] β j)
    (hβb : ∀ j ∈ Finset.Icc 1 n, ∀ i, ∀ l ≤ k, ∀ z,
      ‖iteratedFDeriv ℝ l (fun z ↦ β j z i) z‖ ≤ M ^ j) :
    ∀ j ∈ Finset.Icc 1 n, ‖b j‖₊ ≤ (2 * M).toNNReal ^ j := by
  intro j hj
  rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_pow, Real.coe_toNNReal _ (by positivity),
    mul_pow]
  have h2 : (2 : ℝ) ≤ 2 ^ j := le_self_pow₀ one_le_two (by have := (Finset.mem_Icc.1 hj).1; omega)
  refine (nonneg_and_norm_le_two_mul_of_ae_eq_of_forall_norm_iteratedFDeriv_le (hb j hj)
    (hβb j hj)).2.trans ?_
  gcongr

/-- **The weighted Sobolev estimate for a solution of the `n` times differentiated equation.** Let
`x` be a continuous field with `L∞` class `a` which, with the weight `exp(c φ)`, satisfies the
weighted elliptic estimate with constant `K₁`, and let `C` be a constant for multiplication by the
zeroth-order term. For `1 ≤ j ≤ n` let `bⱼ` be the class of a smooth field `βⱼ` whose coordinates
have derivatives bounded by `Mʲ` through order `k`, `M ≥ 0`. Let
`L_a y = -∑_{i<n} C(n,i) Z(b_(n-i), eᵢ)`, where the coordinates of `exp(c φ) eᵢ` are given by
`uᵢ : Fin 4 → H^(k+1)(ℂ)` with `‖uᵢ‖ ≤ Gᵢ Mⁱ N₀`, and let `‖exp(c φ) y‖₂ ≤ K₂ (2 M)ⁿ ‖g‖₂` with
`‖g‖₂ ≤ C' N₀`. Then the coordinates of `exp(c φ) y` are given by some `u : Fin 4 → H^(k+1)(ℂ)`
with `‖u‖ ≤ K₁ (C + 1) (∑_{i<n} C(n,i) Gᵢ + K₂ 2ⁿ C') Mⁿ N₀`. -/
private theorem exists_inclusionLp_ae_eq_of_eq_neg_sum_choose {k n : ℕ}
    {x : ℂ → EuclideanSpace ℝ (Fin 4)} (hx : Continuous x) {c K₁ C : ℝ} (hK₁ : 0 ≤ K₁)
    (hK₁b : ∀ f y : ℂ → EuclideanSpace ℝ (Fin 4), MemLp f 2 volume → MemLp y 2 volume →
      (∀ η, ContDiff ℝ 2 η → HasCompactSupport η →
        ∫ z, ⟪y z, gaugeFixedAdjoint x η z⟫ = ∫ z, ⟪f z, η z⟫) →
      MemLp (fun z ↦ Real.exp (c * φ z) • y z) 2 volume →
      ∀ v : Fin 4 → H^{(k : ℝ)}(ℂ),
      (∀ i, ⇑(inclusionLp (Nat.cast_nonneg k) (v i)) =ᵐ[volume]
        fun z ↦ ((Real.exp (c * φ z) • f z) i : ℂ)) →
      ∃ u : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
        (∀ i, ⇑(inclusionLp (by positivity) (u i)) =ᵐ[volume]
          fun z ↦ ((Real.exp (c * φ z) • y z) i : ℂ)) ∧
        ‖u‖ ≤ K₁ * (‖v‖ + (eLpNorm (fun z ↦ Real.exp (c * φ z) • y z) 2 volume).toReal))
    (hC : 0 ≤ C) (hCb : ∀ β : ℂ → EuclideanSpace ℝ (Fin 4), ContDiff ℝ ∞ β → ∀ M : ℝ,
      (∀ i, ∀ n ≤ k, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ β z i) z‖ ≤ M) →
      ∀ (Y : ℂ → EuclideanSpace ℝ (Fin 4)) (u : Fin 4 → H^{(k : ℝ) + 1}(ℂ)),
      (∀ i, ⇑(inclusionLp (by positivity) (u i)) =ᵐ[volume] fun z ↦ (Y z i : ℂ)) →
      ∃ W : Fin 4 → H^{(k : ℝ)}(ℂ),
        (∀ i, ⇑(inclusionLp (Nat.cast_nonneg k) (W i)) =ᵐ[volume]
          fun z ↦ ((-gaugeFixedZerothOrder (β z) (Y z)) i : ℂ)) ∧ ‖W‖ ≤ C * M * ‖u‖)
    {a : Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤} (hax : a =ᵐ[μ⊤] x)
    {b : ℕ → Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤} {β : ℕ → ℂ → EuclideanSpace ℝ (Fin 4)} {M : ℝ}
    (hM : 0 ≤ M) (hb : ∀ j ∈ Finset.Icc 1 n, b j =ᵐ[μ⊤] β j)
    (hβ : ∀ j ∈ Finset.Icc 1 n, ContDiff ℝ ∞ (β j))
    (hβb : ∀ j ∈ Finset.Icc 1 n, ∀ i, ∀ l ≤ k, ∀ z,
      ‖iteratedFDeriv ℝ l (fun z ↦ β j z i) z‖ ≤ M ^ j)
    {e : ℕ → Fin 4 → W1p (volume : Measure ℂ) ⊤ 2} {y : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2}
    {u₀ : ℕ → Fin 4 → H^{(k : ℝ) + 1}(ℂ)} {G : ℕ → ℝ} {N₀ : ℝ}
    (hu₀ : ∀ j < n, ∀ i, ⇑(inclusionLp (by positivity) (u₀ j i)) =ᵐ[volume]
      fun z ↦ ((Real.exp (c * φ z) • sobolevFieldValues (e j) z) i : ℂ))
    (hu₀n : ∀ j < n, ‖u₀ j‖ ≤ G j * M ^ j * N₀)
    (hTy : sobolevGaugeFixedOperator a y = -∑ j ∈ Finset.range n, n.choose j •
      gaugeFixedZerothOrder.holderL μ⊤ ∞ 2 2 (b (n - j)) (sobolevFieldValues (e j)))
    {K₂ : ℝ≥0} {C' : ℝ} {g : ℂ → EuclideanSpace ℝ (Fin 4)} (hC' : 0 ≤ C') (hN₀ : 0 ≤ N₀)
    (hy : eLpNorm (fun z ↦ Real.exp (c * φ z) • sobolevFieldValues y z) 2 volume ≤
      K₂ * (2 * M).toNNReal ^ n * eLpNorm g 2 volume)
    (hg : eLpNorm g 2 volume ≤ ENNReal.ofReal (C' * N₀)) :
    ∃ u : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
      (∀ i, ⇑(inclusionLp (by positivity) (u i)) =ᵐ[volume]
        fun z ↦ ((Real.exp (c * φ z) • sobolevFieldValues y z) i : ℂ)) ∧
      ‖u‖ ≤ K₁ * (C + 1) * (∑ j ∈ Finset.range n, n.choose j * G j + K₂ * 2 ^ n * C') * M ^ n *
        N₀ := by
  have hmem (j : Fin n) : n - (j : ℕ) ∈ Finset.Icc 1 n :=
    Finset.mem_Icc.2 ⟨by omega, Nat.sub_le n j⟩
  rw [← ENNReal.coe_pow, ← ENNReal.coe_mul] at hy
  obtain ⟨hym, hyn⟩ := memLp_and_toReal_eLpNorm_le_of_eLpNorm_le_mul (by positivity) hy hg
  -- The binomial coefficients go into the coefficients: `bⱼ' = C(n,j) b_(n-j)`.
  obtain ⟨u, hu, hun⟩ := exists_inclusionLp_ae_eq_of_sobolevGaugeFixedOperator_eq_neg_sum hx hK₁
    hK₁b hC hCb hax (b := fun j : Fin n ↦ (n.choose j : ℝ) • b (n - j))
    (β := fun j ↦ (n.choose j : ℝ) • β (n - j)) (M := fun j ↦ n.choose j * M ^ (n - j))
    (fun j ↦ (Lp.coeFn_smul _ _).trans ((hb _ (hmem j)).mono fun z hz ↦ by simp [hz]))
    (fun j ↦ (hβ _ (hmem j)).const_smul (n.choose j : ℝ)) (fun j i l hl z ↦ by
      have hβi : ContDiff ℝ ∞ fun z ↦ β (n - j) z i := contDiff_euclidean.1 (hβ _ (hmem j)) i
      have hfun : (fun z ↦ ((n.choose j : ℝ) • β (n - j)) z i) =
          fun z ↦ (n.choose j : ℝ) • β (n - j) z i := by
        funext z
        simp
      rw [hfun, iteratedFDeriv_const_smul_apply'
        (hβi.contDiffAt.of_le (by exact_mod_cast le_top)), norm_smul, Real.norm_natCast]
      gcongr
      exact hβb _ (hmem j) i l hl z)
    (e := fun j ↦ e j) (u₀ := fun j ↦ u₀ j) (fun j ↦ hu₀ j j.isLt) (by
      rw [hTy, ← Fin.sum_univ_eq_sum_range]
      simp [Nat.cast_smul_eq_nsmul])
    hym hyn
  have hS : ∑ j : Fin n, n.choose j * M ^ (n - j) * ‖u₀ j‖ ≤
      (∑ j ∈ Finset.range n, n.choose j * G j) * M ^ n * N₀ := by
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ n.choose j * M ^ (n - j) * ‖u₀ j‖), Finset.sum_mul,
      Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj' := Finset.mem_range.1 hj
    calc (n.choose j : ℝ) * M ^ (n - j) * ‖u₀ j‖ ≤
          n.choose j * M ^ (n - j) * (G j * M ^ j * N₀) := by
          gcongr
          exact hu₀n j hj'
      _ = n.choose j * G j * M ^ n * N₀ := by
          rw [← pow_sub_mul_pow M hj'.le]
          ring
  refine ⟨u, hu, hun.trans ?_⟩
  calc K₁ * (C + 1) * (∑ j : Fin n, n.choose j * M ^ (n - j) * ‖u₀ j‖ +
        ((K₂ * (2 * M).toNNReal ^ n : ℝ≥0) : ℝ) * (C' * N₀)) ≤
        K₁ * (C + 1) * ((∑ j ∈ Finset.range n, n.choose j * G j) * M ^ n * N₀ +
          ((K₂ * (2 * M).toNNReal ^ n : ℝ≥0) : ℝ) * (C' * N₀)) := by
        gcongr
    _ = _ := by
        push_cast
        rw [Real.coe_toNNReal _ (by positivity), mul_pow]
        ring

/-- The weighted Sobolev estimates of order `n` with constant `K`, for the derivatives `Qₙ` and
`πₙ` of the orthogonal right inverses and kernel projections along every curve of coefficients
through a vortex, with derivatives `aⱼ`, `1 ≤ j ≤ n`, the classes of smooth fields whose coordinates
have derivatives bounded by `Mʲ` through order `k`, and for every weight `exp(c φ)` that satisfies
the weighted elliptic estimate with constant `K₁` at the vortex and in which the derivatives of
order at most `n` satisfy the weighted `L²` estimates with constant `L`. -/
private def IsIteratedDerivSobolevBound (k : ℕ) (K₁ : ℝ) (L : ℝ≥0) (n : ℕ) (K : ℝ) : Prop :=
  ∀ {φ : ℂ → ℝ} {c : ℝ} {m : ℕ} {x : ℂ → EuclideanSpace ℝ (Fin 4)}, ContDiff ℝ ∞ x →
    (∀ z, equation x z = 0) →
    Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
    (∀ f y : ℂ → EuclideanSpace ℝ (Fin 4), MemLp f 2 volume → MemLp y 2 volume →
      (∀ η, ContDiff ℝ 2 η → HasCompactSupport η →
        ∫ z, ⟪y z, gaugeFixedAdjoint x η z⟫ = ∫ z, ⟪f z, η z⟫) →
      MemLp (fun z ↦ Real.exp (c * φ z) • y z) 2 volume →
      ∀ v : Fin 4 → H^{(k : ℝ)}(ℂ),
      (∀ i, ⇑(inclusionLp (Nat.cast_nonneg k) (v i)) =ᵐ[volume]
        fun z ↦ ((Real.exp (c * φ z) • f z) i : ℂ)) →
      ∃ u : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
        (∀ i, ⇑(inclusionLp (by positivity) (u i)) =ᵐ[volume]
          fun z ↦ ((Real.exp (c * φ z) • y z) i : ℂ)) ∧
        ‖u‖ ≤ K₁ * (‖v‖ + (eLpNorm (fun z ↦ Real.exp (c * φ z) • y z) 2 volume).toReal)) →
    ∀ {a : ℝ → Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤} {t₀ : ℝ}, a t₀ =ᵐ[μ⊤] x →
    ContDiffAt ℝ n a t₀ →
    (∀ j ≤ n, ∀ M : ℝ≥0, (∀ i ∈ Finset.Icc 1 j, ‖iteratedDeriv i a t₀‖₊ ≤ M ^ i) →
      ∀ f : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤,
        eLpNorm (fun z ↦ Real.exp (c * φ z) • sobolevFieldValues
          (iteratedDeriv j (fun t ↦ orthogonalRightInverse sobolevFieldValues
            (sobolevGaugeFixedOperator (a t))) t₀ f) z) 2 volume ≤
          L * M ^ j * eLpNorm (fun z ↦ Real.exp (c * φ z) • f z) 2 volume) →
    (∀ j ≤ n, ∀ M : ℝ≥0, (∀ i ∈ Finset.Icc 1 j, ‖iteratedDeriv i a t₀‖₊ ≤ M ^ i) →
      ∀ e : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2,
        eLpNorm (fun z ↦ Real.exp (c * φ z) • sobolevFieldValues
          (iteratedDeriv j (fun t ↦ orthogonalKerProjection sobolevFieldValues
            (sobolevGaugeFixedOperator (a t))) t₀ e) z) 2 volume ≤
          L * M ^ j * eLpNorm (fun z ↦ Real.exp (c * φ z) • sobolevFieldValues e z) 2 volume) →
    ∀ {β : ℕ → ℂ → EuclideanSpace ℝ (Fin 4)} {M : ℝ},
    (∀ j ∈ Finset.Icc 1 n, iteratedDeriv j a t₀ =ᵐ[μ⊤] β j) →
    (∀ j ∈ Finset.Icc 1 n, ContDiff ℝ ∞ (β j)) →
    (∀ j ∈ Finset.Icc 1 n, ∀ i, ∀ l ≤ k, ∀ z,
      ‖iteratedFDeriv ℝ l (fun z ↦ β j z i) z‖ ≤ M ^ j) →
    (∀ (f : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) (w : Fin 4 → H^{(k : ℝ)}(ℂ)),
      (∀ i, ⇑(inclusionLp (Nat.cast_nonneg k) (w i)) =ᵐ[volume]
        fun z ↦ ((Real.exp (c * φ z) • f z) i : ℂ)) →
      ∃ u : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
        (∀ i, ⇑(inclusionLp (by positivity) (u i)) =ᵐ[volume]
          fun z ↦ ((Real.exp (c * φ z) • sobolevFieldValues
            (iteratedDeriv n (fun t ↦ orthogonalRightInverse sobolevFieldValues
              (sobolevGaugeFixedOperator (a t))) t₀ f) z) i : ℂ)) ∧
        ‖u‖ ≤ K * M ^ n * ‖w‖) ∧
    ∀ e : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2,
      MemLp (fun z ↦ Real.exp (c * φ z) • sobolevFieldValues e z) 2 volume →
      ∃ u : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
        (∀ i, ⇑(inclusionLp (by positivity) (u i)) =ᵐ[volume]
          fun z ↦ ((Real.exp (c * φ z) • sobolevFieldValues
            (iteratedDeriv n (fun t ↦ orthogonalKerProjection sobolevFieldValues
              (sobolevGaugeFixedOperator (a t))) t₀ e) z) i : ℂ)) ∧
        ‖u‖ ≤ K * M ^ n * (eLpNorm (fun z ↦ Real.exp (c * φ z) •
          sobolevFieldValues e z) 2 volume).toReal

/-- The weighted Sobolev estimates of order `0` are those of the right inverse and of the kernel
projection: `Q f` and `π e` solve `L_x Y = f` and `L_x Y = 0`, and the weighted elliptic
estimate applies to them. -/
private theorem isIteratedDerivSobolevBound_zero (k : ℕ) {K₁ : ℝ} (hK₁ : 0 ≤ K₁) (L : ℝ≥0) :
    IsIteratedDerivSobolevBound k K₁ L 0 (K₁ * (1 + 4 * L)) := by
  intro φ c m x hx hsol hframe hK₁b a t₀ hax _ hQ hπ β M _ _ _
  obtain ⟨hT, hsurj⟩ := isFredholm_and_surjective_sobolevGaugeFixedOperator hx hsol hframe hax
  have hL : (0 : ℝ) ≤ L := L.coe_nonneg
  refine ⟨fun f w hw ↦ ?_, fun e he ↦ ?_⟩
  · have hQ' :=
      hT.isOrthogonalRightInverse_orthogonalRightInverse sobolevFieldValues_injective hsurj
    have h0 := hQ 0 le_rfl 0 (by simp) f
    rw [iteratedDeriv_zero, pow_zero, mul_one] at h0
    -- `Q f` solves `L_x Y = f` weakly, with `‖exp(c φ) Q f‖₂ ≤ 4 L ‖w‖`.
    obtain ⟨hQm, hQn⟩ := memLp_and_toReal_eLpNorm_le_of_eLpNorm_le_mul (by positivity) h0
      (eLpNorm_le_of_forall_inclusionLp_ae_eq (Nat.cast_nonneg k) hw)
    obtain ⟨u, hu, hun⟩ := hK₁b f _
      ((Lp.memLp f).mono_measure (Measure.restrict_coe_opens_top _).ge)
      ((Lp.memLp _).mono_measure (Measure.restrict_coe_opens_top _).ge) (fun η hη hηc ↦ by
        rw [integral_inner_sobolevFieldValues_gaugeFixedAdjoint hx.continuous hax _ hη hηc,
          hQ'.rightInverse f]) hQm w hw
    refine ⟨u, by simpa only [iteratedDeriv_zero] using hu, hun.trans ?_⟩
    calc K₁ * (‖w‖ + _) ≤ K₁ * (‖w‖ + L * (4 * ‖w‖)) := by gcongr
      _ = K₁ * (1 + 4 * L) * M ^ 0 * ‖w‖ := by ring
  · have := hT.finite_ker
    have hπ0 : sobolevGaugeFixedOperator (a t₀) (orthogonalKerProjection sobolevFieldValues
        (sobolevGaugeFixedOperator (a t₀)) e) = 0 :=
      (isOrthogonalKerProjection_orthogonalKerProjection sobolevFieldValues_injective _).mem_ker e
    have h0 := hπ 0 le_rfl 0 (by simp) e
    rw [iteratedDeriv_zero, pow_zero, mul_one] at h0
    -- `π e` solves `L_x Y = 0` weakly, with `‖exp(c φ) π e‖₂ ≤ L ‖exp(c φ) e‖₂`.
    obtain ⟨hπm, hπn⟩ := memLp_and_toReal_eLpNorm_le_of_eLpNorm_le_mul ENNReal.toReal_nonneg h0
      (ENNReal.ofReal_toReal he.eLpNorm_lt_top.ne).ge
    obtain ⟨u, hu, hun⟩ := hK₁b (0 : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) _
      ((Lp.memLp _).mono_measure (Measure.restrict_coe_opens_top _).ge)
      ((Lp.memLp _).mono_measure (Measure.restrict_coe_opens_top _).ge) (fun η hη hηc ↦ by
        rw [integral_inner_sobolevFieldValues_gaugeFixedAdjoint hx.continuous hax _ hη hηc,
          hπ0]) hπm 0 fun i ↦ .of_forall fun z ↦ by simp
    rw [norm_zero, zero_add] at hun
    refine ⟨u, by simpa only [iteratedDeriv_zero] using hu, hun.trans ?_⟩
    calc K₁ * _ ≤ K₁ * (L * (eLpNorm (fun z ↦ Real.exp (c * φ z) •
          sobolevFieldValues e z) 2 volume).toReal) := by gcongr
      _ ≤ K₁ * (1 + 4 * L) * M ^ 0 * (eLpNorm (fun z ↦ Real.exp (c * φ z) •
          sobolevFieldValues e z) 2 volume).toReal := by
        rw [pow_zero, mul_one, mul_assoc]
        gcongr
        linarith

/-- **The induction step.** The weighted Sobolev estimates of order `n ≠ 0` follow from those of
lower order, the weighted `L²` estimates of order `n` and the weighted elliptic estimate. -/
private theorem exists_isIteratedDerivSobolevBound_of_ne_zero (k : ℕ) {K₁ : ℝ} (hK₁ : 0 ≤ K₁)
    (L : ℝ≥0) {n : ℕ} (hn : n ≠ 0) {K : ℕ → ℝ} (hK₀ : ∀ j < n, 0 ≤ K j)
    (hK : ∀ j < n, IsIteratedDerivSobolevBound k K₁ L j (K j)) :
    ∃ K' ≥ 0, IsIteratedDerivSobolevBound k K₁ L n K' := by
  obtain ⟨C, hC, hCb⟩ := exists_forall_exists_inclusionLp_ae_eq_neg_gaugeFixedZerothOrder k
  set S := ∑ j ∈ Finset.range n, (n.choose j : ℝ) * K j
  have hS : 0 ≤ S :=
    Finset.sum_nonneg fun j hj ↦ mul_nonneg (Nat.cast_nonneg _) (hK₀ j (Finset.mem_range.1 hj))
  refine ⟨K₁ * (C + 1) * (S + L * 2 ^ n * 4 + L * 2 ^ n * 1), by positivity, ?_⟩
  intro φ c m x hx hsol hframe hK₁b a t₀ hax ha hQ hπ β M hb hβ hβb
  obtain ⟨hT, hsurj⟩ := isFredholm_and_surjective_sobolevGaugeFixedOperator hx hsol hframe hax
  have hM : 0 ≤ M := by
    simpa using (norm_nonneg _).trans (hβb 1 (Finset.mem_Icc.2 ⟨le_rfl,
      Nat.one_le_iff_ne_zero.2 hn⟩) 0 0 (Nat.zero_le k) 0)
  have hb' := nnnorm_le_toNNReal_two_mul_pow hM hb hβb
  have hIH (j : ℕ) (hj : j < n) := hK j hj hx hsol hframe hK₁b hax
    (ha.of_le (by exact_mod_cast hj.le)) (fun i hi ↦ hQ i (hi.trans hj.le))
    (fun i hi ↦ hπ i (hi.trans hj.le)) (fun i hi ↦ hb i (Finset.Icc_subset_Icc_right hj.le hi))
    (fun i hi ↦ hβ i (Finset.Icc_subset_Icc_right hj.le hi))
    (fun i hi ↦ hβb i (Finset.Icc_subset_Icc_right hj.le hi))
  have hLn : 0 ≤ (L : ℝ) * 2 ^ n * 4 ∧ 0 ≤ (L : ℝ) * 2 ^ n * 1 := by
    constructor <;> positivity
  refine ⟨fun f w hw ↦ ?_, fun e he ↦ ?_⟩
  · -- `L (Qₙ f) = -∑_{i<n} C(n,i) Z(a_(n-i), Qᵢ f)`, with `Qᵢ f` controlled by induction.
    choose! u hu hun using fun j (hj : j < n) ↦ (hIH j hj).1 f w hw
    obtain ⟨v, hv, hvn⟩ := exists_inclusionLp_ae_eq_of_eq_neg_sum_choose hx.continuous hK₁ hK₁b
      hC hCb hax hM hb hβ hβb hu hun
      (sobolevGaugeFixedOperator_iteratedDeriv_orthogonalRightInverse_apply hT hsurj ha hn f)
      (C' := 4) (by norm_num) (norm_nonneg w) (hQ n le_rfl _ hb' f)
      (eLpNorm_le_of_forall_inclusionLp_ae_eq (Nat.cast_nonneg k) hw)
    refine ⟨v, hv, hvn.trans ?_⟩
    gcongr K₁ * (C + 1) * ?_ * _ * _
    linarith
  · -- `L (πₙ e) = -∑_{i<n} C(n,i) Z(a_(n-i), πᵢ e)`, with `πᵢ e` controlled by induction.
    choose! u hu hun using fun j (hj : j < n) ↦ (hIH j hj).2 e he
    obtain ⟨v, hv, hvn⟩ := exists_inclusionLp_ae_eq_of_eq_neg_sum_choose hx.continuous hK₁ hK₁b
      hC hCb hax hM hb hβ hβb hu hun
      (sobolevGaugeFixedOperator_iteratedDeriv_orthogonalKerProjection_apply hT hsurj ha e)
      (C' := 1) zero_le_one ENNReal.toReal_nonneg (hπ n le_rfl _ hb' e)
      (by rw [one_mul]; exact (ENNReal.ofReal_toReal he.eLpNorm_lt_top.ne).ge)
    refine ⟨v, hv, hvn.trans ?_⟩
    gcongr K₁ * (C + 1) * ?_ * _ * _
    linarith

/-- The weighted Sobolev estimates hold at every order. -/
private theorem exists_isIteratedDerivSobolevBound (k : ℕ) {K₁ : ℝ} (hK₁ : 0 ≤ K₁) (L : ℝ≥0)
    (n : ℕ) : ∃ K ≥ 0, IsIteratedDerivSobolevBound k K₁ L n K := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · exact ⟨_, by positivity, isIteratedDerivSobolevBound_zero k hK₁ L⟩
    · choose! K hK₀ hK using ih
      exact exists_isIteratedDerivSobolevBound_of_ne_zero k hK₁ L hn hK₀ hK

/-- **The weighted Sobolev estimates for the derivatives of every order of the vortex splitting,
for every weight.** For all orders `k` and `n` and constants `K₁ ≥ 0` and `L` there is a constant
`K` with the following property. Let `x` be a smooth plane vortex with the degree-`m` end framing
and `φ` a real function such that `x` and the weight `exp(c φ)` satisfy the weighted elliptic
estimate with constant `K₁`: every square-integrable weak solution `y` of `L_x y = f` with
`exp(c φ) y` square integrable and coordinates `v` of `exp(c φ) f` in `H^k` has coordinates `u` of
`exp(c φ) y` in `H^(k+1)` with `‖u‖ ≤ K₁ (‖v‖ + ‖exp(c φ) y‖₂)`. Let `a` be a curve of `L∞`
coefficients, `Cⁿ` at `t₀`, with `a t₀` the class of `x`, and `Q t`, `π t` the orthogonal right
inverse and kernel projection of the realization `L_(a t)`. Suppose that for `j ≤ n` the `j`-th
derivatives `Qⱼ`, `πⱼ` at `t₀` satisfy the weighted `L²` estimates
`‖exp(c φ) Qⱼ f‖₂ ≤ L Mʲ ‖exp(c φ) f‖₂` and `‖exp(c φ) πⱼ e‖₂ ≤ L Mʲ ‖exp(c φ) e‖₂` whenever
`‖aᵢ‖∞ ≤ Mⁱ` for `1 ≤ i ≤ j`. If for `1 ≤ j ≤ n` the derivative `aⱼ` is the class of a smooth field
whose coordinates have derivatives bounded by `Mʲ` through order `k`, then

`‖exp(c φ) Qₙ f‖_(H^(k+1)) ≤ K Mⁿ ‖exp(c φ) f‖_(H^k)`,
`‖exp(c φ) πₙ e‖_(H^(k+1)) ≤ K Mⁿ ‖exp(c φ) e‖₂`,

in the sense that the coordinates of the left sides are given by elements of `H^(k+1)(ℂ)` with
these norms. The constant depends only on `k`, `n`, `K₁` and `L`, not on the weight, the vortex or
the curve. -/
theorem exists_norm_exp_mul_smul_iteratedDeriv_orthogonalRightInverse_and_orthogonalKerProjection_le
    (k n : ℕ) {K₁ : ℝ} (hK₁ : 0 ≤ K₁) (L : ℝ≥0) :
    ∃ K ≥ 0, ∀ {φ : ℂ → ℝ} {c : ℝ} {m : ℕ} {x : ℂ → EuclideanSpace ℝ (Fin 4)}, ContDiff ℝ ∞ x →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      (∀ f y : ℂ → EuclideanSpace ℝ (Fin 4), MemLp f 2 volume → MemLp y 2 volume →
        (∀ η, ContDiff ℝ 2 η → HasCompactSupport η →
          ∫ z, ⟪y z, gaugeFixedAdjoint x η z⟫ = ∫ z, ⟪f z, η z⟫) →
        MemLp (fun z ↦ Real.exp (c * φ z) • y z) 2 volume →
        ∀ v : Fin 4 → H^{(k : ℝ)}(ℂ),
        (∀ i, ⇑(inclusionLp (Nat.cast_nonneg k) (v i)) =ᵐ[volume]
          fun z ↦ ((Real.exp (c * φ z) • f z) i : ℂ)) →
        ∃ u : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
          (∀ i, ⇑(inclusionLp (by positivity) (u i)) =ᵐ[volume]
            fun z ↦ ((Real.exp (c * φ z) • y z) i : ℂ)) ∧
          ‖u‖ ≤ K₁ * (‖v‖ + (eLpNorm (fun z ↦ Real.exp (c * φ z) • y z) 2 volume).toReal)) →
      ∀ {a : ℝ → Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤} {t₀ : ℝ}, a t₀ =ᵐ[μ⊤] x →
      ContDiffAt ℝ n a t₀ →
      (∀ j ≤ n, ∀ M : ℝ≥0, (∀ i ∈ Finset.Icc 1 j, ‖iteratedDeriv i a t₀‖₊ ≤ M ^ i) →
        ∀ f : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤,
          eLpNorm (fun z ↦ Real.exp (c * φ z) • sobolevFieldValues
            (iteratedDeriv j (fun t ↦ orthogonalRightInverse sobolevFieldValues
              (sobolevGaugeFixedOperator (a t))) t₀ f) z) 2 volume ≤
            L * M ^ j * eLpNorm (fun z ↦ Real.exp (c * φ z) • f z) 2 volume) →
      (∀ j ≤ n, ∀ M : ℝ≥0, (∀ i ∈ Finset.Icc 1 j, ‖iteratedDeriv i a t₀‖₊ ≤ M ^ i) →
        ∀ e : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2,
          eLpNorm (fun z ↦ Real.exp (c * φ z) • sobolevFieldValues
            (iteratedDeriv j (fun t ↦ orthogonalKerProjection sobolevFieldValues
              (sobolevGaugeFixedOperator (a t))) t₀ e) z) 2 volume ≤
            L * M ^ j * eLpNorm (fun z ↦ Real.exp (c * φ z) • sobolevFieldValues e z) 2 volume) →
      ∀ {β : ℕ → ℂ → EuclideanSpace ℝ (Fin 4)} {M : ℝ},
      (∀ j ∈ Finset.Icc 1 n, iteratedDeriv j a t₀ =ᵐ[μ⊤] β j) →
      (∀ j ∈ Finset.Icc 1 n, ContDiff ℝ ∞ (β j)) →
      (∀ j ∈ Finset.Icc 1 n, ∀ i, ∀ l ≤ k, ∀ z,
        ‖iteratedFDeriv ℝ l (fun z ↦ β j z i) z‖ ≤ M ^ j) →
      (∀ (f : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) (w : Fin 4 → H^{(k : ℝ)}(ℂ)),
        (∀ i, ⇑(inclusionLp (Nat.cast_nonneg k) (w i)) =ᵐ[volume]
          fun z ↦ ((Real.exp (c * φ z) • f z) i : ℂ)) →
        ∃ u : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
          (∀ i, ⇑(inclusionLp (by positivity) (u i)) =ᵐ[volume]
            fun z ↦ ((Real.exp (c * φ z) • sobolevFieldValues
              (iteratedDeriv n (fun t ↦ orthogonalRightInverse sobolevFieldValues
                (sobolevGaugeFixedOperator (a t))) t₀ f) z) i : ℂ)) ∧
          ‖u‖ ≤ K * M ^ n * ‖w‖) ∧
      ∀ e : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2,
        MemLp (fun z ↦ Real.exp (c * φ z) • sobolevFieldValues e z) 2 volume →
        ∃ u : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
          (∀ i, ⇑(inclusionLp (by positivity) (u i)) =ᵐ[volume]
            fun z ↦ ((Real.exp (c * φ z) • sobolevFieldValues
              (iteratedDeriv n (fun t ↦ orthogonalKerProjection sobolevFieldValues
                (sobolevGaugeFixedOperator (a t))) t₀ e) z) i : ℂ)) ∧
          ‖u‖ ≤ K * M ^ n * (eLpNorm (fun z ↦ Real.exp (c * φ z) •
            sobolevFieldValues e z) 2 volume).toReal :=
  exists_isIteratedDerivSobolevBound k hK₁ L n

/-- The weighted Sobolev estimates of order `n` over a window of divisors, for the radial weight
`exp(c ρ)`, `ρ(z) = √(1 + |z|²)`: the instance of
`exists_norm_exp_mul_smul_iteratedDeriv_orthogonalRightInverse_and_orthogonalKerProjection_le` at
the radial elliptic estimate and the radial weighted `L²` estimates of order at most `n`. -/
private theorem exists_forall_norm_exp_mul_smul_iteratedDeriv_le (m : ℕ) (R₀ B : ℝ) {c : ℝ}
    (hc : |c| < 1 / 2) (k n : ℕ) :
    ∃ K ≥ 0, ∀ (x : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ), ContDiff ℝ ∞ x →
      (∀ i n, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C) →
      (∀ i, ∀ l ≤ k, ∀ z, ‖iteratedFDeriv ℝ l (fun z ↦ x z i) z‖ ≤ B) →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (fun z ↦ D.count z) → (∀ b ∈ D, ‖b‖ ≤ R₀) →
      ∀ (a : ℝ → Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤) (t₀ : ℝ), a t₀ =ᵐ[μ⊤] x →
      ContDiffAt ℝ n a t₀ → ∀ (β : ℕ → ℂ → EuclideanSpace ℝ (Fin 4)) (M : ℝ),
      (∀ j ∈ Finset.Icc 1 n, iteratedDeriv j a t₀ =ᵐ[μ⊤] β j) →
      (∀ j ∈ Finset.Icc 1 n, ContDiff ℝ ∞ (β j)) →
      (∀ j ∈ Finset.Icc 1 n, ∀ i, ∀ l ≤ k, ∀ z,
        ‖iteratedFDeriv ℝ l (fun z ↦ β j z i) z‖ ≤ M ^ j) →
      (∀ (f : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) (w : Fin 4 → H^{(k : ℝ)}(ℂ)),
        (∀ i, ⇑(inclusionLp (Nat.cast_nonneg k) (w i)) =ᵐ[volume]
          fun z ↦ ((Real.exp (c * √(1 + ‖z‖ ^ 2)) • f z) i : ℂ)) →
        ∃ u : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
          (∀ i, ⇑(inclusionLp (by positivity) (u i)) =ᵐ[volume]
            fun z ↦ ((Real.exp (c * √(1 + ‖z‖ ^ 2)) • sobolevFieldValues
              (iteratedDeriv n (fun t ↦ orthogonalRightInverse sobolevFieldValues
                (sobolevGaugeFixedOperator (a t))) t₀ f) z) i : ℂ)) ∧
          ‖u‖ ≤ K * M ^ n * ‖w‖) ∧
      ∀ e : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2,
        MemLp (fun z ↦ Real.exp (c * √(1 + ‖z‖ ^ 2)) • sobolevFieldValues e z) 2 volume →
        ∃ u : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
          (∀ i, ⇑(inclusionLp (by positivity) (u i)) =ᵐ[volume]
            fun z ↦ ((Real.exp (c * √(1 + ‖z‖ ^ 2)) • sobolevFieldValues
              (iteratedDeriv n (fun t ↦ orthogonalKerProjection sobolevFieldValues
                (sobolevGaugeFixedOperator (a t))) t₀ e) z) i : ℂ)) ∧
          ‖u‖ ≤ K * M ^ n * (eLpNorm (fun z ↦ Real.exp (c * √(1 + ‖z‖ ^ 2)) •
            sobolevFieldValues e z) 2 volume).toReal := by
  obtain ⟨K₁, hK₁, hK₁b⟩ :=
    exists_forall_exists_inclusionLp_ae_eq_and_norm_le_add_eLpNorm_exp_mul_smul k B c
  choose KQ hKQ using fun j ↦
    exists_forall_eLpNorm_exp_mul_smul_iteratedDeriv_orthogonalRightInverse_le m R₀ hc j
  choose Kπ hKπ using fun j ↦
    exists_forall_eLpNorm_exp_mul_smul_iteratedDeriv_orthogonalKerProjection_le m R₀ hc j
  set L := ∑ j ∈ Finset.range (n + 1), (KQ j + Kπ j)
  have hKL (j : ℕ) (hj : j ≤ n) : KQ j ≤ L ∧ Kπ j ≤ L := by
    have h := Finset.single_le_sum (f := fun j ↦ KQ j + Kπ j) (fun _ _ ↦ zero_le)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
    exact ⟨le_self_add.trans h, le_add_self.trans h⟩
  obtain ⟨K, hK₀, hK⟩ :=
    exists_norm_exp_mul_smul_iteratedDeriv_orthogonalRightInverse_and_orthogonalKerProjection_le
      k n hK₁ L
  refine ⟨K, hK₀, fun x D hx hbound hxb hsol hframe hD hD₀ a t₀ hax ha β M hb hβ hβb ↦
    hK hx hsol hframe (hK₁b x hx hxb) hax ha (fun j hj M' hb' f ↦ ?_) (fun j hj M' hb' e ↦ ?_)
      hb hβ hβb⟩
  · refine (hKQ j x D hx hbound hsol hframe hD hD₀ a t₀ hax (ha.of_le (by exact_mod_cast hj)) M'
      hb' f).trans ?_
    gcongr
    exact_mod_cast (hKL j hj).1
  · refine (hKπ j x D hx hbound hsol hframe hD hD₀ a t₀ hax (ha.of_le (by exact_mod_cast hj)) M'
      hb' e).trans ?_
    gcongr
    exact_mod_cast (hKL j hj).2

/-- **The weighted Sobolev estimate for the derivatives of every order of the orthogonal right
inverses, uniformly over a window of divisors.** For every degree `m`, radius `R₀`, bound `B`,
rate `|c| < 1/2` and orders `k` and `n` there is a constant `K` with the following property, where
`ρ(z) = √(1 + |z|²)`. Let `x` be a smooth plane vortex with the degree-`m` end framing whose zeros
lie in the closed disc of radius `R₀` and whose coordinates have bounded derivatives of every
order, bounded by `B` through order `k`. Let `a` be a curve of `L∞` coefficients, `Cⁿ` at `t₀`,
with `a t₀` the class of `x`, and suppose that for `1 ≤ j ≤ n` the `j`-th derivative `aⱼ` of `a`
at `t₀` is the class of a smooth field `βⱼ` whose coordinates have derivatives bounded by `Mʲ`
through order `k`. Let `Q t` be the right inverse of the realization `L_(a t)` with values
`L²`-orthogonal to its kernel. If the coordinates of `exp(c ρ) f` are given by
`w : Fin 4 → H^k(ℂ)`, then those of `exp(c ρ) Qₙ f`, for the `n`-th derivative `Qₙ` of `Q` at
`t₀`, are given by some `u : Fin 4 → H^(k+1)(ℂ)` with `‖u‖ ≤ K Mⁿ ‖w‖`. That is,

`‖exp(c ρ) Qₙ f‖_(H^(k+1)) ≤ K Mⁿ ‖exp(c ρ) f‖_(H^k)`,

with `K` depending only on `m`, `R₀`, `B`, `c`, `k` and `n`. The weighted `L²` estimate is
`exists_forall_eLpNorm_exp_mul_smul_iteratedDeriv_orthogonalRightInverse_le`. -/
theorem exists_forall_norm_exp_mul_smul_iteratedDeriv_orthogonalRightInverse_le
    (m : ℕ) (R₀ B : ℝ) {c : ℝ} (hc : |c| < 1 / 2) (k n : ℕ) :
    ∃ K ≥ 0, ∀ (x : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ), ContDiff ℝ ∞ x →
      (∀ i n, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C) →
      (∀ i, ∀ l ≤ k, ∀ z, ‖iteratedFDeriv ℝ l (fun z ↦ x z i) z‖ ≤ B) →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (fun z ↦ D.count z) → (∀ b ∈ D, ‖b‖ ≤ R₀) →
      ∀ (a : ℝ → Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤) (t₀ : ℝ), a t₀ =ᵐ[μ⊤] x →
      ContDiffAt ℝ n a t₀ → ∀ (β : ℕ → ℂ → EuclideanSpace ℝ (Fin 4)) (M : ℝ),
      (∀ j ∈ Finset.Icc 1 n, iteratedDeriv j a t₀ =ᵐ[μ⊤] β j) →
      (∀ j ∈ Finset.Icc 1 n, ContDiff ℝ ∞ (β j)) →
      (∀ j ∈ Finset.Icc 1 n, ∀ i, ∀ l ≤ k, ∀ z,
        ‖iteratedFDeriv ℝ l (fun z ↦ β j z i) z‖ ≤ M ^ j) →
      ∀ (f : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) (w : Fin 4 → H^{(k : ℝ)}(ℂ)),
      (∀ i, ⇑(inclusionLp (Nat.cast_nonneg k) (w i)) =ᵐ[volume]
        fun z ↦ ((Real.exp (c * √(1 + ‖z‖ ^ 2)) • f z) i : ℂ)) →
      ∃ u : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
        (∀ i, ⇑(inclusionLp (by positivity) (u i)) =ᵐ[volume]
          fun z ↦ ((Real.exp (c * √(1 + ‖z‖ ^ 2)) • sobolevFieldValues
            (iteratedDeriv n (fun t ↦ orthogonalRightInverse sobolevFieldValues
              (sobolevGaugeFixedOperator (a t))) t₀ f) z) i : ℂ)) ∧
        ‖u‖ ≤ K * M ^ n * ‖w‖ := by
  obtain ⟨K, hK₀, hK⟩ := exists_forall_norm_exp_mul_smul_iteratedDeriv_le m R₀ B hc k n
  exact ⟨K, hK₀, fun x D hx hbound hxb hsol hframe hD hD₀ a t₀ hax ha β M hb hβ hβb ↦
    (hK x D hx hbound hxb hsol hframe hD hD₀ a t₀ hax ha β M hb hβ hβb).1⟩

/-- **The weighted Sobolev estimate for the derivatives of every order of the orthogonal kernel
projections, uniformly over a window of divisors.** For every degree `m`, radius `R₀`, bound `B`,
rate `|c| < 1/2` and orders `k` and `n` there is a constant `K` with the following property, where
`ρ(z) = √(1 + |z|²)`. Let `x` be a smooth plane vortex with the degree-`m` end framing whose zeros
lie in the closed disc of radius `R₀` and whose coordinates have bounded derivatives of every
order, bounded by `B` through order `k`. Let `a` be a curve of `L∞` coefficients, `Cⁿ` at `t₀`,
with `a t₀` the class of `x`, and suppose that for `1 ≤ j ≤ n` the `j`-th derivative `aⱼ` of `a`
at `t₀` is the class of a smooth field `βⱼ` whose coordinates have derivatives bounded by `Mʲ`
through order `k`. Let `π t` be the projection of `H¹(ℂ)⁴` onto the kernel of the realization
`L_(a t)` along its `L²`-orthogonal complement. If `exp(c ρ) e` is square integrable, then the
coordinates of `exp(c ρ) πₙ e`, for the `n`-th derivative `πₙ` of `π` at `t₀`, are given by some
`u : Fin 4 → H^(k+1)(ℂ)` with `‖u‖ ≤ K Mⁿ ‖exp(c ρ) e‖₂`. That is,

`‖exp(c ρ) πₙ e‖_(H^(k+1)) ≤ K Mⁿ ‖exp(c ρ) e‖₂`,

with `K` depending only on `m`, `R₀`, `B`, `c`, `k` and `n`. The weighted `L²` estimate is
`exists_forall_eLpNorm_exp_mul_smul_iteratedDeriv_orthogonalKerProjection_le`. -/
theorem exists_forall_norm_exp_mul_smul_iteratedDeriv_orthogonalKerProjection_le
    (m : ℕ) (R₀ B : ℝ) {c : ℝ} (hc : |c| < 1 / 2) (k n : ℕ) :
    ∃ K ≥ 0, ∀ (x : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ), ContDiff ℝ ∞ x →
      (∀ i n, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C) →
      (∀ i, ∀ l ≤ k, ∀ z, ‖iteratedFDeriv ℝ l (fun z ↦ x z i) z‖ ≤ B) →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (fun z ↦ D.count z) → (∀ b ∈ D, ‖b‖ ≤ R₀) →
      ∀ (a : ℝ → Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤) (t₀ : ℝ), a t₀ =ᵐ[μ⊤] x →
      ContDiffAt ℝ n a t₀ → ∀ (β : ℕ → ℂ → EuclideanSpace ℝ (Fin 4)) (M : ℝ),
      (∀ j ∈ Finset.Icc 1 n, iteratedDeriv j a t₀ =ᵐ[μ⊤] β j) →
      (∀ j ∈ Finset.Icc 1 n, ContDiff ℝ ∞ (β j)) →
      (∀ j ∈ Finset.Icc 1 n, ∀ i, ∀ l ≤ k, ∀ z,
        ‖iteratedFDeriv ℝ l (fun z ↦ β j z i) z‖ ≤ M ^ j) →
      ∀ e : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2,
      MemLp (fun z ↦ Real.exp (c * √(1 + ‖z‖ ^ 2)) • sobolevFieldValues e z) 2 volume →
      ∃ u : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
        (∀ i, ⇑(inclusionLp (by positivity) (u i)) =ᵐ[volume]
          fun z ↦ ((Real.exp (c * √(1 + ‖z‖ ^ 2)) • sobolevFieldValues
            (iteratedDeriv n (fun t ↦ orthogonalKerProjection sobolevFieldValues
              (sobolevGaugeFixedOperator (a t))) t₀ e) z) i : ℂ)) ∧
        ‖u‖ ≤ K * M ^ n * (eLpNorm (fun z ↦ Real.exp (c * √(1 + ‖z‖ ^ 2)) •
          sobolevFieldValues e z) 2 volume).toReal := by
  obtain ⟨K, hK₀, hK⟩ := exists_forall_norm_exp_mul_smul_iteratedDeriv_le m R₀ B hc k n
  exact ⟨K, hK₀, fun x D hx hbound hxb hsol hframe hD hD₀ a t₀ hax ha β M hb hβ hβb ↦
    (hK x D hx hbound hxb hsol hframe hD hD₀ a t₀ hax ha β M hb hβ hβb).2⟩

end TauCeti.Vortex
