/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Vortex.ParameterDerivative
import TauCeti.Analysis.Calculus.IteratedFDeriv.Adjoint
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.Fredholm.OrthogonalSplitting.IteratedDeriv
import TauCeti.Analysis.PDE.Vortex.ParameterDerivative.Adjoint.Sobolev
import TauCeti.Analysis.PDE.Vortex.ParameterDerivative.IteratedDeriv
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Exp
import TauCeti.MeasureTheory.Measure.Restrict

/-!
# Weighted Sobolev estimates for the adjoint vortex right inverses at every order

At a smooth plane vortex `x` with `L∞` class `a`, the realization `L_a : H¹(ℂ)⁴ → L²(ℂ; ℝ⁴)` of the
gauge-fixed operator is Fredholm and onto, with kernel projection `π` along the `L²`-orthogonal
complement and right inverse `Q` with values in that complement. Read `Q` as an operator `ι ∘ Q` on
`L²(ℂ; ℝ⁴)` through the values `ι` of the fields, with Hilbert space adjoint `Q†`. Along a curve
`t ↦ a(t)` of coefficients, `Cⁿ` at `t₀`, write `aⱼ`, `Qⱼ`, `πⱼ` and `(Q†)ⱼ` for the `j`-th
derivatives at `t₀`. Gluing plane vortices into solutions of the four-dimensional equations uses
these operators and their parameter derivatives of every finite order on errors that decay like
`exp(-c ρ)`, `ρ(z) = √(1 + |z|²)`, `|c| < 1/2`. The weighted Sobolev estimates for `Q†` and `(Q†)'`
are in `TauCeti.Analysis.PDE.Vortex.ParameterDerivative.Adjoint.Sobolev`, and those for `(Q†)''` in
`TauCeti.Analysis.PDE.Vortex.ParameterDerivative.Adjoint.Second`. This file proves the duality
`(Q†)ₙ = (ι ∘ Qₙ)†` (`TauCeti.Vortex.iteratedDeriv_adjoint_orthogonalRightInverse`), the radial
weighted `L²` estimate `‖exp(c ρ) (Q†)ₙ g‖₂ ≤ K Mⁿ ‖exp(c ρ) g‖₂` when `‖aⱼ‖∞ ≤ Mʲ` for `1 ≤ j ≤ n`
(`exists_forall_eLpNorm_exp_mul_smul_iteratedDeriv_adjoint_orthogonalRightInverse_le`)—uniform at
fixed degree `m` over smooth vortices with bounded coordinate derivatives of every order whose zeros
lie in a fixed disc of radius `R₀`, with `K` depending only on `m`, `R₀`, `c` and `n`—and the
weighted Sobolev estimate at every order: if in addition the coordinates of `x` have derivatives
bounded by `B` through order `k` and each `aⱼ`, `1 ≤ j ≤ n`, is the class of a smooth field whose
coordinates have derivatives bounded by `Mʲ` through order `k`, then

`‖exp(c ρ) (Q†)ₙ g‖_(H^(k+1)) ≤ K Mⁿ ‖exp(c ρ) g‖_(H^k)`

(`TauCeti.Vortex.exists_forall_norm_exp_mul_smul_iteratedDeriv_adjoint_orthogonalRightInverse_le`),
with `K` depending only on the degree `m`, a radius `R₀` containing the zeros, a bound `B` on the
derivatives of the vortex through order `k`, `c`, `k` and `n`. It holds uniformly over a window of
divisors, collisions included.

Let `y₀` be the kernel element whose values are the `L²`-orthogonal projection of `g` onto the
values of the kernel. Differentiating `L Q = 1` `n` times gives the component
`-Q (∑_{i<n} C(n,i) Z(a_(n-i), Qᵢ f))` of `Qₙ f` orthogonal to the kernel, where `Z` is the
zeroth-order part of the operator; its kernel component pairs with `g` as with `y₀`, and
`⟪Qₙ f, y₀⟫ = -∑_{i<n} C(n,i) ⟪Qᵢ f, π_(n-i) y₀⟫`. Since `(Q†)ᵢ = (ι ∘ Qᵢ)†`
(`TauCeti.Vortex.iteratedDeriv_adjoint_orthogonalRightInverse`), duality gives

`(Q†)ₙ g = -∑_{i<n} C(n,i) (Q†)ᵢ (Z(a_(n-i), ·)† (Q† g) + π_(n-i) y₀)`.

The weighted Sobolev estimates for `Q†`, for multiplication by the transposed matrix
`Z(a_(n-i), ·)†` and for `π_(n-i)` on the decaying kernel element `y₀`
(`TauCeti.Vortex.exists_forall_norm_exp_mul_smul_iteratedDeriv_orthogonalKerProjection_le`) place
the argument of `(Q†)ᵢ` in weighted `H^k` at the cost `M^(n-i)`, and induction on `n` concludes.

The induction uses the weight only through the weighted Sobolev estimates for `Q†`, for the
projection `y₀` and for the `πⱼ`, so it is proved for every weight `exp(c φ)` satisfying them
(`TauCeti.Vortex.exists_norm_exp_mul_smul_iteratedDeriv_adjoint_orthogonalRightInverse_le`). The
window estimate above is its instance at `φ = ρ`; with the weight centred on the zeros it gives
the estimate uniform over the moduli space in
`TauCeti.Analysis.PDE.Vortex.ParameterDerivative.Adjoint.ZeroCentred`.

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

/-- **The derivatives of every order of the adjoints of the orthogonal right inverses.** Let `x` be
a smooth plane vortex with the degree-`m` end framing, `a` a curve of `L∞` coefficients, `Cⁿ` at
`t₀`, with `a t₀` the class of `x`, and `Q t` the right inverse of the realization `L_(a t)` with
values `L²`-orthogonal to its kernel, read as an operator `ι ∘ Q t` on `L²(ℂ; ℝ⁴)` through the
values `ι` of the fields. Then the `n`-th derivative of the adjoints at `t₀` is the adjoint of the
`n`-th derivative of `Q`: `(Q†)ₙ = (ι ∘ Qₙ)†`. -/
theorem iteratedDeriv_adjoint_orthogonalRightInverse {m : ℕ}
    {x : ℂ → EuclideanSpace ℝ (Fin 4)} (hx : ContDiff ℝ ∞ x) (hsol : ∀ z, equation x z = 0)
    (hframe : Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1))
    {a : ℝ → Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤} {t₀ : ℝ} (hax : a t₀ =ᵐ[μ⊤] x) {n : ℕ}
    (ha : ContDiffAt ℝ n a t₀) :
    iteratedDeriv n (fun t ↦ ContinuousLinearMap.adjoint (sobolevFieldValues ∘L
      orthogonalRightInverse sobolevFieldValues (sobolevGaugeFixedOperator (a t)))) t₀ =
      ContinuousLinearMap.adjoint (sobolevFieldValues ∘L iteratedDeriv n (fun t ↦
        orthogonalRightInverse sobolevFieldValues (sobolevGaugeFixedOperator (a t))) t₀) := by
  have hQ := (contDiffAt_adjoint_orthogonalRightInverse hx hsol hframe hax ha).1
  -- The derivatives of the adjoints are the adjoints of the derivatives of `ι ∘ Q`.
  rw [TauCeti.iteratedDeriv_adjoint]
  simpa only [Function.comp_def, compL_apply] using
    congrArg ContinuousLinearMap.adjoint
      ((compL ℝ _ _ _ sobolevFieldValues).iteratedDeriv_comp_left hQ le_rfl)

/-- **The weighted estimate for the derivatives of every order of the adjoints of the orthogonal
right inverses, uniformly over a window of divisors.** For every degree `m`, radius `R₀`, rate
`|c| < 1/2` and order `n` there is a constant `K` with the following property, where
`ρ(z) = √(1 + |z|²)`. Let `x` be a smooth plane vortex with the degree-`m` end framing whose zeros
lie in the closed disc of radius `R₀` and whose coordinates have bounded derivatives of every
order. Let `a` be a curve of `L∞` coefficients, `Cⁿ` at `t₀`, with `a t₀` the class of `x` and
`‖aⱼ‖∞ ≤ Mʲ` for `1 ≤ j ≤ n`, where `aⱼ` is the `j`-th derivative of `a` at `t₀`, and let `Q t` be
the right inverse of the realization `L_(a t)` with values `L²`-orthogonal to its kernel, read as an
operator on `L²(ℂ; ℝ⁴)` through the values of the fields. Then the `n`-th derivative `(Q†)ₙ` of the
adjoints at `t₀` satisfies

`‖exp(c ρ) (Q†)ₙ g‖₂ ≤ K Mⁿ ‖exp(c ρ) g‖₂`

for every `g ∈ L²`, where either side may be infinite. -/
theorem exists_forall_eLpNorm_exp_mul_smul_iteratedDeriv_adjoint_orthogonalRightInverse_le
    (m : ℕ) (R₀ : ℝ) {c : ℝ} (hc : |c| < 1 / 2) (n : ℕ) :
    ∃ K : ℝ≥0, ∀ (x : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ), ContDiff ℝ ∞ x →
      (∀ i n, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C) →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (fun z ↦ D.count z) → (∀ b ∈ D, ‖b‖ ≤ R₀) →
      ∀ (a : ℝ → Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤) (t₀ : ℝ), a t₀ =ᵐ[μ⊤] x →
      ContDiffAt ℝ n a t₀ → ∀ M : ℝ≥0, (∀ j ∈ Finset.Icc 1 n, ‖iteratedDeriv j a t₀‖₊ ≤ M ^ j) →
      ∀ g : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤,
        eLpNorm (fun z ↦ Real.exp (c * √(1 + ‖z‖ ^ 2)) •
          iteratedDeriv n (fun t ↦ ContinuousLinearMap.adjoint (sobolevFieldValues ∘L
            orthogonalRightInverse sobolevFieldValues (sobolevGaugeFixedOperator (a t)))) t₀ g z)
            2 volume ≤
          K * M ^ n * eLpNorm (fun z ↦ Real.exp (c * √(1 + ‖z‖ ^ 2)) • g z) 2 volume := by
  obtain ⟨K, hK⟩ := exists_forall_eLpNorm_exp_mul_smul_iteratedDeriv_orthogonalRightInverse_le
    m R₀ (c := -c) (by rwa [abs_neg]) n
  refine ⟨K, fun x D hx hbound hsol hframe hD hD₀ a t₀ hax ha M hb g ↦ ?_⟩
  -- `(Q†)ₙ = (ι ∘ Qₙ)†`, and `ι ∘ Qₙ` is estimated at the rate `-c`.
  rw [iteratedDeriv_adjoint_orthogonalRightInverse hx hsol hframe hax ha]
  refine ContinuousLinearMap.eLpNorm_exp_mul_smul_adjoint_apply_le_restrict_coe_opens_top _
    (fun f ↦ ?_) g
  have h := hK x D hx hbound hsol hframe hD hD₀ a t₀ hax ha M hb f
  simpa only [ContinuousLinearMap.comp_apply, ENNReal.coe_mul, ENNReal.coe_pow] using h

/-- **The pairing of the derivatives of every order of the right inverses.** Let `x` be a smooth
plane vortex with the degree-`m` end framing, `a` a curve of `L∞` coefficients, `Cⁿ` at `t₀`, with
`a t₀` the class of `x`, and `Q t` the right inverse of the realization `L_(a t)` with values
`L²`-orthogonal to its kernel. Let `y₀` be a kernel element of `L_(a t₀)` whose values are the
`L²`-orthogonal projection of `g` onto the values of the kernel. Then for `n ≠ 0`

`⟪g, Qₙ f⟫ = -∑_{i<n} C(n,i) (⟪g, Q₀ (Z(a_(n-i), Qᵢ f))⟫ + ⟪Qᵢ f, π_(n-i) y₀⟫)`,

where `aⱼ`, `Qᵢ` and `πⱼ` are the derivatives of `a`, `Q` and the orthogonal kernel projections at
`t₀`. Indeed `Qₙ f = -Q₀ (∑_{i<n} C(n,i) Z(a_(n-i), Qᵢ f))` up to its kernel component, which pairs
with `g` as with `y₀`, and `⟪Qₙ f, y₀⟫ = -∑_{i<n} C(n,i) ⟪Qᵢ f, π_(n-i) y₀⟫`. -/
private theorem inner_sobolevFieldValues_iteratedDeriv_orthogonalRightInverse_apply_eq {m : ℕ}
    {x : ℂ → EuclideanSpace ℝ (Fin 4)} (hx : ContDiff ℝ ∞ x) (hsol : ∀ z, equation x z = 0)
    (hframe : Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1))
    {a : ℝ → Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤} {t₀ : ℝ} (hax : a t₀ =ᵐ[μ⊤] x) {n : ℕ}
    (ha : ContDiffAt ℝ n a t₀) (hn : n ≠ 0) (g : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤)
    {y₀ : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2} (hy₀ : y₀ ∈ (sobolevGaugeFixedOperator (a t₀)).ker)
    (horth : ∀ y ∈ (sobolevGaugeFixedOperator (a t₀)).ker,
      ⟪g - sobolevFieldValues y₀, sobolevFieldValues y⟫ = 0)
    (f : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) :
    ⟪g, sobolevFieldValues (iteratedDeriv n (fun t ↦ orthogonalRightInverse sobolevFieldValues
      (sobolevGaugeFixedOperator (a t))) t₀ f)⟫ =
      -∑ i ∈ Finset.range n, (n.choose i : ℝ) * (⟪g, sobolevFieldValues
        (orthogonalRightInverse sobolevFieldValues (sobolevGaugeFixedOperator (a t₀))
          (gaugeFixedZerothOrder.holderL μ⊤ ∞ 2 2 (iteratedDeriv (n - i) a t₀)
            (sobolevFieldValues (iteratedDeriv i (fun t ↦ orthogonalRightInverse
              sobolevFieldValues (sobolevGaugeFixedOperator (a t))) t₀ f))))⟫ +
        ⟪sobolevFieldValues (iteratedDeriv i (fun t ↦ orthogonalRightInverse sobolevFieldValues
          (sobolevGaugeFixedOperator (a t))) t₀ f), sobolevFieldValues (iteratedDeriv (n - i)
            (fun t ↦ orthogonalKerProjection sobolevFieldValues
              (sobolevGaugeFixedOperator (a t))) t₀ y₀)⟫) := by
  obtain ⟨hT, hsurj⟩ := isFredholm_and_surjective_sobolevGaugeFixedOperator hx hsol hframe hax
  have hd : ContDiffAt ℝ n (fun t ↦ sobolevGaugeFixedOperator (a t)) t₀ :=
    contDiff_sobolevGaugeFixedOperator.contDiffAt.comp t₀ ha
  have := hT.finite_ker
  have hπ := isOrthogonalKerProjection_orthogonalKerProjection sobolevFieldValues_injective
    (sobolevGaugeFixedOperator (a t₀))
  set Q := fun j ↦ iteratedDeriv j (fun t ↦ orthogonalRightInverse sobolevFieldValues
    (sobolevGaugeFixedOperator (a t))) t₀
  set π := orthogonalKerProjection sobolevFieldValues (sobolevGaugeFixedOperator (a t₀))
  set S := fun j ↦ gaugeFixedZerothOrder.holderL μ⊤ ∞ 2 2 (iteratedDeriv j a t₀)
  -- `ι (Qₙ f) = -Q₀ (∑_{i<n} C(n,i) Z(a_(n-i), Qᵢ f)) + ι (π (Qₙ f))`.
  have hsplit := hT.sub_orthogonalKerProjection_iteratedDeriv_orthogonalRightInverse_apply
    sobolevFieldValues_injective hsurj hd hn f
  have hT' : ∑ i ∈ Finset.range n, n.choose i • iteratedDeriv (n - i)
      (fun t ↦ sobolevGaugeFixedOperator (a t)) t₀ (Q i f) =
      ∑ i ∈ Finset.range n, n.choose i • S (n - i) (sobolevFieldValues (Q i f)) :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [iteratedDeriv_sobolevGaugeFixedOperator_comp_apply (ha.of_le (by norm_cast; omega))
        (by have := Finset.mem_range.1 hi; omega)]
  rw [hT'] at hsplit
  have h1 : sobolevFieldValues (Q n f) = -sobolevFieldValues (orthogonalRightInverse
      sobolevFieldValues (sobolevGaugeFixedOperator (a t₀)) (∑ i ∈ Finset.range n, n.choose i •
        S (n - i) (sobolevFieldValues (Q i f)))) + sobolevFieldValues (π (Q n f)) := by
    have h := congrArg sobolevFieldValues hsplit
    rw [map_sub, map_neg] at h
    exact sub_eq_iff_eq_add.1 h
  -- The kernel component pairs with `g` as with `y₀`, and `⟪Qₙ f, y₀⟫` is a sum of lower order.
  have h2 := horth _ (hπ.mem_ker (Q n f))
  have h3 := hπ.inner_sub_eq_zero (Q n f) y₀ hy₀
  rw [inner_sub_left] at h2
  rw [map_sub, inner_sub_left] at h3
  have hy : ⟪g, sobolevFieldValues (π (Q n f))⟫ = ⟪sobolevFieldValues (Q n f),
      sobolevFieldValues y₀⟫ := by
    linarith [real_inner_comm (sobolevFieldValues y₀) (sobolevFieldValues (π (Q n f)))]
  rw [h1, inner_add_right, inner_neg_right, hy, hT.inner_iteratedDeriv_orthogonalRightInverse_apply
    sobolevFieldValues_injective hsurj hd f hy₀, ← neg_add]
  simp only [map_sum, inner_sum, ← Nat.cast_smul_eq_nsmul ℝ, map_smul, real_inner_smul_right,
    ← Finset.sum_add_distrib, mul_add, smul_eq_mul]
  rfl

/-- **The derivatives of every order of the adjoints through those of lower order.** In the setting
of `inner_sobolevFieldValues_iteratedDeriv_orthogonalRightInverse_apply_eq`, read `Q t` as an
operator `ι ∘ Q t` on `L²(ℂ; ℝ⁴)` through the values `ι` of the fields. Then for `n ≠ 0`

`(Q†)ₙ g = -∑_{i<n} C(n,i) (Q†)ᵢ (Z(a_(n-i), ·)† (Q† g) + π_(n-i) y₀)`,

where `(Q†)ᵢ` is the `i`-th derivative of the adjoints at `t₀`. -/
private theorem iteratedDeriv_adjoint_orthogonalRightInverse_apply_eq {m : ℕ}
    {x : ℂ → EuclideanSpace ℝ (Fin 4)} (hx : ContDiff ℝ ∞ x) (hsol : ∀ z, equation x z = 0)
    (hframe : Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1))
    {a : ℝ → Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤} {t₀ : ℝ} (hax : a t₀ =ᵐ[μ⊤] x) {n : ℕ}
    (ha : ContDiffAt ℝ n a t₀) (hn : n ≠ 0) (g : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤)
    {y₀ : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2} (hy₀ : y₀ ∈ (sobolevGaugeFixedOperator (a t₀)).ker)
    (horth : ∀ y ∈ (sobolevGaugeFixedOperator (a t₀)).ker,
      ⟪g - sobolevFieldValues y₀, sobolevFieldValues y⟫ = 0) :
    iteratedDeriv n (fun t ↦ ContinuousLinearMap.adjoint (sobolevFieldValues ∘L
      orthogonalRightInverse sobolevFieldValues (sobolevGaugeFixedOperator (a t)))) t₀ g =
      -∑ i ∈ Finset.range n, n.choose i • iteratedDeriv i (fun t ↦ ContinuousLinearMap.adjoint
        (sobolevFieldValues ∘L orthogonalRightInverse sobolevFieldValues
          (sobolevGaugeFixedOperator (a t)))) t₀
        (ContinuousLinearMap.adjoint (gaugeFixedZerothOrder.holderL μ⊤ ∞ 2 2
            (iteratedDeriv (n - i) a t₀)) (ContinuousLinearMap.adjoint (sobolevFieldValues ∘L
              orthogonalRightInverse sobolevFieldValues (sobolevGaugeFixedOperator (a t₀))) g) +
          sobolevFieldValues (iteratedDeriv (n - i) (fun t ↦ orthogonalKerProjection
            sobolevFieldValues (sobolevGaugeFixedOperator (a t))) t₀ y₀)) := by
  -- `(Q†)ᵢ = (ι ∘ Qᵢ)†` for every `i ≤ n`.
  have hadj (i : ℕ) (hi : i ≤ n) : iteratedDeriv i (fun t ↦ ContinuousLinearMap.adjoint
      (sobolevFieldValues ∘L orthogonalRightInverse sobolevFieldValues
        (sobolevGaugeFixedOperator (a t)))) t₀ =
      ContinuousLinearMap.adjoint (sobolevFieldValues ∘L iteratedDeriv i (fun t ↦
        orthogonalRightInverse sobolevFieldValues (sobolevGaugeFixedOperator (a t))) t₀) :=
    iteratedDeriv_adjoint_orthogonalRightInverse hx hsol hframe hax
      (ha.of_le (by exact_mod_cast hi))
  refine ext_inner_right ℝ fun f ↦ ?_
  rw [hadj n le_rfl, adjoint_inner_left, ContinuousLinearMap.comp_apply,
    inner_sobolevFieldValues_iteratedDeriv_orthogonalRightInverse_apply_eq hx hsol hframe hax ha hn
      g hy₀ horth f, inner_neg_left, sum_inner]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [hadj i (Finset.mem_range.1 hi).le]
  simp only [← Nat.cast_smul_eq_nsmul ℝ, real_inner_smul_left, adjoint_inner_left, inner_add_left,
    ContinuousLinearMap.comp_apply]
  congr 2
  exact real_inner_comm _ _

/-- Coordinates of `exp(c φ) Fⱼ` in `H^s(ℂ)` for `j ∈ S` give coordinates of
`exp(c φ) (-∑_{j ∈ S} rⱼ Fⱼ)`, for `Fⱼ ∈ L²`, real `rⱼ` and any weight `φ`. -/
private theorem coeFn_inclusionLp_neg_sum_ae_eq_exp_mul_smul_neg_sum {s c : ℝ} {hs : 0 ≤ s}
    {φ : ℂ → ℝ} (S : Finset ℕ) (r : ℕ → ℝ) {F : ℕ → Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤}
    {v : ℕ → H^{s}(ℂ)} {i : Fin 4} (h : ∀ j ∈ S, ⇑(inclusionLp hs (v j)) =ᵐ[volume]
      fun z ↦ ((Real.exp (c * φ z) • F j z) i : ℂ)) :
    ⇑(inclusionLp hs (-∑ j ∈ S, (r j : ℂ) • v j)) =ᵐ[volume]
      fun z ↦ ((Real.exp (c * φ z) • (-∑ j ∈ S, r j • F j) z) i : ℂ) := by
  have hF : ae volume ≤ ae μ⊤ := ae_mono (Measure.restrict_coe_opens_top _).ge
  -- Combine the generic coordinate lemmas for `-`, `∑` and `•` with the `L²` functions of
  -- `-∑ rⱼ Fⱼ` and of each `rⱼ Fⱼ`.
  filter_upwards [coeFn_inclusionLp_neg_ae_eq hs (coeFn_inclusionLp_sum_ae_eq hs S
      fun j hj ↦ coeFn_inclusionLp_smul_ae_eq hs (r j : ℂ) (h j hj)),
    (Lp.coeFn_neg (∑ j ∈ S, r j • F j)).filter_mono hF,
    (Lp.coeFn_fun_finsetSum S fun j ↦ r j • F j).filter_mono hF,
    (eventually_all_finset S).2 fun j _ ↦ (Lp.coeFn_smul (r j) (F j)).filter_mono hF]
    with z hz hz' hzs hzr
  rw [hz, hz', Pi.neg_apply, hzs, smul_neg, PiLp.neg_apply, ofReal_neg, Finset.smul_sum]
  refine congrArg Neg.neg ?_
  simp only [WithLp.ofLp_sum, Finset.sum_apply, ofReal_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  simp only [hzr j hj, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, ofReal_mul]
  ring

/-- The weighted Sobolev estimate of order `n` at the weight `exp(c φ)`, with constant `K`, for
the derivatives `(Q†)ₙ` of the adjoints of the orthogonal right inverses along every curve of
coefficients through a vortex, with derivatives `aⱼ`, `1 ≤ j ≤ n`, the classes of smooth fields
whose coordinates have derivatives bounded by `Mʲ` through order `k`, whenever `Q†` at the vortex,
the projection onto the values of the kernel and the derivatives `πⱼ`, `1 ≤ j ≤ n`, of the kernel
projections satisfy their weighted Sobolev estimates at that weight with constants `KA`, `K₀` and
`Kπⱼ`. -/
private def IsAdjointIteratedDerivSobolevBound (k : ℕ) (KA K₀ : ℝ) (Kπ : ℕ → ℝ) (n : ℕ)
    (K : ℝ) : Prop :=
  ∀ {φ : ℂ → ℝ} {c : ℝ} {m : ℕ} {x : ℂ → EuclideanSpace ℝ (Fin 4)}, ContDiff ℝ ∞ x →
    (∀ z, equation x z = 0) →
    Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
    ∀ {a : ℝ → Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤} {t₀ : ℝ}, a t₀ =ᵐ[μ⊤] x →
    ContDiffAt ℝ n a t₀ → ∀ {β : ℕ → ℂ → EuclideanSpace ℝ (Fin 4)} {M : ℝ},
    (∀ j ∈ Finset.Icc 1 n, iteratedDeriv j a t₀ =ᵐ[μ⊤] β j) →
    (∀ j ∈ Finset.Icc 1 n, ContDiff ℝ ∞ (β j)) →
    (∀ j ∈ Finset.Icc 1 n, ∀ i, ∀ l ≤ k, ∀ z,
      ‖iteratedFDeriv ℝ l (fun z ↦ β j z i) z‖ ≤ M ^ j) →
    (∀ (g : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) (w : Fin 4 → H^{(k : ℝ)}(ℂ)),
      (∀ i, ⇑(inclusionLp (Nat.cast_nonneg k) (w i)) =ᵐ[volume]
        fun z ↦ ((Real.exp (c * φ z) • g z) i : ℂ)) →
      ∃ u : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
        (∀ i, ⇑(inclusionLp (by positivity) (u i)) =ᵐ[volume]
          fun z ↦ ((Real.exp (c * φ z) • ContinuousLinearMap.adjoint
            (sobolevFieldValues ∘L orthogonalRightInverse sobolevFieldValues
              (sobolevGaugeFixedOperator (a t₀))) g z) i : ℂ)) ∧
        ‖u‖ ≤ KA * ‖w‖) →
    (∀ (g : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) (w : Fin 4 → H^{(k : ℝ)}(ℂ)),
      (∀ i, ⇑(inclusionLp (Nat.cast_nonneg k) (w i)) =ᵐ[volume]
        fun z ↦ ((Real.exp (c * φ z) • g z) i : ℂ)) →
      ∃ y₀ ∈ (sobolevGaugeFixedOperator (a t₀)).ker,
        (∀ y ∈ (sobolevGaugeFixedOperator (a t₀)).ker,
          ⟪g - sobolevFieldValues y₀, sobolevFieldValues y⟫ = 0) ∧
        ∃ u₀ : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
          (∀ i, ⇑(inclusionLp (by positivity) (u₀ i)) =ᵐ[volume]
            fun z ↦ ((Real.exp (c * φ z) • sobolevFieldValues y₀ z) i : ℂ)) ∧
          ‖u₀‖ ≤ K₀ * ‖w‖) →
    (∀ j ∈ Finset.Icc 1 n, ∀ e : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2,
      MemLp (fun z ↦ Real.exp (c * φ z) • sobolevFieldValues e z) 2 volume →
      ∃ u : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
        (∀ i, ⇑(inclusionLp (by positivity) (u i)) =ᵐ[volume]
          fun z ↦ ((Real.exp (c * φ z) • sobolevFieldValues
            (iteratedDeriv j (fun t ↦ orthogonalKerProjection sobolevFieldValues
              (sobolevGaugeFixedOperator (a t))) t₀ e) z) i : ℂ)) ∧
        ‖u‖ ≤ Kπ j * M ^ j * (eLpNorm (fun z ↦ Real.exp (c * φ z) •
          sobolevFieldValues e z) 2 volume).toReal) →
    ∀ (g : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) (w : Fin 4 → H^{(k : ℝ)}(ℂ)),
      (∀ i, ⇑(inclusionLp (Nat.cast_nonneg k) (w i)) =ᵐ[volume]
        fun z ↦ ((Real.exp (c * φ z) • g z) i : ℂ)) →
      ∃ u : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
        (∀ i, ⇑(inclusionLp (by positivity) (u i)) =ᵐ[volume]
          fun z ↦ ((Real.exp (c * φ z) •
            iteratedDeriv n (fun t ↦ ContinuousLinearMap.adjoint (sobolevFieldValues ∘L
              orthogonalRightInverse sobolevFieldValues (sobolevGaugeFixedOperator (a t)))) t₀ g z)
                i : ℂ)) ∧
        ‖u‖ ≤ K * M ^ n * ‖w‖

/-- The weighted Sobolev estimate of order `0` is that of the adjoint of the right inverse. -/
private theorem isAdjointIteratedDerivSobolevBound_zero (k : ℕ) (KA K₀ : ℝ) (Kπ : ℕ → ℝ) :
    IsAdjointIteratedDerivSobolevBound k KA K₀ Kπ 0 KA := by
  intro φ c m x _ _ _ a t₀ _ _ β M _ _ _ hA _ _ g w hw
  obtain ⟨u, hu, hun⟩ := hA g w hw
  exact ⟨u, by simpa only [iteratedDeriv_zero] using hu, by rwa [pow_zero, mul_one]⟩

/-- **The terms of the induction step.** Suppose the weighted Sobolev estimate of order `i < n`
for the adjoints holds with constant `Kᵢ`. Then there is a constant `C` with the following
property, in the setting of `IsAdjointIteratedDerivSobolevBound` at order `n`. If the coordinates
of `exp(c φ) h` and `exp(c φ) y₀` in `H^(k+1)(ℂ)` are given by `u` and `u₀`, then those of
`exp(c φ) (Q†)ᵢ (Z(a_(n-i), ·)† h + π_(n-i) y₀)` are given by some `U` with
`‖U‖ ≤ C Mⁿ (‖u‖ + ‖u₀‖)`. -/
private theorem exists_forall_exists_inclusionLp_ae_eq_iteratedDeriv_adjoint_add (k : ℕ)
    {KA K₀ : ℝ} {Kπ : ℕ → ℝ} (hKπ : ∀ j, 0 ≤ Kπ j) {i n : ℕ} (hi : i < n) {Kᵢ : ℝ}
    (hKᵢ : 0 ≤ Kᵢ) (hK : IsAdjointIteratedDerivSobolevBound k KA K₀ Kπ i Kᵢ) :
    ∃ C ≥ 0, ∀ {φ : ℂ → ℝ} {c : ℝ} {m : ℕ} {x : ℂ → EuclideanSpace ℝ (Fin 4)}, ContDiff ℝ ∞ x →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      ∀ {a : ℝ → Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤} {t₀ : ℝ}, a t₀ =ᵐ[μ⊤] x →
      ContDiffAt ℝ n a t₀ → ∀ {β : ℕ → ℂ → EuclideanSpace ℝ (Fin 4)} {M : ℝ}, 0 ≤ M →
      (∀ j ∈ Finset.Icc 1 n, iteratedDeriv j a t₀ =ᵐ[μ⊤] β j) →
      (∀ j ∈ Finset.Icc 1 n, ContDiff ℝ ∞ (β j)) →
      (∀ j ∈ Finset.Icc 1 n, ∀ i, ∀ l ≤ k, ∀ z,
        ‖iteratedFDeriv ℝ l (fun z ↦ β j z i) z‖ ≤ M ^ j) →
      (∀ (g : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) (w : Fin 4 → H^{(k : ℝ)}(ℂ)),
        (∀ i, ⇑(inclusionLp (Nat.cast_nonneg k) (w i)) =ᵐ[volume]
          fun z ↦ ((Real.exp (c * φ z) • g z) i : ℂ)) →
        ∃ u : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
          (∀ i, ⇑(inclusionLp (by positivity) (u i)) =ᵐ[volume]
            fun z ↦ ((Real.exp (c * φ z) • ContinuousLinearMap.adjoint
              (sobolevFieldValues ∘L orthogonalRightInverse sobolevFieldValues
                (sobolevGaugeFixedOperator (a t₀))) g z) i : ℂ)) ∧
          ‖u‖ ≤ KA * ‖w‖) →
      (∀ (g : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) (w : Fin 4 → H^{(k : ℝ)}(ℂ)),
        (∀ i, ⇑(inclusionLp (Nat.cast_nonneg k) (w i)) =ᵐ[volume]
          fun z ↦ ((Real.exp (c * φ z) • g z) i : ℂ)) →
        ∃ y₀ ∈ (sobolevGaugeFixedOperator (a t₀)).ker,
          (∀ y ∈ (sobolevGaugeFixedOperator (a t₀)).ker,
            ⟪g - sobolevFieldValues y₀, sobolevFieldValues y⟫ = 0) ∧
          ∃ u₀ : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
            (∀ i, ⇑(inclusionLp (by positivity) (u₀ i)) =ᵐ[volume]
              fun z ↦ ((Real.exp (c * φ z) • sobolevFieldValues y₀ z) i : ℂ)) ∧
            ‖u₀‖ ≤ K₀ * ‖w‖) →
      (∀ j ∈ Finset.Icc 1 n, ∀ e : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2,
        MemLp (fun z ↦ Real.exp (c * φ z) • sobolevFieldValues e z) 2 volume →
        ∃ u : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
          (∀ i, ⇑(inclusionLp (by positivity) (u i)) =ᵐ[volume]
            fun z ↦ ((Real.exp (c * φ z) • sobolevFieldValues
              (iteratedDeriv j (fun t ↦ orthogonalKerProjection sobolevFieldValues
                (sobolevGaugeFixedOperator (a t))) t₀ e) z) i : ℂ)) ∧
          ‖u‖ ≤ Kπ j * M ^ j * (eLpNorm (fun z ↦ Real.exp (c * φ z) •
            sobolevFieldValues e z) 2 volume).toReal) →
      ∀ (h : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) (y₀ : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2)
        (u u₀ : Fin 4 → H^{(k : ℝ) + 1}(ℂ)),
      (∀ l, ⇑(inclusionLp (by positivity) (u l)) =ᵐ[volume]
        fun z ↦ ((Real.exp (c * φ z) • h z) l : ℂ)) →
      (∀ l, ⇑(inclusionLp (by positivity) (u₀ l)) =ᵐ[volume]
        fun z ↦ ((Real.exp (c * φ z) • sobolevFieldValues y₀ z) l : ℂ)) →
      ∃ U : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
        (∀ l, ⇑(inclusionLp (by positivity) (U l)) =ᵐ[volume]
          fun z ↦ ((Real.exp (c * φ z) •
            iteratedDeriv i (fun t ↦ ContinuousLinearMap.adjoint (sobolevFieldValues ∘L
              orthogonalRightInverse sobolevFieldValues (sobolevGaugeFixedOperator (a t)))) t₀
              (ContinuousLinearMap.adjoint (gaugeFixedZerothOrder.holderL μ⊤ ∞ 2 2
                  (iteratedDeriv (n - i) a t₀)) h +
                sobolevFieldValues (iteratedDeriv (n - i) (fun t ↦ orthogonalKerProjection
                  sobolevFieldValues (sobolevGaugeFixedOperator (a t))) t₀ y₀)) z) l : ℂ)) ∧
        ‖U‖ ≤ C * M ^ n * (‖u‖ + ‖u₀‖) := by
  obtain ⟨Ct, hCt, hCtb⟩ := exists_forall_exists_inclusionLp_ae_eq_adjoint_holderL k
  have hKπn := hKπ (n - i)
  refine ⟨Kᵢ * (Ct + Kπ (n - i) * 4), by positivity, ?_⟩
  intro φ c m x hx hsol hframe a t₀ hax ha β M hM hb hβ hβb hA hy hπ h y₀ u u₀ hu hu₀
  have hk1 : (k : ℝ) ≤ k + 1 := by linarith
  have hni : n - i ∈ Finset.Icc 1 n := Finset.mem_Icc.2 ⟨by omega, Nat.sub_le n i⟩
  have hsub : Finset.Icc 1 i ⊆ Finset.Icc 1 n := Finset.Icc_subset_Icc_right hi.le
  -- `Z(a_(n-i), ·)† h` in weighted `H^k`, and `π_(n-i) y₀` in weighted `H^(k+1)`.
  obtain ⟨W, hW, hWn⟩ := hCtb _ (β (n - i)) (M ^ (n - i)) c (hb _ hni) (hβ _ hni) (hβb _ hni) h u hu
  obtain ⟨V, hV, hVn⟩ := hπ (n - i) hni y₀ (memLp_of_forall_inclusionLp_ae_eq (by positivity) hu₀)
  have hy₀ := ENNReal.toReal_le_of_le_ofReal (by positivity)
    (eLpNorm_le_of_forall_inclusionLp_ae_eq (by positivity) hu₀)
  obtain ⟨hVn', hV'⟩ := norm_inclusion_le_and_ae_eq hk1 (Nat.cast_nonneg k) hV
  -- The estimate of order `i` applies to their sum.
  obtain ⟨U, hU, hUn⟩ := hK hx hsol hframe hax (ha.of_le (by exact_mod_cast hi.le))
    (fun j hj ↦ hb j (hsub hj)) (fun j hj ↦ hβ j (hsub hj)) (fun j hj ↦ hβb j (hsub hj)) hA hy
    (fun j hj ↦ hπ j (hsub hj))
    (ContinuousLinearMap.adjoint (gaugeFixedZerothOrder.holderL μ⊤ ∞ 2 2
        (iteratedDeriv (n - i) a t₀)) h +
      sobolevFieldValues (iteratedDeriv (n - i) (fun t ↦ orthogonalKerProjection
        sobolevFieldValues (sobolevGaugeFixedOperator (a t))) t₀ y₀))
    (fun l ↦ W l + inclusion hk1 (V l)) fun l ↦
      coeFn_inclusionLp_add_ae_eq_map_add Measure.ae_le_ae_restrict_coe_opens_top
        (Nat.cast_nonneg k) (fun z ↦ (Complex.ofRealCLM.comp
          (EuclideanSpace.proj l)).toAddMonoidHom.comp
            (DistribSMul.toAddMonoidHom _ (Real.exp (c * φ z)))) (hW l) (hV' l)
  refine ⟨U, hU, hUn.trans ?_⟩
  have hWV : ‖fun l ↦ W l + inclusion hk1 (V l)‖ ≤
      M ^ (n - i) * (Ct * ‖u‖ + Kπ (n - i) * 4 * ‖u₀‖) := by
    calc ‖fun l ↦ W l + inclusion hk1 (V l)‖ ≤ ‖W‖ + ‖V‖ :=
          (norm_add_le W fun l ↦ inclusion hk1 (V l)).trans (by gcongr)
      _ ≤ Ct * M ^ (n - i) * ‖u‖ + Kπ (n - i) * M ^ (n - i) * (4 * ‖u₀‖) := add_le_add hWn
          (hVn.trans (mul_le_mul_of_nonneg_left hy₀ (mul_nonneg hKπn (pow_nonneg hM _))))
      _ = _ := by ring
  have hlin : Ct * ‖u‖ + Kπ (n - i) * 4 * ‖u₀‖ ≤ (Ct + Kπ (n - i) * 4) * (‖u‖ + ‖u₀‖) := by
    nlinarith [mul_nonneg hCt (norm_nonneg u₀), mul_nonneg hKπn (norm_nonneg u)]
  calc Kᵢ * M ^ i * ‖fun l ↦ W l + inclusion hk1 (V l)‖ ≤
        Kᵢ * M ^ i * (M ^ (n - i) * ((Ct + Kπ (n - i) * 4) * (‖u‖ + ‖u₀‖))) :=
        mul_le_mul_of_nonneg_left (hWV.trans (mul_le_mul_of_nonneg_left hlin (by positivity)))
          (by positivity)
    _ = _ := by
        rw [← pow_sub_mul_pow M hi.le]
        ring

/-- **The induction step.** The weighted Sobolev estimate of order `n ≠ 0` for the adjoints follows
from those of lower order, through
`(Q†)ₙ g = -∑_{i<n} C(n,i) (Q†)ᵢ (Z(a_(n-i), ·)† (Q† g) + π_(n-i) y₀)` and the estimates for `Q†`
and for the projection `y₀` of `g` onto the values of the kernel. -/
private theorem exists_isAdjointIteratedDerivSobolevBound_of_ne_zero (k : ℕ) {KA K₀ : ℝ}
    (hKA : 0 ≤ KA) (hK₀ : 0 ≤ K₀) {Kπ : ℕ → ℝ} (hKπ : ∀ j, 0 ≤ Kπ j) {n : ℕ} (hn : n ≠ 0)
    {K : ℕ → ℝ} (hK₀' : ∀ j < n, 0 ≤ K j)
    (hK : ∀ j < n, IsAdjointIteratedDerivSobolevBound k KA K₀ Kπ j (K j)) :
    ∃ K' ≥ 0, IsAdjointIteratedDerivSobolevBound k KA K₀ Kπ n K' := by
  choose! C hC hCb using fun i (hi : i < n) ↦
    exists_forall_exists_inclusionLp_ae_eq_iteratedDeriv_adjoint_add k hKπ hi (hK₀' i hi)
      (hK i hi)
  have hE : ∀ i ∈ Finset.range n, 0 ≤ (n.choose i : ℝ) * C i * (KA + K₀) := fun i hi ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hC i (Finset.mem_range.1 hi))) (by positivity)
  refine ⟨_, Finset.sum_nonneg hE, ?_⟩
  intro φ c m x hx hsol hframe a t₀ hax ha β M hb hβ hβb hA hy hπ g w hw
  have hM : 0 ≤ M := by
    simpa using (norm_nonneg _).trans (hβb 1 (Finset.mem_Icc.2 ⟨le_rfl,
      Nat.one_le_iff_ne_zero.2 hn⟩) 0 0 (Nat.zero_le k) 0)
  -- The projection `y₀` of `g` onto the values of the kernel, `Q† g`, and the terms of `(Q†)ₙ g`.
  obtain ⟨y₀, hy₀, horth, u₀, hu₀, hu₀n⟩ := hy g w hw
  obtain ⟨ug, hug, hugn⟩ := hA g w hw
  choose! U hU hUn using fun i (hi : i < n) ↦ hCb i hi hx hsol hframe hax ha hM hb hβ hβb hA hy
    hπ _ y₀ ug u₀ hug hu₀
  have hid := iteratedDeriv_adjoint_orthogonalRightInverse_apply_eq hx hsol hframe hax ha hn g hy₀
    horth
  simp only [← Nat.cast_smul_eq_nsmul ℝ] at hid
  refine ⟨fun l ↦ -∑ i ∈ Finset.range n, ((n.choose i : ℝ) : ℂ) • U i l, fun l ↦ ?_, ?_⟩
  · rw [hid]
    exact coeFn_inclusionLp_neg_sum_ae_eq_exp_mul_smul_neg_sum _ _ fun i hi ↦
      hU i (Finset.mem_range.1 hi) l
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg (Finset.sum_nonneg hE)
    (pow_nonneg hM n)) (norm_nonneg w))).2 fun l ↦ ?_
  rw [norm_neg, Finset.sum_mul, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  have hi' := Finset.mem_range.1 hi
  rw [norm_smul, norm_real, Real.norm_natCast]
  calc (n.choose i : ℝ) * ‖U i l‖ ≤ n.choose i * (C i * M ^ n * ((KA + K₀) * ‖w‖)) := by
        refine mul_le_mul_of_nonneg_left ((norm_le_pi_norm (U i) l).trans ((hUn i hi').trans ?_))
          (Nat.cast_nonneg _)
        exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (hC i hi') (pow_nonneg hM n))
    _ = _ := by ring

/-- The weighted Sobolev estimates for the adjoints hold at every order. -/
private theorem exists_isAdjointIteratedDerivSobolevBound (k : ℕ) {KA K₀ : ℝ} (hKA : 0 ≤ KA)
    (hK₀ : 0 ≤ K₀) {Kπ : ℕ → ℝ} (hKπ : ∀ j, 0 ≤ Kπ j) (n : ℕ) :
    ∃ K ≥ 0, IsAdjointIteratedDerivSobolevBound k KA K₀ Kπ n K := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · exact ⟨KA, hKA, isAdjointIteratedDerivSobolevBound_zero k KA K₀ Kπ⟩
    · choose! K hK₀' hK using ih
      exact exists_isAdjointIteratedDerivSobolevBound_of_ne_zero k hKA hK₀ hKπ hn hK₀' hK

/-- **The weighted Sobolev estimates for the derivatives of every order of the adjoints of the
orthogonal right inverses, for every weight.** For all orders `k` and `n` and all constants
`KA, K₀ ≥ 0` and `Kπⱼ ≥ 0` there is a constant `K` with the following property. Let `x` be a
smooth plane vortex with the degree-`m` end framing, `a` a curve of `L∞` coefficients, `Cⁿ` at
`t₀`, with `a t₀` the class of `x`, and suppose that for `1 ≤ j ≤ n` the `j`-th derivative `aⱼ`
of `a` at `t₀` is the class of a smooth field whose coordinates have derivatives bounded by `Mʲ`
through order `k`. Let `Q t`, `π t` be the orthogonal right inverse and kernel projection of the
realization `L_(a t)`, with `Q t` read as an operator on `L²(ℂ; ℝ⁴)` through the values of the
fields. Let `φ` be a real function such that, at the weight `exp(c φ)`,

* `‖exp(c φ) Q† g‖_(H^(k+1)) ≤ KA ‖exp(c φ) g‖_(H^k)` at `t₀`;
* the kernel element `y₀` whose values are the `L²`-orthogonal projection of `g` onto the values
  of the kernel at `t₀` has `‖exp(c φ) y₀‖_(H^(k+1)) ≤ K₀ ‖exp(c φ) g‖_(H^k)`;
* `‖exp(c φ) πⱼ e‖_(H^(k+1)) ≤ Kπⱼ Mʲ ‖exp(c φ) e‖₂` for the `j`-th derivatives `πⱼ`, `1 ≤ j ≤ n`,
  of the kernel projections at `t₀`,

each in the sense that the coordinates of the left side are given by elements of `H^(k+1)(ℂ)` with
these norms. Then the `n`-th derivative `(Q†)ₙ` of the adjoints at `t₀` satisfies

`‖exp(c φ) (Q†)ₙ g‖_(H^(k+1)) ≤ K Mⁿ ‖exp(c φ) g‖_(H^k)`,

in the same sense. The constant depends only on `k`, `n`, `KA`, `K₀` and the `Kπⱼ` for `1 ≤ j ≤ n`,
not on the weight, the vortex or the curve. -/
theorem exists_norm_exp_mul_smul_iteratedDeriv_adjoint_orthogonalRightInverse_le (k n : ℕ)
    {KA K₀ : ℝ} (hKA : 0 ≤ KA) (hK₀ : 0 ≤ K₀) {Kπ : ℕ → ℝ} (hKπ : ∀ j, 0 ≤ Kπ j) :
    ∃ K ≥ 0, ∀ {φ : ℂ → ℝ} {c : ℝ} {m : ℕ} {x : ℂ → EuclideanSpace ℝ (Fin 4)}, ContDiff ℝ ∞ x →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      ∀ {a : ℝ → Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤} {t₀ : ℝ}, a t₀ =ᵐ[μ⊤] x →
      ContDiffAt ℝ n a t₀ → ∀ {β : ℕ → ℂ → EuclideanSpace ℝ (Fin 4)} {M : ℝ},
      (∀ j ∈ Finset.Icc 1 n, iteratedDeriv j a t₀ =ᵐ[μ⊤] β j) →
      (∀ j ∈ Finset.Icc 1 n, ContDiff ℝ ∞ (β j)) →
      (∀ j ∈ Finset.Icc 1 n, ∀ i, ∀ l ≤ k, ∀ z,
        ‖iteratedFDeriv ℝ l (fun z ↦ β j z i) z‖ ≤ M ^ j) →
      (∀ (g : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) (w : Fin 4 → H^{(k : ℝ)}(ℂ)),
        (∀ i, ⇑(inclusionLp (Nat.cast_nonneg k) (w i)) =ᵐ[volume]
          fun z ↦ ((Real.exp (c * φ z) • g z) i : ℂ)) →
        ∃ u : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
          (∀ i, ⇑(inclusionLp (by positivity) (u i)) =ᵐ[volume]
            fun z ↦ ((Real.exp (c * φ z) • ContinuousLinearMap.adjoint
              (sobolevFieldValues ∘L orthogonalRightInverse sobolevFieldValues
                (sobolevGaugeFixedOperator (a t₀))) g z) i : ℂ)) ∧
          ‖u‖ ≤ KA * ‖w‖) →
      (∀ (g : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) (w : Fin 4 → H^{(k : ℝ)}(ℂ)),
        (∀ i, ⇑(inclusionLp (Nat.cast_nonneg k) (w i)) =ᵐ[volume]
          fun z ↦ ((Real.exp (c * φ z) • g z) i : ℂ)) →
        ∃ y₀ ∈ (sobolevGaugeFixedOperator (a t₀)).ker,
          (∀ y ∈ (sobolevGaugeFixedOperator (a t₀)).ker,
            ⟪g - sobolevFieldValues y₀, sobolevFieldValues y⟫ = 0) ∧
          ∃ u₀ : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
            (∀ i, ⇑(inclusionLp (by positivity) (u₀ i)) =ᵐ[volume]
              fun z ↦ ((Real.exp (c * φ z) • sobolevFieldValues y₀ z) i : ℂ)) ∧
            ‖u₀‖ ≤ K₀ * ‖w‖) →
      (∀ j ∈ Finset.Icc 1 n, ∀ e : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2,
        MemLp (fun z ↦ Real.exp (c * φ z) • sobolevFieldValues e z) 2 volume →
        ∃ u : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
          (∀ i, ⇑(inclusionLp (by positivity) (u i)) =ᵐ[volume]
            fun z ↦ ((Real.exp (c * φ z) • sobolevFieldValues
              (iteratedDeriv j (fun t ↦ orthogonalKerProjection sobolevFieldValues
                (sobolevGaugeFixedOperator (a t))) t₀ e) z) i : ℂ)) ∧
          ‖u‖ ≤ Kπ j * M ^ j * (eLpNorm (fun z ↦ Real.exp (c * φ z) •
            sobolevFieldValues e z) 2 volume).toReal) →
      ∀ (g : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) (w : Fin 4 → H^{(k : ℝ)}(ℂ)),
        (∀ i, ⇑(inclusionLp (Nat.cast_nonneg k) (w i)) =ᵐ[volume]
          fun z ↦ ((Real.exp (c * φ z) • g z) i : ℂ)) →
        ∃ u : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
          (∀ i, ⇑(inclusionLp (by positivity) (u i)) =ᵐ[volume]
            fun z ↦ ((Real.exp (c * φ z) •
              iteratedDeriv n (fun t ↦ ContinuousLinearMap.adjoint (sobolevFieldValues ∘L
                orthogonalRightInverse sobolevFieldValues (sobolevGaugeFixedOperator (a t)))) t₀
                  g z) i : ℂ)) ∧
          ‖u‖ ≤ K * M ^ n * ‖w‖ :=
  exists_isAdjointIteratedDerivSobolevBound k hKA hK₀ hKπ n

/-- **The weighted Sobolev estimate for the derivatives of every order of the adjoints of the
orthogonal right inverses, uniformly over a window of divisors.** For every degree `m`, radius
`R₀`, bound `B`, rate `|c| < 1/2` and orders `k` and `n` there is a constant `K` with the following
property, where `ρ(z) = √(1 + |z|²)`. Let `x` be a smooth plane vortex with the degree-`m` end
framing whose zeros lie in the closed disc of radius `R₀` and whose coordinates have bounded
derivatives of every order, bounded by `B` through order `k`. Let `a` be a curve of `L∞`
coefficients, `Cⁿ` at `t₀`, with `a t₀` the class of `x`, and suppose that for `1 ≤ j ≤ n` the
`j`-th derivative `aⱼ` of `a` at `t₀` is the class of a smooth field `βⱼ` whose coordinates have
derivatives bounded by `Mʲ` through order `k`. Let `Q t` be the right inverse of the realization
`L_(a t)` with values `L²`-orthogonal to its kernel, read as an operator on `L²(ℂ; ℝ⁴)` through the
values of the fields. If the coordinates of `exp(c ρ) g` are given by `w : Fin 4 → H^k(ℂ)`, then
those of `exp(c ρ) (Q†)ₙ g`, for the `n`-th derivative `(Q†)ₙ` of the adjoints at `t₀`, are given by
some `u : Fin 4 → H^(k+1)(ℂ)` with `‖u‖ ≤ K Mⁿ ‖w‖`. That is,

`‖exp(c ρ) (Q†)ₙ g‖_(H^(k+1)) ≤ K Mⁿ ‖exp(c ρ) g‖_(H^k)`,

with `K` depending only on `m`, `R₀`, `B`, `c`, `k` and `n`. The weighted `L²` estimate is
`exists_forall_eLpNorm_exp_mul_smul_iteratedDeriv_adjoint_orthogonalRightInverse_le`. -/
theorem exists_forall_norm_exp_mul_smul_iteratedDeriv_adjoint_orthogonalRightInverse_le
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
      ∀ (g : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) (w : Fin 4 → H^{(k : ℝ)}(ℂ)),
      (∀ i, ⇑(inclusionLp (Nat.cast_nonneg k) (w i)) =ᵐ[volume]
        fun z ↦ ((Real.exp (c * √(1 + ‖z‖ ^ 2)) • g z) i : ℂ)) →
      ∃ u : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
        (∀ i, ⇑(inclusionLp (by positivity) (u i)) =ᵐ[volume]
          fun z ↦ ((Real.exp (c * √(1 + ‖z‖ ^ 2)) •
            iteratedDeriv n (fun t ↦ ContinuousLinearMap.adjoint (sobolevFieldValues ∘L
              orthogonalRightInverse sobolevFieldValues (sobolevGaugeFixedOperator (a t)))) t₀ g z)
                i : ℂ)) ∧
        ‖u‖ ≤ K * M ^ n * ‖w‖ := by
  obtain ⟨KA, hKA, hKAb⟩ :=
    exists_forall_norm_exp_mul_smul_adjoint_orthogonalRightInverse_le_of_forall_mem_norm_le m R₀ B
      hc k
  obtain ⟨K₀, hK₀, hK₀b⟩ :=
    exists_forall_exists_mem_ker_inner_sub_eq_zero_and_inclusionLp_ae_eq m R₀ B hc k
  choose Kπ hKπ hKπb using fun j ↦
    exists_forall_norm_exp_mul_smul_iteratedDeriv_orthogonalKerProjection_le m R₀ B hc k j
  obtain ⟨K, hK, hKb⟩ :=
    exists_norm_exp_mul_smul_iteratedDeriv_adjoint_orthogonalRightInverse_le k n hKA hK₀ hKπ
  refine ⟨K, hK, fun x D hx hbound hxb hsol hframe hD hD₀ a t₀ hax ha β M hb hβ hβb ↦
    hKb (φ := fun z ↦ √(1 + ‖z‖ ^ 2)) hx hsol hframe hax ha hb hβ hβb
      (hKAb x D hx hbound hxb hsol hframe hD hD₀ (a t₀) hax)
      (hK₀b x D hx hbound hxb hsol hframe hD hD₀ (a t₀) hax) fun j hj ↦
        have hjn := (Finset.mem_Icc.1 hj).2
        hKπb j x D hx hbound hxb hsol hframe hD hD₀ a t₀ hax (ha.of_le (by exact_mod_cast hjn)) β M
          (fun i hi ↦ hb i (Finset.Icc_subset_Icc_right hjn hi))
          (fun i hi ↦ hβ i (Finset.Icc_subset_Icc_right hjn hi))
          (fun i hi ↦ hβb i (Finset.Icc_subset_Icc_right hjn hi))⟩

end TauCeti.Vortex
