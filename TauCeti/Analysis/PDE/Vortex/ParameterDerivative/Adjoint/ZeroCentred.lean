/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Vortex.ParameterDerivative
import TauCeti.Analysis.PDE.Vortex.ParameterDerivative.Adjoint.IteratedDeriv
import TauCeti.Analysis.PDE.Vortex.ParameterDerivative.Adjoint.Sobolev
import TauCeti.Analysis.PDE.Vortex.ParameterDerivative.ZeroCentred
import TauCeti.MeasureTheory.Function.L2Space.ExpWeight
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Restrict

/-!
# Weighted Sobolev estimates centred on the zeros for the adjoint vortex right inverses

At a smooth plane vortex `x` with `L∞` class `a` and zero divisor `D`, let `Q` be the right inverse
of the gauge-fixed realization `L_a : H¹(ℂ)⁴ → L²(ℂ; ℝ⁴)` with values `L²`-orthogonal to its
kernel, read as an operator on `L²(ℂ; ℝ⁴)` through the values of the fields, with Hilbert space
adjoint `Q†`. Gluing plane vortices into solutions of the four-dimensional equations applies `Q†`
and its parameter derivatives to errors that decay exponentially away from the vortex cores.

The weighted Sobolev estimates for `Q†` and its first derivative in
`TauCeti.Analysis.PDE.Vortex.ParameterDerivative.Adjoint.Sobolev` use the weight `exp(c ρ)`,
`ρ(z) = √(1 + |z|²)`, centred at the origin, so their constants are uniform only over windows of
divisors whose zeros lie in a fixed disc. This file centres the weight on the zeros instead, with
the smooth weight `exp(c Φ_D)`, where `Φ_D = softMinDist 1 D.toFinset` is the soft minimum of the
regularized distances to the zeros, within `1 + log m` of the distance to them. If the coordinates
of `x` have derivatives bounded by `B` through order `k` and `|c| < 1/2`, then

* `‖exp(c Φ_D) Q† g‖_(H^(k+1)) ≤ K ‖exp(c Φ_D) g‖_(H^k)` for every `g ∈ L²`
  (`exists_forall_norm_exp_mul_softMinDist_smul_adjoint_orthogonalRightInverse_le`),
* `‖exp(c Φ_D) (Q†)' g‖_(H^(k+1)) ≤ K M ‖exp(c Φ_D) g‖_(H^k)` for the derivative `(Q†)'` of the
  adjoints along a family of coefficients `a(p)` at `p₀` in a direction `v`, when `Da(p₀) v` is
  the class of a smooth field whose coordinates have derivatives bounded by `M` through order `k`
  (`exists_forall_norm_exp_mul_softMinDist_smul_fderiv_adjoint_orthogonalRightInverse_le`),
* `‖exp(c Φ_D) (Q†)ₙ g‖_(H^(k+1)) ≤ K Mⁿ ‖exp(c Φ_D) g‖_(H^k)` for the `n`-th derivative `(Q†)ₙ` of
  the adjoints along a curve of coefficients `a(t)` at `t₀`, when each `j`-th derivative `aⱼ`,
  `1 ≤ j ≤ n`, is the class of a smooth field whose coordinates have derivatives bounded by `Mʲ`
  through order `k`
  (`exists_forall_norm_exp_mul_softMinDist_smul_iteratedDeriv_adjoint_orthogonalRightInverse_le`),

with `K` depending only on the degree `m`, on `B`, `c` and `k`, and on `n` for the last. These
hold uniformly over the whole noncompact moduli space, including clusters of zeros that collide,
separate or move off to infinity.

The arguments are those of the window estimates. `Q†` vanishes on the values of the kernel, so
`Q† g = Q† (g - y₀)` for the kernel element `y₀` whose values are the `L²`-orthogonal projection of
`g` onto them. The decay of the kernel away from the zeros bounds `exp(c Φ_D) y₀` in `H^(k+1)` by
`‖exp(c Φ_D) g‖₂`
(`exists_forall_exists_mem_ker_inner_sub_eq_zero_and_inclusionLp_ae_eq_softMinDist`),
and on the `L²`-orthogonal complement of the kernel the estimate for `Q†` is
`exists_forall_norm_exp_mul_softMinDist_smul_adjoint_apply_le_mul_norm`. The derivative of the
adjoints is `(Q†)' g = Q† (Q (Z y₀) - Z† (Q† g))` with `Z = Z(Da(p₀) v, ·)`
(`fderiv_adjoint_orthogonalRightInverse_apply_eq`), so the estimates for `Q`, `Q†` and for
multiplication by the coefficients of `Z` and of its transpose on `H^k` give the second bound. The
steps that do not depend on the weight are those of the window estimates, stated there for any
weight (`exists_inclusionLp_ae_eq_adjoint_orthogonalRightInverse`,
`exists_inclusionLp_ae_eq_fderiv_adjoint_orthogonalRightInverse`). For the derivatives of every
order, the induction on `n` through
`(Q†)ₙ g = -∑_{i<n} C(n,i) (Q†)ᵢ (Z(a_(n-i), ·)† (Q† g) + π_(n-i) y₀)` holds for every weight
(`exists_norm_exp_mul_smul_iteratedDeriv_adjoint_orthogonalRightInverse_le`); it takes the
estimate for `Q†` (`exists_forall_norm_exp_mul_softMinDist_smul_adjoint_orthogonalRightInverse_le`),
the decay estimate for `y₀`
(`exists_forall_exists_mem_ker_inner_sub_eq_zero_and_inclusionLp_ae_eq_softMinDist`) and the
zero-centred weighted Sobolev estimates for the derivatives `πⱼ` of the kernel projections
(`exists_forall_norm_exp_mul_softMinDist_smul_iteratedDeriv_orthogonalKerProjection_le`).

## References

* C. H. Taubes, *Gr ⇒ SW: from pseudo-holomorphic curves to Seiberg–Witten solutions*,
  J. Differential Geom. 51 (1999), 203–334.
-/

public section

noncomputable section

namespace TauCeti.Vortex

open Complex MeasureTheory Filter TopologicalSpace ContinuousLinearMap Metric BesselPotentialSpace
open scoped ENNReal NNReal Topology RealInnerProductSpace ContDiff BesselPotentialSpace

local notation "μ⊤" => Measure.restrict (volume : Measure ℂ) ((⊤ : Opens ℂ) : Set ℂ)

/-- **The projection onto the values of the kernel, with weights centred on the zeros, uniformly
over the moduli space.** For every degree `m`, bound `B`, rate `|c| < 1/2` and order `k` there is a
constant `K` with the following property. Let `x` be a smooth plane vortex with the degree-`m` end
framing and zero divisor `D` whose coordinates have bounded derivatives of every order, bounded by
`B` through order `k`, let `Φ_D = softMinDist 1 D.toFinset` and let `a` be the `L∞` class of `x`.
If the coordinates of `exp(c Φ_D) g` are given by `w : Fin 4 → H^k(ℂ)`, then the kernel element
`y₀` of the realization `L_a` whose values are the `L²`-orthogonal projection of `g` onto the values
of the kernel has `exp(c Φ_D) y₀` with coordinates `u₀ : Fin 4 → H^(k+1)(ℂ)`, `‖u₀‖ ≤ K ‖w‖`. Over a
window of divisors with the weight centred at the origin this is
`exists_forall_exists_mem_ker_inner_sub_eq_zero_and_inclusionLp_ae_eq`. -/
theorem exists_forall_exists_mem_ker_inner_sub_eq_zero_and_inclusionLp_ae_eq_softMinDist
    (m : ℕ) (B : ℝ) {c : ℝ} (hc : |c| < 1 / 2) (k : ℕ) :
    ∃ K ≥ 0, ∀ (x : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ), ContDiff ℝ ∞ x →
      (∀ i n, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C) →
      (∀ i, ∀ n ≤ k, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ B) →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (fun z ↦ D.count z) →
      ∀ a : Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤, a =ᵐ[μ⊤] x →
      ∀ (g : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) (w : Fin 4 → H^{(k : ℝ)}(ℂ)),
      (∀ i, ⇑(inclusionLp (Nat.cast_nonneg k) (w i)) =ᵐ[volume]
        fun z ↦ ((Real.exp (c * softMinDist 1 D.toFinset z) • g z) i : ℂ)) →
      ∃ y₀ ∈ (sobolevGaugeFixedOperator a).ker,
        (∀ y ∈ (sobolevGaugeFixedOperator a).ker,
          ⟪g - sobolevFieldValues y₀, sobolevFieldValues y⟫ = 0) ∧
        ∃ u₀ : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
          (∀ i, ⇑(inclusionLp (by positivity) (u₀ i)) =ᵐ[volume]
            fun z ↦ ((Real.exp (c * softMinDist 1 D.toFinset z) • sobolevFieldValues y₀ z) i :
              ℂ)) ∧
          ‖u₀‖ ≤ K * ‖w‖ := by
  obtain ⟨kc, kn, _, _, hest⟩ := exists_forall_ker_and_orthogonalRightInverse_infDist_le m hc
  obtain ⟨K₁, hK₁, hK₁b⟩ :=
    exists_forall_exists_inclusionLp_ae_eq_and_norm_le_add_eLpNorm_exp_mul_softMinDist_smul k
      one_pos B c
  set E : ℝ≥0 := Real.toNNReal (Real.exp (|c| * (√1 + Real.log m)))
  refine ⟨K₁ * (4 * (E ^ 2 * (kc * kn) : ℝ≥0)), by positivity, ?_⟩
  intro x D hx hbound hxb hsol hframe hD a hax g w hw
  obtain ⟨hkc, hkn, -, -⟩ := hest x D hx hbound hsol hframe hD a hax
  have := (isFredholm_and_surjective_sobolevGaugeFixedOperator hx hsol hframe hax).1.finite_ker
  -- `‖y₀‖₂² ≤ |⟪y₀, g⟫|`, so the decay of the kernel away from the zeros bounds
  -- `‖exp(c d_D) y₀‖₂` by `‖exp(c d_D) g‖₂`, and the bound passes to the comparable weight
  -- `exp(c Φ_D)`.
  obtain ⟨y₀, hy₀, horth, hinner⟩ := exists_mem_ker_inner_sub_eq_zero_and_sq_norm_le_abs_inner a g
  have hec := TauCeti.eLpNorm_exp_mul_smul_le_of_sq_le_abs_inner (hkc y₀ hy₀) (hkn y₀ hy₀) hinner
  simp only [eLpNorm_restrict_coe_opens_top] at hec
  obtain ⟨hem, hen⟩ := memLp_and_toReal_eLpNorm_le_of_eLpNorm_le_mul (by positivity)
    (eLpNorm_exp_mul_softMinDist_smul_le zero_le_one
      (hD.card_toFinset_le_of_tendsto_mul_inv_pow hframe)
      ((Lp.aestronglyMeasurable g).mono_measure (Measure.restrict_coe_opens_top _).ge)
      ((Lp.aestronglyMeasurable _).mono_measure (Measure.restrict_coe_opens_top _).ge) hec)
    (eLpNorm_le_of_forall_inclusionLp_ae_eq (Nat.cast_nonneg k) hw)
  -- `y₀` is a weak solution of `L_x Y = 0`, so the weighted elliptic estimate applies.
  obtain ⟨u₀, hu₀, hu₀n⟩ := hK₁b D.toFinset x hx hxb (0 : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) _
    ((Lp.memLp _).mono_measure (Measure.restrict_coe_opens_top _).ge)
    ((Lp.memLp _).mono_measure (Measure.restrict_coe_opens_top _).ge) (fun η hη hηc ↦ by
      rw [integral_inner_sobolevFieldValues_gaugeFixedAdjoint hx.continuous hax y₀ hη hηc,
        ← ContinuousLinearMap.coe_coe (sobolevGaugeFixedOperator a), LinearMap.mem_ker.1 hy₀])
    hem 0 fun i ↦ .of_forall fun z ↦ by simp
  refine ⟨y₀, hy₀, horth, u₀, hu₀, hu₀n.trans ?_⟩
  rw [norm_zero, zero_add, mul_assoc]
  gcongr
  exact hen.trans_eq (by push_cast; ring)

/-- `exists_forall_norm_exp_mul_softMinDist_smul_adjoint_apply_le_mul_norm` for a measure equal to
the volume, such as the volume restricted to the whole plane, in which the values of the fields of
`H¹(ℂ)⁴` are taken. -/
private theorem exists_forall_norm_exp_mul_softMinDist_smul_adjoint_apply_le_mul_norm_of_eq_volume
    (m : ℕ) (B : ℝ) {c : ℝ} (hc : |c| < 1 / 2) (k : ℕ) :
    ∃ K ≥ 0, ∀ (x : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ), ContDiff ℝ ∞ x →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (fun z ↦ D.count z) →
      (∀ i, ∀ n ≤ k, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ B) →
      ∀ {μ : Measure ℂ}, μ = volume →
      ∀ Q : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ →L[ℝ] Lp (EuclideanSpace ℝ (Fin 4)) 2 μ,
      (∀ f η, ContDiff ℝ 2 η → HasCompactSupport η →
        ∫ z, ⟪Q f z, gaugeFixedAdjoint x η z⟫ ∂μ = ∫ z, ⟪f z, η z⟫ ∂μ) →
      (∀ f w : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ,
        (∀ η, ContDiff ℝ 2 η → HasCompactSupport η →
          ∫ z, ⟪w z, gaugeFixedAdjoint x η z⟫ ∂μ = 0) →
        ∫ z, ⟪Q f z, w z⟫ ∂μ = 0) →
      ∀ g : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ,
      (∀ w : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ,
        (∀ η, ContDiff ℝ 2 η → HasCompactSupport η →
          ∫ z, ⟪w z, gaugeFixedAdjoint x η z⟫ ∂μ = 0) →
        ∫ z, ⟪g z, w z⟫ ∂μ = 0) →
      ∀ v : Fin 4 → H^{(k : ℝ)}(ℂ),
      (∀ a, ⇑(inclusionLp (Nat.cast_nonneg k) (v a)) =ᵐ[volume]
        fun z ↦ ((Real.exp (c * softMinDist 1 D.toFinset z) • g z) a : ℂ)) →
      ∃ u : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
        (∀ a, ⇑(inclusionLp (by positivity) (u a)) =ᵐ[volume]
          fun z ↦ ((Real.exp (c * softMinDist 1 D.toFinset z) •
            ContinuousLinearMap.adjoint Q g z) a : ℂ)) ∧
        ‖u‖ ≤ K * ‖v‖ := by
  obtain ⟨K, hK, h⟩ :=
    exists_forall_norm_exp_mul_softMinDist_smul_adjoint_apply_le_mul_norm m B hc k
  refine ⟨K, hK, fun x D hx hsol hframe hD hxb μ hμ ↦ ?_⟩
  subst hμ
  exact h x D hx hsol hframe hD hxb

/-- **The weighted Sobolev estimate centred on the zeros for the adjoint of the orthogonal right
inverse, uniformly over the moduli space.** For every degree `m`, bound `B`, rate `|c| < 1/2` and
order `k` there is a constant `K` with the following property. Let `x` be a smooth plane vortex
with the degree-`m` end framing and zero divisor `D` whose coordinates have bounded derivatives of
every order, bounded by `B` through order `k`, let `Φ_D = softMinDist 1 D.toFinset`, let `a` be
the `L∞` class of `x`, and let `Q` be the right inverse of the realization `L_a` with values
`L²`-orthogonal to its kernel, read as an operator on `L²(ℂ; ℝ⁴)` through the values of the fields.
If the coordinates of `exp(c Φ_D) g` are given by `w : Fin 4 → H^k(ℂ)`, then those of
`exp(c Φ_D) Q† g` are given by some `u : Fin 4 → H^(k+1)(ℂ)` with `‖u‖ ≤ K ‖w‖`. That is,

`‖exp(c Φ_D) Q† g‖_(H^(k+1)) ≤ K ‖exp(c Φ_D) g‖_(H^k)`

for every `g ∈ L²`, with `K` depending only on `m`, `B`, `c` and `k`, not on the position of the
zeros. Unlike `exists_forall_norm_exp_mul_softMinDist_smul_adjoint_apply_le_mul_norm`, `g` need not
be orthogonal to the kernel. Over a window of divisors with the weight centred at the origin this
is `exists_forall_norm_exp_mul_smul_adjoint_orthogonalRightInverse_le_of_forall_mem_norm_le`. -/
theorem exists_forall_norm_exp_mul_softMinDist_smul_adjoint_orthogonalRightInverse_le (m : ℕ)
    (B : ℝ) {c : ℝ} (hc : |c| < 1 / 2) (k : ℕ) :
    ∃ K ≥ 0, ∀ (x : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ), ContDiff ℝ ∞ x →
      (∀ i n, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C) →
      (∀ i, ∀ n ≤ k, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ B) →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (fun z ↦ D.count z) →
      ∀ a : Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤, a =ᵐ[μ⊤] x →
      ∀ (g : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) (w : Fin 4 → H^{(k : ℝ)}(ℂ)),
      (∀ i, ⇑(inclusionLp (Nat.cast_nonneg k) (w i)) =ᵐ[volume]
        fun z ↦ ((Real.exp (c * softMinDist 1 D.toFinset z) • g z) i : ℂ)) →
      ∃ u : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
        (∀ i, ⇑(inclusionLp (by positivity) (u i)) =ᵐ[volume]
          fun z ↦ ((Real.exp (c * softMinDist 1 D.toFinset z) • ContinuousLinearMap.adjoint
            (sobolevFieldValues ∘L orthogonalRightInverse sobolevFieldValues
              (sobolevGaugeFixedOperator a)) g z) i : ℂ)) ∧
        ‖u‖ ≤ K * ‖w‖ := by
  obtain ⟨K₀, hK₀, hK₀b⟩ :=
    exists_forall_exists_mem_ker_inner_sub_eq_zero_and_inclusionLp_ae_eq_softMinDist
      m B hc k
  obtain ⟨K₂, hK₂, hK₂b⟩ :=
    exists_forall_norm_exp_mul_softMinDist_smul_adjoint_apply_le_mul_norm_of_eq_volume m B hc k
  refine ⟨K₂ * (1 + K₀), by positivity, ?_⟩
  intro x D hx hbound hxb hsol hframe hD a hax g w hw
  exact exists_inclusionLp_ae_eq_adjoint_orthogonalRightInverse hx hsol hframe hax hK₂
    (hK₂b x D hx hsol hframe hD hxb (Measure.restrict_coe_opens_top _)) hw
    (hK₀b x D hx hbound hxb hsol hframe hD a hax g w hw)

/-- **The weighted Sobolev estimate centred on the zeros for the parameter derivative of the
adjoints of the orthogonal right inverses, uniformly over the moduli space.** For every degree `m`,
bound `B`, rate `|c| < 1/2` and order `k` there is a constant `K` with the following property. Let
`x` be a smooth plane vortex with the degree-`m` end framing and zero divisor `D` whose coordinates
have bounded derivatives of every order, bounded by `B` through order `k`, and let
`Φ_D = softMinDist 1 D.toFinset`. Let `a` be a family of `L∞` coefficients, differentiable at `p₀`,
with `a p₀` the class of `x`, and let `Q p` be the right inverse of the realization `L_(a p)` with
values `L²`-orthogonal to its kernel, read as an operator on `L²(ℂ; ℝ⁴)` through the values of the
fields. Suppose the derivative `Da(p₀) v` of the coefficient is the class of a smooth field `β`
whose coordinates have derivatives bounded by `M` through order `k`. If the coordinates of
`exp(c Φ_D) g` are given by `w : Fin 4 → H^k(ℂ)`, then those of `exp(c Φ_D) (Q†)' g`, for the
derivative `(Q†)'` of the adjoints at `p₀` in the direction `v`, are given by some
`u : Fin 4 → H^(k+1)(ℂ)` with `‖u‖ ≤ K M ‖w‖`. That is,

`‖exp(c Φ_D) (Q†)' g‖_(H^(k+1)) ≤ K M ‖exp(c Φ_D) g‖_(H^k)`,

with `K` depending only on `m`, `B`, `c` and `k`, not on the position of the zeros. Over a window
of divisors with the weight centred at the origin this is
`exists_forall_norm_exp_mul_smul_fderiv_adjoint_orthogonalRightInverse_le_of_forall_mem_norm_le`.
-/
theorem exists_forall_norm_exp_mul_softMinDist_smul_fderiv_adjoint_orthogonalRightInverse_le
    (m : ℕ) (B : ℝ) {c : ℝ} (hc : |c| < 1 / 2) (k : ℕ) :
    ∃ K ≥ 0, ∀ (x : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ), ContDiff ℝ ∞ x →
      (∀ i n, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C) →
      (∀ i, ∀ n ≤ k, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ B) →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (fun z ↦ D.count z) →
      ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
        {a : X → Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤} {p₀ : X}, a p₀ =ᵐ[μ⊤] x →
        DifferentiableAt ℝ a p₀ → ∀ (v : X) (β : ℂ → EuclideanSpace ℝ (Fin 4)) (M : ℝ),
        fderiv ℝ a p₀ v =ᵐ[μ⊤] β → ContDiff ℝ ∞ β →
        (∀ i, ∀ n ≤ k, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ β z i) z‖ ≤ M) →
        ∀ (g : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) (w : Fin 4 → H^{(k : ℝ)}(ℂ)),
        (∀ i, ⇑(inclusionLp (Nat.cast_nonneg k) (w i)) =ᵐ[volume]
          fun z ↦ ((Real.exp (c * softMinDist 1 D.toFinset z) • g z) i : ℂ)) →
        ∃ u : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
          (∀ i, ⇑(inclusionLp (by positivity) (u i)) =ᵐ[volume]
            fun z ↦ ((Real.exp (c * softMinDist 1 D.toFinset z) •
              fderiv ℝ (fun p ↦ ContinuousLinearMap.adjoint (sobolevFieldValues ∘L
                orthogonalRightInverse sobolevFieldValues (sobolevGaugeFixedOperator (a p)))) p₀ v
                  g z) i : ℂ)) ∧
          ‖u‖ ≤ K * M * ‖w‖ := by
  obtain ⟨KA, hKA, hKAb⟩ :=
    exists_forall_norm_exp_mul_softMinDist_smul_adjoint_orthogonalRightInverse_le m B hc k
  obtain ⟨K₀, hK₀, hK₀b⟩ :=
    exists_forall_exists_mem_ker_inner_sub_eq_zero_and_inclusionLp_ae_eq_softMinDist
      m B hc k
  obtain ⟨KQ, hKQ, hKQb⟩ :=
    exists_forall_norm_exp_mul_softMinDist_smul_orthogonalRightInverse_le m B hc k
  obtain ⟨C, hC, hCb⟩ := exists_forall_exists_inclusionLp_ae_eq_holderL k
  obtain ⟨Ct, hCt, hCtb⟩ := exists_forall_exists_inclusionLp_ae_eq_adjoint_holderL k
  refine ⟨KA * (KQ * C * K₀ + Ct * KA), by positivity, ?_⟩
  intro x D hx hbound hxb hsol hframe hD X _ _ a p₀ hax ha v β M hb hβ hβb g w hw
  have hM : 0 ≤ M := (norm_nonneg _).trans (hβb 0 0 (Nat.zero_le k) 0)
  -- The projection `y₀` of `g` onto the values of the kernel, `Z y₀`, `Q (Z y₀)`, `Q† g` and
  -- `Z† (Q† g)`, each with its weighted coordinates.
  obtain ⟨y₀, hy₀, horth, u₀, hu₀, hu₀n⟩ :=
    hK₀b x D hx hbound hxb hsol hframe hD (a p₀) hax g w hw
  obtain ⟨WZ, hWZ, hWZn⟩ := hCb _ β M c hb hβ hβb _ u₀ hu₀
  obtain ⟨uS, huS, huSn⟩ := hKQb x D hx hxb hsol hframe hD (a p₀) hax _ WZ hWZ
  obtain ⟨ug, hug, hugn⟩ := hKAb x D hx hbound hxb hsol hframe hD (a p₀) hax g w hw
  obtain ⟨W, hW, hWn⟩ := hCtb _ β M c hb hβ hβb _ ug hug
  -- `(Q†)' g = Q† (Q (Z y₀) - Z† (Q† g))`, and the estimate for `Q†` applies.
  obtain ⟨u, hu, hun⟩ := exists_inclusionLp_ae_eq_fderiv_adjoint_orthogonalRightInverse hx hsol
    hframe hax ha v hKA (hKAb x D hx hbound hxb hsol hframe hD (a p₀) hax) hy₀ horth huS hW
  refine ⟨u, hu, hun.trans ?_⟩
  calc KA * (‖uS‖ + ‖W‖) ≤ KA * (KQ * (C * M * (K₀ * ‖w‖)) + Ct * M * (KA * ‖w‖)) := by
        gcongr
        · exact huSn.trans (by gcongr; exact hWZn.trans (by gcongr))
        · exact hWn.trans (by gcongr)
    _ = KA * (KQ * C * K₀ + Ct * KA) * M * ‖w‖ := by ring

/-- **The weighted Sobolev estimate centred on the zeros for the derivatives of every order of the
adjoints of the orthogonal right inverses, uniformly over the moduli space.** For every degree `m`,
bound `B`, rate `|c| < 1/2` and orders `k` and `n` there is a constant `K` with the following
property. Let `x` be a smooth plane vortex with the degree-`m` end framing and zero divisor `D`
whose coordinates have bounded derivatives of every order, bounded by `B` through order `k`, and let
`Φ_D = softMinDist 1 D.toFinset`. Let `a` be a curve of `L∞` coefficients, `Cⁿ` at `t₀`, with
`a t₀` the class of `x`, and suppose that for `1 ≤ j ≤ n` the `j`-th derivative `aⱼ` of `a` at `t₀`
is the class of a smooth field `βⱼ` whose coordinates have derivatives bounded by `Mʲ` through
order `k`. Let `Q t` be the right inverse of the realization `L_(a t)` with values `L²`-orthogonal
to its kernel, read as an operator on `L²(ℂ; ℝ⁴)` through the values of the fields. If the
coordinates of `exp(c Φ_D) g` are given by `w : Fin 4 → H^k(ℂ)`, then those of
`exp(c Φ_D) (Q†)ₙ g`, for the `n`-th derivative `(Q†)ₙ` of the adjoints at `t₀`, are given by some
`u : Fin 4 → H^(k+1)(ℂ)` with `‖u‖ ≤ K Mⁿ ‖w‖`. That is,

`‖exp(c Φ_D) (Q†)ₙ g‖_(H^(k+1)) ≤ K Mⁿ ‖exp(c Φ_D) g‖_(H^k)`,

with `K` depending only on `m`, `B`, `c`, `k` and `n`, not on the position of the zeros. Over a
window of divisors with the weight centred at the origin this is
`exists_forall_norm_exp_mul_smul_iteratedDeriv_adjoint_orthogonalRightInverse_le`, and the
zero-centred weighted `L²` estimate is
`exists_forall_eLpNorm_exp_mul_infDist_smul_iteratedDeriv_adjoint_orthogonalRightInverse_le`. -/
theorem exists_forall_norm_exp_mul_softMinDist_smul_iteratedDeriv_adjoint_orthogonalRightInverse_le
    (m : ℕ) (B : ℝ) {c : ℝ} (hc : |c| < 1 / 2) (k n : ℕ) :
    ∃ K ≥ 0, ∀ (x : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ), ContDiff ℝ ∞ x →
      (∀ i n, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C) →
      (∀ i, ∀ l ≤ k, ∀ z, ‖iteratedFDeriv ℝ l (fun z ↦ x z i) z‖ ≤ B) →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (fun z ↦ D.count z) →
      ∀ (a : ℝ → Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤) (t₀ : ℝ), a t₀ =ᵐ[μ⊤] x →
      ContDiffAt ℝ n a t₀ → ∀ (β : ℕ → ℂ → EuclideanSpace ℝ (Fin 4)) (M : ℝ),
      (∀ j ∈ Finset.Icc 1 n, iteratedDeriv j a t₀ =ᵐ[μ⊤] β j) →
      (∀ j ∈ Finset.Icc 1 n, ContDiff ℝ ∞ (β j)) →
      (∀ j ∈ Finset.Icc 1 n, ∀ i, ∀ l ≤ k, ∀ z,
        ‖iteratedFDeriv ℝ l (fun z ↦ β j z i) z‖ ≤ M ^ j) →
      ∀ (g : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) (w : Fin 4 → H^{(k : ℝ)}(ℂ)),
      (∀ i, ⇑(inclusionLp (Nat.cast_nonneg k) (w i)) =ᵐ[volume]
        fun z ↦ ((Real.exp (c * softMinDist 1 D.toFinset z) • g z) i : ℂ)) →
      ∃ u : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
        (∀ i, ⇑(inclusionLp (by positivity) (u i)) =ᵐ[volume]
          fun z ↦ ((Real.exp (c * softMinDist 1 D.toFinset z) •
            iteratedDeriv n (fun t ↦ ContinuousLinearMap.adjoint (sobolevFieldValues ∘L
              orthogonalRightInverse sobolevFieldValues (sobolevGaugeFixedOperator (a t)))) t₀ g z)
                i : ℂ)) ∧
        ‖u‖ ≤ K * M ^ n * ‖w‖ := by
  obtain ⟨KA, hKA, hKAb⟩ :=
    exists_forall_norm_exp_mul_softMinDist_smul_adjoint_orthogonalRightInverse_le m B hc k
  obtain ⟨K₀, hK₀, hK₀b⟩ :=
    exists_forall_exists_mem_ker_inner_sub_eq_zero_and_inclusionLp_ae_eq_softMinDist m B hc k
  choose Kπ hKπ hKπb using fun j ↦
    exists_forall_norm_exp_mul_softMinDist_smul_iteratedDeriv_orthogonalKerProjection_le m B hc k j
  obtain ⟨K, hK, hKb⟩ :=
    exists_norm_exp_mul_smul_iteratedDeriv_adjoint_orthogonalRightInverse_le k n hKA hK₀ hKπ
  refine ⟨K, hK, fun x D hx hbound hxb hsol hframe hD a t₀ hax ha β M hb hβ hβb ↦
    hKb (φ := softMinDist 1 D.toFinset) hx hsol hframe hax ha hb hβ hβb
      (hKAb x D hx hbound hxb hsol hframe hD (a t₀) hax)
      (hK₀b x D hx hbound hxb hsol hframe hD (a t₀) hax) fun j hj ↦
        have hjn := (Finset.mem_Icc.1 hj).2
        hKπb j x D hx hbound hxb hsol hframe hD a t₀ hax (ha.of_le (by exact_mod_cast hjn)) β M
          (fun i hi ↦ hb i (Finset.Icc_subset_Icc_right hjn hi))
          (fun i hi ↦ hβ i (Finset.Icc_subset_Icc_right hjn hi))
          (fun i hi ↦ hβb i (Finset.Icc_subset_Icc_right hjn hi))⟩

end TauCeti.Vortex
