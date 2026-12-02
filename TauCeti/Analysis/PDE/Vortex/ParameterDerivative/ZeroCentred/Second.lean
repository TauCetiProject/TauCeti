/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Vortex.ParameterDerivative
import TauCeti.Analysis.PDE.Vortex.ParameterDerivative.Adjoint.Sobolev
import TauCeti.Analysis.PDE.Vortex.ParameterDerivative.Adjoint.ZeroCentred
import TauCeti.Analysis.PDE.Vortex.ParameterDerivative.ZeroCentred
import TauCeti.MeasureTheory.Measure.Restrict

/-!
# Weighted Sobolev estimates centred on the zeros for the second parameter derivatives

At a smooth plane vortex `x` with `L∞` class `a`, the realization `L_a : H¹(ℂ)⁴ → L²(ℂ; ℝ⁴)` of the
gauge-fixed operator is Fredholm and onto, with kernel projection `π` along the `L²`-orthogonal
complement and right inverse `Q` with values in that complement. Along a family of coefficients
`a(p)`, `C²` at `p₀` with `a(p₀) = a`, write `Q''` and `π''` for the derivatives at `p₀` along `w`
of `p ↦ DQ(p) v` and `p ↦ Dπ(p) v`, and `a''` for that of `p ↦ Da(p) v`. These mixed second
derivatives, along two independent directions of a family of divisors, are among the parameter
derivatives of the vortex splitting that gluing plane vortices into solutions of the
four-dimensional equations uses.

Let `D` be the zero divisor of `x`, `d_D` the distance to its zeros and
`Φ_D = softMinDist 1 D.toFinset` the smooth soft minimum of the regularized distances to the zeros,
within `1 + log m` of `d_D`. Suppose the derivatives `Da(p₀) v`, `Da(p₀) w` and `a''` of the
coefficient are the classes of smooth fields whose coordinates have derivatives bounded through
order `k` by `Mv`, `Mw` and `M₂`, and the coordinates of `x` have derivatives bounded by `B`
through order `k`. For `|c| < 1/2` this file proves

* `‖exp(c Φ_D) Q'' f‖_(H^(k+1)) ≤ K (M₂ + Mv Mw) ‖exp(c Φ_D) f‖_(H^k)`
  (`TauCeti.Vortex.`
  `exists_forall_norm_exp_mul_softMinDist_smul_fderiv_fun_fderiv_orthogonalRightInverse_le`);
* `‖exp(c Φ_D) π'' e‖_(H^(k+1)) ≤ K (M₂ + Mv Mw) ‖exp(c Φ_D) e‖₂`
  (`TauCeti.Vortex.`
  `exists_forall_norm_exp_mul_softMinDist_smul_fderiv_fun_fderiv_orthogonalKerProjection_le`);
* for the second derivative `(Q†)''` of the adjoints `Q†` of `Q`, read as operators on
  `L²(ℂ; ℝ⁴)`, `‖exp(c Φ_D) (Q†)'' g‖_(H^(k+1)) ≤ K (M₂ + Mv Mw) ‖exp(c Φ_D) g‖_(H^k)`
  (`TauCeti.Vortex.`
  `exists_forall_norm_exp_mul_softMinDist_smul_fderiv_fun_fderiv_adjoint_orthogonalRightInverse_le`)

with `K` depending only on the degree `m`, on `B`, `c` and `k`, and

* `‖exp(c d_D) (Q†)'' g‖₂ ≤ K (‖a''‖∞ + ‖Da(p₀) v‖∞ ‖Da(p₀) w‖∞) ‖exp(c d_D) g‖₂`
  (`TauCeti.Vortex.`
  `exists_forall_eLpNorm_exp_mul_infDist_smul_fderiv_fun_fderiv_adjoint_orthogonalRightInverse_le`),

with `K` depending only on `m` and `c`. None of the constants depends on the position of the
zeros: the estimates hold uniformly over the whole noncompact moduli space, including clusters of
zeros that collide, separate or move off to infinity. With the weight `exp(c ρ)`,
`ρ(z) = √(1 + |z|²)`, centred at the origin, the same estimates hold only over windows of divisors
whose zeros lie in a fixed disc
(`TauCeti.Vortex.exists_forall_norm_exp_mul_smul_fderiv_fun_fderiv_orthogonalRightInverse_le` and
its analogues).

**The Sobolev estimates.** Differentiating `L Q = 1` and `L π = 0` twice gives
`L_x (Q'' f) = -(Z(a'', Q f) + Z(Da v, Q'_w f) + Z(Da w, Q'_v f))`, and the same with `π e`,
`π'_w e`, `π'_v e` in place of `Q f`, `Q'_w f`, `Q'_v f`, where `Z` is the zeroth-order part of
the operator. The zero-centred weighted Sobolev estimates for `Q f`, `π e` and the first
derivatives put the three arguments of `Z` in weighted `H^(k+1)`. The zero-centred weighted `L²`
estimates for `Q''` and `π''`, moved to the comparable weight `exp(c Φ_D)`
(`TauCeti.eLpNorm_exp_mul_softMinDist_smul_le`), bound the solution in weighted `L²`. The weighted
elliptic estimate with the soft-minimum weight, whose constant does not depend on the zeros
(`TauCeti.Vortex.`
`exists_forall_exists_inclusionLp_ae_eq_and_norm_le_add_eLpNorm_exp_mul_softMinDist_smul`),
concludes through the step shared with the window estimates
(`TauCeti.Vortex.exists_inclusionLp_ae_eq_of_sobolevGaugeFixedOperator_eq_neg_add_add`).

**The adjoint.** `(Q†)''` is the adjoint of `ι ∘ Q''`, where `ι` takes a field to its values
(`TauCeti.Vortex.inner_fderiv_fun_fderiv_adjoint_orthogonalRightInverse_apply`), so its weighted
`L²` estimate at the rate `c` follows by duality from the zero-centred estimate for `Q''` at the
rate `-c`. Its Sobolev estimate expresses `(Q†)''` through `Q`, `Q†`, the first derivatives
`π'_u` and `(Q†)'_u` and the projection `y₀` of `g` onto the values of the kernel, and needs only
weighted Sobolev estimates for these, for any weight
(`TauCeti.Vortex.exists_norm_exp_mul_smul_fderiv_fun_fderiv_adjoint_orthogonalRightInverse_le`).
The zero-centred estimates for them, uniform over the moduli space, give it with the weight
`exp(c Φ_D)`.

## References

* C. H. Taubes, *Gr ⇒ SW: from pseudo-holomorphic curves to Seiberg–Witten solutions*,
  J. Differential Geom. 51 (1999), 203–334.
-/

public section

noncomputable section

namespace TauCeti.Vortex

open Complex MeasureTheory Filter TopologicalSpace ContinuousLinearMap Metric BesselPotentialSpace
open scoped ENNReal NNReal Topology ContDiff BesselPotentialSpace

local notation "μ⊤" => Measure.restrict (volume : Measure ℂ) ((⊤ : Opens ℂ) : Set ℂ)

/-- **The weighted Sobolev estimate centred on the zeros for the second parameter derivative of
the orthogonal right inverses, uniformly over the moduli space.** For every degree `m`, bound `B`,
rate `|c| < 1/2` and order `k` there is a constant `K` with the following property. Let `x` be a
smooth plane vortex with the degree-`m` end framing and zero divisor `D` whose coordinates have
bounded derivatives of every order, bounded by `B` through order `k`, and let
`Φ_D = softMinDist 1 D.toFinset`. Let `a` be a family of `L∞` coefficients, `C²` at `p₀`, with
`a p₀` the class of `x`, and let `Q p` be the right inverse of the realization `L_(a p)` with
values `L²`-orthogonal to its kernel. Write `Q''` for the derivative at `p₀` along `w` of
`p ↦ DQ(p) v` and `a''` for that of `p ↦ Da(p) v`. Suppose `Da(p₀) v`, `Da(p₀) w` and `a''` are
the classes of smooth fields whose coordinates have derivatives bounded through order `k` by `Mv`,
`Mw` and `M₂`. If the coordinates of `exp(c Φ_D) f` are given by `u₀ : Fin 4 → H^k(ℂ)`, then those
of `exp(c Φ_D) Q'' f` are given by some `u : Fin 4 → H^(k+1)(ℂ)` with
`‖u‖ ≤ K (M₂ + Mv Mw) ‖u₀‖`. That is,

`‖exp(c Φ_D) Q'' f‖_(H^(k+1)) ≤ K (M₂ + Mv Mw) ‖exp(c Φ_D) f‖_(H^k)`,

with `K` depending only on `m`, `B`, `c` and `k`, not on the position of the zeros. Over a window
of divisors with the weight centred at the origin this is
`exists_forall_norm_exp_mul_smul_fderiv_fun_fderiv_orthogonalRightInverse_le`. -/
theorem exists_forall_norm_exp_mul_softMinDist_smul_fderiv_fun_fderiv_orthogonalRightInverse_le
    (m : ℕ) (B : ℝ) {c : ℝ} (hc : |c| < 1 / 2) (k : ℕ) :
    ∃ K ≥ 0, ∀ (x : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ), ContDiff ℝ ∞ x →
      (∀ i n, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C) →
      (∀ i, ∀ n ≤ k, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ B) →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (fun z ↦ D.count z) →
      ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
        {a : X → Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤} {p₀ : X}, a p₀ =ᵐ[μ⊤] x →
        ContDiffAt ℝ 2 a p₀ → ∀ (v w : X) (βv βw β₂ : ℂ → EuclideanSpace ℝ (Fin 4))
        (Mv Mw M₂ : ℝ), fderiv ℝ a p₀ v =ᵐ[μ⊤] βv → fderiv ℝ a p₀ w =ᵐ[μ⊤] βw →
        fderiv ℝ (fun p ↦ fderiv ℝ a p v) p₀ w =ᵐ[μ⊤] β₂ →
        ContDiff ℝ ∞ βv → ContDiff ℝ ∞ βw → ContDiff ℝ ∞ β₂ →
        (∀ i, ∀ n ≤ k, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ βv z i) z‖ ≤ Mv) →
        (∀ i, ∀ n ≤ k, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ βw z i) z‖ ≤ Mw) →
        (∀ i, ∀ n ≤ k, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ β₂ z i) z‖ ≤ M₂) →
        ∀ (f : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) (u₀ : Fin 4 → H^{(k : ℝ)}(ℂ)),
        (∀ i, ⇑(inclusionLp (Nat.cast_nonneg k) (u₀ i)) =ᵐ[volume]
          fun z ↦ ((Real.exp (c * softMinDist 1 D.toFinset z) • f z) i : ℂ)) →
        ∃ u : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
          (∀ i, ⇑(inclusionLp (by positivity) (u i)) =ᵐ[volume]
            fun z ↦ ((Real.exp (c * softMinDist 1 D.toFinset z) • sobolevFieldValues
              (fderiv ℝ (fun p ↦ fderiv ℝ (fun p ↦ orthogonalRightInverse sobolevFieldValues
                (sobolevGaugeFixedOperator (a p))) p v f) p₀ w) z) i : ℂ)) ∧
          ‖u‖ ≤ K * (M₂ + Mv * Mw) * ‖u₀‖ := by
  obtain ⟨KQ, hKQ, hKQb⟩ :=
    exists_forall_norm_exp_mul_softMinDist_smul_orthogonalRightInverse_le m B hc k
  obtain ⟨KS, hKS, hKSb⟩ :=
    exists_forall_norm_exp_mul_softMinDist_smul_fderiv_orthogonalRightInverse_le m B hc k
  obtain ⟨K₂, hK₂⟩ :=
    exists_forall_eLpNorm_exp_mul_infDist_smul_fderiv_fun_fderiv_orthogonalRightInverse_le m hc
  obtain ⟨K₁, hK₁, hK₁b⟩ :=
    exists_forall_exists_inclusionLp_ae_eq_and_norm_le_add_eLpNorm_exp_mul_softMinDist_smul k
      one_pos B c
  obtain ⟨C, hC, hCb⟩ := exists_forall_exists_inclusionLp_ae_eq_neg_gaugeFixedZerothOrder k
  set E : ℝ≥0 := Real.toNNReal (Real.exp (|c| * (√1 + Real.log m)))
  refine ⟨4 * (K₁ * (C + 1)) * (KQ + KS + (E ^ 2 * K₂ : ℝ≥0) * 4), by positivity, ?_⟩
  intro x D hx hbound hxb hsol hframe hD X _ _ a p₀ hax ha v w βv βw β₂ Mv Mw M₂ hbv hbw hb₂
    hβv hβw hβ₂ hβvb hβwb hβ₂b f u₀ hu₀
  obtain ⟨hT, hsurj⟩ := isFredholm_and_surjective_sobolevGaugeFixedOperator hx hsol hframe hax
  have hd : DifferentiableAt ℝ a p₀ := ha.differentiableAt (by simp)
  -- `exp(c Φ_D) Q f`, `exp(c Φ_D) Q'_w f` and `exp(c Φ_D) Q'_v f` have coordinates `u₁`, `u₂`,
  -- `u₃` in `H^(k+1)`.
  obtain ⟨u₁, hu₁, hu₁n⟩ := hKQb x D hx hxb hsol hframe hD (a p₀) hax f u₀ hu₀
  obtain ⟨u₂, hu₂, hu₂n⟩ :=
    hKSb x D hx hbound hxb hsol hframe hD hax hd w βw Mw hbw hβw hβwb f u₀ hu₀
  obtain ⟨u₃, hu₃, hu₃n⟩ :=
    hKSb x D hx hbound hxb hsol hframe hD hax hd v βv Mv hbv hβv hβvb f u₀ hu₀
  -- The zero-centred weighted `L²` estimate for `Q'' f`, moved to the weight `exp(c Φ_D)`.
  have hy := eLpNorm_exp_mul_softMinDist_smul_le zero_le_one
    (hD.card_toFinset_le_of_tendsto_mul_inv_pow hframe)
    ((Lp.aestronglyMeasurable f).mono_measure (Measure.restrict_coe_opens_top _).ge)
    ((Lp.aestronglyMeasurable _).mono_measure (Measure.restrict_coe_opens_top _).ge)
    (hK₂ x D hx hbound hsol hframe hD hax ha v w f)
  -- `Q'' f` solves `L_x y = -(Z(a'', Q f) + Z(Da v, Q'_w f) + Z(Da w, Q'_v f))`.
  exact exists_inclusionLp_ae_eq_of_sobolevGaugeFixedOperator_eq_neg_add_add hx.continuous hK₁
    (hK₁b D.toFinset x hx hxb) hC hCb hax hbv hbw hb₂ hβv hβw hβ₂ hβvb hβwb hβ₂b
    (e₁ := orthogonalRightInverse sobolevFieldValues (sobolevGaugeFixedOperator (a p₀)) f)
    (e₂ := fderiv ℝ (fun p ↦ orthogonalRightInverse sobolevFieldValues
      (sobolevGaugeFixedOperator (a p))) p₀ w f)
    (e₃ := fderiv ℝ (fun p ↦ orthogonalRightInverse sobolevFieldValues
      (sobolevGaugeFixedOperator (a p))) p₀ v f) hu₁ hu₂ hu₃ (by
      rw [hT.apply_fderiv_fun_fderiv_orthogonalRightInverse_apply
        (T := fun p ↦ sobolevGaugeFixedOperator (a p)) sobolevFieldValues_injective hsurj
        (contDiff_sobolevGaugeFixedOperator.contDiffAt.comp p₀ ha)]
      simp only [fderiv_fun_fderiv_sobolevGaugeFixedOperator_comp_apply ha,
        fderiv_sobolevGaugeFixedOperator_comp_apply hd])
    hKQ hKS (by norm_num) (norm_nonneg u₀) hu₁n hu₂n hu₃n
    (by simpa only [E, ENNReal.coe_mul, ENNReal.coe_add, mul_assoc] using hy)
    (eLpNorm_le_of_forall_inclusionLp_ae_eq (Nat.cast_nonneg k) hu₀)

/-- **The weighted Sobolev estimate centred on the zeros for the second parameter derivative of
the orthogonal kernel projections, uniformly over the moduli space.** For every degree `m`, bound
`B`, rate `|c| < 1/2` and order `k` there is a constant `K` with the following property. Let `x` be
a smooth plane vortex with the degree-`m` end framing and zero divisor `D` whose coordinates have
bounded derivatives of every order, bounded by `B` through order `k`, and let
`Φ_D = softMinDist 1 D.toFinset`. Let `a` be a family of `L∞` coefficients, `C²` at `p₀`, with
`a p₀` the class of `x`, and let `π p` be the projection of `H¹(ℂ)⁴` onto the kernel of the
realization `L_(a p)` along its `L²`-orthogonal complement. Write `π''` for the derivative at `p₀`
along `w` of `p ↦ Dπ(p) v` and `a''` for that of `p ↦ Da(p) v`. Suppose `Da(p₀) v`, `Da(p₀) w` and
`a''` are the classes of smooth fields whose coordinates have derivatives bounded through order `k`
by `Mv`, `Mw` and `M₂`. If `exp(c Φ_D) e` is square integrable, then the coordinates of
`exp(c Φ_D) π'' e` are given by some `u : Fin 4 → H^(k+1)(ℂ)` with
`‖u‖ ≤ K (M₂ + Mv Mw) ‖exp(c Φ_D) e‖₂`. That is,

`‖exp(c Φ_D) π'' e‖_(H^(k+1)) ≤ K (M₂ + Mv Mw) ‖exp(c Φ_D) e‖₂`,

with `K` depending only on `m`, `B`, `c` and `k`, not on the position of the zeros. Over a window
of divisors with the weight centred at the origin this is
`exists_forall_norm_exp_mul_smul_fderiv_fun_fderiv_orthogonalKerProjection_le`. -/
theorem exists_forall_norm_exp_mul_softMinDist_smul_fderiv_fun_fderiv_orthogonalKerProjection_le
    (m : ℕ) (B : ℝ) {c : ℝ} (hc : |c| < 1 / 2) (k : ℕ) :
    ∃ K ≥ 0, ∀ (x : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ), ContDiff ℝ ∞ x →
      (∀ i n, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C) →
      (∀ i, ∀ n ≤ k, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ B) →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (fun z ↦ D.count z) →
      ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
        {a : X → Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤} {p₀ : X}, a p₀ =ᵐ[μ⊤] x →
        ContDiffAt ℝ 2 a p₀ → ∀ (v w : X) (βv βw β₂ : ℂ → EuclideanSpace ℝ (Fin 4))
        (Mv Mw M₂ : ℝ), fderiv ℝ a p₀ v =ᵐ[μ⊤] βv → fderiv ℝ a p₀ w =ᵐ[μ⊤] βw →
        fderiv ℝ (fun p ↦ fderiv ℝ a p v) p₀ w =ᵐ[μ⊤] β₂ →
        ContDiff ℝ ∞ βv → ContDiff ℝ ∞ βw → ContDiff ℝ ∞ β₂ →
        (∀ i, ∀ n ≤ k, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ βv z i) z‖ ≤ Mv) →
        (∀ i, ∀ n ≤ k, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ βw z i) z‖ ≤ Mw) →
        (∀ i, ∀ n ≤ k, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ β₂ z i) z‖ ≤ M₂) →
        ∀ e : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2,
        MemLp (fun z ↦ Real.exp (c * softMinDist 1 D.toFinset z) • sobolevFieldValues e z) 2
          volume →
        ∃ u : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
          (∀ i, ⇑(inclusionLp (by positivity) (u i)) =ᵐ[volume]
            fun z ↦ ((Real.exp (c * softMinDist 1 D.toFinset z) • sobolevFieldValues
              (fderiv ℝ (fun p ↦ fderiv ℝ (fun p ↦ orthogonalKerProjection sobolevFieldValues
                (sobolevGaugeFixedOperator (a p))) p v e) p₀ w) z) i : ℂ)) ∧
          ‖u‖ ≤ K * (M₂ + Mv * Mw) * (eLpNorm (fun z ↦ Real.exp (c * softMinDist 1 D.toFinset z) •
            sobolevFieldValues e z) 2 volume).toReal := by
  obtain ⟨K₀, hK₀, hK₀b⟩ :=
    exists_forall_norm_exp_mul_softMinDist_smul_orthogonalKerProjection_le m B hc k
  obtain ⟨KS, hKS, hKSb⟩ :=
    exists_forall_norm_exp_mul_softMinDist_smul_fderiv_orthogonalKerProjection_le m B hc k
  obtain ⟨K₂, hK₂⟩ :=
    exists_forall_eLpNorm_exp_mul_infDist_smul_fderiv_fun_fderiv_orthogonalKerProjection_le m hc
  obtain ⟨K₁, hK₁, hK₁b⟩ :=
    exists_forall_exists_inclusionLp_ae_eq_and_norm_le_add_eLpNorm_exp_mul_softMinDist_smul k
      one_pos B c
  obtain ⟨C, hC, hCb⟩ := exists_forall_exists_inclusionLp_ae_eq_neg_gaugeFixedZerothOrder k
  set E : ℝ≥0 := Real.toNNReal (Real.exp (|c| * (√1 + Real.log m)))
  refine ⟨4 * (K₁ * (C + 1)) * (K₀ + KS + (E ^ 2 * K₂ : ℝ≥0) * 1), by positivity, ?_⟩
  intro x D hx hbound hxb hsol hframe hD X _ _ a p₀ hax ha v w βv βw β₂ Mv Mw M₂ hbv hbw hb₂
    hβv hβw hβ₂ hβvb hβwb hβ₂b e he
  obtain ⟨hT, hsurj⟩ := isFredholm_and_surjective_sobolevGaugeFixedOperator hx hsol hframe hax
  have hd : DifferentiableAt ℝ a p₀ := ha.differentiableAt (by simp)
  have := hT.finite_ker
  -- `exp(c Φ_D) π e`, `exp(c Φ_D) π'_w e` and `exp(c Φ_D) π'_v e` have coordinates `u₁`, `u₂`,
  -- `u₃` in `H^(k+1)`.
  obtain ⟨u₁, hu₁, hu₁n⟩ := hK₀b x D hx hbound hxb hsol hframe hD (a p₀) hax e he
  obtain ⟨u₂, hu₂, hu₂n⟩ :=
    hKSb x D hx hbound hxb hsol hframe hD hax hd w βw Mw hbw hβw hβwb e he
  obtain ⟨u₃, hu₃, hu₃n⟩ :=
    hKSb x D hx hbound hxb hsol hframe hD hax hd v βv Mv hbv hβv hβvb e he
  -- The zero-centred weighted `L²` estimate for `π'' e`, moved to the weight `exp(c Φ_D)`.
  have hy := eLpNorm_exp_mul_softMinDist_smul_le zero_le_one
    (hD.card_toFinset_le_of_tendsto_mul_inv_pow hframe)
    ((Lp.aestronglyMeasurable _).mono_measure (Measure.restrict_coe_opens_top _).ge)
    ((Lp.aestronglyMeasurable _).mono_measure (Measure.restrict_coe_opens_top _).ge)
    (hK₂ x D hx hbound hsol hframe hD hax ha v w e)
  -- `π'' e` solves `L_x y = -(Z(a'', π e) + Z(Da v, π'_w e) + Z(Da w, π'_v e))`.
  exact exists_inclusionLp_ae_eq_of_sobolevGaugeFixedOperator_eq_neg_add_add hx.continuous hK₁
    (hK₁b D.toFinset x hx hxb) hC hCb hax hbv hbw hb₂ hβv hβw hβ₂ hβvb hβwb hβ₂b
    (e₁ := orthogonalKerProjection sobolevFieldValues (sobolevGaugeFixedOperator (a p₀)) e)
    (e₂ := fderiv ℝ (fun p ↦ orthogonalKerProjection sobolevFieldValues
      (sobolevGaugeFixedOperator (a p))) p₀ w e)
    (e₃ := fderiv ℝ (fun p ↦ orthogonalKerProjection sobolevFieldValues
      (sobolevGaugeFixedOperator (a p))) p₀ v e) hu₁ hu₂ hu₃ (by
      rw [hT.apply_fderiv_fun_fderiv_orthogonalKerProjection_apply
        (T := fun p ↦ sobolevGaugeFixedOperator (a p)) sobolevFieldValues_injective hsurj
        (contDiff_sobolevGaugeFixedOperator.contDiffAt.comp p₀ ha)]
      simp only [fderiv_fun_fderiv_sobolevGaugeFixedOperator_comp_apply ha,
        fderiv_sobolevGaugeFixedOperator_comp_apply hd])
    hK₀ hKS zero_le_one ENNReal.toReal_nonneg hu₁n hu₂n hu₃n
    (by simpa only [E, ENNReal.coe_mul, ENNReal.coe_add, mul_assoc] using hy)
    (by rw [one_mul]; exact (ENNReal.ofReal_toReal he.eLpNorm_lt_top.ne).ge)


/-! ### The adjoints of the right inverses -/

/-- **The weighted estimate centred on the zeros for the second parameter derivative of the
adjoints of the orthogonal right inverses, uniformly over the moduli space.** For every degree `m`
and rate `|c| < 1/2` there is a constant `K` with the following property, where `d_D(z)` is the
distance from `z` to the zeros. Let `x` be a smooth plane vortex with the degree-`m` end framing and
zero divisor `D` whose coordinates have bounded derivatives of every order. Let `a` be a family of
`L∞` coefficients, `C²` at `p₀`, with `a p₀` the class of `x`, and let `Q p` be the right inverse of
the realization `L_(a p)` with values `L²`-orthogonal to its kernel, read as an operator on
`L²(ℂ; ℝ⁴)` through the values of the fields. Write `(Q†)''` for the derivative at `p₀` along `w`
of `p ↦ D(Q†)(p) v` and `a''` for that of `p ↦ Da(p) v`. Then

`‖exp(c d_D) (Q†)'' g‖₂ ≤ K (‖a''‖∞ + ‖Da(p₀) v‖∞ ‖Da(p₀) w‖∞) ‖exp(c d_D) g‖₂`

for every `g ∈ L²`, where either side may be infinite. Over a window of divisors with the weight
centred at the origin this is
`exists_forall_eLpNorm_exp_mul_smul_fderiv_fun_fderiv_adjoint_orthogonalRightInverse_le`. -/
theorem
    exists_forall_eLpNorm_exp_mul_infDist_smul_fderiv_fun_fderiv_adjoint_orthogonalRightInverse_le
    (m : ℕ) {c : ℝ} (hc : |c| < 1 / 2) :
    ∃ K : ℝ≥0, ∀ (x : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ), ContDiff ℝ ∞ x →
      (∀ i n, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C) →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (fun z ↦ D.count z) →
      ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
        {a : X → Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤} {p₀ : X}, a p₀ =ᵐ[μ⊤] x →
        ContDiffAt ℝ 2 a p₀ → ∀ (v w : X) (g : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤),
        eLpNorm (fun z ↦ Real.exp (c * infDist z (D.toFinset : Set ℂ)) •
          fderiv ℝ (fun p ↦ fderiv ℝ (fun p ↦ ContinuousLinearMap.adjoint (sobolevFieldValues ∘L
            orthogonalRightInverse sobolevFieldValues (sobolevGaugeFixedOperator (a p)))) p v g)
              p₀ w z) 2 volume ≤
          K * (‖fderiv ℝ (fun p ↦ fderiv ℝ a p v) p₀ w‖₊ +
            ‖fderiv ℝ a p₀ v‖₊ * ‖fderiv ℝ a p₀ w‖₊) *
            eLpNorm (fun z ↦ Real.exp (c * infDist z (D.toFinset : Set ℂ)) • g z) 2 volume := by
  obtain ⟨K, hK⟩ :=
    exists_forall_eLpNorm_exp_mul_infDist_smul_fderiv_fun_fderiv_orthogonalRightInverse_le m
      (c := -c) (by rwa [abs_neg])
  exact ⟨K, fun x D hx hbound hsol hframe hD X _ _ a p₀ hax ha v w g ↦
    eLpNorm_exp_mul_smul_fderiv_fun_fderiv_adjoint_orthogonalRightInverse_le hx hsol hframe hax ha
      v w (by fun_prop) (hK x D hx hbound hsol hframe hD hax ha v w) g⟩

/-- **The weighted Sobolev estimate centred on the zeros for the second parameter derivative of
the adjoints of the orthogonal right inverses, uniformly over the moduli space.** For every degree
`m`, bound `B`, rate `|c| < 1/2` and order `k` there is a constant `K` with the following property.
Let `x` be a smooth plane vortex with the degree-`m` end framing and zero divisor `D` whose
coordinates have bounded derivatives of every order, bounded by `B` through order `k`, and let
`Φ_D = softMinDist 1 D.toFinset`. Let `a` be a family of `L∞` coefficients, `C²` at `p₀`, with
`a p₀` the class of `x`, and let `Q p` be the right inverse of the realization `L_(a p)` with
values `L²`-orthogonal to its kernel, read as an operator on `L²(ℂ; ℝ⁴)` through the values of the
fields. Write `(Q†)''` for the derivative at `p₀` along `w` of `p ↦ D(Q†)(p) v` and `a''` for that
of `p ↦ Da(p) v`. Suppose `Da(p₀) v`, `Da(p₀) w` and `a''` are the classes of smooth fields whose
coordinates have derivatives bounded through order `k` by `Mv`, `Mw` and `M₂`. If the coordinates
of `exp(c Φ_D) g` are given by `G : Fin 4 → H^k(ℂ)`, then those of `exp(c Φ_D) (Q†)'' g` are given
by some `u : Fin 4 → H^(k+1)(ℂ)` with `‖u‖ ≤ K (M₂ + Mv Mw) ‖G‖`. That is,

`‖exp(c Φ_D) (Q†)'' g‖_(H^(k+1)) ≤ K (M₂ + Mv Mw) ‖exp(c Φ_D) g‖_(H^k)`,

with `K` depending only on `m`, `B`, `c` and `k`, not on the position of the zeros. Over a window
of divisors with the weight centred at the origin this is
`exists_forall_norm_exp_mul_smul_fderiv_fun_fderiv_adjoint_orthogonalRightInverse_le`. -/
theorem
    exists_forall_norm_exp_mul_softMinDist_smul_fderiv_fun_fderiv_adjoint_orthogonalRightInverse_le
    (m : ℕ) (B : ℝ) {c : ℝ} (hc : |c| < 1 / 2) (k : ℕ) :
    ∃ K ≥ 0, ∀ (x : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ), ContDiff ℝ ∞ x →
      (∀ i n, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C) →
      (∀ i, ∀ n ≤ k, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ B) →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (fun z ↦ D.count z) →
      ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
        {a : X → Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤} {p₀ : X}, a p₀ =ᵐ[μ⊤] x →
        ContDiffAt ℝ 2 a p₀ → ∀ (v w : X) (βv βw β₂ : ℂ → EuclideanSpace ℝ (Fin 4))
        (Mv Mw M₂ : ℝ), fderiv ℝ a p₀ v =ᵐ[μ⊤] βv → fderiv ℝ a p₀ w =ᵐ[μ⊤] βw →
        fderiv ℝ (fun p ↦ fderiv ℝ a p v) p₀ w =ᵐ[μ⊤] β₂ →
        ContDiff ℝ ∞ βv → ContDiff ℝ ∞ βw → ContDiff ℝ ∞ β₂ →
        (∀ i, ∀ n ≤ k, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ βv z i) z‖ ≤ Mv) →
        (∀ i, ∀ n ≤ k, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ βw z i) z‖ ≤ Mw) →
        (∀ i, ∀ n ≤ k, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ β₂ z i) z‖ ≤ M₂) →
        ∀ (g : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) (G : Fin 4 → H^{(k : ℝ)}(ℂ)),
        (∀ i, ⇑(inclusionLp (Nat.cast_nonneg k) (G i)) =ᵐ[volume]
          fun z ↦ ((Real.exp (c * softMinDist 1 D.toFinset z) • g z) i : ℂ)) →
        ∃ u : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
          (∀ i, ⇑(inclusionLp (by positivity) (u i)) =ᵐ[volume]
            fun z ↦ ((Real.exp (c * softMinDist 1 D.toFinset z) •
              fderiv ℝ (fun p ↦ fderiv ℝ (fun p ↦ ContinuousLinearMap.adjoint (sobolevFieldValues ∘L
                orthogonalRightInverse sobolevFieldValues (sobolevGaugeFixedOperator (a p)))) p v g)
                  p₀ w z) i : ℂ)) ∧
          ‖u‖ ≤ K * (M₂ + Mv * Mw) * ‖G‖ := by
  obtain ⟨KA, hKA, hKAb⟩ :=
    exists_forall_norm_exp_mul_softMinDist_smul_adjoint_orthogonalRightInverse_le m B hc k
  obtain ⟨K₀, hK₀, hK₀b⟩ :=
    exists_forall_exists_mem_ker_inner_sub_eq_zero_and_inclusionLp_ae_eq_softMinDist m B hc k
  obtain ⟨KQ, hKQ, hKQb⟩ :=
    exists_forall_norm_exp_mul_softMinDist_smul_orthogonalRightInverse_le m B hc k
  obtain ⟨Kπ, hKπ, hKπb⟩ :=
    exists_forall_norm_exp_mul_softMinDist_smul_fderiv_orthogonalKerProjection_le m B hc k
  obtain ⟨K₁, hK₁, hK₁b⟩ :=
    exists_forall_norm_exp_mul_softMinDist_smul_fderiv_adjoint_orthogonalRightInverse_le m B hc k
  obtain ⟨K, hK, hKb⟩ :=
    exists_norm_exp_mul_smul_fderiv_fun_fderiv_adjoint_orthogonalRightInverse_le k hKA hK₀ hKQ hKπ
      hK₁
  refine ⟨K, hK, fun x D hx hbound hxb hsol hframe hD X _ _ a p₀ hax ha v w βv βw β₂ Mv Mw M₂ hbv
    hbw hb₂ hβv hβw hβ₂ hβvb hβwb hβ₂b ↦ ?_⟩
  have hd : DifferentiableAt ℝ a p₀ := ha.differentiableAt (by simp)
  -- The generic estimate at the weight `exp(c Φ_D)`, from the zero-centred estimates for `Q†`,
  -- the projection `y₀`, `Q`, `π'_u` and `(Q†)'_u`.
  exact hKb (φ := softMinDist 1 D.toFinset) hx hsol hframe hax ha
    (hKAb x D hx hbound hxb hsol hframe hD (a p₀) hax)
    (hK₀b x D hx hbound hxb hsol hframe hD (a p₀) hax)
    (hKQb x D hx hxb hsol hframe hD (a p₀) hax)
    (hKπb x D hx hbound hxb hsol hframe hD hax hd)
    (hK₁b x D hx hbound hxb hsol hframe hD hax hd) v w βv βw β₂ Mv Mw M₂ hbv hβv hβvb hbw hβw hβwb
    hb₂ hβ₂ hβ₂b

end TauCeti.Vortex
