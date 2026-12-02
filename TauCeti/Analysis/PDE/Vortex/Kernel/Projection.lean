/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Vortex.ExponentialRegularity
public import TauCeti.Analysis.PDE.Vortex.Kernel.Decay
public import TauCeti.Analysis.PDE.Vortex.WeakKernel
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.PDE.Vortex.DerivativeDecay
import TauCeti.Analysis.PDE.Vortex.WindowEstimate
import TauCeti.MeasureTheory.Function.L2Space.ExpWeight

/-!
# Weighted Sobolev estimates for the kernel projection at a plane vortex

At a plane vortex `x`, the gauge-fixed operator `L_x = d₀* ⊕ d₁` (`gaugeFixedOperator`) has a
finite-dimensional weak `L²` kernel `ker L_x = weakGaugeFixedKernel x`, of real dimension `2m` in
degree `m`. The `L²`-orthogonal projection `Π` onto it (`Submodule.starProjection`) and the weak
right inverse `Q` of `L_x` orthogonal to it
(`exists_continuousLinearMap_integral_inner_gaugeFixedAdjoint_eq`) split every `y ∈ H¹` as
`y = Π y + Q (L_x y)`. Correcting approximate solutions built from plane vortices uses both
operators on errors that decay exponentially away from the vortex cores, measured with the weight
`exp(c ρ)`, `ρ(z) = √(1 + |z|²)`, for `|c| < 1/2`. For `Q` the weighted Sobolev estimate
`‖exp(c ρ) Q f‖_(H^(k+1)) ≤ K ‖exp(c ρ) f‖_(H^k)` is
`exists_norm_exp_mul_smul_le_mul_norm_of_integral_inner_gaugeFixedAdjoint_eq`. This file proves the
corresponding estimates for `Π` and for the complementary projection `1 - Π`.

**The kernel.** Every element `u` of the weak kernel decays exponentially at every rate `c < 1/2`:
`exp(c ρ) u` is square integrable (`memLp_exp_mul_smul_of_mem_weakGaugeFixedKernel`), by the
exponential decay of the smooth kernel elements (`memLp_exp_mul_smul_of_mem_gaugeFixedKernel`)
and the elliptic identification of the weak kernel with the smooth one. As a weak solution of
`L_x u = 0`, `exp(c ρ) u` then lies in `H^s` for every `s`
(`exp_mul_smul_mem_sobolevFields_of_mem_weakGaugeFixedKernel`), by weighted elliptic regularity
(`exp_mul_smul_mem_sobolevFields_natCast_add_one_of_memLp`).

**The projection.** For an orthonormal basis `(eᵢ)` of the kernel, `Π f = ∑ᵢ ⟪eᵢ, f⟫ eᵢ`. Writing
`⟪eᵢ, f⟫ = ∫ ⟪exp(-c ρ) eᵢ, exp(c ρ) f⟫` (`TauCeti.abs_inner_le_of_memLp_exp_mul_smul`) and
using the decay of `eᵢ` at the rate `-c`, the coefficients are bounded by the weighted `L²` norm
of `f`, and the decay of `eᵢ` at the rate `c` with all its derivatives gives

`‖exp(c ρ) Π f‖_(H^s) ≤ K ‖exp(c ρ) f‖_(L²)`

for every `s ≥ 0` (`exists_norm_exp_mul_smul_starProjection_le_mul_eLpNorm`). Only the weighted
`L²` norm of `f` enters, so `Π` gains every derivative; for `c > 0` it maps fields decaying like
`exp(-c ρ)` in `L²` to fields decaying at the same rate with all their derivatives. Consequently
the complementary projection satisfies
`‖exp(c ρ) (f - Π f)‖_(H^s) ≤ K ‖exp(c ρ) f‖_(H^s)`
(`exists_norm_exp_mul_smul_sub_starProjection_le_mul_norm`). Sobolev norms are those of the
coordinates in Mathlib's Bessel-potential spaces `H^s(ℂ)`, as in
`TauCeti.Analysis.PDE.Vortex.EllipticEstimate`.

The statements are given at a smooth vortex with `|α| → 1` whose coordinates have bounded
derivatives of every order, and at a continuous vortex lying in the affine field space `A_m^k` for
every `k` (`exists_norm_exp_mul_smul_starProjection_le_mul_eLpNorm_of_forall_mem_framedFieldSpace`,
`exists_norm_exp_mul_smul_sub_starProjection_le_mul_norm_of_forall_mem_framedFieldSpace`). The
constants of these Sobolev estimates depend on the vortex.

**Uniformity over windows of divisors.** In `L²`, the weighted estimates hold with one constant for
all smooth framed vortices of degree `m` whose zeros lie in a fixed disc, collisions of zeros
included; every compact window of `Sym ℂ m` lies in such a disc. The decay of the kernel is uniform
there (`exists_forall_eLpNorm_exp_mul_smul_le_of_mem_weakGaugeFixedKernel_of_forall_mem_norm_le`),
because the exterior estimate behind it is. The projection is then estimated without a basis of
the kernel: `p = Π f` satisfies `‖p‖₂² = ⟪p, f⟫ ≤ ‖exp(-c ρ) p‖₂ ‖exp(c ρ) f‖₂`, and of the two
weights `exp(± c ρ)` on `p` one is at most one while the other is controlled by the uniform decay
(`Submodule.eLpNorm_exp_mul_smul_starProjection_le`, for any subspace of `L²` and any nonnegative
weight). This gives `‖exp(c ρ) Π f‖₂ ≤ K ‖exp(c ρ) f‖₂` and
`‖exp(c ρ) (f - Π f)‖₂ ≤ K ‖exp(c ρ) f‖₂` with `K` depending only on `m`, the radius of the disc
and `c`
(`exists_forall_eLpNorm_exp_mul_smul_starProjection_le_of_forall_mem_norm_le`,
`exists_forall_eLpNorm_exp_mul_smul_sub_starProjection_le_of_forall_mem_norm_le`).

The Sobolev estimates are uniform in the same sense once the derivatives of the vortex through
order `k` are bounded by a fixed `B`. The field `Y = exp(c ρ) Π f` is a weak solution of
`L_x Y = A Y`, where `A = expWeightCoeff c` is the commutator of `L_x` with the weight
(`integral_inner_exp_mul_smul_gaugeFixedAdjoint_eq`), so the elliptic estimate whose constant
depends on `x` only through `B`
(`exists_forall_norm_le_mul_add_of_integral_inner_gaugeFixedAdjoint_eq_add`) bounds
`‖Y‖_(H^(k+1))` by `‖Y‖₂`, which the uniform `L²` estimate bounds by `‖exp(c ρ) f‖₂`. This gives
`‖exp(c ρ) Π f‖_(H^(k+1)) ≤ K ‖exp(c ρ) f‖₂` and
`‖exp(c ρ) (f - Π f)‖_(H^(k+1)) ≤ K ‖exp(c ρ) f‖_(H^(k+1))` with `K` depending only on `m`, the
radius of the disc, `B`, `c` and `k`
(`exists_forall_norm_exp_mul_smul_starProjection_le_mul_eLpNorm_of_forall_mem_norm_le`,
`exists_forall_norm_exp_mul_smul_sub_starProjection_le_mul_norm_of_forall_mem_norm_le`), the
counterparts for the projections of the uniform estimates for the right inverse in
`TauCeti.Analysis.PDE.Vortex.WindowEstimate`.

**Uniformity over the moduli space.** The weight `exp(c ρ)` is centred at the origin, so constants
for it can only be uniform while the zeros stay in a fixed disc. The weight `exp(c d_D)`, where
`d_D(z)` is the distance from `z` to the zeros, follows the zeros instead, and the kernel decays
for it with a constant depending only on `m` and `c`, over the whole noncompact moduli space
(`exists_forall_eLpNorm_exp_mul_infDist_smul_le_of_mem_weakGaugeFixedKernel`, from the decay of
the smooth kernel `exists_forall_eLpNorm_exp_mul_infDist_smul_le_of_mem_gaugeFixedKernel`). The
same duality then gives `‖exp(c d_D) Π f‖₂ ≤ K ‖exp(c d_D) f‖₂` and
`‖exp(c d_D) (f - Π f)‖₂ ≤ K ‖exp(c d_D) f‖₂` with `K` depending only on `m` and `c`
(`exists_forall_eLpNorm_exp_mul_infDist_smul_starProjection_le`,
`exists_forall_eLpNorm_exp_mul_infDist_smul_sub_starProjection_le`). These cover vortices whose
zeros separate without bound or move off to infinity, where no window of divisors applies; the
constant is also uniform through collisions of zeros.

In Sobolev norms the weight is the smooth soft minimum `Φ_D = softMinDist 1 D.toFinset` of the
regularized distances to the zeros, within `1 + log m` of `d_D`, so the `L²` estimates pass to
`exp(c Φ_D)` (`TauCeti.eLpNorm_exp_mul_softMinDist_smul_le`). As over a window, `exp(c Φ_D) Π f`
is a weak solution of `L_x Y = A Y` for the commutator `A = fderivWeightCoeff Φ_D c` of `L_x` with
the weight, and the derivatives of `Φ_D` of every order are bounded independently of the zeros
(`TauCeti.exists_forall_norm_iteratedFDeriv_softMinDist_le`), so the uniform elliptic estimate
applies. This gives `‖exp(c Φ_D) Π f‖_(H^(k+1)) ≤ K ‖exp(c Φ_D) f‖₂` and
`‖exp(c Φ_D) (f - Π f)‖_(H^(k+1)) ≤ K ‖exp(c Φ_D) f‖_(H^(k+1))` with `K` depending only on `m`,
the bound `B` on the derivatives of the vortex through order `k`, `c` and `k`
(`exists_forall_norm_exp_mul_softMinDist_smul_starProjection_le_mul_eLpNorm`,
`exists_forall_norm_exp_mul_softMinDist_smul_sub_starProjection_le_mul_norm`), the counterparts for
the projections of the zero-centred estimates for the right inverse in
`TauCeti.Analysis.PDE.Vortex.WindowEstimate`.

## Main results

* `TauCeti.Vortex.memLp_exp_mul_smul_of_mem_weakGaugeFixedKernel`: weak kernel elements decay
  exponentially in `L²` at every rate below `1/2`.
* `TauCeti.Vortex.exp_mul_smul_mem_sobolevFields_of_mem_weakGaugeFixedKernel`: they decay in every
  Sobolev space `H^s`.
* `TauCeti.Vortex.exists_norm_exp_mul_smul_starProjection_le_mul_eLpNorm`: the weighted Sobolev
  estimate for the kernel projection.
* `TauCeti.Vortex.exists_norm_exp_mul_smul_sub_starProjection_le_mul_norm`: the weighted Sobolev
  estimate for the complementary projection.
* `TauCeti.Vortex.exists_forall_eLpNorm_exp_mul_smul_starProjection_le_of_forall_mem_norm_le`,
  `TauCeti.Vortex.exists_forall_eLpNorm_exp_mul_smul_sub_starProjection_le_of_forall_mem_norm_le`:
  the weighted `L²` estimates for both projections, uniformly over a window of divisors.
* `exists_forall_norm_exp_mul_smul_starProjection_le_mul_eLpNorm_of_forall_mem_norm_le`,
  `exists_forall_norm_exp_mul_smul_sub_starProjection_le_mul_norm_of_forall_mem_norm_le`: the
  weighted Sobolev estimates for both projections, uniformly over a window of divisors.
* `TauCeti.Vortex.exists_forall_eLpNorm_exp_mul_infDist_smul_starProjection_le`,
  `TauCeti.Vortex.exists_forall_eLpNorm_exp_mul_infDist_smul_sub_starProjection_le`: the weighted
  `L²` estimates for both projections with the weight centred on the zeros, uniformly over the
  moduli space.
* `TauCeti.Vortex.exists_forall_norm_exp_mul_softMinDist_smul_starProjection_le_mul_eLpNorm`,
  `TauCeti.Vortex.exists_forall_norm_exp_mul_softMinDist_smul_sub_starProjection_le_mul_norm`: the
  weighted Sobolev estimates for both projections with the weight centred on the zeros, uniformly
  over the moduli space.

## References

* A. Jaffe and C. H. Taubes, *Vortices and Monopoles*, Progress in Physics 2, Birkhäuser, 1980,
  Chapter III.
* C. H. Taubes, *Gr ⇒ SW: From pseudo-holomorphic curves to Seiberg–Witten solutions*,
  J. Differential Geom. 51 (1999), 203–334.
-/

public section

noncomputable section

namespace TauCeti.Vortex

open Complex MeasureTheory Filter Metric BesselPotentialSpace
open scoped Topology RealInnerProductSpace ContDiff BesselPotentialSpace NNReal ENNReal

variable {x : ℂ → EuclideanSpace ℝ (Fin 4)}

/-! ### Exponential decay of the weak kernel -/

/-- **Weak kernel elements decay exponentially.** Let `x` be a smooth solution of the plane vortex
equations with `|α| → 1` at infinity whose coordinates have bounded derivatives of every order. For
every rate `c < 1/2` and every element `u` of the weak `L²` kernel of `L_x`, the field
`exp(c ρ) u`, `ρ(z) = √(1 + |z|²)`, is square integrable. -/
theorem memLp_exp_mul_smul_of_mem_weakGaugeFixedKernel (hx : ContDiff ℝ ∞ x)
    (hbound : ∀ i n, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C)
    (hsol : ∀ z, equation x z = 0)
    (hlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    {c : ℝ} (hc : c < 1 / 2) {u : Lp (EuclideanSpace ℝ (Fin 4)) 2 (volume : Measure ℂ)}
    (hu : u ∈ weakGaugeFixedKernel x) :
    MemLp (fun z ↦ Real.exp (c * √(1 + ‖z‖ ^ 2)) • u z) 2 volume := by
  obtain ⟨y, -, -, hy, huy⟩ :=
    exists_contDiff_and_mem_gaugeFixedKernel_ae_eq_of_mem_weakGaugeFixedKernel hx hbound hu
  have hcov := tendsto_covariantDerivative_cocompact (contDiff_euclidean.1 hx 0).continuous
    ((contDiff_euclidean.1 hx 2).of_le (by simp))
    ((contDiff_euclidean.1 hx 3).of_le (by simp)) hsol hlim 1
  refine (memLp_exp_mul_smul_of_mem_gaugeFixedKernel (hx.of_le (by exact_mod_cast le_top)) hsol
    hlim hcov hc hy).ae_eq ?_
  filter_upwards [huy] with z hz
  rw [hz]

/-- **Weak kernel elements decay exponentially in every Sobolev space.** Let `x` be a smooth
solution of the plane vortex equations with `|α| → 1` at infinity whose coordinates have bounded
derivatives of every order. For every rate `c < 1/2` and every element `u` of the weak `L²` kernel
of `L_x`, the field `exp(c ρ) u`, `ρ(z) = √(1 + |z|²)`, lies in `H^s` for every `s`. -/
theorem exp_mul_smul_mem_sobolevFields_of_mem_weakGaugeFixedKernel (hx : ContDiff ℝ ∞ x)
    (hbound : ∀ i n, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C)
    (hsol : ∀ z, equation x z = 0)
    (hlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    {c : ℝ} (hc : c < 1 / 2) {u : Lp (EuclideanSpace ℝ (Fin 4)) 2 (volume : Measure ℂ)}
    (hu : u ∈ weakGaugeFixedKernel x) (s : ℝ) :
    (fun z ↦ Real.exp (c * √(1 + ‖z‖ ^ 2)) • u z) ∈ sobolevFields s := by
  obtain ⟨k, hk⟩ := exists_nat_ge s
  have hweak : ∀ η : ℂ → EuclideanSpace ℝ (Fin 4), ContDiff ℝ ∞ η → HasCompactSupport η →
      ∫ z, ⟪u z, gaugeFixedAdjoint x η z⟫ = ∫ z, ⟪(0 : ℂ → EuclideanSpace ℝ (Fin 4)) z, η z⟫ :=
    fun η hη hηc ↦ by
      simpa using (mem_weakGaugeFixedKernel_iff hx.continuous).1 hu η hη hηc
  have hwf : (fun z ↦ Real.exp (c * √(1 + ‖z‖ ^ 2)) • (0 : ℂ → EuclideanSpace ℝ (Fin 4)) z) ∈
      sobolevFields k := by
    convert (sobolevFields k).zero_mem using 1
    funext z
    simp
  refine sobolevFields_mono (s := (k : ℝ) + 1) (by linarith) ?_
  exact exp_mul_smul_mem_sobolevFields_natCast_add_one_of_memLp k hx (fun i n _ ↦ hbound i n)
    (Lp.memLp u) MemLp.zero hweak
    (memLp_exp_mul_smul_of_mem_weakGaugeFixedKernel hx hbound hsol hlim hc hu) hwf

/-! ### The kernel projection -/

/-- **The weighted Sobolev estimate for the kernel projection.** Let `x` be a smooth solution of the
plane vortex equations with `|α| → 1` at infinity whose coordinates have bounded derivatives of
every order, let `ρ(z) = √(1 + |z|²)`, `|c| < 1/2` and `s ≥ 0`, and let `Π` be the `L²`-orthogonal
projection onto the weak kernel of `L_x`. There is a constant `K` such that for every field `f`
with `exp(c ρ) f` square integrable, `exp(c ρ) Π f` lies in `H^s` with
`‖exp(c ρ) Π f‖_(H^s) ≤ K ‖exp(c ρ) f‖_(L²)`, the Sobolev norm being that of the coordinates. -/
theorem exists_norm_exp_mul_smul_starProjection_le_mul_eLpNorm {s : ℝ} (hs : 0 ≤ s)
    (hx : ContDiff ℝ ∞ x)
    (hbound : ∀ i n, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C)
    (hsol : ∀ z, equation x z = 0)
    (hlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    {c : ℝ} (hc : |c| < 1 / 2) :
    ∃ K ≥ 0, ∀ f : Lp (EuclideanSpace ℝ (Fin 4)) 2 (volume : Measure ℂ),
      MemLp (fun z ↦ Real.exp (c * √(1 + ‖z‖ ^ 2)) • f z) 2 volume →
      ∃ u : Fin 4 → H^{s}(ℂ),
        (∀ a, ⇑(inclusionLp hs (u a)) =ᵐ[volume] fun z ↦
          ((Real.exp (c * √(1 + ‖z‖ ^ 2)) • (weakGaugeFixedKernel x).starProjection f z) a : ℂ)) ∧
        ‖u‖ ≤ K * (eLpNorm (fun z ↦ Real.exp (c * √(1 + ‖z‖ ^ 2)) • f z) 2 volume).toReal := by
  have := finiteDimensional_weakGaugeFixedKernel_of_tendsto_normSq hx hbound
    (fun w ↦ by simp [hsol w]) hlim
  set b := stdOrthonormalBasis ℝ (weakGaugeFixedKernel x)
  set e : _ → Lp (EuclideanSpace ℝ (Fin 4)) 2 (volume : Measure ℂ) := fun i ↦ b i
  have he (i) : e i ∈ weakGaugeFixedKernel x := (b i).property
  -- The Sobolev coordinates `v i` of the weighted basis vectors `exp(c ρ) eᵢ`.
  have hv (i) := (mem_sobolevFields_iff_exists_inclusionLp_ae_eq hs).1
    (exp_mul_smul_mem_sobolevFields_of_mem_weakGaugeFixedKernel hx hbound hsol hlim
      (lt_of_le_of_lt (le_abs_self c) hc) (he i) s)
  choose v hv using hv
  set C : _ → ℝ := fun i ↦
    (eLpNorm (fun z ↦ Real.exp (-c * √(1 + ‖z‖ ^ 2)) • e i z) 2 volume).toReal
  refine ⟨∑ i, C i * ‖v i‖, by positivity, fun f hf ↦ ?_⟩
  set N := (eLpNorm (fun z ↦ Real.exp (c * √(1 + ‖z‖ ^ 2)) • f z) 2 volume).toReal
  refine ⟨∑ i, (⟪e i, f⟫ : ℂ) • v i, fun a ↦ ?_, ?_⟩
  · -- Coordinates: `exp(c ρ) Π f = ∑ᵢ ⟪eᵢ, f⟫ exp(c ρ) eᵢ`.
    have hproj : ⇑((weakGaugeFixedKernel x).starProjection f) =ᵐ[volume]
        fun z ↦ ∑ i, ⟪e i, f⟫ • e i z := by
      rw [b.starProjection_eq_sum_rankOne]
      simp only [FunLike.coe_sum, Finset.sum_apply, InnerProductSpace.rankOne_apply]
      refine (Lp.coeFn_finsetSum _ _).trans
        ((eventuallyEq_sum fun i _ ↦ Lp.coeFn_smul _ _).trans ?_)
      filter_upwards with z
      simp [e]
    have hcoord : ⇑(inclusionLp hs ((∑ i, (⟪e i, f⟫ : ℂ) • v i) a)) =ᵐ[volume]
        fun z ↦ ∑ i, (⟪e i, f⟫ : ℂ) * inclusionLp hs (v i a) z := by
      simp only [Finset.sum_apply, Pi.smul_apply, map_sum, map_smul]
      refine (Lp.coeFn_finsetSum _ _).trans
        ((eventuallyEq_sum fun i _ ↦ Lp.coeFn_smul _ _).trans ?_)
      filter_upwards with z
      simp
    filter_upwards [hcoord, hproj, ae_all_iff.2 fun i ↦ hv i a] with z hz hprojz hvz
    simp only [hz, hvz, hprojz, Finset.smul_sum, smul_comm (Real.exp _)]
    simp
  · -- Norm: each coefficient is at most `‖exp(-c ρ) eᵢ‖₂ ‖exp(c ρ) f‖₂`.
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    have h := abs_inner_le_of_memLp_exp_mul_smul
      (memLp_exp_mul_smul_of_mem_weakGaugeFixedKernel hx hbound hsol hlim
        (lt_of_le_of_lt (neg_le_abs c) hc) (he i)) hf
    calc |⟪e i, f⟫| * ‖v i‖ ≤ C i * N * ‖v i‖ := by gcongr
      _ = C i * ‖v i‖ * N := by ring

/-- For a real weight `φ`, a weighted Sobolev bound `‖exp(c φ) Π f‖_(H^s) ≤ K ‖exp(c φ) f‖_(L²)` for
the kernel projection gives the bound `‖exp(c φ) (f - Π f)‖_(H^s) ≤ (1 + 4 K) ‖exp(c φ) f‖_(H^s)`
for the complementary projection, since the `L²` norm of a field is at most `4` times the norm of
its coordinates in `H^s`. -/
private theorem exists_norm_exp_mul_smul_sub_starProjection_le {s : ℝ} (hs : 0 ≤ s) {φ : ℂ → ℝ}
    {c K : ℝ} (hK : 0 ≤ K)
    (hKproj : ∀ f : Lp (EuclideanSpace ℝ (Fin 4)) 2 (volume : Measure ℂ),
      MemLp (fun z ↦ Real.exp (c * φ z) • f z) 2 volume →
      ∃ u : Fin 4 → H^{s}(ℂ),
        (∀ a, ⇑(inclusionLp hs (u a)) =ᵐ[volume] fun z ↦
          ((Real.exp (c * φ z) • (weakGaugeFixedKernel x).starProjection f z) a : ℂ)) ∧
        ‖u‖ ≤ K * (eLpNorm (fun z ↦ Real.exp (c * φ z) • f z) 2 volume).toReal)
    (f : Lp (EuclideanSpace ℝ (Fin 4)) 2 (volume : Measure ℂ)) (v : Fin 4 → H^{s}(ℂ))
    (hv : ∀ a, ⇑(inclusionLp hs (v a)) =ᵐ[volume]
      fun z ↦ ((Real.exp (c * φ z) • f z) a : ℂ)) :
    ∃ u : Fin 4 → H^{s}(ℂ),
      (∀ a, ⇑(inclusionLp hs (u a)) =ᵐ[volume] fun z ↦
        ((Real.exp (c * φ z) •
          (f - (weakGaugeFixedKernel x).starProjection f) z) a : ℂ)) ∧
      ‖u‖ ≤ (1 + 4 * K) * ‖v‖ := by
  have hf : MemLp (fun z ↦ Real.exp (c * φ z) • f z) 2 volume :=
    memLp_of_forall_inclusionLp_ae_eq hs hv
  obtain ⟨w, hw, hwK⟩ := hKproj f hf
  refine ⟨v - w, fun a ↦ ?_, ?_⟩
  · have hsub : ⇑(inclusionLp hs (v a - w a)) =ᵐ[volume]
        ⇑(inclusionLp hs (v a)) - ⇑(inclusionLp hs (w a)) := by
      rw [map_sub]
      exact Lp.coeFn_sub _ _
    filter_upwards [hsub, hv a, hw a,
      Lp.coeFn_sub f ((weakGaugeFixedKernel x).starProjection f)] with z hz hvz hwz hfz
    simp only [Pi.sub_apply, hz, hvz, hwz, hfz, smul_sub, PiLp.sub_apply, Complex.ofReal_sub]
  · -- `‖exp(c φ) f‖_(L²) ≤ 4 ‖v‖`.
    have hN : (eLpNorm (fun z ↦ Real.exp (c * φ z) • f z) 2 volume).toReal ≤
        4 * ‖v‖ :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) (eLpNorm_le_of_forall_inclusionLp_ae_eq hs hv)
    calc ‖v - w‖ ≤ ‖v‖ + ‖w‖ := norm_sub_le _ _
      _ ≤ ‖v‖ + K * (4 * ‖v‖) := by gcongr; exact hwK.trans (by gcongr)
      _ = (1 + 4 * K) * ‖v‖ := by ring

/-- **The weighted Sobolev estimate for the complementary projection.** Let `x` be a smooth solution
of the plane vortex equations with `|α| → 1` at infinity whose coordinates have bounded derivatives
of every order, let `ρ(z) = √(1 + |z|²)`, `|c| < 1/2` and `s ≥ 0`, and let `Π` be the
`L²`-orthogonal projection onto the weak kernel of `L_x`. There is a constant `K` such that for
every field `f` with `exp(c ρ) f ∈ H^s`, the component `f - Π f` orthogonal to the kernel satisfies
`‖exp(c ρ) (f - Π f)‖_(H^s) ≤ K ‖exp(c ρ) f‖_(H^s)`, the Sobolev norms being those of the
coordinates. -/
theorem exists_norm_exp_mul_smul_sub_starProjection_le_mul_norm {s : ℝ} (hs : 0 ≤ s)
    (hx : ContDiff ℝ ∞ x)
    (hbound : ∀ i n, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C)
    (hsol : ∀ z, equation x z = 0)
    (hlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    {c : ℝ} (hc : |c| < 1 / 2) :
    ∃ K ≥ 0, ∀ f : Lp (EuclideanSpace ℝ (Fin 4)) 2 (volume : Measure ℂ), ∀ v : Fin 4 → H^{s}(ℂ),
      (∀ a, ⇑(inclusionLp hs (v a)) =ᵐ[volume]
        fun z ↦ ((Real.exp (c * √(1 + ‖z‖ ^ 2)) • f z) a : ℂ)) →
      ∃ u : Fin 4 → H^{s}(ℂ),
        (∀ a, ⇑(inclusionLp hs (u a)) =ᵐ[volume] fun z ↦
          ((Real.exp (c * √(1 + ‖z‖ ^ 2)) •
            (f - (weakGaugeFixedKernel x).starProjection f) z) a : ℂ)) ∧
        ‖u‖ ≤ K * ‖v‖ := by
  obtain ⟨K, hK, hKproj⟩ :=
    exists_norm_exp_mul_smul_starProjection_le_mul_eLpNorm hs hx hbound hsol hlim hc
  exact ⟨1 + 4 * K, by positivity, exists_norm_exp_mul_smul_sub_starProjection_le hs hK hKproj⟩

/-! ### Vortices of every `A_m^k` -/

/-- **The weighted Sobolev estimate for the kernel projection at a vortex of every `A_m^k`.** Let
`x` be a continuous solution of the plane vortex equations lying in the affine field space `A_m^k`
for every `k`, let `ρ(z) = √(1 + |z|²)`, `|c| < 1/2` and `s ≥ 0`. There is a constant `K` such that
`‖exp(c ρ) Π f‖_(H^s) ≤ K ‖exp(c ρ) f‖_(L²)` for the `L²`-orthogonal projection `Π` onto the weak
kernel of `L_x`, in the sense of `exists_norm_exp_mul_smul_starProjection_le_mul_eLpNorm`. -/
theorem exists_norm_exp_mul_smul_starProjection_le_mul_eLpNorm_of_forall_mem_framedFieldSpace
    {s : ℝ} (hs : 0 ≤ s) {b : ContDiffBump (0 : ℝ)} {m : ℕ} (hx : Continuous x)
    (hmem : ∀ k : ℕ, x ∈ framedFieldSpace b m k) (hsol : ∀ z, equation x z = 0) {c : ℝ}
    (hc : |c| < 1 / 2) :
    ∃ K ≥ 0, ∀ f : Lp (EuclideanSpace ℝ (Fin 4)) 2 (volume : Measure ℂ),
      MemLp (fun z ↦ Real.exp (c * √(1 + ‖z‖ ^ 2)) • f z) 2 volume →
      ∃ u : Fin 4 → H^{s}(ℂ),
        (∀ a, ⇑(inclusionLp hs (u a)) =ᵐ[volume] fun z ↦
          ((Real.exp (c * √(1 + ‖z‖ ^ 2)) • (weakGaugeFixedKernel x).starProjection f z) a : ℂ)) ∧
        ‖u‖ ≤ K * (eLpNorm (fun z ↦ Real.exp (c * √(1 + ‖z‖ ^ 2)) • f z) 2 volume).toReal :=
  exists_norm_exp_mul_smul_starProjection_le_mul_eLpNorm hs
    (contDiff_of_forall_mem_framedFieldSpace hx hmem)
    (exists_norm_iteratedFDeriv_le_of_forall_mem_framedFieldSpace hx hmem) hsol
    (tendsto_normSq_of_mem_framedFieldSpace one_lt_two (by exact_mod_cast hmem 2) hx) hc

/-- **The weighted Sobolev estimate for the complementary projection at a vortex of every
`A_m^k`.** Let `x` be a continuous solution of the plane vortex equations lying in the affine field
space `A_m^k` for every `k`, let `ρ(z) = √(1 + |z|²)`, `|c| < 1/2` and `s ≥ 0`. There is a constant
`K` such that `‖exp(c ρ) (f - Π f)‖_(H^s) ≤ K ‖exp(c ρ) f‖_(H^s)` for the `L²`-orthogonal
projection `Π` onto the weak kernel of `L_x`, in the sense of
`exists_norm_exp_mul_smul_sub_starProjection_le_mul_norm`. -/
theorem exists_norm_exp_mul_smul_sub_starProjection_le_mul_norm_of_forall_mem_framedFieldSpace
    {s : ℝ} (hs : 0 ≤ s) {b : ContDiffBump (0 : ℝ)} {m : ℕ} (hx : Continuous x)
    (hmem : ∀ k : ℕ, x ∈ framedFieldSpace b m k) (hsol : ∀ z, equation x z = 0) {c : ℝ}
    (hc : |c| < 1 / 2) :
    ∃ K ≥ 0, ∀ f : Lp (EuclideanSpace ℝ (Fin 4)) 2 (volume : Measure ℂ), ∀ v : Fin 4 → H^{s}(ℂ),
      (∀ a, ⇑(inclusionLp hs (v a)) =ᵐ[volume]
        fun z ↦ ((Real.exp (c * √(1 + ‖z‖ ^ 2)) • f z) a : ℂ)) →
      ∃ u : Fin 4 → H^{s}(ℂ),
        (∀ a, ⇑(inclusionLp hs (u a)) =ᵐ[volume] fun z ↦
          ((Real.exp (c * √(1 + ‖z‖ ^ 2)) •
            (f - (weakGaugeFixedKernel x).starProjection f) z) a : ℂ)) ∧
        ‖u‖ ≤ K * ‖v‖ :=
  exists_norm_exp_mul_smul_sub_starProjection_le_mul_norm hs
    (contDiff_of_forall_mem_framedFieldSpace hx hmem)
    (exists_norm_iteratedFDeriv_le_of_forall_mem_framedFieldSpace hx hmem) hsol
    (tendsto_normSq_of_mem_framedFieldSpace one_lt_two (by exact_mod_cast hmem 2) hx) hc

/-! ### Uniformity over windows of divisors -/

/-- A weak kernel element of `L_x`, at a smooth vortex whose coordinates have bounded derivatives,
agrees almost everywhere with a smooth kernel element `y`, so it has the same norm as `y` under
every weight. -/
private theorem exists_mem_gaugeFixedKernel_eLpNorm_eq (hx : ContDiff ℝ ∞ x)
    (hbound : ∀ i n, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C)
    {u : Lp (EuclideanSpace ℝ (Fin 4)) 2 (volume : Measure ℂ)} (hu : u ∈ weakGaugeFixedKernel x) :
    ∃ y ∈ gaugeFixedKernel x, eLpNorm u 2 volume = eLpNorm y 2 volume ∧
      ∀ w : ℂ → ℝ, eLpNorm (fun z ↦ w z • u z) 2 volume = eLpNorm (fun z ↦ w z • y z) 2 volume := by
  obtain ⟨y, -, -, hy, huy⟩ :=
    exists_contDiff_and_mem_gaugeFixedKernel_ae_eq_of_mem_weakGaugeFixedKernel hx hbound hu
  refine ⟨y, hy, eLpNorm_congr_ae huy, fun w ↦ eLpNorm_congr_ae ?_⟩
  filter_upwards [huy] with z hz
  rw [hz]

/-- **Exponential decay of the weak kernel, uniformly over a window of divisors.** For every
degree `m`, radius `R₀` and rate `c < 1/2` there is a constant `K` with the following property,
where `ρ(z) = √(1 + |z|²)`. Let `x` be a smooth plane vortex with the degree-`m` end framing whose
zeros lie in the closed disc of radius `R₀` and whose coordinates have bounded derivatives of every
order. Then every element `u` of the weak `L²` kernel of `L_x` satisfies `‖exp(c ρ) u‖₂ ≤ K ‖u‖₂`.
The constant depends only on `m`, `R₀` and `c`; the derivative bounds only serve to identify the
weak kernel with the smooth one. -/
theorem exists_forall_eLpNorm_exp_mul_smul_le_of_mem_weakGaugeFixedKernel_of_forall_mem_norm_le
    (m : ℕ) (R₀ : ℝ) {c : ℝ} (hc : c < 1 / 2) :
    ∃ K : ℝ≥0, ∀ (x : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ), ContDiff ℝ ∞ x →
      (∀ i n, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C) →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (fun z ↦ D.count z) → (∀ b ∈ D, ‖b‖ ≤ R₀) →
      ∀ u ∈ weakGaugeFixedKernel x,
        eLpNorm (fun z ↦ Real.exp (c * √(1 + ‖z‖ ^ 2)) • u z) 2 volume ≤
          K * eLpNorm u 2 volume := by
  obtain ⟨K, hK⟩ :=
    exists_forall_eLpNorm_exp_mul_smul_le_of_mem_gaugeFixedKernel_of_forall_mem_norm_le m R₀ hc
  refine ⟨K, fun x D hx hbound hsol hframe hD hD₀ u hu ↦ ?_⟩
  obtain ⟨y, hy, hn, hw⟩ := exists_mem_gaugeFixedKernel_eLpNorm_eq hx hbound hu
  exact (hw _).trans_le ((hK x D hx hsol hframe hD hD₀ y hy).trans_eq (by rw [hn]))

/-- **The weighted estimate for the kernel projection, uniformly over a window of divisors.** For
every degree `m`, radius `R₀` and rate `|c| < 1/2` there is a constant `K` with the following
property, where `ρ(z) = √(1 + |z|²)`. Let `x` be a smooth plane vortex with the degree-`m` end
framing whose zeros lie in the closed disc of radius `R₀` and whose coordinates have bounded
derivatives of every order, and let `Π` be the `L²`-orthogonal projection onto the weak kernel of
`L_x`. Then every field `f` satisfies

`‖exp(c ρ) Π f‖₂ ≤ K ‖exp(c ρ) f‖₂`,

where either side may be infinite.

The constant depends only on `m`, `R₀` and `c`, not on the vortex or on the position of its zeros
in the disc, collisions included. -/
theorem exists_forall_eLpNorm_exp_mul_smul_starProjection_le_of_forall_mem_norm_le (m : ℕ)
    (R₀ : ℝ) {c : ℝ} (hc : |c| < 1 / 2) :
    ∃ K : ℝ≥0, ∀ (x : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ), ContDiff ℝ ∞ x →
      (∀ i n, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C) →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (fun z ↦ D.count z) → (∀ b ∈ D, ‖b‖ ≤ R₀) →
      ∀ f : Lp (EuclideanSpace ℝ (Fin 4)) 2 (volume : Measure ℂ),
        eLpNorm (fun z ↦ Real.exp (c * √(1 + ‖z‖ ^ 2)) •
          (weakGaugeFixedKernel x).starProjection f z) 2 volume ≤
            K * eLpNorm (fun z ↦ Real.exp (c * √(1 + ‖z‖ ^ 2)) • f z) 2 volume := by
  obtain ⟨K, hK⟩ :=
    exists_forall_eLpNorm_exp_mul_smul_le_of_mem_weakGaugeFixedKernel_of_forall_mem_norm_le m R₀
      hc
  exact ⟨K, fun x D hx hbound hsol hframe hD hD₀ ↦
    (weakGaugeFixedKernel x).eLpNorm_exp_mul_smul_starProjection_le
      (continuous_const.add (continuous_norm.pow 2)).sqrt.aestronglyMeasurable
      (ae_of_all _ fun _ ↦ Real.sqrt_nonneg _) (hK x D hx hbound hsol hframe hD hD₀)⟩

/-- **The weighted estimate for the complementary projection, uniformly over a window of
divisors.** For every degree `m`, radius `R₀` and rate `|c| < 1/2` there is a constant `K` such
that, under the hypotheses of
`exists_forall_eLpNorm_exp_mul_smul_starProjection_le_of_forall_mem_norm_le`, the component
`f - Π f` orthogonal to the weak kernel satisfies `‖exp(c ρ) (f - Π f)‖₂ ≤ K ‖exp(c ρ) f‖₂`, where
either side may be infinite. The constant depends only on `m`, `R₀` and `c`. -/
theorem exists_forall_eLpNorm_exp_mul_smul_sub_starProjection_le_of_forall_mem_norm_le (m : ℕ)
    (R₀ : ℝ) {c : ℝ} (hc : |c| < 1 / 2) :
    ∃ K : ℝ≥0, ∀ (x : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ), ContDiff ℝ ∞ x →
      (∀ i n, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C) →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (fun z ↦ D.count z) → (∀ b ∈ D, ‖b‖ ≤ R₀) →
      ∀ f : Lp (EuclideanSpace ℝ (Fin 4)) 2 (volume : Measure ℂ),
        eLpNorm (fun z ↦ Real.exp (c * √(1 + ‖z‖ ^ 2)) •
          (f - (weakGaugeFixedKernel x).starProjection f) z) 2 volume ≤
            K * eLpNorm (fun z ↦ Real.exp (c * √(1 + ‖z‖ ^ 2)) • f z) 2 volume := by
  obtain ⟨K, hK⟩ :=
    exists_forall_eLpNorm_exp_mul_smul_le_of_mem_weakGaugeFixedKernel_of_forall_mem_norm_le m R₀
      hc
  refine ⟨1 + K, fun x D hx hbound hsol hframe hD hD₀ f ↦ ?_⟩
  rw [ENNReal.coe_add, ENNReal.coe_one]
  exact (weakGaugeFixedKernel x).eLpNorm_exp_mul_smul_sub_starProjection_le
    (continuous_const.add (continuous_norm.pow 2)).sqrt.aestronglyMeasurable
    (ae_of_all _ fun _ ↦ Real.sqrt_nonneg _) (hK x D hx hbound hsol hframe hD hD₀) f

/-- A weighted `L²` bound `‖exp(c φ) Π f‖₂ ≤ K₀ ‖exp(c φ) f‖₂` for the kernel projection gives
the Sobolev bound `‖exp(c φ) Π f‖_(H^(k+1)) ≤ K₁ K₀ ‖exp(c φ) f‖₂`, where `K₁` is a constant in the
elliptic estimate for `L_x - A` with `A = fderivWeightCoeff φ c`, since `exp(c φ) Π f` solves
`L_x Y = A Y`. The weight exponent `φ` is arbitrary; it is `ρ` or the soft distance to the zeros
below. -/
private theorem exists_norm_exp_mul_smul_starProjection_le_of_eLpNorm_le (k : ℕ)
    (hx : ContDiff ℝ ∞ x)
    (hbound : ∀ i, ∀ n ≤ k, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C)
    {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ) {c K₁ : ℝ}
    (hφb : ∀ i j, ∃ M ≥ 0, ∀ n ≤ k, ∀ z, ‖iteratedFDeriv ℝ n (fderivWeightCoeff φ c i j) z‖ ≤ M)
    (hK₁ : 0 ≤ K₁)
    (hK₁b : ∀ (y f : ℂ → EuclideanSpace ℝ (Fin 4)) (u : Fin 4 → H^{(k : ℝ) + 1}(ℂ))
      (v : Fin 4 → H^{(k : ℝ)}(ℂ)),
      (∀ a, ⇑(inclusionLp (by positivity) (u a)) =ᵐ[volume] fun z ↦ (y z a : ℂ)) →
      (∀ a, ⇑(inclusionLp (Nat.cast_nonneg k) (v a)) =ᵐ[volume] fun z ↦ (f z a : ℂ)) →
      (∀ η : ℂ → EuclideanSpace ℝ (Fin 4), ContDiff ℝ ∞ η → HasCompactSupport η →
        ∫ z, ⟪y z, gaugeFixedAdjoint x η z⟫ =
          ∫ z, ⟪f z + WithLp.toLp 2 (fun i ↦ ∑ j : Fin 4, fderivWeightCoeff φ c i j z * y z j),
            η z⟫) →
      ‖u‖ ≤ K₁ * (‖v‖ + (eLpNorm y 2 volume).toReal))
    {K₀ : ℝ≥0} (f : Lp (EuclideanSpace ℝ (Fin 4)) 2 (volume : Measure ℂ))
    (hf : MemLp (fun z ↦ Real.exp (c * φ z) • f z) 2 volume)
    (hK : eLpNorm (fun z ↦ Real.exp (c * φ z) • (weakGaugeFixedKernel x).starProjection f z) 2
        volume ≤ K₀ * eLpNorm (fun z ↦ Real.exp (c * φ z) • f z) 2 volume) :
    ∃ u : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
      (∀ a, ⇑(inclusionLp (by positivity) (u a)) =ᵐ[volume] fun z ↦
        ((Real.exp (c * φ z) • (weakGaugeFixedKernel x).starProjection f z) a : ℂ)) ∧
      ‖u‖ ≤ K₁ * K₀ * (eLpNorm (fun z ↦ Real.exp (c * φ z) • f z) 2 volume).toReal := by
  set p := (weakGaugeFixedKernel x).starProjection f
  have hwp : MemLp (fun z ↦ Real.exp (c * φ z) • p z) 2 volume :=
    memLp_iff.2 <| hK.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf.eLpNorm_lt_top)
  have hweak (η : ℂ → EuclideanSpace ℝ (Fin 4)) (hη : ContDiff ℝ 2 η)
      (hηc : HasCompactSupport η) :
      ∫ z, ⟪p z, gaugeFixedAdjoint x η z⟫ = ∫ z, ⟪(0 : ℂ → EuclideanSpace ℝ (Fin 4)) z, η z⟫ := by
    simpa using (mem_weakGaugeFixedKernel_iff_contDiff_two hx.continuous).1
      ((weakGaugeFixedKernel x).starProjection_apply_mem f) η hη hηc
  -- The elliptic estimate with right side `0` bounds `exp(c φ) Π f` by its `L²` norm.
  obtain ⟨u, hu, hun⟩ := exists_inclusionLp_ae_eq_and_norm_le_add_eLpNorm_exp_mul_smul k hx
    hbound hφ hφb hK₁b MemLp.zero (Lp.memLp p) hweak hwp (v := 0)
    (fun a ↦ by simpa [Pi.zero_def] using Lp.coeFn_zero ℂ 2 (volume : Measure ℂ))
  have hY : (eLpNorm (fun z ↦ Real.exp (c * φ z) • p z) 2 volume).toReal ≤
      K₀ * (eLpNorm (fun z ↦ Real.exp (c * φ z) • f z) 2 volume).toReal := by
    simpa [ENNReal.toReal_mul] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hf.eLpNorm_ne_top) hK
  refine ⟨u, hu, hun.trans ?_⟩
  rw [norm_zero, zero_add, mul_assoc]
  gcongr

/-- **The weighted Sobolev estimate for the kernel projection, uniformly over a window of
divisors.** For every degree `m`, radius `R₀`, bound `B`, rate `|c| < 1/2` and order `k` there is a
constant `K` with the following property, where `ρ(z) = √(1 + |z|²)`. Let `x` be a smooth plane
vortex with the degree-`m` end framing whose zeros lie in the closed disc of radius `R₀`, whose
coordinates have bounded derivatives of every order and derivatives bounded by `B` through order
`k`, and let `Π` be the `L²`-orthogonal projection onto the weak kernel of `L_x`. For every field
`f` with `exp(c ρ) f` square integrable, the coordinates of `exp(c ρ) Π f` are given by some
`u : Fin 4 → H^(k+1)(ℂ)` with `‖u‖ ≤ K ‖exp(c ρ) f‖₂`. That is,

`‖exp(c ρ) Π f‖_(H^(k+1)) ≤ K ‖exp(c ρ) f‖₂`,

with `K` depending only on `m`, `R₀`, `B`, `c` and `k`, not on the vortex or on the position of
its zeros in the disc, collisions included. For a single vortex this is
`exists_norm_exp_mul_smul_starProjection_le_mul_eLpNorm`. -/
theorem exists_forall_norm_exp_mul_smul_starProjection_le_mul_eLpNorm_of_forall_mem_norm_le
    (m : ℕ) (R₀ B : ℝ) {c : ℝ} (hc : |c| < 1 / 2) (k : ℕ) :
    ∃ K ≥ 0, ∀ (x : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ), ContDiff ℝ ∞ x →
      (∀ i n, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C) →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (fun z ↦ D.count z) → (∀ b ∈ D, ‖b‖ ≤ R₀) →
      (∀ i, ∀ n ≤ k, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ B) →
      ∀ f : Lp (EuclideanSpace ℝ (Fin 4)) 2 (volume : Measure ℂ),
      MemLp (fun z ↦ Real.exp (c * √(1 + ‖z‖ ^ 2)) • f z) 2 volume →
      ∃ u : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
        (∀ a, ⇑(inclusionLp (by positivity) (u a)) =ᵐ[volume] fun z ↦
          ((Real.exp (c * √(1 + ‖z‖ ^ 2)) • (weakGaugeFixedKernel x).starProjection f z) a : ℂ)) ∧
        ‖u‖ ≤ K * (eLpNorm (fun z ↦ Real.exp (c * √(1 + ‖z‖ ^ 2)) • f z) 2 volume).toReal := by
  -- `exp(c ρ) Π f` solves `L_x Y = A Y` for the weight commutator `A`, so the uniform elliptic
  -- estimate bounds it in `H^(k+1)` by its `L²` norm, which the uniform weighted `L²` estimate
  -- bounds by `‖exp(c ρ) f‖₂`.
  obtain ⟨K₀, hK₀⟩ :=
    exists_forall_eLpNorm_exp_mul_smul_starProjection_le_of_forall_mem_norm_le m R₀ hc
  have hρ : ContDiff ℝ ∞ fun z : ℂ ↦ √(1 + ‖z‖ ^ 2) := contDiff_sqrt_add_norm_sq one_pos
  obtain ⟨M, hM0, hM⟩ := exists_forall_norm_iteratedFDeriv_expWeightCoeff_le c k
  rw [expWeightCoeff_eq_fderivWeightCoeff] at hM
  obtain ⟨K₁, hK₁, hK₁b⟩ :=
    exists_forall_norm_le_mul_add_of_integral_inner_gaugeFixedAdjoint_eq_add k (max B M)
  exact ⟨K₁ * K₀, by positivity, fun x D hx hbound hsol hframe hD hD₀ hxb f hf ↦
    exists_norm_exp_mul_smul_starProjection_le_of_eLpNorm_le k hx (fun i n hn ↦ ⟨B, hxb i n hn⟩)
      hρ (fun i j ↦ ⟨M, hM0, hM i j⟩) hK₁
      (hK₁b x _ hx (fun i n hn z ↦ (hxb i n hn z).trans (le_max_left _ _))
        (contDiff_fderivWeightCoeff hρ c) fun i j n hn z ↦ (hM i j n hn z).trans (le_max_right _ _))
      f hf (hK₀ x D hx hbound hsol hframe hD hD₀ f)⟩

/-- **The weighted Sobolev estimate for the complementary projection, uniformly over a window of
divisors.** For every degree `m`, radius `R₀`, bound `B`, rate `|c| < 1/2` and order `k` there is a
constant `K` such that, under the hypotheses of
`exists_forall_norm_exp_mul_smul_starProjection_le_mul_eLpNorm_of_forall_mem_norm_le`, the
component `f - Π f` orthogonal to the weak kernel satisfies

`‖exp(c ρ) (f - Π f)‖_(H^(k+1)) ≤ K ‖exp(c ρ) f‖_(H^(k+1))`,

the Sobolev norms being those of the coordinates. The constant depends only on `m`, `R₀`, `B`, `c`
and `k`. For a single vortex this is `exists_norm_exp_mul_smul_sub_starProjection_le_mul_norm`. -/
theorem exists_forall_norm_exp_mul_smul_sub_starProjection_le_mul_norm_of_forall_mem_norm_le
    (m : ℕ) (R₀ B : ℝ) {c : ℝ} (hc : |c| < 1 / 2) (k : ℕ) :
    ∃ K ≥ 0, ∀ (x : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ), ContDiff ℝ ∞ x →
      (∀ i n, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C) →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (fun z ↦ D.count z) → (∀ b ∈ D, ‖b‖ ≤ R₀) →
      (∀ i, ∀ n ≤ k, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ B) →
      ∀ f : Lp (EuclideanSpace ℝ (Fin 4)) 2 (volume : Measure ℂ),
      ∀ v : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
      (∀ a, ⇑(inclusionLp (by positivity) (v a)) =ᵐ[volume]
        fun z ↦ ((Real.exp (c * √(1 + ‖z‖ ^ 2)) • f z) a : ℂ)) →
      ∃ u : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
        (∀ a, ⇑(inclusionLp (by positivity) (u a)) =ᵐ[volume] fun z ↦
          ((Real.exp (c * √(1 + ‖z‖ ^ 2)) •
            (f - (weakGaugeFixedKernel x).starProjection f) z) a : ℂ)) ∧
        ‖u‖ ≤ K * ‖v‖ := by
  obtain ⟨K, hK, hKproj⟩ :=
    exists_forall_norm_exp_mul_smul_starProjection_le_mul_eLpNorm_of_forall_mem_norm_le m R₀ B hc
      k
  exact ⟨1 + 4 * K, by positivity, fun x D hx hbound hsol hframe hD hD₀ hxb ↦
    exists_norm_exp_mul_smul_sub_starProjection_le (by positivity) hK
      (hKproj x D hx hbound hsol hframe hD hD₀ hxb)⟩

/-! ### Uniformity over the moduli space -/

/-- **Exponential decay of the weak kernel away from the zeros, uniformly over the moduli
space.** For every degree `m` and rate `c < 1/2` there is a constant `K` with the following
property, where `d_D(z)` is the distance from `z` to the zeros. Let `x` be a smooth plane vortex
with the degree-`m` end framing and zero divisor `D` whose coordinates have bounded derivatives of
every order. Then every element `u` of the weak `L²` kernel of `L_x` satisfies

`‖exp(c d_D) u‖₂ ≤ K ‖u‖₂`.

The constant depends only on `m` and `c`, not on the vortex or on the position of its zeros; the
derivative bounds only serve to identify the weak kernel with the smooth one. -/
theorem exists_forall_eLpNorm_exp_mul_infDist_smul_le_of_mem_weakGaugeFixedKernel (m : ℕ) {c : ℝ}
    (hc : c < 1 / 2) :
    ∃ K : ℝ≥0, ∀ (x : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ), ContDiff ℝ ∞ x →
      (∀ i n, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C) →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (fun z ↦ D.count z) →
      ∀ u ∈ weakGaugeFixedKernel x,
        eLpNorm (fun z ↦ Real.exp (c * infDist z (D.toFinset : Set ℂ)) • u z) 2 volume ≤
          K * eLpNorm u 2 volume := by
  obtain ⟨K, hK⟩ := exists_forall_eLpNorm_exp_mul_infDist_smul_le_of_mem_gaugeFixedKernel m hc
  refine ⟨K, fun x D hx hbound hsol hframe hD u hu ↦ ?_⟩
  obtain ⟨y, hy, hn, hw⟩ := exists_mem_gaugeFixedKernel_eLpNorm_eq hx hbound hu
  exact (hw _).trans_le ((hK x D hx hsol hframe hD y hy).trans_eq (by rw [hn]))

/-- **The weighted estimate for the kernel projection, uniformly over the moduli space.** For
every degree `m` and rate `|c| < 1/2` there is a constant `K` with the following property, where
`d_D(z)` is the distance from `z` to the zeros. Let `x` be a smooth plane vortex with the
degree-`m` end framing and zero divisor `D` whose coordinates have bounded derivatives of every
order, and let `Π` be the `L²`-orthogonal projection onto the weak kernel of `L_x`. Then every
field `f` satisfies

`‖exp(c d_D) Π f‖₂ ≤ K ‖exp(c d_D) f‖₂`,

where either side may be infinite.

The constant depends only on `m` and `c`: unlike
`exists_forall_eLpNorm_exp_mul_smul_starProjection_le_of_forall_mem_norm_le`, whose weight is
centred at the origin, this holds over the whole noncompact moduli space, including clusters of
zeros that collide, separate or move off to infinity. -/
theorem exists_forall_eLpNorm_exp_mul_infDist_smul_starProjection_le (m : ℕ) {c : ℝ}
    (hc : |c| < 1 / 2) :
    ∃ K : ℝ≥0, ∀ (x : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ), ContDiff ℝ ∞ x →
      (∀ i n, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C) →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (fun z ↦ D.count z) →
      ∀ f : Lp (EuclideanSpace ℝ (Fin 4)) 2 (volume : Measure ℂ),
        eLpNorm (fun z ↦ Real.exp (c * infDist z (D.toFinset : Set ℂ)) •
          (weakGaugeFixedKernel x).starProjection f z) 2 volume ≤
            K * eLpNorm (fun z ↦ Real.exp (c * infDist z (D.toFinset : Set ℂ)) • f z) 2 volume := by
  obtain ⟨K, hK⟩ := exists_forall_eLpNorm_exp_mul_infDist_smul_le_of_mem_weakGaugeFixedKernel m hc
  exact ⟨K, fun x D hx hbound hsol hframe hD ↦
    (weakGaugeFixedKernel x).eLpNorm_exp_mul_smul_starProjection_le
      (continuous_infDist_pt _).aestronglyMeasurable (ae_of_all _ fun _ ↦ infDist_nonneg)
      (hK x D hx hbound hsol hframe hD)⟩

/-- **The weighted estimate for the complementary projection, uniformly over the moduli space.**
For every degree `m` and rate `|c| < 1/2` there is a constant `K` such that, under the hypotheses
of `exists_forall_eLpNorm_exp_mul_infDist_smul_starProjection_le`, the component `f - Π f`
orthogonal to the weak kernel satisfies

`‖exp(c d_D) (f - Π f)‖₂ ≤ K ‖exp(c d_D) f‖₂`,

where either side may be infinite. The constant depends only on `m` and `c`. -/
theorem exists_forall_eLpNorm_exp_mul_infDist_smul_sub_starProjection_le (m : ℕ) {c : ℝ}
    (hc : |c| < 1 / 2) :
    ∃ K : ℝ≥0, ∀ (x : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ), ContDiff ℝ ∞ x →
      (∀ i n, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C) →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (fun z ↦ D.count z) →
      ∀ f : Lp (EuclideanSpace ℝ (Fin 4)) 2 (volume : Measure ℂ),
        eLpNorm (fun z ↦ Real.exp (c * infDist z (D.toFinset : Set ℂ)) •
          (f - (weakGaugeFixedKernel x).starProjection f) z) 2 volume ≤
            K * eLpNorm (fun z ↦ Real.exp (c * infDist z (D.toFinset : Set ℂ)) • f z) 2 volume := by
  obtain ⟨K, hK⟩ := exists_forall_eLpNorm_exp_mul_infDist_smul_le_of_mem_weakGaugeFixedKernel m hc
  refine ⟨1 + K, fun x D hx hbound hsol hframe hD f ↦ ?_⟩
  rw [ENNReal.coe_add, ENNReal.coe_one]
  exact (weakGaugeFixedKernel x).eLpNorm_exp_mul_smul_sub_starProjection_le
    (continuous_infDist_pt _).aestronglyMeasurable (ae_of_all _ fun _ ↦ infDist_nonneg)
    (hK x D hx hbound hsol hframe hD) f

/-- **The weighted Sobolev estimate for the kernel projection with weights centred on the zeros,
uniformly over the moduli space.** For every degree `m`, bound `B`, rate `|c| < 1/2` and order `k`
there is a constant `K` with the following property. Let `x` be a smooth plane vortex with the
degree-`m` end framing and zero divisor `D`, whose coordinates have bounded derivatives of every
order and derivatives bounded by `B` through order `k`, let `Φ_D = softMinDist 1 D.toFinset`, a
smooth function within `1 + log m` of the distance to the zeros, and let `Π` be the
`L²`-orthogonal projection onto the weak kernel of `L_x`. For every field `f` with `exp(c Φ_D) f`
square integrable, the coordinates of `exp(c Φ_D) Π f` are given by some
`u : Fin 4 → H^(k+1)(ℂ)` with `‖u‖ ≤ K ‖exp(c Φ_D) f‖₂`. That is,

`‖exp(c Φ_D) Π f‖_(H^(k+1)) ≤ K ‖exp(c Φ_D) f‖₂`,

with `K` depending only on `m`, `B`, `c` and `k`, not on the position of the zeros. Unlike
`exists_forall_norm_exp_mul_smul_starProjection_le_mul_eLpNorm_of_forall_mem_norm_le`, whose
weight is centred at the origin, this holds over the whole noncompact moduli space, for clusters
of zeros that collide, separate or move off to infinity. -/
theorem exists_forall_norm_exp_mul_softMinDist_smul_starProjection_le_mul_eLpNorm (m : ℕ) (B : ℝ)
    {c : ℝ} (hc : |c| < 1 / 2) (k : ℕ) :
    ∃ K ≥ 0, ∀ (x : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ), ContDiff ℝ ∞ x →
      (∀ i n, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C) →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (fun z ↦ D.count z) →
      (∀ i, ∀ n ≤ k, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ B) →
      ∀ f : Lp (EuclideanSpace ℝ (Fin 4)) 2 (volume : Measure ℂ),
      MemLp (fun z ↦ Real.exp (c * softMinDist 1 D.toFinset z) • f z) 2 volume →
      ∃ u : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
        (∀ a, ⇑(inclusionLp (by positivity) (u a)) =ᵐ[volume] fun z ↦
          ((Real.exp (c * softMinDist 1 D.toFinset z) •
            (weakGaugeFixedKernel x).starProjection f z) a : ℂ)) ∧
        ‖u‖ ≤ K *
          (eLpNorm (fun z ↦ Real.exp (c * softMinDist 1 D.toFinset z) • f z) 2 volume).toReal := by
  -- The weighted `L²` estimate with the distance to the zeros, moved to the comparable smooth
  -- weight `exp(c Φ_D)`, and the uniform elliptic estimate for `Y = exp(c Φ_D) Π f`, a weak
  -- solution of `L_x Y = A Y` for the commutator `A` of `L_x` with the weight, whose coefficients
  -- have derivatives bounded independently of the zeros.
  obtain ⟨K₀, hK₀⟩ := exists_forall_eLpNorm_exp_mul_infDist_smul_starProjection_le m hc
  obtain ⟨M, hM0, hM⟩ :=
    exists_forall_norm_iteratedFDeriv_fderivWeightCoeff_softMinDist_le one_pos c k
  obtain ⟨K₁, hK₁, hK₁b⟩ :=
    exists_forall_norm_le_mul_add_of_integral_inner_gaugeFixedAdjoint_eq_add k (max B M)
  set E : ℝ≥0 := Real.toNNReal (Real.exp (|c| * (√1 + Real.log m)))
  refine ⟨K₁ * (E ^ 2 * K₀ : ℝ≥0), by positivity,
    fun x D hx hbound hsol hframe hD hxb f hf ↦ ?_⟩
  have hΦ : ContDiff ℝ ∞ (softMinDist 1 D.toFinset) := contDiff_softMinDist one_pos _
  exact exists_norm_exp_mul_smul_starProjection_le_of_eLpNorm_le k hx
    (fun i n hn ↦ ⟨B, hxb i n hn⟩) hΦ (fun i j ↦ ⟨M, hM0, fun n hn z ↦ hM _ i j n hn z⟩) hK₁
    (hK₁b x _ hx (fun i n hn z ↦ (hxb i n hn z).trans (le_max_left _ _))
      (contDiff_fderivWeightCoeff hΦ c) fun i j n hn z ↦ (hM _ i j n hn z).trans (le_max_right _ _))
    f hf (eLpNorm_exp_mul_softMinDist_smul_le zero_le_one
      (hD.card_toFinset_le_of_tendsto_mul_inv_pow hframe) (Lp.aestronglyMeasurable f)
      (Lp.aestronglyMeasurable _) (hK₀ x D hx hbound hsol hframe hD f))

/-- **The weighted Sobolev estimate for the complementary projection with weights centred on the
zeros, uniformly over the moduli space.** For every degree `m`, bound `B`, rate `|c| < 1/2` and
order `k` there is a constant `K` such that, under the hypotheses of
`exists_forall_norm_exp_mul_softMinDist_smul_starProjection_le_mul_eLpNorm`, with
`Φ_D = softMinDist 1 D.toFinset`, the component `f - Π f` orthogonal to the weak kernel satisfies

`‖exp(c Φ_D) (f - Π f)‖_(H^(k+1)) ≤ K ‖exp(c Φ_D) f‖_(H^(k+1))`,

the Sobolev norms being those of the coordinates. The constant depends only on `m`, `B`, `c` and
`k`, not on the position of the zeros. Over a window of divisors with the weight centred at the
origin this is
`exists_forall_norm_exp_mul_smul_sub_starProjection_le_mul_norm_of_forall_mem_norm_le`. -/
theorem exists_forall_norm_exp_mul_softMinDist_smul_sub_starProjection_le_mul_norm (m : ℕ)
    (B : ℝ) {c : ℝ} (hc : |c| < 1 / 2) (k : ℕ) :
    ∃ K ≥ 0, ∀ (x : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ), ContDiff ℝ ∞ x →
      (∀ i n, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C) →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (fun z ↦ D.count z) →
      (∀ i, ∀ n ≤ k, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ B) →
      ∀ f : Lp (EuclideanSpace ℝ (Fin 4)) 2 (volume : Measure ℂ),
      ∀ v : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
      (∀ a, ⇑(inclusionLp (by positivity) (v a)) =ᵐ[volume]
        fun z ↦ ((Real.exp (c * softMinDist 1 D.toFinset z) • f z) a : ℂ)) →
      ∃ u : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
        (∀ a, ⇑(inclusionLp (by positivity) (u a)) =ᵐ[volume] fun z ↦
          ((Real.exp (c * softMinDist 1 D.toFinset z) •
            (f - (weakGaugeFixedKernel x).starProjection f) z) a : ℂ)) ∧
        ‖u‖ ≤ K * ‖v‖ := by
  obtain ⟨K, hK, hKproj⟩ :=
    exists_forall_norm_exp_mul_softMinDist_smul_starProjection_le_mul_eLpNorm m B hc k
  exact ⟨1 + 4 * K, by positivity, fun x D hx hbound hsol hframe hD hxb ↦
    exists_norm_exp_mul_smul_sub_starProjection_le (by positivity) hK
      (hKproj x D hx hbound hsol hframe hD hxb)⟩

end TauCeti.Vortex
