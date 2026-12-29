/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Composition.Expansion
public import TauCeti.Analysis.Pseudodifferential.Composition.Uniform.Sharp
public import TauCeti.Analysis.Pseudodifferential.SchwartzMapping
import TauCeti.Analysis.Calculus.BumpFunction.LatticePartition
import TauCeti.Analysis.Calculus.CoordinateDeriv.Locality
import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import TauCeti.Analysis.Pseudodifferential.Composition.Quantization
import TauCeti.Analysis.Pseudodifferential.LatticeDecomposition
import TauCeti.Analysis.Distribution.SchwartzSpace.Cutoff
import TauCeti.Analysis.Pseudodifferential.OutputSupport.Basic
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Bounds

/-!
# Composition of symbols with uniform estimates

Let `p` and `a` be symbols of orders `m'` and `m` on `ℝⁿ` whose estimates
`‖∂_x^α ∂_ξ^β a(x, ξ)‖ ≤ C_{α,β} ⟨ξ⟩^(m - |β|)` hold uniformly in the position
(`TauCeti.Symbol.IsUniform`). Their quantizations act on Schwartz space
(`TauCeti.Symbol.quantizeUniformCLM`), and this file shows that `Op(p) ∘ Op(a)` is again the
quantization of a symbol of order `m' + m` with estimates uniform in the position
(`TauCeti.Symbol.IsUniform.exists_quantizeUniformCLM_comp`, realized explicitly by
`TauCeti.Symbol.uniformSharp` in `TauCeti.Analysis.Pseudodifferential.Composition.Uniform.Sharp`).
The composition symbol `p # a` of `TauCeti.Symbol.sharp` is only defined when `a` has compact
spatial support, since it is built from the Fourier transforms of the position slices of `a`; a
uniform symbol such as `a = 1` has no such Fourier transforms. With this theorem the uniform symbols
form an algebra under composition; for instance `J^t ∘ Op(a)` is the quantization of a uniform
symbol for every Bessel multiplier `J^t`, which gives the Sobolev mapping of uniform symbols at
every order (`TauCeti.Symbol.hasSobolevExtension_quantizeUniformCLM`).

## The construction

Cut `a` into the pieces `aⱼ(x, ξ) = χ(x - j) a(x, ξ)`, `j ∈ ℤⁿ`, by the integer translates of
the bump `χ = TauCeti.latticeBump n`, a smooth partition of unity. The pieces have compact
spatial support in balls of radius `√n` about the lattice points, with symbol estimates
independent of `j`, so `p # aⱼ` is defined. Its estimates are uniform in `j`, because the Fourier
transforms of the slices of `aⱼ` are bounded by the `L¹` norms of the slices and their
derivatives, which do not depend on where the piece sits. Away from `j`, `p # aⱼ` decays faster
than every power of the distance: the commutator identity

`(x - z)ⱼ (p # b) = p # ((y - z)ⱼ b) + i (∂_{ξⱼ} p) # b`,

which comes from the commutator of `Op(p)` with a coordinate function
(`TauCeti.Symbol.coordSub_smul_coefficient_sharp`), trades a factor `(x - j)ₖ`
for a frequency derivative of `p` or a factor bounded on the support of `aⱼ`. So every mixed
derivative of `p # aⱼ` is bounded by `C ⟨x - j⟩^(-2n) ⟨ξ⟩^(m' + m - |β|)`, and these bounds are
summable over the lattice uniformly in `x`. The series `c = ∑ⱼ p # aⱼ` therefore converges, with
all its derivatives, to a symbol of order `m' + m` with uniform estimates; the derivatives of the
sum are the sums of the derivatives because the bounds are summable near each point
(`TauCeti.Symbol.exists_isUniform_hasSum_coefficient`). The pieces `aⱼ`, the uniform decay of the
Fourier transforms of their slices and the summation of the series are the lattice decomposition
of `TauCeti.Analysis.Pseudodifferential.LatticeDecomposition`.

Finally `Op(c) = Op(p) ∘ Op(a)`. On a Schwartz function `u`, `Op(p # aⱼ) u = Op(p) (χ(· - j) w)`
with `w = Op(a) u`, and the series `∑ⱼ χ(· - j) w` converges to `w` in Schwartz space
(`SchwartzMap.hasSum_smulLeftCLM_latticeBump_sub`), on which `Op(p)` is continuous. On the other
side `∑ⱼ Op(p # aⱼ) u (x) = Op(c) u (x)` by dominated convergence in the frequency.

## Main results

* `TauCeti.Symbol.IsUniform.exists_quantizeUniformCLM_comp`: **composition of uniform symbols**.
  The composition of the quantizations of two uniform symbols of orders `m'` and `m` is the
  quantization of a uniform symbol of order `m' + m`. The symbol is unique
  (`TauCeti.Symbol.quantizeSchwartzValue_injective`); when `a` has compact spatial support it is
  `p # a` (`TauCeti.Symbol.coefficient_eq_sharp_of_forall_quantizeSchwartzValue_eq`).
* `TauCeti.Symbol.IsUniform.isUniformAsymptoticSum_sharpTerm_of_comp_eq` and
  `TauCeti.Symbol.IsUniform.isUniformAsymptoticSum_uniformSharp`: **the asymptotic expansion of
  the composition**. The symbol `c = p.uniformSharp a ha` of `Op(p) ∘ Op(a)` satisfies
  `c ∼ ∑ₖ sharpTerm p a k` with remainders `c - ∑_{k < N} sharpTerm p a k` of order `m' + m - N`
  whose estimates are uniform in the position.
* `TauCeti.Symbol.exists_forall_norm_mixedDeriv_sub_sum_sharpTerm_le`: the constants of these
  remainder estimates are common to a family of pairs `pᵢ`, `aᵢ` whose own estimates have common
  constants.
* `TauCeti.Symbol.uniformSharp_eq_sum_sharpTerm_of_mixedDeriv_nil_eq_zero`: the expansion is exact
  after `N` terms when the frequency derivatives of `p` of order `N` vanish.
* `TauCeti.Symbol.uniformSharpRemainder` and
  `TauCeti.Symbol.uniformSharp_eq_sum_sharpTerm_add_uniformSharpRemainder`: the remainder
  `R_N(p, a)`, a uniform symbol of order `m' + m - N`, and the expansion
  `p # a = ∑_{k < N} sharpTerm p a k + R_N(p, a)`. It is bilinear, agrees with
  `TauCeti.Symbol.sharpRemainder` when `a` has compact spatial support, satisfies the Leibniz rules,
  preserves common constants (`TauCeti.Symbol.IsUniformFamily.uniformSharpRemainder`) and vanishes
  when the frequency derivatives of `p` of order `N` vanish
  (`TauCeti.Symbol.uniformSharpRemainder_eq_zero_of_mixedDeriv_nil_eq_zero`). The
  bounds of the remainders by finitely many constants of `p` and `a` are deduced in
  `TauCeti.Analysis.Pseudodifferential.Composition.Uniform.Continuity`.

## The expansion

The remainder of `c` after `N` terms is the series `∑ⱼ rⱼ` of the remainders
`rⱼ = p # aⱼ - ∑_{k < N} sharpTerm p aⱼ k` of the pieces, because near each position only finitely
many pieces are nonzero and they sum to `a`. The remainder estimates of the composition expansion
hold uniformly over the pieces
(`TauCeti.Symbol.exists_norm_mixedDeriv_sharpRemainder_le`), since its proof only
uses bounds on the Fourier transforms of the slices of `aⱼ`. Away from `j` the terms
`sharpTerm p aⱼ k` vanish, so `rⱼ = p # aⱼ` there for every `N`: it is bounded both by
`C ‖x - j‖ ^ (-4n) ⟨ξ⟩ ^ (m' + m)` and by `C ⟨ξ⟩ ^ (m' + m - 2N)`, and the geometric mean of these
bounds gives `C ‖x - j‖ ^ (-2n) ⟨ξ⟩ ^ (m' + m - N)`. The same holds for all derivatives, so the
series `∑ⱼ rⱼ` converges to a uniform symbol of order `m' + m - N`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1,
  Theorem 18.1.8 (composition in the symbol classes with estimates uniform on `ℝⁿ`).
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I,
  (2.5)–(2.7).
-/

public section

noncomputable section

open MeasureTheory Real FourierTransform Metric
open scoped ContDiff RealInnerProductSpace SchwartzMap

namespace TauCeti

namespace Symbol

variable {n : ℕ} {m m' : ℝ} {V W U : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup U] [NormedSpace ℂ U]

/-! ### The composition with a member of a ball family -/

section Sharp

variable {ι : Type*} {z : ι → CoordinateSpace n} {r : ℝ}

/-- **The shifted composition integrals are bounded uniformly in the family.** If `p` is a uniform
family of order `m'` and `c` is a ball family of order `m`, then
`‖∫ sharpIntegrand pᵢ cᵢ s (x, ξ) η dη‖ ≤ C ⟨ξ⟩ ^ (m' + m)` with `C` independent of `i`, of `x` and
of the frequency scaling `|s| ≤ R`. -/
private theorem IsBallFamily.exists_norm_integral_sharpIntegrand_le {p : ι → Symbol n W U m'}
    (hp : IsUniformFamily p) {c : ι → Symbol n V W m} (hc : IsBallFamily z r c) (R : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ i, ∀ s : ℝ, |s| ≤ R → ∀ x ξ,
      ‖∫ η, sharpIntegrand (p i) (c i) s (x, ξ) η‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((m' + m) / 2) := by
  obtain ⟨Cp, hCp0, hCp⟩ := hp.exists_bound_coefficient
  obtain ⟨D, hD⟩ := hc.exists_norm_fourier_le_rpow ((n : ℝ) + 1 + |m'|)
  set I := ∫ η : CoordinateSpace n, (1 + ‖η‖ ^ 2) ^ (-((n : ℝ) + 1) / 2)
  have : 0 ≤ I := integral_nonneg fun η ↦ by positivity
  refine ⟨Cp * 2 ^ (|m'| / 2) * (1 + R ^ 2) ^ (|m'| / 2) * max D 0 * I, by positivity,
    fun i s hs x ξ ↦ ?_⟩
  exact norm_integral_sharpIntegrand_le_of_le hs (hCp i x)
    fun η ↦ (hD i η ξ).trans (by gcongr; exact le_max_left _ _)

/-- **The composition symbol is bounded uniformly in the family.** If `p` is a uniform family of
order `m'` and `c` is a ball family of order `m`, then
`‖(pᵢ # cᵢ)(x, ξ)‖ ≤ C ⟨ξ⟩ ^ (m' + m)` with `C` independent of `i` and `x`. -/
private theorem IsBallFamily.exists_norm_sharp_le {p : ι → Symbol n W U m'}
    (hp : IsUniformFamily p)
    {c : ι → Symbol n V W m} (hc : IsBallFamily z r c) :
    ∃ C, ∀ i x ξ, ‖((p i).sharp (c i) (hc.hasCompactSpatialSupport i)).coefficient (x, ξ)‖ ≤
      C * (1 + ‖ξ‖ ^ 2) ^ ((m' + m) / 2) := by
  obtain ⟨C, -, hC⟩ := hc.exists_norm_integral_sharpIntegrand_le hp (2 * π)
  refine ⟨C, fun i x ξ ↦ ?_⟩
  simpa only [coefficient_sharp, sharpIntegrand_apply] using
    hC i (2 * π) (abs_of_pos Real.two_pi_pos).le x ξ

variable [CompleteSpace V] [CompleteSpace W] [CompleteSpace U]

/-- Applying the commutator with a coordinate function twice:
`(x - z)ⱼ² (p # b) = p # ((y - z)ⱼ² b) + 2i (∂_{ξⱼ} p) # ((y - z)ⱼ b) - (∂_{ξⱼ}² p) # b`, which
bounds `(x - z)ⱼ² ‖(p # b)(x, ξ)‖` by the norms of the three terms. -/
private theorem sq_coordSub_mul_norm_coefficient_sharp_le (p : Symbol n W U m')
    {b : Symbol n V W m} (hb : b.HasCompactSpatialSupport) (z : CoordinateSpace n) (j : Fin n)
    (x ξ : CoordinateSpace n) :
    ((x - z) j) ^ 2 * ‖(p.sharp b hb).coefficient (x, ξ)‖ ≤
      ‖(p.sharp ((coordSubSymbol z j).comp ((coordSubSymbol z j).comp b))
          ((hb.comp_left _).comp_left _)).coefficient (x, ξ)‖ +
        2 * ‖((frequencyDeriv j p).sharp ((coordSubSymbol z j).comp b)
          (hb.comp_left _)).coefficient (x, ξ)‖ +
        ‖((frequencyDeriv j (frequencyDeriv j p)).sharp b hb).coefficient (x, ξ)‖ := by
  set a : ℂ := ((x - z) j : ℂ)
  have e₁ := coordSub_smul_coefficient_sharp p hb z j x ξ
  have e₂ := coordSub_smul_coefficient_sharp p (hb.comp_left (coordSubSymbol z j)) z j x ξ
  have e₃ := coordSub_smul_coefficient_sharp (frequencyDeriv j p) hb z j x ξ
  have hsq : a • a • (p.sharp b hb).coefficient (x, ξ) =
      (p.sharp ((coordSubSymbol z j).comp ((coordSubSymbol z j).comp b))
        ((hb.comp_left _).comp_left _)).coefficient (x, ξ) +
      (2 * Complex.I) • ((frequencyDeriv j p).sharp ((coordSubSymbol z j).comp b)
        (hb.comp_left _)).coefficient (x, ξ) -
      ((frequencyDeriv j (frequencyDeriv j p)).sharp b hb).coefficient (x, ξ) := by
    rw [e₁, smul_add, e₂, smul_comm a Complex.I, e₃, smul_add, smul_smul Complex.I Complex.I,
      Complex.I_mul_I, two_mul, add_smul, neg_one_smul]
    abel
  have hnorm : ‖a • a • (p.sharp b hb).coefficient (x, ξ)‖ =
      ((x - z) j) ^ 2 * ‖(p.sharp b hb).coefficient (x, ξ)‖ := by
    rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc, ← sq, sq_abs]
  have h2I : ‖(2 * Complex.I)‖ = 2 := by simp
  rw [← hnorm, hsq]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans_eq ?_) le_rfl)
  rw [norm_smul, h2I]

/-- **Decay away from the centres.** If `p` is a uniform family of order `m'` and `c` is a ball
family of order `m`, then `(pᵢ # cᵢ)(x, ξ)` decays in the distance from `x` to
the centre `zᵢ` faster than every power, uniformly in `i`:
`‖x - zᵢ‖ ^ (2N) ‖(pᵢ # cᵢ)(x, ξ)‖ ≤ C ⟨ξ⟩ ^ (m' + m)`. -/
private theorem IsBallFamily.exists_norm_sub_pow_mul_norm_sharp_le (N : ℕ) :
    ∀ {m' : ℝ} {p : ι → Symbol n W U m'}, IsUniformFamily p →
      ∀ {m : ℝ} {c : ι → Symbol n V W m} (hc : IsBallFamily z r c), ∃ C, 0 ≤ C ∧ ∀ i x ξ,
        ‖x - z i‖ ^ (2 * N) *
        ‖((p i).sharp (c i) (hc.hasCompactSpatialSupport i)).coefficient (x, ξ)‖ ≤
          C * (1 + ‖ξ‖ ^ 2) ^ ((m' + m) / 2) := by
  induction N with
  | zero =>
    intro m' p hp m c hc
    obtain ⟨C, hC⟩ := hc.exists_norm_sharp_le hp
    refine ⟨max C 0, le_max_right _ _, fun i x ξ ↦ ?_⟩
    rw [mul_zero, pow_zero, one_mul]
    exact (hC i x ξ).trans (by gcongr; exact le_max_left _ _)
  | succ N ih =>
    intro m' p hp m c hc
    have hc' (j : Fin n) := hc.comp_coordSubSymbol j
    have hp' (j : Fin n) := hp.frequencyDeriv j
    choose A hA0 hA using fun j ↦ ih hp ((hc' j).comp_coordSubSymbol j)
    choose B hB0 hB using fun j ↦ ih (hp' j) (hc' j)
    choose C hC0 hC using fun j ↦ ih ((hp' j).frequencyDeriv j) hc
    refine ⟨∑ j, (A j + 2 * B j + C j), Finset.sum_nonneg fun j _ ↦ by
      linarith [hA0 j, hB0 j, hC0 j], fun i x ξ ↦ ?_⟩
    set w := (1 + ‖ξ‖ ^ 2) ^ ((m' + m) / 2)
    have hci := hc.hasCompactSpatialSupport i
    have hj (j : Fin n) : ‖x - z i‖ ^ (2 * N) * (((x - z i) j) ^ 2 *
        ‖((p i).sharp (c i) hci).coefficient (x, ξ)‖) ≤ (A j + 2 * B j + C j) * w := by
      have hA' := hA j i x ξ
      have ewA : (m' + (0 + (0 + m))) / 2 = (m' + m) / 2 := by ring
      rw [ewA] at hA'
      have hwB : (1 + ‖ξ‖ ^ 2) ^ ((m' - 1 + (0 + m)) / 2) ≤ w :=
        rpow_weight_le_rpow_weight ξ (by linarith)
      have hwC : (1 + ‖ξ‖ ^ 2) ^ ((m' - 1 - 1 + m) / 2) ≤ w :=
        rpow_weight_le_rpow_weight ξ (by linarith)
      refine (mul_le_mul_of_nonneg_left (sq_coordSub_mul_norm_coefficient_sharp_le (p i) hci (z i) j
        x ξ) (by positivity)).trans ?_
      rw [mul_add, mul_add, mul_left_comm _ 2]
      exact (add_le_add (add_le_add hA' (mul_le_mul_of_nonneg_left
        ((hB j i x ξ).trans (mul_le_mul_of_nonneg_left hwB (hB0 j))) zero_le_two))
        ((hC j i x ξ).trans (mul_le_mul_of_nonneg_left hwC (hC0 j)))).trans_eq (by ring)
    calc ‖x - z i‖ ^ (2 * (N + 1)) * ‖((p i).sharp (c i) hci).coefficient (x, ξ)‖
        = ‖x - z i‖ ^ ENNReal.toReal 2 *
            (‖x - z i‖ ^ (2 * N) * ‖((p i).sharp (c i) hci).coefficient (x, ξ)‖) := by
          rw [ENNReal.toReal_ofNat, Real.rpow_two]
          ring
      _ ≤ ∑ j, (A j + 2 * B j + C j) * w :=
          PiLp.norm_rpow_mul_le_sum (x - z i) (by simp) fun j ↦ by
            rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
            exact (mul_left_comm _ _ _).trans_le (hj j)
      _ = _ := by rw [Finset.sum_mul]

/-- **Decay of the derivatives away from the centres.** Every mixed derivative
`∂ₓ^α ∂_ξ^β (pᵢ # cᵢ)` satisfies `‖x - zᵢ‖ ^ (2N) ‖∂ₓ^α ∂_ξ^β (pᵢ # cᵢ)(x, ξ)‖ ≤
C ⟨ξ⟩ ^ (m' + m - |β|)`, uniformly in `i`. -/
private theorem IsBallFamily.exists_norm_sub_pow_mul_norm_mixedDeriv_sharp_le (N : ℕ)
    (α β : List (Fin n)) :
    ∀ {m' : ℝ} {p : ι → Symbol n W U m'}, IsUniformFamily p →
      ∀ {m : ℝ} {c : ι → Symbol n V W m} (hc : IsBallFamily z r c), ∃ C, 0 ≤ C ∧ ∀ i x ξ,
        ‖x - z i‖ ^ (2 * N) *
        ‖mixedDeriv α β ((p i).sharp (c i) (hc.hasCompactSpatialSupport i)).coefficient x ξ‖ ≤
          C * (1 + ‖ξ‖ ^ 2) ^ ((m' + m - β.length) / 2) := by
  obtain ⟨D, hD⟩ : ∃ D, α.length + β.length = D := ⟨_, rfl⟩
  induction D generalizing α β with
  | zero =>
    obtain ⟨rfl, rfl⟩ : α = [] ∧ β = [] := by simpa [List.length_eq_zero_iff] using hD
    intro m' p hp m c hc
    simpa using IsBallFamily.exists_norm_sub_pow_mul_norm_sharp_le N hp hc
  | succ D ih =>
    intro m' p hp m c hc
    rcases List.eq_nil_or_concat' β with rfl | ⟨β', j, rfl⟩
    · rcases List.eq_nil_or_concat' α with rfl | ⟨α', j, rfl⟩
      · simp at hD
      · obtain ⟨C₁, hC₁0, hC₁⟩ := ih α' [] (by simpa using hD) (hp.spatialDeriv j) hc
        obtain ⟨C₂, hC₂0, hC₂⟩ := ih α' [] (by simpa using hD) hp (hc.map_spatialDeriv j)
        refine ⟨C₁ + C₂, add_nonneg hC₁0 hC₂0, fun i x ξ ↦ ?_⟩
        rw [← mixedDeriv_spatialDeriv, spatialDeriv_sharp, coefficient_add,
          mixedDeriv_add (Symbol.contDiff_coefficient _) (Symbol.contDiff_coefficient _)]
        refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans ?_
        rw [mul_add, add_mul]
        exact add_le_add (hC₁ i x ξ) (hC₂ i x ξ)
    · have hlen : α.length + β'.length = D := by
        simp only [List.length_append, List.length_singleton] at hD
        omega
      obtain ⟨C₁, hC₁0, hC₁⟩ := ih α β' hlen (hp.frequencyDeriv j) hc
      obtain ⟨C₂, hC₂0, hC₂⟩ := ih α β' hlen hp (hc.map_frequencyDeriv j)
      refine ⟨C₁ + C₂, add_nonneg hC₁0 hC₂0, fun i x ξ ↦ ?_⟩
      have hci := hc.hasCompactSpatialSupport i
      have hfun : (frequencyDeriv j ((p i).sharp (c i) hci)).coefficient =
          ((frequencyDeriv j (p i)).sharp (c i) hci).coefficient +
            ((p i).sharp (frequencyDeriv j (c i)) (hci.frequencyDeriv j)).coefficient :=
        funext fun q ↦ coefficient_frequencyDeriv_sharp hci j q.1 q.2
      have e₁ : (m' - 1 + m - β'.length) / 2 = (m' + m - (β' ++ [j]).length) / 2 := by
        simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
        ring
      have e₂ : (m' + (m - 1) - β'.length) / 2 = (m' + m - (β' ++ [j]).length) / 2 := by
        simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
        ring
      have h₁ := hC₁ i x ξ
      have h₂ := hC₂ i x ξ
      rw [e₁] at h₁
      rw [e₂] at h₂
      rw [← mixedDeriv_frequencyDeriv, hfun,
        mixedDeriv_add (Symbol.contDiff_coefficient _) (Symbol.contDiff_coefficient _)]
      refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans ?_
      rw [mul_add, add_mul]
      exact add_le_add h₁ h₂

/-- The derivative estimates of `pᵢ # cᵢ` with the weight `(1 + ‖x - zᵢ‖²) ^ (-n)` in the
position. -/
private theorem IsBallFamily.exists_norm_mixedDeriv_sharp_le {p : ι → Symbol n W U m'}
    (hp : IsUniformFamily p) {c : ι → Symbol n V W m} (hc : IsBallFamily z r c)
    (α β : List (Fin n)) :
    ∃ C, 0 ≤ C ∧ ∀ i x ξ,
      ‖mixedDeriv α β ((p i).sharp (c i) (hc.hasCompactSpatialSupport i)).coefficient x ξ‖ ≤
        C * ((1 + ‖x - z i‖ ^ 2) ^ n)⁻¹ * (1 + ‖ξ‖ ^ 2) ^ ((m' + m - β.length) / 2) := by
  obtain ⟨C₀, hC₀0, hC₀⟩ :=
    IsBallFamily.exists_norm_sub_pow_mul_norm_mixedDeriv_sharp_le 0 α β hp hc
  obtain ⟨C₁, hC₁0, hC₁⟩ :=
    IsBallFamily.exists_norm_sub_pow_mul_norm_mixedDeriv_sharp_le n α β hp hc
  refine ⟨2 ^ (n - 1) * (C₀ + C₁), by positivity, fun i x ξ ↦ ?_⟩
  have h₀ := hC₀ i x ξ
  rw [mul_zero, pow_zero, one_mul] at h₀
  exact (Real.le_mul_one_add_sq_pow_inv ‖x - z i‖ (norm_nonneg _) h₀ (hC₁ i x ξ)).trans_eq
    (by ring)


omit [CompleteSpace V] in
/-- Away from the closed ball of a member of a ball family, the remainders of the composition
expansion are the composition symbol itself, with all their derivatives: the terms of the expansion
only involve the member near the position, where it vanishes. -/
private theorem IsBallFamily.mixedDeriv_sharpRemainder_eq {p : ι → Symbol n W U m'}
    {c : ι → Symbol n V W m} (hc : IsBallFamily z r c) (N : ℕ) (α β : List (Fin n)) {i : ι}
    {x : CoordinateSpace n} (hx : r < dist x (z i)) (ξ : CoordinateSpace n) :
    mixedDeriv α β ((p i).sharpRemainder (c i) (hc.hasCompactSpatialSupport i) N).coefficient x ξ =
      mixedDeriv α β ((p i).sharp (c i) (hc.hasCompactSpatialSupport i)).coefficient x ξ := by
  refine mixedDeriv_congr_of_eventually ?_ α β ξ
  filter_upwards [(isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds hx]
    with y hy η
  rw [coefficient_sharpRemainder, Pi.sub_apply, Finset.sum_apply, sub_eq_self]
  exact Finset.sum_eq_zero fun k _ ↦ coefficient_sharpTerm_eq_zero_of_eventuallyEq_zero_right
    (((hc.eventually_eq_zero i hy).prod_inl_nhds η).mono fun q hq ↦ hq q.2) (p i) k

omit [CompleteSpace V] in
/-- The remainder estimates of the composition expansion hold uniformly over a ball family: every
mixed derivative of `pᵢ # cᵢ - ∑_{k < N} sharpTerm pᵢ cᵢ k` is bounded by
`C ⟨ξ⟩ ^ (m' + m - N - |β|)`, with `C` independent of `i` and the position. -/
private theorem IsBallFamily.exists_norm_mixedDeriv_sharpRemainder_le_rpow {p : ι → Symbol n W U m'}
    (hp : IsUniformFamily p) {c : ι → Symbol n V W m} (hc : IsBallFamily z r c) (N : ℕ)
    (α β : List (Fin n)) :
    ∃ C, 0 ≤ C ∧ ∀ i x ξ,
      ‖mixedDeriv α β
        ((p i).sharpRemainder (c i) (hc.hasCompactSpatialSupport i) N).coefficient x ξ‖ ≤
        C * (1 + ‖ξ‖ ^ 2) ^ ((m' + m - N - β.length) / 2) :=
  let ⟨C, hC0, hC⟩ := Symbol.exists_norm_mixedDeriv_sharpRemainder_le (K := Set.univ)
    IsUniformFamily (fun hp j ↦ hp.spatialDeriv j) (fun hp j ↦ hp.frequencyDeriv j)
    (fun c ↦ IsBallFamily z r c) (fun hc i ↦ hc.hasCompactSpatialSupport i)
    (fun hc j ↦ hc.map_spatialDeriv j) (fun hc j ↦ hc.map_frequencyDeriv j)
    (fun hp hc ↦ (hc.exists_norm_integral_sharpIntegrand_le hp (4 * π)).imp
      fun _ hC ↦ ⟨hC.1, fun i s hs x _ ξ ↦ hC.2 i s hs x ξ⟩)
    hp hc N α β
  ⟨C, hC0, fun i x ξ ↦ hC i x (Set.mem_univ x) ξ⟩

/-- **The remainders decay away from the centres.** If `p` is a uniform family of order `m'` and
`c` is a ball family of order `m`, every mixed derivative
`∂ₓ^α ∂_ξ^β` of the remainder `pᵢ # cᵢ - ∑_{k < N} sharpTerm pᵢ cᵢ k` is bounded by
`C (1 + ‖x - zᵢ‖²) ^ (-n) ⟨ξ⟩ ^ (m' + m - N - |β|)`, with `C` independent of `i`. Outside the closed
ball of radius `r` about `zᵢ` the remainder is `pᵢ # cᵢ` for every number of terms, so it is bounded
both by the remainder estimate of order `m' + m - 2N` and by the decay
`‖x - zᵢ‖ ^ (-4n) ⟨ξ⟩ ^ (m' + m - |β|)`, and their geometric mean gives the bound. -/
private theorem IsBallFamily.exists_norm_mixedDeriv_sharpRemainder_le {p : ι → Symbol n W U m'}
    (hp : IsUniformFamily p) {c : ι → Symbol n V W m} (hc : IsBallFamily z r c) (N : ℕ)
    (α β : List (Fin n)) :
    ∃ C, 0 ≤ C ∧ ∀ i x ξ,
      ‖mixedDeriv α β
        ((p i).sharpRemainder (c i) (hc.hasCompactSpatialSupport i) N).coefficient x ξ‖ ≤
        C * ((1 + ‖x - z i‖ ^ 2) ^ n)⁻¹ * (1 + ‖ξ‖ ^ 2) ^ ((m' + m - N - β.length) / 2) := by
  obtain ⟨D, -, hD⟩ :=
    IsBallFamily.exists_norm_sub_pow_mul_norm_mixedDeriv_sharp_le (2 * n) α β hp hc
  obtain ⟨B, -, hB⟩ := hc.exists_norm_mixedDeriv_sharpRemainder_le_rpow hp (2 * N) α β
  exact exists_norm_le_mul_one_add_sq_pow_inv_of_lt N β.length
    (hc.exists_norm_mixedDeriv_sharpRemainder_le_rpow hp N α β) ⟨D, fun i x ξ _ ↦ hD i x ξ⟩
    ⟨B, fun i x ξ hx ↦ by
      rw [← hc.mixedDeriv_sharpRemainder_eq (2 * N) α β hx ξ]
      exact hB i x ξ⟩
    fun _ _ ξ hx ↦ hc.mixedDeriv_sharpRemainder_eq N α β hx ξ

end Sharp

/-! ### The composition of two uniform symbols -/

section Composition

variable [CompleteSpace V] [CompleteSpace W] [CompleteSpace U]

omit [CompleteSpace V] in
/-- The quantization of `p # (χ(· - j) a)` is `Op(p)` applied to `χ(· - j) Op(a) u`. -/
private theorem quantizeSchwartzValue_sharp_latticePiece (p : Symbol n W U m')
    {a : Symbol n V W m} (ha : a.IsUniform) (u : 𝓢(CoordinateSpace n, V))
    (x : CoordinateSpace n) (j : Fin n → ℤ) :
    quantizeSchwartzValue (p.sharp _
      ((isBallFamily_latticePiece ha).hasCompactSpatialSupport j)).coefficient u x =
      quantizeSchwartzValue p.coefficient (SchwartzMap.smulLeftCLM W
        (fun y ↦ latticeBump n (y - latticePoint j)) (quantizeUniformCLM a ha u)) x := by
  rw [quantizeSchwartzValue_sharp_eq_quantizeSchwartzValue]
  congr 1
  ext y
  simp [latticePiece_def, quantizeSchwartzValue_smulLeft,
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_latticeBump_sub j),
    quantizeUniformCLM_apply]

/-- The series `∑ⱼ p # χⱼ a` over the lattice pieces of `a` converges to a symbol of order
`m' + m` with estimates uniform in the position, whose quantization is `Op(p) ∘ Op(a)`. -/
private theorem IsUniform.exists_hasSum_sharp_latticePiece {p : Symbol n W U m'}
    (hp : p.IsUniform) {a : Symbol n V W m} (ha : a.IsUniform) :
    ∃ (c : Symbol n V U (m' + m)) (hc : c.IsUniform),
      (∀ q, HasSum (fun j ↦ (p.sharp (latticePiece a j)
        ((isBallFamily_latticePiece ha).hasCompactSpatialSupport j)).coefficient q)
          (c.coefficient q)) ∧
      quantizeUniformCLM p hp ∘L quantizeUniformCLM a ha = quantizeUniformCLM c hc := by
  have hfam := isBallFamily_latticePiece ha
  set F : (Fin n → ℤ) → Symbol n V U (m' + m) := fun j ↦ p.sharp _
    (hfam.hasCompactSpatialSupport j)
  obtain ⟨b, hb, hbsum⟩ := exists_isUniform_hasSum_coefficient F
    (fun j x ↦ ((1 + ‖x - latticePoint j‖ ^ 2) ^ n)⁻¹) (fun _ _ ↦ by positivity)
    exists_summable_forall_one_add_norm_sub_latticePoint_sq_pow_inv_le
    tsum_one_add_norm_sub_latticePoint_sq_pow_inv_le
    (hfam.exists_norm_mixedDeriv_sharp_le hp.isUniformFamily_const)
  refine ⟨b, hb, hbsum, ?_⟩
  ext u x
  rw [ContinuousLinearMap.comp_apply, quantizeUniformCLM_apply, quantizeUniformCLM_apply]
  -- Both sides are the sum of the series `∑ⱼ Op(p # χⱼ a) u (x)`.
  obtain ⟨C, -, hC⟩ := hfam.exists_norm_mixedDeriv_sharp_le hp.isUniformFamily_const [] []
  simp only [mixedDeriv_nil_nil, List.length_nil, CharP.cast_eq_zero, sub_zero] at hC
  refine ((hasSum_quantizeSchwartzValue_of_hasSum_coefficient hbsum
    (summable_one_add_norm_sub_latticePoint_sq_pow_inv x) (hC · x) u).unique ?_).symm
  -- The lattice partition of unity converges in Schwartz space, on which `Op(p)` is continuous.
  simp only [F, quantizeSchwartzValue_sharp_latticePiece p ha u x]
  have h := (SchwartzMap.hasSum_smulLeftCLM_latticeBump_sub (F := W)
    (quantizeUniformCLM a ha u)).mapL ((BoundedContinuousFunction.evalCLM ℂ x) ∘L
      (SchwartzMap.toBoundedContinuousFunctionCLM ℂ (CoordinateSpace n) U) ∘L
        quantizeUniformCLM p hp)
  simp only [ContinuousLinearMap.comp_apply, BoundedContinuousFunction.evalCLM_apply,
    SchwartzMap.toBoundedContinuousFunctionCLM_apply, quantizeUniformCLM_apply] at h
  exact h

/-- **Composition of uniform symbols.** If `p` and `a` are symbols of orders `m'` and `m` whose
estimates hold uniformly in the position, then `Op(p) ∘ Op(a)` is the quantization of a symbol of
order `m' + m` whose estimates hold uniformly in the position. No compact spatial support is
assumed for either symbol. The symbol has the asymptotic expansion `∑ₖ sharpTerm p a k`
(`TauCeti.Symbol.IsUniform.isUniformAsymptoticSum_sharpTerm_of_comp_eq`). -/
theorem IsUniform.exists_quantizeUniformCLM_comp {p : Symbol n W U m'} (hp : p.IsUniform)
    {a : Symbol n V W m} (ha : a.IsUniform) :
    ∃ (c : Symbol n V U (m' + m)) (hc : c.IsUniform),
      quantizeUniformCLM p hp ∘L quantizeUniformCLM a ha = quantizeUniformCLM c hc :=
  let ⟨c, hc, _, h⟩ := hp.exists_hasSum_sharp_latticePiece ha
  ⟨c, hc, h⟩

omit [CompleteSpace V] [CompleteSpace W] [CompleteSpace U] in
/-- The terms of the composition expansion with the lattice pieces of `b` sum to the terms with
`b`, since the derivatives of the pieces sum to those of `b`. -/
private theorem hasSum_coefficient_sharpTerm_latticePiece (p : Symbol n W U m')
    (b : Symbol n V W m) (k : ℕ) (q : CoordinateSpace n × CoordinateSpace n) :
    HasSum (fun j ↦ (p.sharpTerm (latticePiece b j) k).coefficient q)
      ((p.sharpTerm b k).coefficient q) := by
  obtain ⟨x, ξ⟩ := q
  simp only [coefficient_sharpTerm]
  exact (hasSum_sum fun w _ ↦ (hasSum_mixedDeriv_latticePiece b (List.ofFn w) [] x ξ).mapL
    (ContinuousLinearMap.compL ℂ V W U
      (mixedDeriv [] (List.ofFn w) p.coefficient x ξ))).const_smul _

/-- If `Op(p) ∘ Op(a) = Op(c)` for uniform symbols `p`, `a` and `c`, then the series of the
remainders of the composition expansions of `p` with the lattice pieces of `a` has the sum
`c - ∑_{k < N} sharpTerm p a k`. -/
private theorem IsUniform.hasSum_coefficient_sharpRemainder_latticePiece {p : Symbol n W U m'}
    (hp : p.IsUniform) {a : Symbol n V W m} (ha : a.IsUniform) {c : Symbol n V U (m' + m)}
    (hc : c.IsUniform)
    (h : quantizeUniformCLM p hp ∘L quantizeUniformCLM a ha = quantizeUniformCLM c hc) (N : ℕ)
    (q : CoordinateSpace n × CoordinateSpace n) :
    HasSum (fun j ↦ (p.sharpRemainder (latticePiece a j)
      ((isBallFamily_latticePiece ha).hasCompactSpatialSupport j) N).coefficient q)
        ((c.coefficient - ∑ k ∈ Finset.range N, (p.sharpTerm a k).coefficient) q) := by
  obtain ⟨b, hb, hbsum, hbq⟩ := hp.exists_hasSum_sharp_latticePiece ha
  -- By uniqueness of symbols, `c` is the sum `b` of the series `∑ⱼ p # χⱼ a`.
  obtain rfl : c = b := quantizeSchwartzValue_injective <| funext fun u ↦ funext fun x ↦ by
    simpa only [quantizeUniformCLM_apply] using congrArg (fun T ↦ T u x) (h.symm.trans hbq)
  simp only [coefficient_sharpRemainder, Pi.sub_apply, Finset.sum_apply]
  exact (hbsum q).sub (hasSum_sum fun k _ ↦ hasSum_coefficient_sharpTerm_latticePiece p a k q)

/-- **The asymptotic expansion of the composition of uniform symbols.** Let `p` and `a` be symbols
of orders `m'` and `m` whose estimates hold uniformly in the position, and let `c` be the symbol of
order `m' + m` with `Op(p) ∘ Op(a) = Op(c)`
(`TauCeti.Symbol.IsUniform.exists_quantizeUniformCLM_comp`). Then `c ∼ ∑ₖ sharpTerm p a k` in the
uniform symbol classes: for every `N`, the remainder
`c - ∑_{k < N} sharpTerm p a k` is a symbol of order `m' + m - N` whose estimates hold uniformly in
the position. No compact spatial support is assumed for either symbol; with compact spatial
support of `a`, `c` is the composition symbol `p # a` and this is
`TauCeti.Symbol.IsUniform.sharpRemainder`. -/
theorem IsUniform.isUniformAsymptoticSum_sharpTerm_of_comp_eq {p : Symbol n W U m'}
    (hp : p.IsUniform) {a : Symbol n V W m} (ha : a.IsUniform) {c : Symbol n V U (m' + m)}
    (hc : c.IsUniform)
    (h : quantizeUniformCLM p hp ∘L quantizeUniformCLM a ha = quantizeUniformCLM c hc) :
    IsUniformAsymptoticSum (m := fun k : ℕ ↦ m' + m - k) (Symbol.inclusion (by simp) c)
      (p.sharpTerm a) := by
  have hfam := isBallFamily_latticePiece ha
  refine isUniformAsymptoticSum_iff.2 fun N ↦ ?_
  -- The remainders of the pieces decay away from their lattice points, so their series converges
  -- to a uniform symbol of order `m' + m - N`.
  obtain ⟨r, hr, hrsum⟩ := exists_isUniform_hasSum_coefficient
    (fun j ↦ p.sharpRemainder (latticePiece a j) (hfam.hasCompactSpatialSupport j) N)
    (fun j x ↦ ((1 + ‖x - latticePoint j‖ ^ 2) ^ n)⁻¹) (fun _ _ ↦ by positivity)
    exists_summable_forall_one_add_norm_sub_latticePoint_sq_pow_inv_le
    tsum_one_add_norm_sub_latticePoint_sq_pow_inv_le
    (hfam.exists_norm_mixedDeriv_sharpRemainder_le hp.isUniformFamily_const N)
  refine ⟨Symbol.inclusion (by simp) r, hr.inclusion _, funext fun q ↦ ?_⟩
  simpa using (hp.hasSum_coefficient_sharpRemainder_latticePiece ha hc h N q).unique (hrsum q)

/-- **The remainders of the composition expansion on bounded families.** Let `pᵢ` and `aᵢ` be
uniform families of symbols of orders `m'` and `m` (`TauCeti.Symbol.IsUniformFamily`), and let `cᵢ`
be the uniform symbols of order `m' + m` with `Op(pᵢ) ∘ Op(aᵢ) = Op(cᵢ)`. Then, for every `N`, the
estimates of order `m' + m - N` of the remainders `cᵢ - ∑_{k < N} sharpTerm pᵢ aᵢ k` hold with
constants independent of the position and of `i`. -/
theorem exists_forall_norm_mixedDeriv_sub_sum_sharpTerm_le {ι : Type*}
    {p : ι → Symbol n W U m'} (hp : IsUniformFamily p) {a : ι → Symbol n V W m}
    (ha : IsUniformFamily a) {c : ι → Symbol n V U (m' + m)} (hc : ∀ i, (c i).IsUniform)
    (h : ∀ i, quantizeUniformCLM (p i) (hp.isUniform i) ∘L
      quantizeUniformCLM (a i) (ha.isUniform i) = quantizeUniformCLM (c i) (hc i))
    (N : ℕ) (α β : List (Fin n)) :
    ∃ C, ∀ i x ξ, ‖mixedDeriv α β
      ((c i).coefficient - ∑ k ∈ Finset.range N, ((p i).sharpTerm (a i) k).coefficient) x ξ‖ ≤
        C * (1 + ‖ξ‖ ^ 2) ^ ((m' + m - N - β.length) / 2) := by
  have hfam := ha.isBallFamily_latticePiece
  have hle := hfam.exists_norm_mixedDeriv_sharpRemainder_le (hp.comp Prod.fst) N
  obtain ⟨C, hC0, hC⟩ := hle α β
  exact ⟨_, fun i ↦ norm_mixedDeriv_le_of_hasSum_coefficient
    (fun j ↦ (p i).sharpRemainder _ (hfam.hasCompactSpatialSupport (i, j)) N)
    (fun j x ↦ ((1 + ‖x - latticePoint j‖ ^ 2) ^ n)⁻¹) (fun _ _ ↦ by positivity)
    exists_summable_forall_one_add_norm_sub_latticePoint_sq_pow_inv_le
    tsum_one_add_norm_sub_latticePoint_sq_pow_inv_le
    (fun α β ↦ (hle α β).imp fun _ hD ↦ ⟨hD.1, fun j ↦ hD.2 (i, j)⟩)
    ((hp.isUniform i).hasSum_coefficient_sharpRemainder_latticePiece (ha.isUniform i) (hc i)
      (h i) N) hC0
    fun j ↦ hC (i, j)⟩

/-- **Asymptotic expansion of `uniformSharp`.** For uniform symbols `p` and `a`, their explicit
composition `p.uniformSharp a ha` has the uniform asymptotic expansion `∑ₖ p.sharpTerm a k`. -/
theorem IsUniform.isUniformAsymptoticSum_uniformSharp {p : Symbol n W U m'} (hp : p.IsUniform)
    {a : Symbol n V W m} (ha : a.IsUniform) :
    IsUniformAsymptoticSum (m := fun k : ℕ ↦ m' + m - k)
      (Symbol.inclusion (by simp) (p.uniformSharp a ha)) (p.sharpTerm a) :=
  hp.isUniformAsymptoticSum_sharpTerm_of_comp_eq ha (hp.uniformSharp ha)
    (quantizeUniformCLM_uniformSharp hp ha).symm

/-- **Exact composition with a uniform symbol polynomial in the frequency.** If the frequency
derivatives of `p` of order `N` vanish, so that `p(x, ξ)` is a polynomial of degree less than `N` in
`ξ`, then the composition expansion is exact after `N` terms: `p # a = ∑_{k < N} sharpTerm p a k`.
No compact spatial support is assumed for either symbol. -/
theorem uniformSharp_eq_sum_sharpTerm_of_mixedDeriv_nil_eq_zero {p : Symbol n W U m'} {N : ℕ}
    (hpN : ∀ β : List (Fin n), β.length = N → ∀ x ξ, mixedDeriv [] β p.coefficient x ξ = 0)
    (hp : p.IsUniform) {a : Symbol n V W m} (ha : a.IsUniform) :
    p.uniformSharp a ha = ∑ k ∈ Finset.range N,
      Symbol.inclusion (sub_le_self _ (Nat.cast_nonneg k)) (p.sharpTerm a k) := by
  ext1
  funext q
  have h := hp.hasSum_coefficient_sharpRemainder_latticePiece ha (hp.uniformSharp ha)
    (quantizeUniformCLM_uniformSharp hp ha).symm N q
  -- The remainder of the expansion with each lattice piece of `a` vanishes.
  simp only [sharpRemainder_eq_zero_of_mixedDeriv_nil_eq_zero hpN, coefficient_zero,
    Pi.zero_apply] at h
  simpa [sub_eq_zero] using h.unique hasSum_zero

end Composition

/-! ### The remainders of the composition expansion -/

section Remainder

variable [CompleteSpace V] [CompleteSpace W] [CompleteSpace U]

/-- The remainder `a # b - ∑_{k < N} sharpTerm a b k` of the expansion of the composition of two
uniform symbols after `N` terms, a symbol of order `m' + m - N`
(`uniformSharp_eq_sum_sharpTerm_add_uniformSharpRemainder`). -/
def uniformSharpRemainder (a : Symbol n W U m') (b : Symbol n V W m) (ha : a.IsUniform)
    (hb : b.IsUniform) (N : ℕ) : Symbol n V U (m' + m - N) :=
  (isUniformAsymptoticSum_iff.1 (ha.isUniformAsymptoticSum_uniformSharp hb) N).choose

/-- The remainders of the composition expansion of uniform symbols are uniform. -/
@[simp]
theorem isUniform_uniformSharpRemainder {a : Symbol n W U m'} {b : Symbol n V W m}
    (ha : a.IsUniform) (hb : b.IsUniform) (N : ℕ) :
    (a.uniformSharpRemainder b ha hb N).IsUniform :=
  (isUniformAsymptoticSum_iff.1 (ha.isUniformAsymptoticSum_uniformSharp hb) N).choose_spec.1

@[simp]
theorem coefficient_uniformSharpRemainder {a : Symbol n W U m'} {b : Symbol n V W m}
    (ha : a.IsUniform) (hb : b.IsUniform) (N : ℕ) :
    (a.uniformSharpRemainder b ha hb N).coefficient =
      (a.uniformSharp b hb).coefficient - ∑ k ∈ Finset.range N, (a.sharpTerm b k).coefficient := by
  refine (isUniformAsymptoticSum_iff.1
    (ha.isUniformAsymptoticSum_uniformSharp hb) N).choose_spec.2.symm.trans ?_
  rw [coefficient_inclusion]

/-- **The expansion of the composition with remainder.** For uniform symbols `a` and `b` and every
`N`, `a # b = ∑_{k < N} sharpTerm a b k + R_N(a, b)`, where `sharpTerm a b k` is the term
`((-i)^k / k!) ∑_{|w| = k} ∂_ξ^w a ∘ ∂_x^w b` of order `m' + m - k` and `R_N(a, b)` has order
`m' + m - N`. -/
theorem uniformSharp_eq_sum_sharpTerm_add_uniformSharpRemainder {a : Symbol n W U m'}
    {b : Symbol n V W m} (ha : a.IsUniform) (hb : b.IsUniform) (N : ℕ) :
    a.uniformSharp b hb =
      ∑ k ∈ Finset.range N, inclusion (sub_le_self _ (Nat.cast_nonneg k)) (a.sharpTerm b k) +
        inclusion (sub_le_self _ (Nat.cast_nonneg N)) (a.uniformSharpRemainder b ha hb N) := by
  ext1
  simp

/-- The composition `a # b` of uniform symbols is the pointwise composition `a ∘ b` up to a uniform
symbol of order `m' + m - 1`. -/
theorem uniformSharp_eq_comp_add_uniformSharpRemainder_one {a : Symbol n W U m'}
    {b : Symbol n V W m} (ha : a.IsUniform) (hb : b.IsUniform) :
    a.uniformSharp b hb =
      a.comp b + inclusion (by simp) (a.uniformSharpRemainder b ha hb 1) := by
  ext1
  funext p
  simp

/-- When the right factor has compact spatial support, these are the remainders
`TauCeti.Symbol.sharpRemainder`. -/
theorem uniformSharpRemainder_eq_sharpRemainder {a : Symbol n W U m'} {b : Symbol n V W m}
    (ha : a.IsUniform) (hb : b.HasCompactSpatialSupport) (N : ℕ) :
    a.uniformSharpRemainder b ha hb.isUniform N = a.sharpRemainder b hb N := by
  ext1
  simp [uniformSharp_eq_sharp hb]

/-- If the frequency derivatives of `a` of order `N` vanish, so that `a(x, ξ)` is a polynomial of
degree less than `N` in `ξ`, then the remainder of the composition expansion after `N` terms
vanishes. -/
theorem uniformSharpRemainder_eq_zero_of_mixedDeriv_nil_eq_zero {a : Symbol n W U m'}
    {b : Symbol n V W m} {N : ℕ}
    (haN : ∀ β : List (Fin n), β.length = N → ∀ x ξ, mixedDeriv [] β a.coefficient x ξ = 0)
    (ha : a.IsUniform) (hb : b.IsUniform) : a.uniformSharpRemainder b ha hb N = 0 := by
  ext1
  simp [uniformSharp_eq_sum_sharpTerm_of_mixedDeriv_nil_eq_zero haN ha hb]

/-- The remainder of the composition expansion is additive in the left symbol. -/
theorem add_uniformSharpRemainder {a₁ a₂ : Symbol n W U m'} {b : Symbol n V W m}
    (ha₁ : a₁.IsUniform) (ha₂ : a₂.IsUniform) (hb : b.IsUniform) (N : ℕ) :
    (a₁ + a₂).uniformSharpRemainder b (ha₁.add ha₂) hb N =
      a₁.uniformSharpRemainder b ha₁ hb N + a₂.uniformSharpRemainder b ha₂ hb N := by
  ext1
  simp only [coefficient_add, coefficient_uniformSharpRemainder, add_uniformSharp,
    coefficient_sharpTerm_eq_add_left (coefficient_add a₁ a₂), Finset.sum_add_distrib]
  abel

/-- The remainder of the composition expansion is additive in the right symbol. -/
theorem uniformSharpRemainder_add {a : Symbol n W U m'} {b₁ b₂ : Symbol n V W m}
    (ha : a.IsUniform) (hb₁ : b₁.IsUniform) (hb₂ : b₂.IsUniform) (N : ℕ) :
    a.uniformSharpRemainder (b₁ + b₂) ha (hb₁.add hb₂) N =
      a.uniformSharpRemainder b₁ ha hb₁ N + a.uniformSharpRemainder b₂ ha hb₂ N := by
  ext1
  simp only [coefficient_add, coefficient_uniformSharpRemainder, uniformSharp_add a hb₁ hb₂,
    coefficient_sharpTerm_eq_add_right (coefficient_add b₁ b₂), Finset.sum_add_distrib]
  abel

/-- The remainder of the composition expansion is homogeneous in the left symbol. -/
@[simp]
theorem smul_uniformSharpRemainder (c : ℂ) {a : Symbol n W U m'} {b : Symbol n V W m}
    (ha : a.IsUniform) (hb : b.IsUniform) (N : ℕ) :
    (c • a).uniformSharpRemainder b (ha.smul c) hb N = c • a.uniformSharpRemainder b ha hb N := by
  ext1
  simp only [coefficient_smul, coefficient_uniformSharpRemainder, smul_uniformSharp,
    coefficient_smul_sharpTerm, ← Finset.smul_sum, smul_sub]

/-- The remainder of the composition expansion is homogeneous in the right symbol. -/
@[simp]
theorem uniformSharpRemainder_smul {a : Symbol n W U m'} {b : Symbol n V W m} (ha : a.IsUniform)
    (hb : b.IsUniform) (c : ℂ) (N : ℕ) :
    a.uniformSharpRemainder (c • b) ha (hb.smul c) N = c • a.uniformSharpRemainder b ha hb N := by
  ext1
  simp only [coefficient_smul, coefficient_uniformSharpRemainder, uniformSharp_smul a hb,
    coefficient_sharpTerm_smul, ← Finset.smul_sum, smul_sub]

/-- The remainder of the composition expansion is subtractive in the left symbol. -/
theorem sub_uniformSharpRemainder {a₁ a₂ : Symbol n W U m'} {b : Symbol n V W m}
    (ha₁ : a₁.IsUniform) (ha₂ : a₂.IsUniform) (hb : b.IsUniform) (N : ℕ) :
    (a₁ - a₂).uniformSharpRemainder b (ha₁.sub ha₂) hb N =
      a₁.uniformSharpRemainder b ha₁ hb N - a₂.uniformSharpRemainder b ha₂ hb N := by
  rw [eq_sub_iff_add_eq, ← add_uniformSharpRemainder]
  congr 1
  exact sub_add_cancel a₁ a₂

/-- The remainder of the composition expansion is subtractive in the right symbol. -/
theorem uniformSharpRemainder_sub {a : Symbol n W U m'} {b₁ b₂ : Symbol n V W m}
    (ha : a.IsUniform) (hb₁ : b₁.IsUniform) (hb₂ : b₂.IsUniform) (N : ℕ) :
    a.uniformSharpRemainder (b₁ - b₂) ha (hb₁.sub hb₂) N =
      a.uniformSharpRemainder b₁ ha hb₁ N - a.uniformSharpRemainder b₂ ha hb₂ N := by
  rw [eq_sub_iff_add_eq, ← uniformSharpRemainder_add]
  congr 1
  exact sub_add_cancel b₁ b₂

/-- The remainder of the expansion of the composition of uniform symbols vanishes when the left
symbol is `0`. -/
@[simp]
theorem zero_uniformSharpRemainder {b : Symbol n V W m} (hb : b.IsUniform) (N : ℕ) :
    (0 : Symbol n W U m').uniformSharpRemainder b isUniform_zero hb N = 0 := by
  simpa using smul_uniformSharpRemainder (0 : ℂ) (isUniform_zero (m := m') (V := W) (W := U)) hb N

/-- The remainder of the expansion of the composition of uniform symbols vanishes when the right
symbol is `0`. -/
@[simp]
theorem uniformSharpRemainder_zero {a : Symbol n W U m'} (ha : a.IsUniform) (N : ℕ) :
    a.uniformSharpRemainder (0 : Symbol n V W m) ha isUniform_zero N = 0 := by
  simpa using uniformSharpRemainder_smul ha (isUniform_zero (m := m) (V := V) (W := W)) 0 N

/-- The remainder of the composition expansion commutes with negation of the left symbol. -/
@[simp]
theorem neg_uniformSharpRemainder {a : Symbol n W U m'} {b : Symbol n V W m} (ha : a.IsUniform)
    (hb : b.IsUniform) (N : ℕ) :
    (-a).uniformSharpRemainder b ha.neg hb N = -a.uniformSharpRemainder b ha hb N := by
  simpa using smul_uniformSharpRemainder (-1 : ℂ) ha hb N

/-- The remainder of the composition expansion commutes with negation of the right symbol. -/
@[simp]
theorem uniformSharpRemainder_neg {a : Symbol n W U m'} {b : Symbol n V W m} (ha : a.IsUniform)
    (hb : b.IsUniform) (N : ℕ) :
    a.uniformSharpRemainder (-b) ha hb.neg N = -a.uniformSharpRemainder b ha hb N := by
  simpa using uniformSharpRemainder_smul ha hb (-1) N

/-- Symbols with the same coefficient functions give remainders with the same coefficient
functions, even when the symbols are assigned different orders. -/
theorem coefficient_uniformSharpRemainder_congr {μ μ' : ℝ} {a : Symbol n W U m'}
    {b : Symbol n V W m} {a' : Symbol n W U μ'} {b' : Symbol n V W μ} (ha : a.IsUniform)
    (hb : b.IsUniform) (ha' : a'.IsUniform) (hb' : b'.IsUniform)
    (haa' : a.coefficient = a'.coefficient) (hbb' : b.coefficient = b'.coefficient) (N : ℕ) :
    (a.uniformSharpRemainder b ha hb N).coefficient =
      (a'.uniformSharpRemainder b' ha' hb' N).coefficient := by
  simp only [coefficient_uniformSharpRemainder, coefficient_uniformSharp_congr hb hb' haa' hbb',
    coefficient_sharpTerm_congr haa' hbb']

/-- Raising the order of the left symbol raises the order of the remainder. -/
theorem inclusion_uniformSharpRemainder {m'' : ℝ} (h : m' ≤ m'') {a : Symbol n W U m'}
    {b : Symbol n V W m} (ha : a.IsUniform) (hb : b.IsUniform) (N : ℕ) :
    (inclusion h a).uniformSharpRemainder b (ha.inclusion h) hb N =
      inclusion (by linarith) (a.uniformSharpRemainder b ha hb N) := by
  ext1
  rw [coefficient_inclusion]
  exact coefficient_uniformSharpRemainder_congr _ _ _ _ (by simp) rfl N

/-- Raising the order of the right symbol raises the order of the remainder. -/
theorem uniformSharpRemainder_inclusion {m'' : ℝ} (h : m ≤ m'') {a : Symbol n W U m'}
    {b : Symbol n V W m} (ha : a.IsUniform) (hb : b.IsUniform) (N : ℕ) :
    a.uniformSharpRemainder (inclusion h b) ha (hb.inclusion h) N =
      inclusion (by linarith) (a.uniformSharpRemainder b ha hb N) := by
  ext1
  rw [coefficient_inclusion]
  exact coefficient_uniformSharpRemainder_congr _ _ _ _ rfl (by simp) N

/-- The remainder `R_N(a, b)`, as a symbol of order `m' + m`, is
`a # b - ∑_{k < N} sharpTerm a b k`. -/
private theorem inclusion_uniformSharpRemainder_eq_sub {a : Symbol n W U m'} {b : Symbol n V W m}
    (ha : a.IsUniform) (hb : b.IsUniform) (N : ℕ) :
    inclusion (sub_le_self _ (Nat.cast_nonneg N)) (a.uniformSharpRemainder b ha hb N) =
      a.uniformSharp b hb -
        ∑ k ∈ Finset.range N, inclusion (sub_le_self _ (Nat.cast_nonneg k)) (a.sharpTerm b k) :=
  eq_sub_of_add_eq' (uniformSharp_eq_sum_sharpTerm_add_uniformSharpRemainder ha hb N).symm

/-- **The Leibniz rule for the remainder in the position.**
`∂_{xⱼ} R_N(a, b) = R_N(∂_{xⱼ} a, b) + R_N(a, ∂_{xⱼ} b)`. -/
theorem spatialDeriv_uniformSharpRemainder {a : Symbol n W U m'} {b : Symbol n V W m}
    (ha : a.IsUniform) (hb : b.IsUniform) (N : ℕ) (j : Fin n) :
    spatialDeriv j (a.uniformSharpRemainder b ha hb N) =
      (spatialDeriv j a).uniformSharpRemainder b (ha.spatialDeriv j) hb N +
        a.uniformSharpRemainder (spatialDeriv j b) ha (hb.spatialDeriv j) N := by
  apply inclusion_injective (sub_le_self (m' + m) (Nat.cast_nonneg N))
  rw [map_add, ← spatialDeriv_inclusion, inclusion_uniformSharpRemainder_eq_sub,
    inclusion_uniformSharpRemainder_eq_sub, inclusion_uniformSharpRemainder_eq_sub, map_sub,
    map_sum, spatialDeriv_uniformSharp]
  simp only [spatialDeriv_inclusion, spatialDeriv_sharpTerm, map_add, Finset.sum_add_distrib]
  abel

/-- **The Leibniz rule for the remainder in the frequency.**
`∂_{ξⱼ} R_N(a, b) = R_N(∂_{ξⱼ} a, b) + R_N(a, ∂_{ξⱼ} b)` on coefficients; the three symbols have
the same order `m' + m - N - 1`, written differently. -/
theorem coefficient_frequencyDeriv_uniformSharpRemainder {a : Symbol n W U m'}
    {b : Symbol n V W m} (ha : a.IsUniform) (hb : b.IsUniform) (N : ℕ) (j : Fin n) :
    (frequencyDeriv j (a.uniformSharpRemainder b ha hb N)).coefficient =
      ((frequencyDeriv j a).uniformSharpRemainder b (ha.frequencyDeriv j) hb N).coefficient +
        (a.uniformSharpRemainder (frequencyDeriv j b) ha (hb.frequencyDeriv j) N).coefficient := by
  have hd : (frequencyDeriv j (a.uniformSharpRemainder b ha hb N)).coefficient =
      (frequencyDeriv j (inclusion (sub_le_self _ (Nat.cast_nonneg N))
        (a.uniformSharpRemainder b ha hb N))).coefficient := by
    rw [frequencyDeriv_inclusion, coefficient_inclusion]
  rw [hd, inclusion_uniformSharpRemainder_eq_sub, coefficient_uniformSharpRemainder,
    coefficient_uniformSharpRemainder]
  funext ⟨x, ξ⟩
  simp only [map_sub, map_sum, coefficient_sub, coefficient_sum, frequencyDeriv_inclusion,
    coefficient_inclusion, Pi.add_apply, Pi.sub_apply, Finset.sum_apply,
    coefficient_frequencyDeriv_uniformSharp, coefficient_frequencyDeriv_sharpTerm,
    Finset.sum_add_distrib]
  abel

/-- **Composition remainders preserve common constants.** If the symbol estimates of the families
`aᵢ` and `bᵢ` hold with constants independent of the position and of `i`, so do those of order
`m' + m - N` of the remainders `R_N(aᵢ, bᵢ)`. -/
theorem IsUniformFamily.uniformSharpRemainder {ι : Type*} {a : ι → Symbol n W U m'}
    {b : ι → Symbol n V W m} (ha : IsUniformFamily a) (hb : IsUniformFamily b) (N : ℕ) :
    IsUniformFamily fun i ↦
      (a i).uniformSharpRemainder (b i) (ha.isUniform i) (hb.isUniform i) N :=
  isUniformFamily_iff.2 fun α β ↦ by
    obtain ⟨C, hC⟩ := exists_forall_norm_mixedDeriv_sub_sum_sharpTerm_le ha hb
      (fun i ↦ (ha.isUniform i).uniformSharp (hb.isUniform i))
      (fun i ↦ (quantizeUniformCLM_uniformSharp (ha.isUniform i) (hb.isUniform i)).symm) N α β
    exact ⟨C, fun i x ξ ↦ by simpa only [coefficient_uniformSharpRemainder] using hC i x ξ⟩

end Remainder

end Symbol

end TauCeti
