/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Adjoint.Expansion
public import TauCeti.Analysis.Pseudodifferential.Composition.Quantization
import TauCeti.Analysis.Calculus.CoordinateDeriv.Locality
import TauCeti.Analysis.Distribution.SchwartzSpace.Cutoff
import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import TauCeti.Analysis.Pseudodifferential.LatticeDecomposition
import TauCeti.Analysis.Pseudodifferential.OutputSupport.Basic
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Basic
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Bounds
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Peetre

/-!
# Adjoints of quantizations of uniform symbols

Let `c` be a symbol of order `m` on `ℝⁿ` whose estimates hold uniformly in the position
(`TauCeti.Symbol.IsUniform`). Its right quantization
`Op_R(c) u (x) = (2π)⁻ⁿ ∫∫ exp(i ⟪x - y, ξ⟫) c(y, ξ) u(y) dy dξ`
(`TauCeti.Symbol.quantizeRightUniformCLM`) is the left quantization of a symbol of order `m` with
estimates uniform in the position (`TauCeti.Symbol.IsUniform.exists_quantizeRightUniformCLM_eq`).
For a symbol with compact spatial support this left symbol is `TauCeti.Symbol.ofRight`, which is
built from the Fourier transforms of the position slices of `c`; a uniform symbol such as `c = 1`
has no such Fourier transforms, and here no support condition is assumed.

Since the formal adjoint of the left quantization `Op(a)` of a uniform symbol `a` is the right
quantization of the pointwise adjoint `a(y, ξ)†`
(`TauCeti.Symbol.integral_inner_quantizeUniformCLM`), the formal adjoint of `Op(a)` is again the
quantization of a uniform symbol of order `m`
(`TauCeti.Symbol.IsUniform.exists_integral_inner_quantizeUniformCLM_eq`). Together with the
composition of uniform symbols (`TauCeti.Symbol.IsUniform.exists_quantizeUniformCLM_comp`), this
shows that the quantizations of uniform symbols are closed under composition and formal adjoints,
with no compact support condition in the position. When `a` has compact spatial support, the
symbol is the adjoint symbol `TauCeti.Symbol.adjoint`, by uniqueness of symbols
(`TauCeti.Symbol.quantizeSchwartzValue_injective`).

The symbol `b` of the formal adjoint has the same asymptotic expansion as `TauCeti.Symbol.adjoint`,

`b ∼ ∑_α (1 / α!) ∂_ξ^α D_x^α a†`, with `D_x = -i ∂_x`,

with remainders whose estimates are uniform in the position
(`TauCeti.Symbol.IsUniform.isUniformAsymptoticSum_adjointTerm_of_forall_integral_inner_eq`). In
particular `b` is the pointwise adjoint `a†` up to a uniform symbol of order `m - 1`. The symbol `b`
is studied as a function of `a` in `TauCeti.Analysis.Pseudodifferential.Adjoint.Uniform.Symbol`.

## The construction

Cut `c` into the pieces `cⱼ(y, ξ) = χ(y - j) c(y, ξ)`, `j ∈ ℤⁿ`, by the integer translates of the
bump `χ = TauCeti.latticeBump n` (`TauCeti.Symbol.isBallFamily_latticePiece`). Each piece
has compact spatial support, so it has the left symbol `bⱼ = cⱼ.ofRight`,

`bⱼ(x, ξ) = ∫ exp(2πi ⟪θ, x⟫) 𝓕cⱼ(θ, ξ + 2πθ) dθ`,

where `𝓕cⱼ(θ, ξ)` is the Fourier transform at `θ` of the position slice `y ↦ cⱼ(y, ξ)`. The
estimates of `bⱼ` are uniform in `j`, since the Fourier transforms `𝓕cⱼ` of the slices decay
uniformly in `j` (`TauCeti.Symbol.IsBallFamily.exists_norm_fourier_le_rpow`). Away from `j`, `bⱼ`
decays faster than every power of the distance, by the commutator identity

`(x - z)ₖ cᵒ = ((y - z)ₖ c)ᵒ + i (∂_{ξₖ} c)ᵒ`

for the left symbols `cᵒ = c.ofRight` (`TauCeti.Symbol.coordSub_smul_coefficient_ofRight`), which
trades a factor `(x - j)ₖ` for a frequency derivative of `cⱼ` or a factor bounded on its support.
Every mixed derivative of `bⱼ` is the left symbol of the corresponding derivative of `cⱼ`, so it
is bounded by `C ⟨x - j⟩ ^ (-2n) ⟨ξ⟩ ^ (m - |β|)`, and the series `b = ∑ⱼ bⱼ` converges to a
symbol of order `m` with uniform estimates
(`TauCeti.Symbol.exists_isUniform_hasSum_coefficient`).

Finally `Op(b) = Op_R(c)`: on a Schwartz function `u`,
`Op(bⱼ) u = Op_R(cⱼ) u = Op_R(c) (χ(· - j) u)`, and `∑ⱼ χ(· - j) u` converges to `u` in Schwartz
space (`SchwartzMap.hasSum_smulLeftCLM_latticeBump_sub`), on which `Op_R(c)` is continuous.

## The expansion

The symbol `b` of the formal adjoint is the series `∑ⱼ aⱼ*` of the adjoint symbols of the lattice
pieces `aⱼ(x, ξ) = χ(x - j) a(x, ξ)`. Its remainder after `N` terms is the series `∑ⱼ rⱼ` of the
remainders `rⱼ = aⱼ* - ∑_{k < N} adjointTerm aⱼ k` of the pieces, because near each position only
finitely many pieces are nonzero and they sum to `a`. The estimates of `rⱼ` are uniform in `j`: the
constants of the adjoint expansion depend on the support of a symbol only through the radius of a
ball containing it (`TauCeti.Symbol.exists_norm_mixedDeriv_adjointRemainder_le_sum_seminorm`). Away
from `j` the terms `adjointTerm aⱼ k` vanish, so `rⱼ = aⱼ*` there for every `N`: it is bounded both
by `C ‖x - j‖ ^ (-4n) ⟨ξ⟩ ^ m` and by `C ⟨ξ⟩ ^ (m - 2N)`, and the geometric mean of these bounds
gives `C ‖x - j‖ ^ (-2n) ⟨ξ⟩ ^ (m - N)`
(`TauCeti.Symbol.exists_norm_le_mul_one_add_sq_pow_inv_of_lt`). The same holds for all derivatives,
so the series `∑ⱼ rⱼ` converges to a uniform symbol of order `m - N`.

## Main results

* `TauCeti.Symbol.coordSub_smul_coefficient_ofRight`: **commutator with a coordinate function**,
  `(x - z)ⱼ cᵒ = ((y - z)ⱼ c)ᵒ + i (∂_{ξⱼ} c)ᵒ` for a symbol `c` with compact spatial support.
* `TauCeti.Symbol.IsUniform.exists_quantizeRightUniformCLM_eq`: the right quantization of a
  uniform symbol of order `m` is the quantization of a uniform symbol of order `m`.
* `TauCeti.Symbol.IsUniform.exists_integral_inner_quantizeUniformCLM_eq`: **adjoints of uniform
  symbols**. For a uniform symbol `a` of order `m` with values in operators between complex
  Hilbert spaces, there is a uniform symbol `b` of order `m` with `∫ ⟪Op(a) u, v⟫ = ∫ ⟪u, Op(b) v⟫`
  for all Schwartz functions `u` and `v`.
* `TauCeti.Symbol.IsUniform.isUniformAsymptoticSum_adjointTerm_of_forall_integral_inner_eq`: **the
  asymptotic expansion of the adjoint**. This symbol satisfies `b ∼ ∑ₖ adjointTerm a k` with
  remainders `b - ∑_{k < N} adjointTerm a k` of order `m - N` whose estimates are uniform in the
  position.
* `TauCeti.Symbol.exists_forall_norm_mixedDeriv_sub_sum_adjointTerm_le`: the remainder estimates
  hold with common constants for a family of symbols whose estimates have common constants.
* `TauCeti.Symbol.IsUniform.exists_isUniform_eq_map_adjointRealCLM_add_of_forall_integral_inner_eq`:
  `b = a† + r` with `r` a uniform symbol of order `m - 1`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1,
  Theorem 18.1.7 (adjoints in the symbol classes with estimates uniform on `ℝⁿ`).
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I, (2.3).
-/

public section

noncomputable section

open MeasureTheory Real FourierTransform Metric
open scoped ContDiff RealInnerProductSpace SchwartzMap

namespace TauCeti

namespace Symbol

variable {n : ℕ} {m : ℝ}

/-! ### Commutator with a coordinate function -/

section Commutator

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W] {c : Symbol n V W m}

/-- Multiplying a symbol with compact spatial support by `(y - z)ⱼ` before passing to the left
symbol of its right quantization multiplies the input of that quantization by `(y - z)ⱼ`. -/
private theorem quantizeSchwartzValue_ofRight_coordSubSymbol_comp
    (hc : c.HasCompactSpatialSupport) (z : CoordinateSpace n) (j : Fin n)
    (u : 𝓢(CoordinateSpace n, V)) (x : CoordinateSpace n) :
    quantizeSchwartzValue (((coordSubSymbol z j).comp c).ofRight (hc.comp_left _)).coefficient u x =
      quantizeSchwartzValue (c.ofRight hc).coefficient
        (SchwartzMap.smulLeftCLM V (fun y : CoordinateSpace n ↦ y j) u - ((z j : ℝ) : ℂ) • u) x
    := by
  have hg : (fun y : CoordinateSpace n ↦ y j).HasTemperateGrowth :=
    (EuclideanSpace.proj j).hasTemperateGrowth
  have h := congrArg (· x) <| quantizeRightUniformCLM_eq_of_coefficient_apply_eq
    (hc.comp_left (coordSubSymbol z j)).isUniform hc.isUniform (u := u)
    (u' := SchwartzMap.smulLeftCLM V (fun y : CoordinateSpace n ↦ y j) u - ((z j : ℝ) : ℂ) • u)
    fun y ξ ↦ by
      simp [coefficient_comp, SchwartzMap.smulLeftCLM_apply_apply hg,
        ContinuousLinearMap.map_smul_of_tower, sub_smul, Complex.coe_smul]
  rwa [quantizeRightUniformCLM_eq_quantizeUniformCLM_ofRight (hc.comp_left _),
    quantizeRightUniformCLM_eq_quantizeUniformCLM_ofRight hc, quantizeUniformCLM_apply,
    quantizeUniformCLM_apply] at h

/-- **Commutator with a coordinate function.** For a symbol `c` with compact spatial support and
the left symbol `cᵒ = c.ofRight` of its right quantization,
`(x - z)ⱼ cᵒ = ((y - z)ⱼ c)ᵒ + i (∂_{ξⱼ} c)ᵒ`: multiplying `Op_R(c) u` by `(x - z)ⱼ` either falls
on the input `u` or differentiates `c` in the frequency. -/
theorem coordSub_smul_coefficient_ofRight (hc : c.HasCompactSpatialSupport)
    (z : CoordinateSpace n) (j : Fin n) (x ξ : CoordinateSpace n) :
    ((x - z) j : ℂ) • (c.ofRight hc).coefficient (x, ξ) =
      (((coordSubSymbol z j).comp c).ofRight (hc.comp_left _)).coefficient (x, ξ) +
        Complex.I • ((frequencyDeriv j c).ofRight (hc.frequencyDeriv j)).coefficient (x, ξ) := by
  set b := c.ofRight hc
  set L := (coordSubSymbol z j).comp b
  set R := ((coordSubSymbol z j).comp c).ofRight (hc.comp_left _) +
    Complex.I • inclusion (by linarith) ((frequencyDeriv j c).ofRight (hc.frequencyDeriv j))
  have hLR : L.coefficient = R.coefficient := by
    refine coefficient_eq_of_forall_quantizeSchwartzValue_eq fun u _ ↦ funext fun y ↦ ?_
    -- Both sides are expressed through `Op(b)` applied to `u` and to `yⱼ u`, and `Op(∂_{ξⱼ} b)`.
    set yu := SchwartzMap.smulLeftCLM V (fun y : CoordinateSpace n ↦ y j) u
    -- `Op(b) (yⱼ u - zⱼ u) = Op(b) (yⱼ u) - zⱼ Op(b) u`, by linearity in the input.
    have hsub : quantizeSchwartzValue b.coefficient (yu - ((z j : ℝ) : ℂ) • u) y =
        quantizeSchwartzValue b.coefficient yu y -
          ((z j : ℝ) : ℂ) • quantizeSchwartzValue b.coefficient u y := by
      obtain ⟨C, -, hC⟩ := b.exists_bound_coefficient_slice y
      rw [sub_eq_add_neg, ← neg_smul,
        quantizeSchwartzValue_add_right (b.continuous_coefficient_slice y).aestronglyMeasurable hC,
        quantizeSchwartzValue_smul_right, neg_smul, ← sub_eq_add_neg]
    -- `yⱼ Op(b) u = Op(b) (yⱼ u) + i Op(∂_{ξⱼ} b) u`, and `∂_{ξⱼ} b` is the left symbol of
    -- `∂_{ξⱼ} c`.
    have hb := b.ofLp_smul_quantizeSchwartzValue j u y
    rw [frequencyDeriv_ofRight hc] at hb
    calc quantizeSchwartzValue L.coefficient u y
        = y j • quantizeSchwartzValue b.coefficient u y -
            ((z j : ℝ) : ℂ) • quantizeSchwartzValue b.coefficient u y := by
          rw [quantizeSchwartzValue_coordSubSymbol_comp, PiLp.sub_apply, Complex.ofReal_sub,
            sub_smul, Complex.coe_smul]
      _ = quantizeSchwartzValue
            (((coordSubSymbol z j).comp c).ofRight (hc.comp_left _)).coefficient u y +
          Complex.I •
            quantizeSchwartzValue ((frequencyDeriv j c).ofRight (hc.frequencyDeriv j)).coefficient
              u y := by
          rw [quantizeSchwartzValue_ofRight_coordSubSymbol_comp hc, hsub, hb]
          abel
      _ = quantizeSchwartzValue R.coefficient u y := by
          rw [coefficient_add, quantizeSchwartzValue_coefficient_add, coefficient_smul,
            quantizeSchwartzValue_smul_left, coefficient_inclusion]
  calc ((x - z) j : ℂ) • b.coefficient (x, ξ) = L.coefficient (x, ξ) := by
        simp [L, RCLike.real_smul_eq_coe_smul (K := ℂ)]
    _ = R.coefficient (x, ξ) := congrFun hLR _
    _ = _ := by simp [R]

end Commutator

/-! ### The left symbols of the members of a ball family -/

section BallFamily

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W] {ι : Type*} {z : ι → CoordinateSpace n} {r : ℝ}

/-- **The left symbols are bounded uniformly in the family.** If `c` is a ball family of order
`m`, then `‖cᵢᵒ(x, ξ)‖ ≤ C ⟨ξ⟩ ^ m` with `C` independent of `i` and `x`. -/
private theorem IsBallFamily.exists_norm_ofRight_le {c : ι → Symbol n V W m}
    (hc : IsBallFamily z r c) :
    ∃ C, ∀ i x ξ, ‖((c i).ofRight (hc.hasCompactSpatialSupport i)).coefficient (x, ξ)‖ ≤
      C * (1 + ‖ξ‖ ^ 2) ^ (m / 2) := by
  obtain ⟨D, hD⟩ := hc.exists_norm_fourier_le_rpow (|m| + n + 1)
  set K := max D 0 * 2 ^ (|m| / 2) * (2 * π) ^ |m|
  set I := ∫ θ : CoordinateSpace n, (1 + ‖θ‖ ^ 2) ^ (-((n : ℝ) + 1) / 2)
  refine ⟨K * I, fun i x ξ ↦ ?_⟩
  have hbound (θ : CoordinateSpace n) : ‖(𝐞 ⟪θ, x⟫ : ℂ) •
      𝓕 (fun y ↦ (c i).coefficient (y, ξ + (2 * π) • θ)) θ‖ ≤
        K * (1 + ‖ξ‖ ^ 2) ^ (m / 2) * (1 + ‖θ‖ ^ 2) ^ (-((n : ℝ) + 1) / 2) := by
    rw [norm_smul, Circle.norm_coe, one_mul]
    have hθ : (1 + ‖θ‖ ^ 2) ^ (|m| / 2) * (1 + ‖θ‖ ^ 2) ^ (-(|m| + n + 1) / 2) =
        (1 + ‖θ‖ ^ 2) ^ (-((n : ℝ) + 1) / 2) := by
      rw [← Real.rpow_add (by positivity)]
      ring_nf
    calc ‖𝓕 (fun y ↦ (c i).coefficient (y, ξ + (2 * π) • θ)) θ‖
        ≤ max D 0 * (1 + ‖ξ + (2 * π) • θ‖ ^ 2) ^ (m / 2) *
            (1 + ‖θ‖ ^ 2) ^ (-(|m| + n + 1) / 2) :=
          (hD i θ _).trans (by gcongr; exact le_max_left _ _)
      _ ≤ max D 0 * (2 ^ (|m| / 2) * (2 * π) ^ |m| * (1 + ‖ξ‖ ^ 2) ^ (m / 2) *
            (1 + ‖θ‖ ^ 2) ^ (|m| / 2)) * (1 + ‖θ‖ ^ 2) ^ (-(|m| + n + 1) / 2) := by
          gcongr
          exact one_add_norm_add_smul_sq_rpow_le (by linarith [Real.two_le_pi]) m ξ θ
      _ = K * (1 + ‖ξ‖ ^ 2) ^ (m / 2) *
            ((1 + ‖θ‖ ^ 2) ^ (|m| / 2) * (1 + ‖θ‖ ^ 2) ^ (-(|m| + n + 1) / 2)) := by ring
      _ = _ := by rw [hθ]
  rw [coefficient_ofRight]
  refine (norm_integral_le_of_norm_le (integrable_one_add_norm_sq_rpow_neg_succ_div_two.const_mul
    (K * (1 + ‖ξ‖ ^ 2) ^ (m / 2))) (.of_forall hbound)).trans_eq ?_
  rw [integral_const_mul]
  ring

variable [CompleteSpace V] [CompleteSpace W]

/-- Applying the commutator with a coordinate function twice bounds
`(x - z)ⱼ² ‖cᵒ(x, ξ)‖` by the norms of the left symbols of `(y - z)ⱼ² c`, `∂_{ξⱼ} ((y - z)ⱼ c)`,
`(y - z)ⱼ ∂_{ξⱼ} c` and `∂_{ξⱼ}² c`. -/
private theorem sq_coordSub_mul_norm_coefficient_ofRight_le {c : Symbol n V W m}
    (hc : c.HasCompactSpatialSupport) (z : CoordinateSpace n) (j : Fin n)
    (x ξ : CoordinateSpace n) :
    ((x - z) j) ^ 2 * ‖(c.ofRight hc).coefficient (x, ξ)‖ ≤
      ‖(((coordSubSymbol z j).comp ((coordSubSymbol z j).comp c)).ofRight
          ((hc.comp_left _).comp_left _)).coefficient (x, ξ)‖ +
        ‖((frequencyDeriv j ((coordSubSymbol z j).comp c)).ofRight
          ((hc.comp_left _).frequencyDeriv j)).coefficient (x, ξ)‖ +
        ‖(((coordSubSymbol z j).comp (frequencyDeriv j c)).ofRight
          ((hc.frequencyDeriv j).comp_left _)).coefficient (x, ξ)‖ +
        ‖((frequencyDeriv j (frequencyDeriv j c)).ofRight
          ((hc.frequencyDeriv j).frequencyDeriv j)).coefficient (x, ξ)‖ := by
  set a : ℂ := ((x - z) j : ℂ)
  have e₁ := coordSub_smul_coefficient_ofRight hc z j x ξ
  have e₂ := coordSub_smul_coefficient_ofRight (hc.comp_left (coordSubSymbol z j)) z j x ξ
  have e₃ := coordSub_smul_coefficient_ofRight (hc.frequencyDeriv j) z j x ξ
  have hsq : a • a • (c.ofRight hc).coefficient (x, ξ) =
      (((coordSubSymbol z j).comp ((coordSubSymbol z j).comp c)).ofRight
          ((hc.comp_left _).comp_left _)).coefficient (x, ξ) +
        Complex.I • ((frequencyDeriv j ((coordSubSymbol z j).comp c)).ofRight
          ((hc.comp_left _).frequencyDeriv j)).coefficient (x, ξ) +
        Complex.I • (((coordSubSymbol z j).comp (frequencyDeriv j c)).ofRight
          ((hc.frequencyDeriv j).comp_left _)).coefficient (x, ξ) -
        ((frequencyDeriv j (frequencyDeriv j c)).ofRight
          ((hc.frequencyDeriv j).frequencyDeriv j)).coefficient (x, ξ) := by
    rw [e₁, smul_add, e₂, smul_comm a Complex.I, e₃, smul_add, smul_smul Complex.I Complex.I,
      Complex.I_mul_I, neg_one_smul]
    abel
  have hnorm : ‖a • a • (c.ofRight hc).coefficient (x, ξ)‖ =
      ((x - z) j) ^ 2 * ‖(c.ofRight hc).coefficient (x, ξ)‖ := by
    rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc, ← sq, sq_abs]
  rw [← hnorm, hsq]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans_eq ?_) ?_)) le_rfl)
  · rw [norm_smul, Complex.norm_I, one_mul]
  · rw [norm_smul, Complex.norm_I, one_mul]

/-- **Decay away from the centres.** If `c` is a ball family of order `m`, then the left symbol
`cᵢᵒ(x, ξ)` decays in the distance from `x` to the centre `zᵢ` faster than every power, uniformly
in `i`: `‖x - zᵢ‖ ^ (2N) ‖cᵢᵒ(x, ξ)‖ ≤ C ⟨ξ⟩ ^ m`. -/
private theorem IsBallFamily.exists_norm_sub_pow_mul_norm_ofRight_le (N : ℕ) :
    ∀ {m : ℝ} {c : ι → Symbol n V W m} (hc : IsBallFamily z r c), ∃ C, 0 ≤ C ∧ ∀ i x ξ,
      ‖x - z i‖ ^ (2 * N) *
        ‖((c i).ofRight (hc.hasCompactSpatialSupport i)).coefficient (x, ξ)‖ ≤
          C * (1 + ‖ξ‖ ^ 2) ^ (m / 2) := by
  induction N with
  | zero =>
    intro m c hc
    obtain ⟨C, hC⟩ := hc.exists_norm_ofRight_le
    refine ⟨max C 0, le_max_right _ _, fun i x ξ ↦ ?_⟩
    rw [mul_zero, pow_zero, one_mul]
    exact (hC i x ξ).trans (by gcongr; exact le_max_left _ _)
  | succ N ih =>
    intro m c hc
    have hc' (j : Fin n) := hc.comp_coordSubSymbol j
    have hc'' (j : Fin n) := hc.map_frequencyDeriv j
    choose A hA0 hA using fun j ↦ ih ((hc' j).comp_coordSubSymbol j)
    choose B hB0 hB using fun j ↦ ih ((hc' j).map_frequencyDeriv j)
    choose C hC0 hC using fun j ↦ ih ((hc'' j).comp_coordSubSymbol j)
    choose D hD0 hD using fun j ↦ ih ((hc'' j).map_frequencyDeriv j)
    refine ⟨∑ j, (A j + B j + C j + D j), Finset.sum_nonneg fun j _ ↦ by
      linarith [hA0 j, hB0 j, hC0 j, hD0 j], fun i x ξ ↦ ?_⟩
    set w := (1 + ‖ξ‖ ^ 2) ^ (m / 2)
    have hci := hc.hasCompactSpatialSupport i
    have hj (j : Fin n) : ‖x - z i‖ ^ (2 * N) * (((x - z i) j) ^ 2 *
        ‖((c i).ofRight hci).coefficient (x, ξ)‖) ≤ (A j + B j + C j + D j) * w := by
      have hA' := hA j i x ξ
      have hB' := hB j i x ξ
      have hC' := hC j i x ξ
      rw [show (0 + (0 + m)) / 2 = m / 2 by ring] at hA'
      have hwB : (1 + ‖ξ‖ ^ 2) ^ ((0 + m - 1) / 2) ≤ w :=
        rpow_weight_le_rpow_weight ξ (by linarith)
      have hwC : (1 + ‖ξ‖ ^ 2) ^ ((0 + (m - 1)) / 2) ≤ w :=
        rpow_weight_le_rpow_weight ξ (by linarith)
      have hwD : (1 + ‖ξ‖ ^ 2) ^ ((m - 1 - 1) / 2) ≤ w :=
        rpow_weight_le_rpow_weight ξ (by linarith)
      refine (mul_le_mul_of_nonneg_left (sq_coordSub_mul_norm_coefficient_ofRight_le hci (z i) j
        x ξ) (by positivity)).trans ?_
      rw [mul_add, mul_add, mul_add]
      exact (add_le_add (add_le_add (add_le_add hA'
        (hB'.trans (mul_le_mul_of_nonneg_left hwB (hB0 j))))
        (hC'.trans (mul_le_mul_of_nonneg_left hwC (hC0 j))))
        ((hD j i x ξ).trans (mul_le_mul_of_nonneg_left hwD (hD0 j)))).trans_eq (by ring)
    calc ‖x - z i‖ ^ (2 * (N + 1)) * ‖((c i).ofRight hci).coefficient (x, ξ)‖
        = ‖x - z i‖ ^ ENNReal.toReal 2 *
            (‖x - z i‖ ^ (2 * N) * ‖((c i).ofRight hci).coefficient (x, ξ)‖) := by
          rw [ENNReal.toReal_ofNat, Real.rpow_two]
          ring
      _ ≤ ∑ j, (A j + B j + C j + D j) * w :=
          PiLp.norm_rpow_mul_le_sum (x - z i) (by simp) fun j ↦ by
            rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
            exact (mul_left_comm _ _ _).trans_le (hj j)
      _ = _ := by rw [Finset.sum_mul]

/-- **Decay of the derivatives away from the centres.** Every mixed derivative
`∂ₓ^α ∂_ξ^β cᵢᵒ` satisfies `‖x - zᵢ‖ ^ (2N) ‖∂ₓ^α ∂_ξ^β cᵢᵒ(x, ξ)‖ ≤ C ⟨ξ⟩ ^ (m - |β|)`, uniformly
in `i`: it is the left symbol of the corresponding derivative of `cᵢ`. -/
private theorem IsBallFamily.exists_norm_sub_pow_mul_norm_mixedDeriv_ofRight_le (N : ℕ)
    (α β : List (Fin n)) :
    ∀ {m : ℝ} {c : ι → Symbol n V W m} (hc : IsBallFamily z r c), ∃ C, 0 ≤ C ∧ ∀ i x ξ,
      ‖x - z i‖ ^ (2 * N) *
        ‖mixedDeriv α β ((c i).ofRight (hc.hasCompactSpatialSupport i)).coefficient x ξ‖ ≤
          C * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2) := by
  obtain ⟨D, hD⟩ : ∃ D, α.length + β.length = D := ⟨_, rfl⟩
  induction D generalizing α β with
  | zero =>
    obtain ⟨rfl, rfl⟩ : α = [] ∧ β = [] := by simpa [List.length_eq_zero_iff] using hD
    intro m c hc
    simpa using IsBallFamily.exists_norm_sub_pow_mul_norm_ofRight_le N hc
  | succ D ih =>
    intro m c hc
    rcases List.eq_nil_or_concat' β with rfl | ⟨β', j, rfl⟩
    · rcases List.eq_nil_or_concat' α with rfl | ⟨α', j, rfl⟩
      · simp at hD
      · obtain ⟨C, hC0, hC⟩ := ih α' [] (by simpa using hD) (hc.map_spatialDeriv j)
        refine ⟨C, hC0, fun i x ξ ↦ ?_⟩
        rw [← mixedDeriv_spatialDeriv, spatialDeriv_ofRight]
        exact hC i x ξ
    · have hlen : α.length + β'.length = D := by
        simp only [List.length_append, List.length_singleton] at hD
        omega
      obtain ⟨C, hC0, hC⟩ := ih α β' hlen (hc.map_frequencyDeriv j)
      refine ⟨C, hC0, fun i x ξ ↦ ?_⟩
      rw [← mixedDeriv_frequencyDeriv, frequencyDeriv_ofRight, ← order_sub_one_sub_length]
      exact hC i x ξ

/-- The derivative estimates of `cᵢᵒ` with the weight `(1 + ‖x - zᵢ‖²) ^ (-n)` in the position. -/
private theorem IsBallFamily.exists_norm_mixedDeriv_ofRight_le {c : ι → Symbol n V W m}
    (hc : IsBallFamily z r c) (α β : List (Fin n)) :
    ∃ C, 0 ≤ C ∧ ∀ i x ξ,
      ‖mixedDeriv α β ((c i).ofRight (hc.hasCompactSpatialSupport i)).coefficient x ξ‖ ≤
        C * ((1 + ‖x - z i‖ ^ 2) ^ n)⁻¹ * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2) := by
  obtain ⟨C₀, hC₀0, hC₀⟩ := IsBallFamily.exists_norm_sub_pow_mul_norm_mixedDeriv_ofRight_le 0 α β hc
  obtain ⟨C₁, hC₁0, hC₁⟩ := IsBallFamily.exists_norm_sub_pow_mul_norm_mixedDeriv_ofRight_le n α β hc
  refine ⟨2 ^ (n - 1) * (C₀ + C₁), by positivity, fun i x ξ ↦ ?_⟩
  have h₀ := hC₀ i x ξ
  rw [mul_zero, pow_zero, one_mul] at h₀
  exact (Real.le_mul_one_add_sq_pow_inv ‖x - z i‖ (norm_nonneg _) h₀ (hC₁ i x ξ)).trans_eq
    (by ring)

end BallFamily

/-! ### The right quantization of a uniform symbol -/

section Uniform

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]

omit [CompleteSpace V] [CompleteSpace W] in
/-- The right quantization of `χ(y - j) c(y, ξ)` is the right quantization of `c` applied to
`χ(· - j) u`. -/
private theorem quantizeRightUniformCLM_latticeBump_comp {c : Symbol n V W m} (hc : c.IsUniform)
    (u : 𝓢(CoordinateSpace n, V)) (j : Fin n → ℤ) :
    quantizeRightUniformCLM _ ((isBallFamily_latticePiece hc).hasCompactSpatialSupport
      j).isUniform u =
      quantizeRightUniformCLM c hc (SchwartzMap.smulLeftCLM V
        (fun y ↦ latticeBump n (y - latticePoint j)) u) := by
  refine quantizeRightUniformCLM_eq_of_coefficient_apply_eq _ hc fun y ξ ↦ ?_
  simp [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_latticeBump_sub j),
    ContinuousLinearMap.map_smul_of_tower]

/-- The series `∑ⱼ cⱼᵒ` of the left symbols of the lattice pieces of `c` converges to a symbol of
order `m` with estimates uniform in the position, whose quantization is `Op_R(c)`. -/
private theorem IsUniform.exists_hasSum_ofRight_latticePiece {c : Symbol n V W m}
    (hc : c.IsUniform) :
    ∃ (b : Symbol n V W m) (hb : b.IsUniform),
      (∀ q, HasSum (fun j ↦ (ofRight _
        ((isBallFamily_latticePiece hc).hasCompactSpatialSupport j)).coefficient q)
          (b.coefficient q)) ∧
      quantizeRightUniformCLM c hc = quantizeUniformCLM b hb := by
  have hfam := isBallFamily_latticePiece hc
  set F : (Fin n → ℤ) → Symbol n V W m := fun j ↦
    ofRight _ (hfam.hasCompactSpatialSupport j)
  set w : (Fin n → ℤ) → CoordinateSpace n → ℝ := fun j x ↦
    ((1 + ‖x - latticePoint j‖ ^ 2) ^ n)⁻¹
  obtain ⟨b, hb, hbsum⟩ := exists_isUniform_hasSum_coefficient F w (fun _ _ ↦ by positivity)
    exists_summable_forall_one_add_norm_sub_latticePoint_sq_pow_inv_le
    tsum_one_add_norm_sub_latticePoint_sq_pow_inv_le
    (hfam.exists_norm_mixedDeriv_ofRight_le)
  refine ⟨b, hb, hbsum, ?_⟩
  ext u x
  rw [quantizeUniformCLM_apply]
  -- Both sides are the sum of the series `∑ⱼ Op(cⱼᵒ) u (x) = ∑ⱼ Op_R(c) (χ(· - j) u) (x)`.
  obtain ⟨C, -, hC⟩ := hfam.exists_norm_mixedDeriv_ofRight_le [] []
  simp only [mixedDeriv_nil_nil, List.length_nil, CharP.cast_eq_zero, sub_zero] at hC
  refine ((hasSum_quantizeSchwartzValue_of_hasSum_coefficient hbsum
    (summable_one_add_norm_sub_latticePoint_sq_pow_inv x) (hC · x) u).unique ?_).symm
  have hF (j : Fin n → ℤ) : quantizeSchwartzValue (F j).coefficient u x =
      quantizeRightUniformCLM c hc (SchwartzMap.smulLeftCLM V
        (fun y ↦ latticeBump n (y - latticePoint j)) u) x := by
    rw [← quantizeRightUniformCLM_latticeBump_comp hc u j,
      quantizeRightUniformCLM_eq_quantizeUniformCLM_ofRight, quantizeUniformCLM_apply]
  simp only [hF]
  -- The lattice partition of unity converges in Schwartz space, on which `Op_R(c)` is continuous.
  have h := (SchwartzMap.hasSum_smulLeftCLM_latticeBump_sub (F := V) u).mapL
    ((BoundedContinuousFunction.evalCLM ℂ x) ∘L
      (SchwartzMap.toBoundedContinuousFunctionCLM ℂ (CoordinateSpace n) W) ∘L
        quantizeRightUniformCLM c hc)
  simp only [ContinuousLinearMap.comp_apply, BoundedContinuousFunction.evalCLM_apply,
    SchwartzMap.toBoundedContinuousFunctionCLM_apply] at h
  exact h

/-- **The right quantization of a uniform symbol is a left quantization.** If `c` is a symbol of
order `m` whose estimates hold uniformly in the position, then its right quantization `Op_R(c)` is
the quantization of a symbol of order `m` whose estimates hold uniformly in the position. No
compact spatial support is assumed. The symbol is unique
(`TauCeti.Symbol.quantizeSchwartzValue_injective`); when `c` has compact spatial support it is
`c.ofRight`. -/
theorem IsUniform.exists_quantizeRightUniformCLM_eq {c : Symbol n V W m} (hc : c.IsUniform) :
    ∃ (b : Symbol n V W m) (hb : b.IsUniform),
      quantizeRightUniformCLM c hc = quantizeUniformCLM b hb :=
  let ⟨b, hb, _, h⟩ := hc.exists_hasSum_ofRight_latticePiece
  ⟨b, hb, h⟩

end Uniform

/-! ### The adjoint of a uniform symbol -/

section Adjoint

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

open ContinuousLinearMap (adjointRealCLM adjointRealCLM_apply)

section BallFamily

variable {ι : Type*} {z : ι → CoordinateSpace n} {r : ℝ} {c : ι → Symbol n V W m}

/-- Away from the closed ball of a member of a ball family, the remainders of the adjoint expansion
are the adjoint symbol itself, with all their derivatives: the terms of the expansion only involve
the member near the position, where it vanishes. -/
private theorem IsBallFamily.mixedDeriv_adjointRemainder_eq (hc : IsBallFamily z r c) (N : ℕ)
    (α β : List (Fin n)) {i : ι} {x : CoordinateSpace n} (hx : r < dist x (z i))
    (ξ : CoordinateSpace n) :
    mixedDeriv α β ((c i).adjointRemainder (hc.hasCompactSpatialSupport i) N).coefficient x ξ =
      mixedDeriv α β (adjoint (c i) (hc.hasCompactSpatialSupport i)).coefficient x ξ := by
  refine mixedDeriv_congr_of_eventually ?_ α β ξ
  filter_upwards [(isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds hx]
    with y hy η
  rw [coefficient_adjointRemainder, Pi.sub_apply, Finset.sum_apply, sub_eq_self]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have h0 := mixedDeriv_eq_zero_of_eventually (hc.eventually_eq_zero i (x := y) hy)
  simp [coefficient_adjointTerm, h0]

/-- The remainder estimates of the adjoint expansion hold uniformly over a ball family: every mixed
derivative of `cᵢ* - ∑_{k < N} adjointTerm cᵢ k` is bounded by `C ⟨ξ⟩ ^ (m - N - |β|)`, with `C`
independent of `i` and the position. -/
private theorem IsBallFamily.exists_norm_mixedDeriv_adjointRemainder_le_rpow
    (hc : IsBallFamily z r c) (N : ℕ) (α β : List (Fin n)) :
    ∃ C, 0 ≤ C ∧ ∀ i x ξ,
      ‖mixedDeriv α β ((c i).adjointRemainder (hc.hasCompactSpatialSupport i) N).coefficient x ξ‖ ≤
        C * (1 + ‖ξ‖ ^ 2) ^ ((m - N - β.length) / 2) := by
  obtain ⟨s, C, hC0, hC⟩ := exists_norm_mixedDeriv_adjointRemainder_le_sum_seminorm (V := V)
    (W := W) (m := m) r N α β
  choose D hD using hc.exists_norm_mixedDeriv_le
  refine ⟨C * ∑ p ∈ s, max (D p.1 p.2) 0, mul_nonneg hC0 (Finset.sum_nonneg fun _ _ ↦
    le_max_right _ _), fun i x ξ ↦ ?_⟩
  refine (hC ⟨closedBall (z i) r, isCompact_closedBall _ _⟩ (z i) subset_rfl (c i)
    (hc.hasCompactSpatialSupport i) (fun y hy η ↦ hc.coefficient_eq_zero i y η
      (not_le.1 fun h ↦ hy (mem_closedBall.2 h))) x ξ).trans ?_
  gcongr with p
  exact seminorm_le_bound _ _ _ _ (le_max_right _ _) fun y _ η ↦
    (hD p.1 p.2 i y η).trans (by gcongr; exact le_max_left _ _)

/-- **The remainders decay away from the centres.** For a ball family `c` of order `m`, every mixed
derivative `∂ₓ^α ∂_ξ^β` of the remainder `cᵢ* - ∑_{k < N} adjointTerm cᵢ k` is bounded by
`C (1 + ‖x - zᵢ‖²) ^ (-n) ⟨ξ⟩ ^ (m - N - |β|)`, with `C` independent of `i`. -/
private theorem IsBallFamily.exists_norm_mixedDeriv_adjointRemainder_le (hc : IsBallFamily z r c)
    (N : ℕ) (α β : List (Fin n)) :
    ∃ C, 0 ≤ C ∧ ∀ i x ξ,
      ‖mixedDeriv α β ((c i).adjointRemainder (hc.hasCompactSpatialSupport i) N).coefficient x ξ‖ ≤
        C * ((1 + ‖x - z i‖ ^ 2) ^ n)⁻¹ * (1 + ‖ξ‖ ^ 2) ^ ((m - N - β.length) / 2) := by
  obtain ⟨D, -, hD⟩ := IsBallFamily.exists_norm_sub_pow_mul_norm_mixedDeriv_ofRight_le (2 * n) α β
    (hc.map adjointRealCLM)
  obtain ⟨B, -, hB⟩ := hc.exists_norm_mixedDeriv_adjointRemainder_le_rpow (2 * N) α β
  refine exists_norm_le_mul_one_add_sq_pow_inv_of_lt N β.length
    (hc.exists_norm_mixedDeriv_adjointRemainder_le_rpow N α β) ⟨D, fun i x ξ _ ↦ ?_⟩
    ⟨B, fun i x ξ hx ↦ by
      rw [← hc.mixedDeriv_adjointRemainder_eq (2 * N) α β hx ξ]
      exact hB i x ξ⟩
    fun _ _ ξ hx ↦ hc.mixedDeriv_adjointRemainder_eq N α β hx ξ
  simpa only [adjoint_eq_ofRight] using hD i x ξ

end BallFamily

/-- The terms of the adjoint expansion of the lattice pieces of `a` sum to the terms for `a`, since
the derivatives of the pieces sum to those of `a`. -/
private theorem hasSum_coefficient_adjointTerm_latticePiece (a : Symbol n V W m) (k : ℕ)
    (q : CoordinateSpace n × CoordinateSpace n) :
    HasSum (fun j ↦ ((a.latticePiece j).adjointTerm k).coefficient q)
      ((a.adjointTerm k).coefficient q) := by
  obtain ⟨x, ξ⟩ := q
  simp only [coefficient_adjointTerm, ← adjointRealCLM_apply]
  exact (hasSum_sum fun w _ ↦ (hasSum_mixedDeriv_latticePiece a (List.ofFn w)
    (List.ofFn w) x ξ).mapL adjointRealCLM).const_smul _

/-- The uniform symbol `b` whose quantization is the formal adjoint of `Op(a)`, minus the first `N`
terms of its expansion, is the sum of the remainders of the lattice pieces of `a`. -/
private theorem IsUniform.hasSum_coefficient_adjointRemainder_latticePiece {a : Symbol n V W m}
    (ha : a.IsUniform) {b : Symbol n W V m} (hb : b.IsUniform)
    (h : ∀ (u : 𝓢(CoordinateSpace n, V)) (v : 𝓢(CoordinateSpace n, W)), HasCompactSupport u →
      HasCompactSupport v →
        ∫ x, inner ℂ (quantizeUniformCLM a ha u x) (v x) =
          ∫ x, inner ℂ (u x) (quantizeUniformCLM b hb v x)) (N : ℕ)
    (q : CoordinateSpace n × CoordinateSpace n) :
    HasSum (fun j ↦ (adjointRemainder (a.latticePiece j)
      ((isBallFamily_latticePiece ha).hasCompactSpatialSupport j) N).coefficient q)
      ((b.coefficient - ∑ k ∈ Finset.range N, (a.adjointTerm k).coefficient) q) := by
  have hfam := isBallFamily_latticePiece ha
  obtain ⟨b', hb', hbsum, hbq⟩ := (ha.map adjointRealCLM).exists_hasSum_ofRight_latticePiece
  -- By uniqueness of symbols, `b` is the sum `b'` of the adjoint symbols of the lattice pieces.
  obtain rfl : b = b' := quantizeSchwartzValue_injective <| funext fun u ↦ funext fun x ↦ by
    simpa only [quantizeUniformCLM_apply] using congrArg (fun T ↦ T u x)
      ((eq_quantizeRightUniformCLM_of_forall_integral_inner_eq ha h).trans hbq)
  have hpiece (j : Fin n → ℤ) : adjoint _ (hfam.hasCompactSpatialSupport j) = ofRight _
      ((isBallFamily_latticePiece (ha.map adjointRealCLM)).hasCompactSpatialSupport j) := by
    rw [adjoint_eq_ofRight]
    congr 1
    exact map_latticePiece _ a j
  simp only [coefficient_adjointRemainder, hpiece, Pi.sub_apply, Finset.sum_apply]
  exact (hbsum q).sub (hasSum_sum fun k _ ↦ hasSum_coefficient_adjointTerm_latticePiece a k q)

/-- **The asymptotic expansion of the adjoint of a uniform symbol.** Let `a` be a symbol of order
`m` whose estimates hold uniformly in the position, with values in operators between complex Hilbert
spaces, and let `b` be the uniform symbol of order `m` whose quantization is the formal adjoint of
`Op(a)` (`TauCeti.Symbol.IsUniform.exists_integral_inner_quantizeUniformCLM_eq`); it is enough to
test this on compactly supported Schwartz functions. Then `b ∼ ∑ₖ adjointTerm a k` in the uniform
symbol classes: for every `N`, the remainder `b - ∑_{k < N} adjointTerm a k` is a symbol of order
`m - N` whose estimates hold uniformly in the position. No compact spatial support is assumed; with
compact spatial support of `a`, `b` is the adjoint symbol `a*` and this is
`TauCeti.Symbol.isUniform_adjointRemainder`. -/
theorem IsUniform.isUniformAsymptoticSum_adjointTerm_of_forall_integral_inner_eq
    {a : Symbol n V W m} (ha : a.IsUniform) {b : Symbol n W V m} (hb : b.IsUniform)
    (h : ∀ (u : 𝓢(CoordinateSpace n, V)) (v : 𝓢(CoordinateSpace n, W)), HasCompactSupport u →
      HasCompactSupport v →
        ∫ x, inner ℂ (quantizeUniformCLM a ha u x) (v x) =
          ∫ x, inner ℂ (u x) (quantizeUniformCLM b hb v x)) :
    IsUniformAsymptoticSum (m := fun k : ℕ ↦ m - k) (Symbol.inclusion (by simp) b)
      a.adjointTerm := by
  have hfam := isBallFamily_latticePiece ha
  refine isUniformAsymptoticSum_iff.2 fun N ↦ ?_
  -- The remainders of the pieces decay away from their lattice points, so their series converges
  -- to a uniform symbol of order `m - N`.
  obtain ⟨r, hr, hrsum⟩ := exists_isUniform_hasSum_coefficient
    (fun j ↦ adjointRemainder _ (hfam.hasCompactSpatialSupport j) N)
    (fun j x ↦ ((1 + ‖x - latticePoint j‖ ^ 2) ^ n)⁻¹) (fun _ _ ↦ by positivity)
    exists_summable_forall_one_add_norm_sub_latticePoint_sq_pow_inv_le
    tsum_one_add_norm_sub_latticePoint_sq_pow_inv_le
    (hfam.exists_norm_mixedDeriv_adjointRemainder_le N)
  refine ⟨r, hr, funext fun q ↦ ?_⟩
  simpa using (ha.hasSum_coefficient_adjointRemainder_latticePiece hb h N q).unique (hrsum q)

/-- **The remainders of the adjoint expansion on bounded families.** Let `aᵢ` be symbols of order
`m` whose estimates hold with constants independent of the position and of `i`, and let `bᵢ` be the
uniform symbols of order `m` whose quantizations are the formal adjoints of the `Op(aᵢ)`, tested on
compactly supported Schwartz functions. Then, for every `N`, the estimates of order `m - N` of the
remainders `bᵢ - ∑_{k < N} adjointTerm aᵢ k` hold with constants independent of the position and
of `i`. -/
theorem exists_forall_norm_mixedDeriv_sub_sum_adjointTerm_le {ι : Type*} {a : ι → Symbol n V W m}
    (ha : ∀ i, (a i).IsUniform)
    (hbd : ∀ α β : List (Fin n), ∃ C, ∀ i x ξ,
      ‖mixedDeriv α β (a i).coefficient x ξ‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2))
    {b : ι → Symbol n W V m} (hb : ∀ i, (b i).IsUniform)
    (h : ∀ i (u : 𝓢(CoordinateSpace n, V)) (v : 𝓢(CoordinateSpace n, W)), HasCompactSupport u →
      HasCompactSupport v →
        ∫ x, inner ℂ (quantizeUniformCLM (a i) (ha i) u x) (v x) =
          ∫ x, inner ℂ (u x) (quantizeUniformCLM (b i) (hb i) v x)) (N : ℕ) (α β : List (Fin n)) :
    ∃ C, ∀ i x ξ, ‖mixedDeriv α β
      ((b i).coefficient - ∑ k ∈ Finset.range N, ((a i).adjointTerm k).coefficient) x ξ‖ ≤
        C * (1 + ‖ξ‖ ^ 2) ^ ((m - N - β.length) / 2) := by
  have hfam := isBallFamily_latticePiece_of_forall_exists_le hbd
  have hle := hfam.exists_norm_mixedDeriv_adjointRemainder_le N
  obtain ⟨C, hC0, hC⟩ := hle α β
  exact ⟨_, fun i ↦ norm_mixedDeriv_le_of_hasSum_coefficient
    (fun j ↦ adjointRemainder _ (hfam.hasCompactSpatialSupport (i, j)) N)
    (fun j x ↦ ((1 + ‖x - latticePoint j‖ ^ 2) ^ n)⁻¹) (fun _ _ ↦ by positivity)
    exists_summable_forall_one_add_norm_sub_latticePoint_sq_pow_inv_le
    tsum_one_add_norm_sub_latticePoint_sq_pow_inv_le
    (fun α β ↦ (hle α β).imp fun _ hD ↦ ⟨hD.1, fun j ↦ hD.2 (i, j)⟩)
    ((ha i).hasSum_coefficient_adjointRemainder_latticePiece (hb i) (h i) N) hC0
    fun j ↦ hC (i, j)⟩

/-- **Adjoints of uniform symbols.** For a symbol `a` of order `m` whose estimates hold uniformly
in the position, with values in operators between complex Hilbert spaces, the formal adjoint of
its quantization is the quantization of a symbol `b` of order `m` whose estimates hold uniformly in
the position: `∫ ⟪Op(a) u, v⟫ = ∫ ⟪u, Op(b) v⟫` for all Schwartz functions `u` and `v`. No compact
spatial support is assumed. When `a` has compact spatial support, `b` is the adjoint symbol
`TauCeti.Symbol.adjoint`. The symbol `b` has the asymptotic expansion `∑ₖ adjointTerm a k`
(`TauCeti.Symbol.IsUniform.isUniformAsymptoticSum_adjointTerm_of_forall_integral_inner_eq`). -/
theorem IsUniform.exists_integral_inner_quantizeUniformCLM_eq {a : Symbol n V W m}
    (ha : a.IsUniform) :
    ∃ (b : Symbol n W V m) (hb : b.IsUniform), ∀ (u : 𝓢(CoordinateSpace n, V))
      (v : 𝓢(CoordinateSpace n, W)),
        ∫ x, inner ℂ (quantizeUniformCLM a ha u x) (v x) =
          ∫ x, inner ℂ (u x) (quantizeUniformCLM b hb v x) := by
  obtain ⟨b, hb, hbq⟩ :=
    (ha.map ContinuousLinearMap.adjointRealCLM).exists_quantizeRightUniformCLM_eq
  exact ⟨b, hb, fun u v ↦ by rw [integral_inner_quantizeUniformCLM, hbq]⟩

/-- **The leading term of the adjoint.** For a uniform symbol `a` of order `m`, the uniform symbol
`b` whose quantization is the formal adjoint of `Op(a)`, tested on compactly supported Schwartz
functions, is the pointwise adjoint `a†` up to a symbol of order `m - 1` whose estimates hold
uniformly in the position. -/
theorem IsUniform.exists_isUniform_eq_map_adjointRealCLM_add_of_forall_integral_inner_eq
    {a : Symbol n V W m} (ha : a.IsUniform) {b : Symbol n W V m} (hb : b.IsUniform)
    (h : ∀ (u : 𝓢(CoordinateSpace n, V)) (v : 𝓢(CoordinateSpace n, W)), HasCompactSupport u →
      HasCompactSupport v →
        ∫ x, inner ℂ (quantizeUniformCLM a ha u x) (v x) =
          ∫ x, inner ℂ (u x) (quantizeUniformCLM b hb v x)) :
    ∃ r : Symbol n W V (m - 1), r.IsUniform ∧
      b = a.map adjointRealCLM + Symbol.inclusion (by linarith) r := by
  obtain ⟨r, hr, hbr⟩ := isUniformAsymptoticSum_iff.1
    (ha.isUniformAsymptoticSum_adjointTerm_of_forall_integral_inner_eq hb h) 1
  refine ⟨Symbol.inclusion (by simp) r, hr.inclusion _, ?_⟩
  ext1
  rw [coefficient_add, coefficient_inclusion, coefficient_inclusion, ← hbr]
  funext q
  simp [adjointRealCLM_apply]

end Adjoint

end Symbol

end TauCeti
