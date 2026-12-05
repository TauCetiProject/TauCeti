/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.CalderonVaillancourt
public import TauCeti.Analysis.Pseudodifferential.SchwartzMapping
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The bounded extension of uniform symbols of order zero to `L²`

Let `a` be a symbol of order `0` on `ℝⁿ` whose estimates
`‖∂_x^α ∂_ξ^β a(x, ξ)‖ ≤ C_{α,β} ⟨ξ⟩^(-|β|)` hold with constants independent of the position `x`
(`TauCeti.Symbol.IsUniform`). By the Calderón–Vaillancourt theorem
(`TauCeti.Symbol.exists_quantizeUniformOrderZeroLp`,
`TauCeti.Symbol.exists_quantizeUniformOrderZero`) its Kohn–Nirenberg quantization `Op(a)`
extends to a bounded operator on `L²` when the coefficient spaces are complex Hilbert spaces or
finite-dimensional. This file records the resulting `L²` estimate on Schwartz functions and names
the extension, as an operator on the Bessel-potential space `H^0 = L²`, so that it can be compared
across symbols. The extension is defined for normed coefficient spaces; its API assumes the `L²`
estimate on Schwartz functions.

## Main declarations

* `TauCeti.Symbol.IsUniform.exists_eLpNorm_quantizeSchwartzValue_le`,
  `TauCeti.Symbol.IsUniform.exists_eLpNorm_quantizeSchwartzValue_le_of_finiteDimensional`: there is
  a constant `C` with `‖Op(a) u‖_{L²} ≤ C ‖u‖_{L²}` for every Schwartz function `u`.
* `TauCeti.Symbol.quantizeUniformOrderZero`: the bounded extension `H^0(ℝⁿ; V) → H^0(ℝⁿ; W)`,
  with `TauCeti.Symbol.toDistr_quantizeUniformOrderZero_toBesselPotentialSpaceCLM_apply`
  identifying its values on Schwartz functions, its norm bound
  `TauCeti.Symbol.norm_quantizeUniformOrderZero_le` and its linearity in the symbol.
* `TauCeti.Symbol.exists_forall_norm_quantizeUniformOrderZero_le`,
  `TauCeti.Symbol.exists_forall_norm_quantizeUniformOrderZero_le_of_finiteDimensional`:
  `‖Op(a)‖ ≤ K C` for a constant `K` independent of `a`, whenever the derivatives of `a` of order
  at most `4n` in the position and in the frequency are bounded by `C`.
* `TauCeti.Symbol.tendsto_quantizeUniformOrderZero_of_exists_forall`: consequently `Op(a)` depends
  continuously in operator norm on the symbol, for uniform convergence of these finitely many
  derivatives, given such a bound on Schwartz functions. For complex Hilbert or finite-dimensional
  coefficient spaces this is `TauCeti.Symbol.tendsto_quantizeUniformOrderZero` and
  `TauCeti.Symbol.tendsto_quantizeUniformOrderZero_of_finiteDimensional`.
-/

public section

noncomputable section

open MeasureTheory Filter
open scoped ENNReal SchwartzMap BesselPotentialSpace Topology

namespace TauCeti

namespace Symbol

section NormedSpace

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W] {a : Symbol n V W 0}

/-- A Calderón–Vaillancourt estimate with finitely many seminorms gives an `L²` estimate on
Schwartz functions for each uniform symbol of order `0`. -/
private theorem IsUniform.exists_eLpNorm_quantizeSchwartzValue_le_of_exists_forall
    (hK : ∃ K, 0 ≤ K ∧ ∀ (a : Symbol n V W 0) {C : ℝ}, (∀ p ≤ 4 * n, ∀ x ξ,
      ‖iteratedFDeriv ℝ p (fun y ↦ a.coefficient (y, ξ)) x‖ ≤ C ∧
        ‖iteratedFDeriv ℝ p (fun η ↦ a.coefficient (x, η)) ξ‖ ≤ C) →
      ∀ u : 𝓢(CoordinateSpace n, V), eLpNorm (quantizeSchwartzValue a.coefficient u) 2 volume ≤
        ENNReal.ofReal (K * C) * eLpNorm u 2 volume)
    (ha : a.IsUniform) :
    ∃ C, 0 ≤ C ∧ ∀ u : 𝓢(CoordinateSpace n, V),
      eLpNorm (quantizeSchwartzValue a.coefficient u) 2 volume ≤
        ENNReal.ofReal C * eLpNorm u 2 volume := by
  obtain ⟨K, hK0, hK⟩ := hK
  obtain ⟨C, hC⟩ := ha.exists_norm_iteratedFDeriv_le le_rfl (4 * n)
  exact ⟨K * C, mul_nonneg hK0 ((norm_nonneg _).trans (hC 0 (Nat.zero_le _) 0 0).1), hK a hC⟩

end NormedSpace

section InnerProductSpace

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {a : Symbol n V W 0}

/-- **`L²` boundedness of uniform symbols of order zero.** For a symbol `a` of order `0` between
complex Hilbert spaces whose estimates are uniform in the position, there is a constant `C` with
`‖Op(a) u‖_{L²} ≤ C ‖u‖_{L²}` for every Schwartz function `u`. -/
theorem IsUniform.exists_eLpNorm_quantizeSchwartzValue_le (ha : a.IsUniform) :
    ∃ C, 0 ≤ C ∧ ∀ u : 𝓢(CoordinateSpace n, V),
      eLpNorm (quantizeSchwartzValue a.coefficient u) 2 volume ≤
        ENNReal.ofReal C * eLpNorm u 2 volume :=
  ha.exists_eLpNorm_quantizeSchwartzValue_le_of_exists_forall
    exists_forall_eLpNorm_quantizeSchwartzValue_le

end InnerProductSpace

section FiniteDimensional

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] {a : Symbol n V W 0}

/-- **`L²` boundedness of uniform symbols of order zero** for finite-dimensional coefficient
spaces: there is a constant `C` with `‖Op(a) u‖_{L²} ≤ C ‖u‖_{L²}` for every Schwartz
function `u`. -/
theorem IsUniform.exists_eLpNorm_quantizeSchwartzValue_le_of_finiteDimensional (ha : a.IsUniform) :
    ∃ C, 0 ≤ C ∧ ∀ u : 𝓢(CoordinateSpace n, V),
      eLpNorm (quantizeSchwartzValue a.coefficient u) 2 volume ≤
        ENNReal.ofReal C * eLpNorm u 2 volume :=
  ha.exists_eLpNorm_quantizeSchwartzValue_le_of_exists_forall
    exists_forall_eLpNorm_quantizeSchwartzValue_le_of_finiteDimensional

end FiniteDimensional

section Extension

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W] {a : Symbol n V W 0}

/-- An `L²` estimate for `Op(a)` on Schwartz functions, in `H^0` norms. -/
private theorem norm_toBesselPotentialSpaceCLM_quantizeUniformCLM_le (ha : a.IsUniform) {C : ℝ}
    (hC0 : 0 ≤ C)
    (hC : ∀ u : 𝓢(CoordinateSpace n, V), eLpNorm (quantizeSchwartzValue a.coefficient u) 2 volume ≤
      ENNReal.ofReal C * eLpNorm u 2 volume) (u : 𝓢(CoordinateSpace n, V)) :
    ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 (quantizeUniformCLM a ha u)‖ ≤
      C * ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 u‖ := by
  rw [SchwartzMap.norm_toBesselPotentialSpaceCLM_zero,
    SchwartzMap.norm_toBesselPotentialSpaceCLM_zero, coe_quantizeUniformCLM,
    ← ENNReal.toReal_ofReal hC0, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (u.memLp 2 two_ne_zero).eLpNorm_ne_top) (hC u)

/-- **The bounded extension of `Op(a)` to `L²`**, for a uniform symbol `a` of order `0`, as an
operator on the Bessel-potential space `H^0 = L²`. When `Op(a)` satisfies an `L²` estimate on
Schwartz functions (for instance for complex Hilbert spaces,
`TauCeti.Symbol.IsUniform.exists_eLpNorm_quantizeSchwartzValue_le`, or finite-dimensional ones,
`TauCeti.Symbol.IsUniform.exists_eLpNorm_quantizeSchwartzValue_le_of_finiteDimensional`), it
extends the quantization of Schwartz functions
(`TauCeti.Symbol.toDistr_quantizeUniformOrderZero_toBesselPotentialSpaceCLM_apply`), and it is the
unique continuous linear map with this property (`BesselPotentialSpace.continuousLinearMap_ext`).
Without such an estimate it is `0`. -/
def quantizeUniformOrderZero (a : Symbol n V W 0) (ha : a.IsUniform) :
    H^{0}(CoordinateSpace n, V) →L[ℂ] H^{0}(CoordinateSpace n, W) :=
  ((SchwartzMap.toBesselPotentialSpaceCLM (E := CoordinateSpace n) (F := W) 0 2).comp
      (quantizeUniformCLM a ha)).toLinearMap.extendOfNorm
    (SchwartzMap.toBesselPotentialSpaceCLM (E := CoordinateSpace n) (F := V) 0 2).toLinearMap

/-- On Schwartz functions, the bounded extension of `Op(a)` is `Op(a)`, given an `H^0` bound. -/
private theorem quantizeUniformOrderZero_toBesselPotentialSpaceCLM_of_norm_le (ha : a.IsUniform)
    (hC : ∃ C, ∀ u : 𝓢(CoordinateSpace n, V),
      ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 (quantizeUniformCLM a ha u)‖ ≤
        C * ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 u‖)
    (u : 𝓢(CoordinateSpace n, V)) :
    a.quantizeUniformOrderZero ha (SchwartzMap.toBesselPotentialSpaceCLM 0 2 u) =
      SchwartzMap.toBesselPotentialSpaceCLM 0 2 (quantizeUniformCLM a ha u) :=
  LinearMap.extendOfNorm_eq
    (SchwartzMap.denseRange_toBesselPotentialSpaceCLM (p := 2) 0 ENNReal.ofNat_ne_top) hC u

/-- An `L²` estimate for `Op(a)` on Schwartz functions gives one in `H^0` norms. -/
private theorem exists_norm_toBesselPotentialSpaceCLM_quantizeUniformCLM_le (ha : a.IsUniform)
    (hC : ∃ C, 0 ≤ C ∧ ∀ u : 𝓢(CoordinateSpace n, V),
      eLpNorm (quantizeSchwartzValue a.coefficient u) 2 volume ≤
        ENNReal.ofReal C * eLpNorm u 2 volume) :
    ∃ C, ∀ u : 𝓢(CoordinateSpace n, V),
      ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 (quantizeUniformCLM a ha u)‖ ≤
        C * ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 u‖ :=
  let ⟨C, hC0, hC⟩ := hC
  ⟨C, norm_toBesselPotentialSpaceCLM_quantizeUniformCLM_le ha hC0 hC⟩

/-- On Schwartz functions, the bounded extension of `Op(a)` is `Op(a)`, provided `Op(a)` satisfies
an `L²` estimate on Schwartz functions. -/
@[simp]
theorem quantizeUniformOrderZero_toBesselPotentialSpaceCLM (ha : a.IsUniform)
    (hC : ∃ C, 0 ≤ C ∧ ∀ u : 𝓢(CoordinateSpace n, V),
      eLpNorm (quantizeSchwartzValue a.coefficient u) 2 volume ≤
        ENNReal.ofReal C * eLpNorm u 2 volume)
    (u : 𝓢(CoordinateSpace n, V)) :
    a.quantizeUniformOrderZero ha (SchwartzMap.toBesselPotentialSpaceCLM 0 2 u) =
      SchwartzMap.toBesselPotentialSpaceCLM 0 2 (quantizeUniformCLM a ha u) :=
  quantizeUniformOrderZero_toBesselPotentialSpaceCLM_of_norm_le ha
    (exists_norm_toBesselPotentialSpaceCLM_quantizeUniformCLM_le ha hC) u

/-- On a Schwartz function `u`, the bounded extension of `Op(a)` to `H^0` gives the tempered
distribution of the function `Op(a) u = quantizeSchwartzValue a.coefficient u`, provided `Op(a)`
satisfies an `L²` estimate on Schwartz functions. -/
theorem toDistr_quantizeUniformOrderZero_toBesselPotentialSpaceCLM_apply (ha : a.IsUniform)
    (hC : ∃ C, 0 ≤ C ∧ ∀ u : 𝓢(CoordinateSpace n, V),
      eLpNorm (quantizeSchwartzValue a.coefficient u) 2 volume ≤
        ENNReal.ofReal C * eLpNorm u 2 volume)
    (u : 𝓢(CoordinateSpace n, V)) (φ : 𝓢(CoordinateSpace n, ℂ)) :
    (a.quantizeUniformOrderZero ha (SchwartzMap.toBesselPotentialSpaceCLM 0 2 u)).toDistr φ =
      ∫ x, φ x • quantizeSchwartzValue a.coefficient u x := by
  rw [quantizeUniformOrderZero_toBesselPotentialSpaceCLM ha hC,
    SchwartzMap.toDistr_toBesselPotentialSpaceCLM, SchwartzMap.coe_apply, coe_quantizeUniformCLM]

/-- The operator norm of the bounded extension of `Op(a)` is at most any constant of the `L²`
estimate on Schwartz functions. -/
theorem norm_quantizeUniformOrderZero_le (ha : a.IsUniform) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ u : 𝓢(CoordinateSpace n, V), eLpNorm (quantizeSchwartzValue a.coefficient u) 2 volume ≤
      ENNReal.ofReal C * eLpNorm u 2 volume) :
    ‖a.quantizeUniformOrderZero ha‖ ≤ C :=
  LinearMap.opNorm_extendOfNorm_le
    (SchwartzMap.denseRange_toBesselPotentialSpaceCLM (p := 2) 0 ENNReal.ofNat_ne_top) hC0
    (norm_toBesselPotentialSpaceCLM_quantizeUniformCLM_le ha hC0 hC)

/-- The bounded extension of `Op(a)` is additive in the symbol, for symbols satisfying `L²`
estimates on Schwartz functions. -/
theorem quantizeUniformOrderZero_add {b : Symbol n V W 0} (ha : a.IsUniform) (hb : b.IsUniform)
    (hCa : ∃ C, 0 ≤ C ∧ ∀ u : 𝓢(CoordinateSpace n, V),
      eLpNorm (quantizeSchwartzValue a.coefficient u) 2 volume ≤
        ENNReal.ofReal C * eLpNorm u 2 volume)
    (hCb : ∃ C, 0 ≤ C ∧ ∀ u : 𝓢(CoordinateSpace n, V),
      eLpNorm (quantizeSchwartzValue b.coefficient u) 2 volume ≤
        ENNReal.ofReal C * eLpNorm u 2 volume) :
    (a + b).quantizeUniformOrderZero (ha.add hb) =
      a.quantizeUniformOrderZero ha + b.quantizeUniformOrderZero hb := by
  obtain ⟨Ca, hCa⟩ := exists_norm_toBesselPotentialSpaceCLM_quantizeUniformCLM_le ha hCa
  obtain ⟨Cb, hCb⟩ := exists_norm_toBesselPotentialSpaceCLM_quantizeUniformCLM_le hb hCb
  have hCab : ∃ C, ∀ u : 𝓢(CoordinateSpace n, V),
      ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 (quantizeUniformCLM (a + b) (ha.add hb) u)‖ ≤
        C * ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 u‖ := by
    refine ⟨Ca + Cb, fun u ↦ ?_⟩
    rw [quantizeUniformCLM_add ha hb, add_apply, map_add, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hCa u) (hCb u))
  refine BesselPotentialSpace.continuousLinearMap_ext (p := 2) ENNReal.ofNat_ne_top fun u ↦ ?_
  rw [add_apply, quantizeUniformOrderZero_toBesselPotentialSpaceCLM_of_norm_le (ha.add hb) hCab,
    quantizeUniformOrderZero_toBesselPotentialSpaceCLM_of_norm_le ha ⟨Ca, hCa⟩,
    quantizeUniformOrderZero_toBesselPotentialSpaceCLM_of_norm_le hb ⟨Cb, hCb⟩,
    quantizeUniformCLM_add ha hb, add_apply, map_add]

/-- The bounded extension of `Op(a)` is homogeneous in the symbol, for a symbol satisfying an `L²`
estimate on Schwartz functions. -/
theorem quantizeUniformOrderZero_smul (ha : a.IsUniform)
    (hC : ∃ C, 0 ≤ C ∧ ∀ u : 𝓢(CoordinateSpace n, V),
      eLpNorm (quantizeSchwartzValue a.coefficient u) 2 volume ≤
        ENNReal.ofReal C * eLpNorm u 2 volume) (c : ℂ) :
    (c • a).quantizeUniformOrderZero (ha.smul c) = c • a.quantizeUniformOrderZero ha := by
  obtain ⟨C, hC⟩ := exists_norm_toBesselPotentialSpaceCLM_quantizeUniformCLM_le ha hC
  have hCc : ∃ C, ∀ u : 𝓢(CoordinateSpace n, V),
      ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 (quantizeUniformCLM (c • a) (ha.smul c) u)‖ ≤
        C * ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 u‖ := by
    refine ⟨‖c‖ * C, fun u ↦ ?_⟩
    rw [quantizeUniformCLM_smul ha c, smul_apply, map_smul, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC u) (norm_nonneg c)
  refine BesselPotentialSpace.continuousLinearMap_ext (p := 2) ENNReal.ofNat_ne_top fun u ↦ ?_
  rw [smul_apply, quantizeUniformOrderZero_toBesselPotentialSpaceCLM_of_norm_le (ha.smul c) hCc,
    quantizeUniformOrderZero_toBesselPotentialSpaceCLM_of_norm_le ha ⟨C, hC⟩,
    quantizeUniformCLM_smul ha c, smul_apply, map_smul]

/-- The bounded extension of `Op(a)` takes differences of symbols to differences of operators, for
symbols satisfying `L²` estimates on Schwartz functions. -/
theorem quantizeUniformOrderZero_sub {b : Symbol n V W 0} (ha : a.IsUniform) (hb : b.IsUniform)
    (hCa : ∃ C, 0 ≤ C ∧ ∀ u : 𝓢(CoordinateSpace n, V),
      eLpNorm (quantizeSchwartzValue a.coefficient u) 2 volume ≤
        ENNReal.ofReal C * eLpNorm u 2 volume)
    (hCb : ∃ C, 0 ≤ C ∧ ∀ u : 𝓢(CoordinateSpace n, V),
      eLpNorm (quantizeSchwartzValue b.coefficient u) 2 volume ≤
        ENNReal.ofReal C * eLpNorm u 2 volume) :
    (a - b).quantizeUniformOrderZero (ha.sub hb) =
      a.quantizeUniformOrderZero ha - b.quantizeUniformOrderZero hb := by
  obtain ⟨Ca, hCa⟩ := exists_norm_toBesselPotentialSpaceCLM_quantizeUniformCLM_le ha hCa
  obtain ⟨Cb, hCb⟩ := exists_norm_toBesselPotentialSpaceCLM_quantizeUniformCLM_le hb hCb
  have hCab : ∃ C, ∀ u : 𝓢(CoordinateSpace n, V),
      ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 (quantizeUniformCLM (a - b) (ha.sub hb) u)‖ ≤
        C * ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 u‖ := by
    refine ⟨Ca + Cb, fun u ↦ ?_⟩
    rw [quantizeUniformCLM_sub ha hb, sub_apply, map_sub, add_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hCa u) (hCb u))
  refine BesselPotentialSpace.continuousLinearMap_ext (p := 2) ENNReal.ofNat_ne_top fun u ↦ ?_
  rw [sub_apply, quantizeUniformOrderZero_toBesselPotentialSpaceCLM_of_norm_le (ha.sub hb) hCab,
    quantizeUniformOrderZero_toBesselPotentialSpaceCLM_of_norm_le ha ⟨Ca, hCa⟩,
    quantizeUniformOrderZero_toBesselPotentialSpaceCLM_of_norm_le hb ⟨Cb, hCb⟩,
    quantizeUniformCLM_sub ha hb, sub_apply, map_sub]

/-- A Calderón–Vaillancourt estimate with finitely many seminorms on Schwartz functions bounds the
operator norm of the bounded extension of `Op(a)` to `H^0 = L²` by the same multiple of `C`. -/
private theorem exists_forall_norm_quantizeUniformOrderZero_le_of_exists_forall
    (hK : ∃ K, 0 ≤ K ∧ ∀ (a : Symbol n V W 0) {C : ℝ}, (∀ p ≤ 4 * n, ∀ x ξ,
      ‖iteratedFDeriv ℝ p (fun y ↦ a.coefficient (y, ξ)) x‖ ≤ C ∧
        ‖iteratedFDeriv ℝ p (fun η ↦ a.coefficient (x, η)) ξ‖ ≤ C) →
      ∀ u : 𝓢(CoordinateSpace n, V), eLpNorm (quantizeSchwartzValue a.coefficient u) 2 volume ≤
        ENNReal.ofReal (K * C) * eLpNorm u 2 volume) :
    ∃ K, 0 ≤ K ∧ ∀ (a : Symbol n V W 0) (ha : a.IsUniform) {C : ℝ}, (∀ p ≤ 4 * n, ∀ x ξ,
      ‖iteratedFDeriv ℝ p (fun y ↦ a.coefficient (y, ξ)) x‖ ≤ C ∧
        ‖iteratedFDeriv ℝ p (fun η ↦ a.coefficient (x, η)) ξ‖ ≤ C) →
      ‖a.quantizeUniformOrderZero ha‖ ≤ K * C := by
  obtain ⟨K, hK0, hK⟩ := hK
  refine ⟨K, hK0, fun a ha C hC ↦ ?_⟩
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (Nat.zero_le _) 0 0).1
  exact norm_quantizeUniformOrderZero_le ha (mul_nonneg hK0 hC0) (hK a hC)

/-- **Continuity of the quantization in operator norm**, given a Calderón–Vaillancourt estimate
with finitely many seminorms: a constant `K` with `‖Op(a) u‖_{L²} ≤ K C ‖u‖_{L²}` for Schwartz
functions `u` whenever the derivatives of `a` of order at most `4n` in the position and in the
frequency are bounded by `C`. If these derivatives of `a i - b` tend to `0` uniformly in the
position and in the frequency, then the bounded extensions of `Op(a i)` to `H^0 = L²` tend to that
of `Op(b)` in operator norm. -/
theorem tendsto_quantizeUniformOrderZero_of_exists_forall
    (hK : ∃ K, 0 ≤ K ∧ ∀ (a : Symbol n V W 0) {C : ℝ}, (∀ p ≤ 4 * n, ∀ x ξ,
      ‖iteratedFDeriv ℝ p (fun y ↦ a.coefficient (y, ξ)) x‖ ≤ C ∧
        ‖iteratedFDeriv ℝ p (fun η ↦ a.coefficient (x, η)) ξ‖ ≤ C) →
      ∀ u : 𝓢(CoordinateSpace n, V), eLpNorm (quantizeSchwartzValue a.coefficient u) 2 volume ≤
        ENNReal.ofReal (K * C) * eLpNorm u 2 volume)
    {ι : Type*} {l : Filter ι} {a : ι → Symbol n V W 0}
    {b : Symbol n V W 0} (ha : ∀ i, (a i).IsUniform) (hb : b.IsUniform)
    (h : ∀ ε > 0, ∀ᶠ i in l, ∀ p ≤ 4 * n, ∀ x ξ,
      ‖iteratedFDeriv ℝ p (fun y ↦ (a i - b).coefficient (y, ξ)) x‖ ≤ ε ∧
        ‖iteratedFDeriv ℝ p (fun η ↦ (a i - b).coefficient (x, η)) ξ‖ ≤ ε) :
    Tendsto (fun i ↦ (a i).quantizeUniformOrderZero (ha i)) l
      (𝓝 (b.quantizeUniformOrderZero hb)) := by
  obtain ⟨K, hK0, hKn⟩ := exists_forall_norm_quantizeUniformOrderZero_le_of_exists_forall hK
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  have hK1 : 0 < K + 1 := by linarith
  filter_upwards [h _ (div_pos hε hK1)] with i hi
  rw [dist_eq_norm, ← quantizeUniformOrderZero_sub (ha i) hb
    ((ha i).exists_eLpNorm_quantizeSchwartzValue_le_of_exists_forall hK)
    (hb.exists_eLpNorm_quantizeSchwartzValue_le_of_exists_forall hK)]
  calc ‖(a i - b).quantizeUniformOrderZero ((ha i).sub hb)‖ ≤ K * (ε / (K + 1)) :=
        hKn _ _ hi
    _ = ε * (K / (K + 1)) := by ring
    _ < ε * 1 := mul_lt_mul_of_pos_left ((div_lt_one hK1).2 (by linarith)) hε
    _ = ε := mul_one ε

end Extension

section InnerProductSpace

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- **The finite-seminorm bound of the Calderón–Vaillancourt theorem** for the bounded extension
of `Op(a)` to `H^0 = L²`, for complex Hilbert coefficient spaces. There is a constant `K` such that
`‖Op(a)‖ ≤ K C` for every uniform symbol `a` of order `0` whose derivatives of order at most `4n`
in the position and in the frequency are bounded by `C`
(`TauCeti.Symbol.exists_forall_eLpNorm_quantizeSchwartzValue_le`). -/
theorem exists_forall_norm_quantizeUniformOrderZero_le :
    ∃ K, 0 ≤ K ∧ ∀ (a : Symbol n V W 0) (ha : a.IsUniform) {C : ℝ}, (∀ p ≤ 4 * n, ∀ x ξ,
      ‖iteratedFDeriv ℝ p (fun y ↦ a.coefficient (y, ξ)) x‖ ≤ C ∧
        ‖iteratedFDeriv ℝ p (fun η ↦ a.coefficient (x, η)) ξ‖ ≤ C) →
      ‖a.quantizeUniformOrderZero ha‖ ≤ K * C :=
  exists_forall_norm_quantizeUniformOrderZero_le_of_exists_forall
    exists_forall_eLpNorm_quantizeSchwartzValue_le

/-- **Continuity of the quantization in operator norm**, for complex Hilbert coefficient spaces.
If the derivatives of order at most `4n` in the position and in the frequency of `a i - b` tend to
`0` uniformly in the position and in the frequency, then the bounded extensions of `Op(a i)` to
`H^0 = L²` tend to that of `Op(b)` in operator norm. -/
theorem tendsto_quantizeUniformOrderZero {ι : Type*} {l : Filter ι} {a : ι → Symbol n V W 0}
    {b : Symbol n V W 0} (ha : ∀ i, (a i).IsUniform) (hb : b.IsUniform)
    (h : ∀ ε > 0, ∀ᶠ i in l, ∀ p ≤ 4 * n, ∀ x ξ,
      ‖iteratedFDeriv ℝ p (fun y ↦ (a i - b).coefficient (y, ξ)) x‖ ≤ ε ∧
        ‖iteratedFDeriv ℝ p (fun η ↦ (a i - b).coefficient (x, η)) ξ‖ ≤ ε) :
    Tendsto (fun i ↦ (a i).quantizeUniformOrderZero (ha i)) l
      (𝓝 (b.quantizeUniformOrderZero hb)) :=
  tendsto_quantizeUniformOrderZero_of_exists_forall
    exists_forall_eLpNorm_quantizeSchwartzValue_le ha hb h

end InnerProductSpace

section FiniteDimensional

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
  [FiniteDimensional ℂ W]

/-- **The finite-seminorm bound of the Calderón–Vaillancourt theorem** for the bounded extension
of `Op(a)` to `H^0 = L²`, for finite-dimensional coefficient spaces. There is a constant `K` such
that `‖Op(a)‖ ≤ K C` for every uniform symbol `a` of order `0` whose derivatives of order at most
`4n` in the position and in the frequency are bounded by `C`
(`TauCeti.Symbol.exists_forall_eLpNorm_quantizeSchwartzValue_le_of_finiteDimensional`). -/
theorem exists_forall_norm_quantizeUniformOrderZero_le_of_finiteDimensional :
    ∃ K, 0 ≤ K ∧ ∀ (a : Symbol n V W 0) (ha : a.IsUniform) {C : ℝ}, (∀ p ≤ 4 * n, ∀ x ξ,
      ‖iteratedFDeriv ℝ p (fun y ↦ a.coefficient (y, ξ)) x‖ ≤ C ∧
        ‖iteratedFDeriv ℝ p (fun η ↦ a.coefficient (x, η)) ξ‖ ≤ C) →
      ‖a.quantizeUniformOrderZero ha‖ ≤ K * C :=
  exists_forall_norm_quantizeUniformOrderZero_le_of_exists_forall
    exists_forall_eLpNorm_quantizeSchwartzValue_le_of_finiteDimensional

/-- **Continuity of the quantization in operator norm**, for finite-dimensional coefficient
spaces. If the derivatives of order at most `4n` in the position and in the frequency of `a i - b`
tend to `0` uniformly in the position and in the frequency, then the bounded extensions of
`Op(a i)` to `H^0 = L²` tend to that of `Op(b)` in operator norm. -/
theorem tendsto_quantizeUniformOrderZero_of_finiteDimensional {ι : Type*} {l : Filter ι}
    {a : ι → Symbol n V W 0} {b : Symbol n V W 0} (ha : ∀ i, (a i).IsUniform) (hb : b.IsUniform)
    (h : ∀ ε > 0, ∀ᶠ i in l, ∀ p ≤ 4 * n, ∀ x ξ,
      ‖iteratedFDeriv ℝ p (fun y ↦ (a i - b).coefficient (y, ξ)) x‖ ≤ ε ∧
        ‖iteratedFDeriv ℝ p (fun η ↦ (a i - b).coefficient (x, η)) ξ‖ ≤ ε) :
    Tendsto (fun i ↦ (a i).quantizeUniformOrderZero (ha i)) l
      (𝓝 (b.quantizeUniformOrderZero hb)) :=
  tendsto_quantizeUniformOrderZero_of_exists_forall
    exists_forall_eLpNorm_quantizeSchwartzValue_le_of_finiteDimensional ha hb h

end FiniteDimensional

end Symbol

end TauCeti
