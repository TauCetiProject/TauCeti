/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Variational.CompactFormPair.Constructions
public import TauCeti.Examples.Analysis.InnerProductSpace.Variational.WeightedPair.Basic

/-!
# Examples: the finite sum of the weighted pair with a one-dimensional pair

The finite orthogonal sum of compact form pairs (`TauCeti.CompactFormPair.pi`) takes the common
constant `c = min cᵢ` and the common shift `ω = max ωᵢ`. Here the summands are the weighted pair
(`TauCeti.Examples.WeightedPair.weightedPair`, with `c = 1` and `ω = 0`) and the pair on `𝕜` with
`j = id` and form `a(x, y) = -3 conj(x) y`, whose energy `-3 |x|²` needs `c = 1`, `ω = 4`. The
sum has energy `q(u, x) = q_weighted(u) - 3 |x|²` and the bound holds with `c = 1`, `ω = 4`; with
`c = 1` no smaller shift works, as the vector `(0, 1)` shows.

The summands are indexed by `Bool`: `true` is the weighted pair on `ℓ²(ℕ, 𝕜)` and `false` the pair
on `𝕜`.

* `TauCeti.Examples.WeightedPair.negThreePair`: the pair on `𝕜` with form `-3 conj(x) y`.
* `TauCeti.Examples.WeightedPair.sumPair`: the finite sum of the two pairs.
* `TauCeti.Examples.WeightedPair.sumPair_energy`: its energy is `‖u true‖² - 3 ‖u false‖²`.
* `TauCeti.Examples.WeightedPair.isLeast_sumPair_shift`: with `c = 1`, the least shift `ω` is `4`.
-/

public section

noncomputable section

open RCLike ComplexConjugate
open scoped lp InnerProductSpace

namespace TauCeti.Examples.WeightedPair

open HarmonicDiagonal

variable {𝕜 : Type*} [RCLike 𝕜]

/-! ### The one-dimensional pair -/

variable (𝕜) in
/-- The form `a(x, y) = -3 conj(x) y` on `𝕜`. -/
def negThreeForm : 𝕜 →L⋆[𝕜] 𝕜 →L[𝕜] 𝕜 := (-3 : 𝕜) • innerSL 𝕜

@[simp]
theorem negThreeForm_apply (x y : 𝕜) : negThreeForm 𝕜 x y = -3 * (conj x * y) := by
  simp [negThreeForm, mul_comm]

variable (𝕜) in
/-- The compact form pair on `𝕜` with `j = id` and form `a(x, y) = -3 conj(x) y`. -/
def negThreePair : CompactFormPair 𝕜 𝕜 𝕜 :=
  CompactFormPair.ofFiniteDimensional (negThreeForm 𝕜) fun x y ↦ by
    rw [negThreeForm_apply, negThreeForm_apply]
    simp [mul_comm]

@[simp]
theorem negThreePair_inclusion (x : 𝕜) : (negThreePair 𝕜).inclusion x = x := by
  simp [negThreePair]

@[simp]
theorem negThreePair_form_apply (x y : 𝕜) : (negThreePair 𝕜).form x y = -3 * (conj x * y) := by
  simp [negThreePair]

/-- The energy of the one-dimensional pair is `-3 |x|²`. -/
@[simp]
theorem negThreePair_energy (x : 𝕜) : (negThreePair 𝕜).energy x = -3 * ‖x‖ ^ 2 := by
  simp only [CompactFormPair.energy_def, negThreePair_form_apply, RCLike.conj_mul]
  norm_cast

/-! ### The sum -/

variable (𝕜) in
/-- The spaces of the two summands: `ℓ²(ℕ, 𝕜)` at `true` and `𝕜` at `false`. -/
abbrev Summand : Bool → Type _
  | true => L2 𝕜
  | false => 𝕜

/-- The norm of the summands. -/
instance instNormedAddCommGroupSummand : ∀ b, NormedAddCommGroup (Summand 𝕜 b)
  | true => inferInstanceAs (NormedAddCommGroup (L2 𝕜))
  | false => inferInstanceAs (NormedAddCommGroup 𝕜)

/-- The inner product of the summands. -/
instance instInnerProductSpaceSummand : ∀ b, InnerProductSpace 𝕜 (Summand 𝕜 b)
  | true => inferInstanceAs (InnerProductSpace 𝕜 (L2 𝕜))
  | false => inferInstanceAs (InnerProductSpace 𝕜 𝕜)

variable (𝕜) in
/-- The two summands: the weighted pair at `true` and the one-dimensional pair at `false`. -/
def summandPair : ∀ b, CompactFormPair 𝕜 (Summand 𝕜 b) (Summand 𝕜 b)
  | true => weightedPair 𝕜
  | false => negThreePair 𝕜

@[simp]
theorem summandPair_true : summandPair 𝕜 true = weightedPair 𝕜 := (rfl)

@[simp]
theorem summandPair_false : summandPair 𝕜 false = negThreePair 𝕜 := (rfl)

variable (𝕜) in
/-- **The finite sum of the weighted pair with the pair `a = (-3)` on `𝕜`.** -/
def sumPair : CompactFormPair 𝕜 (PiLp 2 (Summand 𝕜)) (PiLp 2 (Summand 𝕜)) :=
  CompactFormPair.pi (summandPair 𝕜)

/-- The energy of the sum is `q(u) = ‖u true‖² - 3 ‖u false‖²`. -/
@[simp]
theorem sumPair_energy (u : PiLp 2 (Summand 𝕜)) :
    (sumPair 𝕜).energy u = ‖u true‖ ^ 2 - 3 * ‖u false‖ ^ 2 := by
  rw [sumPair, CompactFormPair.pi_energy, Fintype.sum_bool, summandPair_true, summandPair_false,
    weightedPair_energy, negThreePair_energy]
  ring

/-- The norm of the inclusion of the sum: `‖j u‖² = ‖j (u true)‖² + ‖u false‖²`. -/
theorem norm_sumPair_inclusion_sq (u : PiLp 2 (Summand 𝕜)) :
    ‖(sumPair 𝕜).inclusion u‖ ^ 2 = ‖j 𝕜 (u true)‖ ^ 2 + ‖u false‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_bool, sumPair, CompactFormPair.pi_inclusion_apply,
    CompactFormPair.pi_inclusion_apply, summandPair_true, summandPair_false,
    weightedPair_inclusion, negThreePair_inclusion]

/-- **The bound of the sum holds with `c = 1` and `ω = 4`**:
`‖u‖² ≤ q(u) + 4 ‖j u‖²`. -/
theorem norm_sq_le_sumPair_energy (u : PiLp 2 (Summand 𝕜)) :
    1 * ‖u‖ ^ 2 ≤ (sumPair 𝕜).energy u + 4 * ‖(sumPair 𝕜).inclusion u‖ ^ 2 := by
  rw [sumPair_energy, norm_sumPair_inclusion_sq, PiLp.norm_sq_eq_of_L2, Fintype.sum_bool]
  nlinarith [sq_nonneg ‖j 𝕜 (u true)‖]

/-- **With `c = 1`, the least shift of the sum is `ω = 4`**: the bound holds for `ω = 4`, and at
`(0, 1)` it reads `1 ≤ -3 + ω`. -/
theorem isLeast_sumPair_shift :
    IsLeast {ω : ℝ | ∀ u, 1 * ‖u‖ ^ 2 ≤ (sumPair 𝕜).energy u +
      ω * ‖(sumPair 𝕜).inclusion u‖ ^ 2} 4 := by
  refine ⟨norm_sq_le_sumPair_energy, fun ω hω ↦ ?_⟩
  have h := hω (PiLp.single 2 false (1 : 𝕜))
  rw [sumPair_energy, norm_sumPair_inclusion_sq, PiLp.norm_sq_eq_of_L2, Fintype.sum_bool,
    PiLp.single_eq_same, PiLp.single_eq_of_ne' 2 Bool.false_ne_true] at h
  simp only [map_zero, norm_zero, norm_one] at h
  linarith

end TauCeti.Examples.WeightedPair
