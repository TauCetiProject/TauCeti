/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.ProperSpace
public import TauCeti.NumberTheory.Padics.StandardAddChar
public import TauCeti.RepresentationTheory.Heisenberg.Schroedinger.CompactInduction
public import TauCeti.Topology.Algebra.Group.Heisenberg.Bilinear
public import TauCeti.Topology.LocallyConstant.CompactSupport
public import TauCeti.Topology.MetricSpace.Ultra.CompactOpens

/-!
# The induced Schrödinger model over `ℚ_p` and the indicator of `ℤ_p`

Checks on the induced and compactly induced models of the Schrödinger representation
(`LinearMap.inducedSchroedingerSubgroupEquiv`, `LinearMap.compactInductionSchroedingerEquiv`) for
the pairing `B u y = u y` on `ℚ_p × ℚ_p` and a locally constant character `ψ` of `ℚ_p` (every
continuous unitary character of `ℚ_p` is one). The Heisenberg group `H(ℚ_p²)` is a topological
group (`LinearMap.isTopologicalGroup_extension_halfForm`), so the compact induction from
`(H(Y), ψ_Y)` is defined.

* The covariant function attached to `φ` takes the value `φ 0` at the identity `(0, (0, 0))`.
* The indicator `1_{ℤ_p}` lies in `S(ℚ_p)`; its covariant inverse is
  `(t, (x, y)) ↦ ψ (t + ½ x y) 1_{ℤ_p} x`, and evaluation on the section `u ↦ (0, (u, 0))` recovers
  `1_{ℤ_p}`. That the inverse lies in the compact induction, that is, is smooth with compact
  support modulo `H(Y)`, is a separate assertion: it uses that `ℤ_p` is compact and open.
* An additive character of `ℚ` taking `1 / 2` to `-1` is nontrivial and trivial at `1`; it does
  not take `1 / 2` to `1`.
* The conductor data over `ℚ₂` come from the standard character `ψ₂ = TauCeti.padicAddChar 2`:
  `ψ₂ (1 / 2) = -1`, `ψ₂` is locally constant, and the annihilator of `ℤ₂` under
  `(x, y) ↦ ψ₂ (x y)` is `ℤ₂`. So the compact induction from `(H(Y), ψ₂)` is defined, and the
  covariant function attached to `1_{ℤ₂}` takes the value `-1` at the central element
  `(1 / 2, (0, 0))`.
-/

public section

noncomputable section

open Multiplicative Metric TopologicalSpace

attribute [local instance] TauCeti.trivialMulDistribMulAction

namespace TauCeti.SchroedingerPadicExamples

variable {p : ℕ} [Fact p.Prime]

/-- The pairing `B u y = u y` on `ℚ_p × ℚ_p`. -/
abbrev B (p : ℕ) [Fact p.Prime] : ℚ_[p] →ₗ[ℚ_[p]] ℚ_[p] →ₗ[ℚ_[p]] ℚ_[p] := LinearMap.mul ℚ_[p] ℚ_[p]

/-- The Heisenberg group of `ℚ_p²`, in the half-form convention. -/
abbrev H (p : ℕ) [Fact p.Prime] :=
  (⅟(2 : ℚ_[p]) • ((B p).polarizedForm - (B p).polarizedForm.flip)).bilinearFactorSet.Extension

/-- The pairing `B u y = u y` is jointly continuous. -/
theorem continuous_B : Continuous fun q : ℚ_[p] × ℚ_[p] ↦ B p q.1 q.2 := by
  simpa using continuous_mul

/-- `H(ℚ_p²)` is a topological group. -/
instance instIsTopologicalGroupH : IsTopologicalGroup (H p) :=
  LinearMap.isTopologicalGroup_extension_halfForm continuous_B

/-- The indicator `1_{ℤ_p}` as an element of the Schwartz–Bruhat space `S(ℚ_p)`. -/
def indicatorZp (p : ℕ) [Fact p.Prime] : LocallyConstant.compactlySupported ℂ ℚ_[p] ℂ :=
  ⟨LocallyConstant.compactOpenIndicator (CompactOpens.closedBall (0 : ℚ_[p]) one_ne_zero) 1,
    LocallyConstant.compactOpenIndicator_mem_compactlySupported
      (CompactOpens.closedBall (0 : ℚ_[p]) one_ne_zero) 1⟩

variable (ψ : AddChar ℚ_[p] ℂ)

/-- **Check: value at the identity.** The covariant function attached to any `φ : ℚ_p → ℂ`
takes the value `φ 0` at `(0, (0, 0))`. -/
theorem inducedSchroedingerSubgroupEquiv_symm_apply_one (φ : ℚ_[p] → ℂ) :
    (((B p).inducedSchroedingerSubgroupEquiv ψ ℂ).symm φ).val 1 = φ 0 := by
  simp [FactorSet.Extension.one_left, FactorSet.Extension.one_right]

/-- **Check: the covariant inverse of `1_{ℤ_p}`.** It is
`(t, (x, y)) ↦ ψ (t + ½ x y) 1_{ℤ_p} x`. -/
theorem compactInductionSchroedingerEquiv_symm_indicatorZp_apply (hψ : IsLocallyConstant ψ)
    (h : H p) :
    (((B p).compactInductionSchroedingerEquiv ψ ℂ hψ continuous_B).symm
        (indicatorZp p)).val.val h =
      ψ (h.left.toAdd + ⅟(2 : ℚ_[p]) * (h.right.toAdd.1 * h.right.toAdd.2)) *
        (closedBall (0 : ℚ_[p]) 1).indicator 1 h.right.toAdd.1 := by
  simp [indicatorZp, Pi.one_def]

/-- **Check: evaluation recovers the indicator.** Evaluating the covariant inverse of `1_{ℤ_p}`
on the section `u ↦ (0, (u, 0))` gives back `1_{ℤ_p}`. -/
theorem compactInductionSchroedingerEquiv_symm_indicatorZp_section (hψ : IsLocallyConstant ψ)
    (u : ℚ_[p]) :
    (((B p).compactInductionSchroedingerEquiv ψ ℂ hψ continuous_B).symm (indicatorZp p)).val.val
        ⟨1, ofAdd (u, 0)⟩ = (closedBall (0 : ℚ_[p]) 1).indicator 1 u := by
  simp [indicatorZp, Pi.one_def]

/-- **Check: compact-open support.** The covariant function attached to `1_{ℤ_p}` lies in the
compact induction from `(H(Y), ψ_Y)`: it is smooth, and its support modulo `H(Y)` is compact. -/
theorem inducedSchroedingerSubgroupEquiv_symm_indicatorZp_mem_compactInduction
    (hψ : IsLocallyConstant ψ) :
    ((B p).inducedSchroedingerSubgroupEquiv ψ ℂ).symm (indicatorZp p : LocallyConstant ℚ_[p] ℂ) ∈
      ((B p).heisenbergLagrangianCharacter ψ ℂ).compactInduction := by
  rw [LinearMap.mem_compactInduction_heisenbergLagrangian_iff hψ continuous_B,
    LinearEquiv.apply_symm_apply]
  exact ⟨(indicatorZp p : LocallyConstant ℚ_[p] ℂ).isLocallyConstant,
    LocallyConstant.mem_compactlySupported.mp (indicatorZp p).property⟩

end TauCeti.SchroedingerPadicExamples

namespace TauCeti.SchroedingerDyadicExamples

open TauCeti.SchroedingerPadicExamples

/-- The standard character `ψ₂` of `ℚ₂` (`TauCeti.padicAddChar 2`), with values in `ℂ`. -/
def ψ₂ : AddChar ℚ_[2] ℂ :=
  Circle.coeHom.compAddChar (padicAddChar 2)

/-- `ψ₂` is the coercion of the standard character. -/
theorem ψ₂_apply (x : ℚ_[2]) : ψ₂ x = padicAddChar 2 x :=
  (rfl)

/-- **Check: `ψ₂ (1 / 2) = -1`.** -/
theorem ψ₂_one_div_two : ψ₂ (1 / 2) = -1 := by
  have h : (1 / 2 : ℚ_[2]) = ((1 : ℤ) : ℚ_[2]) / ((2 : ℕ) : ℚ_[2]) ^ 1 := by norm_num
  rw [ψ₂_apply, h, padicAddChar_intCast_div_pow, Real.fourierChar_apply]
  push_cast
  rw [pow_one, show 2 * (Real.pi : ℂ) * (1 / 2) = Real.pi by ring, Complex.exp_pi_mul_I]

/-- **Check: `ψ₂` is locally constant**, being trivial on the open subgroup `ℤ₂`. -/
theorem isLocallyConstant_ψ₂ : IsLocallyConstant ψ₂ := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x ↦ ?_
  filter_upwards [Metric.closedBall_mem_nhds x one_pos] with y hy
  rw [show y = x + (y - x) by abel, AddChar.map_add_eq_mul, ψ₂_apply (y - x),
    padicAddChar_apply_of_norm_le_one (by rwa [← dist_eq_norm]), Circle.coe_one, mul_one]

/-- **Check: the conductor of `ψ₂` is `ℤ₂`.** For `y ∈ ℚ₂`, `ψ₂ (x y) = 1` for every `x ∈ ℤ₂`
exactly when `y ∈ ℤ₂`. -/
theorem forall_ψ₂_mul_eq_one_iff (y : ℚ_[2]) :
    (∀ x : ℚ_[2], ‖x‖ ≤ 1 → ψ₂ (x * y) = 1) ↔ ‖y‖ ≤ 1 := by
  simp_rw [ψ₂_apply, Circle.coe_eq_one]
  exact forall_padicAddChar_mul_eq_one_iff y

/-- **Check: the central character of the compact induction.** The covariant function attached to
`1_{ℤ₂}` in the compact induction from `(H(Y), ψ₂)` takes the value `ψ₂ (1 / 2) = -1` at the
central element `(1 / 2, (0, 0))`. -/
theorem compactInductionSchroedingerEquiv_symm_indicatorZp_central :
    (((B 2).compactInductionSchroedingerEquiv ψ₂ ℂ isLocallyConstant_ψ₂ continuous_B).symm
        (indicatorZp 2)).val.val ⟨ofAdd (1 / 2), 1⟩ = -1 := by
  rw [compactInductionSchroedingerEquiv_symm_indicatorZp_apply]
  simpa using ψ₂_one_div_two

end TauCeti.SchroedingerDyadicExamples

namespace TauCeti.SchroedingerRationalExamples

/-- **Check: a character of `ℚ` with `ψ (1 / 2) = -1`.** Such a character is trivial at `1`,
nontrivial, and does not take `1 / 2` to `1`. -/
theorem apply_one_eq_one_and_ne_one_and_apply_half_ne_one_of_apply_half_eq_neg_one
    (ψ : AddChar ℚ ℂ) (hψ : ψ (1 / 2) = -1) :
    ψ 1 = 1 ∧ ψ ≠ 1 ∧ ψ (1 / 2) ≠ 1 := by
  have hne : ψ (1 / 2) ≠ 1 := by
    rw [hψ]
    norm_num
  refine ⟨?_, fun h ↦ hne (by rw [h, one_apply]), hne⟩
  rw [show (1 : ℚ) = 1 / 2 + 1 / 2 by norm_num, AddChar.map_add_eq_mul, hψ]
  norm_num

end TauCeti.SchroedingerRationalExamples
