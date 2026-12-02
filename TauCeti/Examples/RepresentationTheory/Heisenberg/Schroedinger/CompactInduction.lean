/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.ProperSpace
public import TauCeti.RepresentationTheory.Heisenberg.Schroedinger.CompactInduction
public import TauCeti.Topology.Algebra.Group.Heisenberg.Bilinear
import TauCeti.Topology.LocallyConstant.CompactSupport.Ideal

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
-/

public section

noncomputable section

open Multiplicative Metric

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

/-- `ℤ_p`, the closed unit ball of `ℚ_p`, is clopen. -/
theorem isClopen_closedBall_one : IsClopen (closedBall (0 : ℚ_[p]) 1) :=
  IsUltrametricDist.isClopen_closedBall 0 one_ne_zero

/-- The indicator `1_{ℤ_p}`, a locally constant function on `ℚ_p`. -/
def indicatorZp (p : ℕ) [Fact p.Prime] : LocallyConstant ℚ_[p] ℂ :=
  LocallyConstant.charFn ℂ isClopen_closedBall_one

/-- `1_{ℤ_p} u` is `1` on `ℤ_p` and `0` off it. -/
theorem indicatorZp_apply (u : ℚ_[p]) :
    indicatorZp p u = (closedBall (0 : ℚ_[p]) 1).indicator 1 u := by
  rw [indicatorZp, LocallyConstant.coe_charFn]

/-- `1_{ℤ_p}` has compact support. -/
theorem hasCompactSupport_indicatorZp : HasCompactSupport (indicatorZp p) :=
  LocallyConstant.mem_compactlySupportedIdeal.1 <|
    LocallyConstant.charFn_mem_compactlySupportedIdeal isClopen_closedBall_one
      (isCompact_closedBall 0 1)

/-- `1_{ℤ_p}` as an element of the Schwartz–Bruhat space `S(ℚ_p)`. -/
def indicatorZpS (p : ℕ) [Fact p.Prime] : LocallyConstant.compactlySupported ℂ ℚ_[p] ℂ :=
  ⟨indicatorZp p, LocallyConstant.mem_compactlySupported.mpr hasCompactSupport_indicatorZp⟩

/-- The underlying locally constant function of `indicatorZpS` is `1_{ℤ_p}`. -/
@[simp]
theorem coe_indicatorZpS : (indicatorZpS p : LocallyConstant ℚ_[p] ℂ) = indicatorZp p := by
  rw [indicatorZpS]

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
        (indicatorZpS p)).val.val h =
      ψ (h.left.toAdd + ⅟(2 : ℚ_[p]) * (h.right.toAdd.1 * h.right.toAdd.2)) *
        (closedBall (0 : ℚ_[p]) 1).indicator 1 h.right.toAdd.1 := by
  rw [LinearMap.compactInductionSchroedingerEquiv_symm_apply, smul_eq_mul, smul_eq_mul,
    LinearMap.mul_apply', coe_indicatorZpS, indicatorZp_apply]

/-- **Check: evaluation recovers the indicator.** Evaluating the covariant inverse of `1_{ℤ_p}`
on the section `u ↦ (0, (u, 0))` gives back `1_{ℤ_p}`. -/
theorem compactInductionSchroedingerEquiv_symm_indicatorZp_section (hψ : IsLocallyConstant ψ)
    (u : ℚ_[p]) :
    (((B p).compactInductionSchroedingerEquiv ψ ℂ hψ continuous_B).symm (indicatorZpS p)).val.val
        ⟨1, ofAdd (u, 0)⟩ = (closedBall (0 : ℚ_[p]) 1).indicator 1 u := by
  rw [← LinearMap.compactInductionSchroedingerEquiv_apply (hψ := hψ) (hB := continuous_B),
    LinearEquiv.apply_symm_apply, coe_indicatorZpS, indicatorZp_apply]

/-- **Check: compact-open support.** The covariant function attached to `1_{ℤ_p}` lies in the
compact induction from `(H(Y), ψ_Y)`: it is smooth, and its support modulo `H(Y)` is compact. -/
theorem inducedSchroedingerSubgroupEquiv_symm_indicatorZp_mem_compactInduction
    (hψ : IsLocallyConstant ψ) :
    ((B p).inducedSchroedingerSubgroupEquiv ψ ℂ).symm (indicatorZp p) ∈
      ((B p).heisenbergLagrangianCharacter ψ ℂ).compactInduction := by
  rw [LinearMap.mem_compactInduction_heisenbergLagrangian_iff hψ continuous_B,
    LinearEquiv.apply_symm_apply]
  exact ⟨(indicatorZp p).isLocallyConstant, hasCompactSupport_indicatorZp⟩

end TauCeti.SchroedingerPadicExamples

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
