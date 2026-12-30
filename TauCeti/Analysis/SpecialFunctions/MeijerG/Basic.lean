/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.FoxH.Basic

/-!
# Meijer G parameters

The Meijer G kernel is the Fox H kernel with unit weights. Its two pole families are
unions of arithmetic progressions with step one. The counts determine both the direction
in which to sum residues and the sector of convergence of the separating line integral.

The convention follows Prudnikov, Brychkov and Marichev, *Integrals and Series* vol. 3,
8.2.1.1 and 8.3.2.21, and Yakubovich and Luchko, *The Hypergeometric Approach to Integral
Transforms and Convolutions*, (1.46)–(1.47). For prior formal definitions see lean-SFIT
at 33d8c89, `SFIT/Mellin/Basic/MeijerG.lean` (statement reference only).
-/

public section

open Complex Set

namespace TauCeti

/-- Parameters of the Meijer G-function, grouped according to the four Gamma products.
Repeated entries represent repeated factors. -/
@[ext]
structure MeijerGParams where
  /-- Numerator factors `Γ(1 - a - s)`. -/
  aTop : List ℂ
  /-- Reciprocal factors `1 / Γ(a + s)`. -/
  aBot : List ℂ
  /-- Numerator factors `Γ(b + s)`. -/
  bTop : List ℂ
  /-- Reciprocal factors `1 / Γ(1 - b - s)`. -/
  bBot : List ℂ

namespace MeijerGParams

variable (P : MeijerGParams)

/-- Total number of upper parameters. -/
def p : ℕ := P.aTop.length + P.aBot.length

/-- Total number of lower parameters. -/
def q : ℕ := P.bTop.length + P.bBot.length

/-- Number of lower parameters in the numerator. -/
def m : ℕ := P.bTop.length

/-- Number of upper parameters in the numerator. -/
def n : ℕ := P.aTop.length

theorem p_def : P.p = P.aTop.length + P.aBot.length := (rfl)

theorem q_def : P.q = P.bTop.length + P.bBot.length := (rfl)

theorem m_def : P.m = P.bTop.length := (rfl)

theorem n_def : P.n = P.aTop.length := (rfl)

/-- Attach unit weights to all parameters. -/
def toFoxH : FoxHParams where
  aTop := P.aTop.map (·, 1)
  aBot := P.aBot.map (·, 1)
  bTop := P.bTop.map (·, 1)
  bBot := P.bBot.map (·, 1)
  pos x hx := by
    simp only [List.mem_append, List.mem_map] at hx
    grind [zero_lt_one]

@[simp] theorem toFoxH_aTop : P.toFoxH.aTop = P.aTop.map (·, 1) := (rfl)

@[simp] theorem toFoxH_aBot : P.toFoxH.aBot = P.aBot.map (·, 1) := (rfl)

@[simp] theorem toFoxH_bTop : P.toFoxH.bTop = P.bTop.map (·, 1) := (rfl)

@[simp] theorem toFoxH_bBot : P.toFoxH.bBot = P.bBot.map (·, 1) := (rfl)

/-- The unit-weight Gamma product, with reciprocal Gamma factors in the denominator groups. -/
theorem foxHKernel_toFoxH (s : ℂ) :
    P.toFoxH.foxHKernel s =
      (P.bTop.map fun b => Gamma (b + s)).prod *
      (P.aTop.map fun a => Gamma (1 - a - s)).prod *
      (P.bBot.map fun b => (Gamma (1 - b - s))⁻¹).prod *
      (P.aBot.map fun a => (Gamma (a + s))⁻¹).prod := by
  simp [FoxHParams.foxHKernel_def, Function.comp_def]

/-- Twice the sector parameter of the Meijer G-function. -/
@[simp] theorem delta_toFoxH :
    P.toFoxH.delta = 2 * (P.m + P.n : ℝ) - P.p - P.q := by
  simp [FoxHParams.delta_def, Function.comp_def, List.map_const', List.sum_replicate,
    p_def, q_def, m_def, n_def]
  ring

/-- The order difference controlling horizontal convergence. -/
@[simp] theorem kappa_toFoxH : P.toFoxH.kappa = (P.q : ℝ) - P.p := by
  simp [FoxHParams.kappa_def, Function.comp_def, List.map_const', List.sum_replicate, p_def, q_def]

@[simp] theorem radius_toFoxH : P.toFoxH.radius = 1 := by
  simp [FoxHParams.radius_def, Function.comp_def, List.map_const', List.prod_replicate]

/-- The left poles form descending progressions. -/
theorem mem_leftPoles_toFoxH_iff {s : ℂ} :
    s ∈ P.toFoxH.leftPoles ↔ ∃ b ∈ P.bTop, ∃ k : ℕ, s = -b - k := by
  simp [FoxHParams.mem_leftPoles_iff, sub_eq_add_neg, add_comm]

/-- The right poles form ascending progressions. -/
theorem mem_rightPoles_toFoxH_iff {s : ℂ} :
    s ∈ P.toFoxH.rightPoles ↔ ∃ a ∈ P.aTop, ∃ k : ℕ, s = 1 - a + k := by
  simp [FoxHParams.mem_rightPoles_iff]

/-- Separation excludes precisely the positive integer differences between numerator groups. -/
theorem separated_toFoxH_iff :
    P.toFoxH.Separated ↔ ∀ a ∈ P.aTop, ∀ b ∈ P.bTop, ∀ k : ℕ, a - b ≠ k + 1 := by
  simp only [FoxHParams.separated_iff, toFoxH_aTop, toFoxH_bTop, List.mem_map,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, ofReal_one, one_mul]
  constructor
  · intro h a ha b hb k he
    exact h a ha b hb k 0 (by push_cast; linear_combination -he)
  · intro h a ha b hb j k he
    exact h a ha b hb (j + k) (by push_cast; linear_combination -he)

noncomputable section

/-- In logarithmic coordinates the balanced case excludes the part of the imaginary axis
outside the sector of convergence. For unequal orders the domain is the whole plane. -/
def domain : Set ℂ :=
  {w | P.p ≠ P.q ∨ w.re ≠ 0 ∨ |w.im| < Real.pi * ((P.m + P.n : ℝ) - P.p)}

theorem mem_domain_iff {w : ℂ} :
    w ∈ P.domain ↔ P.p ≠ P.q ∨ w.re ≠ 0 ∨ |w.im| < Real.pi * ((P.m + P.n : ℝ) - P.p) :=
  Iff.rfl

/-- The domain is open, including at the seam between the two residue expansions. -/
theorem isOpen_domain : IsOpen P.domain := by
  rw [domain, ofPred_or, ofPred_or]
  exact isOpen_const.union ((isOpen_ne_fun continuous_re continuous_const).union
    (isOpen_lt continuous_im.abs continuous_const))

end

/-! ## Reflection of the kernel

The parameter transformation for inversion (DLMF 16.19.1) exchanges the two residue
expansions by changing the sign of the integration variable.
-/

/-- Parameters obtained by exchanging the two families and replacing each entry by
its complement with respect to one. -/
def inv : MeijerGParams :=
  ⟨P.bTop.map (1 - ·), P.bBot.map (1 - ·), P.aTop.map (1 - ·), P.aBot.map (1 - ·)⟩

@[simp] theorem inv_aTop : P.inv.aTop = P.bTop.map (1 - ·) := (rfl)

@[simp] theorem inv_aBot : P.inv.aBot = P.bBot.map (1 - ·) := (rfl)

@[simp] theorem inv_bTop : P.inv.bTop = P.aTop.map (1 - ·) := (rfl)

@[simp] theorem inv_bBot : P.inv.bBot = P.aBot.map (1 - ·) := (rfl)

@[simp] theorem inv_inv : P.inv.inv = P := by
  ext <;> simp

@[simp] theorem p_inv : P.inv.p = P.q := by simp [p_def, q_def]

@[simp] theorem q_inv : P.inv.q = P.p := by simp [p_def, q_def]

@[simp] theorem m_inv : P.inv.m = P.n := by simp [m_def, n_def]

@[simp] theorem n_inv : P.inv.n = P.m := by simp [m_def, n_def]

@[simp] theorem domain_inv : P.inv.domain = P.domain := by
  ext w
  simp only [mem_domain_iff, p_inv, q_inv, m_inv, n_inv]
  by_cases h : P.p = P.q
  · simp [h, add_comm]
  · simp [h, Ne.symm h]

/-- Reflection sends left poles to right poles, including coincidences. -/
@[simp↓] theorem mem_leftPoles_inv_iff {s : ℂ} :
    s ∈ P.inv.toFoxH.leftPoles ↔ -s ∈ P.toFoxH.rightPoles := by
  rw [mem_leftPoles_toFoxH_iff, mem_rightPoles_toFoxH_iff]
  simp [neg_eq_iff_eq_neg, sub_eq_add_neg, add_comm]

@[simp↓] theorem mem_rightPoles_inv_iff {s : ℂ} :
    s ∈ P.inv.toFoxH.rightPoles ↔ -s ∈ P.toFoxH.leftPoles := by
  simpa only [inv_inv, neg_neg] using (P.inv.mem_leftPoles_inv_iff (s := -s)).symm

@[simp] theorem separated_inv_iff : P.inv.toFoxH.Separated ↔ P.toFoxH.Separated := by
  simp only [FoxHParams.separated_iff_disjoint, disjoint_left, mem_leftPoles_inv_iff,
    mem_rightPoles_inv_iff]
  exact ⟨fun h s hl hr => h (by simpa using hr : -(-s) ∈ P.toFoxH.rightPoles)
    (by simpa using hl), fun h _ hr hl => h hl hr⟩

/-- The reflected Gamma product evaluates the original kernel at the opposite point. -/
@[simp] theorem foxHKernel_inv (s : ℂ) :
    P.inv.toFoxH.foxHKernel s = P.toFoxH.foxHKernel (-s) := by
  simp [foxHKernel_toFoxH, Function.comp_def, sub_eq_add_neg]
  ring

@[simp] theorem foxHIntegrand_inv (w s : ℂ) :
    P.inv.toFoxH.foxHIntegrand w s = P.toFoxH.foxHIntegrand (-w) (-s) := by
  simp [FoxHParams.foxHIntegrand_def]

end MeijerGParams

end TauCeti
