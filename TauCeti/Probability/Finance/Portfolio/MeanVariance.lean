/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Order.Filter.Extr
import TauCeti.Analysis.Matrix.EqualityConstrained
import TauCeti.Analysis.Matrix.PosSemidef.EqualityConstrained
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse
import TauCeti.LinearAlgebra.Matrix.PosDef.CauchySchwarz

/-!
# The mean-variance frontier

For a finite type `ι` of assets with mean vector `μ : ι → ℝ` and covariance matrix
`S : Matrix ι ι ℝ`, a portfolio is a weight vector `w : ι → ℝ` with `∑ i, w i = 1`; short sales
are allowed, so the weights may be negative. Its mean is `μ ⬝ᵥ w` and its variance is
`w ⬝ᵥ S *ᵥ w`. A frontier portfolio of mean `r` has the least variance among the portfolios of
mean `r`.

## Main definitions

* `TauCeti.Finance.IsFeasible μ r w`: `∑ i, w i = 1` and `μ ⬝ᵥ w = r`.
* `TauCeti.Finance.IsFrontier S μ r w`: `w` is feasible and `w ⬝ᵥ S *ᵥ w ≤ v ⬝ᵥ S *ᵥ v` for each
  feasible `v`.

## Main statements

* `TauCeti.Finance.isFrontier_iff`: for positive semidefinite `S`, a feasible `w` is a frontier
  portfolio if and only if `S *ᵥ w = a • 1 + c • μ` for some reals `a`, `c`.
* `TauCeti.Finance.exists_isFrontier`: for positive semidefinite `S`, a frontier portfolio of
  mean `r` exists when some portfolio has mean `r`.
* `TauCeti.Finance.isFrontier_iff_forall`: for any `S`, a feasible `w` is a frontier portfolio
  if and only if `d ⬝ᵥ (S + Sᵀ) *ᵥ w = 0` and `0 ≤ d ⬝ᵥ S *ᵥ d` for each direction `d` with
  `∑ i, d i = 0` and `μ ⬝ᵥ d = 0`.
* `TauCeti.Finance.IsFeasible.affineCombination`: each affine combination of two portfolios is
  a portfolio.
* `TauCeti.Finance.isFrontier_affineCombination`: the two-fund theorem. For any `S`, each affine
  combination of two frontier portfolios is a frontier portfolio.
* `TauCeti.Finance.IsFrontier.eq_of_posDef`: for positive definite `S`, any two frontier
  portfolios of the same mean are equal.
* `TauCeti.Finance.isFrontier_iff_eq_and_variance_of_posDef`: for positive definite `S` and linearly
  independent `1` and `μ`, the frontier portfolio of mean `r` in closed form, and its variance
  `(C r² - 2 B r + A) / D`.

## References

* Martin Haugh, *Mean-variance optimization and the CAPM*, lecture notes for IEOR E4706,
  Columbia University (2016), from the author's page
  (<https://www.columbia.edu/~mh2078/FoundationsFE/MeanVariance-CAPM.pdf>): §1.1, problem (2)
  and Exercise 2, p. 2.
-/

public section

open Matrix

namespace TauCeti.Finance

variable {ι : Type*} [Fintype ι]

/-- A portfolio of mean `r`: its weights sum to `1` and its mean `μ ⬝ᵥ w` is `r`. The weights
may be negative (short sales are allowed). -/
def IsFeasible (μ : ι → ℝ) (r : ℝ) (w : ι → ℝ) : Prop :=
  ∑ i, w i = 1 ∧ μ ⬝ᵥ w = r

/-- A frontier portfolio of mean `r`: a portfolio of mean `r` whose variance `w ⬝ᵥ S *ᵥ w` is at
most the variance of each portfolio of mean `r`. -/
def IsFrontier (S : Matrix ι ι ℝ) (μ : ι → ℝ) (r : ℝ) (w : ι → ℝ) : Prop :=
  IsFeasible μ r w ∧ ∀ v, IsFeasible μ r v → w ⬝ᵥ S *ᵥ w ≤ v ⬝ᵥ S *ᵥ v

/-- Unfolding lemma for `IsFeasible`. -/
@[simp]
theorem isFeasible_iff {μ : ι → ℝ} {r : ℝ} {w : ι → ℝ} :
    IsFeasible μ r w ↔ ∑ i, w i = 1 ∧ μ ⬝ᵥ w = r :=
  Iff.rfl

/-- A frontier portfolio is a feasible point at which the variance is least on the feasible
set. -/
theorem isFrontier_iff_isMinOn {S : Matrix ι ι ℝ} {μ : ι → ℝ} {r : ℝ} {w : ι → ℝ} :
    IsFrontier S μ r w ↔
      IsFeasible μ r w ∧ IsMinOn (fun v ↦ v ⬝ᵥ S *ᵥ v) {v | IsFeasible μ r v} w :=
  Iff.rfl

/-- The weights of a portfolio sum to `1`. -/
@[grind →]
theorem IsFeasible.sum_eq_one {μ : ι → ℝ} {r : ℝ} {w : ι → ℝ} (hw : IsFeasible μ r w) :
    ∑ i, w i = 1 :=
  hw.1

/-- A portfolio of mean `r` has mean `r`. -/
@[grind →]
theorem IsFeasible.dotProduct_eq {μ : ι → ℝ} {r : ℝ} {w : ι → ℝ} (hw : IsFeasible μ r w) :
    μ ⬝ᵥ w = r :=
  hw.2

/-- A frontier portfolio of mean `r` has mean `r`. -/
@[grind →]
theorem IsFrontier.isFeasible {S : Matrix ι ι ℝ} {μ : ι → ℝ} {r : ℝ} {w : ι → ℝ}
    (hw : IsFrontier S μ r w) : IsFeasible μ r w :=
  hw.1

/-- The variance of a frontier portfolio of mean `r` is at most the variance of each portfolio
of mean `r`. -/
theorem IsFrontier.dotProduct_mulVec_le {S : Matrix ι ι ℝ} {μ : ι → ℝ} {r : ℝ} {w v : ι → ℝ}
    (hw : IsFrontier S μ r w) (hv : IsFeasible μ r v) : w ⬝ᵥ S *ᵥ w ≤ v ⬝ᵥ S *ᵥ v :=
  hw.2 v hv

/-- The two linear constraints of a portfolio as one matrix equation, with an arbitrary right
side `![a, b]`. -/
private theorem constraints_mulVec_eq_iff {μ : ι → ℝ} {a b : ℝ} {w : ι → ℝ} :
    (of ![(1 : ι → ℝ), μ])ᵀᵀ *ᵥ w = ![a, b] ↔ ∑ i, w i = a ∧ μ ⬝ᵥ w = b := by
  rw [transpose_transpose, cons_mulVec, cons_mulVec, empty_mulVec, one_dotProduct]
  simp [funext_iff, Fin.forall_fin_two]

/-- The two linear constraints of a portfolio as one matrix equation. -/
private theorem isFeasible_iff_mulVec {μ : ι → ℝ} {r : ℝ} {w : ι → ℝ} :
    IsFeasible μ r w ↔ (of ![(1 : ι → ℝ), μ])ᵀᵀ *ᵥ w = ![1, r] := by
  rw [isFeasible_iff, constraints_mulVec_eq_iff]

/-- The variance as the function of `Matrix.isMinOn_dotProduct_mulVec_sub_iff` with linear
term `0`. -/
private theorem isFrontier_iff_isMinOn_sub {S : Matrix ι ι ℝ} {μ : ι → ℝ} {r : ℝ}
    {w : ι → ℝ} (hw : IsFeasible μ r w) :
    IsFrontier S μ r w ↔ IsMinOn (fun v ↦ v ⬝ᵥ S *ᵥ v - 2 * (v ⬝ᵥ 0))
      {v | (of ![(1 : ι → ℝ), μ])ᵀᵀ *ᵥ v = ![1, r]} w := by
  simp only [isFrontier_iff_isMinOn, dotProduct_zero, mul_zero, sub_zero, ← isFeasible_iff_mulVec,
    hw, true_and]

/-- **Frontier portfolios for a positive semidefinite covariance matrix.** A portfolio `w` of
mean `r` is a frontier portfolio if and only if `S *ᵥ w = a • 1 + c • μ` for some reals `a`
and `c`. -/
theorem isFrontier_iff {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {μ : ι → ℝ} {r : ℝ}
    {w : ι → ℝ} (hw : IsFeasible μ r w) :
    IsFrontier S μ r w ↔ ∃ a c : ℝ, S *ᵥ w = a • (1 : ι → ℝ) + c • μ := by
  have hF (m : Fin 2 → ℝ) : (of ![(1 : ι → ℝ), μ])ᵀ *ᵥ m = m 0 • 1 + m 1 • μ := by
    rw [mulVec_transpose]
    simp [vecHead, vecTail]
  rw [isFrontier_iff_isMinOn_sub hw,
    hS.isMinOn_dotProduct_mulVec_sub_iff _ _ (isFeasible_iff_mulVec.1 hw)]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨-m 0, -m 1, ?_⟩
    rw [hF] at hm
    rw [neg_smul, neg_smul, ← neg_add, eq_neg_iff_add_eq_zero, hm]
  · rintro ⟨a, c, h⟩
    refine ⟨![-a, -c], ?_⟩
    rw [hF, h]
    simp only [cons_val_zero, cons_val_one, neg_smul]
    abel

/-- **Existence of frontier portfolios.** For a positive semidefinite covariance matrix, a
frontier portfolio of mean `r` exists when some portfolio has mean `r`. -/
theorem exists_isFrontier {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {μ : ι → ℝ} {r : ℝ}
    (h : ∃ v, IsFeasible μ r v) : ∃ w, IsFrontier S μ r w := by
  obtain ⟨v, hv⟩ := h
  obtain ⟨w, m, hm, hw⟩ := hS.exists_mulVec_add_mulVec_eq_and_transpose_mulVec_eq
    (of ![(1 : ι → ℝ), μ])ᵀ ⟨0, mulVec_zero S⟩ ⟨v, isFeasible_iff_mulVec.1 hv⟩
  have hwf := isFeasible_iff_mulVec.2 hw
  exact ⟨w, (isFrontier_iff_isMinOn_sub hwf).2
    ((hS.isMinOn_dotProduct_mulVec_sub_iff _ _ hw).2 ⟨m, hm⟩)⟩

/-- **Frontier portfolios for an arbitrary matrix.** A portfolio `w` of mean `r` is a frontier
portfolio if and only if, for each direction `d` with `∑ i, d i = 0` and `μ ⬝ᵥ d = 0`,
`d ⬝ᵥ (S + Sᵀ) *ᵥ w = 0` and `0 ≤ d ⬝ᵥ S *ᵥ d`. -/
theorem isFrontier_iff_forall {S : Matrix ι ι ℝ} {μ : ι → ℝ} {r : ℝ} {w : ι → ℝ} :
    IsFrontier S μ r w ↔ IsFeasible μ r w ∧ ∀ d, ∑ i, d i = 0 → μ ⬝ᵥ d = 0 →
      d ⬝ᵥ (S + Sᵀ) *ᵥ w = 0 ∧ 0 ≤ d ⬝ᵥ S *ᵥ d := by
  -- the directions along the set of portfolios of mean `r`
  have hdir (d : ι → ℝ) : (of ![(1 : ι → ℝ), μ])ᵀᵀ *ᵥ d = 0 ↔ ∑ i, d i = 0 ∧ μ ⬝ᵥ d = 0 := by
    rw [← constraints_mulVec_eq_iff, ← cons_zero_zero, ← cons_zero_zero, zero_empty]
  have key (hw : IsFeasible μ r w) : IsFrontier S μ r w ↔ ∀ d, ∑ i, d i = 0 → μ ⬝ᵥ d = 0 →
      d ⬝ᵥ (S + Sᵀ) *ᵥ w = 0 ∧ 0 ≤ d ⬝ᵥ S *ᵥ d := by
    rw [isFrontier_iff_isMinOn_sub hw,
      isMinOn_dotProduct_mulVec_sub_iff _ _ _ (isFeasible_iff_mulVec.1 hw)]
    simp only [hdir, dotProduct_zero, mul_zero, and_imp]
  exact ⟨fun h ↦ ⟨h.1, (key h.1).1 h⟩, fun h ↦ (key h.1).2 h.2⟩

/-- Each affine combination of two portfolios is a portfolio, of the corresponding affine
combination of their means. -/
theorem IsFeasible.affineCombination {μ : ι → ℝ} {r₁ r₂ : ℝ} {w₁ w₂ : ι → ℝ}
    (h₁ : IsFeasible μ r₁ w₁) (h₂ : IsFeasible μ r₂ w₂) (α : ℝ) :
    IsFeasible μ (α * r₁ + (1 - α) * r₂) (α • w₁ + (1 - α) • w₂) := by
  obtain ⟨hs₁, hm₁⟩ := h₁
  obtain ⟨hs₂, hm₂⟩ := h₂
  refine ⟨?_, ?_⟩
  · simp [Finset.sum_add_distrib, ← Finset.mul_sum, hs₁, hs₂]
  · simp [hm₁, hm₂]

/-- **The two-fund theorem.** Each affine combination of two frontier portfolios is a frontier
portfolio for the corresponding affine combination of their means. No hypothesis on `S` is
needed. -/
theorem isFrontier_affineCombination {S : Matrix ι ι ℝ} {μ : ι → ℝ} {r₁ r₂ : ℝ}
    {w₁ w₂ : ι → ℝ} (h₁ : IsFrontier S μ r₁ w₁) (h₂ : IsFrontier S μ r₂ w₂) (α : ℝ) :
    IsFrontier S μ (α * r₁ + (1 - α) * r₂) (α • w₁ + (1 - α) • w₂) := by
  rw [isFrontier_iff_forall] at h₁ h₂ ⊢
  refine ⟨h₁.1.affineCombination h₂.1 α, fun d hs hm ↦ ⟨?_, (h₁.2 d hs hm).2⟩⟩
  simp [mulVec_add, mulVec_smul, (h₁.2 d hs hm).1, (h₂.2 d hs hm).1]

/-- **Uniqueness of frontier portfolios.** For a positive definite covariance matrix, two
frontier portfolios of the same mean are equal. -/
theorem IsFrontier.eq_of_posDef {S : Matrix ι ι ℝ} (hS : S.PosDef) {μ : ι → ℝ} {r : ℝ}
    {w₁ w₂ : ι → ℝ} (h₁ : IsFrontier S μ r w₁) (h₂ : IsFrontier S μ r w₂) : w₁ = w₂ := by
  rw [isFrontier_iff_forall] at h₁ h₂
  obtain ⟨⟨hs₁, hm₁⟩, hd₁⟩ := h₁
  obtain ⟨⟨hs₂, hm₂⟩, hd₂⟩ := h₂
  have hs : ∑ i, (w₁ - w₂) i = 0 := by simp [Finset.sum_sub_distrib, hs₁, hs₂]
  have hm : μ ⬝ᵥ (w₁ - w₂) = 0 := by rw [dotProduct_sub, hm₁, hm₂, sub_self]
  -- the first order conditions at `w₁` and `w₂` give `2 * ((w₁ - w₂) ⬝ᵥ S *ᵥ (w₁ - w₂)) = 0`
  have h : (w₁ - w₂) ⬝ᵥ (S + Sᵀ) *ᵥ (w₁ - w₂) = 0 := by
    rw [mulVec_sub, dotProduct_sub, (hd₁ _ hs hm).1, (hd₂ _ hs hm).1, sub_self]
  rw [add_mulVec, dotProduct_add, dotProduct_transpose_mulVec] at h
  by_contra hne
  have hpos := hS.dotProduct_mulVec_pos (sub_ne_zero.2 hne)
  rw [star_trivial] at hpos
  linarith

/-- The vector `S⁻¹ *ᵥ (a • 1 + c • μ)` is a frontier portfolio of mean `r` when it satisfies
the two constraints, written with the entries of `S⁻¹`. -/
private theorem isFrontier_inv_mulVec [DecidableEq ι] {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {μ : ι → ℝ} {r a c : ℝ}
    (h₁ : a * ((1 : ι → ℝ) ⬝ᵥ S⁻¹ *ᵥ 1) + c * ((1 : ι → ℝ) ⬝ᵥ S⁻¹ *ᵥ μ) = 1)
    (h₂ : a * ((1 : ι → ℝ) ⬝ᵥ S⁻¹ *ᵥ μ) + c * (μ ⬝ᵥ S⁻¹ *ᵥ μ) = r) :
    IsFrontier S μ r (S⁻¹ *ᵥ (a • 1 + c • μ)) := by
  have hB : μ ⬝ᵥ S⁻¹ *ᵥ 1 = (1 : ι → ℝ) ⬝ᵥ S⁻¹ *ᵥ μ := by
    rw [← dotProduct_transpose_mulVec S⁻¹ μ 1, hS.inv.isHermitian.isSymm.eq]
  have hw : IsFeasible μ r (S⁻¹ *ᵥ (a • 1 + c • μ)) := by
    refine ⟨?_, ?_⟩ <;>
      simp only [← one_dotProduct, mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul,
        smul_eq_mul, hB]
    · linarith
    · linarith
  exact (isFrontier_iff hS.posSemidef hw).2
    ⟨a, c, mulVec_nonsing_inv_mulVec hS.det_pos.ne'.isUnit _⟩

/-- **The nondegenerate mean-variance frontier.** Let `S` be positive definite and let `1` and
`μ` be linearly independent. With `A = μ ⬝ᵥ S⁻¹ *ᵥ μ`, `B = 1 ⬝ᵥ S⁻¹ *ᵥ μ`,
`C = 1 ⬝ᵥ S⁻¹ *ᵥ 1` and `D = A C - B²`, a vector `w` is a frontier portfolio of mean `r` if and
only if `w = S⁻¹ *ᵥ (((A - B r) / D) • 1 + ((C r - B) / D) • μ)`, and its variance is then
`(C r² - 2 B r + A) / D`. -/
theorem isFrontier_iff_eq_and_variance_of_posDef [DecidableEq ι] {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {μ : ι → ℝ} (hind : LinearIndependent ℝ ![(1 : ι → ℝ), μ]) (r : ℝ) (w : ι → ℝ) :
    let A := μ ⬝ᵥ (S⁻¹ *ᵥ μ)
    let B := (1 : ι → ℝ) ⬝ᵥ (S⁻¹ *ᵥ μ)
    let C := (1 : ι → ℝ) ⬝ᵥ (S⁻¹ *ᵥ (1 : ι → ℝ))
    let D := A * C - B ^ 2
    (IsFrontier S μ r w ↔
        w = S⁻¹ *ᵥ (((A - B * r) / D) • (1 : ι → ℝ) + ((C * r - B) / D) • μ)) ∧
      (IsFrontier S μ r w → w ⬝ᵥ (S *ᵥ w) = (C * r ^ 2 - 2 * B * r + A) / D) := by
  intro A B C D
  have hD : D ≠ 0 := by
    have h := hS.inv.star_dotProduct_mulVec_mul_lt hind
    simp only [star_trivial] at h
    exact (sub_pos.2 (by linarith)).ne'
  have hstar := isFrontier_inv_mulVec (μ := μ) (r := r) (a := (A - B * r) / D)
    (c := (C * r - B) / D) hS (by field_simp; ring) (by field_simp; ring)
  have hvar : w = S⁻¹ *ᵥ (((A - B * r) / D) • (1 : ι → ℝ) + ((C * r - B) / D) • μ) →
      w ⬝ᵥ (S *ᵥ w) = (C * r ^ 2 - 2 * B * r + A) / D := by
    rintro rfl
    obtain ⟨⟨hs, hm⟩, -⟩ := hstar
    rw [mulVec_nonsing_inv_mulVec hS.det_pos.ne'.isUnit]
    simp only [dotProduct_add, dotProduct_smul, dotProduct_one, hs, dotProduct_comm _ μ, hm,
      smul_eq_mul]
    field_simp
    ring
  refine ⟨⟨fun h ↦ h.eq_of_posDef hS hstar, ?_⟩, fun h ↦ hvar (h.eq_of_posDef hS hstar)⟩
  rintro rfl
  exact hstar

end TauCeti.Finance
