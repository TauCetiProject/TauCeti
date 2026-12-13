/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Kronecker
public import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.OperatorMean
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.OperatorMonotone.Rpow
import TauCeti.Analysis.Matrix.OperatorPerspective
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Topology.Instances.Matrix

/-!
# Lieb's concavity theorem, tensor form

For `p, q ≥ 0` with `p + q ≤ 1`, the map `(A, B) ↦ A ^ p ⊗ₖ B ^ q` is jointly concave on pairs of
positive semidefinite matrices, in the Loewner order: for `t ∈ [0, 1]`,

`(1 - t) • (A₀ ^ p ⊗ₖ B₀ ^ q) + t • (A₁ ^ p ⊗ₖ B₁ ^ q) ≤ Aₜ ^ p ⊗ₖ Bₜ ^ q`,

where `Aₜ = (1 - t) • A₀ + t • A₁` and `Bₜ = (1 - t) • B₀ + t • B₁`. Powers are real powers
`cfc (fun x : ℝ ↦ x ^ p)`. This is the tensor form of Lieb's concavity theorem; its trace forms
`Tr (Kᴴ A ^ p K B ^ q)` follow from it through `vec K`.

## Main results

* `Matrix.PosDef.wgm_one_kronecker_kronecker_one`: the commuting pair `1 ⊗ₖ B` and `A ⊗ₖ 1` of
  positive definite matrices has weighted geometric mean `A ^ p ⊗ₖ B ^ (1 - p)`.
* `TauCeti.kronecker_rpow_jointly_concave`: Lieb's concavity theorem in tensor form.

## Implementation notes

For `q = 1 - p` and positive definite arguments, `A ^ p ⊗ₖ B ^ (1 - p)` is the operator
perspective of `t ↦ t ^ p` at the commuting pair `C = A ⊗ₖ 1`, `D = 1 ⊗ₖ B`, which is
`D (C D⁻¹) ^ p` by `TauCeti.opMean_of_commute`. Since `t ↦ t ^ p` is operator concave, the
operator perspective of its negative is jointly convex
(`TauCeti.IsOperatorConvexOn.opMean_sum_smul_le`), and `(1 - t) • (A₀ ⊗ₖ 1) + t • (A₁ ⊗ₖ 1)` is
`Aₜ ⊗ₖ 1`, while `(1 - t) • (1 ⊗ₖ B₀) + t • (1 ⊗ₖ B₁)` is `1 ⊗ₖ Bₜ`.

For `0 < r = p + q < 1`, the factors commute, so
`A ^ p ⊗ₖ B ^ q = (A ^ (p / r) ⊗ₖ B ^ (q / r)) ^ r`, and `X ↦ X ^ r` is operator monotone and
operator concave: concavity, then the case `p / r + q / r = 1` under the monotone `X ↦ X ^ r`,
give the claim (Bhatia's hint to Exercise IX.6.4). For `p = q = 0`
both sides are `1`. Positive semidefinite arguments are the limits of `A + ε • 1` and `B + ε • 1`
as `ε → 0⁺`, and the real powers with nonnegative exponent are continuous on Hermitian matrices.

## References

* R. Bhatia, *Matrix Analysis*, Graduate Texts in Mathematics 169, Springer, 1997, Theorem IX.6.3,
  p. 273, and Exercise IX.6.4, p. 274.
* B. Simon, *Loewner's Theorem on Monotone Matrix Functions*, Grundlehren der mathematischen
  Wissenschaften 354, Springer, 2019, Theorem 38.3, p. 388.
* J. A. Tropp, *An Introduction to Matrix Concentration Inequalities*, Foundations and Trends in
  Machine Learning 8, 2015, Definition 8.6.1 and (8.6.1), p. 194.
-/

public section

open CFC Ring Set Filter Topology
open scoped Kronecker MatrixOrder ComplexOrder

namespace Matrix

variable {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- **The commuting perspective at a tensor pair.** For positive definite `A` and `B`, the
weighted geometric mean of the commuting pair `1 ⊗ₖ B` and `A ⊗ₖ 1` is
`A ^ p ⊗ₖ B ^ (1 - p)`. -/
theorem PosDef.wgm_one_kronecker_kronecker_one {A : Matrix ι ι 𝕜} {B : Matrix κ κ 𝕜}
    (hA : A.PosDef) (hB : B.PosDef) (p : ℝ) :
    TauCeti.wgm p ((1 : Matrix ι ι 𝕜) ⊗ₖ B) (A ⊗ₖ (1 : Matrix κ κ 𝕜)) =
      cfc (fun x : ℝ ↦ x ^ p) A ⊗ₖ cfc (fun x : ℝ ↦ x ^ (1 - p)) B := by
  have hcomm : Commute ((1 : Matrix ι ι 𝕜) ⊗ₖ B) (A ⊗ₖ (1 : Matrix κ κ 𝕜)) := by
    rw [Commute, SemiconjBy, ← mul_kronecker_mul, ← mul_kronecker_mul, mul_one, one_mul,
      mul_one, one_mul]
  have hinv : ((1 : Matrix ι ι 𝕜) ⊗ₖ B)⁻¹ʳ = (1 : Matrix ι ι 𝕜) ⊗ₖ B⁻¹ := by
    rw [← nonsing_inv_eq_ringInverse, inv_kronecker, inv_one]
  have hB' : IsStrictlyPositive B := isStrictlyPositive_iff_posDef.2 hB
  -- `B * (B⁻¹) ^ p = B ^ (1 - p)` in the functional calculus of `B`.
  have hpow : B * cfc (fun x : ℝ ↦ x ^ p) B⁻¹ = cfc (fun x : ℝ ↦ x ^ (1 - p)) B := by
    have hc {f : ℝ → ℝ} : ContinuousOn f (spectrum ℝ B) := B.finite_real_spectrum.continuousOn _
    calc B * cfc (fun x : ℝ ↦ x ^ p) B⁻¹
        = cfc (fun x : ℝ ↦ x) B * cfc (fun x : ℝ ↦ x⁻¹ ^ p) B := by
          rw [cfc_id' ℝ B, nonsing_inv_eq_ringInverse,
            ← cfc_ringInverse_id (R := ℝ) B hB'.isUnit,
            ← cfc_comp' _ _ B ((B.finite_real_spectrum.image _).continuousOn _) hc]
      _ = cfc (fun x : ℝ ↦ x ^ (1 - p)) B := by
          rw [← cfc_mul _ _ B hc hc]
          refine cfc_congr fun x hx ↦ ?_
          have hx : 0 < x := hB'.spectrum_pos hx
          rw [Real.inv_rpow hx.le, Real.rpow_sub hx, Real.rpow_one, div_eq_mul_inv]
  rw [TauCeti.wgm_def,
    TauCeti.opMean_of_commute _ hcomm (PosDef.one.kronecker hB).posSemidef.nonneg, hinv,
    ← mul_kronecker_mul, mul_one, one_mul, hA.cfc_rpow_kronecker hB.inv, ← mul_kronecker_mul,
    one_mul, hpow]

end Matrix

namespace TauCeti

open Matrix

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Lieb's concavity for `q = 1 - p` on positive definite matrices, from the joint convexity of
the operator perspective of `t ↦ -t ^ p`. -/
private theorem kronecker_rpow_one_sub_jointly_concave_of_posDef {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    {A₀ A₁ : Matrix ι ι ℂ} {B₀ B₁ : Matrix κ κ ℂ} (hA₀ : A₀.PosDef) (hA₁ : A₁.PosDef)
    (hB₀ : B₀.PosDef) (hB₁ : B₁.PosDef) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (1 - t) • (cfc (fun x : ℝ ↦ x ^ p) A₀ ⊗ₖ cfc (fun x : ℝ ↦ x ^ (1 - p)) B₀) +
        t • (cfc (fun x : ℝ ↦ x ^ p) A₁ ⊗ₖ cfc (fun x : ℝ ↦ x ^ (1 - p)) B₁) ≤
      cfc (fun x : ℝ ↦ x ^ p) ((1 - t) • A₀ + t • A₁) ⊗ₖ
        cfc (fun x : ℝ ↦ x ^ (1 - p)) ((1 - t) • B₀ + t • B₁) := by
  have hf : IsOperatorConvexOn (fun x : ℝ ↦ -x ^ p) (Ioi 0) :=
    (isOperatorConvexOn_neg_iff.2 (isOperatorConcaveOn_rpow hp)).mono Ioi_subset_Ici_self
  have h := hf.opMean_sum_smul_le (θ := ![1 - t, t])
    (Fin.forall_fin_two.2 ⟨sub_nonneg.2 ht.2, ht.1⟩)
    (C := ![A₀ ⊗ₖ (1 : Matrix κ κ ℂ), A₁ ⊗ₖ (1 : Matrix κ κ ℂ)])
    (D := ![(1 : Matrix ι ι ℂ) ⊗ₖ B₀, (1 : Matrix ι ι ℂ) ⊗ₖ B₁])
    (Fin.forall_fin_two.2 ⟨hA₀.kronecker .one, hA₁.kronecker .one⟩)
    (Fin.forall_fin_two.2 ⟨PosDef.one.kronecker hB₀, PosDef.one.kronecker hB₁⟩)
  -- The operator perspective of `t ↦ -t ^ p` is the negative weighted geometric mean.
  have hneg (a b : Matrix (ι × κ) (ι × κ) ℂ) : opMean (fun x : ℝ ↦ -x ^ p) a b = -wgm p a b := by
    simpa [wgm_def] using opMean_const_mul (-1) (f := fun x : ℝ ↦ x ^ p) (a := a) (b := b)
  have hC : (1 - t) • (A₀ ⊗ₖ (1 : Matrix κ κ ℂ)) + t • (A₁ ⊗ₖ (1 : Matrix κ κ ℂ)) =
      ((1 - t) • A₀ + t • A₁) ⊗ₖ (1 : Matrix κ κ ℂ) := by
    rw [add_kronecker, smul_kronecker, smul_kronecker]
  have hD : (1 - t) • ((1 : Matrix ι ι ℂ) ⊗ₖ B₀) + t • ((1 : Matrix ι ι ℂ) ⊗ₖ B₁) =
      (1 : Matrix ι ι ℂ) ⊗ₖ ((1 - t) • B₀ + t • B₁) := by
    rw [kronecker_add, kronecker_smul, kronecker_smul]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hneg, hC, hD,
    smul_neg, ← neg_add, neg_le_neg_iff] at h
  rwa [(hA₀.one_sub_smul_add_smul hA₁ ht).wgm_one_kronecker_kronecker_one
    (hB₀.one_sub_smul_add_smul hB₁ ht), hA₀.wgm_one_kronecker_kronecker_one hB₀,
    hA₁.wgm_one_kronecker_kronecker_one hB₁] at h

/-- A real power of a positive definite matrix is positive definite. -/
private theorem posDef_cfc_rpow {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    (hA : A.PosDef) (s : ℝ) : (cfc (fun x : ℝ ↦ x ^ s) A).PosDef := by
  have hA' : IsStrictlyPositive A := isStrictlyPositive_iff_posDef.2 hA
  rw [← rpow_eq_cfc_real hA'.nonneg]
  exact isStrictlyPositive_iff_posDef.1 (IsStrictlyPositive.rpow A s)

/-- `r`-th powers of Kronecker products of real powers of positive definite matrices. -/
private theorem cfc_rpow_kronecker_cfc_rpow {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ} (hA : A.PosDef)
    (hB : B.PosDef) (r s s' : ℝ) :
    cfc (fun x : ℝ ↦ x ^ r) (cfc (fun x : ℝ ↦ x ^ s) A ⊗ₖ cfc (fun x : ℝ ↦ x ^ s') B) =
      cfc (fun x : ℝ ↦ x ^ (s * r)) A ⊗ₖ cfc (fun x : ℝ ↦ x ^ (s' * r)) B := by
  have hA' : IsStrictlyPositive A := isStrictlyPositive_iff_posDef.2 hA
  have hB' : IsStrictlyPositive B := isStrictlyPositive_iff_posDef.2 hB
  rw [(posDef_cfc_rpow hA s).cfc_rpow_kronecker (posDef_cfc_rpow hB s') r,
    ← rpow_eq_cfc_real hA'.nonneg, ← rpow_eq_cfc_real hB'.nonneg, ← rpow_eq_cfc_real rpow_nonneg,
    ← rpow_eq_cfc_real rpow_nonneg, rpow_rpow A s r, rpow_rpow B s' r, rpow_eq_cfc_real hA'.nonneg,
    rpow_eq_cfc_real hB'.nonneg]

/-- Lieb's concavity on positive definite matrices, for `p + q ≤ 1`. For `0 < r = p + q`,
`A ^ p ⊗ₖ B ^ q` is the `r`-th power of `A ^ (p / r) ⊗ₖ B ^ (1 - p / r)`, and `X ↦ X ^ r` is
operator concave and operator monotone. -/
private theorem kronecker_rpow_jointly_concave_of_posDef {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p + q ≤ 1) {A₀ A₁ : Matrix ι ι ℂ} {B₀ B₁ : Matrix κ κ ℂ} (hA₀ : A₀.PosDef)
    (hA₁ : A₁.PosDef) (hB₀ : B₀.PosDef) (hB₁ : B₁.PosDef) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (1 - t) • (cfc (fun x : ℝ ↦ x ^ p) A₀ ⊗ₖ cfc (fun x : ℝ ↦ x ^ q) B₀) +
        t • (cfc (fun x : ℝ ↦ x ^ p) A₁ ⊗ₖ cfc (fun x : ℝ ↦ x ^ q) B₁) ≤
      cfc (fun x : ℝ ↦ x ^ p) ((1 - t) • A₀ + t • A₁) ⊗ₖ
        cfc (fun x : ℝ ↦ x ^ q) ((1 - t) • B₀ + t • B₁) := by
  have hAt := hA₀.one_sub_smul_add_smul hA₁ ht
  have hBt := hB₀.one_sub_smul_add_smul hB₁ ht
  rcases (add_nonneg hp hq).eq_or_lt with hr | hr
  · -- `p = q = 0`: every power is `1`, and both sides are `1`.
    obtain ⟨rfl, rfl⟩ := (add_eq_zero_iff_of_nonneg hp hq).1 hr.symm
    simp only [Real.rpow_zero, cfc_const_one ℝ _ hA₀.isHermitian.isSelfAdjoint,
      cfc_const_one ℝ _ hA₁.isHermitian.isSelfAdjoint,
      cfc_const_one ℝ _ hB₀.isHermitian.isSelfAdjoint,
      cfc_const_one ℝ _ hB₁.isHermitian.isSelfAdjoint,
      cfc_const_one ℝ _ hAt.isHermitian.isSelfAdjoint,
      cfc_const_one ℝ _ hBt.isHermitian.isSelfAdjoint, ← add_smul, sub_add_cancel, one_smul,
      le_refl]
  set r := p + q with hr_def
  have hr1 : r ∈ Icc (0 : ℝ) 1 := ⟨hr.le, hpq⟩
  have hp' : p / r ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hp hr.le, (div_le_one hr).2 (le_add_of_nonneg_right hq)⟩
  have hpr : p / r * r = p := div_mul_cancel₀ p hr.ne'
  have hqr : (1 - p / r) * r = q := by rw [sub_mul, one_mul, hpr, hr_def, add_sub_cancel_left]
  -- `X C D = C ^ (p / r) ⊗ₖ D ^ (1 - p / r)`, whose `r`-th power is `C ^ p ⊗ₖ D ^ q`.
  set X : Matrix ι ι ℂ → Matrix κ κ ℂ → Matrix (ι × κ) (ι × κ) ℂ := fun C D ↦
    cfc (fun x : ℝ ↦ x ^ (p / r)) C ⊗ₖ cfc (fun x : ℝ ↦ x ^ (1 - p / r)) D
  have hXr {C : Matrix ι ι ℂ} {D : Matrix κ κ ℂ} (hC : C.PosDef) (hD : D.PosDef) :
      cfc (fun x : ℝ ↦ x ^ r) (X C D) =
        cfc (fun x : ℝ ↦ x ^ p) C ⊗ₖ cfc (fun x : ℝ ↦ x ^ q) D := by
    rw [cfc_rpow_kronecker_cfc_rpow hC hD, hpr, hqr]
  have hX {C : Matrix ι ι ℂ} {D : Matrix κ κ ℂ} (hC : C.PosDef) (hD : D.PosDef) :
      (X C D).PosDef :=
    (posDef_cfc_rpow hC _).kronecker (posDef_cfc_rpow hD _)
  have hspec {Y : Matrix (ι × κ) (ι × κ) ℂ} (hY : Y.PosSemidef) : spectrum ℝ Y ⊆ Ici 0 :=
    (StarOrderedRing.nonneg_iff_spectrum_nonneg Y hY.isHermitian.isSelfAdjoint).1 hY.nonneg
  have hX₀ := hX hA₀ hB₀
  have hX₁ := hX hA₁ hB₁
  have hXt := (hX₀.one_sub_smul_add_smul hX₁ ht).posSemidef
  -- Concavity of `X ↦ X ^ r`, then the case `p / r + (1 - p / r) = 1` under its monotonicity.
  calc (1 - t) • (cfc (fun x : ℝ ↦ x ^ p) A₀ ⊗ₖ cfc (fun x : ℝ ↦ x ^ q) B₀) +
        t • (cfc (fun x : ℝ ↦ x ^ p) A₁ ⊗ₖ cfc (fun x : ℝ ↦ x ^ q) B₁)
      = (1 - t) • cfc (fun x : ℝ ↦ x ^ r) (X A₀ B₀) + t • cfc (fun x : ℝ ↦ x ^ r) (X A₁ B₁) := by
        rw [hXr hA₀ hB₀, hXr hA₁ hB₁]
    _ ≤ cfc (fun x : ℝ ↦ x ^ r) ((1 - t) • X A₀ B₀ + t • X A₁ B₁) :=
        (isOperatorConcaveOn_rpow hr1).le_cfc_one_sub_smul_add_smul hX₀.isHermitian
          hX₁.isHermitian (hspec hX₀.posSemidef) (hspec hX₁.posSemidef) ht
    _ ≤ cfc (fun x : ℝ ↦ x ^ r) (X ((1 - t) • A₀ + t • A₁) ((1 - t) • B₀ + t • B₁)) :=
        (isOperatorMonotoneOn_rpow hr1).cfc_le_cfc (hspec hXt)
          (hspec (hX hAt hBt).posSemidef)
          (kronecker_rpow_one_sub_jointly_concave_of_posDef hp' hA₀ hA₁ hB₀ hB₁ ht)
    _ = _ := hXr hAt hBt

/-- Along `ε ↦ A + ε • 1`, the real powers of a Hermitian matrix with nonnegative exponent vary
continuously. -/
private theorem continuous_cfc_rpow_add_smul_one {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {p : ℝ} (hp : 0 ≤ p) :
    Continuous fun ε : ℝ ↦ cfc (fun x : ℝ ↦ x ^ p) (A + ε • (1 : Matrix n n ℂ)) :=
  (continuousOn_matrix_cfc (Real.continuous_rpow_const hp)).comp_continuous (by fun_prop)
    fun ε ↦ hA.add (isHermitian_one.smul (IsSelfAdjoint.all ε))

/-- **Lieb's concavity theorem, tensor form.** For `p, q ≥ 0` with `p + q ≤ 1`, the map
`(A, B) ↦ A ^ p ⊗ₖ B ^ q` is jointly concave on pairs of positive semidefinite matrices: for
`t ∈ [0, 1]`,
`(1 - t) • (A₀ ^ p ⊗ₖ B₀ ^ q) + t • (A₁ ^ p ⊗ₖ B₁ ^ q) ≤ Aₜ ^ p ⊗ₖ Bₜ ^ q`, where
`Aₜ = (1 - t) • A₀ + t • A₁` and `Bₜ = (1 - t) • B₀ + t • B₁`. -/
theorem kronecker_rpow_jointly_concave {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1)
    {A₀ A₁ : Matrix ι ι ℂ} {B₀ B₁ : Matrix κ κ ℂ} (hA₀ : A₀.PosSemidef) (hA₁ : A₁.PosSemidef)
    (hB₀ : B₀.PosSemidef) (hB₁ : B₁.PosSemidef) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (1 - t) • (cfc (fun x : ℝ ↦ x ^ p) A₀ ⊗ₖ cfc (fun x : ℝ ↦ x ^ q) B₀) +
        t • (cfc (fun x : ℝ ↦ x ^ p) A₁ ⊗ₖ cfc (fun x : ℝ ↦ x ^ q) B₁) ≤
      cfc (fun x : ℝ ↦ x ^ p) ((1 - t) • A₀ + t • A₁) ⊗ₖ
        cfc (fun x : ℝ ↦ x ^ q) ((1 - t) • B₀ + t • B₁) := by
  -- Regularize by `ε • 1` and let `ε → 0⁺`; the regularized arguments are positive definite.
  set At := (1 - t) • A₀ + t • A₁
  set Bt := (1 - t) • B₀ + t • B₁
  have hAt : At.PosSemidef := (hA₀.smul (sub_nonneg.2 ht.2)).add (hA₁.smul ht.1)
  have hBt : Bt.PosSemidef := (hB₀.smul (sub_nonneg.2 ht.2)).add (hB₁.smul ht.1)
  have hL : Tendsto (fun ε : ℝ ↦
      (1 - t) • (cfc (fun x : ℝ ↦ x ^ p) (A₀ + ε • 1) ⊗ₖ cfc (fun x : ℝ ↦ x ^ q) (B₀ + ε • 1)) +
        t • (cfc (fun x : ℝ ↦ x ^ p) (A₁ + ε • 1) ⊗ₖ cfc (fun x : ℝ ↦ x ^ q) (B₁ + ε • 1)))
      (𝓝[>] 0) (𝓝 ((1 - t) • (cfc (fun x : ℝ ↦ x ^ p) A₀ ⊗ₖ cfc (fun x : ℝ ↦ x ^ q) B₀) +
        t • (cfc (fun x : ℝ ↦ x ^ p) A₁ ⊗ₖ cfc (fun x : ℝ ↦ x ^ q) B₁))) := by
    have hc : Continuous fun ε : ℝ ↦
        (1 - t) • (cfc (fun x : ℝ ↦ x ^ p) (A₀ + ε • 1) ⊗ₖ cfc (fun x : ℝ ↦ x ^ q) (B₀ + ε • 1)) +
          t • (cfc (fun x : ℝ ↦ x ^ p) (A₁ + ε • 1) ⊗ₖ cfc (fun x : ℝ ↦ x ^ q) (B₁ + ε • 1)) :=
      (((continuous_cfc_rpow_add_smul_one hA₀.isHermitian hp).matrix_kronecker
        (continuous_cfc_rpow_add_smul_one hB₀.isHermitian hq)).const_smul (1 - t)).add
        (((continuous_cfc_rpow_add_smul_one hA₁.isHermitian hp).matrix_kronecker
          (continuous_cfc_rpow_add_smul_one hB₁.isHermitian hq)).const_smul t)
    have h := hc.tendsto 0
    simpa only [zero_smul, add_zero] using h.mono_left nhdsWithin_le_nhds
  have hR : Tendsto (fun ε : ℝ ↦
      cfc (fun x : ℝ ↦ x ^ p) (At + ε • 1) ⊗ₖ cfc (fun x : ℝ ↦ x ^ q) (Bt + ε • 1))
      (𝓝[>] 0) (𝓝 (cfc (fun x : ℝ ↦ x ^ p) At ⊗ₖ cfc (fun x : ℝ ↦ x ^ q) Bt)) := by
    have h := ((continuous_cfc_rpow_add_smul_one hAt.isHermitian hp).matrix_kronecker
      (continuous_cfc_rpow_add_smul_one hBt.isHermitian hq)).tendsto 0
    simpa only [zero_smul, add_zero] using h.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto hL hR (eventually_nhdsWithin_of_forall fun ε hε ↦ ?_)
  have hAε : (1 - t) • (A₀ + ε • 1) + t • (A₁ + ε • 1) = At + ε • (1 : Matrix ι ι ℂ) := by
    module
  have hBε : (1 - t) • (B₀ + ε • 1) + t • (B₁ + ε • 1) = Bt + ε • (1 : Matrix κ κ ℂ) := by
    module
  have hι : (ε • (1 : Matrix ι ι ℂ)).PosDef := PosDef.one.smul hε
  have hκ : (ε • (1 : Matrix κ κ ℂ)).PosDef := PosDef.one.smul hε
  beta_reduce
  rw [← hAε, ← hBε]
  exact kronecker_rpow_jointly_concave_of_posDef hp hq hpq (PosDef.posSemidef_add hA₀ hι)
    (PosDef.posSemidef_add hA₁ hι) (PosDef.posSemidef_add hB₀ hκ) (PosDef.posSemidef_add hB₁ hκ) ht

end TauCeti
