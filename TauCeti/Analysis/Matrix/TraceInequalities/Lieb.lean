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
import TauCeti.Analysis.Matrix.OperatorMonotone.Rpow.Range
import TauCeti.Analysis.Matrix.OperatorPerspective
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Rpow
import TauCeti.Analysis.Matrix.WeightedGeometricMean
import TauCeti.LinearAlgebra.Matrix.Vec
import TauCeti.Topology.Instances.Matrix

/-!
# Lieb's concavity and Ando's convexity theorems, tensor and trace forms

For `p, q ≥ 0` with `p + q ≤ 1`, the map `(A, B) ↦ A ^ p ⊗ₖ B ^ q` is jointly concave on pairs of
positive semidefinite matrices, in the Loewner order: for `t ∈ [0, 1]`,

`(1 - t) • (A₀ ^ p ⊗ₖ B₀ ^ q) + t • (A₁ ^ p ⊗ₖ B₁ ^ q) ≤ Aₜ ^ p ⊗ₖ Bₜ ^ q`,

where `Aₜ = (1 - t) • A₀ + t • A₁` and `Bₜ = (1 - t) • B₀ + t • B₁`. Powers are real powers
`cfc (fun x : ℝ ↦ x ^ p)`. This is the tensor form of Lieb's concavity theorem. Its trace form,
for a rectangular matrix `K`, is the joint concavity of `(A, B) ↦ re Tr (Kᴴ A ^ p K B ^ q)`.

Ando's convexity theorem is the convex counterpart: for `α ∈ [-1, 0] ∪ [1, 2]`, the map
`(A, B) ↦ A ^ α ⊗ₖ B ^ (1 - α)` is jointly convex on pairs of positive definite matrices, and so
is `(A, B) ↦ re Tr (Kᴴ A ^ α K B ^ (1 - α))`. Together the two theorems make Hasegawa's
divergences `(re Tr (A ^ α B ^ (1 - α)) - re Tr A) / (α (α - 1))` jointly convex for every
`α ∈ [-1, 2]` other than `0` and `1`. At those two points the Lean statement holds trivially,
since its denominator vanishes and `x / 0 = 0`. Limits are not treated here: as `α → 1` the
divergence tends to the relative entropy `D(A ‖ B)`, while as `α → 0` its numerator tends to
`re Tr B - re Tr A`, so a limit exists only when `Tr A = Tr B`, and is then `D(B ‖ A)`.

## Main results

* `TauCeti.kronecker_rpow_jointly_concave`: Lieb's concavity theorem in tensor form;
* `TauCeti.re_trace_lieb_jointly_concave`: Lieb's concavity theorem in trace form;
* `TauCeti.kronecker_rpow_jointly_convex`: Ando's convexity theorem in tensor form;
* `TauCeti.re_trace_ando_jointly_convex`: Ando's convexity theorem in trace form;
* `TauCeti.re_trace_hasegawa_jointly_convex`: joint convexity of Hasegawa's divergences.

## Implementation notes

For `q = 1 - p` and positive definite arguments, `A ^ p ⊗ₖ B ^ (1 - p)` is the operator
perspective of `t ↦ t ^ p` at the commuting pair `C = A ⊗ₖ 1`, `D = 1 ⊗ₖ B`
(`Matrix.PosDef.wgm_one_kronecker_kronecker_one`). Since `t ↦ t ^ p` is operator concave, the
operator perspective of its negative is jointly convex
(`TauCeti.IsOperatorConvexOn.opMean_sum_smul_le`), and `(1 - t) • (A₀ ⊗ₖ 1) + t • (A₁ ⊗ₖ 1)` is
`Aₜ ⊗ₖ 1`, while `(1 - t) • (1 ⊗ₖ B₀) + t • (1 ⊗ₖ B₁)` is `1 ⊗ₖ Bₜ`. Ando's tensor form is the
same argument for `t ↦ t ^ α`, which is operator convex on `(0, ∞)` exactly for
`α ∈ [-1, 0] ∪ [1, 2]` (`TauCeti.isOperatorConvexOn_rpow_iff`).

For `0 < r = p + q < 1`, the factors commute, so
`A ^ p ⊗ₖ B ^ q = (A ^ (p / r) ⊗ₖ B ^ (q / r)) ^ r`, and `X ↦ X ^ r` is operator monotone and
operator concave: concavity, then the case `p / r + q / r = 1` under the monotone `X ↦ X ^ r`,
give the claim (Bhatia's hint to Exercise IX.6.4). For `p = q = 0`
both sides are `1`. Positive semidefinite arguments are the limits of `A + ε • 1` and `B + ε • 1`
as `ε → 0⁺`, and the real powers with nonnegative exponent are continuous on Hermitian matrices.

The trace form follows from the tensor form applied to `(Bᵀ, A)`: with the vectorization `vec K`,
`Tr (Kᴴ X K Y) = ⟨vec K, (Yᵀ ⊗ₖ X) vec K⟩` (`Matrix.star_vec_dotProduct_kronecker_mulVec_vec`),
transposition preserves positive semidefiniteness and commutes with the functional calculus
(`Matrix.cfc_transpose`), and a Loewner inequality pairs with `vec K` to an inequality of real
parts. Ando's trace form is obtained in the same way, since the range of exponents is symmetric
under `α ↦ 1 - α`. For Hasegawa's divergences the trace term is concave for `α ∈ [0, 1]`, where
`α (α - 1) ≤ 0`, and convex otherwise, where `α (α - 1) ≥ 0`, while `re Tr A` is linear.

## References

* T. Ando, *Concavity of certain maps on positive definite matrices and applications to Hadamard
  products*, Linear Algebra Appl. 26 (1979), 203–241.
* R. Bhatia, *Matrix Analysis*, Graduate Texts in Mathematics 169, Springer, 1997, Theorem IX.6.1,
  p. 271, Theorem IX.6.3, p. 273, and Exercise IX.6.4, p. 274.
* B. Simon, *Loewner's Theorem on Monotone Matrix Functions*, Grundlehren der mathematischen
  Wissenschaften 354, Springer, 2019, Theorem 38.2, p. 387, Theorem 38.3 and (38.17), p. 388,
  Theorem 40.1, p. 395, and the Notes to Chapter 40, p. 396.
* J. A. Tropp, *An Introduction to Matrix Concentration Inequalities*, Foundations and Trends in
  Machine Learning 8, 2015, Definition 8.6.1 and (8.6.1), p. 194.
-/

public section

open CFC Set Filter Topology
open scoped Kronecker MatrixOrder ComplexOrder

namespace TauCeti

open Matrix

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The joint convexity of the operator perspective of an operator convex `f` at the commuting
tensor pairs `C = A ⊗ₖ 1`, `D = 1 ⊗ₖ B`, where convex combinations of such pairs are again
pairs of this form. -/
private theorem opMean_one_kronecker_kronecker_one_le {f : ℝ → ℝ}
    (hf : IsOperatorConvexOn f (Ioi 0)) {A₀ A₁ : Matrix ι ι ℂ} {B₀ B₁ : Matrix κ κ ℂ}
    (hA₀ : A₀.PosDef) (hA₁ : A₁.PosDef) (hB₀ : B₀.PosDef) (hB₁ : B₁.PosDef) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    opMean f ((1 : Matrix ι ι ℂ) ⊗ₖ ((1 - t) • B₀ + t • B₁))
        (((1 - t) • A₀ + t • A₁) ⊗ₖ (1 : Matrix κ κ ℂ)) ≤
      (1 - t) • opMean f ((1 : Matrix ι ι ℂ) ⊗ₖ B₀) (A₀ ⊗ₖ (1 : Matrix κ κ ℂ)) +
        t • opMean f ((1 : Matrix ι ι ℂ) ⊗ₖ B₁) (A₁ ⊗ₖ (1 : Matrix κ κ ℂ)) := by
  have h := hf.opMean_sum_smul_le (θ := ![1 - t, t])
    (Fin.forall_fin_two.2 ⟨sub_nonneg.2 ht.2, ht.1⟩)
    (C := ![A₀ ⊗ₖ (1 : Matrix κ κ ℂ), A₁ ⊗ₖ (1 : Matrix κ κ ℂ)])
    (D := ![(1 : Matrix ι ι ℂ) ⊗ₖ B₀, (1 : Matrix ι ι ℂ) ⊗ₖ B₁])
    (Fin.forall_fin_two.2 ⟨hA₀.kronecker .one, hA₁.kronecker .one⟩)
    (Fin.forall_fin_two.2 ⟨PosDef.one.kronecker hB₀, PosDef.one.kronecker hB₁⟩)
  have hC : (1 - t) • (A₀ ⊗ₖ (1 : Matrix κ κ ℂ)) + t • (A₁ ⊗ₖ (1 : Matrix κ κ ℂ)) =
      ((1 - t) • A₀ + t • A₁) ⊗ₖ (1 : Matrix κ κ ℂ) := by
    rw [add_kronecker, smul_kronecker, smul_kronecker]
  have hD : (1 - t) • ((1 : Matrix ι ι ℂ) ⊗ₖ B₀) + t • ((1 : Matrix ι ι ℂ) ⊗ₖ B₁) =
      (1 : Matrix ι ι ℂ) ⊗ₖ ((1 - t) • B₀ + t • B₁) := by
    rw [kronecker_add, kronecker_smul, kronecker_smul]
  simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hC, hD] using h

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
  -- The operator perspective of `t ↦ -t ^ p` is the negative weighted geometric mean.
  have hneg (a b : Matrix (ι × κ) (ι × κ) ℂ) : opMean (fun x : ℝ ↦ -x ^ p) a b = -wgm p a b := by
    simpa [wgm_def] using opMean_const_mul (-1) (f := fun x : ℝ ↦ x ^ p) (a := a) (b := b)
  have h := opMean_one_kronecker_kronecker_one_le hf hA₀ hA₁ hB₀ hB₁ ht
  simp only [hneg, smul_neg, ← neg_add, neg_le_neg_iff] at h
  rwa [(hA₀.one_sub_smul_add_smul hA₁ ht).wgm_one_kronecker_kronecker_one
    (hB₀.one_sub_smul_add_smul hB₁ ht), hA₀.wgm_one_kronecker_kronecker_one hB₀,
    hA₁.wgm_one_kronecker_kronecker_one hB₁] at h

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
    obtain ⟨rfl, rfl⟩ := (add_eq_zero_iff_of_nonneg_left hp hq).1 hr.symm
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
    rw [(hC.cfc_rpow _).cfc_rpow_kronecker (hD.cfc_rpow _) r, hC.cfc_rpow_cfc_rpow,
      hD.cfc_rpow_cfc_rpow, hpr, hqr]
  have hX {C : Matrix ι ι ℂ} {D : Matrix κ κ ℂ} (hC : C.PosDef) (hD : D.PosDef) :
      (X C D).PosDef :=
    (hC.cfc_rpow _).kronecker (hD.cfc_rpow _)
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
      (((hA₀.isHermitian.continuous_cfc_rpow_add_smul_one hp).matrix_kronecker
        (hB₀.isHermitian.continuous_cfc_rpow_add_smul_one hq)).const_smul (1 - t)).add
        (((hA₁.isHermitian.continuous_cfc_rpow_add_smul_one hp).matrix_kronecker
          (hB₁.isHermitian.continuous_cfc_rpow_add_smul_one hq)).const_smul t)
    have h := hc.tendsto 0
    simpa only [zero_smul, add_zero] using h.mono_left nhdsWithin_le_nhds
  have hR : Tendsto (fun ε : ℝ ↦
      cfc (fun x : ℝ ↦ x ^ p) (At + ε • 1) ⊗ₖ cfc (fun x : ℝ ↦ x ^ q) (Bt + ε • 1))
      (𝓝[>] 0) (𝓝 (cfc (fun x : ℝ ↦ x ^ p) At ⊗ₖ cfc (fun x : ℝ ↦ x ^ q) Bt)) := by
    have h := ((hAt.isHermitian.continuous_cfc_rpow_add_smul_one hp).matrix_kronecker
      (hBt.isHermitian.continuous_cfc_rpow_add_smul_one hq)).tendsto 0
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

omit [DecidableEq ι] [DecidableEq κ] in
/-- Pairing with the vectorization `vec K`, where
`Tr (Kᴴ X K Y) = ⟨vec K, (Yᵀ ⊗ₖ X) vec K⟩` (`Matrix.star_vec_dotProduct_kronecker_mulVec_vec`),
turns a Loewner inequality between real combinations of tensors `Yᵀ ⊗ₖ X` into the corresponding
inequality of the real parts `re Tr (Kᴴ X K Y)`. -/
private theorem re_trace_le_of_kronecker_le (K : Matrix ι κ ℂ) {X₀ X₁ X₂ X₃ : Matrix ι ι ℂ}
    {Y₀ Y₁ Y₂ Y₃ : Matrix κ κ ℂ} {a b c d : ℝ}
    (h : a • (Y₀ᵀ ⊗ₖ X₀) + b • (Y₁ᵀ ⊗ₖ X₁) ≤ c • (Y₂ᵀ ⊗ₖ X₂) + d • (Y₃ᵀ ⊗ₖ X₃)) :
    a * (Kᴴ * X₀ * K * Y₀).trace.re + b * (Kᴴ * X₁ * K * Y₁).trace.re ≤
      c * (Kᴴ * X₂ * K * Y₂).trace.re + d * (Kᴴ * X₃ * K * Y₃).trace.re := by
  have hvec (X : Matrix ι ι ℂ) (Y : Matrix κ κ ℂ) :
      (Kᴴ * X * K * Y).trace = star (vec K) ⬝ᵥ ((Yᵀ ⊗ₖ X) *ᵥ vec K) := by
    rw [star_vec_dotProduct_kronecker_mulVec_vec, transpose_transpose]
  have h' := (Complex.le_def.1 ((Matrix.le_iff.1 h).dotProduct_mulVec_nonneg (vec K))).1
  simp only [hvec, sub_mulVec, add_mulVec, smul_mulVec, dotProduct_sub, dotProduct_add,
    dotProduct_smul, Complex.sub_re, Complex.add_re, Complex.smul_re, smul_eq_mul,
    Complex.zero_re] at h' ⊢
  linarith

/-- **Lieb's concavity theorem, trace form.** For `p, q ≥ 0` with `p + q ≤ 1` and a rectangular
matrix `K`, the map `(A, B) ↦ re Tr (Kᴴ A ^ p K B ^ q)` is jointly concave on pairs of positive
semidefinite matrices: for `t ∈ [0, 1]`,
`(1 - t) re Tr (Kᴴ A₀ ^ p K B₀ ^ q) + t re Tr (Kᴴ A₁ ^ p K B₁ ^ q) ≤ re Tr (Kᴴ Aₜ ^ p K Bₜ ^ q)`,
where `Aₜ = (1 - t) • A₀ + t • A₁` and `Bₜ = (1 - t) • B₀ + t • B₁`. -/
theorem re_trace_lieb_jointly_concave {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1)
    (K : Matrix ι κ ℂ) {A₀ A₁ : Matrix ι ι ℂ} {B₀ B₁ : Matrix κ κ ℂ} (hA₀ : A₀.PosSemidef)
    (hA₁ : A₁.PosSemidef) (hB₀ : B₀.PosSemidef) (hB₁ : B₁.PosSemidef) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (1 - t) * (Kᴴ * cfc (fun x : ℝ ↦ x ^ p) A₀ * K * cfc (fun x : ℝ ↦ x ^ q) B₀).trace.re +
        t * (Kᴴ * cfc (fun x : ℝ ↦ x ^ p) A₁ * K * cfc (fun x : ℝ ↦ x ^ q) B₁).trace.re ≤
      (Kᴴ * cfc (fun x : ℝ ↦ x ^ p) ((1 - t) • A₀ + t • A₁) * K *
        cfc (fun x : ℝ ↦ x ^ q) ((1 - t) • B₀ + t • B₁)).trace.re := by
  have h := kronecker_rpow_jointly_concave hq hp (by linarith) hB₀.transpose hB₁.transpose hA₀ hA₁
    ht
  simp only [← transpose_smul, ← transpose_add, cfc_transpose] at h
  -- Write the single tensor as `(1 - t) • P + t • P` and pair with `vec K`.
  have h' := re_trace_le_of_kronecker_le K
    (h.trans_eq (Convex.combo_self (sub_add_cancel 1 t) _).symm)
  linarith

/-- **Ando's convexity theorem, tensor form.** For `α ∈ [-1, 0] ∪ [1, 2]`, the map
`(A, B) ↦ A ^ α ⊗ₖ B ^ (1 - α)` is jointly convex on pairs of positive definite matrices: for
`t ∈ [0, 1]`,
`Aₜ ^ α ⊗ₖ Bₜ ^ (1 - α) ≤ (1 - t) • (A₀ ^ α ⊗ₖ B₀ ^ (1 - α)) + t • (A₁ ^ α ⊗ₖ B₁ ^ (1 - α))`,
where `Aₜ = (1 - t) • A₀ + t • A₁` and `Bₜ = (1 - t) • B₀ + t • B₁`. -/
theorem kronecker_rpow_jointly_convex {α : ℝ} (hα : α ∈ Icc (-1 : ℝ) 0 ∪ Icc 1 2)
    {A₀ A₁ : Matrix ι ι ℂ} {B₀ B₁ : Matrix κ κ ℂ} (hA₀ : A₀.PosDef) (hA₁ : A₁.PosDef)
    (hB₀ : B₀.PosDef) (hB₁ : B₁.PosDef) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    cfc (fun x : ℝ ↦ x ^ α) ((1 - t) • A₀ + t • A₁) ⊗ₖ
        cfc (fun x : ℝ ↦ x ^ (1 - α)) ((1 - t) • B₀ + t • B₁) ≤
      (1 - t) • (cfc (fun x : ℝ ↦ x ^ α) A₀ ⊗ₖ cfc (fun x : ℝ ↦ x ^ (1 - α)) B₀) +
        t • (cfc (fun x : ℝ ↦ x ^ α) A₁ ⊗ₖ cfc (fun x : ℝ ↦ x ^ (1 - α)) B₁) := by
  -- The operator perspective of the operator convex `t ↦ t ^ α` is the weighted geometric mean.
  have h := opMean_one_kronecker_kronecker_one_le (isOperatorConvexOn_rpow_iff.2 hα) hA₀ hA₁ hB₀
    hB₁ ht
  simp only [← wgm_def] at h
  rwa [(hA₀.one_sub_smul_add_smul hA₁ ht).wgm_one_kronecker_kronecker_one
    (hB₀.one_sub_smul_add_smul hB₁ ht), hA₀.wgm_one_kronecker_kronecker_one hB₀,
    hA₁.wgm_one_kronecker_kronecker_one hB₁] at h

/-- **Ando's convexity theorem, trace form.** For `α ∈ [-1, 0] ∪ [1, 2]` and a rectangular
matrix `K`, the map `(A, B) ↦ re Tr (Kᴴ A ^ α K B ^ (1 - α))` is jointly convex on pairs of
positive definite matrices: for `t ∈ [0, 1]`,
`re Tr (Kᴴ Aₜ ^ α K Bₜ ^ (1 - α)) ≤
(1 - t) re Tr (Kᴴ A₀ ^ α K B₀ ^ (1 - α)) + t re Tr (Kᴴ A₁ ^ α K B₁ ^ (1 - α))`,
where `Aₜ = (1 - t) • A₀ + t • A₁` and `Bₜ = (1 - t) • B₀ + t • B₁`. -/
theorem re_trace_ando_jointly_convex {α : ℝ} (hα : α ∈ Icc (-1 : ℝ) 0 ∪ Icc 1 2)
    (K : Matrix ι κ ℂ) {A₀ A₁ : Matrix ι ι ℂ} {B₀ B₁ : Matrix κ κ ℂ} (hA₀ : A₀.PosDef)
    (hA₁ : A₁.PosDef) (hB₀ : B₀.PosDef) (hB₁ : B₁.PosDef) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (Kᴴ * cfc (fun x : ℝ ↦ x ^ α) ((1 - t) • A₀ + t • A₁) * K *
        cfc (fun x : ℝ ↦ x ^ (1 - α)) ((1 - t) • B₀ + t • B₁)).trace.re ≤
      (1 - t) * (Kᴴ * cfc (fun x : ℝ ↦ x ^ α) A₀ * K *
          cfc (fun x : ℝ ↦ x ^ (1 - α)) B₀).trace.re +
        t * (Kᴴ * cfc (fun x : ℝ ↦ x ^ α) A₁ * K *
          cfc (fun x : ℝ ↦ x ^ (1 - α)) B₁).trace.re := by
  -- The range of exponents is symmetric under `α ↦ 1 - α`.
  have hα' : 1 - α ∈ Icc (-1 : ℝ) 0 ∪ Icc 1 2 := by
    rcases hα with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact .inr ⟨by linarith, by linarith⟩
    · exact .inl ⟨by linarith, by linarith⟩
  have h := kronecker_rpow_jointly_convex hα' hB₀.transpose hB₁.transpose hA₀ hA₁ ht
  simp only [sub_sub_cancel, ← transpose_smul, ← transpose_add, cfc_transpose] at h
  -- Write the single tensor as `(1 - t) • P + t • P` and pair with `vec K`.
  have h' := re_trace_le_of_kronecker_le K
    ((Convex.combo_self (sub_add_cancel 1 t) _).trans_le h)
  linarith

/-- **Hasegawa's divergences are jointly convex.** For `α ∈ [-1, 2]`, the map
`(A, B) ↦ (re Tr (A ^ α B ^ (1 - α)) - re Tr A) / (α (α - 1))` is jointly convex on pairs of
positive definite matrices. At `α = 0` and `α = 1` the denominator vanishes and, with Lean's
`x / 0 = 0`, the map is `0`. -/
theorem re_trace_hasegawa_jointly_convex {α : ℝ} (hα : α ∈ Icc (-1 : ℝ) 2)
    {A₀ A₁ B₀ B₁ : Matrix ι ι ℂ} (hA₀ : A₀.PosDef) (hA₁ : A₁.PosDef) (hB₀ : B₀.PosDef)
    (hB₁ : B₁.PosDef) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ((cfc (fun x : ℝ ↦ x ^ α) ((1 - t) • A₀ + t • A₁) *
        cfc (fun x : ℝ ↦ x ^ (1 - α)) ((1 - t) • B₀ + t • B₁)).trace.re -
        ((1 - t) • A₀ + t • A₁).trace.re) / (α * (α - 1)) ≤
      (1 - t) * (((cfc (fun x : ℝ ↦ x ^ α) A₀ * cfc (fun x : ℝ ↦ x ^ (1 - α)) B₀).trace.re -
          A₀.trace.re) / (α * (α - 1))) +
        t * (((cfc (fun x : ℝ ↦ x ^ α) A₁ * cfc (fun x : ℝ ↦ x ^ (1 - α)) B₁).trace.re -
          A₁.trace.re) / (α * (α - 1))) := by
  -- The trace is linear, so only the term `re Tr (A ^ α B ^ (1 - α))` matters; it is concave for
  -- `α ∈ [0, 1]`, where `α (α - 1) ≤ 0`, and convex otherwise, where `α (α - 1) ≥ 0`.
  have htr : ((1 - t) • A₀ + t • A₁).trace.re = (1 - t) * A₀.trace.re + t * A₁.trace.re := by
    simp only [trace_add, trace_smul, Complex.add_re, Complex.smul_re, smul_eq_mul]
  have hK (X Y : Matrix ι ι ℂ) : (1 : Matrix ι ι ℂ)ᴴ * X * 1 * Y = X * Y := by
    rw [conjTranspose_one, one_mul, mul_one]
  rw [htr, mul_div_assoc', mul_div_assoc', ← add_div]
  rcases le_or_gt α 0 with hα0 | hα0
  · have h := re_trace_ando_jointly_convex (.inl ⟨hα.1, hα0⟩) 1 hA₀ hA₁ hB₀ hB₁ ht
    simp only [hK] at h
    exact div_le_div_of_nonneg_right (by linarith)
      (mul_nonneg_of_nonpos_of_nonpos hα0 (by linarith))
  rcases le_or_gt α 1 with hα1 | hα1
  · have h := re_trace_lieb_jointly_concave hα0.le (sub_nonneg.2 hα1) (by linarith) 1
      hA₀.posSemidef hA₁.posSemidef hB₀.posSemidef hB₁.posSemidef ht
    simp only [hK] at h
    exact div_le_div_of_nonpos_of_le (mul_nonpos_of_nonneg_of_nonpos hα0.le (by linarith))
      (by linarith)
  · have h := re_trace_ando_jointly_convex (.inr ⟨hα1.le, hα.2⟩) 1 hA₀ hA₁ hB₀ hB₁ ht
    simp only [hK] at h
    exact div_le_div_of_nonneg_right (by linarith) (mul_nonneg hα0.le (by linarith))

end TauCeti
