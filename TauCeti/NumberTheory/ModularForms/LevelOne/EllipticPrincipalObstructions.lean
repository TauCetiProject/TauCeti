/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.LevelOne.WeaklyHolomorphic
import Mathlib.Analysis.Analytic.Polynomial
import TauCeti.Analysis.Complex.UpperHalfPlane.Manifold

/-!
# Elliptic zero conditions and principal-part obstructions in level one

This file turns prescribed zeros at the two elliptic points into explicit linear conditions on
the principal part of a weight-zero level-one modular function.
-/

public section

open scoped Manifold MatrixGroups UpperHalfPlane

open Filter Function Matrix Polynomial Set UpperHalfPlane

namespace TauCeti.ModularForm

noncomputable section

/-- The polynomial imposing zeros of orders `a` and `b` over `j = 0` and `j = 1728`. -/
def ellipticFactor (a b : ℕ) : ℂ[X] := X ^ a * (X - C 1728) ^ b

/-- The monic polynomial basis compatible with the elliptic zero conditions. -/
def ellipticBasis (a b r : ℕ) : ℂ[X] := ellipticFactor a b * X ^ r

/-- The actual level-one modular function attached to `ellipticBasis`. -/
def ellipticBasisFunction (a b r : ℕ) : ℍ → ℂ := fun τ ↦ aeval (j τ) (ellipticBasis a b r)

@[simp]
theorem ellipticFactor_aeval (a b : ℕ) (z : ℂ) :
    aeval z (ellipticFactor a b) = z ^ a * (z - 1728) ^ b := by
  simp [ellipticFactor]

@[simp]
theorem ellipticBasis_aeval (a b r : ℕ) (z : ℂ) :
    aeval z (ellipticBasis a b r) = z ^ a * (z - 1728) ^ b * z ^ r := by
  simp [ellipticBasis, ellipticFactor, mul_assoc]

theorem ellipticFactor_monic (a b : ℕ) : (ellipticFactor a b).Monic := by
  exact ((monic_X.pow a).mul ((monic_X_sub_C 1728).pow b))

theorem ellipticBasis_monic (a b r : ℕ) : (ellipticBasis a b r).Monic := by
  exact (ellipticFactor_monic a b).mul (monic_X.pow r)

@[simp]
theorem natDegree_ellipticFactor (a b : ℕ) : (ellipticFactor a b).natDegree = a + b := by
  rw [ellipticFactor, (monic_X.pow a).natDegree_mul ((monic_X_sub_C 1728).pow b)]
  simp

@[simp]
theorem natDegree_ellipticBasis (a b r : ℕ) :
    (ellipticBasis a b r).natDegree = a + b + r := by
  rw [ellipticBasis, (ellipticFactor_monic a b).natDegree_mul (monic_X.pow r)]
  simp

theorem ellipticBasisFunction_eq (a b r : ℕ) :
    ellipticBasisFunction a b r = j ^ a * (j - 1728) ^ b * j ^ r := by
  funext τ
  simp [ellipticBasisFunction]

private theorem analyticOrderAt_aeval_eq_rootMultiplicity_nsmul {g : ℂ → ℂ} {z x : ℂ}
    (hg : AnalyticAt ℂ g z) (hx : g z = x) {P : ℂ[X]} (hP : P ≠ 0) :
    analyticOrderAt (fun w ↦ aeval (g w) P) z =
      P.rootMultiplicity x • analyticOrderAt (fun w ↦ g w - x) z := by
  obtain ⟨Q, hPQ, hQ⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hP x
  have hQx : eval x Q ≠ 0 := by
    intro h
    exact hQ (dvd_iff_isRoot.mpr h)
  have hcenter : AnalyticAt ℂ (fun w ↦ g w - x) z := hg.sub analyticAt_const
  have hQan : AnalyticAt ℂ (fun w ↦ aeval (g w) Q) z := hg.aeval_polynomial Q
  have hQz : aeval (g z) Q ≠ 0 := by simpa [hx] using hQx
  have hfun : (fun w ↦ aeval (g w) P) =
      (fun w ↦ g w - x) ^ P.rootMultiplicity x * fun w ↦ aeval (g w) Q := by
    funext w
    conv_lhs => rw [hPQ]
    simp
  rw [hfun, analyticOrderAt_mul (hcenter.pow _) hQan, analyticOrderAt_pow hcenter,
    hQan.analyticOrderAt_eq_zero.mpr hQz, add_zero]

/-- A nonzero polynomial in `j` has order three times its root multiplicity at `ρ`. -/
theorem analyticOrderAt_aeval_j_ρ {P : ℂ[X]} (hP : P ≠ 0) :
    analyticOrderAt (fun w ↦ aeval (j (ofComplex w)) P) (ρ : ℂ) =
      3 * P.rootMultiplicity 0 := by
  have hj : AnalyticAt ℂ (fun w ↦ j (ofComplex w)) (ρ : ℂ) :=
    UpperHalfPlane.analyticAt_comp_ofComplex j_mdifferentiable ρ.im_pos
  have hjρ : j (ofComplex (ρ : ℂ)) = 0 := by simp [j_ρ]
  have hfun : (fun w : ℂ ↦ j (ofComplex w) - 0) = j ∘ ofComplex := by
    funext w
    simp
  calc
    analyticOrderAt (fun w ↦ aeval (j (ofComplex w)) P) (ρ : ℂ) =
        P.rootMultiplicity 0 •
          analyticOrderAt (fun w ↦ j (ofComplex w) - 0) (ρ : ℂ) :=
      analyticOrderAt_aeval_eq_rootMultiplicity_nsmul hj hjρ hP
    _ = 3 * P.rootMultiplicity 0 := by
      rw [hfun, analyticOrderAt_j_comp_ofComplex_ρ]
      change (P.rootMultiplicity 0 : ℕ∞) * 3 = 3 * P.rootMultiplicity 0
      exact mul_comm _ _

/-- A nonzero polynomial in `j` has order twice its root multiplicity at `I`. -/
theorem analyticOrderAt_aeval_j_I {P : ℂ[X]} (hP : P ≠ 0) :
    analyticOrderAt (fun w ↦ aeval (j (ofComplex w)) P) Complex.I =
      2 * P.rootMultiplicity 1728 := by
  have hj : AnalyticAt ℂ (fun w ↦ j (ofComplex w)) Complex.I :=
    UpperHalfPlane.analyticAt_comp_ofComplex j_mdifferentiable (by norm_num)
  have hjI : j (ofComplex Complex.I) = 1728 := by
    rw [← UpperHalfPlane.coe_I, ofComplex_apply]
    exact j_I
  have hfun : (fun w : ℂ ↦ j (ofComplex w) - 1728) = (j - 1728) ∘ ofComplex := by
    funext w
    rfl
  calc
    analyticOrderAt (fun w ↦ aeval (j (ofComplex w)) P) Complex.I =
        P.rootMultiplicity 1728 •
          analyticOrderAt (fun w ↦ j (ofComplex w) - 1728) Complex.I :=
      analyticOrderAt_aeval_eq_rootMultiplicity_nsmul hj hjI hP
    _ = 2 * P.rootMultiplicity 1728 := by
      rw [hfun, analyticOrderAt_j_sub_1728_comp_ofComplex_I]
      change (P.rootMultiplicity 1728 : ℕ∞) * 2 = 2 * P.rootMultiplicity 1728
      exact mul_comm _ _

/-- The zero polynomial retains infinite analytic order at `ρ`. -/
theorem analyticOrderAt_aeval_j_ρ_eq_top_iff (P : ℂ[X]) :
    analyticOrderAt (fun w ↦ aeval (j (ofComplex w)) P) (ρ : ℂ) = ⊤ ↔ P = 0 := by
  constructor
  · intro h
    by_contra hP
    rw [analyticOrderAt_aeval_j_ρ hP] at h
    have hc : (3 * P.rootMultiplicity 0 : ℕ∞) =
        ((3 * P.rootMultiplicity 0 : ℕ) : ℕ∞) := by norm_cast
    rw [hc] at h
    exact ENat.natCast_ne_top _ h
  · rintro rfl
    simp

/-- The zero polynomial retains infinite analytic order at `I`. -/
theorem analyticOrderAt_aeval_j_I_eq_top_iff (P : ℂ[X]) :
    analyticOrderAt (fun w ↦ aeval (j (ofComplex w)) P) Complex.I = ⊤ ↔ P = 0 := by
  constructor
  · intro h
    by_contra hP
    rw [analyticOrderAt_aeval_j_I hP] at h
    have hc : (2 * P.rootMultiplicity 1728 : ℕ∞) =
        ((2 * P.rootMultiplicity 1728 : ℕ) : ℕ∞) := by norm_cast
    rw [hc] at h
    exact ENat.natCast_ne_top _ h
  · rintro rfl
    simp

/-- The order-`3a` condition at `ρ` is exactly divisibility by `X ^ a`. -/
theorem analyticOrderAt_aeval_j_ρ_ge_iff (P : ℂ[X]) (a : ℕ) :
    (3 * a : ℕ∞) ≤ analyticOrderAt (fun w ↦ aeval (j (ofComplex w)) P) (ρ : ℂ) ↔
      X ^ a ∣ P := by
  by_cases hP : P = 0
  · subst P
    simp
  · rw [analyticOrderAt_aeval_j_ρ hP]
    have hr : a ≤ P.rootMultiplicity 0 ↔ X ^ a ∣ P := by
      simpa using (Polynomial.le_rootMultiplicity_iff hP (a := 0) (n := a))
    rw [← hr]
    norm_cast
    omega

/-- The order-`2b` condition at `I` is exactly divisibility by `(X - 1728) ^ b`. -/
theorem analyticOrderAt_aeval_j_I_ge_iff (P : ℂ[X]) (b : ℕ) :
    (2 * b : ℕ∞) ≤ analyticOrderAt (fun w ↦ aeval (j (ofComplex w)) P) Complex.I ↔
      (X - C 1728) ^ b ∣ P := by
  by_cases hP : P = 0
  · subst P
    simp
  · rw [analyticOrderAt_aeval_j_I hP, ← Polynomial.le_rootMultiplicity_iff hP]
    norm_cast
    omega

/-- Simultaneous elliptic order conditions are exactly divisibility by `ellipticFactor`. -/
theorem ellipticFactor_dvd_iff_analyticOrderAt (P : ℂ[X]) (a b : ℕ) :
    ellipticFactor a b ∣ P ↔
      (3 * a : ℕ∞) ≤ analyticOrderAt (fun w ↦ aeval (j (ofComplex w)) P) (ρ : ℂ) ∧
      (2 * b : ℕ∞) ≤ analyticOrderAt (fun w ↦ aeval (j (ofComplex w)) P) Complex.I := by
  have hcop : IsCoprime (X ^ a : ℂ[X]) ((X - C 1728) ^ b) := by
    have hbase : IsCoprime (X : ℂ[X]) (X - C 1728) := by
      simpa using isCoprime_X_sub_C_of_isUnit_sub
        (a := (0 : ℂ)) (b := 1728) (IsUnit.mk0 _ (by norm_num))
    exact hbase.pow
  constructor
  · intro h
    have hxa : X ^ a ∣ P := (dvd_mul_right (X ^ a) ((X - C 1728) ^ b)).trans
      (by simpa [ellipticFactor] using h)
    have hxb : (X - C 1728) ^ b ∣ P :=
      (dvd_mul_left ((X - C 1728) ^ b) (X ^ a)).trans
        (by simpa [ellipticFactor] using h)
    exact ⟨(analyticOrderAt_aeval_j_ρ_ge_iff P a).2 hxa,
      (analyticOrderAt_aeval_j_I_ge_iff P b).2 hxb⟩
  · rintro ⟨ha, hb⟩
    rw [ellipticFactor]
    have hxa : X ^ a ∣ P := (analyticOrderAt_aeval_j_ρ_ge_iff P a).mp ha
    have hxb : (X - C 1728) ^ b ∣ P := (analyticOrderAt_aeval_j_I_ge_iff P b).mp hb
    exact hcop.mul_dvd hxa hxb

/-- Every actual weakly holomorphic level-one function of pole order at most `N` is represented
by a unique complex polynomial of degree at most `N`. -/
theorem existsUnique_natDegree_le_and_aeval_j_eq {f : ℍ → ℂ}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (hinv : ∀ (γ : SL(2, ℤ)) (τ : ℍ), f (γ • τ) = f τ)
    (hmer : MeromorphicAt (cuspFunction 1 f) 0) {N : ℕ}
    (hN : ((-N : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (cuspFunction 1 f) 0) :
    ∃! P : ℂ[X], P.natDegree ≤ N ∧ ∀ τ, aeval (j τ) P = f τ := by
  obtain ⟨P, hPdeg, hPf⟩ := exists_natDegree_le_and_aeval_j_eq (R := ℂ) hf hinv hmer hN
    (fun n hn ↦ by simp)
  refine ⟨P, ⟨hPdeg, hPf⟩, fun Q hQ ↦ ?_⟩
  apply aeval_j_injective (R := ℂ) (by simpa using Function.injective_id)
  funext τ
  exact (hQ.2 τ).trans (hPf τ).symm

/-- For a represented actual function, the two elliptic order conditions are equivalent to the
single explicit polynomial divisor. -/
theorem ellipticFactor_dvd_iff_orders_of_aeval_j_eq {f : ℍ → ℂ} {P : ℂ[X]}
    (hPf : ∀ τ, aeval (j τ) P = f τ) (a b : ℕ) :
    ellipticFactor a b ∣ P ↔
      (3 * a : ℕ∞) ≤ analyticOrderAt (f ∘ ofComplex) (ρ : ℂ) ∧
      (2 * b : ℕ∞) ≤ analyticOrderAt (f ∘ ofComplex) Complex.I := by
  have hfun : (f ∘ ofComplex) = fun w ↦ aeval (j (ofComplex w)) P := by
    funext w
    exact (hPf (ofComplex w)).symm
  rw [hfun]
  exact ellipticFactor_dvd_iff_analyticOrderAt P a b

theorem meromorphicAt_cuspFunction_ellipticBasisFunction (a b r : ℕ) :
    MeromorphicAt (cuspFunction 1 (ellipticBasisFunction a b r)) 0 := by
  exact meromorphicAt_cuspFunction_aeval_j (ellipticBasis a b r)

theorem laurentQExpansion_ellipticBasisFunction (a b r : ℕ) :
    UpperHalfPlane.laurentQExpansion 1 (ellipticBasisFunction a b r) =
      (UpperHalfPlane.laurentQExpansion 1 j) ^ a *
        (UpperHalfPlane.laurentQExpansion 1 j - 1728) ^ b *
          (UpperHalfPlane.laurentQExpansion 1 j) ^ r := by
  change UpperHalfPlane.laurentQExpansion 1
      (fun τ ↦ aeval (j τ) (ellipticBasis a b r)) = _
  rw [Polynomial.laurentQExpansion_aeval_j]
  simp only [ellipticBasis, ellipticFactor, eval₂_mul, eval₂_pow, eval₂_X, eval₂_sub,
    eval₂_C]
  have hc : (HahnSeries.C.comp (algebraMap ℂ ℂ)) 1728 = (1728 : LaurentSeries ℂ) := by
    change HahnSeries.single 0 (1728 : ℂ) = (1728 : LaurentSeries ℂ)
    exact HahnSeries.single_zero_ofNat 1728
  rw [hc]

private theorem orderTop_laurentQExpansion_j_sub_1728 :
    (UpperHalfPlane.laurentQExpansion 1 j - 1728).orderTop = -1 := by
  rw [sub_eq_add_neg, HahnSeries.orderTop_add_eq_left]
  · exact orderTop_laurentQExpansion_j
  · rw [orderTop_laurentQExpansion_j]
    have hc : (-1728 : LaurentSeries ℂ) = HahnSeries.single 0 (-(1728 : ℂ)) := by
      rw [HahnSeries.single_neg, HahnSeries.single_zero_ofNat]
    rw [hc]
    rw [HahnSeries.orderTop_single (by norm_num)]
    exact WithTop.coe_lt_coe.mpr (by norm_num)

private theorem leadingCoeff_laurentQExpansion_j_sub_1728 :
    (UpperHalfPlane.laurentQExpansion 1 j - 1728).leadingCoeff = 1 := by
  rw [sub_eq_add_neg, HahnSeries.leadingCoeff_add_eq_left]
  · exact leadingCoeff_laurentQExpansion_j
  · rw [orderTop_laurentQExpansion_j]
    have hc : (-1728 : LaurentSeries ℂ) = HahnSeries.single 0 (-(1728 : ℂ)) := by
      rw [HahnSeries.single_neg, HahnSeries.single_zero_ofNat]
    rw [hc]
    rw [HahnSeries.orderTop_single (by norm_num)]
    exact WithTop.coe_lt_coe.mpr (by norm_num)

private theorem orderTop_laurentQExpansion_j_pow (n : ℕ) :
    (UpperHalfPlane.laurentQExpansion 1 j ^ n).orderTop = -(n : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, HahnSeries.orderTop_mul, ih, orderTop_laurentQExpansion_j]
      norm_cast
      push_cast
      simp [Int.negSucc_eq, add_comm]

private theorem orderTop_laurentQExpansion_j_sub_1728_pow (n : ℕ) :
    ((UpperHalfPlane.laurentQExpansion 1 j - 1728) ^ n).orderTop = -(n : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, HahnSeries.orderTop_mul, ih, orderTop_laurentQExpansion_j_sub_1728]
      norm_cast
      push_cast
      simp [Int.negSucc_eq, add_comm]

@[simp]
theorem orderTop_laurentQExpansion_ellipticBasisFunction (a b r : ℕ) :
    (UpperHalfPlane.laurentQExpansion 1 (ellipticBasisFunction a b r)).orderTop =
      -(a + b + r : ℤ) := by
  rw [laurentQExpansion_ellipticBasisFunction]
  rw [HahnSeries.orderTop_mul, HahnSeries.orderTop_mul,
    orderTop_laurentQExpansion_j_pow, orderTop_laurentQExpansion_j_sub_1728_pow,
    orderTop_laurentQExpansion_j_pow]
  norm_cast
  push_cast
  ring

@[simp]
theorem leadingCoeff_laurentQExpansion_ellipticBasisFunction (a b r : ℕ) :
    (UpperHalfPlane.laurentQExpansion 1 (ellipticBasisFunction a b r)).leadingCoeff = 1 := by
  rw [laurentQExpansion_ellipticBasisFunction]
  simp [leadingCoeff_laurentQExpansion_j_sub_1728]

/-- The coefficient of `q⁻ⁿ` in the explicit elliptic basis function. -/
def ellipticBasisCoeff (a b n r : ℕ) : ℂ :=
  (UpperHalfPlane.laurentQExpansion 1 (ellipticBasisFunction a b r)).coeff (-(n : ℤ))

theorem ellipticBasisCoeff_eq_zero_of_lt (a b n r : ℕ) (h : a + b + r < n) :
    ellipticBasisCoeff a b n r = 0 := by
  apply HahnSeries.coeff_eq_zero_of_lt_orderTop
  rw [orderTop_laurentQExpansion_ellipticBasisFunction]
  apply WithTop.coe_lt_coe.mpr
  push_cast
  have hn : (a : ℤ) + (b : ℤ) + (r : ℤ) < (n : ℤ) := by exact_mod_cast h
  omega

@[simp]
theorem ellipticBasisCoeff_diagonal (a b r : ℕ) :
    ellipticBasisCoeff a b (a + b + r) r = 1 := by
  let F := UpperHalfPlane.laurentQExpansion 1 (ellipticBasisFunction a b r)
  have hne : F ≠ 0 := by
    rw [← HahnSeries.orderTop_ne_top]
    simp [F]
  have horder : F.order = (-(a + b + r : ℕ) : ℤ) := by
    apply WithTop.coe_injective
    rw [HahnSeries.order_eq_orderTop_of_ne_zero hne]
    simp [F]
  rw [ellipticBasisCoeff, ← horder, ← HahnSeries.leadingCoeff_eq]
  exact leadingCoeff_laurentQExpansion_ellipticBasisFunction a b r

/-- The square tail coefficient matrix, with row `i` representing the coefficient at
`q⁻⁽ᵃ⁺ᵇ⁺ⁱ⁾`. -/
def ellipticTailMatrix (a b N : ℕ) :
    Matrix (Fin (N - (a + b) + 1)) (Fin (N - (a + b) + 1)) ℂ :=
  fun i r ↦ ellipticBasisCoeff a b (a + b + i) r

@[simp]
theorem ellipticTailMatrix_diagonal (a b N : ℕ) (i : Fin (N - (a + b) + 1)) :
    ellipticTailMatrix a b N i i = 1 := by
  simp [ellipticTailMatrix]

theorem ellipticTailMatrix_isUpperTriangular (a b N : ℕ) :
    (ellipticTailMatrix a b N).IsUpperTriangular := by
  intro i r hir
  apply ellipticBasisCoeff_eq_zero_of_lt
  exact Nat.add_lt_add_left hir (a + b)

theorem ellipticTailMatrix_det (a b N : ℕ) : (ellipticTailMatrix a b N).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (ellipticTailMatrix_isUpperTriangular a b N)]
  simp

theorem ellipticTailMatrix_det_isUnit (a b N : ℕ) :
    IsUnit (ellipticTailMatrix a b N).det := by
  rw [ellipticTailMatrix_det]
  exact isUnit_one

/-- The tail of prescribed principal-part data, indexed from `a + b` through `N`. -/
def ellipticTailData {a b N : ℕ} (h : a + b ≤ N) (c : Fin (N + 1) → ℂ) :
    Fin (N - (a + b) + 1) → ℂ := fun i ↦ c ⟨a + b + i, by omega⟩

/-- The unique basis coefficients determined by the square tail system. -/
def ellipticSolution {a b N : ℕ} (h : a + b ≤ N) (c : Fin (N + 1) → ℂ) :
    Fin (N - (a + b) + 1) → ℂ :=
  (ellipticTailMatrix a b N)⁻¹ *ᵥ ellipticTailData h c

theorem ellipticTailMatrix_mulVec_ellipticSolution {a b N : ℕ} (h : a + b ≤ N)
    (c : Fin (N + 1) → ℂ) :
    ellipticTailMatrix a b N *ᵥ ellipticSolution h c = ellipticTailData h c := by
  rw [ellipticSolution, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (ellipticTailMatrix_det_isUnit a b N), Matrix.one_mulVec]

theorem ellipticTailMatrix_mulVec_eq_iff {a b N : ℕ} (h : a + b ≤ N)
    (c : Fin (N + 1) → ℂ) (u : Fin (N - (a + b) + 1) → ℂ) :
    ellipticTailMatrix a b N *ᵥ u = ellipticTailData h c ↔ u = ellipticSolution h c := by
  constructor
  · intro hu
    calc
      u = 1 *ᵥ u := (Matrix.one_mulVec u).symm
      _ = ((ellipticTailMatrix a b N)⁻¹ * ellipticTailMatrix a b N) *ᵥ u := by
        rw [Matrix.nonsing_inv_mul _ (ellipticTailMatrix_det_isUnit a b N)]
      _ = (ellipticTailMatrix a b N)⁻¹ *ᵥ
          (ellipticTailMatrix a b N *ᵥ u) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = ellipticSolution h c := by rw [hu, ellipticSolution]
  · rintro rfl
    exact ellipticTailMatrix_mulVec_ellipticSolution h c

/-- A polynomial written in the explicit elliptic basis. -/
def ellipticCandidatePolynomial (a b N : ℕ)
    (u : Fin (N - (a + b) + 1) → ℂ) : ℂ[X] :=
  ∑ r, u r • ellipticBasis a b r

/-- The actual modular function represented by `ellipticCandidatePolynomial`. -/
def ellipticCandidateFunction (a b N : ℕ)
    (u : Fin (N - (a + b) + 1) → ℂ) : ℍ → ℂ :=
  fun τ ↦ aeval (j τ) (ellipticCandidatePolynomial a b N u)

theorem ellipticCandidatePolynomial_eq_factor_mul (a b N : ℕ)
    (u : Fin (N - (a + b) + 1) → ℂ) :
    ellipticCandidatePolynomial a b N u =
      ellipticFactor a b * ∑ r, C (u r) * X ^ (r : ℕ) := by
  rw [ellipticCandidatePolynomial, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  simp [ellipticBasis, Algebra.smul_def, mul_left_comm]

theorem natDegree_ellipticCandidatePolynomial_le {a b N : ℕ} (h : a + b ≤ N)
    (u : Fin (N - (a + b) + 1) → ℂ) :
    (ellipticCandidatePolynomial a b N u).natDegree ≤ N := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro r hr
  refine (Polynomial.natDegree_smul_le _ _).trans ?_
  rw [natDegree_ellipticBasis]
  omega

theorem ellipticFactor_dvd_ellipticCandidatePolynomial (a b N : ℕ)
    (u : Fin (N - (a + b) + 1) → ℂ) :
    ellipticFactor a b ∣ ellipticCandidatePolynomial a b N u := by
  unfold ellipticCandidatePolynomial
  apply Finset.dvd_sum
  intro r hr
  refine ⟨C (u r) * X ^ (r : ℕ), ?_⟩
  simp [ellipticBasis, Algebra.smul_def, mul_left_comm]

theorem exists_ellipticCandidatePolynomial_eq_of_dvd {a b N : ℕ} {P : ℂ[X]}
    (hdeg : P.natDegree ≤ N) (hdiv : ellipticFactor a b ∣ P) :
    ∃ u : Fin (N - (a + b) + 1) → ℂ, ellipticCandidatePolynomial a b N u = P := by
  obtain ⟨R, rfl⟩ := hdiv
  by_cases hR : R = 0
  · subst R
    refine ⟨0, ?_⟩
    simp [ellipticCandidatePolynomial]
  · have hRdeg : R.natDegree ≤ N - (a + b) := by
      rw [(ellipticFactor_monic a b).natDegree_mul' hR, natDegree_ellipticFactor] at hdeg
      omega
    let u : Fin (N - (a + b) + 1) → ℂ := fun r ↦ R.coeff r
    refine ⟨u, ?_⟩
    rw [ellipticCandidatePolynomial_eq_factor_mul]
    congr 1
    have hlt : R.natDegree < N - (a + b) + 1 := Nat.lt_succ_of_le hRdeg
    rw [R.as_sum_range_C_mul_X_pow' hlt]
    simpa [u] using (Fin.sum_univ_eq_sum_range
      (fun r : ℕ ↦ C (R.coeff r) * X ^ r) (N - (a + b) + 1))

theorem laurentQExpansion_ellipticCandidateFunction (a b N : ℕ)
    (u : Fin (N - (a + b) + 1) → ℂ) :
    UpperHalfPlane.laurentQExpansion 1 (ellipticCandidateFunction a b N u) =
      ∑ r, u r • UpperHalfPlane.laurentQExpansion 1 (ellipticBasisFunction a b r) := by
  change UpperHalfPlane.laurentQExpansion 1
      (fun τ ↦ aeval (j τ) (ellipticCandidatePolynomial a b N u)) = _
  rw [Polynomial.laurentQExpansion_aeval_j]
  rw [ellipticCandidatePolynomial, eval₂_finsetSum]
  apply Finset.sum_congr rfl
  intro r hr
  rw [eval₂_smul]
  simp only [RingHom.comp_apply, HahnSeries.C_mul_eq_smul]
  change u r • eval₂ (HahnSeries.C.comp (algebraMap ℂ ℂ))
      (UpperHalfPlane.laurentQExpansion 1 j) (ellipticBasis a b r) =
    u r • UpperHalfPlane.laurentQExpansion 1
      (fun τ ↦ aeval (j τ) (ellipticBasis a b r))
  rw [Polynomial.laurentQExpansion_aeval_j]

/-- The principal coefficient vector of a linear combination of the elliptic basis. -/
def ellipticPrincipalMap (a b N : ℕ) (u : Fin (N - (a + b) + 1) → ℂ) :
    Fin (N + 1) → ℂ := fun n ↦
  ∑ r : Fin (N - (a + b) + 1), ellipticBasisCoeff a b n r * u r

/-- The principal-data construction as a complex-linear map. -/
@[expose] def ellipticPrincipalLinearMap (a b N : ℕ) :
    (Fin (N - (a + b) + 1) → ℂ) →ₗ[ℂ] (Fin (N + 1) → ℂ) where
  toFun := ellipticPrincipalMap a b N
  map_add' u v := by
    funext n
    simp [ellipticPrincipalMap, mul_add, Finset.sum_add_distrib]
  map_smul' z u := by
    funext n
    simp only [ellipticPrincipalMap, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    simp only [RingHom.id_apply]
    ring

@[simp]
theorem ellipticPrincipalLinearMap_apply (a b N : ℕ)
    (u : Fin (N - (a + b) + 1) → ℂ) :
    ellipticPrincipalLinearMap a b N u = ellipticPrincipalMap a b N u := rfl

theorem ellipticCandidateFunction_coeff (a b N : ℕ)
    (u : Fin (N - (a + b) + 1) → ℂ) (n : Fin (N + 1)) :
    (UpperHalfPlane.laurentQExpansion 1 (ellipticCandidateFunction a b N u)).coeff
        (-(n : ℤ)) = ellipticPrincipalMap a b N u n := by
  rw [laurentQExpansion_ellipticCandidateFunction, HahnSeries.coeff_sum]
  simp [ellipticPrincipalMap, ellipticBasisCoeff, mul_comm]

theorem ellipticPrincipalMap_tail {a b N : ℕ} (h : a + b ≤ N)
    (u : Fin (N - (a + b) + 1) → ℂ) (i : Fin (N - (a + b) + 1)) :
    ellipticPrincipalMap a b N u ⟨a + b + i, by omega⟩ =
      (ellipticTailMatrix a b N *ᵥ u) i := by
  simp [ellipticPrincipalMap, ellipticTailMatrix, Matrix.mulVec, dotProduct]

/-- The explicit basis is linearly independent: its tail-coefficient matrix is invertible. -/
theorem ellipticPrincipalLinearMap_injective {a b N : ℕ} (h : a + b ≤ N) :
    Function.Injective (ellipticPrincipalLinearMap a b N) := by
  intro u v huv
  apply mulVec_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det _).mpr (ellipticTailMatrix_det_isUnit a b N))
  funext i
  rw [← ellipticPrincipalMap_tail h, ← ellipticPrincipalMap_tail h]
  exact congrFun huv ⟨a + b + i, by omega⟩

/-- Consequently the realizable principal-data image has dimension `N - (a + b) + 1`. -/
theorem finrank_range_ellipticPrincipalLinearMap {a b N : ℕ} (h : a + b ≤ N) :
    Module.finrank ℂ (LinearMap.range (ellipticPrincipalLinearMap a b N)) =
      N - (a + b) + 1 := by
  rw [LinearMap.finrank_range_of_inj (ellipticPrincipalLinearMap_injective h)]
  simp

/-- The low rows are the complete obstruction equations once the tail solution is fixed. -/
def SatisfiesEllipticObstructions {a b N : ℕ} (h : a + b ≤ N) (c : Fin (N + 1) → ℂ) :
    Prop := ∀ n : Fin (a + b),
      ellipticPrincipalMap a b N (ellipticSolution h c) ⟨n, by omega⟩ = c ⟨n, by omega⟩

/-- The `a + b` obstruction equations, packaged as a linear map. -/
@[expose] def ellipticObstructionLinearMap {a b N : ℕ} (h : a + b ≤ N) :
    (Fin (N + 1) → ℂ) →ₗ[ℂ] (Fin (a + b) → ℂ) where
  toFun c n := ellipticPrincipalMap a b N (ellipticSolution h c) ⟨n, by omega⟩ -
    c ⟨n, by omega⟩
  map_add' c d := by
    funext n
    simp [ellipticSolution, ellipticTailData, ellipticPrincipalMap, Matrix.mulVec,
      dotProduct, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' z c := by
    funext n
    simp only [ellipticSolution, ellipticTailData, ellipticPrincipalMap, Matrix.mulVec,
      dotProduct, Pi.smul_apply, smul_eq_mul]
    simp_rw [Finset.mul_sum, mul_sub]
    simp only [RingHom.id_apply]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring

@[simp]
theorem ellipticObstructionLinearMap_apply {a b N : ℕ} (h : a + b ≤ N)
    (c : Fin (N + 1) → ℂ) (n : Fin (a + b)) :
    ellipticObstructionLinearMap h c n =
      ellipticPrincipalMap a b N (ellipticSolution h c) ⟨n, by omega⟩ -
        c ⟨n, by omega⟩ := rfl

theorem satisfiesEllipticObstructions_iff_map_eq_zero {a b N : ℕ} (h : a + b ≤ N)
    (c : Fin (N + 1) → ℂ) :
    SatisfiesEllipticObstructions h c ↔ ellipticObstructionLinearMap h c = 0 := by
  rw [SatisfiesEllipticObstructions]
  constructor
  · intro hc
    funext n
    simp [hc n]
  · intro hc n
    have hn := congrFun hc n
    simpa using sub_eq_zero.mp hn

/-- The obstruction map is onto, so its `a + b` equations are independent. -/
theorem ellipticObstructionLinearMap_surjective {a b N : ℕ} (h : a + b ≤ N) :
    Function.Surjective (ellipticObstructionLinearMap h) := by
  intro v
  let c : Fin (N + 1) → ℂ := fun n ↦
    if hn : (n : ℕ) < a + b then -v ⟨n, hn⟩ else 0
  have htail : ellipticTailData h c = 0 := by
    funext i
    simp [ellipticTailData, c]
  have hsolution : ellipticSolution h c = 0 := by
    simp [ellipticSolution, htail]
  refine ⟨c, ?_⟩
  funext n
  simp [ellipticObstructionLinearMap_apply, hsolution, ellipticPrincipalMap, c, n.isLt]

/-- Thus the obstruction rank is exactly `a + b`. -/
theorem finrank_range_ellipticObstructionLinearMap {a b N : ℕ} (h : a + b ≤ N) :
    Module.finrank ℂ (LinearMap.range (ellipticObstructionLinearMap h)) = a + b := by
  rw [LinearMap.range_eq_top.mpr (ellipticObstructionLinearMap_surjective h),
    finrank_top]
  simp

/-- When every principal coefficient is obstructed, the obstruction map is the identity on the
full principal-data space. -/
def ellipticFullDataObstructionLinearMap (N : ℕ) :
    (Fin (N + 1) → ℂ) →ₗ[ℂ] (Fin (N + 1) → ℂ) := LinearMap.id

/-- The full-data obstruction map has the maximal rank `N + 1`. -/
theorem finrank_range_ellipticFullDataObstructionLinearMap (N : ℕ) :
    Module.finrank ℂ (LinearMap.range (ellipticFullDataObstructionLinearMap N)) = N + 1 := by
  rw [LinearMap.range_eq_top.mpr]
  · rw [finrank_top]
    simp
  · intro c
    exact ⟨c, rfl⟩

theorem satisfiesEllipticObstructions_iff_fullData {a b N : ℕ} (h : a + b ≤ N)
    (c : Fin (N + 1) → ℂ) :
    SatisfiesEllipticObstructions h c ↔
      ellipticPrincipalMap a b N (ellipticSolution h c) = c := by
  constructor
  · intro hlow
    funext n
    by_cases hn : (n : ℕ) < a + b
    · simpa [SatisfiesEllipticObstructions] using hlow ⟨n, hn⟩
    · let i : Fin (N - (a + b) + 1) := ⟨n - (a + b), by omega⟩
      have hi : a + b + (i : ℕ) = n := by simp [i]; omega
      have htail := congrFun (ellipticTailMatrix_mulVec_ellipticSolution h c) i
      rw [← ellipticPrincipalMap_tail h, ellipticTailData] at htail
      simpa [hi] using htail
  · intro hall n
    exact congrFun hall ⟨n, by omega⟩

/-- The low-row obstruction equations cut out exactly the image of the explicit basis map. -/
theorem mem_range_ellipticPrincipalLinearMap_iff {a b N : ℕ} (h : a + b ≤ N)
    (c : Fin (N + 1) → ℂ) :
    c ∈ LinearMap.range (ellipticPrincipalLinearMap a b N) ↔
      SatisfiesEllipticObstructions h c := by
  constructor
  · rintro ⟨u, rfl⟩
    have htail : ellipticTailMatrix a b N *ᵥ u =
        ellipticTailData h (ellipticPrincipalMap a b N u) := by
      funext i
      rw [← ellipticPrincipalMap_tail h]
      rfl
    have hu := (ellipticTailMatrix_mulVec_eq_iff h
      (ellipticPrincipalMap a b N u) u).mp htail
    apply (satisfiesEllipticObstructions_iff_fullData h _).mpr
    change ellipticPrincipalMap a b N
      (ellipticSolution h (ellipticPrincipalMap a b N u)) = ellipticPrincipalMap a b N u
    rw [← hu]
  · intro hobs
    refine ⟨ellipticSolution h c, ?_⟩
    exact (satisfiesEllipticObstructions_iff_fullData h c).mp hobs

theorem neg_le_meromorphicOrderAt_ellipticCandidateFunction {a b N : ℕ}
    (h : a + b ≤ N) (u : Fin (N - (a + b) + 1) → ℂ) :
    ((-N : ℤ) : WithTop ℤ) ≤
      meromorphicOrderAt (cuspFunction 1 (ellipticCandidateFunction a b N u)) 0 := by
  change ((-N : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt
    (cuspFunction 1 (fun τ ↦ aeval (j τ) (ellipticCandidatePolynomial a b N u))) 0
  rw [← UpperHalfPlane.orderTop_laurentQExpansion
    (meromorphicAt_cuspFunction_aeval_j (ellipticCandidatePolynomial a b N u)),
    HahnSeries.le_orderTop_iff_forall]
  intro n hn
  change (UpperHalfPlane.laurentQExpansion 1
    (ellipticCandidateFunction a b N u)).coeff n = 0
  rw [laurentQExpansion_ellipticCandidateFunction, HahnSeries.coeff_sum]
  apply Finset.sum_eq_zero
  intro r hr
  rw [HahnSeries.coeff_smul]
  apply mul_eq_zero_of_right
  apply HahnSeries.coeff_eq_zero_of_lt_orderTop
  rw [orderTop_laurentQExpansion_ellipticBasisFunction]
  have hrN : a + b + (r : ℕ) ≤ N := by
    have := r.isLt
    omega
  have hrN' : (a : ℤ) + (b : ℤ) + (r : ℕ) ≤ (N : ℤ) := by exact_mod_cast hrN
  have hneg : -(N : ℤ) ≤ -((a : ℤ) + (b : ℤ) + (r : ℕ)) := by omega
  exact hn.trans_le (WithTop.coe_le_coe.mpr hneg)

/-- The complete actual-function realization predicate for elliptic zeros and prescribed
principal data. -/
structure IsEllipticPrincipalRealization (N a b : ℕ) (c : Fin (N + 1) → ℂ)
    (f : ℍ → ℂ) : Prop where
  holo : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f
  invariant : ∀ (γ : SL(2, ℤ)) (τ : ℍ), f (γ • τ) = f τ
  meromorphic : MeromorphicAt (cuspFunction 1 f) 0
  poleOrder : ((-N : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (cuspFunction 1 f) 0
  order_ρ : (3 * a : ℕ∞) ≤ analyticOrderAt (f ∘ ofComplex) (ρ : ℂ)
  order_I : (2 * b : ℕ∞) ≤ analyticOrderAt (f ∘ ofComplex) Complex.I
  principalCoeff : ∀ n : Fin (N + 1),
    (UpperHalfPlane.laurentQExpansion 1 f).coeff (-(n : ℤ)) = c n

theorem ellipticCandidateFunction_isRealization {a b N : ℕ} (h : a + b ≤ N)
    (c : Fin (N + 1) → ℂ) (hobs : SatisfiesEllipticObstructions h c) :
    IsEllipticPrincipalRealization N a b c
      (ellipticCandidateFunction a b N (ellipticSolution h c)) := by
  let u := ellipticSolution h c
  have horders := (ellipticFactor_dvd_iff_orders_of_aeval_j_eq
    (f := ellipticCandidateFunction a b N u)
    (P := ellipticCandidatePolynomial a b N u) (fun τ ↦ rfl) a b).mp
      (ellipticFactor_dvd_ellipticCandidatePolynomial a b N u)
  have hfull := (satisfiesEllipticObstructions_iff_fullData h c).mp hobs
  refine ⟨mdifferentiable_aeval_j _, ?_, meromorphicAt_cuspFunction_aeval_j _,
    neg_le_meromorphicOrderAt_ellipticCandidateFunction h u, horders.1, horders.2, ?_⟩
  · intro γ τ
    simp only [ellipticCandidateFunction, j_smul_SL2Z]
  · intro n
    rw [ellipticCandidateFunction_coeff]
    exact congrFun hfull n

theorem isEllipticPrincipalRealization_iff {a b N : ℕ} (h : a + b ≤ N)
    (c : Fin (N + 1) → ℂ) (f : ℍ → ℂ) :
    IsEllipticPrincipalRealization N a b c f ↔
      SatisfiesEllipticObstructions h c ∧
        f = ellipticCandidateFunction a b N (ellipticSolution h c) := by
  constructor
  · intro hf
    obtain ⟨P, hPdeg, hPf⟩ := exists_natDegree_le_and_aeval_j_eq (R := ℂ) hf.holo
      hf.invariant hf.meromorphic hf.poleOrder (fun n hn ↦ by simp)
    have hdiv : ellipticFactor a b ∣ P :=
      (ellipticFactor_dvd_iff_orders_of_aeval_j_eq hPf a b).mpr ⟨hf.order_ρ, hf.order_I⟩
    obtain ⟨u, huP⟩ := exists_ellipticCandidatePolynomial_eq_of_dvd hPdeg hdiv
    have huf : ellipticCandidateFunction a b N u = f := by
      funext τ
      change aeval (j τ) (ellipticCandidatePolynomial a b N u) = f τ
      rw [huP, hPf τ]
    have hmap : ellipticPrincipalMap a b N u = c := by
      funext n
      rw [← ellipticCandidateFunction_coeff, huf]
      exact hf.principalCoeff n
    have htail : ellipticTailMatrix a b N *ᵥ u = ellipticTailData h c := by
      funext i
      rw [← ellipticPrincipalMap_tail h, congrFun hmap]
      rfl
    have hu : u = ellipticSolution h c :=
      (ellipticTailMatrix_mulVec_eq_iff h c u).mp htail
    have hfull : ellipticPrincipalMap a b N (ellipticSolution h c) = c := by
      rw [← hu]
      exact hmap
    refine ⟨(satisfiesEllipticObstructions_iff_fullData h c).mpr hfull, ?_⟩
    rw [← hu]
    exact huf.symm
  · rintro ⟨hobs, rfl⟩
    exact ellipticCandidateFunction_isRealization h c hobs

/-- For `a + b ≤ N`, the `a + b` low-row equations are necessary and sufficient, and when they
hold the realizing actual modular function is unique. -/
theorem existsUnique_isEllipticPrincipalRealization_iff {a b N : ℕ} (h : a + b ≤ N)
    (c : Fin (N + 1) → ℂ) :
    (∃! f : ℍ → ℂ, IsEllipticPrincipalRealization N a b c f) ↔
      SatisfiesEllipticObstructions h c := by
  constructor
  · rintro ⟨f, hf, huniq⟩
    exact ((isEllipticPrincipalRealization_iff h c f).mp hf).1
  · intro hobs
    refine ⟨ellipticCandidateFunction a b N (ellipticSolution h c),
      ellipticCandidateFunction_isRealization h c hobs, ?_⟩
    intro f hf
    exact ((isEllipticPrincipalRealization_iff h c f).mp hf).2

/-- If the required total elliptic multiplicity exceeds the pole bound, only the zero
function (and hence zero principal data) can occur. -/
theorem isEllipticPrincipalRealization_of_lt_iff {a b N : ℕ} (h : N < a + b)
    (c : Fin (N + 1) → ℂ) (f : ℍ → ℂ) :
    IsEllipticPrincipalRealization N a b c f ↔ f = 0 ∧ c = 0 := by
  constructor
  · intro hf
    obtain ⟨P, hPdeg, hPf⟩ := exists_natDegree_le_and_aeval_j_eq (R := ℂ) hf.holo
      hf.invariant hf.meromorphic hf.poleOrder (fun n hn ↦ by simp)
    have hdiv : ellipticFactor a b ∣ P :=
      (ellipticFactor_dvd_iff_orders_of_aeval_j_eq hPf a b).mpr ⟨hf.order_ρ, hf.order_I⟩
    have hPzero : P = 0 := by
      by_contra hP
      have hdeg := Polynomial.natDegree_le_of_dvd hdiv hP
      rw [natDegree_ellipticFactor] at hdeg
      omega
    have hfzero : f = 0 := by
      funext τ
      rw [← hPf τ, hPzero]
      simp
    refine ⟨hfzero, ?_⟩
    funext n
    rw [← hf.principalCoeff n, hfzero]
    simp
  · rintro ⟨rfl, rfl⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun _ : ℍ ↦ (0 : ℂ))
      simpa using (mdifferentiable_aeval_j (0 : ℂ[X]))
    · simp
    · change MeromorphicAt (cuspFunction 1 (fun _ : ℍ ↦ (0 : ℂ))) 0
      have hcusp : cuspFunction 1 (fun _ : ℍ ↦ (0 : ℂ)) = 0 := by
        rw [UpperHalfPlane.cuspFunction]
        change Function.Periodic.cuspFunction 1 (0 : ℂ → ℂ) = 0
        exact Function.Periodic.cuspFunction_zero 1
      rw [hcusp]
      exact MeromorphicAt.const (0 : ℂ) 0
    · have hz : ellipticCandidateFunction 0 0 N (0 : Fin (N + 1) → ℂ) = 0 := by
        funext τ
        simp [ellipticCandidateFunction, ellipticCandidatePolynomial]
      rw [← hz]
      exact neg_le_meromorphicOrderAt_ellipticCandidateFunction
        (a := 0) (b := 0) (N := N) (Nat.zero_le N) (0 : Fin (N + 1) → ℂ)
    · simp
    · simp
    · simp

/-- In the overdetermined range, existence and uniqueness are equivalent to vanishing of all
principal coefficients. -/
theorem existsUnique_isEllipticPrincipalRealization_of_lt_iff {a b N : ℕ} (h : N < a + b)
    (c : Fin (N + 1) → ℂ) :
    (∃! f : ℍ → ℂ, IsEllipticPrincipalRealization N a b c f) ↔ c = 0 := by
  constructor
  · rintro ⟨f, hf, -⟩
    exact ((isEllipticPrincipalRealization_of_lt_iff h c f).mp hf).2
  · intro hc
    refine ⟨0, (isEllipticPrincipalRealization_of_lt_iff h c 0).mpr ⟨rfl, hc⟩, ?_⟩
    intro f hf
    exact ((isEllipticPrincipalRealization_of_lt_iff h c f).mp hf).1

/-- In the overdetermined range, realizability is the kernel of the full-rank obstruction map. -/
theorem existsUnique_isEllipticPrincipalRealization_of_lt_iff_map_eq_zero
    {a b N : ℕ} (h : N < a + b) (c : Fin (N + 1) → ℂ) :
    (∃! f : ℍ → ℂ, IsEllipticPrincipalRealization N a b c f) ↔
      ellipticFullDataObstructionLinearMap N c = 0 := by
  simpa [ellipticFullDataObstructionLinearMap] using
    existsUnique_isEllipticPrincipalRealization_of_lt_iff h c

end

end TauCeti.ModularForm
