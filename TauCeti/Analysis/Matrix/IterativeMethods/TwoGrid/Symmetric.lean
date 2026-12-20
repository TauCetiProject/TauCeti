/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.EnergyNorm
public import TauCeti.Analysis.Matrix.IterativeMethods.Richardson
public import TauCeti.Analysis.Matrix.IterativeMethods.WeightedApproximation
import TauCeti.Algebra.Order.Field.Power
import TauCeti.Analysis.CStarAlgebra.SelfAdjointSpectrumInterval
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.LinearAlgebra.Matrix.PosDef.Smul

/-!
# Symmetric two-grid convergence in the energy norm

In the Galerkin setting of a multigrid hierarchy, let the smoother at the fine level be symmetric:
`N = W⁻¹` with `W` Hermitian and `A ≤ W`, where `A` is the fine matrix. If the inverse defect
satisfies `A⁻¹ − p A_c⁻¹ r ≤ C_A W⁻¹`, the two-grid matrix `M` with `m ≥ 1` pre- and
post-smoothing steps satisfies, with `ν = 2m` (Hackbusch, Theorem 11.55):

* its energy norm `‖M‖_A` is its spectral radius, the greatest absolute value of a point of its
  spectrum;
* `‖M‖_A ≤ C_A η₀(ν)` if `C_A ≤ 1 + ν`, and `‖M‖_A ≤ (1 − 1/C_A)^ν` otherwise;
* this bound is below `1`.

This is `TauCeti.LevelHierarchy.symmetricTwoGrid_energyOpNorm`.

Conjugation by `L = A^{1/2}` turns `M` into the positive semidefinite matrix
`B = (1 − Y)^m Q̂ (1 − Y)^m` with `Y = L W⁻¹ L` and `Q̂ = L (A⁻¹ − p A_c⁻¹ r) L`, and
`0 ≤ Y ≤ 1`, `0 ≤ Q̂ ≤ 1` and `Q̂ ≤ C_A Y`. For every `α ∈ [0, 1]`, `Q̂ ≤ (1 − α) + α C_A Y`,
so `B` is at most the polynomial `(1 − ξ)^ν (1 − α + α C_A ξ)` evaluated at `Y`. The choice
`α = 1` gives the first bound, and `α = ν / (C_A − 1)`, which is at most `1` when
`C_A ≥ 1 + ν`, gives the second. The operator part
(`TauCeti.norm_one_sub_pow_mul_mul_one_sub_pow_le`) is proved in a normed algebra with an
isometric continuous functional calculus for self-adjoint elements, such as a C⋆-algebra.

## Main results

* `TauCeti.one_sub_pow_mul_le_one_sub_one_div_pow`: for `c > 1` and `ξ ≤ 1`,
  `(1 − ξ)^ν (1 − α + α c ξ) ≤ (1 − 1/c)^ν` with `α = ν / (c − 1)`.
* `TauCeti.norm_one_sub_pow_mul_mul_one_sub_pow_le_of_forall_le`: if `0 ≤ y ≤ 1`, `0 ≤ q ≤ 1`,
  `q ≤ c y`, `α ∈ [0, 1]`, and `(1 − ξ)^{2m} (1 − α + α c ξ) ≤ β` on `[0, 1]`, then
  `‖(1 − y)^m q (1 − y)^m‖ ≤ β`.
* `TauCeti.norm_one_sub_pow_mul_mul_one_sub_pow_le`: under the same hypotheses on `y` and `q` and
  `c ≥ 0`, `‖(1 − y)^m q (1 − y)^m‖` is at most `c η₀(2m)` if `c ≤ 1 + 2m` and `(1 − 1/c)^{2m}`
  otherwise.
* `TauCeti.LevelHierarchy.sqrt_mul_twoGridMatrix`: for positive definite `A`, conjugation by
  `A^{1/2}` turns the two-grid matrix into `(1 − L N L)^ν₂ (L (A⁻¹ − p A_c⁻¹ r) L) (1 − L N L)^ν₁`.
* `TauCeti.LevelHierarchy.symmetricTwoGrid_energyOpNorm`: symmetric two-grid convergence in the
  energy norm.

## References

* Wolfgang Hackbusch, *Iterative Solution of Large Sparse Systems of Equations*, second edition,
  Applied Mathematical Sciences 95, Springer, 2016, Theorem 11.55 with (11.86), p. 309, and
  (11.81), p. 308, for the symmetric smoother.
* A symmetric two-grid bound `C η₀(2m)` for a positive smoother is
  `NASC.norm_symmetricTwoGrid_le` in Bastiaan J. Braams's lean-NASC, `NASC/Multilevel.lean`
  (https://github.com/bjbraams/lean-NASC).
-/

public section

open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace TauCeti

/-- For `c > 1` and `ξ ≤ 1`, with `α = ν / (c − 1)`, `(1 − ξ)^ν (1 − α + α c ξ) ≤ (1 − 1/c)^ν`;
equality holds at `ξ = 1/c`. -/
theorem one_sub_pow_mul_le_one_sub_one_div_pow {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {c ξ : 𝕜} (hc : 1 < c) (hξ : ξ ≤ 1) (ν : ℕ) :
    (1 - ξ) ^ ν * (1 - ν / (c - 1) + ν / (c - 1) * c * ξ) ≤ (1 - 1 / c) ^ ν := by
  have hc1 : c - 1 ≠ 0 := (sub_pos.2 hc).ne'
  have hc0 : 0 < c := zero_lt_one.trans hc
  -- With `s = c (1 − ξ) / (c − 1)`, the left side is `(1 − 1/c)^ν s^ν (1 + ν (1 − s))`.
  set s := c * (1 - ξ) / (c - 1) with hs
  have hs0 : 0 ≤ s := div_nonneg (mul_nonneg hc0.le (sub_nonneg.2 hξ)) (sub_pos.2 hc).le
  have h1 : 1 - ξ = (1 - 1 / c) * s := by
    rw [hs]
    field_simp
  have h2 : 1 - ν / (c - 1) + ν / (c - 1) * c * ξ = 1 + ν * (1 - s) := by
    rw [hs]
    field_simp
    ring
  rw [h1, h2, mul_pow, mul_assoc]
  exact mul_le_of_le_one_right (pow_nonneg (sub_nonneg.2 ((div_le_one hc0).2 hc.le)) ν)
    (pow_mul_one_add_mul_one_sub_le_one hs0 ν)

section Algebra

variable {A : Type*} [NormedRing A] [StarRing A] [NormedAlgebra ℝ A] [PartialOrder A]
  [StarOrderedRing A] [StarModule ℝ A] [IsometricContinuousFunctionalCalculus ℝ A IsSelfAdjoint]
  [NonnegSpectrumClass ℝ A]

/-- **Interpolated two-grid bound.** In a normed algebra with an isometric continuous functional
calculus for self-adjoint elements, let `0 ≤ y ≤ 1`, `0 ≤ q ≤ 1` and `q ≤ c • y`. If
`0 ≤ α ≤ 1` and `(1 − ξ)^{2m} (1 − α + α c ξ) ≤ β` for every `ξ ∈ [0, 1]`, then
`‖(1 − y)^m q (1 − y)^m‖ ≤ β`. -/
theorem norm_one_sub_pow_mul_mul_one_sub_pow_le_of_forall_le {y q : A} {c α β : ℝ}
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hqc : q ≤ c • y)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (m : ℕ)
    (hβ : ∀ ξ ∈ Set.Icc (0 : ℝ) 1, (1 - ξ) ^ (2 * m) * (1 - α + α * c * ξ) ≤ β) :
    ‖(1 - y) ^ m * q * (1 - y) ^ m‖ ≤ β := by
  have hy : IsSelfAdjoint y := .of_nonneg hy0
  have hT : IsSelfAdjoint ((1 - y) ^ m) := ((IsSelfAdjoint.one A).sub hy).pow m
  have hβ0 : 0 ≤ β := (sub_nonneg.2 hα1).trans (by simpa using hβ 0 ⟨le_rfl, zero_le_one⟩)
  -- `q` lies below the convex combination `r = (1 − α) + α c y` of its upper bounds `1`, `c y`.
  set r := 1 - algebraMap ℝ A α + algebraMap ℝ A α * algebraMap ℝ A c * y
  have hqr : q ≤ r := by
    have h : r - q = α • (c • y - q) + (1 - α) • (1 - q) := by
      simp only [r, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, mul_smul_comm]
      module
    rw [← sub_nonneg, h]
    exact add_nonneg (smul_nonneg hα0 (sub_nonneg.2 hqc))
      (smul_nonneg (sub_nonneg.2 hα1) (sub_nonneg.2 hq1))
  -- `(1 − y)^m r (1 − y)^m` is a polynomial in `y`, at most `β` on the spectrum `⊆ [0, 1]`.
  have hcfc := cfc_polynomial ((1 - Polynomial.X) ^ m *
    (1 - Polynomial.C α + Polynomial.C α * Polynomial.C c * Polynomial.X) *
      (1 - Polynomial.X) ^ m) y
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_add,
    Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X, map_mul, map_pow, map_sub, map_add,
    map_one, Polynomial.aeval_C, Polynomial.aeval_X] at hcfc
  have hle : (1 - y) ^ m * r * (1 - y) ^ m ≤ algebraMap ℝ A β := by
    rw [← hcfc]
    refine cfc_le_algebraMap _ β y (fun ξ hξ ↦ ?_) (by fun_prop) hy
    have hξ1 : ξ ≤ 1 := (le_algebraMap_iff_spectrum_le hy).1 (by rwa [map_one]) ξ hξ
    calc (1 - ξ) ^ m * (1 - α + α * c * ξ) * (1 - ξ) ^ m =
        (1 - ξ) ^ (2 * m) * (1 - α + α * c * ξ) := by ring
      _ ≤ β := hβ ξ ⟨spectrum_nonneg_of_nonneg hy0 hξ, hξ1⟩
  have hB0 : 0 ≤ (1 - y) ^ m * q * (1 - y) ^ m := hT.conjugate_nonneg hq0
  have hB := (hT.conjugate_le_conjugate hqr).trans hle
  -- A nonnegative element below `β` has its spectrum in `[0, β]`, hence norm at most `β`.
  have hBsa := IsSelfAdjoint.of_nonneg hB0
  refine (hBsa.norm_le_iff_spectrum_subset_Icc hβ0).2 fun x hx ↦
    ⟨(neg_nonpos.2 hβ0).trans (spectrum_nonneg_of_nonneg hB0 hx),
      (le_algebraMap_iff_spectrum_le hBsa).1 hB x hx⟩

/-- **The symmetric two-grid bound** (Hackbusch, Theorem 11.55, operator form). In a normed
algebra with an isometric continuous functional calculus for self-adjoint elements, let
`0 ≤ y ≤ 1`, `0 ≤ q ≤ 1` and `q ≤ c • y` with `c ≥ 0`. Then `‖(1 − y)^m q (1 − y)^m‖` is at most
`c η₀(2m)` if `c ≤ 1 + 2m`, and at most `(1 − 1/c)^{2m}` otherwise. -/
theorem norm_one_sub_pow_mul_mul_one_sub_pow_le {y q : A} {c : ℝ} (hc : 0 ≤ c)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hqc : q ≤ c • y) (m : ℕ) :
    ‖(1 - y) ^ m * q * (1 - y) ^ m‖ ≤
      if c ≤ 1 + 2 * m then c * richardsonEta (2 * m) else (1 - 1 / c) ^ (2 * m) := by
  split_ifs with h
  · refine norm_one_sub_pow_mul_mul_one_sub_pow_le_of_forall_le hy0 hy1 hq0 hq1 hqc
      zero_le_one le_rfl m fun ξ hξ ↦ ?_
    calc (1 - ξ) ^ (2 * m) * (1 - 1 + 1 * c * ξ) = c * (ξ * (1 - ξ) ^ (2 * m)) := by ring
      _ ≤ c * richardsonEta (2 * m) :=
        mul_le_mul_of_nonneg_left (mul_one_sub_pow_le_richardsonEta hξ.2 _) hc
  · have hc1 : 1 < c := by
      have : (0 : ℝ) ≤ m := m.cast_nonneg
      linarith
    have hα : ((2 * m : ℕ) : ℝ) / (c - 1) ≤ 1 :=
      (div_le_one (sub_pos.2 hc1)).2 (by push_cast; linarith)
    exact norm_one_sub_pow_mul_mul_one_sub_pow_le_of_forall_le hy0 hy1 hq0 hq1 hqc
      (div_nonneg (Nat.cast_nonneg _) (sub_pos.2 hc1).le) hα m
      fun ξ hξ ↦ one_sub_pow_mul_le_one_sub_one_div_pow hc1 hξ.2 (2 * m)

end Algebra

namespace LevelHierarchy

open Matrix

variable {𝕜 : Type*} [RCLike 𝕜] (H : LevelHierarchy 𝕜)

/-- **The two-grid matrix in the energy scale.** If the fine matrix `A` is positive definite, then
`L = A^{1/2}` conjugates the smoother `S = 1 − N A` into `1 − L N L` and the two-grid matrix
into `(1 − L N L)^ν₂ (L (A⁻¹ − p A_c⁻¹ r) L) (1 − L N L)^ν₁`:
`L M^TG(ν₁, ν₂) = (1 − L N L)^ν₂ (L (A⁻¹ − p A_c⁻¹ r) L) (1 − L N L)^ν₁ L`. -/
theorem sqrt_mul_twoGridMatrix {ℓ : ℕ} (hA : (H.A (ℓ + 1)).PosDef) (ν₁ ν₂ : ℕ) :
    CFC.sqrt (H.A (ℓ + 1)) * H.twoGridMatrix ν₁ ν₂ ℓ =
      (1 - CFC.sqrt (H.A (ℓ + 1)) * H.N (ℓ + 1) * CFC.sqrt (H.A (ℓ + 1))) ^ ν₂ *
        (CFC.sqrt (H.A (ℓ + 1)) * ((H.A (ℓ + 1))⁻¹ - H.prol ℓ * (H.A ℓ)⁻¹ * H.restr ℓ) *
          CFC.sqrt (H.A (ℓ + 1))) *
        (1 - CFC.sqrt (H.A (ℓ + 1)) * H.N (ℓ + 1) * CFC.sqrt (H.A (ℓ + 1))) ^ ν₁ *
        CFC.sqrt (H.A (ℓ + 1)) := by
  set L := CFC.sqrt (H.A (ℓ + 1))
  have hLL : L * L = H.A (ℓ + 1) := CFC.sqrt_mul_sqrt_self _ hA.posSemidef.nonneg
  have hLS : SemiconjBy L (H.smoother (ℓ + 1)) (1 - L * H.N (ℓ + 1) * L) := by
    rw [SemiconjBy, smoother_def, Matrix.mul_sub, Matrix.sub_mul, ← hLL]
    simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
  calc L * H.twoGridMatrix ν₁ ν₂ ℓ = L * H.smoother (ℓ + 1) ^ ν₂ *
      ((H.A (ℓ + 1))⁻¹ - H.prol ℓ * (H.A ℓ)⁻¹ * H.restr ℓ) * L * (L * H.smoother (ℓ + 1) ^ ν₁) := by
        rw [H.twoGridMatrix_eq ν₁ ν₂ ℓ hA.isUnit, ← hLL]
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [(hLS.pow_right ν₂).eq, (hLS.pow_right ν₁).eq]
        simp only [Matrix.mul_assoc]

/-- **Symmetric two-grid convergence** (Hackbusch, Theorem 11.55). In the Galerkin setting at the
nonempty fine level `ℓ + 1`, with a symmetric smoother `N = W⁻¹` (`W` Hermitian, `A ≤ W`) and
`A⁻¹ − p A_c⁻¹ r ≤ C_A W⁻¹` in the Loewner order, the two-grid matrix with `m ≥ 1` pre- and
post-smoothing steps has energy norm equal to its spectral radius, the greatest absolute value of a
point of its spectrum. With `ν = 2m`, that norm is at most `C_A η₀(ν)` if `C_A ≤ 1 + ν` and
`(1 − 1/C_A)^ν` otherwise, where `η₀` is `TauCeti.richardsonEta`, and this bound is below `1`. -/
theorem symmetricTwoGrid_energyOpNorm {W : (ℓ : ℕ) → Matrix (Fin (H.size ℓ)) (Fin (H.size ℓ)) 𝕜}
    {ℓ m : ℕ} {C_A : ℝ} (hm : 1 ≤ m) (hsize : 0 < H.size (ℓ + 1)) (hG : H.IsGalerkinLevel ℓ)
    (hW : H.IsSymmetricSmoother W ℓ)
    (hA : (C_A • (W (ℓ + 1))⁻¹ -
      ((H.A (ℓ + 1))⁻¹ - H.prol ℓ * (H.A ℓ)⁻¹ * H.restr ℓ)).PosSemidef) :
    IsGreatest ((fun μ : 𝕜 => ‖μ‖) '' spectrum 𝕜 (H.twoGridMatrix m m ℓ))
        (energyOpNorm (H.A (ℓ + 1)) (H.twoGridMatrix m m ℓ)) ∧
      energyOpNorm (H.A (ℓ + 1)) (H.twoGridMatrix m m ℓ) ≤
        (if C_A ≤ 1 + 2 * m then C_A * richardsonEta (2 * m) else (1 - 1 / C_A) ^ (2 * m)) ∧
      (if C_A ≤ 1 + 2 * m then C_A * richardsonEta (2 * m) else (1 - 1 / C_A) ^ (2 * m)) < 1 := by
  have hne : Nonempty (Fin (H.size (ℓ + 1))) := ⟨⟨0, hsize⟩⟩
  have hpd := hG.posDef_fine
  have hWpd := hW.posDef_weight hpd
  have hQ := posSemidef_inv_sub_coarse hG
  have hdet := hpd.isUnit_det_sqrt
  have hLM := H.sqrt_mul_twoGridMatrix hpd m m
  rw [hW.N_eq] at hLM
  set A := H.A (ℓ + 1)
  set Q := A⁻¹ - H.prol ℓ * (H.A ℓ)⁻¹ * H.restr ℓ
  set L := CFC.sqrt A
  set Y := L * (W (ℓ + 1))⁻¹ * L
  set B := (1 - Y) ^ m * (L * Q * L) * (1 - Y) ^ m
  -- `M = L⁻¹ B L`, so `M` has the energy norm `‖B‖` and the spectrum of `B`.
  have hnorm : energyOpNorm A (H.twoGridMatrix m m ℓ) = ‖B‖ := by
    rw [hpd.energyOpNorm_eq_l2_opNorm, hLM, Matrix.mul_nonsing_inv_cancel_right _ _ hdet]
  have hspec : spectrum 𝕜 (H.twoGridMatrix m m ℓ) = spectrum 𝕜 B := by
    have hLu : IsUnit L := (isUnit_iff_isUnit_det L).2 hdet
    have h := spectrum.units_conjugate' (R := 𝕜) (a := B) (u := hLu.unit)
    rwa [Matrix.coe_units_inv, IsUnit.unit_spec, Matrix.mul_assoc, ← hLM,
      Matrix.nonsing_inv_mul_cancel_left _ _ hdet] at h
  -- The hypotheses of `TauCeti.norm_one_sub_pow_mul_mul_one_sub_pow_le` for `Y` and `L Q L`.
  have hY1 : (1 - Y).PosSemidef :=
    hWpd.posSemidef_one_sub_sqrt_mul_inv_mul_sqrt hW.posSemidef_sub
  have hQ0 : (L * Q * L).PosSemidef := PosSemidef.sqrt_mul_mul_sqrt A hQ
  have hQY : (C_A • Y - L * Q * L).PosSemidef := by
    simpa only [Y, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul] using
      PosSemidef.sqrt_mul_mul_sqrt A hA
  have hB : B.IsHermitian := by
    have h := isHermitian_conjTranspose_mul_mul ((1 - Y) ^ m) hQ0.isHermitian
    rwa [(hY1.isHermitian.pow m).eq] at h
  let : NormedAlgebra ℝ (Matrix (Fin (H.size (ℓ + 1))) (Fin (H.size (ℓ + 1))) 𝕜) :=
    Matrix.l2OpNormedAlgebraReal
  refine ⟨hspec ▸ hnorm ▸ hB.isGreatest_norm_spectrum, ?_, ?_⟩
  · rw [hnorm]
    -- `C_A ≥ 0`, as `C_A W⁻¹ ≥ Q ≥ 0` with `W⁻¹` positive definite on a nonempty level.
    exact norm_one_sub_pow_mul_mul_one_sub_pow_le
      (hWpd.inv.posSemidef_smul_iff.1 (sub_add_cancel (C_A • (W (ℓ + 1))⁻¹) Q ▸ hA.add hQ))
      (nonneg_iff_posSemidef.2 (PosSemidef.sqrt_mul_mul_sqrt A hWpd.inv.posSemidef))
      (Matrix.le_iff.2 hY1) (nonneg_iff_posSemidef.2 hQ0)
      (Matrix.le_iff.2 hG.posSemidef_one_sub_sqrt_mul_inv_sub_coarse_mul_sqrt)
      (Matrix.le_iff.2 hQY) m
  · split_ifs with h
    · exact mul_richardsonEta_lt_one (by omega) (by push_cast; exact h)
    · have hc1 : 1 < C_A := by
        have : (1 : ℝ) ≤ m := by exact_mod_cast hm
        linarith
      exact pow_lt_one₀ (sub_nonneg.2 ((div_le_one (zero_lt_one.trans hc1)).2 hc1.le))
        (sub_lt_self _ (by positivity)) (by omega)

end LevelHierarchy

end TauCeti
