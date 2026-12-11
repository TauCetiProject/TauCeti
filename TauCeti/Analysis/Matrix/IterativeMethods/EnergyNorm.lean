/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Analysis.Matrix.IterativeMethods.Galerkin
public import TauCeti.Analysis.Matrix.IterativeMethods.Richardson
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Sqrt

/-!
# The energy norm and two-grid convergence with Richardson smoothing

For a matrix `A`, the energy norm of a vector is `‖v‖_A = √(Re (v* A v))`
(`Matrix.energyNorm`), and the energy norm of a matrix `M` is the least constant `c ≥ 0` with
`‖M v‖_A ≤ c ‖v‖_A` for every `v` (`Matrix.energyOpNorm`). For a Gram matrix `A = Lᴴ L` the
energy norm of `v` is the Euclidean norm of `L v` (`Matrix.energyNorm_conjTranspose_mul_self`).
For positive definite `A` this applies to `L = A^{1/2}`, so the energy norm of `M` is at most the
spectral norm of `L M L⁻¹` (`Matrix.energyOpNorm_le_l2_opNorm`) and bounds `‖M v‖_A`
(`Matrix.energyNorm_mulVec_le`).

In the Galerkin setting of a multigrid hierarchy, with Richardson's smoother `N = ‖A‖⁻¹ I` and
`‖A‖ ‖A⁻¹ − p A_c⁻¹ r‖ ≤ C_A`, the two-grid matrix satisfies (Hackbusch, Theorem 11.47)

`‖M^TG(ν₁, ν₂)‖_A ≤ C_A √(η₀(2ν₁) η₀(2ν₂))` and `‖M^TG(ν₁, 0)‖_A ≤ √(C_A η₀(2ν₁))`

(`TauCeti.LevelHierarchy.energyOpNorm_twoGridMatrix_le_richardson`). With `Q = A⁻¹ − p A_c⁻¹ r`,
which is positive semidefinite and at most `A⁻¹`, the conjugate `L M^TG L⁻¹` is
`S^ν₂ L Q L S^ν₁ = X₂ᴴ X₁` with `X = Q^{1/2} L S^ν`, and `‖X‖² = ‖Q^{1/2} A S^{2ν} Q^{1/2}‖ ≤
‖Q‖ ‖A S^{2ν}‖ ≤ C_A η₀(2ν)` by Richardson's smoothing bound; without post-smoothing the factor
`L Q^{1/2}` has norm at most `1`, as `0 ≤ L Q L ≤ I`.

## Main definitions

* `Matrix.energyNorm`: the energy norm `‖v‖_A = √(Re (v* A v))`.
* `Matrix.energyOpNorm`: the operator norm of a matrix in the energy norm.

## Main results

* `Matrix.energyOpNorm_le`, `Matrix.energyOpNorm_nonneg`: the defining bound.
* `Matrix.energyNorm_conjTranspose_mul_self`, `Matrix.energyNorm_one`: the energy norm of a Gram
  matrix, and the Euclidean norm as the energy norm of `1`.
* `Matrix.energyOpNorm_le_l2_opNorm`, `Matrix.energyNorm_mulVec_le`: comparison with the spectral
  norm through `A^{1/2}`.
* `TauCeti.LevelHierarchy.energyOpNorm_twoGridMatrix_le_richardson`: two-grid convergence in the
  energy norm with Richardson smoothing.

## References

* W. Hackbusch, *Iterative Solution of Large Sparse Systems of Equations*, 2nd ed., Applied
  Mathematical Sciences 95, Springer, 2016, Theorem 11.47 and the estimate before it, p. 306,
  with (11.78a,b) for Richardson's iteration.
-/

public section

open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace Matrix

variable {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜]

/-- The energy norm `‖v‖_A = √(Re (v* A v))` of a vector `v` for a matrix `A`; for `A = 1` it is
the Euclidean norm. It is a norm when `A` is positive definite. -/
noncomputable def energyNorm (A : Matrix ι ι 𝕜) (v : ι → 𝕜) : ℝ :=
  √(RCLike.re (star v ⬝ᵥ (A *ᵥ v)))

/-- The defining formula of `Matrix.energyNorm`. -/
theorem energyNorm_def (A : Matrix ι ι 𝕜) (v : ι → 𝕜) :
    energyNorm A v = √(RCLike.re (star v ⬝ᵥ (A *ᵥ v))) :=
  (rfl)

/-- The energy norm is nonnegative. -/
theorem energyNorm_nonneg (A : Matrix ι ι 𝕜) (v : ι → 𝕜) : 0 ≤ energyNorm A v :=
  Real.sqrt_nonneg _

/-- The energy norm of the zero vector is `0`. -/
@[simp]
theorem energyNorm_zero_right (A : Matrix ι ι 𝕜) : energyNorm A 0 = 0 := by
  simp [energyNorm_def]

/-- For a Gram matrix `Lᴴ L`, the energy norm of `v` is the Euclidean norm of `L v`. -/
theorem energyNorm_conjTranspose_mul_self {κ : Type*} [Fintype κ] (L : Matrix κ ι 𝕜)
    (v : ι → 𝕜) : energyNorm (Lᴴ * L) v = ‖WithLp.toLp 2 (L *ᵥ v)‖ := by
  rw [energyNorm_def, EuclideanSpace.norm_eq, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]
  congr 1
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, RCLike.conj_mul, map_sum]
  norm_cast

/-- For `A = 1` the energy norm is the Euclidean norm. -/
@[simp]
theorem energyNorm_one [DecidableEq ι] (v : ι → 𝕜) : energyNorm 1 v = ‖WithLp.toLp 2 v‖ := by
  simpa using energyNorm_conjTranspose_mul_self (1 : Matrix ι ι 𝕜) v

/-- The operator norm `‖M‖_A` of a matrix `M` in the energy norm of `A`: the least `c ≥ 0` with
`‖M v‖_A ≤ c ‖v‖_A` for every `v`, and the junk value `0` when there is no such `c` (which does
not happen for positive definite `A`). -/
noncomputable def energyOpNorm (A M : Matrix ι ι 𝕜) : ℝ :=
  sInf {c : ℝ | 0 ≤ c ∧ ∀ v, energyNorm A (M *ᵥ v) ≤ c * energyNorm A v}

/-- The defining formula of `Matrix.energyOpNorm`. -/
theorem energyOpNorm_def (A M : Matrix ι ι 𝕜) :
    energyOpNorm A M = sInf {c : ℝ | 0 ≤ c ∧ ∀ v, energyNorm A (M *ᵥ v) ≤ c * energyNorm A v} :=
  (rfl)

/-- The energy operator norm is nonnegative. -/
theorem energyOpNorm_nonneg (A M : Matrix ι ι 𝕜) : 0 ≤ energyOpNorm A M :=
  Real.sInf_nonneg fun _ hc ↦ hc.1

/-- A constant `c ≥ 0` with `‖M v‖_A ≤ c ‖v‖_A` for every `v` bounds `‖M‖_A`. -/
theorem energyOpNorm_le {A M : Matrix ι ι 𝕜} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v, energyNorm A (M *ᵥ v) ≤ c * energyNorm A v) : energyOpNorm A M ≤ c :=
  csInf_le ⟨0, fun _ hd ↦ hd.1⟩ ⟨hc, h⟩

variable [DecidableEq ι]

/-- For positive definite `A`, `‖M v‖_A ≤ ‖A^{1/2} M A^{-1/2}‖ ‖v‖_A` for every `v`. -/
theorem energyNorm_mulVec_le_l2_opNorm_mul {A : Matrix ι ι 𝕜} (hA : A.PosDef)
    (M : Matrix ι ι 𝕜) (v : ι → 𝕜) :
    energyNorm A (M *ᵥ v) ≤ ‖CFC.sqrt A * M * (CFC.sqrt A)⁻¹‖ * energyNorm A v := by
  have hX : (CFC.sqrt A * M * (CFC.sqrt A)⁻¹) *ᵥ (CFC.sqrt A *ᵥ v) = CFC.sqrt A *ᵥ (M *ᵥ v) := by
    rw [mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hA.isUnit_det_sqrt,
      Matrix.mul_one, mulVec_mulVec]
  have h := l2_opNorm_mulVec (CFC.sqrt A * M * (CFC.sqrt A)⁻¹) (WithLp.toLp 2 (CFC.sqrt A *ᵥ v))
  rw [WithLp.ofLp_toLp, hX] at h
  have hE := energyNorm_conjTranspose_mul_self (CFC.sqrt A)
  rw [(nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg A)).isHermitian.eq,
    CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg] at hE
  rwa [hE, hE]

/-- For positive definite `A`, the energy norm of `M` is at most the spectral norm of
`A^{1/2} M A^{-1/2}`. -/
theorem energyOpNorm_le_l2_opNorm {A : Matrix ι ι 𝕜} (hA : A.PosDef) (M : Matrix ι ι 𝕜) :
    energyOpNorm A M ≤ ‖CFC.sqrt A * M * (CFC.sqrt A)⁻¹‖ :=
  energyOpNorm_le (norm_nonneg _) (energyNorm_mulVec_le_l2_opNorm_mul hA M)

omit [DecidableEq ι] in
/-- For positive definite `A`, `‖M v‖_A ≤ ‖M‖_A ‖v‖_A` for every `v`. -/
theorem energyNorm_mulVec_le {A : Matrix ι ι 𝕜} (hA : A.PosDef) (M : Matrix ι ι 𝕜) (v : ι → 𝕜) :
    energyNorm A (M *ᵥ v) ≤ energyOpNorm A M * energyNorm A v := by
  classical
  have hmem : ‖CFC.sqrt A * M * (CFC.sqrt A)⁻¹‖ ∈
      {c : ℝ | 0 ≤ c ∧ ∀ v, energyNorm A (M *ᵥ v) ≤ c * energyNorm A v} :=
    ⟨norm_nonneg _, energyNorm_mulVec_le_l2_opNorm_mul hA M⟩
  rcases (energyNorm_nonneg A v).eq_or_lt with h0 | hpos
  · have h := energyNorm_mulVec_le_l2_opNorm_mul hA M v
    rw [← h0, mul_zero] at h ⊢
    exact h
  rw [← div_le_iff₀ hpos, energyOpNorm_def]
  exact le_csInf ⟨_, hmem⟩ fun c hc ↦ (div_le_iff₀ hpos).2 (hc.2 v)

end Matrix

namespace TauCeti.LevelHierarchy

open Matrix

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- The smoothing factor of Richardson's iteration: for positive semidefinite `A` and `Q`,
`‖Q^{1/2} A^{1/2} (I − ‖A‖⁻¹ A)^ν‖² ≤ ‖Q‖ η₀(2ν) ‖A‖`. -/
private theorem norm_sqrt_mul_sqrt_mul_pow_sq_le {A Q : Matrix n n 𝕜} (hA : A.PosSemidef)
    (hQ : Q.PosSemidef) (ν : ℕ) :
    ‖CFC.sqrt Q * CFC.sqrt A * (1 - (‖A‖⁻¹ : ℝ) • A) ^ ν‖ ^ 2 ≤
      ‖Q‖ * (richardsonEta (2 * ν) * ‖A‖) := by
  set L := CFC.sqrt A
  set R := CFC.sqrt Q
  set S := (1 : Matrix n n 𝕜) - (‖A‖⁻¹ : ℝ) • A with hSdef
  have hLL : L * L = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  have hLh : Lᴴ = L := (nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg A)).isHermitian.eq
  have hRh : Rᴴ = R := (nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg Q)).isHermitian.eq
  have hSh : Sᴴ = S := by
    rw [hSdef, conjTranspose_sub, conjTranspose_one, conjTranspose_smul, star_trivial,
      hA.isHermitian.eq]
  have hLS : Commute L (S ^ ν) := by
    refine Commute.pow_right ?_ ν
    rw [hSdef, ← hLL]
    exact (Commute.one_right L).sub_right
      (((Commute.refl L).mul_right (Commute.refl L)).smul_right _)
  -- `X Xᴴ = R (A S^{2ν}) R` for `X = R L S^ν`.
  have hXX : (R * L * S ^ ν) * (R * L * S ^ ν)ᴴ = R * (A * S ^ (2 * ν)) * R := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_pow, hSh, hLh, hRh, two_mul, pow_add,
      ← hLL]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (S ^ ν) (S ^ ν), (hLS.symm.mul_left hLS.symm).left_comm,
      Matrix.mul_assoc (S ^ ν) (S ^ ν)]
  have hR : ‖R‖ * ‖R‖ = ‖Q‖ := by
    let : NormedAlgebra ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal
    rw [CFC.norm_sqrt Q hQ.nonneg]
    exact Real.mul_self_sqrt (norm_nonneg Q)
  rw [sq, ← l2_opNorm_mul_conjTranspose_self, hXX]
  calc ‖R * (A * S ^ (2 * ν)) * R‖ ≤ ‖R‖ * ‖A * S ^ (2 * ν)‖ * ‖R‖ := norm_mul₃_le
    _ = ‖Q‖ * ‖A * S ^ (2 * ν)‖ := by rw [mul_right_comm, hR]
    _ ≤ ‖Q‖ * (richardsonEta (2 * ν) * ‖A‖) :=
      mul_le_mul_of_nonneg_left (hA.norm_mul_one_sub_inv_norm_smul_pow_le (2 * ν)) (norm_nonneg _)

/-- Conjugating `S^ν₂ Q (A S^ν₁)` by `L = A^{1/2}` gives `X₂ᴴ X₁` with `Xᵢ = R L S^νᵢ`, where
`R * R = Q`, the matrices `L`, `R`, `S` are Hermitian and `L` commutes with `S`. -/
private theorem sqrt_mul_mul_inv_sqrt_eq {A Q S L R : Matrix n n 𝕜} (hLL : L * L = A)
    (hL : IsUnit L.det) (hRR : R * R = Q) (hLh : Lᴴ = L) (hRh : Rᴴ = R) (hSh : Sᴴ = S)
    (hLS : Commute L S) (ν₁ ν₂ : ℕ) :
    L * (S ^ ν₂ * Q * (A * S ^ ν₁)) * L⁻¹ = (R * L * S ^ ν₂)ᴴ * (R * L * S ^ ν₁) := by
  have h₁ : L * S ^ ν₁ * L⁻¹ = S ^ ν₁ := by
    rw [(hLS.pow_right ν₁).eq, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hL, Matrix.mul_one]
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_pow, hSh, hLh, hRh, ← hLL, ← hRR]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc L (S ^ ν₁), h₁, ← Matrix.mul_assoc L (S ^ ν₂), (hLS.pow_right ν₂).eq]
  simp only [Matrix.mul_assoc]

variable (H : LevelHierarchy 𝕜)

/-- In the Galerkin setting, with `Q = A⁻¹ − p A_c⁻¹ r` at the fine level, `‖Q^{1/2} A^{1/2}‖ ≤ 1`,
as `A^{1/2} Q A^{1/2} = I − A^{1/2} p A_c⁻¹ pᴴ A^{1/2} ≤ I`. -/
private theorem norm_sqrt_inv_sub_coarse_mul_sqrt_le_one {ℓ : ℕ} (hG : H.IsGalerkinLevel ℓ) :
    ‖CFC.sqrt ((H.A (ℓ + 1))⁻¹ - H.prol ℓ * (H.A ℓ)⁻¹ * H.restr ℓ) * CFC.sqrt (H.A (ℓ + 1))‖ ≤
      1 := by
  have hpd := hG.posDef_fine
  have hQ := posSemidef_inv_sub_coarse hG
  set A := H.A (ℓ + 1)
  set Q := A⁻¹ - H.prol ℓ * (H.A ℓ)⁻¹ * H.restr ℓ with hQdef
  have hRR : CFC.sqrt Q * CFC.sqrt Q = Q := CFC.sqrt_mul_sqrt_self Q hQ.nonneg
  have hdet := hpd.isUnit_det_sqrt
  have hLAL : CFC.sqrt A * A⁻¹ * CFC.sqrt A = 1 := by
    rw [← hpd.posSemidef.inv_sqrt_mul_inv_sqrt, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul, Matrix.nonsing_inv_mul _ hdet]
  have hP : (CFC.sqrt A * (H.prol ℓ * (H.A ℓ)⁻¹ * H.restr ℓ) * CFC.sqrt A).PosSemidef := by
    have := (hG.posDef_coarse.inv.posSemidef.mul_mul_conjTranspose_same
      (H.prol ℓ)).conjTranspose_mul_mul_same (CFC.sqrt A)
    rwa [(nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg A)).isHermitian.eq, ← hG.restr_eq] at this
  have hid : (1 : ℝ) • 1 - (CFC.sqrt Q * CFC.sqrt A)ᴴ * (CFC.sqrt Q * CFC.sqrt A) =
      CFC.sqrt A * (H.prol ℓ * (H.A ℓ)⁻¹ * H.restr ℓ) * CFC.sqrt A := by
    rw [one_smul, conjTranspose_mul, (nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg Q)).isHermitian.eq,
      (nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg A)).isHermitian.eq, Matrix.mul_assoc,
      ← Matrix.mul_assoc (CFC.sqrt Q), hRR, ← Matrix.mul_assoc, hQdef, Matrix.mul_sub,
      Matrix.sub_mul, hLAL, sub_sub_cancel]
  have := (l2_opNorm_sq_le_iff_posSemidef zero_le_one).2 (hid ▸ hP)
  exact (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this

/-- **Two-grid convergence in the energy norm with Richardson smoothing** (Hackbusch, Theorem
11.47). In the Galerkin setting, if the smoother at the fine level `ℓ + 1` is Richardson's
iteration `N = ‖A‖⁻¹ I` and `‖A‖ ‖A⁻¹ − p A_c⁻¹ r‖ ≤ C_A`, then the two-grid matrix with `ν₁`
pre- and `ν₂` post-smoothing steps has energy norm at most `C_A √(η₀(2ν₁) η₀(2ν₂))`, and without
post-smoothing at most `√(C_A η₀(2ν₁))`, where `η₀` is `richardsonEta`. -/
theorem energyOpNorm_twoGridMatrix_le_richardson {ℓ : ℕ} {C_A : ℝ} (hG : H.IsGalerkinLevel ℓ)
    (hN : H.N (ℓ + 1) = (‖H.A (ℓ + 1)‖⁻¹ : ℝ) • 1)
    (hA : ‖H.A (ℓ + 1)‖ * ‖(H.A (ℓ + 1))⁻¹ - H.prol ℓ * (H.A ℓ)⁻¹ * H.restr ℓ‖ ≤ C_A)
    (ν₁ ν₂ : ℕ) :
    energyOpNorm (H.A (ℓ + 1)) (H.twoGridMatrix ν₁ ν₂ ℓ) ≤
        C_A * √(richardsonEta (2 * ν₁) * richardsonEta (2 * ν₂)) ∧
      energyOpNorm (H.A (ℓ + 1)) (H.twoGridMatrix ν₁ 0 ℓ) ≤
        √(C_A * richardsonEta (2 * ν₁)) := by
  have hpd := hG.posDef_fine
  have hQ := posSemidef_inv_sub_coarse hG
  set A := H.A (ℓ + 1)
  set Q := A⁻¹ - H.prol ℓ * (H.A ℓ)⁻¹ * H.restr ℓ
  have hS : H.smoother (ℓ + 1) = 1 - (‖A‖⁻¹ : ℝ) • A := by
    rw [smoother_def, hN, Matrix.smul_mul, Matrix.one_mul]
  have hLL : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hpd.posSemidef.nonneg
  have hRR : CFC.sqrt Q * CFC.sqrt Q = Q := CFC.sqrt_mul_sqrt_self Q hQ.nonneg
  have hSh : (1 - (‖A‖⁻¹ : ℝ) • A)ᴴ = 1 - (‖A‖⁻¹ : ℝ) • A := by
    rw [conjTranspose_sub, conjTranspose_one, conjTranspose_smul, star_trivial,
      hpd.isHermitian.eq]
  have hLS : Commute (CFC.sqrt A) (1 - (‖A‖⁻¹ : ℝ) • A) := by
    conv_rhs => rw [← hLL]
    exact (Commute.one_right _).sub_right
      (((Commute.refl _).mul_right (Commute.refl _)).smul_right _)
  have hconj := sqrt_mul_mul_inv_sqrt_eq hLL hpd.isUnit_det_sqrt hRR
    (nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg A)).isHermitian.eq
    (nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg Q)).isHermitian.eq hSh hLS
  have hM (ν₁ ν₂ : ℕ) : energyOpNorm A (H.twoGridMatrix ν₁ ν₂ ℓ) ≤
      ‖(CFC.sqrt Q * CFC.sqrt A * (1 - (‖A‖⁻¹ : ℝ) • A) ^ ν₂)ᴴ *
        (CFC.sqrt Q * CFC.sqrt A * (1 - (‖A‖⁻¹ : ℝ) • A) ^ ν₁)‖ := by
    rw [← hconj, ← hS, ← H.twoGridMatrix_eq ν₁ ν₂ ℓ hpd.isUnit]
    exact energyOpNorm_le_l2_opNorm hpd _
  have hX' (ν : ℕ) : ‖CFC.sqrt Q * CFC.sqrt A * (1 - (‖A‖⁻¹ : ℝ) • A) ^ ν‖ ≤
      √(C_A * richardsonEta (2 * ν)) := by
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    refine (norm_sqrt_mul_sqrt_mul_pow_sq_le hpd.posSemidef hQ ν).trans ?_
    have := (richardsonEta_pos (2 * ν)).le
    nlinarith
  have hC : 0 ≤ C_A := (mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans hA
  refine ⟨(hM ν₁ ν₂).trans ((norm_mul_le _ _).trans ?_),
    (hM ν₁ 0).trans ((norm_mul_le _ _).trans ?_)⟩
  · rw [l2_opNorm_conjTranspose]
    refine (mul_le_mul (hX' ν₂) (hX' ν₁) (norm_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_
    rw [← Real.sqrt_mul (mul_nonneg hC (richardsonEta_pos _).le),
      show C_A * richardsonEta (2 * ν₂) * (C_A * richardsonEta (2 * ν₁)) =
        C_A ^ 2 * (richardsonEta (2 * ν₁) * richardsonEta (2 * ν₂)) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hC]
  · rw [l2_opNorm_conjTranspose, pow_zero, Matrix.mul_one]
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (hX' ν₁)
    exact norm_sqrt_inv_sub_coarse_mul_sqrt_le_one H hG

end TauCeti.LevelHierarchy
