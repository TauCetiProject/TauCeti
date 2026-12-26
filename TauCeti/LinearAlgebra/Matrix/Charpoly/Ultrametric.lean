/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import TauCeti.Analysis.Normed.Field.UnitsBall
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import TauCeti.Algebra.Polynomial.Eval.Nonarchimedean

/-!
# Eigenvalues of integral matrices over an ultrametric normed field

Let `K` be an ultrametric normed field and `A` a square matrix whose entries lie in the closed
unit ball of `K`. The characteristic polynomial of `A` is monic with coefficients in the closed
unit ball, so its roots, the eigenvalues of `A` in `K`, lie in the closed unit ball as well. For a
scalar `c`, the eigenvalues of `1 + c • A` are `1 + c μ` for the eigenvalues `μ` of `A`, so they lie
within distance `‖c‖` of one.

This is the eigenvalue bound for congruence matrices: over `ℚ_[p]` or an algebraic closure of it,
every eigenvalue `ν` of a matrix in `1 + p ^ a M_n(ℤ_p)` satisfies `|ν - 1| ≤ p ^ (-a)`. When
`‖c‖ ^ (p - 1) < ‖p‖ < 1`, as for `c = p ^ a` with `p ≥ 3, a ≥ 1` or `p = 2, a ≥ 2` over `ℚ_[p]`,
all eigenvalues of `1 + c • A` lie in the torsion-free group `TauCeti.unitsBallSubgroup` of units
near one, and so they generate a torsion-free group. This is the step of Borel's congruence
argument that makes congruence subgroups at one prime neat (see Milne, *Introduction to Shimura
varieties*, §3, Proposition 3.5).

## Main results

* `Matrix.norm_le_one_of_mem_spectrum`: eigenvalues of a matrix with entries in the closed unit
  ball lie in the closed unit ball.
* `Matrix.norm_sub_one_le_of_mem_spectrum_one_add_smul`: every eigenvalue `ν` of `1 + c • A`
  satisfies `‖ν - 1‖ ≤ ‖c‖`.
* `Matrix.isMulTorsionFree_closure_spectrum_one_add_smul`: if `‖c‖ ^ (p - 1) < ‖p‖ < 1` for a
  prime `p`, the eigenvalues of `1 + c • A` generate a torsion-free subgroup of `Kˣ`.
* `Matrix.isMulTorsionFree_closure_aroots_charpoly_one_add_smul`: over a complete `K`, the same
  holds for the eigenvalues of `1 + c • A` in any algebraic extension of `K`.
-/

public section

namespace Matrix

variable {n K : Type*} [Fintype n] [DecidableEq n] [NormedField K] [IsUltrametricDist K]
  {A : Matrix n n K}

/-- The eigenvalues of a matrix with entries in the closed unit ball of an ultrametric normed field
lie in the closed unit ball. -/
theorem norm_le_one_of_mem_spectrum (hA : ∀ i j, ‖A i j‖ ≤ 1) {μ : K} (hμ : μ ∈ spectrum K A) :
    ‖μ‖ ≤ 1 := by
  -- `μ` is a root of the characteristic polynomial of `A` viewed over the closed unit ball, which
  -- is monic, so `μ` is integral over the closed unit ball.
  let B : Matrix n n (Subring.unitClosedBall K) :=
    of fun i j ↦ ⟨A i j, Subring.mem_unitClosedBall.2 (hA i j)⟩
  have hB : B.map (Subring.unitClosedBall K).subtype = A := by
    ext i j
    simp [B]
  have hint : IsIntegral (Subring.unitClosedBall K) μ := by
    refine ⟨B.charpoly, B.charpoly_monic, ?_⟩
    rw [← Polynomial.eval_map, Algebra.algebraMap_ofSubring, ← charpoly_map, hB]
    exact mem_spectrum_iff_isRoot_charpoly.1 hμ
  exact IsUltrametricDist.isNonarchimedean_norm.apply_le_one_of_isIntegral_of_isPowMul_of_mul_le
    norm_nonneg norm_mul_le (fun x m _ ↦ norm_pow x m)
    (fun r ↦ Subring.mem_unitClosedBall.1 r.property) hint

/-- **Eigenvalues of congruence matrices.** If the entries of `A` lie in the closed unit ball of
an ultrametric normed field, every eigenvalue `ν` of `1 + c • A` satisfies `‖ν - 1‖ ≤ ‖c‖`. -/
theorem norm_sub_one_le_of_mem_spectrum_one_add_smul (hA : ∀ i j, ‖A i j‖ ≤ 1) {c ν : K}
    (hν : ν ∈ spectrum K (1 + c • A)) : ‖ν - 1‖ ≤ ‖c‖ := by
  have h : ν - 1 ∈ spectrum K (c • A) := by
    rwa [← spectrum.add_mem_add_iff (s := 1), sub_add_cancel, map_one]
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul, spectrum.mem_iff, sub_zero] at h
    rw [norm_zero, norm_le_zero_iff, sub_eq_zero]
    by_contra hne
    exact h ((sub_ne_zero.2 hne).isUnit.map _)
  · have hμ : c⁻¹ * (ν - 1) ∈ spectrum K A := by
      refine spectrum.smul_mem_smul_iff (r := Units.mk0 c hc).1 ?_
      simpa [Units.smul_def, mul_inv_cancel_left₀ hc] using h
    calc ‖ν - 1‖ = ‖c‖ * ‖c⁻¹ * (ν - 1)‖ := by rw [← norm_mul, mul_inv_cancel_left₀ hc]
      _ ≤ ‖c‖ := mul_le_of_le_one_right (norm_nonneg _) (norm_le_one_of_mem_spectrum hA hμ)

/-- **Congruence matrices have torsion-free eigenvalue groups.** Let `p` be a prime of norm less
than one in an ultrametric normed field `K`, let `A` have entries in the closed unit ball, and let
`‖c‖ ^ (p - 1) < ‖p‖`. Then the units of `K` that are eigenvalues of `1 + c • A` generate a
torsion-free subgroup of `Kˣ`. Over `ℚ_[p]` and its extensions this applies to `c = p ^ a` with
`a ≥ 1` for odd `p` and with `a ≥ 2` for `p = 2`. -/
theorem isMulTorsionFree_closure_spectrum_one_add_smul {p : ℕ} (hp : p.Prime)
    (hpK : ‖(p : K)‖ < 1) (hA : ∀ i j, ‖A i j‖ ≤ 1) {c : K} (hc : ‖c‖ ^ (p - 1) < ‖(p : K)‖) :
    IsMulTorsionFree (Subgroup.closure {u : Kˣ | (u : K) ∈ spectrum K (1 + c • A)}) :=
  TauCeti.isMulTorsionFree_closure_of_norm_sub_one_pow_lt hp hpK fun _ hu ↦
    (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_one_le_of_mem_spectrum_one_add_smul hA hu)
      _).trans_lt hc

/-- **Eigenvalues of congruence matrices in an algebraic extension.** Let `F` be a complete
ultrametric nontrivially normed field, let `p` be a prime of norm less than one in `F`, let `A` have
entries in the closed unit ball of `F`, and let `‖c‖ ^ (p - 1) < ‖p‖`. Then the eigenvalues of
`1 + c • A` in an algebraic extension `Ω` of `F`, such as an algebraic closure, generate a
torsion-free subgroup of `Ωˣ`. -/
theorem isMulTorsionFree_closure_aroots_charpoly_one_add_smul {F Ω : Type*}
    [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F] [Field Ω] [Algebra F Ω]
    [Algebra.IsAlgebraic F Ω] {A : Matrix n n F} {p : ℕ} (hp : p.Prime) (hpF : ‖(p : F)‖ < 1)
    (hA : ∀ i j, ‖A i j‖ ≤ 1) {c : F} (hc : ‖c‖ ^ (p - 1) < ‖(p : F)‖) :
    IsMulTorsionFree
      (Subgroup.closure {u : Ωˣ | (u : Ω) ∈ (1 + c • A).charpoly.aroots Ω}) := by
  -- Extend the norm of `F` to `Ω`; the matrix over `Ω` is again a congruence matrix.
  let _ : NormedField Ω := spectralNorm.normedField F Ω
  let _ : NormedAlgebra F Ω := spectralNorm.normedAlgebra F Ω
  have : IsUltrametricDist Ω :=
    IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm isNonarchimedean_spectralNorm
  have hnorm (x : F) : ‖algebraMap F Ω x‖ = ‖x‖ := norm_algebraMap' Ω x
  have hmap : (1 + c • A).map (algebraMap F Ω) =
      1 + algebraMap F Ω c • A.map (algebraMap F Ω) := by
    ext i j
    rcases eq_or_ne i j with rfl | hij <;> simp [-algebraMap_smul, *]
  have key := isMulTorsionFree_closure_spectrum_one_add_smul (A := A.map (algebraMap F Ω)) hp
    (by rwa [← map_natCast (algebraMap F Ω), hnorm]) (fun i j ↦ by simpa [hnorm] using hA i j)
    (c := algebraMap F Ω c) (by rwa [← map_natCast (algebraMap F Ω), hnorm, hnorm])
  have hset : {u : Ωˣ | (u : Ω) ∈ (1 + c • A).charpoly.aroots Ω} =
      {u : Ωˣ | (u : Ω) ∈ spectrum Ω (1 + algebraMap F Ω c • A.map (algebraMap F Ω))} := by
    ext u
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, mem_spectrum_iff_isRoot_charpoly, ← hmap,
      charpoly_map, Polynomial.aroots, Polynomial.mem_roots
        ((charpoly_monic _).map (algebraMap F Ω)).ne_zero]
  rwa [hset]

end Matrix
