/-
Copyright (c) 2026 Fedor K. Popov. All rights reserved.
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Vertex.Zhu.Products
import TauCeti.Algebra.Vertex.SkewSymmetry
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.RingTheory.Binomial.Convolution

/-!
# Shifted creation relations for the Dong–Jiang bimodules

The signed residue comparison used in the proof of Dong–Jiang Lemma 2.3 takes place
in the linear range of `L(-1) + L(0) + c • id`, with `c = s - t` for source level `s`
and target level `t`. Lower truncation gives the finite triangular sum to which signed
Vandermonde applies.

Adapted from the Popov–Rastelli Lean VOA development, with native integer-graded modes
and arbitrary signed poles. See Dong–Jiang, arXiv:math/0601626v2, Lemma 2.3.
-/

public section

open scoped VertexOperator
open Finset VertexOperator

namespace TauCeti.VertexOperatorAlgebraAxioms

section

variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]

private theorem signedZhuResidue_eq_sum {w p : ℤ} {Y : VertexOperator K V} {v : V} {M : ℕ}
    (hM : ∀ n : ℤ, (M : ℤ) - p ≤ n → (Y[[n]]) v = 0) :
    (∑ᶠ i : ℕ, Ring.choose w i • (Y[[(i : ℤ) - p]]) v) =
      ∑ i ∈ range M, Ring.choose w i • (Y[[(i : ℤ) - p]]) v :=
  TauCeti.finsum_eq_sum_range_of_forall_eq_zero fun i hi ↦ by
    rw [hM ((i : ℤ) - p) (by omega), smul_zero]

private theorem shiftedSkew_diagonal_term (p d e c b : ℤ) (m k : ℕ)
    (hk : k ∈ range (m + 1)) (Y : VertexOperator K V) (v : V) :
    Ring.choose (e + b) k •
    (((k : ℤ) - p + ↑(m - k) + 1).negOnePow •
      Ring.choose ((k : ℤ) - p + ↑(m - k) + 1 - d - e - c) (m - k) •
        (Y[[(k : ℤ) - p + ↑(m - k)]]) v) =
    (1 - p).negOnePow •
      (Ring.choose (e + b) k * ((m : ℤ).negOnePow *
        Ring.choose ((m : ℤ) - (d + c + p - b - 1) - (e + b)) (m - k) : ℤ)) •
      (Y[[(m : ℤ) - p]]) v := by
  rw [mem_range] at hk
  rw [show (k : ℤ) - p + ↑(m - k) = m - p by omega,
    show (m : ℤ) - p + 1 - d - e - c = (m : ℤ) - (d + c + p - b - 1) - (e + b) by ring,
    show (m : ℤ) - p + 1 = (m : ℤ) + (1 - p) by ring, Int.negOnePow_add]
  simp only [Units.smul_def, Units.val_mul, smul_smul]
  congr 1
  ring

end

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  (A : VertexOperatorAlgebraAxioms K V)

/-- Skew symmetry modulo the range of the shifted grading and translation relation. -/
theorem ncoeff_field_apply_sub_sum_mem_range_shifted (c : ℤ) {d e : ℤ} {u v : V}
    (hu : u ∈ A.grading d) (hv : v ∈ A.grading e) (n : ℤ) (M : ℕ)
    (hM : ∀ k : ℤ, n + M ≤ k → ((A.field u)[[k]]) v = 0) :
    ((A.field v)[[n]]) u - ∑ j ∈ range M, (n + j + 1).negOnePow •
      Ring.choose (n + j + 1 - d - e - c) j • ((A.field u)[[n + j]]) v ∈
      LinearMap.range (A.L (-1) + A.L 0 + (c : K) • LinearMap.id) := by
  let : Module ℚ V := Module.compHom V (algebraMap ℚ K)
  have : HasUniqueDiv V := HasUniqueDiv.of_module_rat V
  rw [A.ncoeff_field_apply_eq_sum_ncoeff_field_apply_vacuum v u n M hM, ← sum_sub_distrib]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  rw [← smul_sub, Units.smul_def]
  refine zsmul_mem ?_ _
  have hx := (A.hasWeight_field hu).map_mem (n + j) hv
  have h := A.ncoeff_field_apply_vacuum_sub_mem_range_shifted c hx j
  rwa [show -(e + d - (n + j) - 1 + c) = n + j + 1 - d - e - c by ring] at h

/-- Residue skew symmetry with an arbitrary signed pole as used in Dong–Jiang Lemma 2.3.
The two sums are the mode expansions of the residues, with binomial exponents e + b and
d + c + p − b − 2 and denominator z^p. For source level s and target level t take
c = s − t and b = s. -/
theorem signedZhuResidue_skew_mem_range_shifted (c b p : ℤ) {d e : ℤ} {u v : V}
    (hu : u ∈ A.grading d) (hv : v ∈ A.grading e) :
    (∑ᶠ i : ℕ, Ring.choose (e + b) i • ((A.field v)[[(i : ℤ) - p]]) u) -
      (1 - p).negOnePow •
        (∑ᶠ i : ℕ, Ring.choose (d + c + p - b - 2) i • ((A.field u)[[(i : ℤ) - p]]) v) ∈
      LinearMap.range (A.L (-1) + A.L 0 + (c : K) • LinearMap.id) := by
  let S := LinearMap.range (A.L (-1) + A.L 0 + (c : K) • LinearMap.id)
  obtain ⟨P, hP⟩ := (A.field u).exists_forall_ncoeff_apply_eq_zero v
  obtain ⟨Q, hQ⟩ := (A.field v).exists_forall_ncoeff_apply_eq_zero u
  let N := P + Q + p.toNat + 1
  have hPN : ∀ k : ℤ, (N : ℤ) - p ≤ k → ((A.field u)[[k]]) v = 0 := by
    intro k hk
    apply hP
    dsimp [N] at hk
    omega
  have hQN : ∀ k : ℤ, (N : ℤ) - p ≤ k → ((A.field v)[[k]]) u = 0 := by
    intro k hk
    apply hQ
    dsimp [N] at hk
    omega
  rw [signedZhuResidue_eq_sum hQN, signedZhuResidue_eq_sum hPN]
  have hskew := Submodule.sum_mem S (t := range N) fun i hi ↦
    S.smul_of_tower_mem (Ring.choose (e + b) i)
      (A.ncoeff_field_apply_sub_sum_mem_range_shifted c hu hv ((i : ℤ) - p) (N - i)
        fun k hk ↦ hPN k (by rw [mem_range] at hi; omega))
  simp only [smul_sub, sum_sub_distrib] at hskew
  convert hskew using 2
  rw [smul_sum]
  simp only [smul_sum]
  rw [← sum_range_diag_flip N fun i j ↦ Ring.choose (e + b) i •
    (((i : ℤ) - p + j + 1).negOnePow • Ring.choose ((i : ℤ) - p + j + 1 - d - e - c) j •
      ((A.field u)[[(i : ℤ) - p + j]]) v)]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [sum_congr rfl (fun k hk ↦ shiftedSkew_diagonal_term p d e c b m k hk (A.field u) v),
    ← smul_sum, ← sum_smul, Ring.sum_range_choose_mul_negOnePow_choose,
    show d + c + p - b - 1 - 1 = d + c + p - b - 2 by ring]

end TauCeti.VertexOperatorAlgebraAxioms
