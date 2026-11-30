/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Data.Rat.ZMultiples
import TauCeti.Data.Set.Card
import TauCeti.NumberTheory.GeometryOfNumbers.ResidueClassCount
import TauCeti.RingTheory.Finite.FiberPoints
import TauCeti.RingTheory.NoetherNormalization

/-!
# Lattice points on affine varieties in dilated regions

For a closed subvariety of affine space over `ℚ` of dimension at most `d`, the
integer points in a dilate `r • B` of a bounded region number at most `C * r ^ d`.
This bounds the integer points already in the zero locus when counting points
whose reductions lie in it at large primes.

Linear Noether normalization gives a projection with uniformly bounded fibers.
Clearing one fixed denominator puts its image on an integer lattice of dimension
at most `d`. The bound applies to arbitrary coordinate ideals, including nonreduced
and empty zero loci.

## References

* M. Bhargava, *The geometric sieve and the density of squarefree values of invariant
  polynomials*, arXiv:1402.0031, Lemma 3.1.
-/

public section

open scoped Pointwise
open MvPolynomial Matrix

namespace TauCeti.GeometricSieve

variable {ι : Type*}

section

variable [Fintype ι]

/-- An integral rescaling of a linear normalization has uniformly bounded fibers
on the integer points of the zero locus. -/
private theorem exists_ncard_zeroLocus_mulVec_eq_le
    (I : Ideal (MvPolynomial ι ℚ)) {e : ℕ} (C : Matrix (Fin e) ι ℚ)
    (hC : (aeval (R := ℚ) (fun i ↦ ∑ j, C i j •
      Ideal.Quotient.mk I (X j))).Finite) :
    ∃ (M : Matrix (Fin e) ι ℤ) (N : ℕ), ∀ b : Fin e → ℤ,
      let S := {a : ι → ℤ | (fun j ↦ (a j : ℚ)) ∈ zeroLocus ℚ I ∧ M *ᵥ a = b}
      S.Finite ∧ S.ncard ≤ N := by
  classical
  let f := aeval (R := ℚ) (fun i ↦ ∑ j, C i j • Ideal.Quotient.mk I (X j))
  obtain ⟨N, hN⟩ := hC.exists_finrank_quotient_map_ker_le
  obtain ⟨D, -, hden⟩ := Rat.exists_forall_mem_zmultiples_inv_natCast
    (fun ij : Fin e × ι ↦ C ij.1 ij.2)
  choose m hm using fun i j ↦ AddSubgroup.mem_zmultiples_iff.mp (hden (i, j))
  let M : Matrix (Fin e) ι ℤ := m
  have hM (i) (j) : C i j = (M i j : ℚ) / D := by
    simpa [M, zsmul_eq_mul, div_eq_mul_inv, mul_comm] using (hm i j).symm
  refine ⟨M, N, fun b ↦ ?_⟩
  let y := aeval (R := ℚ) (fun i ↦ (b i : ℚ) / D)
  let S := {a : ι → ℤ | (fun j ↦ (a j : ℚ)) ∈ zeroLocus ℚ I ∧ M *ᵥ a = b}
  let lift := fun a : S ↦
    Ideal.Quotient.liftₐ I (aeval (fun j ↦ (a.val j : ℚ)))
      (mem_zeroLocus_iff.mp a.property.1)
  have hliftX (a : S) (j : ι) : lift a (Ideal.Quotient.mk I (X j)) = (a.val j : ℚ) := by
    have h := Ideal.Quotient.liftₐ_comp I (aeval (fun j ↦ (a.val j : ℚ)))
      (mem_zeroLocus_iff.mp a.property.1)
    simpa only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, aeval_X] using
      DFunLike.congr_fun h (X j)
  have hlift (a) : (lift a).comp f = (Algebra.ofId ℚ ℚ).comp y := by
    apply MvPolynomial.algHom_ext
    intro i
    have h : ∑ j, M i j * a.val j = b i := congrFun a.property.2 i
    have hcast : ∑ j, (M i j : ℚ) * (a.val j : ℚ) = (b i : ℚ) := by exact_mod_cast h
    simp only [f, y, AlgHom.comp_apply, aeval_X, map_sum, map_smul, hliftX,
      Algebra.ofId_apply, Algebra.algebraMap_self_apply, smul_eq_mul, hM,
      div_mul_eq_mul_div, ← Finset.sum_div, hcast]
  have hinj : Function.Injective lift := by
    intro a a' h
    apply Subtype.ext
    funext j
    have hj := DFunLike.congr_fun h (Ideal.Quotient.mk I (X j))
    rw [hliftX, hliftX] at hj
    exact_mod_cast hj
  have hfinite := hC.finite_setOf_comp_eq (Ω := ℚ) y
  have := hfinite.to_subtype
  let g : S → {z : (MvPolynomial ι ℚ ⧸ I) →ₐ[ℚ] ℚ |
      z.comp f = (Algebra.ofId ℚ ℚ).comp y} := fun a ↦ ⟨lift a, hlift a⟩
  have hg : Function.Injective g := fun _ _ h ↦ hinj (congrArg Subtype.val h)
  exact ⟨Set.finite_coe_iff.mp (Finite.of_injective g hg),
    (Nat.card_le_card_of_injective g hg).trans
      ((hC.ncard_setOf_comp_eq_le (Ω := ℚ) y).trans (hN y))⟩

end

/-- If the coordinate ring of an affine zero locus over `ℚ` has Krull dimension
at most `d`, the integer points of the locus in the dilate `r • B` of a bounded
region satisfy a uniform bound `C * r ^ d` for `r ≥ 1`. -/
theorem exists_ncard_intCast_mem_smul_zeroLocus_le [Finite ι]
    (I : Ideal (MvPolynomial ι ℚ)) {B : Set (ι → ℝ)} (hB : Bornology.IsBounded B)
    {d : ℕ} (hd : ringKrullDim (MvPolynomial ι ℚ ⧸ I) ≤ d) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ r : ℝ, 1 ≤ r →
      ({a : ι → ℤ | (fun j ↦ (a j : ℝ)) ∈ r • B ∧
        (fun j ↦ (a j : ℚ)) ∈ zeroLocus ℚ I}.ncard : ℝ) ≤ K * r ^ d := by
  classical
  by_cases hI : I = ⊤
  · subst I
    exact ⟨0, le_rfl, by simp⟩
  let := Fintype.ofFinite ι
  have : Nontrivial (MvPolynomial ι ℚ ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  let x : ι → MvPolynomial ι ℚ ⧸ I := fun j ↦ Ideal.Quotient.mk I (X j)
  have hx : (aeval (R := ℚ) x).Finite := by
    have heq : aeval (R := ℚ) x = Ideal.Quotient.mkₐ ℚ I :=
      MvPolynomial.algHom_ext fun _ ↦ by simp [x]
    rw [heq]
    exact AlgHom.Finite.of_surjective _ (Ideal.Quotient.mkₐ_surjective ℚ I)
  obtain ⟨e, -, C, -, hC, hdim⟩ := exists_linear_normalization_of_finite x hx
  obtain ⟨M, N, hN⟩ := exists_ncard_zeroLocus_mulVec_eq_le I C hC
  let L : (ι → ℝ) →ₗ[ℝ] (Fin e → ℝ) := (M.map (Int.castRingHom ℝ)).mulVecLin
  let B' := L '' B
  have hB' : Bornology.IsBounded B' := hB.image L.toContinuousLinearMap
  -- Modulus one gives the unrestricted integer-point bound on the projected region.
  obtain ⟨K, hK, hcount⟩ := hB'.exists_ncard_reduction_mem_le
  have hed : e ≤ d := by exact_mod_cast (hdim ▸ hd)
  refine ⟨K * N, by positivity, fun r hr ↦ ?_⟩
  let S := {b : Fin e → ℤ | (fun i ↦ (b i : ℝ)) ∈ r • B'}
  have hS : S.Finite := (hB'.smul₀ r).finite_setOf_intCast_mem
  have hs : (S.ncard : ℝ) ≤ K * r ^ e := by
    simpa [S, Set.ncard_univ, Nat.card_fun, Nat.card_zmod] using
      hcount r 1 Set.univ Nat.one_pos (by simpa using hr)
  let T := {a : ι → ℤ | (fun j ↦ (a j : ℝ)) ∈ r • B ∧
    (fun j ↦ (a j : ℚ)) ∈ zeroLocus ℚ I}
  let F := fun b : Fin e → ℤ ↦
    {a : ι → ℤ | (fun j ↦ (a j : ℚ)) ∈ zeroLocus ℚ I ∧ M *ᵥ a = b}
  have hsub : T ⊆ ⋃ b ∈ hS.toFinset, F b := by
    rintro a ⟨haB, haI⟩
    obtain ⟨x, hx, hxa⟩ := Set.mem_smul_set.mp haB
    have hL : (fun i ↦ ((M *ᵥ a) i : ℝ)) = L (fun j ↦ (a j : ℝ)) := by
      funext i
      exact (Int.castRingHom ℝ).map_mulVec M a i
    refine Set.mem_iUnion₂.mpr ⟨M *ᵥ a, hS.mem_toFinset.mpr ?_, ⟨haI, rfl⟩⟩
    rw [Set.mem_ofPred_eq, hL, ← hxa, map_smul]
    exact Set.smul_mem_smul_set (Set.mem_image_of_mem L hx)
  have hcard := (Set.finite_and_ncard_le_sum_of_subset_biUnion hsub
    (fun b _ ↦ hN b)).2
  rw [Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card S hS] at hcard
  calc (T.ncard : ℝ) ≤ (S.ncard : ℝ) * N := by exact_mod_cast hcard
    _ ≤ (K * r ^ e) * N := mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg N)
    _ = K * N * r ^ e := by ring
    _ ≤ K * N * r ^ d :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr hed) (by positivity)

end TauCeti.GeometricSieve
