/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExponentialPolynomial.RealPath
import Mathlib.LinearAlgebra.Basis.VectorSpace
import TauCeti.LinearAlgebra.LinearIndependent.MonoidHom

/-!
# The positive split factor

The positive path has a finite expansion in real exponentials. The
multiplication law makes every coefficient matrix take values in a
common eigenspace of the whole path. These eigenspaces span because
the path starts at the identity.
-/

public section

open Matrix Module Set

namespace TauCeti.ExponentialPolynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem Regular.dilation_expansion {f : Point → ℂ} (hf : Regular f) :
    ∃ (s : Finset ℝ) (a : ℝ → ℝ), (∀ r ∈ s, 0 < r) ∧
      ∀ u : Finset ℝ, s ⊆ u → ∀ t : ℝ, (f (dilation t)).re = ∑ r ∈ u, r ^ t * a r := by
  classical
  induction hf with
  | atom z p =>
    let b := ‖(z : ℂ)‖
    refine ⟨{b}, fun r ↦ if r = b then (p.eval 0).re else 0, ?_, fun u hu t ↦ ?_⟩
    · simp [b]
    · rw [Finset.sum_eq_single_of_mem b (Finset.singleton_subset_iff.mp hu)]
      · simp [b]
      · intro r _ hr
        simp [hr]
  | add _ _ ih jh =>
    obtain ⟨s, a, hs, ha⟩ := ih
    obtain ⟨s', b, hs', hb⟩ := jh
    refine ⟨s ∪ s', fun r ↦ a r + b r, fun r hr ↦ ?_, fun u hu t ↦ ?_⟩
    · exact (Finset.mem_union.mp hr).elim (hs r) (hs' r)
    · simp only [Complex.add_re, ha u (Finset.union_subset_iff.mp hu).1,
        hb u (Finset.union_subset_iff.mp hu).2, mul_add, Finset.sum_add_distrib]

variable {F : Point →* Matrix ι ι ℂ} {h : ℝ → GeneralLinearGroup ι ℝ}

private theorem exists_dilation_expansion (hf : IsRegularMatrixFamily F)
    (he : ∀ t, Complex.ofRealHom.mapMatrix (h t).val = F (dilation t)) :
    ∃ (s : Finset ℝ) (A : ℝ → Matrix ι ι ℝ), (∀ r ∈ s, 0 < r) ∧
      ∀ t : ℝ, (h t).val = ∑ r ∈ s, (r ^ t) • A r := by
  classical
  choose s a hs ha using fun ij : ι × ι ↦
    ((isRegularMatrixFamily_iff.mp hf) ij.1 ij.2).dilation_expansion
  let u := Finset.univ.biUnion s
  refine ⟨u, fun r ↦ Matrix.of fun i j ↦ a (i, j) r, ?_, fun t ↦ ?_⟩
  · intro r hr
    obtain ⟨ij, _, hir⟩ := Finset.mem_biUnion.mp hr
    exact hs _ _ hir
  · ext i j
    have ht := ha (i, j) u (Finset.subset_biUnion_of_mem _ (Finset.mem_univ _)) t
    simpa only [← he t, RingHom.mapMatrix_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe,
      Complex.ofReal_re, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.of_apply] using ht

private theorem coefficient_mul {s : Finset ℝ} {A : ℝ → Matrix ι ι ℝ}
    (hs : ∀ r ∈ s, 0 < r) (ha : ∀ t : ℝ, (h t).val = ∑ r ∈ s, (r ^ t) • A r)
    (hm : ∀ t u, h (t + u) = h t * h u) (r : ℝ) (hr : r ∈ s) (t : ℝ) :
    (h t).val * A r = (r ^ t) • A r := by
  ext i j
  apply sub_eq_zero.mp
  refine linearIndependent_iff'.mp (TauCeti.linearIndependent_geometric
    (a := @id ℝ) Function.injective_id) s
    (fun b ↦ ((h t).val * A b) i j - ((b ^ t) • A b) i j) ?_ r hr
  funext n
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, id_eq,
    mul_comm (_ - _) (_ ^ n)]
  simp only [mul_sub, Finset.sum_sub_distrib, sub_eq_zero]
  calc
    _ = ((h t).val * (h (n : ℝ)).val) i j := by
      rw [ha (n : ℝ), Matrix.mul_sum, Matrix.sum_apply]
      simp only [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, Real.rpow_natCast]
    _ = (h (t + n)).val i j := by rw [hm, Units.val_mul]
    _ = _ := by
      rw [ha, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
        Real.rpow_add (hs x hx), Real.rpow_natCast, mul_comm (x ^ t), mul_assoc]

/-- All matrices on the positive path share a real eigenbasis. The
eigenvalues on that basis are the real powers of fixed positive numbers. -/
theorem exists_basis_of_dilation (hf : IsRegularMatrixFamily F)
    (he : ∀ t, Complex.ofRealHom.mapMatrix (h t).val = F (dilation t))
    (h0 : h 0 = 1) (hm : ∀ t u, h (t + u) = h t * h u) :
    ∃ (b : Basis ι ℝ (ι → ℝ)) (d : ι → ℝ), (∀ i, 0 < d i) ∧
      ∀ t i, (h t).val *ᵥ b i = (d i ^ t) • b i := by
  classical
  obtain ⟨s, A, hs, ha⟩ := exists_dilation_expansion hf he
  let S := {v : ι → ℝ | ∃ r : ℝ, 0 < r ∧ ∀ t, (h t).val *ᵥ v = (r ^ t) • v}
  have hsum : ∑ r ∈ s, A r = 1 := by simpa [h0] using (ha 0).symm
  have hspan : ⊤ ≤ Submodule.span ℝ S := by
    intro v _
    have hv : v = ∑ r ∈ s, A r *ᵥ v := by rw [← Matrix.sum_mulVec, hsum, Matrix.one_mulVec]
    rw [hv]
    refine Submodule.sum_mem _ fun r hr ↦ Submodule.subset_span ?_
    refine ⟨r, hs r hr, fun t ↦ ?_⟩
    rw [Matrix.mulVec_mulVec, coefficient_mul hs ha hm r hr, Matrix.smul_mulVec]
  have hi : LinearIndepOn ℝ id (∅ : Set (ι → ℝ)) := linearIndepOn_empty ℝ _
  let b := Basis.extendLe hi (empty_subset S) hspan
  let b' := b.reindex (b.indexEquiv (Pi.basisFun ℝ ι))
  have hb : range b' ⊆ S := by
    rw [show b' = b.reindex _ from rfl, Basis.range_reindex]
    exact Basis.extendLe_subset hi (empty_subset S) hspan
  choose d hd he' using fun i ↦ (show b' i ∈ S from hb (mem_range_self i))
  exact ⟨b', d, hd, fun t i ↦ he' i t⟩

end TauCeti.ExponentialPolynomial
