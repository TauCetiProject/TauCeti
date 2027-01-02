/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Jordan.CharacteristicPolynomial.Basic
public import TauCeti.Algebra.Jordan.SpinFactor
import TauCeti.Algebra.Jordan.Primitive

/-!
# The characteristic polynomial of a spin factor

Let `b` be a symmetric bilinear form on a vector space `W ≠ 0` over a real closed field `K`, and
let the spin factor `K × W` of `b` be formally real. This file constructs Jordan frames of size two,
proves that the rank is two without assuming finite dimension, and in finite dimension computes the
eigenvalues, the spectral trace, the determinant and the characteristic polynomial.

## Main results

* `TauCeti.Jordan.SpinFactor.isJordanFrame_mk`, `TauCeti.Jordan.SpinFactor.exists_isJordanFrame_eq`:
  explicit two-element Jordan frames and frame decompositions.
* `TauCeti.Jordan.SpinFactor.jordanRank_eq_two`: the rank is two.
* `TauCeti.Jordan.SpinFactor.exists_eigenvalueMultiset_eq_pair`: the eigenvalues of `(t, u)` are
  `t + s` and `t - s`, where `s * s = b u u`.
* `TauCeti.Jordan.SpinFactor.spectralTrace_eq_two_mul_fst`: the spectral trace of `(t, u)` is
  `2 * t`.
* `TauCeti.Jordan.SpinFactor.jordanDet_eq_sq_sub`: the determinant of `(t, u)` is `t ^ 2 - b u u`.
* `TauCeti.Jordan.SpinFactor.jordanCharpoly_eq`: the characteristic polynomial of `(t, u)` is
  `X ^ 2 - 2 * t * X + (t ^ 2 - b u u)`.

## References

* J. Faraut and A. Korányi, *Analysis on Symmetric Cones*, Oxford University Press, 1994,
  Section II.2.
-/

public section

open Polynomial

namespace TauCeti.Jordan

attribute [local instance] IsScalarTower.of_commMagma

namespace SpinFactor

variable {K W : Type*} [Field K] [IsRealClosed K] [AddCommGroup W] [Module K W]
  {b : LinearMap.BilinForm K W} [Fact b.IsSymm] [IsFormallyReal (SpinFactor b)]

/-- In a formally real spin factor the form takes nonzero squares at nonzero vectors. -/
private theorem exists_mul_self_eq {u : W} (hu : u ≠ 0) : ∃ s : K, s ≠ 0 ∧ s * s = b u u := by
  have h0 : b u u ≠ 0 := fun h ↦ hu <| by
    have h' : mk b 0 u * mk b 0 u = 0 := by ext <;> simp [h]
    simpa only [snd_mk, snd_zero] using
      congrArg snd (IsFormallyReal.eq_zero_of_mul_self_eq_zero h')
  obtain ⟨s, hs⟩ | ⟨s, hs⟩ := IsRealClosed.isSquare_or_isSquare_neg (b u u)
  · exact ⟨s, fun h ↦ h0 (by rw [hs, h, zero_mul]), hs.symm⟩
  · refine absurd ‹IsFormallyReal (SpinFactor b)›
      (not_isFormallyReal_of_mul_self_add_eq_zero (s := s) (u := u) ?_ ?_)
    · rw [← hs, neg_add_cancel]
    · rw [← hs]
      exact neg_ne_zero.2 h0

omit [IsRealClosed K] [IsFormallyReal (SpinFactor b)] in
/-- The two idempotents `(1/2, ± v)` with `b v v = 1/4` form a Jordan frame. -/
theorem isJordanFrame_mk [NeZero (2 : K)] {v : W} (hv : b v v = 2⁻¹ * 2⁻¹) :
    IsJordanFrame ![mk b 2⁻¹ v, mk b 2⁻¹ (-v)] := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne _
  have hprim {w : W} (hw : b w w = 2⁻¹ * 2⁻¹) : IsPrimitiveIdempotent (mk b 2⁻¹ w) := by
    refine isPrimitiveIdempotent_of_peirceSpace_one_eq_span (R := K)
      (fun h ↦ inv_ne_zero h2 (by simpa only [fst_mk, fst_zero] using congrArg fst h))
      (le_antisymm (fun x hx ↦ ?_) ?_)
    · have h : (2⁻¹ : K) • x.snd + x.fst • w = (1 : K) • x.snd := by
        simpa only [snd_mul, fst_mk, snd_mk, snd_smul] using congrArg snd (mem_peirceSpace.1 hx)
      refine Submodule.mem_span_singleton.2 ⟨2 * x.fst, ?_⟩
      ext
      · simp only [fst_smul, fst_mk]
        field_simp
      · simp only [snd_smul, snd_mk]
        have h' := congrArg ((2 : K) • ·) h
        rw [smul_add, smul_inv_smul₀ h2, one_smul, two_smul K x.snd] at h'
        rw [mul_smul]
        exact add_left_cancel h'
    · rw [Submodule.span_singleton_le_iff_mem, mem_peirceSpace, one_smul]
      ext
      · simp only [fst_mul, fst_mk, snd_mk, hw]
        field_simp
        norm_num
      · simp only [snd_mul, fst_mk, snd_mk]
        rw [← add_smul, ← two_mul, mul_inv_cancel₀ h2, one_smul]
  refine ⟨⟨fun i ↦ ?_, fun i j h ↦ ?_, ?_⟩, fun i ↦ ?_⟩
  · fin_cases i
    exacts [(hprim hv).ne_zero, (hprim (by simpa using hv)).ne_zero]
  · fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | ext <;> simp [hv]
  · rw [Fin.sum_univ_two]
    ext
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, fst_add, fst_mk, fst_one]
      field_simp
      norm_num
    · simp
  · fin_cases i
    exacts [hprim hv, hprim (by simpa using hv)]

variable [Nontrivial W]

/-- An element of a formally real spin factor lies along a Jordan frame with two members. -/
theorem exists_isJordanFrame_eq (x : SpinFactor b) :
    ∃ (c : Fin 2 → SpinFactor b) (s : K), IsJordanFrame c ∧ s * s = b x.snd x.snd ∧
      x = ∑ i, ![x.fst + s, x.fst - s] i • c i := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  obtain ⟨v, s, hv, hx⟩ : ∃ (v : W) (s : K), b v v = 2⁻¹ * 2⁻¹ ∧ x.snd = (2 * s) • v := by
    have key {u : W} (hu : u ≠ 0) : ∃ (v : W) (s : K), b v v = 2⁻¹ * 2⁻¹ ∧ u = (2 * s) • v := by
      obtain ⟨s, hs, h⟩ := exists_mul_self_eq (b := b) hu
      refine ⟨(2 * s)⁻¹ • u, s, ?_, (smul_inv_smul₀ (mul_ne_zero h2 hs) u).symm⟩
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, ← h]
      field_simp
    by_cases hx : x.snd = 0
    · obtain ⟨u, hu⟩ := exists_ne (0 : W)
      obtain ⟨v, -, hv, -⟩ := key hu
      exact ⟨v, 0, hv, by rw [hx, mul_zero, zero_smul]⟩
    · exact key hx
  refine ⟨_, s, isJordanFrame_mk hv, ?_, ?_⟩
  · simp only [hx, map_smul, LinearMap.smul_apply, smul_eq_mul, hv]
    field_simp
  · rw [Fin.sum_univ_two]
    ext
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, fst_add, fst_smul, fst_mk]
      field_simp
      ring
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, snd_add, snd_smul, snd_mk, hx]
      module

variable (b) in
/-- A formally real spin factor `K × W` with `W ≠ 0` has rank two. -/
theorem jordanRank_eq_two : jordanRank (SpinFactor b) = 2 := by
  obtain ⟨d, -, hd, -⟩ := exists_isJordanFrame_eq (0 : SpinFactor b)
  have h1 : ¬IsPrimitiveIdempotent (1 : SpinFactor b) := fun h ↦ by
    rcases h.eq_zero_or_eq (hd.isIdempotentElem 0) (one_mul _) (mul_one _) with h0 | h1
    · exact hd.nonzero 0 h0
    · have := hd.sum_eq_one
      rw [Fin.sum_univ_two, h1, add_eq_left] at this
      exact hd.nonzero 1 this
  refine jordanRank_eq_of_forall_card_eq ⟨d, hd⟩ fun n c hc ↦ ?_
  have hfst (i : Fin n) : (c i).fst = 2⁻¹ := by
    have hsnd : (c i).snd ≠ 0 := fun hs ↦ by
      have hf : (c i).fst * ((c i).fst - 1) = 0 := by
        have := congrArg fst (hc.isIdempotentElem i).eq
        simp only [fst_mul, hs, map_zero, add_zero] at this
        linear_combination this
      rcases mul_eq_zero.mp hf with h0 | h0
      · exact hc.nonzero i (by ext <;> simp [h0, hs])
      · exact h1 ((by ext <;> simp [sub_eq_zero.mp h0, hs] : c i = 1) ▸ hc.isPrimitive i)
    have h2 : (2 * (c i).fst - 1) • (c i).snd = 0 := by
      have := congrArg snd (hc.isIdempotentElem i).eq
      simp only [snd_mul, sub_smul, mul_smul, two_smul, one_smul] at this ⊢
      exact sub_eq_zero.mpr this
    exact eq_inv_of_mul_eq_one_right (sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hsnd))
  have hsum : (n : K) * 2⁻¹ = 1 := by
    simpa [map_sum, Prod.fst_sum, hfst] using congrArg (fun x ↦ (toProd b x).1) hc.sum_eq_one
  exact Nat.cast_injective (R := K) <| by
    rw [Nat.cast_ofNat]
    exact (mul_inv_eq_one₀ (two_ne_zero (α := K))).mp hsum

variable [Module.Finite K W]

/-- The eigenvalues of `(t, u)` in a formally real spin factor are `t + s` and `t - s`, where
`s * s = b u u`. -/
theorem exists_eigenvalueMultiset_eq_pair (x : SpinFactor b) :
    ∃ s : K, s * s = b x.snd x.snd ∧ eigenvalueMultiset K x = {x.fst + s, x.fst - s} := by
  obtain ⟨c, s, hc, hs, hx⟩ := exists_isJordanFrame_eq x
  refine ⟨s, hs, ?_⟩
  conv_lhs => rw [hx, hc.eigenvalueMultiset_sum_smul]
  simp [← Multiset.cons_coe]

/-- The spectral trace of `(t, u)` in a formally real spin factor is `2 * t`. -/
theorem spectralTrace_eq_two_mul_fst (x : SpinFactor b) :
    spectralTrace K (SpinFactor b) x = 2 * x.fst := by
  obtain ⟨s, -, h⟩ := exists_eigenvalueMultiset_eq_pair x
  rw [← sum_eigenvalueMultiset, h, Multiset.sum_pair]
  ring

/-- The determinant of `(t, u)` in a formally real spin factor is `t ^ 2 - b u u`. -/
theorem jordanDet_eq_sq_sub (x : SpinFactor b) : jordanDet K x = x.fst ^ 2 - b x.snd x.snd := by
  obtain ⟨s, hs, h⟩ := exists_eigenvalueMultiset_eq_pair x
  rw [← prod_eigenvalueMultiset, h, Multiset.prod_pair, ← hs]
  ring

/-- The characteristic polynomial of `(t, u)` in a formally real spin factor is
`X ^ 2 - 2 * t * X + (t ^ 2 - b u u)`. -/
theorem jordanCharpoly_eq (x : SpinFactor b) : jordanCharpoly K x =
    X ^ 2 - C (2 * x.fst) * X + C (x.fst ^ 2 - b x.snd x.snd) := by
  obtain ⟨s, hs, h⟩ := exists_eigenvalueMultiset_eq_pair x
  rw [jordanCharpoly_def, h, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.prod_cons, Multiset.prod_singleton, ← hs]
  simp only [map_add, map_sub, map_mul, map_pow, C_ofNat]
  ring

end SpinFactor

end TauCeti.Jordan
