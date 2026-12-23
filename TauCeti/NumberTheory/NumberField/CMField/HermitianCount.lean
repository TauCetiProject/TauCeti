/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import TauCeti.NumberTheory.NumberField.CMField.Basic
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Basic
import TauCeti.Algebra.Star.SelfAdjoint
import TauCeti.NumberTheory.NumberField.Global.Adeles.DyadicCount

/-!
# Counting hermitian matrices in dyadic dilates of a compact set of adelic matrices

Let `E` be a CM field with `f` infinite places, so that `[E : ℚ] = 2 f`, and let `2_∞` be the idele
equal to `2` at the infinite places and to `1` at the finite places
(`TauCeti.GlobalNumberFields.twoInf`). For a compact set `B` of adelic `ι × ι` matrices there is a
constant `C` such that for all exponents `e i j ∈ ℤ` at most `C * 2 ^ (f * ∑ i, ∑ j, max (e i j) 0)`
hermitian matrices `T` over `E` have `(2_∞ ^ (-e i j) * T i j)_{i j} ∈ B`. For all matrices the
bound is `C * 4 ^ (f * ∑ i, ∑ j, max (e i j) 0)`
(`TauCeti.GlobalNumberFields.exists_encard_setOf_twoInf_zpow_mul_mem_le_four_pow`); the hermitian
ones are a form over the maximal real subfield, and their count is its square root.

The Gram matrices of the rational bases of a hermitian space that reduction theory attaches to a
point of its adelic unitary group are counted in this way.

## Main results

* `TauCeti.NumberField.IsCMField.exists_encard_setOf_isHermitian_twoInf_zpow_mul_mem_le`: the count.

## References

* Adapted from `New.Core.encard_hermitian_le` in
  `src/Lib/Adelic/Reduction/FiniteVolume.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0;
  descended from https://github.com/lsernau/grh-lean), stated there for the exponents
  `e i j = x i + x j`.
-/

public section

open Matrix NumberField TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing

namespace TauCeti.NumberField.IsCMField

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*}

/-- **Hermitian matrices in dyadic dilates of a compact set of adelic matrices.** Let `E` be a CM
field with `f` infinite places and `B` a compact set of adelic `ι × ι` matrices. There is a
constant `C` such that for all `e i j ∈ ℤ` the number of hermitian matrices `T` over `E` with
`(2_∞ ^ (-e i j) * T i j)_{i j} ∈ B` is at most `C * 2 ^ (f * ∑ i, ∑ j, max (e i j) 0)`. -/
theorem exists_encard_setOf_isHermitian_twoInf_zpow_mul_mem_le [Fintype ι]
    {B : Set (Matrix ι ι 𝔸[E])} (hB : IsCompact B) :
    ∃ C : ℕ, ∀ e : ι → ι → ℤ,
      {T : Matrix ι ι E | T.IsHermitian ∧ (Matrix.of fun i j ↦
        ((twoInf E ^ (-e i j) : 𝔸[E]ˣ) : 𝔸[E]) * algebraMap E 𝔸[E] (T i j)) ∈ B}.encard ≤
        (C * 2 ^ (Fintype.card (InfinitePlace E) * ∑ i, ∑ j, (e i j).toNat) : ℕ) := by
  obtain ⟨θ, hθ⟩ := IsCMField.exists_star_ne_self E
  -- pairs `(S, T)` of such matrices inject into the matrices `S + t T` that scale into `B + t B`,
  -- for the skew-adjoint unit `t = θ - star θ`
  let t : Eˣ := Units.mk0 (θ - star θ) (sub_ne_zero.2 hθ.symm)
  have ht : (t : E) ∈ skewAdjoint E := by simp [t, skewAdjoint.mem_iff]
  have hB' : IsCompact ((fun (q : Matrix ι ι 𝔸[E] × Matrix ι ι 𝔸[E]) (p : ι × ι) ↦
      q.1 p.1 p.2 + algebraMap E 𝔸[E] t * q.2 p.1 p.2) '' (B ×ˢ B)) :=
    (hB.prod hB).image (by fun_prop)
  obtain ⟨C, hC⟩ := exists_encard_setOf_twoInf_zpow_mul_mem_le_four_pow hB'
  refine ⟨C, fun e ↦ ?_⟩
  set H : Set (Matrix ι ι E) := {T | T.IsHermitian ∧ (Matrix.of fun i j ↦
    ((twoInf E ^ (-e i j) : 𝔸[E]ˣ) : 𝔸[E]) * algebraMap E 𝔸[E] (T i j)) ∈ B}
  set n := Fintype.card (InfinitePlace E) * ∑ i, ∑ j, (e i j).toNat
  have hsq : H.encard * H.encard ≤ ((C * 2 ^ n) * (C * 2 ^ n) : ℕ) := by
    rw [← Set.encard_prod]
    refine ((Set.encard_le_encard_of_injOn
      (f := fun (q : Matrix ι ι E × Matrix ι ι E) (p : ι × ι) ↦ q.1 p.1 p.2 + t * q.2 p.1 p.2)
      ?_ ?_).trans (hC fun p ↦ e p.1 p.2)).trans ?_
    · rintro ⟨S, T⟩ ⟨⟨-, hS⟩, -, hT⟩
      refine ⟨(_, _), ⟨hS, hT⟩, funext fun p ↦ ?_⟩
      simp only [Matrix.of_apply, map_add, map_mul]
      ring
    · rintro ⟨S, T⟩ ⟨hS, hT⟩ ⟨S', T'⟩ ⟨hS', hT'⟩ h
      have h' : S + (t : E) • T = S' + (t : E) • T' := Matrix.ext fun i j ↦ congrFun h (i, j)
      let _ : Invertible (2 : E) := invertibleOfNonzero two_ne_zero
      obtain ⟨h₁, h₂⟩ := (hS.1.sub hS'.1).isSelfAdjoint.eq_zero_of_add_smul_eq_zero E
        (hT.1.sub hT'.1).isSelfAdjoint ht (by
          rw [smul_sub, sub_add_sub_comm, h', sub_self])
      exact Prod.ext (sub_eq_zero.1 h₁) (sub_eq_zero.1 h₂)
    · rw [Fintype.sum_prod_type, Nat.cast_le]
      calc C * 4 ^ n = C * (2 ^ n * 2 ^ n) := by rw [← mul_pow]; norm_num
        _ ≤ C * C * (2 ^ n * 2 ^ n) := by gcongr; exact Nat.le_mul_self C
        _ = _ := by ring
  -- take square roots
  have htop : H.encard ≠ ⊤ := fun h ↦ by
    rw [h] at hsq
    exact ENat.natCast_ne_top _ (top_le_iff.1 ((by simp : (⊤ : ℕ∞) = ⊤ * ⊤).le.trans hsq))
  obtain ⟨h, hh⟩ := ENat.ne_top_iff_exists.1 htop
  rw [← hh] at hsq ⊢
  norm_cast at hsq ⊢
  exact Nat.mul_self_le_mul_self_iff.1 hsq

end TauCeti.NumberField.IsCMField
