/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Finiteness.Nakayama.Endomorphism

/-!
# Endomorphisms surjective modulo `n` on abelian groups

Checks for `Module.End.disjoint_ker_torsionBy_of_codisjoint_range` over `ℤ`.

* On `ℤ/9`, multiplication by `2` is onto, so with `n = 9` no nonzero element is killed both by
  `2` and by `9`.
* On `ℤ/9` with `f = 0` and `n = 3`, the hypothesis `A = f(A) + 3A` fails, and so does the
  conclusion: the element `3` is killed by `f` and by `3`.
* On `ℚ/ℤ`, multiplication by `3` is onto, so `ℚ/ℤ = 3(ℚ/ℤ) + 3(ℚ/ℤ)`, but it kills the class of
  `1/3`, which is `3`-torsion. So finite generation cannot be dropped.
-/

public section

open scoped Pointwise

namespace TauCeti.EndomorphismTorsionChecks

/-- On `ℤ/9`, multiplication by `2` is onto, so its kernel meets the `9`-torsion in zero. -/
theorem disjoint_ker_two_smul_torsionBy_nine :
    Disjoint (LinearMap.ker ((2 : ℤ) • 1 : Module.End ℤ (ZMod 9)))
      (Submodule.torsionBy ℤ (ZMod 9) 9) := by
  -- `5` is the inverse of `2` modulo `9`, so `2 • (5 * x) = x`.
  have h25 : (2 : ZMod 9) * 5 = 1 := by decide
  refine Module.End.disjoint_ker_torsionBy_of_codisjoint_range _ (codisjoint_iff.2 ?_)
  refine eq_top_iff.2 fun x _ ↦ Submodule.mem_sup_left ⟨5 * x, ?_⟩
  simp [zsmul_eq_mul, ← mul_assoc, h25]

/-- On `ℤ/9` with `f = 0` and `n = 3`, the hypothesis `A = f(A) + 3A` fails, and so does the
conclusion: the element `3` is killed by `f` and by `3`. -/
theorem not_codisjoint_range_zero_and_not_disjoint_ker_zero :
    ¬ Codisjoint (LinearMap.range (0 : Module.End ℤ (ZMod 9))) ((3 : ℤ) • ⊤) ∧
      ¬ Disjoint (LinearMap.ker (0 : Module.End ℤ (ZMod 9)))
        (Submodule.torsionBy ℤ (ZMod 9) 3) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [codisjoint_iff, LinearMap.range_zero, bot_sup_eq, eq_top_iff] at h
    obtain ⟨y, -, hy⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 (h (Submodule.mem_top
      (x := (1 : ZMod 9))))
    rw [zsmul_eq_mul] at hy
    revert y
    decide
  · refine (by decide : (3 : ZMod 9) ≠ 0) (Submodule.disjoint_def.1 h 3 (by simp) ?_)
    rw [Submodule.mem_torsionBy_iff, zsmul_eq_mul]
    decide

/-- The class of `1 / 3` in `ℚ ⧸ ℤ` is not zero. -/
private theorem mk_one_div_three_ne_zero :
    (Submodule.Quotient.mk (1 / 3 : ℚ) : ℚ ⧸ LinearMap.range (Algebra.linearMap ℤ ℚ)) ≠ 0 := by
  rw [Ne, Submodule.Quotient.mk_eq_zero]
  rintro ⟨m, hm⟩
  have h : ((3 * m : ℤ) : ℚ) = 1 := by
    rw [Algebra.linearMap_apply, eq_intCast] at hm
    push_cast
    rw [hm]
    norm_num
  have : 3 * m = 1 := by exact_mod_cast h
  omega

/-- On `ℚ ⧸ ℤ`, multiplication by `3` is onto, so `ℚ/ℤ = 3(ℚ/ℤ) + 3(ℚ/ℤ)`, but its kernel meets the
`3`-torsion in the nonzero class of `1 / 3`. Finite generation cannot be dropped from
`Module.End.disjoint_ker_torsionBy_of_codisjoint_range`. -/
theorem codisjoint_range_three_smul_and_not_disjoint_ker_torsionBy :
    Codisjoint (LinearMap.range ((3 : ℤ) • 1 :
        Module.End ℤ (ℚ ⧸ LinearMap.range (Algebra.linearMap ℤ ℚ)))) ((3 : ℤ) • ⊤) ∧
      ¬ Disjoint (LinearMap.ker ((3 : ℤ) • 1 :
        Module.End ℤ (ℚ ⧸ LinearMap.range (Algebra.linearMap ℤ ℚ))))
        (Submodule.torsionBy ℤ (ℚ ⧸ LinearMap.range (Algebra.linearMap ℤ ℚ)) 3) := by
  refine ⟨codisjoint_iff.2 <| eq_top_iff.2 fun x _ ↦ Submodule.mem_sup_left ?_, fun h ↦ ?_⟩
  · induction x using Submodule.Quotient.induction_on with
    | H q =>
      refine ⟨Submodule.Quotient.mk (q / 3), ?_⟩
      rw [LinearMap.smul_apply, one_apply_eq_self, ← Submodule.Quotient.mk_smul, zsmul_eq_mul]
      congr 1
      push_cast
      ring
  · have h3 : (3 : ℤ) • (Submodule.Quotient.mk (1 / 3 : ℚ) :
        ℚ ⧸ LinearMap.range (Algebra.linearMap ℤ ℚ)) = 0 := by
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      exact ⟨1, by norm_num⟩
    refine mk_one_div_three_ne_zero <| Submodule.disjoint_def.1 h _ ?_
      ((Submodule.mem_torsionBy_iff _ _).2 h3)
    rw [LinearMap.mem_ker, LinearMap.smul_apply, one_apply_eq_self, h3]

end TauCeti.EndomorphismTorsionChecks
