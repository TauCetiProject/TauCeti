/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.QuotSMulTop
import TauCeti.Algebra.Module.Torsion.Basic

/-!
# Modules killed by a power of an ideal

Let `I` be an ideal of a commutative ring `R`. A module `N` killed by `I ^ (k + 1)` is an extension
of `N ⧸ I N`, which is killed by `I`, by `I N`, which is killed by `I ^ k`. So a property of modules
which is stable under extensions and holds for the modules killed by `I` holds for all modules
killed by a power of `I`. We also record which powers of `(r, I)`, for `r ∈ R`, kill the
`r ^ k`-torsion and the reduction modulo `r` of a module killed by `I`.

## Main results

* `Module.IsTorsionBySet.induction_pow`: induction for modules killed by a power of `I`.
* `Module.IsTorsionBySet.torsionBy_pow`: if `I` kills `N`, then `(r, I) ^ (k + 1)` kills the
  `r ^ k`-torsion of `N`.
* `Module.IsTorsionBySet.torsionBy`: if `I` kills `N`, then `(r, I)` kills the `r`-torsion of `N`.
* `Module.IsTorsionBySet.quotSMulTop`: if `I` kills `N`, then `(r, I)` kills `N ⧸ r N`.
-/

public section

universe u v

namespace Module.IsTorsionBySet

variable {R : Type u} [CommRing R] {I : Ideal R}

/-- **Induction for modules killed by a power of an ideal.** A property of modules which holds for
the modules killed by `I`, and holds for a module `N` whenever it holds for a submodule `K` of `N`
and for `N ⧸ K`, holds for every module killed by a power of `I`. -/
theorem induction_pow {motive : ∀ (N : Type v) [AddCommGroup N] [Module R N], Prop}
    (base : ∀ (N : Type v) [AddCommGroup N] [Module R N], IsTorsionBySet R N I → motive N)
    (extension : ∀ (N : Type v) [AddCommGroup N] [Module R N] (K : Submodule R N),
      motive K → motive (N ⧸ K) → motive N)
    {k : ℕ} {N : Type v} [AddCommGroup N] [Module R N]
    (hN : IsTorsionBySet R N (I ^ k : Ideal R)) : motive N := by
  induction k generalizing N with
  | zero => exact base N (isTorsionBySet_of_subset (by simp) hN)
  | succ k ih =>
    exact extension N (I • ⊤) (ih (.ideal_smul_top (by rwa [← pow_succ])))
      (base _ (isTorsionBySet_quotient_ideal_smul N I))

variable {N : Type v} [AddCommGroup N] [Module R N]

/-- In a module killed by `I`, the elements killed by `r ^ k` are killed by `(r, I) ^ (k + 1)`. -/
theorem torsionBy_pow (hN : IsTorsionBySet R N I) (r : R) (k : ℕ) :
    IsTorsionBySet R (Submodule.torsionBy R N (r ^ k))
      ((Ideal.span {r} ⊔ I) ^ (k + 1) : Ideal R) := by
  rw [isTorsionBySet_iff_subset_annihilator, SetLike.coe_subset_coe] at hN ⊢
  refine Ideal.sup_pow_add_le_pow_sup_pow.trans (sup_le ?_ ?_)
  · rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem, mem_annihilator]
    exact Submodule.smul_torsionBy _
  · rw [pow_one]
    exact hN.trans (LinearMap.annihilator_le_of_injective _ (Submodule.injective_subtype _))

/-- If `N` is killed by `I`, then the `r`-torsion of `N` is killed by `(r, I)`. -/
theorem torsionBy (hN : IsTorsionBySet R N I) (r : R) :
    IsTorsionBySet R (Submodule.torsionBy R N r) (Ideal.span {r} ⊔ I : Ideal R) := by
  rw [isTorsionBySet_iff_subset_annihilator, SetLike.coe_subset_coe] at hN ⊢
  exact sup_le
    ((Ideal.span_singleton_le_iff_mem _).2 (mem_annihilator.2 (Submodule.smul_torsionBy r)))
    (hN.trans (LinearMap.annihilator_le_of_injective _ (Submodule.injective_subtype _)))

/-- If `N` is killed by `I`, then `N ⧸ r N` is killed by `(r, I)`. -/
theorem quotSMulTop (hN : IsTorsionBySet R N I) (r : R) :
    IsTorsionBySet R (QuotSMulTop r N) (Ideal.span {r} ⊔ I : Ideal R) := by
  rw [isTorsionBySet_iff_subset_annihilator, SetLike.coe_subset_coe] at hN ⊢
  exact sup_le ((Ideal.span_singleton_le_iff_mem _).2 (QuotSMulTop.mem_annihilator N r))
    (hN.trans (LinearMap.annihilator_le_of_surjective _ (Submodule.mkQ_surjective _)))

end Module.IsTorsionBySet
