/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.BaseChange
public import Mathlib.LinearAlgebra.RootSystem.Defs
import TauCeti.LinearAlgebra.RootSystem.BaseChange.Basic
import TauCeti.LinearAlgebra.RootSystem.Weyl.Group

/-!
# The scalar-extended coroot span and its complement

Let `P` be a root pairing over `R` with finitely many roots, and let `A` be an `R`-algebra which is
also a `ℚ`-algebra. In the scalar extension `A ⊗[R] N` of the coweight space, the span of the
coroots and the common kernel of the roots are complementary. The coweight space need not be
finite or free, and `R` need not embed in `A`, so `A ⊗[R] N` need not carry a root pairing.

The proof averages over the finite group of permutations of the roots induced by the Weyl group,
as in `RootPairing.disjoint_rootSpan_corootKer`.

## Main results

* `RootPairing.isCompl_span_coroot_iInf_ker_baseChange`: the complement described above.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Ch. VI, §1.
-/

public section

open Module Set
open scoped TensorProduct

namespace RootPairing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] (P : RootPairing ι R M N)

variable {A : Type*} [CommRing A] [Algebra R A]

/-- A combination of scalar-extended coroots killed by all roots is unchanged when the coroots are
permuted by reflections. -/
private lemma sum_smul_tmul_coroot_eq [Fintype ι] {a : ι → A}
    (ha : ∀ i, (P.root' i).baseChange A (∑ j, a j • (1 : A) ⊗ₜ[R] P.coroot j) = 0)
    {g : Equiv.Perm ι} (hg : g ∈ P.weylGroupToPerm.range) :
    ∑ j, a j • (1 : A) ⊗ₜ[R] P.coroot (g j) = ∑ j, a j • (1 : A) ⊗ₜ[R] P.coroot j := by
  induction hg using range_weylGroupToPerm_induction with
  | one => rfl
  | mul_left i g _ ih =>
    have h := ha i
    rw [← ih, map_sum] at h
    simp only [map_smul, smul_eq_mul] at h
    simp only [Equiv.Perm.mul_apply, tmul_coroot_reflectionPerm P A i, smul_sub,
      Finset.sum_sub_distrib, smul_smul, ← Finset.sum_smul]
    rw [h, zero_smul, sub_zero, ih]

/-- Permuting the root values of a vector by reflections changes it by a vector of the
scalar-extended coroot span. -/
private lemma exists_mem_span_coroot_baseChange_root'_sub {g : Equiv.Perm ι}
    (hg : g ∈ P.weylGroupToPerm.range) (y : A ⊗[R] N) :
    ∃ t ∈ Submodule.span A (range fun i ↦ (1 : A) ⊗ₜ[R] P.coroot i),
      ∀ j, (P.root' j).baseChange A (y - t) = (P.root' (g j)).baseChange A y := by
  induction hg using range_weylGroupToPerm_induction generalizing y with
  | one => exact ⟨0, zero_mem _, by simp⟩
  | mul_left i g _ ih =>
    obtain ⟨t, ht, h⟩ := ih (y - (P.root' i).baseChange A y • (1 : A) ⊗ₜ[R] P.coroot i)
    refine ⟨(P.root' i).baseChange A y • (1 : A) ⊗ₜ[R] P.coroot i + t,
      add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))) ht, fun j ↦ ?_⟩
    rw [← sub_sub, h, Equiv.Perm.mul_apply, root'_reflectionPerm_baseChange_apply]

variable (A) [Finite ι] [Algebra ℚ A]

/-- For finitely many roots and a `ℚ`-algebra `A`, the scalar-extended coroot span and the common
kernel of the scalar-extended roots are complementary in `A ⊗[R] N`. -/
theorem isCompl_span_coroot_iInf_ker_baseChange :
    IsCompl (Submodule.span A (range fun i ↦ (1 : A) ⊗ₜ[R] P.coroot i))
      (⨅ i, LinearMap.ker ((P.root' i).baseChange A)) := by
  let : Fintype ι := Fintype.ofFinite ι
  let : Fintype P.weylGroupToPerm.range := Fintype.ofFinite _
  let : Module ℚ (A ⊗[R] N) := Module.compHom _ (algebraMap ℚ A)
  have : HasUniqueDiv (A ⊗[R] N) := .of_isTorsionFree ℚ _
  have : HasUniqueDiv A := .of_isTorsionFree ℚ _
  have hcard : IsUnit (Fintype.card P.weylGroupToPerm.range : A) := by
    simpa using (IsUnit.mk0 (Fintype.card P.weylGroupToPerm.range : ℚ)
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)).map (algebraMap ℚ A)
  constructor
  · -- A vector of the span killed by all roots equals its average, which is zero.
    refine Submodule.disjoint_def.mpr fun y hy hker ↦ hcard.smul_eq_zero.mp ?_
    simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hker
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun A).mp hy
    rw [Nat.cast_smul_eq_nsmul, ← Finset.card_univ, ← Finset.sum_const,
      ← Finset.sum_congr rfl fun g _ ↦ P.sum_smul_tmul_coroot_eq hker g.property, Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← Finset.smul_sum, two_nsmul_eq_zero.mp (P.two_nsmul_sum_range_weylGroupToPerm_eq_zero
      (v := fun i ↦ (1 : A) ⊗ₜ[R] P.coroot i) (fun i ↦ by simp [TensorProduct.tmul_neg]) j),
      smul_zero]
  · -- The average of a vector differs from it by a vector of the span, and is killed by all roots.
    rw [codisjoint_iff, eq_top_iff]
    intro y _
    choose t ht htroot using fun g : P.weylGroupToPerm.range ↦
      P.exists_mem_span_coroot_baseChange_root'_sub g.property y
    obtain ⟨u, hu⟩ := hcard.exists_left_inv
    refine Submodule.mem_sup.mpr ⟨u • ∑ g, t g, Submodule.smul_mem _ _
      (Submodule.sum_mem _ fun g _ ↦ ht g), y - u • ∑ g, t g, ?_, add_sub_cancel _ _⟩
    simp only [Submodule.mem_iInf, LinearMap.mem_ker]
    intro j
    have hy : y - u • ∑ g, t g = u • ∑ g, (y - t g) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, smul_sub,
        ← Nat.cast_smul_eq_nsmul A, smul_smul, hu, one_smul]
    rw [hy, map_smul, map_sum, Finset.sum_congr rfl fun g _ ↦ htroot g j,
      two_nsmul_eq_zero.mp (P.two_nsmul_sum_range_weylGroupToPerm_eq_zero
        (v := fun i ↦ (P.root' i).baseChange A y) (fun i ↦ by simp) j), smul_zero]

end RootPairing
