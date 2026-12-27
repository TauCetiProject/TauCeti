/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.GroupTheory.Index

/-!
# Finite torsion layers

For a finitely generated ideal `I`, finiteness of `M[I]` implies finiteness of all
`M[I^n]`. This allows one to test the finiteness condition on a discrete coefficient
module at the first layer and then use finite duality at every layer.
For an abelian group `A` and a natural number `n`, `Nat.finite_torsionBy_pow` says that
finiteness of `A[n]` implies finiteness of all `A[n ^ k]`.
-/

public section

open Submodule

namespace Ideal

/-- Torsion by the ideal power `(r) ^ n` means annihilation by its generator `r ^ n`. -/
theorem mem_torsionBySet_span_singleton_pow_iff {R N : Type*} [CommSemiring R]
    [AddCommMonoid N] [Module R N]
    (r : R) (n : ℕ) {x : N} :
    x ∈ torsionBySet R N ↑(span {r} ^ n) ↔ r ^ n • x = 0 := by
  rw [span_singleton_pow, torsionBySet_ideal_span_singleton_eq, mem_torsionBy_iff]

end Ideal

namespace TauCeti

variable {R : Type*} [CommSemiring R] (p : ℕ) {B : Type*} [AddCommMonoid B] [Module R B] in
/-- Torsion by the `n`th power of the ideal `(p)` means annihilation by `p ^ n`. -/
theorem mem_torsionBySet_pow_iff (b : B) (n : ℕ) :
    b ∈ Submodule.torsionBySet R B ↑(Ideal.span {(p : R)} ^ n) ↔ p ^ n • b = 0 := by
  rw [Ideal.mem_torsionBySet_span_singleton_pow_iff, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul R]

end TauCeti

namespace Ideal.FG

variable {R M : Type*} [CommSemiring R] [AddCommGroup M] [Module R M] {I : Ideal R}

/-- For a finitely generated ideal, finite ideal torsion implies finite torsion
by each power. The module need not itself be ideal-power torsion. -/
theorem finite_torsionBySet_pow (hI : I.FG) [Finite (torsionBySet R M I)] (n : ℕ) :
    Finite (torsionBySet R M ↑(I ^ n)) := by
  induction n with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top, top_coe, torsionBySet_univ]
    infer_instance
  | succ n ih =>
    obtain ⟨k, a, ha⟩ := fg_iff_exists_fin_generating_family.mp hI
    have haI (i : Fin k) : a i ∈ I := ha ▸ subset_span (Set.mem_range_self i)
    -- Over a semiring a submodule need not be closed under negation, but each layer is.
    let layer (J : Ideal R) : AddSubgroup M :=
      { (torsionBySet R M J).toAddSubmonoid with
        neg_mem' := fun hx ↦ (mem_torsionBySet_iff _ _).mpr fun b ↦ by
          rw [smul_neg, (mem_torsionBySet_iff _ _).mp hx b, neg_zero] }
    -- The subgroup inherits the torsion submodule’s carrier, so both subtypes are identical.
    have : Finite (layer (I ^ n)) := ih
    -- Multiplication by the generators sends the next layer into copies of this one.
    let g : layer (I ^ (n + 1)) → Fin k → layer (I ^ n) :=
      fun x i ↦ ⟨a i • x.val, (mem_torsionBySet_iff _ _).mpr fun b ↦ by
        rw [smul_smul]
        exact (mem_torsionBySet_iff _ _).mp x.property
          ⟨_, pow_succ I n ▸ Ideal.mul_mem_mul b.property (haI i)⟩⟩
    let f := AddMonoidHom.mk' g fun x y ↦
      funext fun i ↦ Subtype.ext (smul_add (a i) x.val y.val)
    refine f.finite_iff_finite_ker_range.mpr ⟨?_, inferInstance⟩
    have hk (x : f.ker) : x.val.val ∈ torsionBySet R M I := by
      have he : torsionBySet R M I = torsionBySet R M (Set.range a) := by
        rw [← ha, ← torsionBySet_eq_torsionBySet_span]
      rw [he, mem_torsionBySet_iff]
      rintro ⟨_, i, rfl⟩
      simpa only [f, AddMonoidHom.mk'_apply, g, Pi.zero_apply, AddSubgroup.coe_zero] using
        congrArg Subtype.val (congrFun (AddMonoidHom.mem_ker.mp x.property) i)
    exact Finite.of_injective (fun x ↦ (⟨_, hk x⟩ : torsionBySet R M I))
      fun _ _ h ↦ by simpa only [Subtype.ext_iff] using h

end Ideal.FG

namespace Nat

open scoped AddSubgroup

/-- If the `n`-torsion of an abelian group is finite, then so is its `n ^ k`-torsion. -/
theorem finite_torsionBy_pow {A : Type*} [AddCommGroup A] (n : ℕ) [Finite A[n]] (k : ℕ) :
    Finite A[(n ^ k : ℕ)] := by
  have : Finite (torsionBySet ℤ A (Ideal.span {(n : ℤ)})) := by
    rw [torsionBySet_ideal_span_singleton_eq]
    exact Finite.of_equiv A[n] (Equiv.subtypeEquivRight fun _ ↦ Submodule.mem_toAddSubgroup _)
  have := Ideal.FG.finite_torsionBySet_pow (M := A) (fg_span_singleton (n : ℤ)) k
  rw [Ideal.span_singleton_pow, torsionBySet_ideal_span_singleton_eq, ← Nat.cast_pow] at this
  exact Finite.of_equiv _
    (Equiv.subtypeEquivRight fun _ ↦ Submodule.mem_toAddSubgroup _).symm

end Nat
