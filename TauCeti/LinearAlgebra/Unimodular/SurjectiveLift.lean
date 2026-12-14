/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.RingTheory.PrincipalIdealDomain
public import TauCeti.LinearAlgebra.Unimodular
import Mathlib.Algebra.Module.Projective

/-!
# Surjective lifts of cyclic quotients

Let `M` be a free module of rank at least two over a Bézout domain `R`. Given a surjection
`π : R →ₗ[R] N`, every surjection `M →ₗ[R] N` lifts along `π` to a surjection `M →ₗ[R] R`.
In particular every surjective map from an integral lattice of rank at least two to `ℤ/nℤ` is
the reduction of a primitive integral covector.

Start with an arbitrary lift. Its kernel contains a unimodular vector by a Bézout identity
on two basis coordinates. Choose a preimage of `π 1` and adjust it along this kernel vector
so a second functional takes value one there. Adding a multiple of the second functional
then corrects the value of the lift to one without changing its composite with `π`.

The rank bound is sharp. Multiplication by two modulo five on the integers is surjective,
but its integral lifts are multiplications by integers congruent to two, none of them units.
-/

public section

namespace LinearMap

open Module

variable {R M : Type*} [CommRing R] [IsDomain R] [IsBezout R]
  [AddCommGroup M] [Module R M] [Module.Free R M]

/-- Every linear functional on a free module of rank at least two over a Bézout domain
vanishes on a unimodular vector. -/
theorem exists_isUnimodular_mem_ker (f : M →ₗ[R] R) (hM : 1 < Module.rank R M) :
    ∃ v ∈ ker f, IsUnimodular R v := by
  classical
  rw [Free.rank_eq_card_chooseBasisIndex, Cardinal.one_lt_iff_nontrivial] at hM
  obtain ⟨i, j, hij⟩ := hM.exists_pair_ne
  let b := Free.chooseBasis R M
  by_cases hi : f (b i) = 0
  · exact ⟨b i, mem_ker.mpr hi, b.isUnimodular i⟩
  obtain ⟨x, hx⟩ := IsBezout.gcd_dvd_left (f (b i)) (f (b j))
  obtain ⟨y, hy⟩ := IsBezout.gcd_dvd_right (f (b i)) (f (b j))
  obtain ⟨r, s, hrs⟩ := IsBezout.gcd_eq_sum (f (b i)) (f (b j))
  generalize IsBezout.gcd (f (b i)) (f (b j)) = d at hx hy hrs
  have hd : d ≠ 0 := ne_zero_of_dvd_ne_zero hi ⟨x, hx⟩
  have hxy : r * x + s * y = 1 := by
    apply mul_left_cancel₀ hd
    rw [mul_one, mul_add, mul_left_comm d r, mul_left_comm d s, ← hx, ← hy, hrs]
  refine ⟨y • b i - x • b j, mem_ker.mpr ?_,
    isUnimodular_iff.mpr ⟨s • b.coord i - r • b.coord j, ?_⟩⟩
  · rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hx, hy,
      mul_left_comm, mul_left_comm x, mul_comm y x, sub_self]
  · simpa [hij, Ne.symm hij, sub_eq_add_neg, add_comm] using hxy

/-- A surjection from a free module of rank at least two onto a cyclic module lifts to a
surjective functional along any surjection from the base ring. -/
theorem exists_surjective_lift_of_one_lt_rank {N : Type*} [AddCommGroup N] [Module R N]
    (π : R →ₗ[R] N) (hπ : Function.Surjective π)
    (g : M →ₗ[R] N) (hg : Function.Surjective g) (hM : 1 < Module.rank R M) :
    ∃ F : M →ₗ[R] R, Function.Surjective F ∧ π ∘ₗ F = g := by
  obtain ⟨f, hf⟩ := Module.projective_lifting_property π g hπ
  obtain ⟨v, hv, hvu⟩ := f.exists_isUnimodular_mem_ker hM
  obtain ⟨p, hp⟩ := isUnimodular_iff.mp hvu
  obtain ⟨x, hx⟩ := hg (π 1)
  let a := 1 - f x
  have ha : π a = 0 := by
    unfold a
    rw [map_sub, ← comp_apply, hf, hx, sub_self]
  let F := f + a • p
  refine ⟨F, ?_, ?_⟩
  · rw [← range_eq_top, Ideal.eq_top_iff_one]
    refine ⟨x + (1 - p x) • v, ?_⟩
    simp [F, mem_ker.mp hv, hp, a]
  · rw [← hf]
    ext y
    have hzero : π (a * p y) = 0 := by
      rw [mul_comm, ← smul_eq_mul, map_smul, ha, smul_zero]
    simp [F, hzero]

end LinearMap
