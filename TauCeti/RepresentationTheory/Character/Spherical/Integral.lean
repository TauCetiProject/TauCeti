/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Character.Spherical
public import TauCeti.RepresentationTheory.HeckeOperator.Basic
import Mathlib.RingTheory.Polynomial.RationalRoot
import TauCeti.Algebra.Group.Subgroup.Conjugates
import TauCeti.GroupTheory.QuotientGroup.Basic

/-!
# Integrality of spherical eigenvalues

Let `K` be a finite subgroup of a group `G` and let `ρ` be a representation of `G` whose space of
`K`-fixed vectors has dimension at most one. The double coset operator `[K x K]`, which sends a
`K`-fixed vector `v` to the sum of its translates over the left cosets of `K` in `K x K`, preserves
the `K`-fixed vectors, so it acts on them by a scalar. This scalar is `|K x K / K| ω(x)`, where `ω`
is the spherical function `Representation.sphericalFunction` of `ρ`.

The operator `[K x K]` maps `v` to an integral combination of its translates. So if `G` is finite,
this scalar maps the lattice spanned by the translates of `v` into itself, and `|K x K / K| ω(x)` is
an algebraic integer. If moreover the character of `ρ` has rational values, then so has `ω`, and
`|K x K / K| ω(x)` is an integer.

The number `|K x K / K|` is written as the cardinality of the `K`-orbit of the coset `x K`.

## Main results

* `Representation.doubleCosetOperator_apply_eq_sphericalFunction_smul`: the double coset operator
  acts on the `K`-fixed vectors by `|K x K / K| ω(x)`.
* `Representation.isIntegral_natCard_orbit_mul_sphericalFunction`: the spherical eigenvalues are
  algebraic integers.
* `Representation.sphericalFunction_mem_range_ratCast`: the spherical function of a representation
  with rational character has rational values.
* `Representation.natCard_orbit_mul_sphericalFunction_mem_range_intCast`: the spherical eigenvalues
  of a representation with rational character are integers.

## Reference

I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., VII.1 and VII.2.
-/

public section

open Module
open scoped Pointwise

namespace Representation

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
  (ρ : Representation k G V) (K : Subgroup G)

/-- **The spherical eigenvalues.** If the space of `K`-fixed vectors has dimension at most one,
the double coset operator `[K x K]` multiplies every `K`-fixed vector by `|K x K / K| ω(x)`, for `ω`
the spherical function. -/
theorem doubleCosetOperator_apply_eq_sphericalFunction_smul [Fintype K]
    [FiniteDimensional k V] (hK : (Fintype.card K : k) ≠ 0)
    (h : finrank k (invariants (ρ.comp K.subtype)) ≤ 1) (x : G) {v : V}
    (hv : v ∈ invariants (ρ.comp K.subtype)) :
    ρ.doubleCosetOperator K x v =
      ((Nat.card (MulAction.orbit K (x : G ⧸ K)) : k) * ρ.sphericalFunction K x) • v := by
  let := invertibleOfNonzero hK
  have hw : v ∈ weightSpace (ρ.comp K.subtype) 1 := by rwa [weightSpace_one]
  have hT : ρ.doubleCosetOperator K x v ∈ invariants (ρ.comp K.subtype) := by
    rw [← weightSpace_one]
    exact doubleCosetOperator_apply_mem_weightSpace x hw
  -- the averaging projection fixes `[K x K] v` and maps each of its terms to `ω(x) v`
  have hav := LinearMap.congr_fun (ρ.averageMap_mul_apply_mul_averageMap K h x) v
  simp only [mul_apply_eq_comp, LinearMap.smul_apply, averageMap_id _ v hv] at hav
  have hconst (a : G) (ha : a ∈ K) :
      averageMap (ρ.comp K.subtype) (ρ a (ρ x v)) = averageMap (ρ.comp K.subtype) (ρ x v) := by
    rw [averageMap_apply, averageMap_apply]
    congr 1
    exact Fintype.sum_equiv (Equiv.mulRight ⟨a, ha⟩) _ _ fun b ↦ by simp
  have hsum := map_doubleCosetOperator_apply (averageMap (ρ.comp K.subtype)).toAddMonoidHom
    hconst hw
  simp only [LinearMap.toAddMonoidHom_coe, averageMap_id _ _ hT, hav] at hsum
  rw [hsum, Subgroup.card_orbit_quotientGroup_mk_eq_relIndex_inf, Subgroup.inf_relIndex_left,
    ← Subgroup.toConjAct_smul_eq_mulAut_conj_smul, mul_smul, Nat.cast_smul_eq_nsmul]

/-- **The spherical eigenvalues are algebraic integers.** If the space of `K`-fixed vectors of a
representation of a finite group has dimension at most one, then `|K x K / K| ω(x)` is integral over
`ℤ`, for `ω` the spherical function. -/
theorem isIntegral_natCard_orbit_mul_sphericalFunction [Finite G] [Fintype K]
    (h : finrank k (invariants (ρ.comp K.subtype)) ≤ 1) (x : G) :
    IsIntegral ℤ ((Nat.card (MulAction.orbit K (x : G ⧸ K)) : k) * ρ.sphericalFunction K x) := by
  by_cases hK : (Fintype.card K : k) = 0
  · simpa [sphericalFunction_apply, hK] using (isIntegral_zero : IsIntegral ℤ (0 : k))
  by_cases hV : FiniteDimensional k V
  swap
  · simpa [sphericalFunction_apply, ρ.character_eq_zero_of_not_finite hV] using
      (isIntegral_zero : IsIntegral ℤ (0 : k))
  let := invertibleOfNonzero hK
  rcases Nat.eq_zero_or_pos (finrank k (invariants (ρ.comp K.subtype))) with h0 | hpos
  · have := finrank_zero_iff.mp h0
    have hav : averageMap (ρ.comp K.subtype) = 0 := LinearMap.ext fun v ↦
      congrArg Subtype.val (Subsingleton.elim
        (⟨_, averageMap_invariant (ρ.comp K.subtype) v⟩ : invariants (ρ.comp K.subtype)) 0)
    rw [sphericalFunction_eq_trace, hav, mul_zero, map_zero, mul_zero]
    exact isIntegral_zero
  -- the eigenvalue preserves the lattice spanned by the translates of a fixed vector `v ≠ 0`
  have := finrank_pos_iff.mp hpos
  obtain ⟨⟨v, hv⟩, hv0⟩ := exists_ne (0 : invariants (ρ.comp K.subtype))
  have := Fintype.ofFinite (K ⧸ (ConjAct.toConjAct x • K).subgroupOf K)
  let N : Submodule ℤ V := Submodule.span ℤ (Set.range fun g ↦ ρ g v)
  have hvN (g : G) : ρ g v ∈ N := Submodule.subset_span ⟨g, rfl⟩
  refine isIntegral_of_smul_mem_submodule (M := V) N (fun hN ↦ hv0 (Subtype.ext ?_))
    (Submodule.fg_span (Set.finite_range _)) _ fun w hw ↦ ?_
  · simpa [hN] using hvN 1
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨g, rfl⟩ := hw
    dsimp only
    rw [← map_smul,
      ← ρ.doubleCosetOperator_apply_eq_sphericalFunction_smul K hK h x hv,
      doubleCosetOperator_apply_eq_finsum x (by rwa [weightSpace_one]),
      finsum_eq_sum_of_fintype, map_sum]
    exact sum_mem fun q _ ↦ by simpa using hvN (g * (q.out * x))
  | zero => simp
  | add w w' _ _ h h' => simpa using add_mem h h'
  | smul c w _ h => simpa [smul_comm _ c] using N.smul_mem c h

/-- The spherical function of a representation with rational character has rational values. -/
theorem sphericalFunction_mem_range_ratCast [CharZero k] [Fintype K]
    (hρ : ∀ g, ρ.character g ∈ Set.range ((↑) : ℚ → k)) (x : G) :
    ρ.sphericalFunction K x ∈ Set.range ((↑) : ℚ → k) := by
  choose q hq using hρ
  exact ⟨(Fintype.card K : ℚ)⁻¹ * ∑ a : K, q (x * a), by simp [sphericalFunction_apply, hq]⟩

/-- **The spherical eigenvalues of a representation with rational character are integers**: if the
space of `K`-fixed vectors has dimension at most one, then `|K x K / K| ω(x)` is an integer, for `ω`
the spherical function. -/
theorem natCard_orbit_mul_sphericalFunction_mem_range_intCast [CharZero k] [Finite G] [Fintype K]
    (hρ : ∀ g, ρ.character g ∈ Set.range ((↑) : ℚ → k))
    (h : finrank k (invariants (ρ.comp K.subtype)) ≤ 1) (x : G) :
    (Nat.card (MulAction.orbit K (x : G ⧸ K)) : k) * ρ.sphericalFunction K x ∈
      Set.range ((↑) : ℤ → k) := by
  obtain ⟨q, hq⟩ := ρ.sphericalFunction_mem_range_ratCast K hρ x
  have hint := ρ.isIntegral_natCard_orbit_mul_sphericalFunction K h x
  rw [← hq] at hint ⊢
  have hq' : IsIntegral ℤ ((Nat.card (MulAction.orbit K (x : G ⧸ K)) : ℚ) * q) := by
    refine (isIntegral_algHom_iff (Algebra.ofId ℚ k |>.restrictScalars ℤ)
      (algebraMap ℚ k).injective).1 ?_
    simpa using hint
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 hq'
  exact ⟨z, by simpa using congrArg ((↑) : ℚ → k) hz⟩

end Representation
