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
import TauCeti.LinearAlgebra.Span.GroupAction

/-!
# Integrality of spherical scalars

Let `K` be a finite subgroup of a group `G` and let `ρ` be a representation of `G` over a field `k`
whose space of `K`-fixed vectors has dimension at most one. The *spherical scalars* of `ρ` are the
numbers `|K x K / K| ω(x)`, where `ω` is the spherical function `Representation.sphericalFunction`
of `ρ`.

Suppose that `ρ` is finite-dimensional and that the order of `K` is nonzero in `k`. The double coset
operator `[K x K]`, which sends a `K`-fixed vector `v` to the sum of its translates over the left
cosets of `K` in `K x K`, preserves the `K`-fixed vectors, and it acts on them by the scalar
`|K x K / K| ω(x)`. If the fixed space is a line, this scalar is the eigenvalue of `[K x K]` on it.
If the fixed space is zero, the scalar vanishes.

If `ρ` has finite image, for instance if `G` is finite, then `|K x K / K| ω(x)` is an algebraic
integer. This needs neither of the two further assumptions, since `ω` is zero if one of them fails.
If they hold and `v` is a nonzero fixed vector, then `[K x K]` maps `v` to an integral combination
of its translates, so the scalar maps the finitely generated `ℤ`-submodule spanned by these
finitely many translates into itself. If moreover `k` has characteristic zero and the character of
`ρ` has rational values, then so has `ω`, and `|K x K / K| ω(x)` is an integer.

The number `|K x K / K|` is written as the cardinality of the `K`-orbit of the coset `x K`.

## Main results

* `Representation.doubleCosetOperator_apply_eq_sphericalFunction_smul`: if `ρ` is
  finite-dimensional and the order of `K` is nonzero in `k`, the double coset operator acts on the
  `K`-fixed vectors by `|K x K / K| ω(x)`.
* `Representation.isIntegral_natCard_orbit_mul_sphericalFunction`: the spherical scalars of a
  representation with finite image are algebraic integers.
* `Representation.natCard_orbit_mul_sphericalFunction_mem_range_intCast`: the spherical scalars of a
  representation with finite image and rational character, over a field of characteristic zero, are
  integers.

## Reference

I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., VII.1 and VII.2.
-/

public section

open Module
open scoped Pointwise

namespace Representation

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
  (ρ : Representation k G V) (K : Subgroup G)

/-- **The spherical scalars.** Let `ρ` be a finite-dimensional representation, and let `K` be a
subgroup whose order is nonzero in `k`. If the space of `K`-fixed vectors has dimension at most one,
the double coset operator `[K x K]` multiplies every `K`-fixed vector by `|K x K / K| ω(x)`, for `ω`
the spherical function. If the fixed space is a line, this is the eigenvalue of `[K x K]` on it. -/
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
      averageMap (ρ.comp K.subtype) (ρ a (ρ x v)) = averageMap (ρ.comp K.subtype) (ρ x v) :=
    LinearMap.congr_fun (averageMap_comp_ρ (ρ.comp K.subtype) ⟨a, ha⟩) (ρ x v)
  have hsum := map_doubleCosetOperator_apply (averageMap (ρ.comp K.subtype)).toAddMonoidHom
    hconst hw
  simp only [LinearMap.toAddMonoidHom_coe, averageMap_id _ _ hT, hav] at hsum
  rw [hsum, Subgroup.card_orbit_quotientGroup_mk_eq_relIndex_inf, Subgroup.inf_relIndex_left,
    ← Subgroup.toConjAct_smul_eq_mulAut_conj_smul, mul_smul, Nat.cast_smul_eq_nsmul]

/-- **The spherical scalars are algebraic integers.** Let `ρ` be a representation with finite image,
for instance a representation of a finite group, and let `K` be a finite subgroup. If the space of
`K`-fixed vectors has dimension at most one, then `|K x K / K| ω(x)` is integral over `ℤ`, for `ω`
the spherical function. -/
theorem isIntegral_natCard_orbit_mul_sphericalFunction [Fintype K] (hfin : (Set.range ρ).Finite)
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
    rw [← ρ.trace_compression_eq_sphericalFunction K x, LinearMap.trace_eq_zero_of_subsingleton,
      mul_zero]
    exact isIntegral_zero
  -- the scalar preserves the finitely generated `ℤ`-submodule spanned by the translates of a fixed
  -- vector `v ≠ 0`
  have := finrank_pos_iff.mp hpos
  obtain ⟨⟨v, hv⟩, hv0⟩ := exists_ne (0 : invariants (ρ.comp K.subtype))
  have := Fintype.ofFinite (K ⧸ (ConjAct.toConjAct x • K).subgroupOf K)
  let N : Submodule ℤ V := Submodule.span ℤ (Set.range fun g ↦ ρ g v)
  have hvN (g : G) : ρ g v ∈ N := Submodule.subset_span ⟨g, rfl⟩
  have hrange : (Set.range fun g ↦ ρ g v).Finite := by
    simpa only [← Set.range_comp, Function.comp_def] using hfin.image fun f ↦ f v
  refine isIntegral_of_smul_mem_submodule (M := V) N (fun hN ↦ hv0 (Subtype.ext ?_))
    (Submodule.fg_span hrange) _ fun w hw ↦ ?_
  · simpa [hN] using hvN 1
  refine TauCeti.smul_mem_span_of_forall_smul_mem ?_ hw
  rintro _ ⟨g, rfl⟩
  dsimp only
  rw [← map_smul, ← ρ.doubleCosetOperator_apply_eq_sphericalFunction_smul K hK h x hv,
    doubleCosetOperator_apply_eq_finsum x (by rwa [weightSpace_one]), finsum_eq_sum_of_fintype,
    map_sum]
  exact sum_mem fun q _ ↦ by simpa using hvN (g * (q.out * x))

/-- **The spherical scalars of a representation with rational character are integers.** Let `ρ` be
a representation with finite image, for instance a representation of a finite group, over a field of
characteristic zero, and let `K` be a finite subgroup. If the character of `ρ` has rational values
and the space of `K`-fixed vectors has dimension at most one, then `|K x K / K| ω(x)` is an integer,
for `ω` the spherical function. -/
theorem natCard_orbit_mul_sphericalFunction_mem_range_intCast [CharZero k] [Fintype K]
    (hfin : (Set.range ρ).Finite) (hρ : ∀ g, ρ.character g ∈ Set.range ((↑) : ℚ → k))
    (h : finrank k (invariants (ρ.comp K.subtype)) ≤ 1) (x : G) :
    (Nat.card (MulAction.orbit K (x : G ⧸ K)) : k) * ρ.sphericalFunction K x ∈
      Set.range ((↑) : ℤ → k) := by
  obtain ⟨q, hq⟩ := ρ.sphericalFunction_mem_range_ratCast K hρ x
  exact (ρ.isIntegral_natCard_orbit_mul_sphericalFunction K hfin h x).mem_range_ratCast_iff.mp
    ⟨(Nat.card (MulAction.orbit K (x : G ⧸ K)) : ℚ) * q, by simp [hq]⟩

end Representation
