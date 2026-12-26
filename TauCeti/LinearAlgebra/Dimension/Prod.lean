/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The dimension of a product of modules

Mathlib's `Module.finrank_prod` computes the dimension of `M × M'` for finite free modules. For
`M × M` no finiteness is needed: if `M` is not finite then neither is `M × M`, and both
dimensions are `0` by convention. So `finrank (M × M) = 2 * finrank M` for every free module `M`
over a semiring with the strong rank condition (`Module.finrank_prod_self`).

A free module of positive dimension is finite, so the dimensions of factors of dimensions
`m + 1` and `n + 1` add without a separate finiteness hypothesis
(`Module.finrank_prod_eq_succ`). The sum is written `d + 1` together with a proof of
`(m + 1) + (n + 1) = d + 1`, the form used for products of local orientations. Dimensions cancel:
a finite module `M` isomorphic to `M × M'` forces `finrank M' = 0`
(`LinearEquiv.finrank_eq_zero_of_self_prod`).

For a finite-dimensional vector space `V` over a field `K`, the space `V × V^* × K`, the linear
model of the one-jet space of `V`, has dimension `2 * finrank K V + 1`
(`Module.finrank_prod_dual_prod_self`).

Without freeness, rank is still additive on products over any ring with the rank-nullity
property, for instance any domain: the first projection `M × N → M` is onto with kernel `N`
(`Module.rank_prod_of_hasRankNullity`). In particular, adjoining a scalar coordinate raises the
rank by one (`Module.rank_prod_ring_of_hasRankNullity`). For modules of finite rank this gives the
same formula for `finrank` (`Module.finrank_prod_of_hasRankNullity`). Over an arbitrary nontrivial
semiring, `finrank (M × M')` is at least `finrank M + finrank M'` when `M × M'` has finite rank
(`Module.finrank_add_finrank_le_finrank_prod`).

The same formula holds for the product `p.prod q` of finite free submodules
(`Submodule.finrank_prod`).

A torsion factor does not contribute: over any commutative ring, `finrank (M × N) = finrank M` when
`N` is torsion, with no finiteness or freeness assumption (`Module.finrank_prod_of_isTorsion`).

A surjection `φ : K → A × B` of vector spaces with kernel `S` identifies `K ⧸ S` with `A × B`, so
`dim (K ⧸ S) = dim A + dim B` when `K ⧸ S` is finite dimensional
(`LinearMap.finrank_quotient_eq_finrank_add_finrank_of_surjective`).

Over a division ring, a plane in `P₁ × P₂` spanned by nonzero coordinate-axis vectors `(a, 0)`
and `(0, b)` with `a ∈ F₁ ↔ b ∈ F₂` meets the product subspace `F₁.prod F₂` in dimension `0` or
`2` (`Submodule.finrank_inf_prod_eq_zero_or_eq_two`).
-/

public section

namespace Module

/-- Over a nontrivial semiring, if a product `M × M'` has finite rank, its dimension is at least the
sum of those of `M` and `M'`. The modules need not be free or finite. -/
theorem finrank_add_finrank_le_finrank_prod {R M M' : Type*} [Semiring R] [Nontrivial R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid M'] [Module R M']
    (h : Module.rank R (M × M') < Cardinal.aleph0) :
    finrank R M + finrank R M' ≤ finrank R (M × M') := by
  have hle := lift_rank_add_lift_rank_le_rank_prod R M M'
  have hM := Cardinal.lift_lt_aleph0.1 <| (le_self_add.trans hle).trans_lt h
  have hM' := Cardinal.lift_lt_aleph0.1 <| (le_add_self.trans hle).trans_lt h
  exact (Cardinal.toNat_lift_add_lift hM hM').ge.trans (Cardinal.toNat_le_toNat hle h)

variable (R M : Type*) [Semiring R] [StrongRankCondition R] [AddCommMonoid M] [Module R M]
  [Module.Free R M]

/-- The dimension of `M × M` is twice that of `M`, whether or not `M` is finite. -/
theorem finrank_prod_self : finrank R (M × M) = 2 * finrank R M := by
  by_cases hM : Module.Finite R M
  · rw [Module.finrank_prod, two_mul]
  · have : ¬ Module.Finite R (M × M) := fun h =>
      hM (Module.Finite.of_surjective (LinearMap.fst R M M) Prod.fst_surjective)
    rw [finrank_of_not_finite hM, finrank_of_not_finite this, mul_zero]

variable {R M} {M' : Type*} [AddCommMonoid M'] [Module R M'] [Module.Free R M'] {m n d : ℕ}

/-- Adjoining a scalar coordinate to a finite free module increases its dimension by one. -/
theorem finrank_prod_ring [Module.Finite R M] (hM : finrank R M = n) :
    finrank R (M × R) = n + 1 := by
  rw [Module.finrank_prod, finrank_self, hM]

/-- If `M` and `M'` have dimensions `m + 1` and `n + 1`, where `(m + 1) + (n + 1) = d + 1`, then
`M × M'` has dimension `d + 1`. Both factors are finite because their dimensions are positive. -/
theorem finrank_prod_eq_succ (hM : finrank R M = m + 1) (hM' : finrank R M' = n + 1)
    (hd : m + 1 + (n + 1) = d + 1) : finrank R (M × M') = d + 1 := by
  have := finite_of_finrank_eq_succ hM
  have := finite_of_finrank_eq_succ hM'
  rw [Module.finrank_prod, hM, hM', hd]

/-- If a finite module `M` is isomorphic to `M × M'`, then `M'` has dimension `0`. -/
theorem _root_.LinearEquiv.finrank_eq_zero_of_self_prod [Module.Finite R M] (e : M ≃ₗ[R] M × M') :
    finrank R M' = 0 := by
  have : Module.Finite R M' :=
    .of_surjective ((LinearMap.snd R M M').comp e.toLinearMap)
      (Prod.snd_surjective.comp e.surjective)
  have h := e.finrank_eq
  rw [Module.finrank_prod] at h
  omega

/-- The dimension of `V × V^* × K` is `2 * finrank K V + 1` for a finite-dimensional vector space
`V` over a field `K`. -/
theorem finrank_prod_dual_prod_self (K V : Type*) [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] : finrank K (V × Dual K V × K) = 2 * finrank K V + 1 := by
  rw [Module.finrank_prod, Module.finrank_prod, Subspace.dual_finrank_eq, finrank_self]
  omega

section RankNullity

universe u v

variable {R : Type*} [Ring R] (M N : Type u) [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] [HasRankNullity.{u} R]

/-- Over a ring with the rank-nullity property, rank is additive on products: the first
projection `M × N → M` is onto with kernel `N`. No freeness or finiteness is needed. -/
theorem rank_prod_of_hasRankNullity :
    Module.rank R (M × N) = Module.rank R M + Module.rank R N := by
  rw [← (LinearMap.fst R M N).rank_range_add_rank_ker, LinearMap.range_eq_top.2 Prod.fst_surjective,
    rank_top, LinearMap.ker_fst, ← LinearMap.range_inr,
    rank_range_of_injective _ LinearMap.inr_injective]

variable {M N} in
/-- Over a ring with the rank-nullity property, `finrank` is additive on products of modules of
finite rank. -/
theorem finrank_prod_of_hasRankNullity (hM : Module.rank R M < Cardinal.aleph0)
    (hN : Module.rank R N < Cardinal.aleph0) :
    finrank R (M × N) = finrank R M + finrank R N := by
  simp only [finrank, rank_prod_of_hasRankNullity, Cardinal.toNat_add hM hN]

/-- Over a ring with the rank-nullity property, adjoining a scalar coordinate to a module raises
its rank by one. The module need not be free or finite, and it may live in a different universe
from the ring. -/
theorem rank_prod_ring_of_hasRankNullity {R : Type v} {M : Type u} [Ring R]
    [StrongRankCondition R] [HasRankNullity.{max u v} R] [AddCommGroup M] [Module R M] :
    Module.rank R (M × R) = Cardinal.lift.{v} (Module.rank R M) + 1 := by
  have e : (ULift.{v} M × ULift.{u} R) ≃ₗ[R] M × R :=
    ULift.moduleEquiv.prodCongr ULift.moduleEquiv
  rw [← e.rank_eq,
    rank_prod_of_hasRankNullity, rank_ulift, rank_ulift, rank_self, Cardinal.lift_one]

end RankNullity

/-- A torsion factor does not change the rank: if `N` is a torsion module over a commutative ring,
then `finrank (M × N) = finrank M`. No freeness or finiteness is needed. -/
theorem finrank_prod_of_isTorsion {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (hN : IsTorsion R N) : finrank R (M × N) = finrank R M := by
  -- The kernel `0 × N` of the first projection is torsion, so quotienting by it keeps the rank.
  have hker : LinearMap.ker (LinearMap.fst R M N) ≤ Submodule.torsion R (M × N) := by
    rintro ⟨_, n⟩ rfl
    obtain ⟨a, ha⟩ := @hN n
    exact (Submodule.mem_torsion_iff _).2 ⟨a, Prod.ext (smul_zero a) ha⟩
  rw [← finrank_quotient_eq_of_le_torsion hker]
  exact ((LinearMap.fst R M N).quotKerEquivOfSurjective LinearMap.fst_surjective).finrank_eq

end Module

namespace LinearMap

/-- If `φ : K → A × B` is surjective with kernel `S`, and `K ⧸ S` is finite dimensional, then
`dim (K ⧸ S) = dim A + dim B`. -/
theorem finrank_quotient_eq_finrank_add_finrank_of_surjective {k K A B : Type*}
    [DivisionRing k] [AddCommGroup K] [Module k K] [AddCommGroup A] [Module k A] [AddCommGroup B]
    [Module k B] {S : Submodule k K} [Module.Finite k (K ⧸ S)] (φ : K →ₗ[k] A × B)
    (hφ : Function.Surjective φ) (hker : ker φ = S) :
    Module.finrank k (K ⧸ S) = Module.finrank k A + Module.finrank k B := by
  have e := (Submodule.quotEquivOfEq _ _ hker.symm).trans (φ.quotKerEquivOfSurjective hφ)
  have : Module.Finite k (A × B) := Module.Finite.equiv e
  have : Module.Finite k A := Module.Finite.of_surjective (fst k A B) fst_surjective
  have : Module.Finite k B := Module.Finite.of_surjective (snd k A B) snd_surjective
  rw [e.finrank_eq, Module.finrank_prod]

end LinearMap

namespace Submodule

open Module

section Prod

variable {R M M' : Type*} [Semiring R] [StrongRankCondition R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid M'] [Module R M']

/-- The dimension of the product `p.prod q` of finite free submodules is the sum of their
dimensions. -/
@[simp]
theorem finrank_prod (p : Submodule R M) (q : Submodule R M') [Module.Free R p]
    [Module.Free R q] [Module.Finite R p] [Module.Finite R q] :
    finrank R (p.prod q) = finrank R p + finrank R q := by
  rw [(p.prodEquiv q).finrank_eq, Module.finrank_prod]

end Prod

variable {K P₁ P₂ : Type*} [DivisionRing K] [AddCommGroup P₁] [Module K P₁] [AddCommGroup P₂]
  [Module K P₂]

/-- If a plane `X ≤ P₁ × P₂` contains the coordinate-axis vectors `(a, 0)` and `(0, b)` with
`a ≠ 0`, `b ≠ 0`, and `a ∈ F₁ ↔ b ∈ F₂`, then `X ⊓ F₁.prod F₂` has dimension `0` or `2`. -/
theorem finrank_inf_prod_eq_zero_or_eq_two {X : Submodule K (P₁ × P₂)} (hX : finrank K X = 2)
    {F₁ : Submodule K P₁} {F₂ : Submodule K P₂} {a : P₁} {b : P₂} (ha : a ≠ 0) (hb : b ≠ 0)
    (haX : (a, 0) ∈ X) (hbX : (0, b) ∈ X) (hab : a ∈ F₁ ↔ b ∈ F₂) :
    finrank K ↥(X ⊓ F₁.prod F₂) = 0 ∨ finrank K ↥(X ⊓ F₁.prod F₂) = 2 := by
  have : FiniteDimensional K X := finite_of_finrank_eq_succ hX
  have hli : LinearIndependent K ![((a, 0) : P₁ × P₂), (0, b)] := by
    refine LinearIndependent.pair_iff.mpr fun s t hst ↦ ?_
    simp only [Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, zero_add, Prod.mk_eq_zero,
      smul_eq_zero] at hst
    exact ⟨hst.1.resolve_right ha, hst.2.resolve_right hb⟩
  have hspan : span K {((a, 0) : P₁ × P₂), (0, b)} = X := by
    refine eq_of_le_of_finrank_eq (span_le.mpr (Set.insert_subset haX
      (Set.singleton_subset_iff.mpr hbX))) ?_
    rw [hX, ← Matrix.range_cons_cons_empty, finrank_span_eq_card hli, Fintype.card_fin]
  by_cases haF : a ∈ F₁
  · refine .inr ?_
    rw [inf_eq_left.mpr ?_, hX]
    rw [← hspan, span_le]
    exact Set.insert_subset ⟨haF, F₂.zero_mem⟩
      (Set.singleton_subset_iff.mpr ⟨F₁.zero_mem, hab.mp haF⟩)
  · refine .inl ((Submodule.finrank_eq_zero (S := X ⊓ F₁.prod F₂)).mpr ?_)
    refine eq_bot_iff.mpr fun x hx ↦ ?_
    obtain ⟨hxX, hxF⟩ := mem_inf.mp hx
    rw [← hspan, mem_span_pair] at hxX
    obtain ⟨s, t, rfl⟩ := hxX
    simp only [Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, zero_add, mem_prod] at hxF
    have hs : s = 0 := by_contra fun hs ↦ haF (by simpa [hs] using F₁.smul_mem s⁻¹ hxF.1)
    have ht : t = 0 := by_contra fun ht ↦ haF (hab.mpr (by simpa [ht] using F₂.smul_mem t⁻¹ hxF.2))
    simp [hs, ht]

end Submodule
