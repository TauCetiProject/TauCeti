/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Restricted.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import TauCeti.FieldTheory.IsAlgClosed.FrobeniusFixedPoints

/-!
# Additive and multiplicative elements of restricted Lie algebras

Over an algebraically closed field, a nonzero finite-dimensional restricted Lie algebra
contains a nonzero element with `p`-th power zero or equal to itself. In the abelian span
of a `p`-power orbit, the `p`-map is Frobenius-semilinear. Its kernel gives the additive case,
and `LinearMap.exists_ne_zero_isFixedPt_of_injective_iterateFrobenius` gives the multiplicative
case when the kernel is trivial.

## References

* A. N. Rudakov and I. R. Šafarevič, *Inseparable morphisms of algebraic surfaces*,
  [§1, Lemma 1](https://doi.org/10.1070/IM1976v010n06ABEH001833).
-/

public section

open Function

namespace TauCeti.RestrictedLieAlgebra

variable {k L : Type*} [CommRing k] [LieRing L] [LieAlgebra k L]
variable {p : ℕ} [RestrictedLieAlgebra k L p]

/-- If two elements commute, so do all their iterated `p`-powers. -/
theorem lie_iterate_pMap_iterate_pMap_of_lie_eq_zero {x y : L} (h : ⁅x, y⁆ = 0)
    (m n : ℕ) : ⁅(pMap k p)^[m] x, (pMap k p)^[n] y⁆ = 0 := by
  have step {a b : L} (hab : ⁅a, b⁆ = 0) : ⁅pMap k p a, b⁆ = 0 := by
    have hAd : LieAlgebra.ad k L a b = 0 := hab
    rcases eq_or_ne p 0 with hp | hp
    · have : Subsingleton L := subsingleton_of_eq_zero k hp
      exact Subsingleton.elim _ _
    · obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp
      rw [pMap_lie, pow_succ, mul_apply_eq_comp, hAd, map_zero]
  have left {a b : L} (hab : ⁅a, b⁆ = 0) (i : ℕ) : ⁅(pMap k p)^[i] a, b⁆ = 0 := by
    induction i with
    | zero => exact hab
    | succ i ih => rw [iterate_succ_apply']; exact step ih
  rw [← lie_skew, neg_eq_zero]
  exact left (by rw [← lie_skew, neg_eq_zero]; exact left h m) n

end TauCeti.RestrictedLieAlgebra

namespace TauCeti.RestrictedLieAlgebra

variable {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
variable {p : ℕ} [RestrictedLieAlgebra k L p]

/-- **Rudakov–Šafarevič.** In a nonzero finite-dimensional restricted Lie algebra over an
algebraically closed field of characteristic `p`, there is a nonzero element of additive
type (`x^[p] = 0`) or multiplicative type (`x^[p] = x`). -/
theorem exists_ne_zero_pMap_eq_zero_or_eq_self [Fact p.Prime] [CharP k p] [IsAlgClosed k]
    [FiniteDimensional k L] [Nontrivial L] :
    ∃ x : L, x ≠ 0 ∧ (pMap k p x = 0 ∨ pMap k p x = x) := by
  obtain ⟨x, hx⟩ := exists_ne (0 : L)
  let orbit (n : ℕ) := (pMap k p)^[n] x
  let S := Submodule.span k (Set.range orbit)
  have hcomm {u v : L} (hu : u ∈ S) (hv : v ∈ S) : ⁅u, v⁆ = 0 := by
    have hgen (n : ℕ) : S ≤ LinearMap.ker (LieAlgebra.ad k L (orbit n)) :=
      Submodule.span_le.2 <| Set.range_subset_iff.2 fun m ↦
        LinearMap.mem_ker.2 (lie_iterate_pMap_iterate_pMap_of_lie_eq_zero (lie_self x) n m)
    have hker : S ≤ LinearMap.ker (LieAlgebra.ad k L v) :=
      Submodule.span_le.2 <| Set.range_subset_iff.2 fun m ↦
        LinearMap.mem_ker.2 (by
          rw [LieAlgebra.ad_apply, ← lie_skew, neg_eq_zero]
          exact LinearMap.mem_ker.1 (hgen m hv))
    rw [← lie_skew, neg_eq_zero]
    exact LinearMap.mem_ker.1 (hker hu)
  have hpow {u : L} (hu : u ∈ S) : pMap k p u ∈ S := by
    induction hu using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨n, rfl⟩ := hv
      have hn : orbit (n + 1) ∈ S := Submodule.subset_span (Set.mem_range_self _)
      simpa only [orbit, iterate_succ_apply'] using hn
    | zero => simp
    | add a b ha hb ih₁ ih₂ => rw [pMap_add_of_lie_eq_zero (hcomm ha hb)]; exact S.add_mem ih₁ ih₂
    | smul c a _ ih => rw [pMap_smul]; exact S.smul_mem _ ih
  let F : S →ₛₗ[iterateFrobenius k p 1] S :=
    { toFun a := ⟨pMap k p a, hpow a.property⟩
      map_add' a b := Subtype.ext (pMap_add_of_lie_eq_zero (hcomm a.property b.property))
      map_smul' c a := Subtype.ext (by
        simpa only [iterateFrobenius_def, pow_one, Submodule.coe_smul] using pMap_smul c (a : L)) }
  by_cases hF : Injective F
  · have hxS : x ∈ S := Submodule.subset_span ⟨0, rfl⟩
    let : Nontrivial S := ⟨⟨⟨x, hxS⟩, 0, fun h ↦ hx (congrArg Subtype.val h)⟩⟩
    obtain ⟨a, ha, hfix⟩ := F.exists_ne_zero_isFixedPt_of_injective_iterateFrobenius one_ne_zero hF
    exact ⟨a, fun h ↦ ha (Subtype.ext h), Or.inr (congrArg Subtype.val hfix)⟩
  · have hker : F.ker ≠ ⊥ := fun h ↦ hF (LinearMap.ker_eq_bot.1 h)
    obtain ⟨a, ha, hne⟩ := (Submodule.ne_bot_iff F.ker).1 hker
    exact ⟨a, fun h ↦ hne (Subtype.ext h), Or.inl (congrArg Subtype.val (LinearMap.mem_ker.1 ha))⟩

end TauCeti.RestrictedLieAlgebra
