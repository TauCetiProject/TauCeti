/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Data.Multiset.AddSub
public import Mathlib.Data.Multiset.MapFold
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Multiset.Filter
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Abel

/-!
# Separating the fixed and the moving part of a family of multisets

Let an additive commutative group `A` act on a type `I`, and let `X` and `Y` be multisets in `I`.
The family `R a = X + a +ᵥ Y` satisfies, for all `p`, `q` and `a`, the three-term relation
`(q +ᵥ R a) + (a +ᵥ R p) + (p +ᵥ R q) = (p +ᵥ R a) + (q +ᵥ R p) + (a +ᵥ R q)`.

`Set.Infinite.exists_eq_add_map_vadd` is the converse for a family indexed by an infinite subset of
`A`: if the multisets `R a` have bounded cardinality, their elements have trivial stabilizer, and
the relation holds, then `R a = X + a +ᵥ Y` for some `X` and `Y` independent of `a`.

The multiplicities in `X` are the limits of the multiplicities in `R a` along an ultrafilter of
index values tending to infinity: there the translate `a +ᵥ Y` has left every finite set. The three
ingredients are stated separately:

* `Ultrafilter.exists_eventually_count_eq`: a family of multisets of bounded cardinality has a limit
  along every ultrafilter, computed by multiplicities.
* `Multiset.finite_setOf_smul_mem`: if the elements of a multiset have trivial stabilizer, then only
  finitely many translates of a given point lie in it.
* `Multiset.count_map_smul`: the multiplicities in a translate of a multiset.
-/

public section

open Filter

namespace Multiset

section Translate

variable {G I : Type*} [Group G] [MulAction G I]

/-- If the elements of a multiset have trivial stabilizer, then only finitely many translates of a
given point lie in it. -/
@[to_additive /-- If the elements of a multiset have trivial stabilizer, then only finitely many
translates of a given point lie in it. -/]
theorem finite_setOf_smul_mem {s : Multiset I} (hs : ∀ x ∈ s, ∀ g : G, g • x = x → g = 1) (z : I) :
    {g : G | g • z ∈ s}.Finite := by
  classical
  refine (s.toFinset.finite_toSet.preimage (f := (· • z)) fun a ha b _ hab ↦ ?_).subset
    fun a ha ↦ by simpa using ha
  have hab : a • z = b • z := hab
  have ha : a • z ∈ s := by simpa using ha
  exact (mul_inv_eq_one.mp (hs _ ha (b * a⁻¹) (by rw [smul_smul, inv_mul_cancel_right, hab]))).symm

/-- The multiplicity of `x` in the translate of `s` by `g` is that of `g⁻¹ • x` in `s`. -/
@[to_additive (attr := simp)
/-- The multiplicity of `x` in the translate of `s` by `g` is that of `-g +ᵥ x` in `s`. -/]
theorem count_map_smul [DecidableEq I] (s : Multiset I) (g : G) (x : I) :
    (s.map (g • ·)).count x = s.count (g⁻¹ • x) := by
  conv_lhs => rw [← smul_inv_smul g x]
  exact count_map_eq_count' _ s (MulAction.injective g) _

end Translate

/-- A family of multisets of bounded cardinality has a limit along an ultrafilter, computed by
multiplicities. -/
theorem _root_.Ultrafilter.exists_eventually_count_eq {I T : Type*} [DecidableEq I]
    (U : Ultrafilter T) (R : T → Multiset I) {N : ℕ} (hN : ∀ m, (R m).card ≤ N) :
    ∃ X : Multiset I, ∀ y, ∀ᶠ m in (U : Filter T), (R m).count y = X.count y := by
  have hlim (y : I) : ∃ v, ∀ᶠ m in (U : Filter T), (R m).count y = v := by
    obtain ⟨v, -, hv⟩ := (U.eventually_exists_mem_iff (P := fun v m ↦ (R m).count y = v)
      (Set.finite_Iic N)).mp <| .of_forall fun m ↦
        ⟨_, (count_le_card y _).trans (hN m), rfl⟩
    exact ⟨v, hv⟩
  choose X hX using hlim
  -- The limiting multiplicities have finite support, because their sums are bounded by `N`.
  have hsum (F : Finset I) : ∑ y ∈ F, X y ≤ N := by
    obtain ⟨m, hm⟩ := ((eventually_all_finset F).mpr fun y _ ↦ hX y).exists
    rw [← Finset.sum_congr rfl hm]
    refine le_trans ?_ (hN m)
    rw [← toFinset_sum_count_eq]
    exact Finset.sum_le_sum_of_ne_zero fun y _ hy ↦ mem_toFinset.mpr (count_ne_zero.mp hy)
  have hfin : (Function.support X).Finite := by
    by_contra h
    obtain ⟨F, hF, hcard⟩ := Set.Infinite.exists_subset_card_eq h (N + 1)
    have : F.card • 1 ≤ ∑ y ∈ F, X y :=
      Finset.card_nsmul_le_sum _ _ _ fun y hy ↦ Nat.one_le_iff_ne_zero.mpr (hF hy)
    have := hsum F
    rw [smul_eq_mul, mul_one] at *
    omega
  refine ⟨(Finsupp.ofSupportFinite X hfin).toMultiset, fun y ↦ ?_⟩
  simpa [Finsupp.count_toMultiset, Finsupp.ofSupportFinite_coe] using hX y

end Multiset

open Multiset

/-- **Separation of a fixed and a moving part.** Let `M` be an infinite subset of an additive
commutative group `A` acting on `I`, and let `R a`, for `a ∈ M`, be multisets in `I` of bounded
cardinality, whose elements have trivial stabilizer. If the `R a` satisfy the three-term relation
of a family `X + a +ᵥ Y`, then they form such a family. -/
theorem Set.Infinite.exists_eq_add_map_vadd {A I : Type*} [AddCommGroup A] [AddAction A I]
    {M : Set A} (hM : M.Infinite) (R : M → Multiset I) {N : ℕ}
    (hN : ∀ m, (R m).card ≤ N) (hfree : ∀ m, ∀ x ∈ R m, ∀ a : A, a +ᵥ x = x → a = 0)
    (hrel : ∀ m p q : M,
      (R m).map ((q : A) +ᵥ ·) + (R p).map ((m : A) +ᵥ ·) + (R q).map ((p : A) +ᵥ ·) =
        (R m).map ((p : A) +ᵥ ·) + (R p).map ((q : A) +ᵥ ·) + (R q).map ((m : A) +ᵥ ·)) :
    ∃ X Y : Multiset I, ∀ m : M, R m = X + Y.map ((m : A) +ᵥ ·) := by
  classical
  have : Infinite M := hM.to_subtype
  let U : Ultrafilter M := hyperfilter M
  have hU : (U : Filter M) ≤ cofinite := hyperfilter_le_cofinite
  obtain ⟨X, hX⟩ := U.exists_eventually_count_eq R hN
  have hXfree (y : I) (hy : y ∈ X) (a : A) (ha : a +ᵥ y = y) : a = 0 := by
    obtain ⟨m, hm⟩ := (hX y).exists
    exact hfree m y (count_pos.mp (hm ▸ count_pos.mpr hy)) a ha
  -- The three-term relation in the limit: the difference of
  -- the multiplicities of `p +ᵥ z` in `R p` and in `X` is independent of `p`.
  have hE (p q : M) (z : I) :
      X.count ((p : A) +ᵥ z) + (R q).count ((q : A) +ᵥ z) =
        X.count ((q : A) +ᵥ z) + (R p).count ((p : A) +ᵥ z) := by
    have hfar (p' : M) : ∀ᶠ m : M in (U : Filter M), (R p').count (((p : A) + q - m) +ᵥ z) = 0 := by
      refine hU (((finite_setOf_vadd_mem (hfree p') z).preimage (f := fun m : M ↦ (p : A) + q - m)
        fun a _ b _ hab ↦ Subtype.ext (sub_right_injective hab)).subset fun m hm ↦ ?_)
      simpa [count_eq_zero] using hm
    obtain ⟨m, h₁, h₂, h₃, h₄⟩ := ((hX ((p : A) +ᵥ z)).and <| (hX ((q : A) +ᵥ z)).and <|
      (hfar p).and (hfar q)).exists
    have h := congrArg (count (((p : A) + q) +ᵥ z)) (hrel m p q)
    simp only [count_add, count_map_vadd, vadd_vadd] at h
    rw [show -(q : A) + (p + q) = p by abel, show -(m : A) + (p + q) = p + q - m by abel,
      show -(p : A) + (p + q) = q by abel, h₁, h₂, h₃, h₄] at h
    omega
  have hle (p : M) (z : I) : X.count ((p : A) +ᵥ z) ≤ (R p).count ((p : A) +ᵥ z) := by
    obtain ⟨q, hqM, hq⟩ := hM.exists_notMem_finite (finite_setOf_vadd_mem hXfree z)
    have h := hE p ⟨q, hqM⟩ z
    have : X.count (q +ᵥ z) = 0 := count_eq_zero.mpr hq
    dsimp only at h
    omega
  obtain ⟨m₀⟩ : Nonempty M := inferInstance
  refine ⟨X, (R m₀ - X).map (-(m₀ : A) +ᵥ ·), fun m ↦ Multiset.ext.mpr fun x ↦ ?_⟩
  have h := hE m m₀ (-(m : A) +ᵥ x)
  have h₁ := hle m (-(m : A) +ᵥ x)
  have h₂ := hle m₀ (-(m : A) +ᵥ x)
  rw [vadd_neg_vadd] at h h₁
  rw [count_add, count_map_vadd, count_map_vadd, count_sub, neg_neg]
  omega
