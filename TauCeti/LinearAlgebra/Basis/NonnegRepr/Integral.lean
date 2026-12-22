/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Ring.Cast
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.LinearAlgebra.Basis.Basic
import TauCeti.LinearAlgebra.Basis.NonnegRepr.Basic
import TauCeti.LinearAlgebra.Basis.RangeSpan

/-!
# Bases and covector families with nonnegative integral coordinates

Two bases of a free `ℤ`-module, each with nonnegative coordinates in the other, consist of the same
vectors (`Module.Basis.exists_equiv_apply_eq_of_repr_nonneg`). Over `ℝ`, positive rescaling can
change the vectors. Over a nontrivial ring with a partially ordered additive group and
`0 ≤ 1`, the conclusion holds when the bases
generate the same `ℤ`-span (`Module.Basis.exists_equiv_apply_eq_of_repr_nonneg_of_span_int_eq`),
or equivalently when their mutual coordinates are integral
(`Module.Basis.exists_equiv_apply_eq_of_repr_nonneg_of_repr_mem_range_intCast`).

The second result is the form in which this is used for the weights of a torus action. Let `a` and
`b` be finite families of covectors on a finite-dimensional vector space `V` over `K`, indexed by
types of the same cardinality, each separating the points of `V` and with at most `dim V` nonzero
members. If every member of each family is a nonnegative combination of the members of the other,
so that they generate the same convex cone, and a vector takes integral values on all `a i`
exactly when it takes integral values on all `b j`, then the two families agree after reindexing
(`TauCeti.exists_equiv_apply_eq_of_eq_sum_nonneg_of_mem_range_intCast_iff`). The nonzero members
of each family form a basis of the dual space, and the integrality condition says that the
coordinates of either basis in the other are integers. The bound on the number of nonzero members
is needed: the families `(1, 1)` and `(1, 0)` of covectors on `K` generate the same cone and the
same integral points.

For the weights of a compact torus acting linearly and symplectically on a vector space, the cone
is the local cone of the moment map and the integral points are the period lattice of the torus.
So in the toric case, where at most `dim 𝔤` weights are nonzero, these two data determine the
weights.
-/

public section

open Module

variable {ι κ K V : Type*} [AddCommGroup V]

namespace Module.Basis

variable [Ring K] [PartialOrder K] [IsOrderedAddMonoid K] [ZeroLEOneClass K] [Module K V]

/-- When an integral basis of a submodule agrees with an ambient basis, the two
coordinate systems give the same nonnegativity test on the submodule. -/
theorem repr_nonneg_iff_of_coe_eq {L : Submodule ℤ V} (b : Basis ι K V) (a : Basis ι ℤ L)
    (ha : ∀ i, (a i : V) = b i) (x : L) (i : ι) :
    0 ≤ a.repr x i ↔ 0 ≤ b.repr (x : V) i := by
  classical
  have : Nontrivial V := ⟨_, _, Subtype.val_injective.ne (a.ne_zero i)⟩
  have := Module.nontrivial K V
  have he : (Algebra.linearMap ℤ K).comp (a.coord i) =
      ((b.coord i).restrictScalars ℤ).comp L.subtype :=
    a.ext fun j ↦ by simp [ha, Finsupp.single_apply, apply_ite]
  simpa using congrArg (0 ≤ ·) (LinearMap.congr_fun he x)

variable [Nontrivial K]

/-- Two bases generating the same integral lattice agree up to reindexing if each has
nonnegative coordinates in the other. Equality of lattices rules out rescaling the rays. -/
theorem exists_equiv_apply_eq_of_repr_nonneg_of_span_int_eq
    (b : Basis ι K V) (b' : Basis κ K V) (h : ∀ l k, 0 ≤ b.repr (b' l) k)
    (h' : ∀ k l, 0 ≤ b'.repr (b k) l)
    (hspan : Submodule.span ℤ (Set.range b') = Submodule.span ℤ (Set.range b)) :
    ∃ e : ι ≃ κ, ∀ k, b' (e k) = b k := by
  -- Only the integer multiples of one need to be distinct. The additive group of
  -- the whole ring need not be torsion-free, as required by `Basis.restrictScalars`.
  have hinj : Function.Injective (fun n : ℤ ↦ n • (1 : K)) := by
    simpa only [zsmul_one] using (Int.cast_strictMono (R := K)).injective
  let L := Submodule.span ℤ (Set.range b)
  let a : Basis ι ℤ L := ofSpanEq (b.linearIndependent.restrict_scalars hinj) rfl
  let a' : Basis κ ℤ L := ofSpanEq (b'.linearIndependent.restrict_scalars hinj) hspan
  obtain ⟨e, he⟩ := exists_equiv_apply_eq_of_repr_nonneg a a'
    (fun l k ↦ (b.repr_nonneg_iff_of_coe_eq a (coe_ofSpanEq _ _) (a' l) k).mpr
      (by simpa [a'] using h l k))
    (fun k l ↦ (b'.repr_nonneg_iff_of_coe_eq a' (coe_ofSpanEq _ _) (a k) l).mpr
      (by simpa [a] using h' k l))
  exact ⟨e, fun k ↦ by simpa [a, a'] using congrArg L.subtype (he k)⟩

/-- **Bases with nonnegative integral coordinates in each other agree up to reindexing.** Let `b`
and `b'` be bases of a module over a ring with a partially ordered additive group. If each
basis has nonnegative integral coordinates in the other, then `b' (e k) = b k` for an
equivalence `e` of the index sets. Without integrality `b'` could rescale `b`. -/
theorem exists_equiv_apply_eq_of_repr_nonneg_of_repr_mem_range_intCast
    (b : Basis ι K V) (b' : Basis κ K V) (h : ∀ l k, 0 ≤ b.repr (b' l) k)
    (h' : ∀ k l, 0 ≤ b'.repr (b k) l) (hi : ∀ l k, b.repr (b' l) k ∈ Set.range Int.cast)
    (hi' : ∀ k l, b'.repr (b k) l ∈ Set.range Int.cast) :
    ∃ e : ι ≃ κ, ∀ k, b' (e k) = b k := by
  have hspan : Submodule.span ℤ (Set.range b') = Submodule.span ℤ (Set.range b) :=
    le_antisymm
      (Submodule.span_le.2 (Set.range_subset_iff.2 fun l ↦
        (b.mem_span_range_iff_forall_repr_mem (A := ℤ) _).2 (by simpa [eq_intCast] using hi l)))
      (Submodule.span_le.2 (Set.range_subset_iff.2 fun k ↦
        (b'.mem_span_range_iff_forall_repr_mem (A := ℤ) _).2 (by simpa [eq_intCast] using hi' k)))
  exact b.exists_equiv_apply_eq_of_repr_nonneg_of_span_int_eq b' h h' hspan

end Module.Basis

variable [Field K] [Module K V]

namespace TauCeti

section Covector


variable [FiniteDimensional K V] [Fintype ι] {a : ι → Dual K V}

omit [FiniteDimensional K V] [Fintype ι] in
/-- A family of covectors which separates points is already separated by its nonzero members. -/
private theorem injective_pi_nonzero (ha : ∀ v, (∀ i, a i v = 0) → v = 0) :
    Function.Injective (LinearMap.pi fun i : {i // a i ≠ 0} ↦ a i) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ha v fun i ↦ ?_
  by_cases hi : a i = 0
  · rw [hi, LinearMap.zero_apply]
  · exact congrFun hv ⟨i, hi⟩

open Classical in
/-- The values `v ↦ (a i v)_i` of the nonzero members of a family of covectors which separates
points and has at most `dim V` nonzero members form a linear isomorphism
`V ≃ K^{i | a i ≠ 0}`. -/
private noncomputable def nonzeroEval (ha : ∀ v, (∀ i, a i v = 0) → v = 0)
    (ha' : Nat.card {i // a i ≠ 0} ≤ finrank K V) :
    V ≃ₗ[K] ({i // a i ≠ 0} → K) :=
  LinearMap.linearEquivOfInjective _ (injective_pi_nonzero ha) <|
    le_antisymm (LinearMap.finrank_le_finrank_of_injective (injective_pi_nonzero ha))
      (by rwa [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card])

private theorem nonzeroEval_apply (ha : ∀ v, (∀ i, a i v = 0) → v = 0)
    (ha' : Nat.card {i // a i ≠ 0} ≤ finrank K V) (v : V) (s : {i // a i ≠ 0}) :
    nonzeroEval ha ha' v s = a s v := by
  rw [nonzeroEval, LinearMap.linearEquivOfInjective_apply, LinearMap.pi_apply]

open Classical in
/-- The vector `v_s` on which the nonzero member `a s` takes the value `1` and every other member
of the family vanishes. -/
private theorem apply_nonzeroEval_symm_single (ha : ∀ v, (∀ i, a i v = 0) → v = 0)
    (ha' : Nat.card {i // a i ≠ 0} ≤ finrank K V) (s : {i // a i ≠ 0}) (i : ι) :
    a i ((nonzeroEval ha ha').symm (Pi.single s 1)) = if i = s then 1 else 0 := by
  classical
  by_cases hi : a i = 0
  · rw [hi, LinearMap.zero_apply, ite_eq_right_iff.2]
    rintro rfl
    exact absurd hi s.property
  · have h := congrFun ((nonzeroEval ha ha').apply_symm_apply (Pi.single s 1)) ⟨i, hi⟩
    rw [nonzeroEval_apply] at h
    rw [h, Pi.single_apply]
    exact if_congr Subtype.ext_iff rfl rfl

open Classical in
/-- The nonzero members of a family of covectors which separates points and has at most `dim V`
nonzero members form a basis of the dual space: the dual basis of the basis `v_s` of `V`. -/
private noncomputable def nonzeroBasis (ha : ∀ v, (∀ i, a i v = 0) → v = 0)
    (ha' : Nat.card {i // a i ≠ 0} ≤ finrank K V) :
    Basis {i // a i ≠ 0} K (Dual K V) :=
  ((Pi.basisFun K _).map (nonzeroEval ha ha').symm).dualBasis

private theorem nonzeroBasis_apply (ha : ∀ v, (∀ i, a i v = 0) → v = 0)
    (ha' : Nat.card {i // a i ≠ 0} ≤ finrank K V) (s : {i // a i ≠ 0}) :
    nonzeroBasis ha ha' s = a s := by
  ext v
  simp [nonzeroBasis, nonzeroEval_apply]

variable [LinearOrder K]

/-- The coordinates of a nonzero member `b l` of a second family in the basis of nonzero members of
`a` are nonnegative if `b l` is a nonnegative combination of the `a i`, and integral if every
integral point of `a` is an integral point of `b`. -/
private theorem nonzeroBasis_repr_nonneg_and_mem_range_intCast [Fintype κ] {b : κ → Dual K V}
    (ha : ∀ v, (∀ i, a i v = 0) → v = 0) (ha' : Nat.card {i // a i ≠ 0} ≤ finrank K V)
    (hb : ∀ v, (∀ j, b j v = 0) → v = 0) (hb' : Nat.card {j // b j ≠ 0} ≤ finrank K V)
    (hab : ∀ j, ∃ t : ι → K, (∀ i, 0 ≤ t i) ∧ b j = ∑ i, t i • a i)
    (hint : ∀ v, (∀ i, a i v ∈ Set.range Int.cast) → ∀ j, b j v ∈ Set.range Int.cast)
    (l : {j // b j ≠ 0}) (s : {i // a i ≠ 0}) :
    0 ≤ (nonzeroBasis ha ha').repr (nonzeroBasis hb hb' l) s ∧
      (nonzeroBasis ha ha').repr (nonzeroBasis hb hb' l) s ∈ Set.range Int.cast := by
  classical
  -- The coordinate along `a s` is the value at `v_s`.
  rw [nonzeroBasis_apply, nonzeroBasis, Basis.dualBasis_repr, Basis.map_apply, Pi.basisFun_apply]
  refine ⟨?_, hint _ (fun i ↦ ?_) l⟩
  · obtain ⟨t, ht, hbt⟩ := hab l
    simpa [hbt, apply_nonzeroEval_symm_single] using ht s
  · rw [apply_nonzeroEval_symm_single]
    split_ifs
    · exact ⟨1, Int.cast_one⟩
    · exact ⟨0, Int.cast_zero⟩

end Covector

/-- **Families of covectors with the same cone and the same integral points agree.** Let `a` and
`b` be two families of covectors on a finite-dimensional vector space `V` over a linearly ordered
field `K`, indexed by finite types of the same cardinality. Suppose that each family separates the
points of `V` and has at most `dim V` nonzero members, that every member of each family is a
nonnegative combination of the members of the other, and that a vector of `V` takes integral values
on every `a i` exactly when it takes integral values on every `b j`. Then `b (e i) = a i` for an
equivalence `e` of the index types.

The bound on the number of nonzero members is needed: the families `(1, 1)` and `(1, 0)` of
covectors on `K` generate the same cone and the same integral points. -/
theorem exists_equiv_apply_eq_of_eq_sum_nonneg_of_mem_range_intCast_iff [LinearOrder K]
    [IsStrictOrderedRing K] [FiniteDimensional K V] [Fintype ι] [Fintype κ] {a : ι → Dual K V}
    {b : κ → Dual K V}
    (hcard : Fintype.card ι = Fintype.card κ) (ha : ∀ v, (∀ i, a i v = 0) → v = 0)
    (hb : ∀ v, (∀ j, b j v = 0) → v = 0) (ha' : Nat.card {i // a i ≠ 0} ≤ finrank K V)
    (hb' : Nat.card {j // b j ≠ 0} ≤ finrank K V)
    (hab : ∀ j, ∃ t : ι → K, (∀ i, 0 ≤ t i) ∧ b j = ∑ i, t i • a i)
    (hba : ∀ i, ∃ t : κ → K, (∀ j, 0 ≤ t j) ∧ a i = ∑ j, t j • b j)
    (hint : ∀ v, (∀ i, a i v ∈ Set.range Int.cast) ↔ ∀ j, b j v ∈ Set.range Int.cast) :
    ∃ e : ι ≃ κ, ∀ i, b (e i) = a i := by
  classical
  -- The nonzero members of each family form a basis of the dual space, in which the conditions
  -- say that the coordinates of either basis in the other are nonnegative integers. So the nonzero
  -- members of the two families are the same vectors.
  have h := nonzeroBasis_repr_nonneg_and_mem_range_intCast ha ha' hb hb' hab fun v ↦ (hint v).1
  have h' := nonzeroBasis_repr_nonneg_and_mem_range_intCast hb hb' ha ha' hba fun v ↦ (hint v).2
  obtain ⟨e₀, he₀⟩ := Basis.exists_equiv_apply_eq_of_repr_nonneg_of_repr_mem_range_intCast
    (nonzeroBasis ha ha') (nonzeroBasis hb hb') (fun l k ↦ (h l k).1) (fun k l ↦ (h' k l).1)
    (fun l k ↦ (h l k).2) (fun k l ↦ (h' k l).2)
  simp only [nonzeroBasis_apply] at he₀
  -- The zero members are matched by cardinality.
  have hzero : Fintype.card {i // ¬a i ≠ 0} = Fintype.card {j // ¬b j ≠ 0} := by
    have h₁ := Fintype.card_subtype_compl fun i ↦ a i ≠ 0
    have h₂ := Fintype.card_subtype_compl fun j ↦ b j ≠ 0
    have h₃ := Fintype.card_congr e₀
    omega
  let e₁ := Fintype.equivOfCardEq hzero
  refine ⟨((Equiv.sumCompl fun i ↦ a i ≠ 0).symm.trans (e₀.sumCongr e₁)).trans
    (Equiv.sumCompl fun j ↦ b j ≠ 0), fun i ↦ ?_⟩
  by_cases hi : a i ≠ 0
  · simp [Equiv.sumCompl_symm_apply_of_pos (p := fun i ↦ a i ≠ 0) hi, he₀]
  · simpa [Equiv.sumCompl_symm_apply_of_neg (p := fun i ↦ a i ≠ 0) hi, not_not.1 hi] using
      (e₁ ⟨i, hi⟩).property

end TauCeti
