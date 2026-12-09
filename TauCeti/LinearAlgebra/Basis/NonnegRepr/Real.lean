/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import TauCeti.LinearAlgebra.Basis.NonnegRepr

/-!
# Real bases and covector families with nonnegative integral coordinates

Two bases of a free `ℤ`-module, each with nonnegative coordinates in the other, consist of the same
vectors (`Module.Basis.exists_equiv_apply_eq_of_repr_nonneg`). Over `ℝ` this fails, since a basis
may be rescaled by positive factors; it holds again when the coordinates are moreover integral
(`Module.Basis.exists_equiv_apply_eq_of_repr_nonneg_of_repr_mem_range_intCast`): then both bases
are `ℤ`-bases of the `ℤ`-span of either.

The second result is the form in which this is used for the weights of a torus action. Let `a` and
`b` be finite families of covectors on a finite-dimensional real vector space `V`, indexed by
types of the same cardinality, each separating the points of `V` and with at most `dim V` nonzero
members. If every member of each family is a nonnegative combination of the members of the other,
so that they generate the same convex cone, and a vector takes integral values on all `a i`
exactly when it takes integral values on all `b j`, then the two families agree after reindexing
(`TauCeti.exists_equiv_apply_eq_of_eq_sum_nonneg_of_mem_range_intCast_iff`). The nonzero members
of each family form a basis of the dual space, and the integrality condition says that the
coordinates of either basis in the other are integers. The bound on the number of nonzero members
is needed: the families `(1, 1)` and `(1, 0)` of covectors on `ℝ` generate the same cone and the
same integral points.

For the weights of a compact torus acting linearly and symplectically on a vector space, the cone
is the local cone of the moment map and the integral points are the period lattice of the torus,
so this determines the weights from these two data.
-/

public section

open Module

variable {ι κ V : Type*} [AddCommGroup V] [Module ℝ V]

namespace Module.Basis

/-- The coordinates, in the `ℤ`-basis `Basis.span` of the `ℤ`-span of a real basis `b`, of a
vector of that span are its real coordinates in `b`. -/
private theorem cast_repr_span [Finite ι] (b : Basis ι ℝ V)
    (x : Submodule.span ℤ (Set.range b)) (k : ι) :
    ((Basis.span (b.linearIndependent.restrict_scalars' ℤ)).repr x k : ℝ) = b.repr x k := by
  have := Fintype.ofFinite ι
  set bZ := Basis.span (b.linearIndependent.restrict_scalars' ℤ)
  have hx : (x : V) = ∑ i, ((bZ.repr x i : ℤ) : ℝ) • b i := by
    conv_lhs => rw [← bZ.sum_repr x]
    simp only [Submodule.coe_sum, Submodule.coe_smul, bZ, Basis.coe_span_apply,
      Int.cast_smul_eq_zsmul]
  rw [hx, b.repr_sum_self]

/-- A vector with integral coordinates in a real basis `c` lies in the `ℤ`-span of `c`. -/
private theorem mem_span_int_of_repr_mem_range_intCast [Finite ι] (c : Basis ι ℝ V) {v : V}
    (hc : ∀ k, c.repr v k ∈ Set.range Int.cast) : v ∈ Submodule.span ℤ (Set.range c) := by
  have := Fintype.ofFinite ι
  choose m hm using hc
  rw [← c.sum_repr v]
  refine Submodule.sum_mem _ fun k _ ↦ ?_
  rw [← hm k, Int.cast_smul_eq_zsmul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self k))

/-- **Real bases with nonnegative integral coordinates in each other agree up to reindexing.** If
every vector of the real basis `b` has nonnegative integral coordinates in the basis `b'`, and
every vector of `b'` has nonnegative integral coordinates in `b`, then `b' (e k) = b k` for an
equivalence `e` of the index sets. Without integrality `b'` could rescale `b`. -/
theorem exists_equiv_apply_eq_of_repr_nonneg_of_repr_mem_range_intCast [Finite ι] [Finite κ]
    (b : Basis ι ℝ V) (b' : Basis κ ℝ V) (h : ∀ l k, 0 ≤ b.repr (b' l) k)
    (h' : ∀ k l, 0 ≤ b'.repr (b k) l) (hi : ∀ l k, b.repr (b' l) k ∈ Set.range Int.cast)
    (hi' : ∀ k l, b'.repr (b k) l ∈ Set.range Int.cast) :
    ∃ e : ι ≃ κ, ∀ k, b' (e k) = b k := by
  classical
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  have hspan : Submodule.span ℤ (Set.range b') = Submodule.span ℤ (Set.range b) :=
    le_antisymm
      (Submodule.span_le.2 (Set.range_subset_iff.2 fun l ↦
        mem_span_int_of_repr_mem_range_intCast b (hi l)))
      (Submodule.span_le.2 (Set.range_subset_iff.2 fun k ↦
        mem_span_int_of_repr_mem_range_intCast b' (hi' k)))
  set bZ := Basis.span (b.linearIndependent.restrict_scalars' ℤ)
  set bZ' := (Basis.span (b'.linearIndependent.restrict_scalars' ℤ)).map
    (LinearEquiv.ofEq _ _ hspan)
  have hbZ' (l : κ) : (bZ' l : V) = b' l := by simp [bZ']
  have hbZ (k : ι) : (bZ k : V) = b k := Basis.coe_span_apply _ k
  -- The `ℤ`-coordinates are the real ones, hence nonnegative.
  have hrepr (l : κ) (k : ι) : (bZ.repr (bZ' l) k : ℝ) = b.repr (b' l) k := by
    rw [cast_repr_span, hbZ']
  have hrepr' (k : ι) (l : κ) : (bZ'.repr (bZ k) l : ℝ) = b'.repr (b k) l := by
    have h1 := cast_repr_span b' ((LinearEquiv.ofEq _ _ hspan).symm (bZ k)) l
    simp only [bZ', Basis.map_repr, LinearEquiv.trans_apply] at h1 ⊢
    rw [h1]
    exact congrArg (fun v ↦ b'.repr v l) (hbZ k)
  obtain ⟨e, he⟩ := exists_equiv_apply_eq_of_repr_nonneg bZ bZ'
    (fun l k ↦ by exact_mod_cast (hrepr l k).symm ▸ h l k)
    (fun k l ↦ by exact_mod_cast (hrepr' k l).symm ▸ h' k l)
  exact ⟨e, fun k ↦ by rw [← hbZ', he, hbZ]⟩

end Module.Basis

namespace TauCeti

section Covector


variable [FiniteDimensional ℝ V] [Fintype ι] {a : ι → Dual ℝ V}

open Classical in
/-- The values `v ↦ (a i v)_i` of the nonzero members of a family of covectors which separates
points and has at most `dim V` nonzero members form a linear isomorphism
`V ≃ ℝ^{i | a i ≠ 0}`. -/
private noncomputable def nonzeroEval (ha : ∀ v, (∀ i, a i v = 0) → v = 0)
    (ha' : Nat.card {i // a i ≠ 0} ≤ finrank ℝ V) :
    V ≃ₗ[ℝ] ({i // a i ≠ 0} → ℝ) := by
  classical
  have hinj : Function.Injective (LinearMap.pi fun i : {i // a i ≠ 0} ↦ a i) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ha v fun i ↦ ?_
    by_cases hi : a i = 0
    · rw [hi, LinearMap.zero_apply]
    · exact congrFun hv ⟨i, hi⟩
  refine LinearMap.linearEquivOfInjective _ hinj (le_antisymm ?_ ?_)
  · exact LinearMap.finrank_le_finrank_of_injective hinj
  · rw [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card]
    exact ha'

private theorem nonzeroEval_apply (ha : ∀ v, (∀ i, a i v = 0) → v = 0)
    (ha' : Nat.card {i // a i ≠ 0} ≤ finrank ℝ V) (v : V) (s : {i // a i ≠ 0}) :
    nonzeroEval ha ha' v s = a s v :=
  rfl

open Classical in
/-- The vector `v_s` on which the nonzero member `a s` takes the value `1` and every other member
of the family vanishes. -/
private theorem apply_nonzeroEval_symm_single (ha : ∀ v, (∀ i, a i v = 0) → v = 0)
    (ha' : Nat.card {i // a i ≠ 0} ≤ finrank ℝ V) (s : {i // a i ≠ 0}) (i : ι) :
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
nonzero members form a basis of the dual space. -/
private noncomputable def nonzeroBasis (ha : ∀ v, (∀ i, a i v = 0) → v = 0)
    (ha' : Nat.card {i // a i ≠ 0} ≤ finrank ℝ V) :
    Basis {i // a i ≠ 0} ℝ (Dual ℝ V) := by
  classical
  refine basisOfLinearIndependentOfCardEqFinrank' (fun s : {i // a i ≠ 0} ↦ a s) ?_ ?_
  · refine Fintype.linearIndependent_iff.2 fun c hc s ↦ ?_
    have h := congrArg (fun φ : Dual ℝ V ↦ φ ((nonzeroEval ha ha').symm (Pi.single s 1))) hc
    simp only [LinearMap.sum_apply, LinearMap.smul_apply,
      apply_nonzeroEval_symm_single, smul_eq_mul, mul_ite, mul_one, mul_zero,
      LinearMap.zero_apply, Subtype.coe_inj, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    exact h
  · rw [Subspace.dual_finrank_eq, ← Module.finrank_fintype_fun_eq_card (R := ℝ),
      (nonzeroEval ha ha').finrank_eq]

private theorem nonzeroBasis_apply (ha : ∀ v, (∀ i, a i v = 0) → v = 0)
    (ha' : Nat.card {i // a i ≠ 0} ≤ finrank ℝ V) (s : {i // a i ≠ 0}) :
    nonzeroBasis ha ha' s = a s := by
  simp [nonzeroBasis]

open Classical in
/-- The coordinates of a covector `φ` in the basis of nonzero members are its values on the
vectors `v_s`. -/
private theorem nonzeroBasis_repr (ha : ∀ v, (∀ i, a i v = 0) → v = 0)
    (ha' : Nat.card {i // a i ≠ 0} ≤ finrank ℝ V) (φ : Dual ℝ V)
    (s : {i // a i ≠ 0}) :
    (nonzeroBasis ha ha').repr φ s = φ ((nonzeroEval ha ha').symm (Pi.single s 1)) := by
  classical
  conv_rhs => rw [← (nonzeroBasis ha ha').sum_repr φ]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, nonzeroBasis_apply,
    apply_nonzeroEval_symm_single, smul_eq_mul, mul_ite, mul_one, mul_zero, Subtype.coe_inj,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The coordinates of a member `b j` of a second family in the basis of nonzero members of `a`
are nonnegative if `b j` is a nonnegative combination of the `a i`, and integral if every integral
point of `a` is an integral point of `b`. -/
private theorem nonzeroBasis_repr_nonneg_and_mem_range_intCast {b : κ → Dual ℝ V}
    (ha : ∀ v, (∀ i, a i v = 0) → v = 0) (ha' : Nat.card {i // a i ≠ 0} ≤ finrank ℝ V)
    (hab : ∀ j, ∃ t : ι → ℝ, (∀ i, 0 ≤ t i) ∧ b j = ∑ i, t i • a i)
    (hint : ∀ v, (∀ i, a i v ∈ Set.range Int.cast) → ∀ j, b j v ∈ Set.range Int.cast)
    (j : κ) (s : {i // a i ≠ 0}) :
    0 ≤ (nonzeroBasis ha ha').repr (b j) s ∧
      (nonzeroBasis ha ha').repr (b j) s ∈ Set.range Int.cast := by
  classical
  rw [nonzeroBasis_repr]
  refine ⟨?_, hint _ (fun i ↦ ?_) j⟩
  · obtain ⟨t, ht, hbt⟩ := hab j
    rw [hbt]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, apply_nonzeroEval_symm_single,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact ht s
  · rw [apply_nonzeroEval_symm_single]
    split_ifs
    · exact ⟨1, Int.cast_one⟩
    · exact ⟨0, Int.cast_zero⟩

end Covector

/-- **Families of covectors with the same cone and the same integral points agree.** Let `a` and
`b` be two families of covectors on a finite-dimensional real vector space `V`, indexed by finite
types of the same cardinality. Suppose that each family separates the points of `V` and has at
most `dim V` nonzero members, that every member of each family is a nonnegative combination of
the members of the other, and that a vector of `V` takes integral values on every `a i` exactly
when it takes integral values on every `b j`. Then `b (e i) = a i` for an equivalence `e` of the
index types.

The nonzero members of each family form a basis of the dual space, on which the conditions say that
the coordinates of either basis in the other are nonnegative integers
(`Module.Basis.exists_equiv_apply_eq_of_repr_nonneg_of_repr_mem_range_intCast`); the zero members
are matched by cardinality. The bound on the number of nonzero members is needed: the families
`(1, 1)` and `(1, 0)` of covectors on `ℝ` generate the same cone and the same integral points. -/
theorem exists_equiv_apply_eq_of_eq_sum_nonneg_of_mem_range_intCast_iff [FiniteDimensional ℝ V]
    [Fintype ι] [Fintype κ] {a : ι → Dual ℝ V} {b : κ → Dual ℝ V}
    (hcard : Fintype.card ι = Fintype.card κ) (ha : ∀ v, (∀ i, a i v = 0) → v = 0)
    (hb : ∀ v, (∀ j, b j v = 0) → v = 0) (ha' : Nat.card {i // a i ≠ 0} ≤ finrank ℝ V)
    (hb' : Nat.card {j // b j ≠ 0} ≤ finrank ℝ V)
    (hab : ∀ j, ∃ t : ι → ℝ, (∀ i, 0 ≤ t i) ∧ b j = ∑ i, t i • a i)
    (hba : ∀ i, ∃ t : κ → ℝ, (∀ j, 0 ≤ t j) ∧ a i = ∑ j, t j • b j)
    (hint : ∀ v, (∀ i, a i v ∈ Set.range Int.cast) ↔ ∀ j, b j v ∈ Set.range Int.cast) :
    ∃ e : ι ≃ κ, ∀ i, b (e i) = a i := by
  classical
  -- The nonzero members of the two families are the same vectors.
  obtain ⟨e₀, he₀⟩ := Basis.exists_equiv_apply_eq_of_repr_nonneg_of_repr_mem_range_intCast
    (nonzeroBasis ha ha') (nonzeroBasis hb hb')
    (fun l k ↦ by
      simpa only [nonzeroBasis_apply] using (nonzeroBasis_repr_nonneg_and_mem_range_intCast
        ha ha' hab (fun v ↦ (hint v).1) l k).1)
    (fun k l ↦ by
      simpa only [nonzeroBasis_apply] using (nonzeroBasis_repr_nonneg_and_mem_range_intCast
        hb hb' hba (fun v ↦ (hint v).2) k l).1)
    (fun l k ↦ by
      simpa only [nonzeroBasis_apply] using (nonzeroBasis_repr_nonneg_and_mem_range_intCast
        ha ha' hab (fun v ↦ (hint v).1) l k).2)
    (fun k l ↦ by
      simpa only [nonzeroBasis_apply] using (nonzeroBasis_repr_nonneg_and_mem_range_intCast
        hb hb' hba (fun v ↦ (hint v).2) k l).2)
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
  · rw [Equiv.trans_apply, Equiv.trans_apply,
      Equiv.sumCompl_symm_apply_of_pos (p := fun i ↦ a i ≠ 0) hi, Equiv.sumCongr_apply,
      Sum.map_inl, Equiv.sumCompl_apply_inl]
    exact he₀ _
  · rw [Equiv.trans_apply, Equiv.trans_apply,
      Equiv.sumCompl_symm_apply_of_neg (p := fun i ↦ a i ≠ 0) hi, Equiv.sumCongr_apply,
      Sum.map_inr, Equiv.sumCompl_apply_inr, not_not.1 (e₁ ⟨i, hi⟩).property,
      not_not.1 hi]

end TauCeti
