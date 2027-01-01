/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GeneratingVector.Braid
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.GroupTheory.GeneratingVector.SurfaceKernel

/-!
# Quotients of an action

Let `G` act on a compact Riemann surface `X` with generating vector `v` of signature
`σ = (h; m₁, …, m_r)`, and let `q : G →* H` be surjective with kernel `N`. Then `H = G / N` acts on
the intermediate quotient `X / N`, with the same quotient `X / G`, and its generating vector is
obtained from `v` as follows (Broughton, §2). The handle entries are `q (a_i)`, `q (b_i)`, and the
branch entries are the images `q (c_j)`, where a branch point whose image `q (c_j)` is trivial is no
longer a branch point and is deleted, and where the period `m_j` is replaced by the exact order of
`q (c_j)`.

The remaining branch entries need not have nondecreasing orders, and a generating vector lists its
periods in nondecreasing order. Permuting the entries plainly would break the product relation; they
are sorted instead by the Hurwitz action of a braid (`TauCeti.BranchTuple.hurwitzAction`), which
preserves the ordered product and the generated subgroup and moves the orders along the strands of
the braid. Different sorting braids may give different vectors, but all of them are braid
equivalent, so the quotient is well defined as a braid class.

Nothing here uses hyperbolicity: the construction applies to spherical and Euclidean signatures as
well. Only the realization by an action on a surface of genus at least two requires a hyperbolic
signature.

## Main definitions

* `TauCeti.GenVector.quotientSignature q v`: the signature of the quotient, with the same quotient
  genus and, as periods, the sorted orders of the nontrivial images `q (c_j)`.
* `TauCeti.GenVector.quotientBranchTuple q v`: the nontrivial images `q (c_j)`, in their original
  order.
* `TauCeti.GenVector.quotient q hq v β hβ`: the generating vector of the quotient, for a braid `β`
  sorting the nontrivial images by Hurwitz moves.
* `TauCeti.GenVector.quotientBraidClass q hq v`: the braid class of the quotient.

## Main results

* `TauCeti.GenVector.product_quotientBranchTuple`,
  `TauCeti.GenVector.generated_quotientBranchTuple`: deleting the trivial images keeps the ordered
  product and the generated subgroup of the projected branch entries.
* `TauCeti.GenVector.exists_orderOf_hurwitzAction_quotientBranchTuple_eq`: some braid sorts the
  nontrivial images into the order of the periods of the quotient signature.
* `TauCeti.GenVector.braidEquiv_quotient`, `TauCeti.GenVector.braidClass_quotient`: all sorting
  braids give braid equivalent quotients.
* `TauCeti.GenVector.quotientSignature_eq_of_braidEquiv`: the quotient signature is an invariant of
  the braid class, and in particular of the class up to simultaneous conjugation.
* `TauCeti.GenVector.quotientSignature_of_injective`: along an injective homomorphism the quotient
  signature is the signature itself.
* `TauCeti.GenVector.r_quotientSignature_eq_zero_iff`: the quotient is unramified exactly when every
  branch entry lies in the kernel.

## References

* S. A. Broughton, *Classifying finite group actions on surfaces of low genus*, J. Pure Appl.
  Algebra 69 (1991), §2.
* T. Breuer, *Characters and Automorphism Groups of Compact Riemann Surfaces*, LMS Lecture Note
  Series 280, Cambridge University Press, 2000, §3.3 and Lemma 3.3.
-/

public section

open scoped commutatorElement

namespace TauCeti

namespace GenVector

open BraidGroup BranchTuple

variable {G H K : Type*} [Group G] [Group H] [Group K] {σ : Signature}

/-! ### The quotient signature -/

/-- The order of a nontrivial image of a branch entry is at least `2`: it is not `1`, and it divides
the period `m_j ≥ 2`, so it is positive. -/
theorem two_le_orderOf_apply_c (q : G →* H) (v : GenVector G σ) {j : Fin σ.r}
    (hj : q (v.c j) ≠ 1) : 2 ≤ orderOf (q (v.c j)) := by
  have hdvd : orderOf (q (v.c j)) ∣ σ.m j := v.orderOf_c j ▸ orderOf_map_dvd q (v.c j)
  have h0 := Nat.pos_of_dvd_of_pos hdvd (by have := σ.two_le j; omega)
  have h1 : orderOf (q (v.c j)) ≠ 1 := by rwa [Ne, orderOf_eq_one_iff]
  omega

/-- The **signature of the quotient** of `v` along `q`: the quotient genus of `σ`, and as periods
the orders of the images `q (c_j)` different from `1`, sorted into nondecreasing order. A branch
entry mapped to `1` is deleted. -/
noncomputable def quotientSignature (q : G →* H) (v : GenVector G σ) : Signature :=
  Signature.ofList σ.h ((List.ofFn fun j ↦ orderOf (q (v.c j))).filter (· ≠ 1)) fun x hx ↦ by
    obtain ⟨hx, h1⟩ := List.mem_filter.1 hx
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
    exact v.two_le_orderOf_apply_c q fun h ↦ by simp [h] at h1

private theorem quotientSignature_eq_ofList (q : G →* H) (v : GenVector G σ) :
    ∃ hl, v.quotientSignature q = Signature.ofList σ.h
      ((List.ofFn fun j ↦ orderOf (q (v.c j))).filter (· ≠ 1)) hl :=
  ⟨_, (rfl)⟩

/-- **The characterization of the quotient signature**: a signature is the quotient signature of
`v` along `q` exactly when it has the quotient genus of `σ` and its periods are the orders of the
images `q (c_j)` different from `1`, in some order. -/
theorem eq_quotientSignature_iff (q : G →* H) (v : GenVector G σ) {τ : Signature} :
    τ = v.quotientSignature q ↔
      τ.h = σ.h ∧ τ.periods.Perm ((List.ofFn fun j ↦ orderOf (q (v.c j))).filter (· ≠ 1)) := by
  obtain ⟨_, h⟩ := quotientSignature_eq_ofList q v
  rw [h, Signature.eq_ofList_iff]

/-- The quotient keeps the quotient genus. -/
@[simp]
theorem h_quotientSignature (q : G →* H) (v : GenVector G σ) :
    (v.quotientSignature q).h = σ.h :=
  ((eq_quotientSignature_iff q v).1 rfl).1

/-- The periods of the quotient signature are the sorted orders of the nontrivial images of the
branch entries. -/
@[simp]
theorem periods_quotientSignature (q : G →* H) (v : GenVector G σ) :
    (v.quotientSignature q).periods =
      ((List.ofFn fun j ↦ orderOf (q (v.c j))).filter (· ≠ 1)).mergeSort (· ≤ ·) := by
  obtain ⟨_, h⟩ := quotientSignature_eq_ofList q v
  rw [h, Signature.periods_ofList]

/-- The quotient has one branch point for each branch entry with nontrivial image. -/
theorem r_quotientSignature (q : G →* H) (v : GenVector G σ) :
    (v.quotientSignature q).r = ((List.ofFn fun j ↦ orderOf (q (v.c j))).filter (· ≠ 1)).length :=
  by rw [← Signature.length_periods, periods_quotientSignature, List.length_mergeSort]

/-- The quotient has at most as many branch points as `σ`. -/
theorem r_quotientSignature_le (q : G →* H) (v : GenVector G σ) :
    (v.quotientSignature q).r ≤ σ.r := by
  rw [r_quotientSignature]
  exact (List.length_filter_le _ _).trans (List.length_ofFn ..).le

/-- **The quotient is unramified exactly when every branch entry lies in the kernel.** -/
theorem r_quotientSignature_eq_zero_iff (q : G →* H) (v : GenVector G σ) :
    (v.quotientSignature q).r = 0 ↔ ∀ j, q (v.c j) = 1 := by
  simp [r_quotientSignature, List.filter_eq_nil_iff, List.mem_ofFn]

/-- **Along an injective homomorphism the quotient signature is `σ` itself**: no branch entry is
deleted and no order changes. -/
theorem quotientSignature_of_injective {q : G →* H} (hq : Function.Injective q)
    (v : GenVector G σ) : v.quotientSignature q = σ := by
  rw [eq_comm, eq_quotientSignature_iff]
  refine ⟨rfl, List.Perm.of_eq ?_⟩
  have hm : (fun j ↦ orderOf (q (v.c j))) = σ.m := funext fun j ↦ by
    rw [orderOf_injective q hq, v.orderOf_c]
  rw [hm, List.filter_eq_self.2 fun x hx ↦ ?_, Signature.periods_def]
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
  have := σ.two_le j
  simp only [ne_eq, decide_eq_true_eq]
  omega

/-- If the orders of the images of the branch entries of `w` are those of `v` up to a permutation of
the positions, then the two quotient signatures agree. -/
private theorem quotientSignature_eq_of_orderOf_eq (q : G →* H) {v w : GenVector G σ}
    (π : Equiv.Perm (Fin σ.r)) (h : ∀ j, orderOf (q (w.c j)) = orderOf (q (v.c (π j)))) :
    w.quotientSignature q = v.quotientSignature q := by
  rw [eq_quotientSignature_iff, h_quotientSignature, periods_quotientSignature]
  refine ⟨rfl, (List.mergeSort_perm _ _).trans (List.Perm.filter _ ?_)⟩
  rw [funext h]
  exact Equiv.Perm.ofFn_comp_perm π fun j ↦ orderOf (q (v.c j))

/-- Simultaneous conjugation does not change the quotient signature. -/
@[simp]
theorem quotientSignature_smul (q : G →* H) (g : G) (v : GenVector G σ) :
    (g • v).quotientSignature q = v.quotientSignature q :=
  quotientSignature_eq_of_orderOf_eq q 1 fun j ↦ by
    rw [smul_c, Equiv.Perm.one_apply]
    exact (q.map_isConj (isConj_iff.2 ⟨g, rfl⟩)).orderOf_eq.symm

/-- Moving the branch entries by a braid does not change the quotient signature. -/
@[simp]
theorem quotientSignature_hurwitz (q : G →* H) (β : BraidGroup σ.r) (v : GenVector G σ)
    (hβ : ∀ j, σ.m ((permHom σ.r β)⁻¹ j) = σ.m j) :
    (v.hurwitz β hβ).quotientSignature q = v.quotientSignature q :=
  quotientSignature_eq_of_orderOf_eq q (permHom σ.r β)⁻¹ fun j ↦ by
    rw [hurwitz_c, (q.map_isConj (isConj_hurwitzAction_apply β v.c j)).orderOf_eq]

/-- **The quotient signature is an invariant of the braid class.** In particular it depends only on
the class of the vector up to simultaneous conjugation. -/
theorem quotientSignature_eq_of_braidEquiv (q : G →* H) {v w : GenVector G σ}
    (h : BraidEquiv v w) : v.quotientSignature q = w.quotientSignature q := by
  obtain ⟨β, hβ, g, h⟩ := braidEquiv_iff_exists_hurwitz.1 h
  rw [← quotientSignature_hurwitz q β v hβ, h, quotientSignature_smul]

/-- The quotient signature along `q` of the transport of `v` along an isomorphism `e` is the
quotient signature of `v` along `q ∘ e`. -/
@[simp]
theorem quotientSignature_map (q : K →* H) (e : G ≃* K) (v : GenVector G σ) :
    (v.map e).quotientSignature q = v.quotientSignature (q.comp e.toMonoidHom) :=
  Signature.ext (by simp) (by simp [map_c])

/-! ### The branch entries of the quotient -/

/-- The nontrivial images of the branch entries, as a list: the images `q (c_j)` in their original
order, with those of order `1` deleted. -/
private noncomputable abbrev quotientBranchList (q : G →* H) (v : GenVector G σ) : List H :=
  (List.ofFn fun j ↦ q (v.c j)).filter fun x ↦ orderOf x ≠ 1

private theorem map_orderOf_quotientBranchList (q : G →* H) (v : GenVector G σ) :
    (quotientBranchList q v).map orderOf =
      (List.ofFn fun j ↦ orderOf (q (v.c j))).filter (· ≠ 1) := by
  have h : (List.ofFn fun j ↦ orderOf (q (v.c j))) = (List.ofFn fun j ↦ q (v.c j)).map orderOf := by
    rw [List.map_ofFn]
    rfl
  rw [h, List.filter_map]
  rfl

private theorem length_quotientBranchList (q : G →* H) (v : GenVector G σ) :
    (quotientBranchList q v).length = (v.quotientSignature q).r := by
  rw [r_quotientSignature, ← map_orderOf_quotientBranchList, List.length_map]

/-- The branch entries of the quotient before sorting: the images `q (c_j)` different from `1`, in
their original order. Their orders are the periods of `TauCeti.GenVector.quotientSignature q v`
up to order; a braid sorting them gives the generating vector `TauCeti.GenVector.quotient`. -/
noncomputable def quotientBranchTuple (q : G →* H) (v : GenVector G σ) :
    BranchTuple (v.quotientSignature q).r H :=
  fun j ↦ (quotientBranchList q v)[(j : ℕ)]'(j.isLt.trans_eq (length_quotientBranchList q v).symm)

/-- **The characterization of the unsorted branch entries of the quotient**: they list the images
`q (c_j)` of order different from `1`, that is, the nontrivial ones, in their original order. -/
theorem ofFn_quotientBranchTuple (q : G →* H) (v : GenVector G σ) :
    List.ofFn (v.quotientBranchTuple q) =
      (List.ofFn fun j ↦ q (v.c j)).filter fun x ↦ orderOf x ≠ 1 := by
  rw [List.ofFn_congr (length_quotientBranchList q v).symm]
  exact List.ofFn_getElem

/-- The unsorted branch entries of the quotient are the nontrivial images of the branch entries. -/
@[simp]
theorem range_quotientBranchTuple (q : G →* H) (v : GenVector G σ) :
    Set.range (v.quotientBranchTuple q) = Set.range (fun j ↦ q (v.c j)) \ {1} := by
  ext x
  rw [← List.mem_ofFn', ofFn_quotientBranchTuple, List.mem_filter, List.mem_ofFn', Set.mem_sdiff,
    Set.mem_singleton_iff, decide_eq_true_iff, Ne, orderOf_eq_one_iff]

/-- The orders of the unsorted branch entries of the quotient, in order, are the orders of the
nontrivial images of the branch entries. -/
theorem ofFn_orderOf_quotientBranchTuple (q : G →* H) (v : GenVector G σ) :
    (List.ofFn fun j ↦ orderOf (v.quotientBranchTuple q j)) =
      (List.ofFn fun j ↦ orderOf (q (v.c j))).filter (· ≠ 1) := by
  rw [← map_orderOf_quotientBranchList, quotientBranchList, ← ofFn_quotientBranchTuple,
    List.map_ofFn]
  rfl

/-- **Deleting the trivial images keeps the product**: the ordered product of the unsorted branch
entries of the quotient is the image of the ordered product of the branch entries. -/
@[simp]
theorem product_quotientBranchTuple (q : G →* H) (v : GenVector G σ) :
    product (v.quotientBranchTuple q) = q (product v.c) := by
  classical
  rw [product_def, ofFn_quotientBranchTuple, product_def, map_list_prod, List.map_ofFn,
    ← List.prod_filter_bne_one (List.ofFn (q ∘ v.c))]
  congr 1
  exact List.filter_congr fun x _ ↦ by by_cases hx : x = 1 <;> simp [hx, orderOf_eq_one_iff]

/-- **Deleting the trivial images keeps the generated subgroup**: the unsorted branch entries of the
quotient generate the image of the subgroup generated by the branch entries. -/
@[simp]
theorem generated_quotientBranchTuple (q : G →* H) (v : GenVector G σ) :
    generated (v.quotientBranchTuple q) = (generated v.c).map q := by
  rw [generated_def, range_quotientBranchTuple, Subgroup.closure_sdiff_one, generated_def,
    MonoidHom.map_closure, ← Set.range_comp]
  rfl

/-- **Some braid sorts the branch entries of the quotient.** For some braid `β`, the Hurwitz action
of `β` puts the nontrivial images of the branch entries in the order of the periods of the quotient
signature. -/
theorem exists_orderOf_hurwitzAction_quotientBranchTuple_eq (q : G →* H) (v : GenVector G σ) :
    ∃ β : BraidGroup (v.quotientSignature q).r,
      ∀ j, orderOf (hurwitzAction β (v.quotientBranchTuple q) j) = (v.quotientSignature q).m j := by
  set f : Fin (v.quotientSignature q).r → ℕ := fun j ↦ orderOf (v.quotientBranchTuple q j)
  -- The periods of the quotient signature are the orders sorted by `Tuple.sort`.
  have hm : (v.quotientSignature q).m = f ∘ Tuple.sort f := by
    apply List.ofFn_injective
    rw [← Signature.periods_def, periods_quotientSignature]
    refine List.Perm.eq_of_sortedLE List.sortedLE_mergeSort
      (List.sortedLE_ofFn_iff.2 (Tuple.monotone_sort f)) ((List.mergeSort_perm _ _).trans ?_)
    rw [← ofFn_orderOf_quotientBranchTuple]
    exact (Equiv.Perm.ofFn_comp_perm _ f).symm
  obtain ⟨β, hβ⟩ := permHom_surjective _ (Tuple.sort f)⁻¹
  refine ⟨β, fun j ↦ ?_⟩
  rw [← (isConj_hurwitzAction_apply β _ j).orderOf_eq, hβ, inv_inv, hm]
  rfl

/-! ### The generating vector of the quotient -/

/-- The **generating vector of the quotient** of `v` along a surjective homomorphism `q`: the handle
entries `q (a_i)`, `q (b_i)`, and the nontrivial images `q (c_j)` of the branch entries, sorted by
the Hurwitz action of a braid `β` into the order of the periods of the quotient signature. Such a
braid exists by `TauCeti.GenVector.exists_orderOf_hurwitzAction_quotientBranchTuple_eq`, and all of
them give braid equivalent vectors (`TauCeti.GenVector.braidEquiv_quotient`). -/
noncomputable def quotient (q : G →* H) (hq : Function.Surjective q) (v : GenVector G σ)
    (β : BraidGroup (v.quotientSignature q).r)
    (hβ : ∀ j, orderOf (hurwitzAction β (v.quotientBranchTuple q) j) =
      (v.quotientSignature q).m j) :
    GenVector H (v.quotientSignature q) where
  a i := q (v.a (i.cast (v.h_quotientSignature q)))
  b i := q (v.b (i.cast (v.h_quotientSignature q)))
  c := hurwitzAction β (v.quotientBranchTuple q)
  rel := by
    rw [← List.ofFn_congr (v.h_quotientSignature q).symm fun i ↦ ⁅q (v.a i), q (v.b i)⁆,
      ← product_def (hurwitzAction β _), product_hurwitzAction, product_quotientBranchTuple,
      product_def]
    simpa [map_list_prod, List.map_ofFn, Function.comp_def, map_commutatorElement] using
      congrArg q v.rel
  orderOf_c := hβ
  closure_eq_top := by
    -- The image `q x` of each generator `x` of `G` lies in the subgroup generated by the entries.
    rw [eq_top_iff, ← Subgroup.map_top_of_surjective q hq, ← v.closure_eq_top,
      MonoidHom.map_closure, Subgroup.closure_le]
    rintro _ ⟨x, (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨j, rfl⟩, rfl⟩
    · exact Subgroup.subset_closure (.inl (.inl ⟨i.cast (v.h_quotientSignature q).symm, rfl⟩))
    · exact Subgroup.subset_closure (.inl (.inr ⟨i.cast (v.h_quotientSignature q).symm, rfl⟩))
    · have : q (v.c j) ∈ generated (hurwitzAction β (v.quotientBranchTuple q)) := by
        rw [generated_hurwitzAction, generated_quotientBranchTuple]
        exact Subgroup.mem_map_of_mem q (apply_mem_generated v.c j)
      rw [generated_def] at this
      exact Subgroup.closure_mono Set.subset_union_right this

section quotient

variable (q : G →* H) (hq : Function.Surjective q) (v : GenVector G σ)
  {β : BraidGroup (v.quotientSignature q).r}
  (hβ : ∀ j, orderOf (hurwitzAction β (v.quotientBranchTuple q) j) = (v.quotientSignature q).m j)

@[simp]
theorem quotient_a (i : Fin (v.quotientSignature q).h) :
    (v.quotient q hq β hβ).a i = q (v.a (i.cast (v.h_quotientSignature q))) := (rfl)

@[simp]
theorem quotient_b (i : Fin (v.quotientSignature q).h) :
    (v.quotient q hq β hβ).b i = q (v.b (i.cast (v.h_quotientSignature q))) := (rfl)

@[simp]
theorem quotient_c : (v.quotient q hq β hβ).c = hurwitzAction β (v.quotientBranchTuple q) := (rfl)

/-- **All sorting braids give braid equivalent quotients.** -/
theorem braidEquiv_quotient {β' : BraidGroup (v.quotientSignature q).r}
    (hβ' : ∀ j, orderOf (hurwitzAction β' (v.quotientBranchTuple q) j) =
      (v.quotientSignature q).m j) :
    BraidEquiv (v.quotient q hq β hβ) (v.quotient q hq β' hβ') := by
  refine braidEquiv_iff.2 ⟨β' * β⁻¹, 1, ?_, ?_, ?_⟩
  · rw [quotient_c, quotient_c, map_one, one_smul, map_mul, Equiv.Perm.mul_apply, map_inv,
      Equiv.Perm.inv_def, Equiv.symm_apply_apply]
  · rw [map_one, one_smul]
    rfl
  · rw [map_one, one_smul]
    rfl

/-- The **braid class of the quotient** of `v` along a surjective homomorphism `q`: the braid class
of `TauCeti.GenVector.quotient q hq v β hβ` for any sorting braid `β`
(`TauCeti.GenVector.braidClass_quotient`). -/
noncomputable def quotientBraidClass : Quotient (braidSetoid H (v.quotientSignature q)) :=
  have hβ := v.exists_orderOf_hurwitzAction_quotientBranchTuple_eq q
  (v.quotient q hq hβ.choose hβ.choose_spec).braidClass

/-- The quotient along any sorting braid lies in the braid class of the quotient. -/
@[simp]
theorem braidClass_quotient : (v.quotient q hq β hβ).braidClass = v.quotientBraidClass q hq :=
  braidClass_eq_braidClass_iff.2 (braidEquiv_quotient q hq v hβ _)

end quotient

/-! ### Examples -/

/-- Projecting to the trivial group deletes every branch point. -/
example (v : GenVector G σ) : (v.quotientSignature (1 : G →* Unit)).r = 0 :=
  (r_quotientSignature_eq_zero_iff _ v).2 fun _ ↦ rfl

/-- The preimage of a subgroup of a finite group under a surface-kernel epimorphism has finite
index in the signature group. For a hyperbolic signature this preimage is the Fuchsian group
uniformizing the intermediate quotient. -/
example [Finite G] (φ : SurfaceKernelHom G σ) (N : Subgroup G) : (N.comap φ.val).FiniteIndex :=
  inferInstance

/-- **Sorting must use Hurwitz moves.** In `S₃` with `a = (0 1)`, `b = (1 2)` and `z = (0 2 1)`,
the tuple `(b, z, a, b, b)` has product `1`, while its plain sorting by orders `(b, a, b, b, z)` has
product different from `1`. -/
example :
    let a : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let b : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    let z : Equiv.Perm (Fin 3) := b * a
    [b, z, a, b, b].prod = 1 ∧ [b, a, b, b, z].prod ≠ 1 := by
  decide

end GenVector

end TauCeti
