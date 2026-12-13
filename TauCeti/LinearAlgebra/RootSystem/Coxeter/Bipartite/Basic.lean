/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.CoefficientReflection
public import TauCeti.GroupTheory.Coxeter.Bipartite
public import TauCeti.LinearAlgebra.RootSystem.Coxeter.Matrix
public import TauCeti.LinearAlgebra.RootSystem.Coxeter.Presentation
public import TauCeti.LinearAlgebra.RootSystem.FiniteType.Diagram
public import TauCeti.LinearAlgebra.RootSystem.Inversions.Basic
import TauCeti.LinearAlgebra.RootSystem.Coxeter.FixedPoints
import TauCeti.LinearAlgebra.RootSystem.Inversions.Length

/-!
# The two-colouring of the Dynkin diagram of a Weyl group

The Coxeter matrix of a base `b` of a finite crystallographic root pairing has entry `2` at a pair
of simple roots exactly when they are orthogonal, that is, when their Cartan entries vanish. Its
Coxeter graph is therefore the Dynkin diagram of `b` with edge multiplicities forgotten
(`RootPairing.graph_coxeterMatrixOfBase`). For a root system this diagram is a forest, because the
Cartan matrix is of finite type, so it admits a two-colouring by `Bool`; for an irreducible
reduced root system it is a tree, so the two-colouring is unique up to exchanging the colours.

Consequently the bipartite Coxeter element `CoxeterSystem.bipartiteCoxeterElement` of the Coxeter
system `TauCeti.weylCoxeterSystem` of the Weyl group is available for every colouring of the
Dynkin diagram, and for an irreducible reduced root system the bipartite Coxeter elements of the
two colourings are mutually inverse and conjugate
(`CoxeterSystem.isConj_bipartiteCoxeterElement` with
`RootPairing.preconnected_graph_coxeterMatrixOfBase`).

## Main results

* `RootPairing.graph_coxeterMatrixOfBase`: the Coxeter graph of a base is its Dynkin diagram.
* `RootPairing.isAcyclic_graph_coxeterMatrixOfBase` and
  `RootPairing.nonempty_coloring_graph_coxeterMatrixOfBase`: for a root system it is a forest, and
  so has a two-colouring.
* `RootPairing.preconnected_graph_coxeterMatrixOfBase`: for an irreducible reduced root pairing it
  is connected.
* `RootPairing.colorClassProd_smul`: the product of the simple reflections of one colour subtracts
  from a vector its components along the simple roots of that colour.
* `RootPairing.inversions_colorClassProd`: the inversions of the product are precisely the simple
  roots of the chosen colour.
* `RootPairing.eq_zero_of_bipartiteCoxeterElement_smul_eq_self`: the bipartite Coxeter element
  fixes only the zero vector.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Ch. V, §6, and Ch. VI, §4.
-/

public section

namespace RootPairing

open TauCeti

section GraphAndCoefficients

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) [Finite ι] [CharZero R] [IsDomain R] [P.IsCrystallographic]
  (b : P.Base)

/-- **The Coxeter graph of a base is its Dynkin diagram**: two distinct simple roots are joined
exactly when both of their Cartan entries are nonzero. -/
theorem graph_coxeterMatrixOfBase :
    (coxeterMatrixOfBase P b).graph = diagramGraph b.cartanMatrix := by
  ext i j
  simp only [CoxeterMatrix.graph_adj, diagramGraph_adj, ne_eq, coxeterMatrixOfBase_eq_two_iff,
    ← cartanMatrix_mul_cartanMatrix_eq_zero_iff_isOrthogonal, mul_eq_zero, not_or]

/-- **The Coxeter graph of a base of a root system is a forest.** -/
theorem isAcyclic_graph_coxeterMatrixOfBase [P.IsRootSystem] :
    (coxeterMatrixOfBase P b).graph.IsAcyclic := by
  rw [graph_coxeterMatrixOfBase]
  exact (isFiniteType_cartanMatrix b).isAcyclic_diagramGraph

/-- **The Dynkin diagram of a root system has a two-colouring**: its simple roots can be coloured
by `Bool` so that simple roots of the same colour are orthogonal. -/
theorem nonempty_coloring_graph_coxeterMatrixOfBase [P.IsRootSystem] :
    Nonempty ((coxeterMatrixOfBase P b).graph.Coloring Bool) :=
  Nonempty.map ((coxeterMatrixOfBase P b).graph.recolorOfEquiv finTwoEquiv)
    (isAcyclic_graph_coxeterMatrixOfBase P b).isBipartite

/-- **The Coxeter graph of a base of an irreducible reduced root pairing is connected**, so its
two-colourings agree up to exchanging the colours. -/
theorem preconnected_graph_coxeterMatrixOfBase [P.IsReduced] [P.IsIrreducible] :
    (coxeterMatrixOfBase P b).graph.Preconnected := by
  rw [graph_coxeterMatrixOfBase]
  exact preconnected_diagramGraph_cartanMatrix b

/-! ### The action of a colour class -/

omit [Finite ι] [CharZero R] [IsDomain R] [P.IsCrystallographic] in
/-- A product of pairwise orthogonal simple reflections subtracts from `m` its components along
their simple roots. -/
theorem noncommProd_ofIdx_smul (s : Finset b.support) (f : b.support → P.weylGroup)
    (hf : ∀ i, f i = weylGroup.ofIdx P (i : ι))
    (hs : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → P.pairing i j = 0) (comm) (m : M) :
    s.noncommProd f comm • m = m - ∑ j ∈ s, P.coroot' j m • P.root j := by
  classical
  induction s using Finset.induction_on generalizing m with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha, mul_smul,
      ih (fun i hi j hj ↦ hs i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)), hf,
      weylGroup.ofIdx_smul, Equiv.reflection_smul, reflection_apply, Finset.sum_insert ha]
    have h0 : P.coroot' a (∑ j ∈ s, P.coroot' j m • P.root j) = 0 := by
      rw [map_sum]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [map_smul, root_coroot'_eq_pairing, hs j (Finset.mem_insert_of_mem hj) a
        (Finset.mem_insert_self a s) (by rintro rfl; exact ha hj), smul_zero]
    rw [map_sub, h0, sub_zero]
    abel

/-- Distinct simple roots of the same colour are orthogonal. -/
theorem pairingIn_eq_zero_of_color_eq (c : (coxeterMatrixOfBase P b).graph.Coloring Bool)
    {i j : b.support} (hij : i ≠ j) (h : c i = c j) : P.pairingIn ℤ i j = 0 := by
  have hadj : ¬ (coxeterMatrixOfBase P b).graph.Adj i j := fun hadj ↦ c.valid hadj h
  rw [graph_coxeterMatrixOfBase, diagramGraph_adj] at hadj
  rw [← Base.cartanMatrixIn_def]
  by_contra hne
  exact hadj ⟨hij, hne, fun h' ↦ hne (b.cartanMatrix_apply_eq_zero_iff_symm.2 h')⟩

variable {P} in
/-- The Cartan entries between distinct simple roots of a colour class vanish. -/
lemma Base.pairwise_cartanMatrix_eq_zero_of_color_eq
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (x : Bool) :
    ((Finset.univ.filter fun i : b.support ↦ c i = x : Finset b.support) : Set b.support).Pairwise
      fun i j ↦ b.cartanMatrix j i = 0 := by
  classical
  intro i hi j hj hij
  rw [Finset.mem_coe, Finset.mem_filter] at hi hj
  rw [Base.cartanMatrix, Base.cartanMatrixIn_def]
  exact pairingIn_eq_zero_of_color_eq P b c hij.symm (hj.right.trans hi.right.symm)

/-- The product of the simple reflections of colour `x` subtracts from `m` its components along
the simple roots of colour `x`. -/
theorem colorClassProd_smul [P.IsReduced] (c : (coxeterMatrixOfBase P b).graph.Coloring Bool)
    (x : Bool) (m : M) :
    (weylCoxeterSystem P b).colorClassProd c x • m =
      m - ∑ j, (if c j = x then P.coroot' j m else 0) • P.root j := by
  classical
  rw [CoxeterSystem.colorClassProd_def,
    noncommProd_ofIdx_smul P b _ _ (weylCoxeterSystem_simple P b)]
  · simp_rw [Finset.sum_filter, ite_smul, zero_smul]
  · intro i hi j hj hij
    rw [← P.algebraMap_pairingIn ℤ, pairingIn_eq_zero_of_color_eq P b c hij
      ((Finset.mem_filter.1 hi).2.trans (Finset.mem_filter.1 hj).2.symm), map_zero]

variable {P} in
/-- A colour-class product subtracts the root pairings in the coordinates of that colour. -/
lemma Base.rootCoefficients_colorClassProd [P.IsReduced]
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (x : Bool) (r : ι) (j : b.support) :
    b.rootCoefficients (P.weylGroupToPerm ((weylCoxeterSystem P b).colorClassProd c x) r) j =
      b.rootCoefficients r j - if c j = x then P.pairingIn ℤ r (j : ι) else 0 := by
  classical
  have hfun : b.rootCoefficients
      (P.weylGroupToPerm ((weylCoxeterSystem P b).colorClassProd c x) r) =
      fun k : b.support ↦ b.rootCoefficients r k -
        if c k = x then P.pairingIn ℤ r (k : ι) else 0 := by
    rw [b.rootCoefficients_eq_iff, ← P.weylGroup_apply_root, RootPairing.colorClassProd_smul]
    have h1 : (∑ k : b.support, b.rootCoefficients r k • P.root (k : ι)) = P.root r :=
      b.sum_rootCoefficients_smul_root r
    have h2 : (∑ k : b.support, (if c k = x then P.pairingIn ℤ r (k : ι) else 0) • P.root (k : ι)) =
        ∑ k : b.support, (if c k = x then P.coroot' k (P.root r) else 0) • P.root (k : ι) :=
      Finset.sum_congr rfl fun k _ ↦ by
        by_cases hck : c k = x
        · simp only [hck, ↓reduceIte]
          rw [← algebraMap_smul (R := ℤ) (A := R) (P.pairingIn ℤ r (k : ι)) (P.root (k : ι)),
            P.algebraMap_pairingIn ℤ, P.root_coroot'_eq_pairing]
        · simp [hck]
    rw [← h2, ← h1, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [sub_smul]
  exact congrFun hfun j

variable {P} in
/-- A Weyl product from one colour class leaves coefficients of the other colour unchanged. -/
lemma Base.rootCoefficients_colorClassProd_of_ne [P.IsReduced]
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (x : Bool) {j : b.support} (hj : c j ≠ x)
    (r : ι) :
    b.rootCoefficients (P.weylGroupToPerm ((weylCoxeterSystem P b).colorClassProd c x) r) j =
      b.rootCoefficients r j := by
  rw [b.rootCoefficients_colorClassProd, ite_eq_right hj, sub_zero]

variable {P} in
/-- Simple-root coefficients of a colour-class reflection applied to a simple root. -/
theorem Base.rootCoefficients_colorClassProd_apply [P.IsReduced] [DecidableEq ι]
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (x : Bool) (q p : b.support) :
    b.rootCoefficients (P.weylGroupToPerm ((weylCoxeterSystem P b).colorClassProd c x) (q : ι))
      p = if p = q then (if c p = x then -1 else 1) else
        if c p = x then -P.pairingIn ℤ (q : ι) (p : ι) else 0 := by
  rw [b.rootCoefficients_colorClassProd, b.rootCoefficients_coe]
  by_cases hp : p = q
  · subst p
    by_cases hc : c q = x <;> simp [hc]
  · by_cases hc : c p = x <;> simp [hp, hc]

end GraphAndCoefficients

section ColorClass

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (P : RootPairing ι R M N) [Finite ι] [CharZero R] [IsDomain R]
  [P.IsCrystallographic] [P.IsReduced] (b : P.Base)
  (c : (coxeterMatrixOfBase P b).graph.Coloring Bool)

/-- A colour-class product negates every simple root of its colour. -/
theorem weylGroupToPerm_colorClassProd_self (x : Bool) {i : b.support} (hi : c i = x) :
    let := P.indexNeg
    P.weylGroupToPerm ((weylCoxeterSystem P b).colorClassProd c x) (i : ι) = -(i : ι) := by
  classical
  refine P.root.injective ?_
  rw [← P.weylGroup_apply_root, colorClassProd_smul, root_neg_index]
  have hsum : (∑ j : b.support, (if c j = x then P.coroot' j (P.root i) else 0) • P.root j) =
      (2 : R) • P.root i := by
    refine (Finset.sum_eq_single i (fun j _ hji ↦ ?_)
      (fun hi' ↦ absurd (Finset.mem_univ i) hi')).trans (by simp [hi])
    split_ifs with hj
    · rw [P.root_coroot'_eq_pairing, ← P.algebraMap_pairingIn ℤ,
        pairingIn_eq_zero_of_color_eq P b c hji.symm (hi.trans hj.symm), map_zero, zero_smul]
    · exact zero_smul R _
  rw [hsum, two_smul, sub_add_cancel_left]

/-- The colour-class product negates every simple root in that class. -/
theorem colorClassProd_smul_root_of_color_eq (x : Bool) {i : b.support} (hi : c i = x) :
    (weylCoxeterSystem P b).colorClassProd c x • P.root (i : ι) = -P.root (i : ι) := by
  let := P.indexNeg
  rw [P.weylGroup_apply_root, weylGroupToPerm_colorClassProd_self P b c x hi, P.root_neg_index]

/-- A colour-class product sends every simple root of the opposite colour to a positive root. -/
theorem isPos_weylGroupToPerm_colorClassProd_of_ne (x : Bool) {i : b.support} (hi : c i ≠ x) :
    b.IsPos (P.weylGroupToPerm ((weylCoxeterSystem P b).colorClassProd c x) (i : ι)) := by
  classical
  refine (b.isPos_iff_root_mem_closure).mpr ?_
  rw [← P.weylGroup_apply_root, colorClassProd_smul, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  refine add_mem (AddSubmonoid.subset_closure ⟨i, i.property, rfl⟩) (sum_mem fun j _ ↦ ?_)
  split_ifs with hjx
  · have hji : (j : ι) ≠ i := fun h ↦ hi (Subtype.ext h ▸ hjx)
    have hnonpos : P.pairingIn ℤ (i : ι) j ≤ 0 := by
      simpa [Base.cartanMatrixIn_def] using
        b.cartanMatrix_le_zero_of_ne i j fun h ↦ hji (congrArg Subtype.val h.symm)
    rw [P.root_coroot'_eq_pairing, ← P.algebraMap_pairingIn ℤ, ← neg_smul, ← map_neg,
      ← Int.toNat_of_nonneg (neg_nonneg.mpr hnonpos)]
    push_cast
    rw [Nat.cast_smul_eq_nsmul]
    exact nsmul_mem (AddSubmonoid.subset_closure (Set.mem_image_of_mem _ j.property)) _
  · simp

/-- The inversions of the `x`-colour-class product are precisely the simple roots of colour `x`. -/
theorem inversions_colorClassProd (x : Bool) :
    inversions P b ((weylCoxeterSystem P b).colorClassProd c x) =
      Subtype.val '' {i : b.support | c i = x} := by
  classical
  let := P.indexNeg
  let s : Finset b.support := Finset.univ.filter fun i ↦ c i = x
  have hword : (weylCoxeterSystem P b).colorClassProd c x = wordProd P b s.toList := by
    rw [← weylCoxeterSystem_wordProd,
      (weylCoxeterSystem P b).wordProd_eq_colorClassProd c (x := x) (Finset.nodup_toList s)
        fun i ↦ by simp [s]]
  symm
  refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
  · rintro _ ⟨i, hi, rfl⟩
    refine (mem_inversions P b _ _).mpr ⟨b.isPos_of_mem_support i.property, ?_⟩
    rw [weylGroupToPerm_colorClassProd_self P b c x hi, Base.IsPos.neg_iff_not, not_not]
    exact b.isPos_of_mem_support i.property
  · have hle := ncard_inversions_wordProd_le_length P b s.toList
    rw [← hword, Finset.length_toList] at hle
    have hcoe : (s : Set b.support) = {i : b.support | c i = x} := by ext i; simp [s]
    rwa [← Set.ncard_coe_finset s, hcoe,
      ← Set.ncard_image_of_injective _ Subtype.val_injective] at hle

/-- Any root negated by a colour-class product is either a simple root of that colour or its
negative. -/
theorem mem_or_neg_mem_of_weylGroupToPerm_colorClassProd_eq_neg (x : Bool) {β : ι} :
    let := P.indexNeg
    P.weylGroupToPerm ((weylCoxeterSystem P b).colorClassProd c x) β = -β →
    (∃ i : b.support, c i = x ∧ (i : ι) = β) ∨
      (∃ i : b.support, c i = x ∧ -(i : ι) = β) := by
  intro _ hβ
  by_cases hpos : b.IsPos β
  · left
    have hmem : β ∈ inversions P b ((weylCoxeterSystem P b).colorClassProd c x) :=
      (mem_inversions P b _ _).mpr ⟨hpos, by rwa [hβ, Base.IsPos.neg_iff_not, not_not]⟩
    rw [inversions_colorClassProd] at hmem
    obtain ⟨i, hi, rfl⟩ := hmem
    exact ⟨i, hi, rfl⟩
  · right
    have hmem : -β ∈ inversions P b ((weylCoxeterSystem P b).colorClassProd c x) := by
      refine (mem_inversions P b _ _).mpr ⟨(Base.IsPos.neg_iff_not b β).mpr hpos, ?_⟩
      rwa [weylGroupToPerm_neg, hβ, neg_neg]
    rw [inversions_colorClassProd] at hmem
    obtain ⟨i, hi, hiβ⟩ := hmem
    exact ⟨i, hi, (neg_eq_iff_eq_neg.mp hiβ.symm).symm⟩

/-- The bipartite Coxeter element sends every simple root of colour `false` to a negative root. -/
theorem not_isPos_weylGroupToPerm_bipartiteCoxeterElement_of_false {i : b.support}
    (hi : c i = false) :
    ¬ b.IsPos (P.weylGroupToPerm ((weylCoxeterSystem P b).bipartiteCoxeterElement c) (i : ι)) := by
  let := P.indexNeg
  rw [CoxeterSystem.bipartiteCoxeterElement_def, map_mul, Equiv.Perm.mul_apply,
    weylGroupToPerm_colorClassProd_self P b c false hi, weylGroupToPerm_neg,
    Base.IsPos.neg_iff_not, not_not]
  exact isPos_weylGroupToPerm_colorClassProd_of_ne P b c true (by simp [hi])

/-- The inverse bipartite Coxeter element sends every simple root of colour `true` to a negative
root. -/
theorem not_isPos_weylGroupToPerm_bipartiteCoxeterElement_inv_of_true {i : b.support}
    (hi : c i = true) :
    ¬ b.IsPos
      (P.weylGroupToPerm ((weylCoxeterSystem P b).bipartiteCoxeterElement c)⁻¹ (i : ι)) := by
  let := P.indexNeg
  rw [CoxeterSystem.bipartiteCoxeterElement_inv, map_mul, Equiv.Perm.mul_apply,
    weylGroupToPerm_colorClassProd_self P b c true hi,
    weylGroupToPerm_neg, Base.IsPos.neg_iff_not, not_not]
  exact isPos_weylGroupToPerm_colorClassProd_of_ne P b c false (by simp [hi])

/-- A bipartite Coxeter element fixes only the zero vector. -/
theorem eq_zero_of_bipartiteCoxeterElement_smul_eq_self [P.IsRootSystem] (y : M)
    (hy : ((weylCoxeterSystem P b).bipartiteCoxeterElement c) • y = y) : y = 0 := by
  obtain ⟨l₁, l₂, -, -, hnd, hall, hprod⟩ :=
    (weylCoxeterSystem P b).exists_wordProd_eq_bipartiteCoxeterElement c
  rw [weylCoxeterSystem_wordProd] at hprod
  rw [← hprod] at hy
  exact (wordProd_smul_eq_self_iff_eq_zero b hnd hall).mp hy

end ColorClass

end RootPairing
