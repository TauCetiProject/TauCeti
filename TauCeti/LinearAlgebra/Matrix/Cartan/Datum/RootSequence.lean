/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.RealRoot
import TauCeti.GroupTheory.Coxeter.StrongExchange
import TauCeti.LinearAlgebra.LinearIndependent.AddSubmonoidClosure

/-!
# The root sequence of a reduced word

Let `D` be a Cartan datum with simple roots `αᵢ ∈ X` and Weyl group `W`. A word `i₁ … i_N` in the
simple reflections has the **root sequence**

`β₁ = α_{i₁}`, `β₂ = s_{i₁} α_{i₂}`, …, `β_N = s_{i₁} ⋯ s_{i_{N-1}} α_{i_N}`

(`TauCeti.CartanDatum.rootSeq`). When the word is reduced, with product `w`, these are positive
real roots, they are pairwise distinct, and they are exactly the positive real roots that `w⁻¹`
sends to negative ones. In particular a Weyl group element of length `N` has `N` inversions.

Nothing is assumed of the type of the Cartan matrix or of the index type. This is the enumeration
of positive roots along which the root vectors `E_{β_k} = T_{i₁} ⋯ T_{i_{k-1}} E_{i_k}` of a
quantized enveloping algebra are defined.

The corresponding sequence of reflections is Mathlib's `CoxeterSystem.leftInvSeq`.

## Main definitions

* `TauCeti.CartanDatum.rootSeq`: the root sequence of a word.

## Main results

* `TauCeti.CartanDatum.getElem_rootSeq`: `β_k = s_{i₁} ⋯ s_{i_{k-1}} α_{i_k}`.
* `TauCeti.CartanDatum.linearCombination_root_prod_rootLatticeReflection_take`,
  `TauCeti.CartanDatum.eq_prod_rootLatticeReflection_take_of_linearCombination_root_eq`: the
  coordinates of `β_k` in the simple roots, and their uniqueness.
* `TauCeti.CartanDatum.nodup_rootSeq`: the roots of a reduced word are pairwise distinct.
* `TauCeti.CartanDatum.mem_rootSeq_iff_mem_inversionSet`: the roots of a reduced word with product
  `w` are exactly the inversions of `w⁻¹`.
* `TauCeti.CartanDatum.ncard_inversionSet`: the number of inversions of `w` is its length.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993.
* J. E. Humphreys, *Reflection Groups and Coxeter Groups*, Cambridge University Press, 1990,
  §1.7 and §5.6.
-/

public section

open Set

namespace TauCeti.CartanDatum

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : CartanDatum ι X Y)
  [DecidableEq ι]

/-! ### The root sequence of a word -/

/-- The **root sequence** `β_k = s_{i₁} ⋯ s_{i_{k-1}} α_{i_k}` of a word `i₁ … i_N`. -/
def rootSeq : List ι → List X
  | [] => []
  | i :: ω => D.root i :: (rootSeq ω).map (D.reflection i)

omit [DecidableEq ι] in
@[simp]
theorem rootSeq_nil : D.rootSeq [] = [] := (rfl)

omit [DecidableEq ι] in
@[simp]
theorem rootSeq_cons (i : ι) (ω : List ι) :
    D.rootSeq (i :: ω) = D.root i :: (D.rootSeq ω).map (D.reflection i) := (rfl)

theorem rootSeq_append (ω ω' : List ι) :
    D.rootSeq (ω ++ ω') = D.rootSeq ω ++
      (D.rootSeq ω').map (D.weightAction (D.weylCoxeterSystem.wordProd ω)) := by
  induction ω with
  | nil => simp
  | cons i ω ih =>
    simp [ih, CoxeterSystem.wordProd_cons, Function.comp_def]

omit [DecidableEq ι] in
@[simp]
theorem length_rootSeq (ω : List ι) : (D.rootSeq ω).length = ω.length := by
  induction ω with
  | nil => simp
  | cons i ω ih => simp [ih]

/-- **The formula for the root sequence**: `β_k = s_{i₁} ⋯ s_{i_{k-1}} α_{i_k}`. -/
theorem getElem_rootSeq (ω : List ι) (k : ℕ) (hk : k < ω.length) :
    (D.rootSeq ω)[k]'(by rwa [length_rootSeq]) =
      D.weightAction (D.weylCoxeterSystem.wordProd (ω.take k)) (D.root ω[k]) := by
  induction ω generalizing k with
  | nil => simp at hk
  | cons i ω ih =>
    cases k with
    | zero => simp
    | succ k =>
      simp [ih k (by simpa using hk), CoxeterSystem.wordProd_cons]

omit [DecidableEq ι] in
/-- **The root sequence in the root lattice**: the coordinates of `β_k` in the simple roots are
`s_{i₁} ⋯ s_{i_{k-1}} ε_{i_k}`, for the reflections of `ι →₀ ℤ` and `εᵢ = Finsupp.single i 1`. -/
theorem linearCombination_root_prod_rootLatticeReflection_take (ω : List ι) (k : ℕ)
    (hk : k < ω.length) :
    Finsupp.linearCombination ℤ D.root
        (((ω.take k).map D.rootLatticeReflection).prod (Finsupp.single ω[k] 1)) =
      (D.rootSeq ω)[k]'(by rwa [length_rootSeq]) := by
  induction ω generalizing k with
  | nil => simp at hk
  | cons i ω ih =>
    cases k with
    | zero => simp
    | succ k =>
      simpa [rootLatticeReflection_apply, reflection_linearCombination_root] using
        congrArg (D.reflection i) (ih k (by simpa using hk))

omit [DecidableEq ι] in
/-- The coordinates `c` of `β_k` in the simple roots are unique: they are
`s_{i₁} ⋯ s_{i_{k-1}} ε_{i_k}`. -/
theorem eq_prod_rootLatticeReflection_take_of_linearCombination_root_eq (ω : List ι) (k : ℕ)
    (hk : k < ω.length) {c : ι →₀ ℤ}
    (hc : Finsupp.linearCombination ℤ D.root c = (D.rootSeq ω)[k]'(by rwa [length_rootSeq])) :
    c = ((ω.take k).map D.rootLatticeReflection).prod (Finsupp.single ω[k] 1) :=
  D.linearIndependent_root.finsuppLinearCombination_injective <|
    hc.trans (D.linearCombination_root_prod_rootLatticeReflection_take ω k hk).symm

omit [DecidableEq ι] in
/-- The entry of the root sequence at a word position, in simple-root coordinates. -/
noncomputable def rootSeqDegree (w : List ι) (p : Fin w.length) : ι →₀ ℤ :=
  ((w.take p).map D.rootLatticeReflection).prod (Finsupp.single w[p] 1)

omit [DecidableEq ι] in
/-- The coordinates at a position are obtained by applying the prefix reflections to the
simple-root coordinate at that position. -/
theorem rootSeqDegree_def (w : List ι) (p : Fin w.length) :
    D.rootSeqDegree w p =
      ((w.take p).map D.rootLatticeReflection).prod (Finsupp.single w[p] 1) := (rfl)

omit [DecidableEq ι] in
/-- The degree at the first position is the coordinate of the first simple root. -/
@[simp]
theorem rootSeqDegree_cons_zero (i : ι) (w : List ι) :
    D.rootSeqDegree (i :: w) 0 = Finsupp.single i 1 := by
  simp [rootSeqDegree_def]

omit [DecidableEq ι] in
/-- At a successor position the degree is the first reflection applied to the degree in the
tail. -/
@[simp]
theorem rootSeqDegree_cons_succ (i : ι) (w : List ι) (p : Fin w.length) :
    D.rootSeqDegree (i :: w) p.succ = D.rootLatticeReflection i (D.rootSeqDegree w p) := by
  simp [rootSeqDegree_def, List.take_succ_cons]

omit [DecidableEq ι] in
/-- The root in the weight lattice represented by the coordinates at a word position. -/
theorem linearCombination_root_rootSeqDegree (w : List ι) (p : Fin w.length) :
    Finsupp.linearCombination ℤ D.root (D.rootSeqDegree w p) =
      (D.rootSeq w)[p.val]'(by rw [length_rootSeq]; exact p.isLt) := by
  classical
  rw [rootSeqDegree_def, linearCombination_root_reflected, D.getElem_rootSeq w _ p.isLt]
  simp

omit [DecidableEq ι] in
/-- Using the root-sequence coefficients on the simple toral directions gives the prefix
translate of the simple toral direction at that position. -/
theorem linearCombination_simpleTorus_rootSeqDegree (w : List ι) (p : Fin w.length) :
    Finsupp.linearCombination ℤ D.simpleTorus (D.rootSeqDegree w p) =
      ((w.take p).map D.coreflection).prod (D.simpleTorus w[p]) := by
  rw [rootSeqDegree_def, linearCombination_simpleTorus_reflected]
  simp

omit [DecidableEq ι] in
/-- The root paired with its weighted coroot has value twice the symmetrizer of the simple
letter at that position. In particular the symmetrizer used for a root vector is determined by
its root degree. -/
theorem pairing_rootSeqDegree (w : List ι) (p : Fin w.length) :
    D.pairing (Finsupp.linearCombination ℤ D.root (D.rootSeqDegree w p))
      (Finsupp.linearCombination ℤ D.simpleTorus (D.rootSeqDegree w p)) =
        2 * D.symmetrizer w[p] := by
  classical
  rw [D.linearCombination_root_rootSeqDegree, D.getElem_rootSeq w _ p.isLt,
    D.linearCombination_simpleTorus_rootSeqDegree, ← D.coe_wordProd_eq_prod_coreflection,
    D.pairing_weightAction]
  exact D.pairing_root_simpleTorus_self w[p]

/-- Every member of a root sequence is `u αⱼ` for a splitting `ω = ω₁ j ω₂` with `u` the product
of `ω₁`. -/
theorem mem_rootSeq {ω : List ι} {β : X} : β ∈ D.rootSeq ω ↔ ∃ ω₁ j ω₂, ω = ω₁ ++ j :: ω₂ ∧
    D.weightAction (D.weylCoxeterSystem.wordProd ω₁) (D.root j) = β := by
  constructor
  · intro h
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp h
    rw [length_rootSeq] at hk
    exact ⟨ω.take k, ω[k], ω.drop (k + 1), by simp, (D.getElem_rootSeq ω k hk).symm⟩
  · rintro ⟨ω₁, j, ω₂, rfl, rfl⟩
    simp [rootSeq_append]

/-- The members of a root sequence are real roots. -/
theorem mem_realRoots_of_mem_rootSeq {ω : List ι} {β : X} (h : β ∈ D.rootSeq ω) :
    β ∈ D.realRoots := by
  obtain ⟨ω₁, j, _, _, h⟩ := D.mem_rootSeq.mp h
  exact mem_realRoots_iff.mpr ⟨_, j, h⟩

/-! ### Reduced words -/

/-- **The roots of a reduced word are positive.** -/
theorem mem_closure_of_mem_rootSeq {ω : List ι} (hω : D.weylCoxeterSystem.IsReduced ω) {β : X}
    (h : β ∈ D.rootSeq ω) : β ∈ AddSubmonoid.closure (range D.root) := by
  obtain ⟨ω₁, j, ω₂, rfl, rfl⟩ := D.mem_rootSeq.mp h
  refine D.weightAction_root_mem_closure ?_
  have h₁ : D.weylCoxeterSystem.IsReduced (ω₁ ++ [j]) := by
    simpa [List.take_append, List.take_of_length_le] using hω.take (ω₁.length + 1)
  have h₂ : D.weylCoxeterSystem.IsReduced ω₁ := by simpa using hω.take ω₁.length
  rw [CoxeterSystem.not_isRightDescent_iff, ← CoxeterSystem.wordProd_singleton,
    ← CoxeterSystem.wordProd_append, h₁.eq, h₂.eq]
  simp

/-- The product `w` of a reduced word has `w⁻¹ β` negative for each `β` in its root sequence. -/
theorem neg_weightAction_inv_mem_closure_of_mem_rootSeq {ω : List ι}
    (hω : D.weylCoxeterSystem.IsReduced ω) {β : X} (h : β ∈ D.rootSeq ω) :
    -D.weightAction (D.weylCoxeterSystem.wordProd ω)⁻¹ β ∈
      AddSubmonoid.closure (range D.root) := by
  obtain ⟨ω₁, j, ω₂, rfl, rfl⟩ := D.mem_rootSeq.mp h
  have h₁ : D.weylCoxeterSystem.IsReduced (j :: ω₂) := by simpa using hω.drop ω₁.length
  rw [← mul_apply_eq_comp, ← map_mul, CoxeterSystem.wordProd_append, mul_inv_rev,
    inv_mul_cancel_right]
  exact D.neg_weightAction_root_mem_closure
    (D.weylCoxeterSystem.isRightDescent_inv_iff.mpr h₁.isLeftDescent_wordProd_cons)

/-- **The roots of a reduced word are pairwise distinct.** -/
theorem nodup_rootSeq {ω : List ι} (hω : D.weylCoxeterSystem.IsReduced ω) :
    (D.rootSeq ω).Nodup := by
  induction ω with
  | nil => simp
  | cons i ω ih =>
    have hω' : D.weylCoxeterSystem.IsReduced ω := by simpa using hω.drop 1
    rw [rootSeq_cons, List.nodup_cons]
    refine ⟨fun h ↦ ?_, (ih hω').map (D.reflection i).injective⟩
    -- `sᵢ β = αᵢ` forces `β = -αᵢ`, which is not positive.
    obtain ⟨β, hβ, h⟩ := List.mem_map.mp h
    rw [← LinearEquiv.eq_symm_apply, reflection_symm, reflection_root_self] at h
    exact D.linearIndependent_root.ne_zero i (D.eq_zero_of_mem_closure_of_neg_mem
      (AddSubmonoid.subset_closure (mem_range_self i)) (h ▸ D.mem_closure_of_mem_rootSeq hω' hβ))

/-- The root degrees at distinct positions in a reduced word are distinct. -/
theorem rootSeqDegree_injective {w : List ι} (hw : D.weylCoxeterSystem.IsReduced w) :
    Function.Injective (D.rootSeqDegree w) := by
  intro p r hp
  apply Fin.ext
  exact (List.Nodup.getElem_inj_iff (D.nodup_rootSeq hw)).mp <| by
    rw [← D.linearCombination_root_rootSeqDegree w p,
      ← D.linearCombination_root_rootSeqDegree w r, hp]

/-- Each root in a reduced word has nonnegative simple-root coefficients. -/
theorem rootSeqDegree_nonneg {w : List ι} (hw : D.weylCoxeterSystem.IsReduced w)
    (p : Fin w.length) : 0 ≤ D.rootSeqDegree w p := by
  rw [← D.linearIndependent_root.linearCombination_mem_addSubmonoidClosure_iff,
    D.linearCombination_root_rootSeqDegree]
  exact D.mem_closure_of_mem_rootSeq hw (List.getElem_mem _)

/-- Every inversion of `w⁻¹` occurs in the root sequence of every word with product `w`, reduced
or not. -/
theorem mem_rootSeq_of_mem_inversionSet (ω : List ι) {β : X}
    (h : β ∈ D.inversionSet (D.weylCoxeterSystem.wordProd ω)⁻¹) : β ∈ D.rootSeq ω := by
  induction ω generalizing β with
  | nil => simp at h
  | cons i ω ih =>
    obtain ⟨hβ, hpos, hneg⟩ := mem_inversionSet_iff.mp h
    obtain ⟨w, j, rfl⟩ := mem_realRoots_iff.mp hβ
    rw [rootSeq_cons, List.mem_cons]
    refine or_iff_not_imp_left.mpr fun hne ↦ List.mem_map.mpr
      ⟨D.reflection i (D.weightAction w (D.root j)), ih (mem_inversionSet_iff.mpr ⟨?_, ?_, ?_⟩),
        D.reflection_reflection i _⟩
    · exact (D.reflection_mem_realRoots_iff i).mpr hβ
    · exact D.reflection_weightAction_root_mem_closure hpos hne
    · simpa [CoxeterSystem.wordProd_cons, mul_inv_rev] using hneg

/-- **The roots of a reduced word are the inversions.** For a reduced word with product `w`, the
roots `β_k` are exactly the positive real roots `β` with `w⁻¹ β` negative. -/
theorem mem_rootSeq_iff_mem_inversionSet {ω : List ι}
    (hω : D.weylCoxeterSystem.IsReduced ω) {β : X} :
    β ∈ D.rootSeq ω ↔ β ∈ D.inversionSet (D.weylCoxeterSystem.wordProd ω)⁻¹ :=
  ⟨fun h ↦ mem_inversionSet_iff.mpr ⟨D.mem_realRoots_of_mem_rootSeq h,
    D.mem_closure_of_mem_rootSeq hω h, D.neg_weightAction_inv_mem_closure_of_mem_rootSeq hω h⟩,
    D.mem_rootSeq_of_mem_inversionSet ω⟩

/-- The inversion set of a Weyl group element is finite, and its cardinality is the length. -/
private theorem finite_inversionSet_and_ncard_eq (w : D.weylGroup) :
    (D.inversionSet w).Finite ∧ (D.inversionSet w).ncard = D.weylCoxeterSystem.length w := by
  classical
  obtain ⟨ω, hω, h⟩ := D.weylCoxeterSystem.exists_isReduced w⁻¹
  have hset : D.inversionSet w = ((D.rootSeq ω).toFinset : Set X) := by
    ext β
    rw [Finset.mem_coe, List.mem_toFinset, D.mem_rootSeq_iff_mem_inversionSet hω, ← h, inv_inv]
  refine ⟨hset ▸ Finset.finite_toSet _, ?_⟩
  rw [hset, ncard_coe_finset, List.toFinset_card_of_nodup (D.nodup_rootSeq hω), length_rootSeq,
    ← hω.eq, ← h, CoxeterSystem.length_inv]

/-- The inversion set of a Weyl group element is finite. -/
theorem finite_inversionSet (w : D.weylGroup) : (D.inversionSet w).Finite :=
  (D.finite_inversionSet_and_ncard_eq w).1

/-- **The number of inversions is the length.** -/
theorem ncard_inversionSet (w : D.weylGroup) :
    (D.inversionSet w).ncard = D.weylCoxeterSystem.length w :=
  (D.finite_inversionSet_and_ncard_eq w).2

end TauCeti.CartanDatum
