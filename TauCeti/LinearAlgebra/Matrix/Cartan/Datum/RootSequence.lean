/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Coxeter
import TauCeti.GroupTheory.Coxeter.StrongExchange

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

The corresponding sequence of reflections is Mathlib's `CoxeterSystem.leftInvSeq`. Real roots and
inversion sets of a realization over a field are in
`TauCeti.LinearAlgebra.Matrix.Cartan.Realization.Weyl.RealRoot`; here they live in the weight
lattice `X` of the datum.

## Main definitions

* `TauCeti.CartanDatum.realRoots`: the Weyl group translates of the simple roots.
* `TauCeti.CartanDatum.inversionSet`: the positive real roots made negative by `w`.
* `TauCeti.CartanDatum.rootSeq`: the root sequence of a word.

## Main results

* `TauCeti.CartanDatum.getElem_rootSeq`: `β_k = s_{i₁} ⋯ s_{i_{k-1}} α_{i_k}`.
* `TauCeti.CartanDatum.nodup_rootSeq`: the roots of a reduced word are pairwise distinct.
* `TauCeti.CartanDatum.mem_rootSeq_iff`: they are exactly the inversions of `w⁻¹`.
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

/-! ### Real roots and inversion sets -/

/-- The real roots of a Cartan datum: the Weyl group translates `w αᵢ` of the simple roots. -/
def realRoots : Set X := {β | ∃ (w : D.weylGroup) (i : ι), D.weightAction w (D.root i) = β}

/-- The inversion set of `w`: the positive real roots `β` such that `w β` is negative. -/
def inversionSet (w : D.weylGroup) : Set X :=
  {β | β ∈ D.realRoots ∧ β ∈ AddSubmonoid.closure (range D.root) ∧
    -D.weightAction w β ∈ AddSubmonoid.closure (range D.root)}

theorem realRoots_def :
    D.realRoots = {β | ∃ (w : D.weylGroup) (i : ι), D.weightAction w (D.root i) = β} := (rfl)

theorem inversionSet_def (w : D.weylGroup) :
    D.inversionSet w = {β | β ∈ D.realRoots ∧ β ∈ AddSubmonoid.closure (range D.root) ∧
      -D.weightAction w β ∈ AddSubmonoid.closure (range D.root)} := (rfl)

variable {D}

theorem mem_realRoots_iff {β : X} :
    β ∈ D.realRoots ↔ ∃ (w : D.weylGroup) (i : ι), D.weightAction w (D.root i) = β := Iff.rfl

theorem mem_inversionSet_iff {w : D.weylGroup} {β : X} :
    β ∈ D.inversionSet w ↔ β ∈ D.realRoots ∧ β ∈ AddSubmonoid.closure (range D.root) ∧
      -D.weightAction w β ∈ AddSubmonoid.closure (range D.root) := Iff.rfl

variable (D)

@[simp]
theorem root_mem_realRoots (i : ι) : D.root i ∈ D.realRoots := ⟨1, i, by simp⟩

/-- The real roots are stable under the Weyl group. -/
@[simp]
theorem weightAction_mem_realRoots_iff (w : D.weylGroup) {β : X} :
    D.weightAction w β ∈ D.realRoots ↔ β ∈ D.realRoots := by
  exact ⟨fun ⟨v, i, h⟩ ↦ ⟨w⁻¹ * v, i, by simp [h]⟩, fun ⟨v, i, h⟩ ↦ ⟨w * v, i, by simp [h]⟩⟩

/-- The real roots are stable under the simple reflections. -/
@[simp]
theorem reflection_mem_realRoots_iff (i : ι) {β : X} :
    D.reflection i β ∈ D.realRoots ↔ β ∈ D.realRoots := by
  rw [← D.weightAction_weylCoxeterSystem_simple, weightAction_mem_realRoots_iff]

/-- The negative of a real root is a real root. -/
@[simp]
theorem neg_mem_realRoots_iff {β : X} : -β ∈ D.realRoots ↔ β ∈ D.realRoots := by
  have h {β : X} (hβ : β ∈ D.realRoots) : -β ∈ D.realRoots := by
    obtain ⟨w, i, rfl⟩ := hβ
    exact ⟨_, i, D.weightAction_mul_simple_root w i⟩
  exact ⟨fun hβ ↦ neg_neg β ▸ h hβ, h⟩

/-- A real root is nonzero. -/
theorem ne_zero_of_mem_realRoots {β : X} (hβ : β ∈ D.realRoots) : β ≠ 0 := by
  obtain ⟨w, i, rfl⟩ := hβ
  exact (LinearEquiv.map_ne_zero_iff _).mpr (D.linearIndependent_root.ne_zero i)

/-- **Sign dichotomy of real roots**: a real root is positive or negative. -/
theorem mem_closure_or_neg_mem_closure_of_mem_realRoots {β : X} (hβ : β ∈ D.realRoots) :
    β ∈ AddSubmonoid.closure (range D.root) ∨ -β ∈ AddSubmonoid.closure (range D.root) := by
  obtain ⟨w, i, rfl⟩ := hβ
  rw [weightAction_root_mem_closure_iff, neg_weightAction_root_mem_closure_iff]
  exact (em _).symm

/-- The identity has no inversions. -/
@[simp]
theorem inversionSet_one : D.inversionSet 1 = ∅ :=
  eq_empty_of_forall_notMem fun _ hβ ↦ D.ne_zero_of_mem_realRoots hβ.1
    (D.eq_zero_of_mem_closure_of_neg_mem hβ.2.1 (by simpa using hβ.2.2))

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
  exact ⟨_, j, h⟩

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

/-- Every inversion of `w⁻¹` occurs in the root sequence of every word with product `w`, reduced
or not. -/
theorem mem_rootSeq_of_mem_inversionSet (ω : List ι) {β : X}
    (h : β ∈ D.inversionSet (D.weylCoxeterSystem.wordProd ω)⁻¹) : β ∈ D.rootSeq ω := by
  induction ω generalizing β with
  | nil => simp at h
  | cons i ω ih =>
    obtain ⟨⟨w, j, rfl⟩, hpos, hneg⟩ := h
    rw [rootSeq_cons, List.mem_cons]
    refine or_iff_not_imp_left.mpr fun hne ↦ List.mem_map.mpr
      ⟨D.reflection i (D.weightAction w (D.root j)), ih ⟨?_, ?_, ?_⟩, D.reflection_reflection i _⟩
    · exact (D.reflection_mem_realRoots_iff i).mpr ⟨w, j, rfl⟩
    · exact D.reflection_weightAction_root_mem_closure hpos hne
    · simpa [CoxeterSystem.wordProd_cons, mul_inv_rev] using hneg

/-- **The roots of a reduced word are the inversions.** For a reduced word with product `w`, the
roots `β_k` are exactly the positive real roots `β` with `w⁻¹ β` negative. -/
theorem mem_rootSeq_iff {ω : List ι} (hω : D.weylCoxeterSystem.IsReduced ω) {β : X} :
    β ∈ D.rootSeq ω ↔ β ∈ D.inversionSet (D.weylCoxeterSystem.wordProd ω)⁻¹ :=
  ⟨fun h ↦ ⟨D.mem_realRoots_of_mem_rootSeq h, D.mem_closure_of_mem_rootSeq hω h,
    D.neg_weightAction_inv_mem_closure_of_mem_rootSeq hω h⟩, D.mem_rootSeq_of_mem_inversionSet ω⟩

/-- The inversion set of a Weyl group element is finite, and its cardinality is the length. -/
private theorem finite_inversionSet_and_ncard_eq (w : D.weylGroup) :
    (D.inversionSet w).Finite ∧ (D.inversionSet w).ncard = D.weylCoxeterSystem.length w := by
  classical
  obtain ⟨ω, hω, h⟩ := D.weylCoxeterSystem.exists_isReduced w⁻¹
  have hset : D.inversionSet w = ((D.rootSeq ω).toFinset : Set X) := by
    ext β
    rw [Finset.mem_coe, List.mem_toFinset, D.mem_rootSeq_iff hω, ← h, inv_inv]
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
