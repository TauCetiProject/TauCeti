/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Order.SupClosed
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
import Mathlib.Tactic.Abel

/-!
# Submodular functions on lattices

This file defines submodularity for functions on lattices and establishes its elementary closure
properties. It also proves that the minimizers of a submodular function over a sublattice form a
sublattice, and that symmetric submodular functions are posimodular. These are the order-theoretic
inputs for lattices of minimum cuts and for uncrossing them, independently of any particular graph
or network representation.

## Main declarations

* `TauCeti.isSubmodular_neg_iff_forall_insert`: convex games are exactly those with increasing
  marginal contributions.
* `TauCeti.IsSubmodular`: the submodular inequality on a lattice.
* `TauCeti.IsSymmSubmodular`: a symmetric submodular function on a Boolean algebra.
* `TauCeti.IsSubmodular.add`: sums of submodular functions are submodular.
* `TauCeti.IsSubmodular.comp_latticeHom`: precomposition by a lattice homomorphism preserves
  submodularity.
* `TauCeti.isSubmodular_finsetSum`: summing fixed vertex weights over a finite set is submodular.
* `TauCeti.IsSubmodular.isMinOn_sup_inf`: uncrossing by join and meet. If `IsMinOn f s a` and
  `IsMinOn f t b` (with no membership `a ∈ s` or `b ∈ t` required), `a ⊓ b ∈ s` and `a ⊔ b ∈ t`,
  then `f` attains its minimum over `t` at `a ⊔ b` and over `s` at `a ⊓ b`.
* `TauCeti.IsSubmodular.isSublattice_minimizers`: minimizers over a sublattice form a sublattice.
* `TauCeti.IsSubmodular.sub_le_sum_insert_sub`: for a submodular set function, the increase from
  `S` to `S ∪ T` is at most the sum of the increases from `S` to `insert x S` over `x ∈ T \ S`.
* `TauCeti.IsSubmodular.union_le_of_insert_le`: adjoining elements with nonpositive individual
  gains to a submodular function cannot increase its value.
* `TauCeti.IsSubmodular.nsmul_le_sum_of_le_card_filter_mem`: Shearer's inequality. For a monotone
  submodular set function vanishing at `∅`, if every element of `U` lies in at least `k` of the
  sets `F j`, then `k • f U ≤ ∑ j, f (F j)`.
* `TauCeti.IsSubmodular.eq_card_of_subset`: a cardinality-bounded submodular function that agrees
  with cardinality on a finite set also agrees with it on every subset.
* `TauCeti.IsSymmSubmodular.sdiff_add_sdiff_le`: the posimodular inequality.
-/

public section

namespace TauCeti

variable {K L M F : Type*}

/-- A function on a lattice is submodular if its values at a join and a meet sum to at most the
sum of its values at the original pair. -/
def IsSubmodular [Add K] [LE K] [Lattice L] (f : L → K) : Prop :=
  ∀ a b, f (a ⊔ b) + f (a ⊓ b) ≤ f a + f b

/-- A function on a Boolean algebra is symmetric submodular if it is invariant under taking
complements and is submodular. Symmetry is additional data: the submodular theory itself does not
require it. -/
structure IsSymmSubmodular [Add K] [LE K] [BooleanAlgebra L] (f : L → K) : Prop where
  /-- An element and its complement have the same value. -/
  symm (a : L) : f aᶜ = f a
  /-- The set function satisfies the submodular inequality. -/
  submodular : IsSubmodular f

/-- A function is submodular exactly when it satisfies the submodular inequality at every pair. -/
theorem isSubmodular_def [Add K] [LE K] [Lattice L] (f : L → K) :
    IsSubmodular f ↔ ∀ a b, f (a ⊔ b) + f (a ⊓ b) ≤ f a + f b := Iff.rfl

/-- A cooperative game is convex precisely when each player's marginal contribution
increases with the coalition it joins. This also holds for unnormalised worth functions. -/
theorem isSubmodular_neg_iff_forall_insert {ι : Type*} [DecidableEq ι]
    [AddCommGroup K] [Preorder K] [AddLeftMono K] {v : Finset ι → K} :
    IsSubmodular (-v) ↔ ∀ S T, S ⊆ T → ∀ i ∉ T, v (insert i S) - v S ≤ v (insert i T) - v T := by
  simp only [isSubmodular_def, Pi.neg_apply, ← neg_add, neg_le_neg_iff,
    sub_le_iff_le_add, sub_add_eq_add_sub, le_sub_iff_add_le]
  change (∀ S T, v S + v T ≤ v (S ∪ T) + v (S ∩ T)) ↔ _
  constructor
  · intro h S T hST i hi
    have hu : insert i S ∪ T = insert i T := by grind
    have hd : insert i S ∩ T = S := by grind
    simpa only [hu, hd] using h (insert i S) T
  intro h S T
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hST : S ⊆ T
    · rw [Finset.union_eq_right.mpr hST, Finset.inter_eq_left.mpr hST, add_comm]
    obtain ⟨i, hi, hit⟩ := Finset.not_subset.mp hST
    -- Remove a player outside T, so the intersection does not change.
    have hm := h (S.erase i) (S.erase i ∪ T) Finset.subset_union_left i (by simp [hit])
    rw [← Finset.insert_union, Finset.insert_erase hi] at hm
    have hs := ih _ (Finset.erase_ssubset hi)
    rw [← Finset.insert_inter_of_notMem (s₁ := S.erase i) hit, Finset.insert_erase hi] at hs
    exact (add_le_add_iff_left (v (S.erase i) + v (S.erase i ∪ T))).mp (by
      convert add_le_add hs hm using 1 <;> abel)

/-- A constant function on a lattice is submodular. -/
@[simp]
theorem isSubmodular_const [Add K] [LE K] [@Std.Refl K (· ≤ ·)] [Lattice L] (c : K) :
    IsSubmodular (fun _ : L ↦ c) :=
  fun _ _ ↦ Std.le_refl _

/-- The sum of fixed weights over a finite set is submodular. In fact, its submodular inequality
is always an equality. -/
@[simp]
theorem isSubmodular_finsetSum {V : Type*} [DecidableEq V] [AddCommMonoid K] [LE K]
    [@Std.Refl K (· ≤ ·)] (f : V → K) : IsSubmodular (fun S : Finset V ↦ ∑ v ∈ S, f v) :=
  fun _ _ ↦ by rw [Finset.sum_union_inter]; exact Std.le_refl _

namespace IsSubmodular

/-- Extract the submodular inequality at a pair of lattice elements. -/
protected theorem apply [Add K] [LE K] [Lattice L] {f : L → K} (hf : IsSubmodular f)
    (a b : L) : f (a ⊔ b) + f (a ⊓ b) ≤ f a + f b :=
  (isSubmodular_def f).mp hf a b

/-- The pointwise sum of two submodular functions is submodular, for values in a commutative
additive semigroup with a transitive relation preserved by addition. Reflexivity is not
required. -/
theorem add [AddCommSemigroup K] [LE K] [IsTrans K (· ≤ ·)] [AddLeftMono K] [Lattice L]
    {f g : L → K} (hf : IsSubmodular f) (hg : IsSubmodular g) :
    IsSubmodular (fun a ↦ f a + g a) := fun a b ↦
  calc
    (f (a ⊔ b) + g (a ⊔ b)) + (f (a ⊓ b) + g (a ⊓ b)) =
        (f (a ⊔ b) + f (a ⊓ b)) + (g (a ⊔ b) + g (a ⊓ b)) := add_add_add_comm ..
    _ ≤ (f a + f b) + (g a + g b) := act_rel_act_of_rel_of_rel (mu := (· + ·)) (hf a b) (hg a b)
    _ = (f a + g a) + (f b + g b) := add_add_add_comm ..

/-- Precomposition with a lattice homomorphism (any map in a `LatticeHomClass`, such as an order
isomorphism) preserves submodularity. -/
theorem comp_latticeHom [Add K] [LE K] [Lattice L] [Lattice M] [FunLike F M L]
    [LatticeHomClass F M L] {f : L → K} (hf : IsSubmodular f) (g : F) :
    IsSubmodular (f ∘ g) := by
  intro a b
  simpa only [Function.comp_apply, map_sup, map_inf] using hf (g a) (g b)

/-- Uncrossing for a submodular function `f`. Suppose `IsMinOn f s a` and `IsMinOn f t b`, that
is, `f a ≤ f x` for every `x ∈ s` and `f b ≤ f x` for every `x ∈ t`; neither `a ∈ s` nor `b ∈ t`
is assumed. If the meet lies in `s` and the join lies in `t`, then the join minimizes `f` over `t`
and the meet minimizes it over `s`. Addition need not be commutative: it must preserve and reflect
the order on both sides. -/
theorem isMinOn_sup_inf [Add K] [Preorder K] [AddLeftMono K] [AddRightMono K]
    [AddLeftReflectLE K] [AddRightReflectLE K] [Lattice L] {f : L → K} (hf : IsSubmodular f)
    {s t : Set L} {a b : L} (hamin : IsMinOn f s a) (hbmin : IsMinOn f t b) (hsup : a ⊔ b ∈ t)
    (hinf : a ⊓ b ∈ s) : IsMinOn f t (a ⊔ b) ∧ IsMinOn f s (a ⊓ b) := by
  rw [isMinOn_iff] at hamin hbmin ⊢
  have hba : f (a ⊔ b) + f (a ⊓ b) ≤ f b + f a := by
    simpa only [sup_comm b a, inf_comm b a] using hf.apply b a
  have hsup_le : f (a ⊔ b) ≤ f b :=
    le_of_add_le_add_right (add_le_of_add_le_left hba (hamin _ hinf))
  have hinf_le : f (a ⊓ b) ≤ f a :=
    le_of_add_le_add_left (add_le_of_add_le_right hba (hbmin _ hsup))
  exact ⟨fun _ hc ↦ hsup_le.trans (hbmin _ hc), fun _ hc ↦ hinf_le.trans (hamin _ hc)⟩

/-- The minimizers of a submodular function over a sublattice form a sublattice. Membership in
this set records both membership in the original domain and minimality there. Addition need not
be commutative, but must preserve and reflect the order on both sides. -/
theorem isSublattice_minimizers [Add K] [Preorder K] [AddLeftMono K] [AddRightMono K]
    [AddLeftReflectLE K] [AddRightReflectLE K] [Lattice L] {f : L → K} (hf : IsSubmodular f)
    {s : Set L} (hs : IsSublattice s) :
    IsSublattice {a | a ∈ s ∧ IsMinOn f s a} := by
  constructor
  · rintro a ⟨ha, hamin⟩ b ⟨hb, hbmin⟩
    exact ⟨hs.supClosed ha hb,
      (hf.isMinOn_sup_inf hamin hbmin (hs.supClosed ha hb) (hs.infClosed ha hb)).1⟩
  · rintro a ⟨ha, hamin⟩ b ⟨hb, hbmin⟩
    exact ⟨hs.infClosed ha hb,
      (hf.isMinOn_sup_inf hamin hbmin (hs.supClosed ha hb) (hs.infClosed ha hb)).2⟩

/-- For a submodular set function, the increase from `S` to `S ∪ T` is at most the sum, over the
elements `x` of `T \ S`, of the increases from `S` to `insert x S`. -/
theorem sub_le_sum_insert_sub [AddCommGroup K] [Preorder K] [AddLeftMono K]
    {α : Type*} [DecidableEq α] {f : Finset α → K} (hf : IsSubmodular f) (S T : Finset α) :
    f (S ∪ T) - f S ≤ ∑ x ∈ T \ S, (f (insert x S) - f S) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    by_cases haS : a ∈ S
    · rwa [Finset.union_insert, Finset.insert_eq_of_mem (Finset.mem_union_left T haS),
        Finset.insert_sdiff_of_mem T haS]
    rw [Finset.insert_sdiff_of_notMem T haS,
      Finset.sum_insert fun h ↦ ha (Finset.mem_sdiff.mp h).1]
    have h := hf.apply (S ∪ T) (insert a S)
    rw [show S ∪ T ∪ insert a S = S ∪ insert a T by grind,
      show (S ∪ T) ∩ insert a S = S by grind] at h
    calc f (S ∪ insert a T) - f S = (f (S ∪ insert a T) + f S) - (f S + f S) :=
          (add_sub_add_right_eq_sub _ _ _).symm
      _ ≤ (f (S ∪ T) + f (insert a S)) - (f S + f S) := sub_le_sub_right h _
      _ = (f (insert a S) - f S) + (f (S ∪ T) - f S) := by
          rw [sub_add_sub_comm, add_comm (f (S ∪ T))]
      _ ≤ _ := add_le_add_right ih _

/-- For a submodular function `f` valued in an ordered cancellative additive monoid,
if no element of `T \ S` increases `f` when inserted into `S`, then adjoining `T` to `S`
does not increase `f`. -/
theorem union_le_of_insert_le [AddCommMonoid K] [Preorder K] [IsOrderedCancelAddMonoid K]
    {α : Type*} [DecidableEq α] {f : Finset α → K} (hf : IsSubmodular f)
    {S T : Finset α} (h : ∀ e ∈ T \ S, f (insert e S) ≤ f S) : f (S ∪ T) ≤ f S := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    have hT : f (S ∪ T) ≤ f S :=
      ih fun e he ↦ h e
        (Finset.sdiff_subset_sdiff (Finset.subset_insert a T) (Finset.Subset.refl S) he)
    by_cases haS : a ∈ S
    · rwa [Finset.union_insert, Finset.insert_eq_of_mem (Finset.mem_union_left T haS)]
    have hstep := hf.apply (S ∪ T) (insert a S)
    have hUnion : S ∪ T ∪ insert a S = S ∪ insert a T := by grind
    have hInter : (S ∪ T) ∩ insert a S = S := by grind
    rw [hUnion, hInter] at hstep
    have ha_le : f (insert a S) ≤ f S :=
      h a (Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self _ _, haS⟩)
    exact le_of_add_le_add_right (hstep.trans (add_le_add hT ha_le))

/-- If a cardinality-bounded submodular function agrees with cardinality on a finite set,
then it agrees with cardinality on every subset. -/
theorem eq_card_of_subset {α : Type*} [DecidableEq α] {r : Finset α → ℕ}
    (hsub : IsSubmodular r) (hcard : ∀ S, r S ≤ S.card) {I J : Finset α}
    (hJ : r J = J.card) (hIJ : I ⊆ J) : r I = I.card := by
  have h := hsub.apply (J \ I) I
  rw [Finset.sdiff_union_of_subset hIJ, Finset.sdiff_inter_self, hJ] at h
  have hc := Finset.card_sdiff_add_card_eq_card hIJ
  have hd := hcard (J \ I)
  exact (hcard I).antisymm (by omega)

open scoped Finset in
/-- **Shearer's inequality for set functions.** Let `f` be a monotone submodular function on the
finite subsets of `α` with `f ∅ = 0`, and let `F j`, for `j ∈ s`, be finite sets. If every element
of `U` lies in at least `k` of the sets `F j`, then `k • f U ≤ ∑ j ∈ s, f (F j)`. -/
theorem nsmul_le_sum_of_le_card_filter_mem [AddCommGroup K] [Preorder K]
    [AddLeftMono K] {α ι : Type*} [DecidableEq α] {f : Finset α → K}
    (hf : IsSubmodular f) (hmono : Monotone f) (h0 : f ∅ = 0) (s : Finset ι)
    (F : ι → Finset α) {U : Finset α} {k : ℕ}
    (hk : ∀ x ∈ U, k ≤ #{j ∈ s | x ∈ F j}) :
    k • f U ≤ ∑ j ∈ s, f (F j) := by
  -- Adding the elements of `U` one at a time, the increase of `f (F j ∩ U)` at an element of
  -- `F j` is at least the increase of `f U`, by submodularity. This is the argument of
  -- D. Galvin, *Three tutorial lectures on entropy and counting*, arXiv:1406.7872, Lemma 2.8,
  -- written for a general submodular function in place of entropy.
  suffices h : k • f U ≤ ∑ j ∈ s, f (F j ∩ U) from
    h.trans (Finset.sum_le_sum fun j _ ↦ hmono Finset.inter_subset_left)
  induction U using Finset.induction_on with
  | empty => simp [h0]
  | insert a U ha ih =>
    have hstep (j : ι) : f (F j ∩ U) + (if a ∈ F j then f (insert a U) - f U else 0) ≤
        f (F j ∩ insert a U) := by
      split_ifs with haF
      · have h := hf.apply (F j ∩ insert a U) U
        -- Since `a ∈ F j`, the join and meet of `F j ∩ insert a U` with `U` are `insert a U` and
        -- `F j ∩ U`; `IsSubmodular.apply` states them as lattice operations, so rewrite them.
        rw [show F j ∩ insert a U ⊔ U = insert a U by grind,
          show F j ∩ insert a U ⊓ U = F j ∩ U by grind] at h
        calc f (F j ∩ U) + (f (insert a U) - f U) = f (insert a U) + f (F j ∩ U) - f U := by
              abel
          _ ≤ f (F j ∩ insert a U) := sub_le_iff_le_add.mpr h
      · rw [Finset.inter_insert_of_notMem haF, add_zero]
    have hsum := Finset.sum_le_sum fun j (_ : j ∈ s) ↦ hstep j
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const] at hsum
    have hU : k • f U ≤ ∑ j ∈ s, f (F j ∩ U) :=
      ih fun x hx ↦ hk x (Finset.mem_insert_of_mem hx)
    have hinc : k • (f (insert a U) - f U) ≤ #{j ∈ s | a ∈ F j} • (f (insert a U) - f U) :=
      nsmul_le_nsmul_left (sub_nonneg.mpr (hmono (Finset.subset_insert a U)))
        (hk a (Finset.mem_insert_self a U))
    calc k • f (insert a U) = k • f U + k • (f (insert a U) - f U) := by
          rw [← nsmul_add, add_sub_cancel]
      _ ≤ _ := (add_le_add hU hinc).trans hsum

end IsSubmodular

namespace IsSymmSubmodular

/-- The posimodular inequality: a symmetric submodular function also satisfies the submodular
inequality with the two differences in place of the join and meet. -/
theorem sdiff_add_sdiff_le [Add K] [LE K] [BooleanAlgebra L] {f : L → K}
    (hf : IsSymmSubmodular f) (a b : L) : f (a \ b) + f (b \ a) ≤ f a + f b := by
  have h := hf.submodular.apply aᶜ b
  rw [← hf.symm (aᶜ ⊔ b), hf.symm a] at h
  simpa only [sdiff_eq, compl_sup, compl_compl, inf_comm] using h

end IsSymmSubmodular

end TauCeti
