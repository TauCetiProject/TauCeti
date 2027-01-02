/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.Basic.Finite.Sigma
import Mathlib.Algebra.Order.Group.Unbundled.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Data.Set.Finite.Range

/-!
# Finite subsets of a set as finsets of the subtype

A finite set `s ⊆ S` is the image under `Subtype.val` of a finset of the subtype `↥S` with the same
number of elements (`Set.Finite.exists_finset_subtype_image_val_eq`). This is the reading of a
finite set of elements of a subgroup, a submodule or any other set-like structure as a `Finset` of
that structure, which is the form the generation and rank statements over a `Finset` of a subgroup
take.

A finite family of finite sets has its index-element pairs enumerated by some `Fin m`
(`Set.exists_enumeration_finite_family`), and a function on a finite type factors as an injective
enumeration of its values after a surjection (`TauCeti.exists_embedding_fin_comp_eq`).
If two maps from the same finite type have the same range and one is injective, so is the other
(`Function.Injective.of_range_eq`).

If only finitely many points of a set have values of `f` below some cutoff, then `f` is bounded
below on that set (`Set.Finite.bddBelow_image_of_setOf_lt`); the dual statement bounds `f` above
(`Set.Finite.bddAbove_image_of_setOf_gt`). If two functions `f` and `g` with values in a linearly
ordered additive commutative group have only finitely many points with value below each cutoff, so
does `f x + g y` on pairs (`Set.Finite.setOf_and_add_lt`).

Finitely many upward-closed predicates on a nonempty directed preorder, each holding somewhere,
hold together at one point (`Set.Finite.exists_forall_of_forall_exists`). A function with values in
the image under a monotone map of a finite set of such a preorder is bounded above by one value of
that map (`Set.Finite.exists_forall_le_of_forall_mem_image`).

If two families agree with a third one at all but finitely many indices, then they agree with each
other at all but finitely many indices (`Set.Finite.setOf_ne_trans`). Replacing finitely many
entries of a family changes it at finitely many indices only (`Set.Finite.setOf_piecewise_ne`). The
family with one entry `x` and identities elsewhere is the identity at all but finitely many indices
(`Pi.finite_setOf_mulSingle_ne_one`).
A property of the families which agree with a given one at all but finitely many indices can be
proved by changing one value at a time, until the family becomes a fixed one
(`Set.Finite.induction_update`).

A set of integers is finite if its pullback to each residue class modulo a nonzero integer is
finite (`Set.Finite.of_finite_residue_classes`).

On a finite nonempty set, an integer function is, up to a unique constant, a unique `ℕ`-valued
function vanishing off the set and somewhere on it (`Set.Finite.existsUnique_eq_natCast_add_const`).

A finite, nonempty strict superlevel set gives an attained maximum with finitely many maximizers
and a gap to the remaining values (`Set.exists_isGreatest_image_and_gap_of_finite_superlevel`).
-/

public section

namespace Set

/-- If only finitely many points of `s` have values of `f` strictly above `a`, and at least one
does, then `f` attains a maximum `M` at finitely many points of `s`. All remaining values on `s`
are bounded by some `r` with `a ≤ r < M`. -/
theorem exists_isGreatest_image_and_gap_of_finite_superlevel {α β : Type*} [LinearOrder β]
    (s : Set α) (f : α → β) {a : β} (hfin : {x ∈ s | a < f x}.Finite)
    (hex : ∃ x ∈ s, a < f x) :
    ∃ r M, a ≤ r ∧ r < M ∧ IsGreatest (f '' s) M ∧
      {x ∈ s | f x = M}.Finite ∧ ∀ x ∈ s, f x ≠ M → f x ≤ r := by
  obtain ⟨m, hm, hmax⟩ := exists_max_image _ f hfin hex
  have haM : a < f m := hm.2
  have hM : IsGreatest (f '' s) (f m) := by
    refine ⟨⟨m, hm.1, rfl⟩, forall_mem_image.mpr fun x hx ↦ ?_⟩
    exact (le_or_gt (f x) a).elim (·.trans haM.le) fun h ↦ hmax x ⟨hx, h⟩
  let t := insert a ((f '' {x ∈ s | a < f x}) ∩ Iio (f m))
  have ht : t.Finite := ((hfin.image f).inter_of_left _).insert a
  obtain ⟨r, hr, hbound⟩ := exists_max_image t id ht ⟨a, mem_insert _ _⟩
  have har : a ≤ r := hbound a (mem_insert _ _)
  have hrM : r < f m := (mem_insert_iff.mp hr).elim (fun h ↦ h.symm ▸ haM) (·.2)
  refine ⟨r, f m, har, hrM, hM, hfin.subset (fun x hx ↦ ⟨hx.1, hx.2.symm ▸ haM⟩), ?_⟩
  intro x hx hne
  rcases le_or_gt (f x) a with h | h
  · exact h.trans har
  · have hlt : f x < f m := (hM.2 ⟨x, hx, rfl⟩).lt_of_ne hne
    exact hbound (f x) (mem_insert_of_mem _ ⟨⟨x, ⟨hx, h⟩, rfl⟩, hlt⟩)

end Set

namespace Set.Finite

variable {α : Type*} {S s : Set α}

/-- A finite set `s ⊆ S` is the image of a finset of the subtype `↥S` with `Nat.card s`
elements. -/
theorem exists_finset_subtype_image_val_eq (hs : s.Finite) (hsub : s ⊆ S) :
    ∃ t : Finset S, t.card = Nat.card s ∧ Subtype.val '' (t : Set S) = s := by
  lift s to Set S using hsub
  lift s to Finset S using Set.Finite.of_finite_image hs Subtype.val_injective.injOn
  exact ⟨s, by simp [Set.ncard_image_of_injective _ Subtype.val_injective], rfl⟩

variable {β γ : Type*}

/-- If only finitely many points `x` with `p x` have `f x` below a cutoff `C`, then `f` is bounded
below on these points. -/
@[to_dual bddAbove_image_of_setOf_gt /-- If only finitely many points `x` with `p x`
have `f x` above a cutoff `C`, then `f` is bounded above on these points. -/]
theorem bddBelow_image_of_setOf_lt [LinearOrder γ] {p : α → Prop} {f : α → γ} {C : γ}
    (hf : {x | p x ∧ f x < C}.Finite) : BddBelow (f '' {x | p x}) := by
  have : Nonempty γ := ⟨C⟩
  obtain ⟨m, hm⟩ := (hf.image f).bddBelow
  refine ⟨min m C, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rcases lt_or_ge (f x) C with hC | hC
  · exact (min_le_left _ _).trans (hm ⟨x, ⟨hx, hC⟩, rfl⟩)
  · exact (min_le_right _ _).trans hC

/-- If for each cutoff `C` only finitely many points `x` with `p x` have `f x < C`, and only
finitely many points `y` with `q y` have `g y < C`, then for each `C` only finitely many pairs
`(x, y)` with `p x` and `q y` have `f x + g y < C`. -/
theorem setOf_and_add_lt [AddCommGroup γ] [LinearOrder γ] [IsOrderedAddMonoid γ] {p : α → Prop}
    {q : β → Prop} {f : α → γ} {g : β → γ} (hf : ∀ C, {x | p x ∧ f x < C}.Finite)
    (hg : ∀ C, {y | q y ∧ g y < C}.Finite) (C : γ) :
    {z : α × β | (p z.1 ∧ q z.2) ∧ f z.1 + g z.2 < C}.Finite := by
  obtain ⟨m, hm⟩ := bddBelow_image_of_setOf_lt (hf 0)
  obtain ⟨m', hm'⟩ := bddBelow_image_of_setOf_lt (hg 0)
  refine ((hf (C - m')).prod (hg (C - m))).subset fun z ⟨⟨hp, hq⟩, hC⟩ => ?_
  have h₁ : m ≤ f z.1 := hm ⟨z.1, hp, rfl⟩
  have h₂ : m' ≤ g z.2 := hm' ⟨z.2, hq, rfl⟩
  exact ⟨⟨hp, lt_sub_iff_add_lt.2 ((add_le_add le_rfl h₂).trans_lt hC)⟩,
    ⟨hq, lt_sub_iff_add_lt'.2 ((add_le_add h₁ le_rfl).trans_lt hC)⟩⟩

/-- If each of finitely many upward-closed predicates `p i` on a nonempty directed preorder holds
somewhere, then they all hold at one common point. For instance, a bound for each of finitely many
quantities gives one bound for all of them. Over a compact set, with witnesses valid near each
point, the analogue is `IsCompact.exists_forall_of_forall_exists_eventually`. -/
theorem exists_forall_of_forall_exists [Preorder β] [IsDirectedOrder β] [Nonempty β]
    (hs : s.Finite) {p : α → β → Prop} (hp : ∀ i ∈ s, Monotone (p i))
    (h : ∀ i ∈ s, ∃ b, p i b) : ∃ b, ∀ i ∈ s, p i b := by
  choose! f hf using h
  -- A common upper bound of the finitely many witnesses `f i` is a common witness.
  obtain ⟨b, hb⟩ := (hs.image f).bddAbove
  exact ⟨b, fun i hi ↦ hp i hi (hb (mem_image_of_mem f hi)) (hf i hi)⟩

/-- If all the values of `f` lie in the image under a monotone map `g` of a finite set of a nonempty
directed preorder, then one value of `g` bounds `f` from above. For instance, a function to
`WithTop β` with values in a finite set of elements of `β` is bounded by an element of `β`. -/
theorem exists_forall_le_of_forall_mem_image {ι : Sort*} [Preorder β] [IsDirectedOrder β]
    [Nonempty β] {t : Set β} (ht : t.Finite) [Preorder γ] {g : β → γ} (hg : Monotone g)
    {f : ι → γ} (h : ∀ x, f x ∈ g '' t) : ∃ b, ∀ x, f x ≤ g b := by
  obtain ⟨b, hb⟩ := ht.bddAbove
  refine ⟨b, fun x ↦ ?_⟩
  obtain ⟨y, hy, hyx⟩ := h x
  exact hyx ▸ hg (hb hy)

/-- If the families `f` and `u` agree at all but finitely many indices, and so do `u` and `v`, then
so do `f` and `v`. -/
theorem setOf_ne_trans {δ : α → Type*} {f u v : ∀ i, δ i} (h : {i | f i ≠ u i}.Finite)
    (h' : {i | u i ≠ v i}.Finite) : {i | f i ≠ v i}.Finite :=
  (h.union h').subset fun _ hi ↦ not_and_or.1 fun hn ↦ hi (hn.1.trans hn.2)

/-- Replacing the entries of a dependent function at finitely many indices preserves agreement with
another function outside a finite set. -/
theorem setOf_piecewise_ne {δ : α → Type*} {f w : ∀ i, δ i} (hf : {i | f i ≠ w i}.Finite)
    (s : Finset α) [∀ i, Decidable (i ∈ s)] (g : ∀ i, δ i) :
    {i | s.piecewise g f i ≠ w i}.Finite :=
  setOf_ne_trans (s.finite_toSet.subset fun _ hi ↦ by_contra fun h ↦
    hi (s.piecewise_eq_of_notMem g f h)) hf

/-- Updating a dependent function at one index preserves agreement with another
function outside a finite set. -/
theorem setOf_update_ne [DecidableEq α] {δ : α → Type*} {f w : ∀ i, δ i}
    (hf : {i | f i ≠ w i}.Finite) (j : α) (x : δ j) :
    {i | Function.update f j x i ≠ w i}.Finite := by
  simpa only [Finset.piecewise_singleton, Function.update_self] using
    hf.setOf_piecewise_ne {j} (Function.update f j x)

/-- **Induction on the number of indices at which a dependent function differs from a fixed one**:
if a property of the functions `f` which differ from `w` at finitely many indices holds for `f₀`,
and holds for `f` whenever it holds after one value of `f` is replaced by that of `f₀`, then it
holds for all `f`. -/
theorem induction_update [DecidableEq α] {δ : α → Type*} {f₀ w : ∀ i, δ i}
    {motive : ∀ f : ∀ i, δ i, {i | f i ≠ w i}.Finite → Prop} (hf₀ : {i | f₀ i ≠ w i}.Finite)
    (base : motive f₀ hf₀)
    (step : ∀ f hf j, motive (Function.update f j (f₀ j)) (setOf_update_ne hf j _) → motive f hf)
    (f : ∀ i, δ i) (hf : {i | f i ≠ w i}.Finite) : motive f hf := by
  have hfin : {i | f i ≠ f₀ i}.Finite := hf.setOf_ne_trans (hf₀.subset fun _ h h' ↦ h h'.symm)
  generalize hS : hfin.toFinset = S
  replace hS (i : α) : f i ≠ f₀ i ↔ i ∈ S := by simp [← hS]
  clear hfin
  induction S using Finset.induction_on generalizing f with
  | empty =>
    obtain rfl : f = f₀ := funext fun i ↦ by simpa using hS i
    exact base
  | insert j S hj ih =>
    refine step f hf j (ih _ _ fun i ↦ ?_)
    obtain rfl | hij := eq_or_ne i j
    · simp [hj]
    · simpa [hij] using hS i

/-- The family `Pi.mulSingle i x` differs from the identity at finitely many indices. -/
theorem _root_.Pi.finite_setOf_mulSingle_ne_one {ι : Type*} [DecidableEq ι] {M : ι → Type*}
    [∀ i, One (M i)] (i : ι) (x : M i) : {j | Pi.mulSingle i x j ≠ 1}.Finite :=
  (Set.finite_singleton i).subset fun _ hj ↦ by_contra fun h ↦ hj (Pi.mulSingle_eq_of_ne h x)

/-- A set of integers is finite if its pullback along each residue-class parametrization
`q ↦ r + N * q` modulo a nonzero integer `N` is finite. -/
theorem of_finite_residue_classes {N : ℤ} (hN : N ≠ 0) {s : Set ℤ}
    (h : ∀ r, {q : ℤ | r + N * q ∈ s}.Finite) : s.Finite := by
  refine ((Set.finite_iUnion fun r : Finset.Ico (0 : ℤ) N.natAbs ↦
    (h r).image fun q ↦ (r : ℤ) + N * q)).subset ?_
  intro m hm
  have hr : m % N ∈ Finset.Ico (0 : ℤ) N.natAbs :=
    Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ hN, Int.emod_lt _ hN⟩
  refine Set.mem_iUnion.mpr ⟨⟨_, hr⟩, m / N, ?_, Int.emod_add_mul_ediv m N⟩
  simpa only [Set.mem_ofPred_eq, Int.emod_add_mul_ediv] using hm

/-- **Normalized representatives of integer functions modulo constants.** On a finite nonempty set
`s`, every integer function `u` differs on `s` by a unique constant from a unique function
`v : α → ℕ` that vanishes off `s` and at some point of `s`; the constant is the minimum of `u` on
`s`. -/
theorem existsUnique_eq_natCast_add_const (hs : s.Finite) (hne : s.Nonempty) (u : α → ℤ) :
    ∃! v : α → ℕ, (∀ e ∉ s, v e = 0) ∧ (∃ e ∈ s, v e = 0) ∧ ∃ c : ℤ, ∀ e ∈ s, u e = v e + c := by
  classical
  obtain ⟨m, hm, hmin⟩ := Set.exists_min_image s u hs hne
  refine ⟨fun e ↦ if e ∈ s then (u e - u m).toNat else 0,
    ⟨fun e he ↦ by simp [he], ⟨m, hm, by simp [hm]⟩, ⟨u m, fun e he ↦ ?_⟩⟩, ?_⟩
  · simp only [he, ite_true]
    have := hmin e he
    omega
  · rintro v ⟨hv0, ⟨e₀, he₀, hve₀⟩, c, hc⟩
    -- The constant `c` is the minimum `u m` of `u` on `s`.
    have hcm : c = u m := le_antisymm (by have := hc m hm; omega)
      (by have := hc e₀ he₀; have := hmin e₀ he₀; omega)
    funext e
    by_cases he : e ∈ s
    · have := hc e he
      simp only [he, ite_true]
      omega
    · simp [he, hv0 e he]

end Set.Finite

/-- A finite family of finite sets admits an enumeration of its index-element pairs. -/
theorem Set.exists_enumeration_finite_family {ι A : Type*} [Finite ι] (T : ι → Set A)
    (hTfin : ∀ i, (T i).Finite) :
    ∃ (m : ℕ) (idx : Fin m → ι) (t : Fin m → A), (∀ j, t j ∈ T (idx j)) ∧
      ∀ i, ∀ a ∈ T i, ∃ j, idx j = i ∧ t j = a := by
  have : ∀ i, Finite (T i) := fun i ↦ (hTfin i).to_subtype
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin ((i : ι) × T i)
  exact ⟨m, fun j ↦ (e.symm j).1, fun j ↦ (e.symm j).2, fun j ↦ (e.symm j).2.property,
    fun i a ha ↦ ⟨e ⟨i, a, ha⟩, by simp,
      congrArg (fun x : (i : ι) × T i ↦ (x.2 : A)) (e.symm_apply_apply _)⟩⟩

/-- If two maps from the same finite type have the same range and one is injective, so is the
other. -/
theorem Function.Injective.of_range_eq {ι β : Type*} [Finite ι] {f g : ι → β}
    (hf : Function.Injective f) (h : Set.range f = Set.range g) : Function.Injective g := by
  have e : ι ≃ Set.range g :=
    (Equiv.ofInjective f hf).trans (Equiv.subtypeEquivRight fun x => by rw [h])
  exact Subtype.val_injective.comp
    ((Finite.injective_iff_surjective_of_equiv e).2 Set.rangeFactorization_surjective)

namespace TauCeti

/-- A function `h` from a finite type factors as an injective enumeration `b : Fin m ↪ γ` of its
values after a surjection `g` onto `Fin m`. -/
theorem exists_embedding_fin_comp_eq {δ γ : Type*} [Finite δ] (h : δ → γ) :
    ∃ (m : ℕ) (b : Fin m ↪ γ) (g : δ → Fin m), b ∘ g = h ∧ g.Surjective := by
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin (Set.range h)
  exact ⟨m, e.symm.toEmbedding.trans (.subtype _), e ∘ Set.rangeFactorization h,
    by ext; simp, e.surjective.comp Set.rangeFactorization_surjective⟩

end TauCeti
