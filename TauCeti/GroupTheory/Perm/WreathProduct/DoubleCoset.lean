/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.GroupTheory.Perm.WreathProduct.Basic
import Mathlib.Data.Set.Card
import TauCeti.GroupTheory.Perm.FiberSubgroup

/-!
# Double cosets of block subgroups in wreath products

For a colouring `c : ι → κ`, the elements of the wreath product `WreathProduct D ι` whose top
permutation preserves the colour of every point form a subgroup. For a subset `A ⊆ ι`, the block
subgroup consists of those elements whose top permutation preserves `A` and its complement.

On a finite index type, the double cosets of two block subgroups are classified by `2 × 2`
contingency tables. The subgroup associated to a colouring is the product of the wreath products
on its fibres, which describes the intersections appearing in Mackey's formula.

## Main definitions

* `TauCeti.WreathProduct.colorSubgroup`: elements whose top permutation preserves a colouring.
* `TauCeti.WreathProduct.blockSubgroup`: elements whose top permutation preserves a subset.
* `TauCeti.WreathProduct.wreathContingency`: the four counts associated to an element.
* `TauCeti.WreathProduct.ContingencyTables`: nonnegative integer tables with prescribed margins.

## Main results

* `TauCeti.WreathProduct.wreath_doubleCoset_iff`: two elements lie in the same double coset if and
  only if they have the same contingency table.
* `TauCeti.WreathProduct.exists_wreathDoubleCosetEquiv`: the double cosets correspond to all
  contingency tables with the given margins.
* `TauCeti.WreathProduct.nonempty_colorSubgroup_mulEquiv`: decomposition over the fibres of a
  colouring.
* `TauCeti.WreathProduct.mem_wreath_intersection_iff`: the intersection of a block subgroup with a
  conjugate block subgroup is a subgroup associated to a colouring with four colours.

## References

* D. Grinberg and V. Reiner, *Hopf algebras in combinatorics*, arXiv:1409.8356, 2014,
  Proposition 4.3.7 and §4.5.
-/

public section

namespace TauCeti.WreathProduct

variable {D : Type*} [Group D] {ι : Type*}

variable (D) in
/-- The subgroup of elements of the wreath product whose top permutation preserves the colouring
`c`. It contains the whole base group. -/
def colorSubgroup {κ : Type*} (c : ι → κ) : Subgroup (WreathProduct D ι) where
  carrier := {w | ∀ x, c (w.right x) = c x}
  mul_mem' {a b} ha hb x := by
    simpa only [SemidirectProduct.mul_right, Equiv.Perm.mul_apply] using (ha _).trans (hb x)
  one_mem' x := by simp
  inv_mem' {a} ha x := by
    have h := ha (a.right.symm x)
    simpa only [SemidirectProduct.inv_right, Equiv.Perm.inv_def, Equiv.apply_symm_apply] using
      h.symm

variable (D) in
/-- The block subgroup of elements of the wreath product whose top permutation preserves the set
`A`. It contains the whole base group. -/
def blockSubgroup (A : Set ι) : Subgroup (WreathProduct D ι) where
  carrier := {w | ∀ x, w.right x ∈ A ↔ x ∈ A}
  mul_mem' {a b} ha hb x := by
    simpa only [SemidirectProduct.mul_right, Equiv.Perm.mul_apply] using (ha _).trans (hb x)
  one_mem' x := by simp
  inv_mem' {a} ha x := by
    have h := ha (a.right.symm x)
    simpa only [SemidirectProduct.inv_right, Equiv.Perm.inv_def, Equiv.apply_symm_apply] using
      h.symm

@[simp]
theorem mem_colorSubgroup_iff {κ : Type*} {c : ι → κ} {w : WreathProduct D ι} :
    w ∈ colorSubgroup D c ↔ ∀ x, c (w.right x) = c x :=
  Iff.rfl -- characteristic lemma: membership is defined by this predicate

@[simp]
theorem mem_blockSubgroup_iff {A : Set ι} {w : WreathProduct D ι} :
    w ∈ blockSubgroup D A ↔ ∀ x, w.right x ∈ A ↔ x ∈ A :=
  Iff.rfl -- characteristic lemma: membership is defined by this predicate

/-- A block subgroup is the colour-preserving subgroup for the indicator of the block. -/
theorem blockSubgroup_eq_colorSubgroup (A : Set ι) :
    blockSubgroup D A =
      colorSubgroup D (fun x ↦ @decide (x ∈ A) (Classical.propDecidable _)) := by
  ext w
  simp [decide_eq_decide]

/-- An element of the base group, that is, an element with trivial top permutation, lies in
every block subgroup. -/
theorem mem_blockSubgroup_of_right_eq_one {A : Set ι} {w : WreathProduct D ι} (h : w.right = 1) :
    w ∈ blockSubgroup D A := by
  simp [h]

/-- The contingency table of `g` relative to two subsets. Its four entries count the points of `C`
sent into `A`, the points of `C` sent outside `A`, the points outside `C` sent into `A`, and the
points outside `C` sent outside `A`, in that order. -/
noncomputable def wreathContingency (A C : Set ι) (g : WreathProduct D ι) :
    ℕ × ℕ × ℕ × ℕ :=
  (Nat.card {x : ι // x ∈ C ∧ g.right x ∈ A},
   Nat.card {x : ι // x ∈ C ∧ g.right x ∉ A},
   Nat.card {x : ι // x ∉ C ∧ g.right x ∈ A},
   Nat.card {x : ι // x ∉ C ∧ g.right x ∉ A})

theorem wreathContingency_def (A C : Set ι) (g : WreathProduct D ι) :
    wreathContingency A C g =
      (Nat.card {x : ι // x ∈ C ∧ g.right x ∈ A},
       Nat.card {x : ι // x ∈ C ∧ g.right x ∉ A},
       Nat.card {x : ι // x ∉ C ∧ g.right x ∈ A},
       Nat.card {x : ι // x ∉ C ∧ g.right x ∉ A}) := (rfl)

/-- The nonnegative integer `2 × 2` tables whose row sums are the cardinalities of `C` and its
complement and whose column sums are the cardinalities of `A` and its complement. -/
def ContingencyTables (A C : Set ι) : Set (ℕ × ℕ × ℕ × ℕ) :=
  {t | t.1 + t.2.1 = Nat.card C ∧
       t.2.2.1 + t.2.2.2 = Nat.card (Cᶜ : Set ι) ∧
       t.1 + t.2.2.1 = Nat.card A ∧
       t.2.1 + t.2.2.2 = Nat.card (Aᶜ : Set ι)}

@[simp]
theorem mem_contingencyTables_iff {A C : Set ι} {t : ℕ × ℕ × ℕ × ℕ} :
    t ∈ ContingencyTables A C ↔
      t.1 + t.2.1 = Nat.card C ∧
      t.2.2.1 + t.2.2.2 = Nat.card (Cᶜ : Set ι) ∧
      t.1 + t.2.2.1 = Nat.card A ∧
      t.2.1 + t.2.2.2 = Nat.card (Aᶜ : Set ι) :=
  Iff.rfl -- characteristic lemma: membership is defined by this predicate

section Counting

private theorem card_transport (σ : Equiv.Perm ι) (p q : ι → Prop) :
    Nat.card {x : ι // p x ∧ q (σ x)} = Nat.card {x : ι // q x ∧ p (σ.symm x)} :=
  Nat.card_congr (σ.subtypeEquiv fun x ↦ by simp [and_comm])

open Classical in
private theorem card_split {α : Type*} [Finite α] (p q : α → Prop) :
    Nat.card {x : α // p x ∧ q x} + Nat.card {x : α // p x ∧ ¬ q x} =
      Nat.card {x : α // p x} := by
  let e : {x : α // p x ∧ q x} ⊕ {x : α // p x ∧ ¬ q x} ≃ {x : α // p x} :=
    { toFun := Sum.elim (fun x ↦ ⟨x.val, x.property.1⟩) (fun x ↦ ⟨x.val, x.property.1⟩)
      invFun := fun x ↦
        if h : q x.val then Sum.inl ⟨x.val, x.property, h⟩
        else Sum.inr ⟨x.val, x.property, h⟩
      left_inv := by
        rintro (⟨x, hp, hq⟩ | ⟨x, hp, hq⟩)
        · simp [hq]
        · simp [hq]
      right_inv := by
        intro x
        by_cases h : q x.val <;> simp [h] }
  rw [← Nat.card_sum, Nat.card_congr e]

/-- Every contingency table arising from an element has the prescribed row and column sums. -/
theorem wreathContingency_mem_contingencyTables [Finite ι] (A C : Set ι)
    (g : WreathProduct D ι) : wreathContingency A C g ∈ ContingencyTables A C := by
  simp only [wreathContingency_def, mem_contingencyTables_iff]
  refine ⟨card_split (fun x ↦ x ∈ C) (fun x ↦ g.right x ∈ A),
    card_split (fun x ↦ x ∉ C) (fun x ↦ g.right x ∈ A), ?_, ?_⟩
  · rw [card_transport g.right (fun x ↦ x ∈ C), card_transport g.right (fun x ↦ x ∉ C)]
    exact card_split (fun x ↦ x ∈ A) (fun x ↦ g.right.symm x ∈ C)
  · rw [card_transport g.right (fun x ↦ x ∈ C) (fun x ↦ x ∉ A),
      card_transport g.right (fun x ↦ x ∉ C) (fun x ↦ x ∉ A)]
    exact card_split (fun x ↦ x ∉ A) (fun x ↦ g.right.symm x ∈ C)

/-- The contingency table is invariant under multiplication by the block subgroups on either
side. -/
theorem wreathContingency_mul_mul {A C : Set ι} {h k : WreathProduct D ι}
    (hh : h ∈ blockSubgroup D A) (hk : k ∈ blockSubgroup D C) (g : WreathProduct D ι) :
    wreathContingency A C (h * g * k) = wreathContingency A C g := by
  have key (p q : ι → Prop) (hp : ∀ x, p (k.right x) ↔ p x)
      (hq : ∀ x, q (h.right x) ↔ q x) :
      Nat.card {x : ι // p x ∧ q ((h * g * k).right x)} =
        Nat.card {x : ι // p x ∧ q (g.right x)} :=
    Nat.card_congr (k.right.subtypeEquiv fun x ↦ by
      simp only [SemidirectProduct.mul_right, Equiv.Perm.mul_apply, hp, hq])
  have hA := mem_blockSubgroup_iff.mp hh
  have hC := mem_blockSubgroup_iff.mp hk
  simp only [wreathContingency_def, Prod.mk.injEq]
  exact ⟨key (fun x ↦ x ∈ C) (fun x ↦ x ∈ A) hC hA,
    key (fun x ↦ x ∈ C) (fun x ↦ x ∉ A) hC (fun x ↦ not_congr (hA x)),
    key (fun x ↦ x ∉ C) (fun x ↦ x ∈ A) (fun x ↦ not_congr (hC x)) hA,
    key (fun x ↦ x ∉ C) (fun x ↦ x ∉ A) (fun x ↦ not_congr (hC x))
      (fun x ↦ not_congr (hA x))⟩

private noncomputable def glue [Finite ι] {κ : Type*} {f f' : ι → κ}
    (h : ∀ c, Nat.card {x // f x = c} = Nat.card {x // f' x = c}) :
    {σ : Equiv.Perm ι // ∀ x, f' (σ x) = f x} := by
  letI := fun c : κ ↦ Fintype.ofFinite {x // f x = c}
  letI := fun c : κ ↦ Fintype.ofFinite {x // f' x = c}
  let e : ∀ c, {x // f x = c} ≃ {x // f' x = c} := fun c ↦
    Fintype.equivOfCardEq (by
      simpa only [← Nat.card_eq_fintype_card] using h c)
  exact ⟨Equiv.ofFiberEquiv e, Equiv.ofFiberEquiv_map e⟩

open Classical in
private theorem card_pair_decide (A C : Set ι) (σ τ : Equiv.Perm ι)
    (he : (Nat.card {x : ι // x ∈ C ∧ σ x ∈ A}, Nat.card {x : ι // x ∈ C ∧ σ x ∉ A},
      Nat.card {x : ι // x ∉ C ∧ σ x ∈ A}, Nat.card {x : ι // x ∉ C ∧ σ x ∉ A}) =
      (Nat.card {x : ι // x ∈ C ∧ τ x ∈ A}, Nat.card {x : ι // x ∈ C ∧ τ x ∉ A},
      Nat.card {x : ι // x ∉ C ∧ τ x ∈ A}, Nat.card {x : ι // x ∉ C ∧ τ x ∉ A}))
    (b : Bool × Bool) :
    Nat.card {x : ι // (decide (x ∈ C), decide (σ x ∈ A)) = b} =
      Nat.card {x : ι // (decide (x ∈ C), decide (τ x ∈ A)) = b} := by
  simp only [Prod.mk.injEq] at he
  have hid (ρ : Equiv.Perm ι) (p q : Bool) (p' q' : ι → Prop)
      (hp : ∀ x, decide (x ∈ C) = p ↔ p' x) (hq : ∀ x, decide (x ∈ A) = q ↔ q' x) :
      Nat.card {x : ι // (decide (x ∈ C), decide (ρ x ∈ A)) = (p, q)} =
        Nat.card {x : ι // p' x ∧ q' (ρ x)} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ by simp [Prod.ext_iff, hp, hq])
  rcases b with ⟨b₁, b₂⟩
  cases b₁ <;> cases b₂
  · rw [hid σ false false (fun x ↦ x ∉ C) (fun x ↦ x ∉ A) (by simp) (by simp),
      hid τ false false (fun x ↦ x ∉ C) (fun x ↦ x ∉ A) (by simp) (by simp)]
    exact he.2.2.2
  · rw [hid σ false true (fun x ↦ x ∉ C) (fun x ↦ x ∈ A) (by simp) (by simp),
      hid τ false true (fun x ↦ x ∉ C) (fun x ↦ x ∈ A) (by simp) (by simp)]
    exact he.2.2.1
  · rw [hid σ true false (fun x ↦ x ∈ C) (fun x ↦ x ∉ A) (by simp) (by simp),
      hid τ true false (fun x ↦ x ∈ C) (fun x ↦ x ∉ A) (by simp) (by simp)]
    exact he.2.1
  · rw [hid σ true true (fun x ↦ x ∈ C) (fun x ↦ x ∈ A) (by simp) (by simp),
      hid τ true true (fun x ↦ x ∈ C) (fun x ↦ x ∈ A) (by simp) (by simp)]
    exact he.1

open Classical in
private theorem exists_mul_mul_of_wreathContingency_eq [Finite ι] {A C : Set ι}
    {g g' : WreathProduct D ι} (he : wreathContingency A C g = wreathContingency A C g') :
    ∃ h ∈ blockSubgroup D A, ∃ k ∈ blockSubgroup D C, g' = h * g * k := by
  obtain ⟨κ, hκ⟩ := glue (f := fun x ↦ (decide (x ∈ C), decide (g.right x ∈ A)))
    (f' := fun x ↦ (decide (x ∈ C), decide (g'.right x ∈ A)))
    (card_pair_decide A C g.right g'.right he)
  have hκA (x : ι) : g'.right (κ x) ∈ A ↔ g.right x ∈ A := by
    simpa using congrArg Prod.snd (hκ x)
  let μ : Equiv.Perm ι := g'.right * κ * g.right⁻¹
  have hμ (y : ι) : μ y ∈ A ↔ y ∈ A := by
    obtain ⟨x, rfl⟩ := g.right.surjective y
    simpa [μ, Equiv.Perm.mul_apply, Equiv.Perm.inv_def] using hκA x
  have hκinv : κ⁻¹ ∈ fiberSubgroup (fun x ↦ decide (x ∈ C)) := by
    rw [Subgroup.inv_mem_iff, mem_fiberSubgroup]
    intro x
    exact congrArg (fun b : Bool × Bool ↦ b.1) (hκ x)
  have hk : (SemidirectProduct.inr κ⁻¹ : WreathProduct D ι) ∈ blockSubgroup D C := by
    simp only [mem_blockSubgroup_iff, SemidirectProduct.right_inr]
    intro x
    simpa using mem_fiberSubgroup.mp hκinv x
  have hh : (SemidirectProduct.inr μ : WreathProduct D ι) ∈ blockSubgroup D A := by
    simpa using hμ
  let g₀ : WreathProduct D ι :=
    SemidirectProduct.inr μ * g * SemidirectProduct.inr κ⁻¹
  have hg₀ : g₀.right = g'.right := by
    simp [g₀, μ, mul_assoc]
  have hb : g' * g₀⁻¹ ∈ blockSubgroup D A := by
    apply mem_blockSubgroup_of_right_eq_one
    simp [hg₀]
  refine ⟨g' * g₀⁻¹ * SemidirectProduct.inr μ, mul_mem hb hh,
    SemidirectProduct.inr κ⁻¹, hk, ?_⟩
  simp [g₀, mul_assoc]

/-- Two elements of a wreath product on a finite index type lie in the same double coset of two
block subgroups if and only if they have the same contingency table. -/
theorem wreath_doubleCoset_iff [Finite ι] (A C : Set ι) (g g' : WreathProduct D ι) :
    (∃ h ∈ blockSubgroup D A, ∃ k ∈ blockSubgroup D C, g' = h * g * k) ↔
      wreathContingency A C g = wreathContingency A C g' := by
  refine ⟨?_, exists_mul_mul_of_wreathContingency_eq⟩
  rintro ⟨h, hh, k, hk, rfl⟩
  exact (wreathContingency_mul_mul hh hk g).symm

open Classical in
private noncomputable def sourceColor (C U V : Set ι) (x : ι) : Bool × Bool :=
  if x ∈ C then (if x ∈ U then (true, true) else (true, false))
  else (if x ∈ V then (false, true) else (false, false))

open Classical in
private noncomputable def targetColor (A U V : Set ι) (x : ι) : Bool × Bool :=
  if x ∈ A then (if x ∈ U then (true, true) else (false, true))
  else (if x ∈ V then (true, false) else (false, false))

private theorem card_sourceColor {C U V : Set ι} (hU : U ⊆ C)
    (hV : V ⊆ Cᶜ) (b : Bool × Bool) :
    Nat.card {x // sourceColor C U V x = b} =
      if b.1 then (if b.2 then U.ncard else (C \ U).ncard)
      else (if b.2 then V.ncard else (Cᶜ \ V).ncard) := by
  rcases b with ⟨b₁, b₂⟩
  cases b₁ <;> cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    refine Nat.card_congr (Equiv.subtypeEquivRight ?_) <;> intro x <;>
    simp only [sourceColor]
  all_goals grind

private theorem card_targetColor {A U V : Set ι} (hU : U ⊆ A)
    (hV : V ⊆ Aᶜ) (b : Bool × Bool) :
    Nat.card {x // targetColor A U V x = b} =
      if b.1 then (if b.2 then U.ncard else V.ncard)
      else (if b.2 then (A \ U).ncard else (Aᶜ \ V).ncard) := by
  rcases b with ⟨b₁, b₂⟩
  cases b₁ <;> cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    refine Nat.card_congr (Equiv.subtypeEquivRight ?_) <;> intro x <;>
    simp only [targetColor]
  all_goals grind

open Classical in
private theorem exists_perm_sourceColor_targetColor [Finite ι] {A C : Set ι}
    {i j k l : ℕ} (ht : (i, j, k, l) ∈ ContingencyTables A C) :
    ∃ (U V : Set ι) (σ : Equiv.Perm ι), U ⊆ C ∧ V ⊆ Cᶜ ∧
      U.ncard = i ∧ (C \ U).ncard = j ∧ V.ncard = k ∧ (Cᶜ \ V).ncard = l ∧
      ∀ x, sourceColor C U V x = (decide (x ∈ C), decide (σ x ∈ A)) := by
  simp only [mem_contingencyTables_iff] at ht
  obtain ⟨hi1, hi2, hi3, hi4⟩ := ht
  have hn (s : Set ι) : s.ncard = Nat.card s := Nat.card_coe_set_eq s
  obtain ⟨U, hU, hUc⟩ := Set.exists_subset_card_eq (s := C) (n := i) (by rw [hn]; omega)
  obtain ⟨V, hV, hVc⟩ := Set.exists_subset_card_eq (s := Cᶜ) (n := k) (by rw [hn]; omega)
  obtain ⟨U', hU', hU'c⟩ := Set.exists_subset_card_eq (s := A) (n := i) (by rw [hn]; omega)
  obtain ⟨V', hV', hV'c⟩ := Set.exists_subset_card_eq (s := Aᶜ) (n := j) (by rw [hn]; omega)
  have h1 := Set.ncard_sdiff_add_ncard_of_subset hU
  have h2 := Set.ncard_sdiff_add_ncard_of_subset hV
  have h3 := Set.ncard_sdiff_add_ncard_of_subset hU'
  have h4 := Set.ncard_sdiff_add_ncard_of_subset hV'
  simp only [← hn] at hi1 hi2 hi3 hi4
  obtain ⟨σ, hσ⟩ := glue (f := sourceColor C U V) (f' := targetColor A U' V') (by
    intro b
    rw [card_sourceColor hU hV, card_targetColor hU' hV']
    rcases b with ⟨b₁, b₂⟩
    cases b₁ <;> cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega)
  have hs (x : ι) : (sourceColor C U V x).1 = decide (x ∈ C) := by
    by_cases hx : x ∈ C <;> by_cases hu : x ∈ U <;> by_cases hv : x ∈ V <;>
      simp [sourceColor, hx, hu, hv]
  have ht' (x : ι) : (targetColor A U' V' x).2 = decide (x ∈ A) := by
    by_cases hx : x ∈ A <;> by_cases hu : x ∈ U' <;> by_cases hv : x ∈ V' <;>
      simp [targetColor, hx, hu, hv]
  have hc (x : ι) :
      sourceColor C U V x = (decide (x ∈ C), decide (σ x ∈ A)) := by
    apply Prod.ext (hs x)
    rw [← ht' (σ x), hσ x]
  exact ⟨U, V, σ, hU, hV, hUc, by omega, hVc, by omega, hc⟩

/-- Every nonnegative integer table with the cardinalities of the blocks and their complements
as margins is the contingency table of some element of the wreath product. -/
theorem exists_wreathContingency_eq [Finite ι] {A C : Set ι}
    {t : ℕ × ℕ × ℕ × ℕ} (ht : t ∈ ContingencyTables A C) :
    ∃ g : WreathProduct D ι, wreathContingency A C g = t := by
  classical
  obtain ⟨i, j, k, l⟩ := t
  obtain ⟨U, V, σ, hU, hV, hUc, hU2, hVc, hV2, hc⟩ :=
    exists_perm_sourceColor_targetColor ht
  refine ⟨SemidirectProduct.inr σ, ?_⟩
  have fib (b₁ b₂ : Bool) (p q : ι → Prop)
      (hp : ∀ x, decide (x ∈ C) = b₁ ↔ p x) (hq : ∀ x, decide (x ∈ A) = b₂ ↔ q x) :
      Nat.card {x : ι // p x ∧ q ((SemidirectProduct.inr σ : WreathProduct D ι).right x)} =
        if b₁ then (if b₂ then U.ncard else (C \ U).ncard)
        else (if b₂ then V.ncard else (Cᶜ \ V).ncard) := by
    rw [← card_sourceColor hU hV (b₁, b₂)]
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro x
    simp only [hc, Prod.ext_iff, hp, hq, SemidirectProduct.right_inr]
  simp only [wreathContingency_def, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [fib true true (fun x ↦ x ∈ C) (fun x ↦ x ∈ A) (by simp) (by simp)]
    simpa using hUc
  · rw [fib true false (fun x ↦ x ∈ C) (fun x ↦ x ∉ A) (by simp) (by simp)]
    simpa using hU2
  · rw [fib false true (fun x ↦ x ∉ C) (fun x ↦ x ∈ A) (by simp) (by simp)]
    simpa using hVc
  · rw [fib false false (fun x ↦ x ∉ C) (fun x ↦ x ∉ A) (by simp) (by simp)]
    simpa using hV2

/-- On a finite index type, the double cosets of two block subgroups correspond bijectively, via
the contingency table, to the nonnegative integer tables with the cardinalities of the blocks and
their complements as margins. -/
theorem exists_wreathDoubleCosetEquiv [Finite ι] (A C : Set ι) :
    ∃ e : DoubleCoset.Quotient (blockSubgroup D A : Set (WreathProduct D ι))
        (blockSubgroup D C : Set (WreathProduct D ι)) ≃ ContingencyTables A C,
      ∀ g, (e (DoubleCoset.mk _ _ g) : ℕ × ℕ × ℕ × ℕ) = wreathContingency A C g := by
  let f : DoubleCoset.Quotient (blockSubgroup D A : Set (WreathProduct D ι))
      (blockSubgroup D C : Set (WreathProduct D ι)) → ContingencyTables A C :=
    Quotient.lift (s := DoubleCoset.setoid _ _)
      (fun g ↦ ⟨wreathContingency A C g, wreathContingency_mem_contingencyTables A C g⟩)
      (fun a b hab ↦ Subtype.ext
        ((wreath_doubleCoset_iff A C a b).mp (DoubleCoset.rel_iff.mp hab)))
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      refine Quotient.inductionOn₂ a b (fun x y hxy ↦ ?_) hab
      apply DoubleCoset.eq.mpr
      apply (wreath_doubleCoset_iff A C x y).mpr
      exact congrArg Subtype.val hxy
    · rintro ⟨t, ht⟩
      obtain ⟨g, hg⟩ := exists_wreathContingency_eq (D := D) ht
      exact ⟨DoubleCoset.mk _ _ g, Subtype.ext hg⟩
  exact ⟨Equiv.ofBijective f hf, fun _ ↦ rfl⟩

end Counting

section Fibers

variable {κ : Type*}

private def fiberMap (c : ι → κ) (w : colorSubgroup D c) (k : κ) :
    WreathProduct D {x : ι // c x = k} :=
  ⟨fun x ↦ (w : WreathProduct D ι).left x,
    (w : WreathProduct D ι).right.subtypeEquiv fun x ↦ by
      rw [mem_colorSubgroup_iff.mp w.property x]⟩

private theorem glue_fiber_apply {c : ι → κ}
    (v : (k : κ) → WreathProduct D {x : ι // c x = k}) (k : κ)
    (x : {x : ι // c x = k}) :
    Equiv.ofFiberEquiv (f := c) (g := c) (fun k ↦ (v k).right) x = ((v k).right x : ι) := by
  rcases x with ⟨x, rfl⟩
  rfl

private theorem fiberMap_mul (c : ι → κ) (a b : colorSubgroup D c) (k : κ) :
    fiberMap c (a * b) k = fiberMap c a k * fiberMap c b k := by
  apply SemidirectProduct.ext
  · funext x
    simp only [PermutationWreathProduct.mul_left, fiberMap, Equiv.Perm.smul_def,
      Equiv.Perm.inv_def, Subgroup.coe_mul]
    congr 2
  · ext x
    simp only [fiberMap, SemidirectProduct.mul_right, Subgroup.coe_mul, Equiv.Perm.mul_apply,
      Equiv.subtypeEquiv_apply]

/-- The colour-preserving subgroup of a wreath product is isomorphic to the product of the wreath
products on the fibres of the colouring. -/
theorem nonempty_colorSubgroup_mulEquiv {κ : Type*} (c : ι → κ) :
    Nonempty (colorSubgroup D c ≃* ((k : κ) → WreathProduct D {x : ι // c x = k})) := by
  let F : colorSubgroup D c →* ((k : κ) → WreathProduct D {x : ι // c x = k}) :=
    { toFun := fiberMap c
      map_one' := by
        funext k
        apply SemidirectProduct.ext
        · funext x
          simp [fiberMap]
        · ext x
          simp [fiberMap]
      map_mul' := fun a b ↦ funext fun k ↦ fiberMap_mul c a b k }
  have hinj : Function.Injective F := by
    intro a b hab
    apply Subtype.ext
    apply SemidirectProduct.ext
    · funext x
      exact congrArg (fun w : WreathProduct D {y : ι // c y = c x} ↦ w.left ⟨x, rfl⟩)
        (congrFun hab (c x))
    · ext x
      exact congrArg (fun w : WreathProduct D {y : ι // c y = c x} ↦
        ((w.right ⟨x, rfl⟩ : {y : ι // c y = c x}) : ι)) (congrFun hab (c x))
  have hsurj : Function.Surjective F := by
    intro v
    let σ : Equiv.Perm ι := Equiv.ofFiberEquiv (f := c) (g := c) fun k ↦ (v k).right
    let w : WreathProduct D ι := ⟨fun x ↦ (v (c x)).left ⟨x, rfl⟩, σ⟩
    have hw : w ∈ colorSubgroup D c := mem_colorSubgroup_iff.mpr fun x ↦
      Equiv.ofFiberEquiv_map (f := c) (g := c) (fun k ↦ (v k).right) x
    refine ⟨⟨w, hw⟩, ?_⟩
    funext k
    apply SemidirectProduct.ext
    · funext x
      rcases x with ⟨x, rfl⟩
      rfl
    · ext x
      exact glue_fiber_apply v k x
  exact ⟨MulEquiv.ofBijective F ⟨hinj, hsurj⟩⟩

/-- An element preserves the block `A`, and its conjugate by `g` preserves the block `C`, if and
only if it preserves both membership in `A` and membership of the preimage under `g` in `C`. -/
theorem mem_wreath_intersection_iff (A C : Set ι) (g w : WreathProduct D ι) :
    (w ∈ blockSubgroup D A ∧ g⁻¹ * w * g ∈ blockSubgroup D C) ↔
      w ∈ colorSubgroup D (fun x ↦
        ((@decide (x ∈ A) (Classical.propDecidable _)),
         (@decide (g.right.symm x ∈ C) (Classical.propDecidable _)))) := by
  simp only [mem_blockSubgroup_iff, mem_colorSubgroup_iff, Prod.mk.injEq, decide_eq_decide,
    forall_and, SemidirectProduct.mul_right, SemidirectProduct.inv_right, Equiv.Perm.mul_apply,
    Equiv.Perm.inv_def]
  -- The condition on the block A is the same on both sides.
  refine and_congr Iff.rfl ⟨fun h x ↦ ?_, fun h z ↦ ?_⟩
  · have hx := h (g.right.symm x)
    rwa [Equiv.apply_symm_apply] at hx
  · have hz := h (g.right z)
    rwa [Equiv.symm_apply_apply] at hz

/-- The four fibres of the colouring describing an intersection of block subgroups have the
cardinalities given by the contingency table, taken in the order of the entries
`(i, k, j, l)` when the table is `(i, j, k, l)`. -/
theorem card_wreath_intersection_fibers (A C : Set ι) (g : WreathProduct D ι) :
    let d : ι → Bool × Bool := fun x ↦
      ((@decide (x ∈ A) (Classical.propDecidable _)),
       (@decide (g.right.symm x ∈ C) (Classical.propDecidable _)))
    Nat.card {x // d x = (true, true)} = (wreathContingency A C g).1 ∧
    Nat.card {x // d x = (true, false)} = (wreathContingency A C g).2.2.1 ∧
    Nat.card {x // d x = (false, true)} = (wreathContingency A C g).2.1 ∧
    Nat.card {x // d x = (false, false)} = (wreathContingency A C g).2.2.2 := by
  dsimp only
  simp only [wreathContingency_def]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [card_transport g.right (fun x ↦ x ∈ C) (fun x ↦ x ∈ A)]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ by simp [Prod.ext_iff])
  · rw [card_transport g.right (fun x ↦ x ∉ C) (fun x ↦ x ∈ A)]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ by simp [Prod.ext_iff])
  · rw [card_transport g.right (fun x ↦ x ∈ C) (fun x ↦ x ∉ A)]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ by simp [Prod.ext_iff])
  · rw [card_transport g.right (fun x ↦ x ∉ C) (fun x ↦ x ∉ A)]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ by simp [Prod.ext_iff])

end Fibers

end TauCeti.WreathProduct
