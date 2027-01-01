/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.GroupTheory.Perm.FiberSubgroup
import Mathlib.Data.Set.Card
import TauCeti.Data.Finite.Equiv
import TauCeti.Data.Fintype.Fiber.Basic

/-!
# Double cosets of subgroups of permutations preserving colourings

For subsets `A` and `C` of a finite type `ι`, the double cosets
`fiberSubgroup (· ∈ A) \ Equiv.Perm ι / fiberSubgroup (· ∈ C)` are classified by `2 × 2`
contingency tables. The intersection of the subgroup preserving `A` with a conjugate of the
subgroup preserving `C` is the subgroup preserving a colouring with four colours.

## Main definitions

* `TauCeti.contingencyTable`: the four counts associated to a permutation.
* `TauCeti.ContingencyTables`: nonnegative integer tables with prescribed margins.
* `TauCeti.doubleCosetQuotientEquivContingencyTables`: the bijection induced by the contingency
  table.

## Main results

* `TauCeti.mem_doubleCoset_fiberSubgroup_iff_natCard_fiber_pair_eq`: classification of double
  cosets for arbitrary colourings by the cardinalities of the fibres of the paired colourings.
* `TauCeti.fiberSubgroup_inf_map_conj`: the intersection with a conjugate for arbitrary colourings.
* `TauCeti.mem_doubleCoset_iff_contingencyTable_eq`: two permutations lie in the same double coset
  if and only if they have the same contingency table.
* `TauCeti.mem_fiberSubgroup_inf_map_conj_iff`: description of the intersection with a conjugate.

## References

* D. Grinberg and V. Reiner, *Hopf algebras in combinatorics*, arXiv:1409.8356, 2014,
  Proposition 4.3.7 and §4.5.
-/

public section

namespace TauCeti

variable {ι : Type*}

/-- The contingency table of a permutation `σ` relative to two subsets. Its four entries count the
points of `C` sent into `A`, the points of `C` sent outside `A`, the points outside `C` sent into
`A`, and the points outside `C` sent outside `A`, in that order. -/
noncomputable def contingencyTable (A C : Set ι) (σ : Equiv.Perm ι) : ℕ × ℕ × ℕ × ℕ :=
  (Nat.card {x : ι // x ∈ C ∧ σ x ∈ A},
   Nat.card {x : ι // x ∈ C ∧ σ x ∉ A},
   Nat.card {x : ι // x ∉ C ∧ σ x ∈ A},
   Nat.card {x : ι // x ∉ C ∧ σ x ∉ A})

theorem contingencyTable_def (A C : Set ι) (σ : Equiv.Perm ι) :
    contingencyTable A C σ =
      (Nat.card {x : ι // x ∈ C ∧ σ x ∈ A},
       Nat.card {x : ι // x ∈ C ∧ σ x ∉ A},
       Nat.card {x : ι // x ∉ C ∧ σ x ∈ A},
       Nat.card {x : ι // x ∉ C ∧ σ x ∉ A}) := (rfl)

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

/-- Every contingency table arising from a permutation has the prescribed row and column sums. -/
theorem contingencyTable_mem_contingencyTables [Finite ι] (A C : Set ι) (σ : Equiv.Perm ι) :
    contingencyTable A C σ ∈ ContingencyTables A C := by
  have split (p q : ι → Prop) :
      Nat.card {x : ι // p x ∧ q x} + Nat.card {x : ι // p x ∧ ¬ q x} =
        Nat.card {x : ι // p x} := by
    have h := Set.ncard_inter_add_ncard_sdiff_eq_ncard {x | p x} {x | q x}
    simp only [← Nat.card_coe_set_eq] at h
    exact h
  simp only [contingencyTable_def, mem_contingencyTables_iff]
  refine ⟨split (fun x ↦ x ∈ C) (fun x ↦ σ x ∈ A),
    split (fun x ↦ x ∉ C) (fun x ↦ σ x ∈ A), ?_, ?_⟩
  · rw [Nat.card_subtype_and_comp_perm σ (fun x ↦ x ∈ C),
      Nat.card_subtype_and_comp_perm σ (fun x ↦ x ∉ C)]
    exact split (fun x ↦ x ∈ A) (fun x ↦ σ.symm x ∈ C)
  · rw [Nat.card_subtype_and_comp_perm σ
        (fun x ↦ x ∈ C) (fun x ↦ x ∉ A),
      Nat.card_subtype_and_comp_perm σ
        (fun x ↦ x ∉ C) (fun x ↦ x ∉ A)]
    exact split (fun x ↦ x ∉ A) (fun x ↦ σ.symm x ∈ C)

/-- The number of points with a prescribed pair of colours is invariant under multiplication on
the left and on the right by permutations preserving the respective colourings. -/
theorem natCard_fiber_pair_mul_mul {κ κ' : Type*} {c : ι → κ} {c' : ι → κ'}
    {h k : Equiv.Perm ι} (hh : h ∈ fiberSubgroup c) (hk : k ∈ fiberSubgroup c')
    (σ : Equiv.Perm ι) (b : κ' × κ) :
    Nat.card {x : ι // (c' x, c ((h * σ * k) x)) = b} =
      Nat.card {x : ι // (c' x, c (σ x)) = b} :=
  Nat.card_congr (k.subtypeEquiv fun x ↦ by
    simp only [Equiv.Perm.mul_apply, mem_fiberSubgroup.mp hh, mem_fiberSubgroup.mp hk])

/-- The contingency table is invariant under multiplication on the left and on the right by
permutations preserving the respective subsets. -/
theorem contingencyTable_mul_mul {A C : Set ι} {h k : Equiv.Perm ι}
    (hh : h ∈ fiberSubgroup (fun x ↦ x ∈ A)) (hk : k ∈ fiberSubgroup (fun x ↦ x ∈ C))
    (σ : Equiv.Perm ι) : contingencyTable A C (h * σ * k) = contingencyTable A C σ := by
  have key (b₁ b₂ : Bool) :
      Nat.card {x : ι // (if b₁ then x ∈ C else x ∉ C) ∧
        (if b₂ then (h * σ * k) x ∈ A else (h * σ * k) x ∉ A)} =
      Nat.card {x : ι // (if b₁ then x ∈ C else x ∉ C) ∧
        (if b₂ then σ x ∈ A else σ x ∉ A)} := by
    rw [← natCard_fiber_prop_pair (fun x ↦ x ∈ C) (fun x ↦ (h * σ * k) x ∈ A),
      ← natCard_fiber_prop_pair (fun x ↦ x ∈ C) (fun x ↦ σ x ∈ A)]
    exact natCard_fiber_pair_mul_mul hh hk σ _
  simp only [contingencyTable_def, Prod.mk.injEq]
  exact ⟨key true true, key true false, key false true, key false false⟩

/-- Two permutations of a finite type lie in the same double coset of the subgroups preserving two
colourings if and only if every pair of colours occurs equally often for both. -/
theorem mem_doubleCoset_fiberSubgroup_iff_natCard_fiber_pair_eq [Finite ι] {κ κ' : Type*}
    (c : ι → κ) (c' : ι → κ') (σ τ : Equiv.Perm ι) :
    τ ∈ DoubleCoset.doubleCoset σ (fiberSubgroup c : Set (Equiv.Perm ι))
        (fiberSubgroup c' : Set (Equiv.Perm ι)) ↔
      ∀ b : κ' × κ, Nat.card {x : ι // (c' x, c (σ x)) = b} =
        Nat.card {x : ι // (c' x, c (τ x)) = b} := by
  rw [DoubleCoset.mem_doubleCoset]
  constructor
  · rintro ⟨h, hh, k, hk, rfl⟩ b
    exact (natCard_fiber_pair_mul_mul hh hk σ b).symm
  · intro hfib
    obtain ⟨ρ, hρ⟩ := Function.exists_perm_of_occCount_eq
      (u := fun x ↦ (c' x, c (σ x))) (v := fun x ↦ (c' x, c (τ x)))
      (fun b ↦ by simpa only [Function.occCount_def] using hfib b)
    have hρ' (x : ι) : (c' (ρ x), c (τ (ρ x))) = (c' x, c (σ x)) := congrFun hρ x
    let μ : Equiv.Perm ι := τ * ρ * σ⁻¹
    have hμ : μ ∈ fiberSubgroup c := by
      rw [mem_fiberSubgroup]
      intro y
      obtain ⟨x, rfl⟩ := σ.surjective y
      simpa [μ, Equiv.Perm.mul_apply, Equiv.Perm.inv_def] using congrArg Prod.snd (hρ' x)
    have hk : ρ⁻¹ ∈ fiberSubgroup c' := by
      rw [Subgroup.inv_mem_iff, mem_fiberSubgroup]
      intro x
      exact congrArg Prod.fst (hρ' x)
    refine ⟨μ, hμ, ρ⁻¹, hk, ?_⟩
    simp [μ, mul_assoc]

/-- Two permutations lie in the same double coset if and only if they have the same contingency
table. -/
theorem mem_doubleCoset_iff_contingencyTable_eq [Finite ι] (A C : Set ι) (σ τ : Equiv.Perm ι) :
    τ ∈ DoubleCoset.doubleCoset σ (fiberSubgroup (fun x ↦ x ∈ A) : Set (Equiv.Perm ι))
        (fiberSubgroup (fun x ↦ x ∈ C) : Set (Equiv.Perm ι)) ↔
      contingencyTable A C σ = contingencyTable A C τ := by
  classical
  rw [mem_doubleCoset_fiberSubgroup_iff_natCard_fiber_pair_eq]
  have fib (b₁ b₂ : Bool) :
      (Nat.card {x : ι // (x ∈ C, σ x ∈ A) = ((b₁ = true), (b₂ = true))} =
        Nat.card {x : ι // (x ∈ C, τ x ∈ A) = ((b₁ = true), (b₂ = true))}) ↔
      (Nat.card {x : ι // (if b₁ then x ∈ C else x ∉ C) ∧
          (if b₂ then σ x ∈ A else σ x ∉ A)} =
        Nat.card {x : ι // (if b₁ then x ∈ C else x ∉ C) ∧
          (if b₂ then τ x ∈ A else τ x ∉ A)}) := by
    rw [natCard_fiber_prop_pair (fun x ↦ x ∈ C) (fun x ↦ σ x ∈ A),
      natCard_fiber_prop_pair (fun x ↦ x ∈ C) (fun x ↦ τ x ∈ A)]
  constructor
  · intro h
    have ht (b₁ b₂ : Bool) := (fib b₁ b₂).mp (h _)
    simp only [contingencyTable_def, Prod.mk.injEq]
    exact ⟨ht true true, ht true false, ht false true, ht false false⟩
  · intro he ⟨p, q⟩
    have hp : p = (decide p = true) := propext (by simp)
    have hq : q = (decide q = true) := propext (by simp)
    rw [hp, hq]
    apply (fib (decide p) (decide q)).mpr
    simp only [contingencyTable_def, Prod.mk.injEq] at he
    cases decide p <;> cases decide q <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact he.2.2.2
    · exact he.2.2.1
    · exact he.2.1
    · exact he.1

open Classical in
private noncomputable def sourceColor (C U V : Set ι) (x : ι) : Bool × Bool :=
  if x ∈ C then (if x ∈ U then (true, true) else (true, false))
  else (if x ∈ V then (false, true) else (false, false))

private theorem card_sourceColor {C U V : Set ι} (hU : U ⊆ C)
    (hV : V ⊆ Cᶜ) (b : Bool × Bool) :
    Nat.card {x // sourceColor C U V x = b} =
      if b.1 then (if b.2 then U.ncard else (C \ U).ncard)
      else (if b.2 then V.ncard else (Cᶜ \ V).ncard) := by
  rcases b with ⟨b₁, b₂⟩
  cases b₁ <;> cases b₂ <;>
    simp only [Bool.false_eq_true, ↓reduceIte, ← Nat.card_coe_set_eq] <;>
    refine Nat.card_congr (Equiv.subtypeEquivRight ?_) <;> intro x <;>
    simp only [sourceColor]
  all_goals grind
open Classical in
private theorem sourceColor_fst (C U V : Set ι) (x : ι) :
    (sourceColor C U V x).1 = decide (x ∈ C) := by
  by_cases hx : x ∈ C <;> by_cases hu : x ∈ U <;> by_cases hv : x ∈ V <;>
    simp [sourceColor, hx, hu, hv]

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
  obtain ⟨σ, hσ⟩ := Function.exists_perm_of_occCount_eq (u := sourceColor C U V)
    (v := fun x ↦ (sourceColor A U' V' x).swap) (by
      intro b
      simp only [Function.occCount_def]
      have ht : Nat.card {x // (sourceColor A U' V' x).swap = b} =
          Nat.card {x // sourceColor A U' V' x = b.swap} := by
        refine Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ ?_)
        constructor
        · intro hx
          rw [← hx, Prod.swap_swap]
        · intro hx
          rw [hx, Prod.swap_swap]
      rw [ht, card_sourceColor hU hV, card_sourceColor hU' hV']
      rcases b with ⟨b₁, b₂⟩
      cases b₁ <;> cases b₂ <;>
        simp only [Prod.swap, Bool.false_eq_true, ↓reduceIte] <;> omega)
  have hc (x : ι) :
      sourceColor C U V x = (decide (x ∈ C), decide (σ x ∈ A)) := by
    apply Prod.ext (sourceColor_fst C U V x)
    rw [← sourceColor_fst A U' V' (σ x), ← congrFun hσ x]
    rfl -- Swapping a pair exchanges its two components.
  exact ⟨U, V, σ, hU, hV, hUc, by omega, hVc, by omega, hc⟩

open Classical in
/-- Every nonnegative integer table with the cardinalities of the subsets and their complements
as margins is the contingency table of some permutation. -/
theorem exists_contingencyTable_eq [Finite ι] {A C : Set ι}
    {t : ℕ × ℕ × ℕ × ℕ} (ht : t ∈ ContingencyTables A C) :
    ∃ σ : Equiv.Perm ι, contingencyTable A C σ = t := by
  obtain ⟨i, j, k, l⟩ := t
  obtain ⟨U, V, σ, hU, hV, hUc, hU2, hVc, hV2, hc⟩ :=
    exists_perm_sourceColor_targetColor ht
  have fib (b₁ b₂ : Bool) :
      Nat.card {x : ι // (if b₁ then x ∈ C else x ∉ C) ∧
        (if b₂ then σ x ∈ A else σ x ∉ A)} =
        if b₁ then (if b₂ then U.ncard else (C \ U).ncard)
        else (if b₂ then V.ncard else (Cᶜ \ V).ncard) := by
    rw [← natCard_fiber_decide_pair (fun x ↦ x ∈ C) (fun x ↦ σ x ∈ A),
      ← card_sourceColor hU hV (b₁, b₂)]
    simp only [hc]
  refine ⟨σ, ?_⟩
  simp only [contingencyTable_def, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [hUc] using fib true true
  · simpa [hU2] using fib true false
  · simpa [hVc] using fib false true
  · simpa [hV2] using fib false false

/-- On a finite type, the double cosets of the subgroups of permutations preserving two subsets
correspond bijectively, via the contingency table, to the nonnegative integer tables with the
cardinalities of the subsets and their complements as margins. -/
noncomputable def doubleCosetQuotientEquivContingencyTables [Finite ι] (A C : Set ι) :
    DoubleCoset.Quotient (fiberSubgroup (fun x ↦ x ∈ A) : Set (Equiv.Perm ι))
      (fiberSubgroup (fun x ↦ x ∈ C) : Set (Equiv.Perm ι)) ≃ ContingencyTables A C :=
  let f := fun σ : Equiv.Perm ι ↦
    (⟨contingencyTable A C σ, contingencyTable_mem_contingencyTables A C σ⟩ :
      ContingencyTables A C)
  (Quotient.congrRight fun a b ↦ DoubleCoset.rel_iff.trans
    ((DoubleCoset.mem_doubleCoset.symm.trans
      (mem_doubleCoset_iff_contingencyTable_eq A C a b)).trans
        (Subtype.ext_iff (a1 := f a) (a2 := f b)).symm)).trans
    (Setoid.quotientKerEquivOfSurjective (f := f) (by
      rintro ⟨t, ht⟩
      obtain ⟨σ, hσ⟩ := exists_contingencyTable_eq ht
      exact ⟨σ, Subtype.ext hσ⟩))

@[simp]
theorem doubleCosetQuotientEquivContingencyTables_mk [Finite ι] (A C : Set ι)
    (σ : Equiv.Perm ι) :
    (doubleCosetQuotientEquivContingencyTables A C (DoubleCoset.mk _ _ σ) : ℕ × ℕ × ℕ × ℕ) =
      contingencyTable A C σ := by
  -- The equivalence sends the class of σ to the contingency table of σ by construction.
  (rfl)

/-- The intersection of the subgroup of permutations preserving a colouring `c` with the
conjugate by `σ` of the subgroup preserving `c'` is the subgroup preserving the paired
colouring. -/
theorem fiberSubgroup_inf_map_conj {κ κ' : Type*} (c : ι → κ) (c' : ι → κ')
    (σ : Equiv.Perm ι) :
    fiberSubgroup c ⊓ (fiberSubgroup c').map (MulAut.conj σ).toMonoidHom =
      fiberSubgroup fun x ↦ (c x, c' (σ.symm x)) := by
  rw [fiberSubgroup_map_conj (g := fun x ↦ c' (σ.symm x)) σ (by simp), fiberSubgroup_inf]

/-- The intersection of the subgroup of permutations preserving `A` with the conjugate by `σ` of
the subgroup preserving `C` consists of the permutations preserving both membership in `A` and
membership of the preimage under `σ` in `C`. -/
theorem mem_fiberSubgroup_inf_map_conj_iff (A C : Set ι) (σ τ : Equiv.Perm ι) :
    τ ∈ fiberSubgroup (fun x ↦ x ∈ A) ⊓
        (fiberSubgroup (fun x ↦ x ∈ C)).map (MulAut.conj σ).toMonoidHom ↔
      τ ∈ fiberSubgroup (fun x ↦ (x ∈ A, σ.symm x ∈ C)) := by
  rw [fiberSubgroup_inf_map_conj]


/-- The points whose membership in `A` and whose preimage's membership in `C`
have prescribed truth values are counted on the domain side of the permutation. -/
theorem natCard_fiber_prop_pair_inverse (A C : Set ι) (σ : Equiv.Perm ι) (b₁ b₂ : Bool) :
    Nat.card {x : ι // (x ∈ A, σ.symm x ∈ C) = ((b₁ = true), (b₂ = true))} =
      Nat.card {x : ι // (if b₂ then x ∈ C else x ∉ C) ∧
        (if b₁ then σ x ∈ A else σ x ∉ A)} := by
  rw [natCard_fiber_prop_pair (fun x ↦ x ∈ A) (fun x ↦ σ.symm x ∈ C),
    Nat.card_subtype_and_comp_perm σ (fun x ↦ if b₂ then x ∈ C else x ∉ C)
      (fun x ↦ if b₁ then x ∈ A else x ∉ A)]

/-- The points of `A` whose preimage under `σ` lies in `C` are counted by the first entry of the
contingency table. -/
theorem natCard_fiber_true_true_eq_contingencyTable (A C : Set ι) (σ : Equiv.Perm ι) :
    Nat.card {x : ι // (x ∈ A, σ.symm x ∈ C) = (True, True)} = (contingencyTable A C σ).1 := by
  simpa [contingencyTable_def] using natCard_fiber_prop_pair_inverse A C σ true true

/-- The points of `A` whose preimage under `σ` lies outside `C` are counted by the third entry of
the contingency table. -/
theorem natCard_fiber_true_false_eq_contingencyTable (A C : Set ι) (σ : Equiv.Perm ι) :
    Nat.card {x : ι // (x ∈ A, σ.symm x ∈ C) = (True, False)} =
      (contingencyTable A C σ).2.2.1 := by
  simpa [contingencyTable_def] using natCard_fiber_prop_pair_inverse A C σ true false

/-- The points outside `A` whose preimage under `σ` lies in `C` are counted by the second entry of
the contingency table. -/
theorem natCard_fiber_false_true_eq_contingencyTable (A C : Set ι) (σ : Equiv.Perm ι) :
    Nat.card {x : ι // (x ∈ A, σ.symm x ∈ C) = (False, True)} =
      (contingencyTable A C σ).2.1 := by
  simpa [contingencyTable_def] using natCard_fiber_prop_pair_inverse A C σ false true

/-- The points outside `A` whose preimage under `σ` lies outside `C` are counted by the fourth
entry of the contingency table. -/
theorem natCard_fiber_false_false_eq_contingencyTable (A C : Set ι) (σ : Equiv.Perm ι) :
    Nat.card {x : ι // (x ∈ A, σ.symm x ∈ C) = (False, False)} =
      (contingencyTable A C σ).2.2.2 := by
  simpa [contingencyTable_def] using natCard_fiber_prop_pair_inverse A C σ false false

end TauCeti
