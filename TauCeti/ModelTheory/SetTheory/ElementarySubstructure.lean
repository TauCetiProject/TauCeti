/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.ModelTheory.ElementarySubstructures
public import Mathlib.SetTheory.Cardinal.Cofinality.Club
public import TauCeti.ModelTheory.SetTheory.ZFSet
public import TauCeti.SetTheory.ZFC.HereditarilyLT
import Mathlib.ModelTheory.Skolem
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Cardinal.Regular
import TauCeti.ModelTheory.ModelExistence.DirectedUnion
import TauCeti.ModelTheory.ModelExistence.ElementaryEmbedding
import TauCeti.ModelTheory.SetTheory.Class.Axioms
import TauCeti.ModelTheory.SetTheory.Definable
import TauCeti.ModelTheory.SetTheory.Function
import TauCeti.ModelTheory.SetTheory.Ordinal

/-!
# Elementary substructures of `H_θ`

For a cardinal `θ`, an elementary substructure `X` of the set `H_θ = ZFSet.hereditarilyLT θ`
(equipped with the membership relation inherited from `ZFSet`) contains every definable element of
`H_θ` whose parameters lie in `X`. Consequently:

* `X` contains `∅`, is closed under `insert`, contains every natural number in `H_θ`, contains `ω`
  whenever `ω ∈ H_θ` (and includes `ω` whenever `ℵ₀ ≤ θ`), and contains every finite subset of
  `X` lying in `H_θ` (always when `ℵ₀ ≤ θ`); when `θ < ℵ₀`, `X = ⊤`.
* If `x ∈ X` and every ordinal below `(card x).ord` belongs to `X`, then `x ⊆ X`, by taking a
  surjection in `H_θ` from the least possible ordinal `(card x).ord` onto `x`. In particular,
  every countable member of `X` is a subset of `X`.
* If every ordinal below `μ.ord` belongs to `X`, then the ordinals below `(Order.succ μ).ord`
  belonging to `X` form a lower set; in particular, the countable ordinals in `X` form a lower
  set. When `ℵ₁ < θ`, `ℵ₁.ord` itself belongs to `X`.
* By downward Löwenheim–Skolem, every subset `A` of `H_θ` lies in an elementary substructure `X` of
  cardinality at most `max #A ℵ₀`.
* For a regular uncountable cardinal `κ ≤ θ` and any `a ∈ H_θ`, the ordinals `α < κ.ord` for which
  some elementary substructure `X` of `H_θ` contains `a`, has cardinality below `κ`, and satisfies
  `{β < κ.ord | β.toZFSet ∈ X} = Set.Iio α` include a closed unbounded subset of `Set.Iio κ.ord`.

## Main declarations

* `ZFSet.empty_mem_elementarySubstructure`, `ZFSet.insert_mem_elementarySubstructure`,
  `ZFSet.toZFSet_nat_mem_elementarySubstructure`, `ZFSet.omega_subset_elementarySubstructure`,
  `ZFSet.omega_mem_elementarySubstructure`,
  `ZFSet.omega_mem_image_val_elementarySubstructure`,
  `ZFSet.mem_elementarySubstructure_of_finite_of_mem`,
  `ZFSet.mem_elementarySubstructure_of_finite`,
  `ZFSet.elementarySubstructure_eq_top_of_lt_aleph0`: basic closure properties.
* `ZFSet.subset_elementarySubstructure_of_forall_toZFSet_mem`,
  `ZFSet.subset_elementarySubstructure_of_countable`: downward closure of members of `X`.
* `ZFSet.isLowerSet_ordinals_lt_succ_elementarySubstructure`,
  `ZFSet.isLowerSet_countable_ordinals_elementarySubstructure`,
  `ZFSet.toZFSet_ord_alephOne_mem_elementarySubstructure`: ordinal initial segments and `ℵ₁.ord`.
* `ZFSet.exists_elementarySubstructure_hereditarilyLT_card_le`: downward Löwenheim–Skolem for
  `H_θ`.
* `ZFSet.exists_isClub_elementarySubstructure_hereditarilyLT`: a club of ordinals below `κ.ord`
  realized as `X ∩ κ.ord` for small elementary substructures `X ≺ H_θ`.

## References

* Thomas Jech, *Set Theory*, The Third Millennium Edition, Springer (2003), Chapters 12 and 24
  (elementary substructures of `H(θ)`).
-/

public section

universe u

open FirstOrder Language Structure BoundedFormula Cardinal Order
open scoped Ordinal ZFSet

namespace ZFSet

variable {θ : Cardinal.{u}}

/-! ### Private helpers -/

/-- If a formula `φ` with parameters in an elementary substructure `X` of `H_θ` has a unique
witness `y` in `H_θ`, then `y` belongs to `X`. -/
private theorem mem_of_unique_realize {k : ℕ} (X : Language.set.ElementarySubstructure (H_ θ))
    (φ : Language.set.BoundedFormula (Fin k) 1) (v : Fin k → X) {y : H_ θ}
    (hy : φ.Realize (Subtype.val ∘ v) ![y])
    (huniq : ∀ z : H_ θ, φ.Realize (Subtype.val ∘ v) ![z] → z = y) : y ∈ X := by
  have hex : φ.ex.Realize (Subtype.val ∘ v) default :=
    realize_ex.2 ⟨y, by simpa [Matrix.empty_eq (default : Fin 0 → H_ θ)] using hy⟩
  have hexX : φ.ex.Realize v default := (X.subtype.map_formula φ.ex v).1 hex
  obtain ⟨z, hz⟩ := realize_ex.1 hexX
  have hz' : φ.Realize v ![z] := by
    simpa [Matrix.empty_eq (default : Fin 0 → X)] using hz
  have hzv : φ.Realize (Subtype.val ∘ v) ![z.val] := by
    have h := (X.subtype.map_boundedFormula φ v ![z]).2 hz'
    have hcomp : X.subtype ∘ ![z] = ![z.val] := by funext i; fin_cases i; rfl
    rwa [hcomp] at h
  exact (huniq z.val hzv) ▸ z.prop

/-- For an infinite cardinal `θ` and `x, y ∈ H_θ`, the graph of any function `g : x → y` belongs
to `H_θ`. -/
private theorem range_pair_mem_hereditarilyLT (hθ : ℵ₀ ≤ θ) {x y : ZFSet.{u}}
    (hx : x ∈ H_ θ) (hy : y ∈ H_ θ) (g : x → y) :
    range (fun a : x ↦ pair a.val (g a).val) ∈ H_ θ := by
  let f : ZFSet.{u} := range fun a : x ↦ pair a.val (g a).val
  let S₁ : ZFSet.{u} := range fun a : x ↦ ({a.val} : ZFSet.{u})
  let S₂ : ZFSet.{u} := range fun a : x ↦ ({a.val, (g a).val} : ZFSet.{u})
  let T : ZFSet.{u} := f ∪ S₁ ∪ S₂ ∪ transitiveClosure x ∪ transitiveClosure y
  have hT_trans : T.IsTransitive := by
    intro w hw t ht
    simp only [T, mem_union] at hw ⊢
    rcases hw with (((hw | hw) | hw) | hw) | hw
    · obtain ⟨a, rfl⟩ := mem_range.1 hw
      rcases mem_pair.1 ht with rfl | rfl
      · exact .inl (.inl (.inl (.inr (mem_range_self a))))
      · exact .inl (.inl (.inr (mem_range_self a)))
    · obtain ⟨a, rfl⟩ := mem_range.1 hw
      exact .inl (.inr (subset_transitiveClosure x (mem_singleton.1 ht ▸ a.prop)))
    · obtain ⟨a, rfl⟩ := mem_range.1 hw
      rcases mem_pair.1 ht with rfl | rfl
      · exact .inl (.inr (subset_transitiveClosure x a.prop))
      · exact .inr (subset_transitiveClosure y (g a).prop)
    · exact .inl (.inr ((isTransitive_transitiveClosure x).mem_trans ht hw))
    · exact .inr ((isTransitive_transitiveClosure y).mem_trans ht hw)
  have hf_sub : f ⊆ T := fun w hw ↦ by
    dsimp only [T]
    exact mem_union.2 (.inl (mem_union.2 (.inl (mem_union.2 (.inl (mem_union.2 (.inl hw)))))))
  have hcard_range (h : x → ZFSet.{u}) : card (range h) < θ := by
    have hle := lift_card_range_le (f := h)
    rw [cardinalMk_coe_sort, Cardinal.lift_lift, Cardinal.lift_le] at hle
    exact hle.trans_lt (card_lt_of_mem_hereditarilyLT hx)
  rw [mem_hereditarilyLT]
  refine (card_mono (transitiveClosure_subset hT_trans hf_sub)).trans_lt ?_
  have hS : card (f ∪ S₁) < θ :=
    card_union_le.trans_lt (Cardinal.add_lt_of_lt hθ (hcard_range _) (hcard_range _))
  have hS2 : card (f ∪ S₁ ∪ S₂) < θ :=
    card_union_le.trans_lt (Cardinal.add_lt_of_lt hθ hS (hcard_range _))
  have hTx : card (f ∪ S₁ ∪ S₂ ∪ transitiveClosure x) < θ :=
    card_union_le.trans_lt (Cardinal.add_lt_of_lt hθ hS2 (mem_hereditarilyLT.1 hx))
  exact card_union_le.trans_lt (Cardinal.add_lt_of_lt hθ hTx (mem_hereditarilyLT.1 hy))

/-! ### Basic closure properties -/

/-- Every elementary substructure of `H_θ` contains `∅` (whenever `∅ ∈ H_θ`). -/
theorem empty_mem_elementarySubstructure (X : Language.set.ElementarySubstructure (H_ θ))
    (h0 : (∅ : ZFSet.{u}) ∈ H_ θ) : (⟨∅, h0⟩ : H_ θ) ∈ X := by
  have hT := isTransitive_hereditarilyLT θ
  refine mem_of_unique_realize X (∀' ∼(mem.boundedFormula₂ &1 &0)) Fin.elim0 ?_ ?_
  · simp [relMap_mem_coe, notMem_empty]
  · intro z hz
    simp only [realize_all, realize_not, realize_rel₂, relMap_mem_coe, Matrix.cons_val_zero,
      Matrix.cons_val_one, Subtype.forall, Term.realize_var, Function.comp_apply, Sum.elim_inr,
      Fin.snoc] at hz
    exact Subtype.ext ((eq_empty z.val).2 fun t ht ↦ hz t (hT.mem_trans ht z.prop) ht)

/-- Every elementary substructure of `H_θ` is closed under `insert` (for results remaining in
`H_θ`). -/
theorem insert_mem_elementarySubstructure (X : Language.set.ElementarySubstructure (H_ θ))
    {a b : H_ θ} (ha : a ∈ X) (hb : b ∈ X) (hab : insert (a : ZFSet.{u}) (b : ZFSet.{u}) ∈ H_ θ) :
    (⟨insert (a : ZFSet.{u}) (b : ZFSet.{u}), hab⟩ : H_ θ) ∈ X := by
  have hdef : (X : Set (H_ θ)).Definable₁ Language.set
      {z : H_ θ | (z : ZFSet.{u}) = insert (a : ZFSet.{u}) (b : ZFSet.{u})} := by
    have h0 := (isTransitive_hereditarilyLT θ).definable_eq_insert (X : Set (H_ θ))
      (α := (Fin 1 ⊕ Unit) ⊕ Unit) (.inl (.inr ())) (.inr ()) (.inl (.inl 0))
    have h1 := Set.Definable.ofPred_const (L := Language.set)
      (p := fun (v : Fin 1 ⊕ Unit → H_ θ) (b' : H_ θ) ↦
        (v (.inl 0) : ZFSet.{u}) = insert (v (.inr ()) : ZFSet.{u}) (b' : ZFSet.{u})) h0 hb
    have h2 := Set.Definable.ofPred_const (L := Language.set)
      (p := fun (v : Fin 1 → H_ θ) (a' : H_ θ) ↦
        (v 0 : ZFSet.{u}) = insert (a' : ZFSet.{u}) (b : ZFSet.{u})) h1 ha
    exact h2
  obtain ⟨z, hz, hzX⟩ := X.meetsDefinable _ ⟨⟨insert a.val b.val, hab⟩, rfl⟩ hdef
  have hzeq : z = ⟨insert a.val b.val, hab⟩ := Subtype.ext hz
  exact hzeq ▸ hzX

/-- Every natural number (as a von Neumann ordinal) belonging to `H_θ` belongs to every elementary
substructure of `H_θ`. -/
theorem toZFSet_nat_mem_elementarySubstructure (X : Language.set.ElementarySubstructure (H_ θ))
    (n : ℕ) (hn : (n : Ordinal.{u}).toZFSet ∈ H_ θ) :
    (⟨(n : Ordinal.{u}).toZFSet, hn⟩ : H_ θ) ∈ X := by
  induction n with
  | zero =>
    simpa only [Nat.cast_zero, Ordinal.toZFSet_zero] using
      empty_mem_elementarySubstructure X (by simpa [Ordinal.toZFSet_zero] using hn)
  | succ n ih =>
    have hlt : (n : Ordinal.{u}).toZFSet ∈ ((n + 1 : ℕ) : Ordinal.{u}).toZFSet := by
      rw [Nat.cast_succ, Ordinal.toZFSet_mem_toZFSet_iff]
      exact Order.lt_succ _
    have hn' : (n : Ordinal.{u}).toZFSet ∈ H_ θ := (isTransitive_hereditarilyLT θ).mem_trans hlt hn
    have hmem := insert_mem_elementarySubstructure X (ih hn') (ih hn')
      (by simpa [Nat.cast_succ, Ordinal.toZFSet_add_one] using hn)
    convert hmem using 1
    exact Subtype.ext (by simp [Nat.cast_succ, Ordinal.toZFSet_add_one])

/-- For an infinite cardinal `θ`, every elementary substructure of `H_θ` includes `ω`. -/
theorem omega_subset_elementarySubstructure (hθ : ℵ₀ ≤ θ)
    (X : Language.set.ElementarySubstructure (H_ θ)) :
    (omega : Set ZFSet.{u}) ⊆ Subtype.val '' (X : Set (H_ θ)) := by
  intro x hx
  obtain ⟨n, rfl⟩ := mem_omega_iff.1 hx
  have hn : (n : Ordinal.{u}).toZFSet ∈ H_ θ := by
    rw [toZFSet_mem_hereditarilyLT_iff]
    exact (Ordinal.natCast_lt_omega0 n).trans_le (Cardinal.omega0_le_ord.2 hθ)
  exact ⟨⟨_, hn⟩, toZFSet_nat_mem_elementarySubstructure X n hn, rfl⟩

/-- Whenever `ω ∈ H_θ`, every elementary substructure of `H_θ` contains `ω`. -/
theorem omega_mem_elementarySubstructure (X : Language.set.ElementarySubstructure (H_ θ))
    (hω : omega ∈ H_ θ) : (⟨omega, hω⟩ : H_ θ) ∈ X := by
  have hT := isTransitive_hereditarilyLT θ
  let φ : Language.set.BoundedFormula (Fin 0) 1 :=
    set.isInductiveFormula.relabel Empty.elim ⊓
      ∀' ((set.isInductiveFormula.relabel (fun _ ↦ Sum.inr 1)) ⟹
        ∀' (mem.boundedFormula₂ &2 &0 ⟹ mem.boundedFormula₂ &2 &1))
  have hφ (z : H_ θ) : φ.Realize (Subtype.val ∘ (Fin.elim0 : Fin 0 → X)) ![z] ↔
      (∅ ∈ z.val ∧ ∀ y ∈ z.val, insert y y ∈ z.val) ∧
        ∀ w : H_ θ, (∅ ∈ w.val ∧ ∀ y ∈ w.val, insert y y ∈ w.val) → z.val ⊆ w.val := by
    simp only [φ, realize_inf, realize_all, realize_imp, realize_rel₂, relMap_mem_coe,
      Matrix.cons_val_zero, Matrix.cons_val_one, realize_relabel, Function.comp_def,
      Term.realize_var, Sum.elim_inr, Fin.snoc]
    refine and_congr ?_ (forall_congr' fun w ↦ imp_congr ?_ ?_)
    · rw [hT.realize_isInductiveFormula]
      rfl
    · rw [hT.realize_isInductiveFormula]
      rfl
    · exact ⟨fun h t ht ↦ h ⟨t, hT.mem_trans ht z.prop⟩ ht, fun h t ht ↦ h ht⟩
  refine mem_of_unique_realize X φ Fin.elim0 ?_ ?_
  · rw [hφ]
    exact ⟨⟨omega_zero, fun _ ↦ omega_succ⟩,
      fun w ⟨h0, hs⟩ ↦ omega_subset_of_empty_mem_of_insert_self h0 hs⟩
  · intro z hz
    rw [hφ] at hz
    exact Subtype.ext (subset_antisymm (hz.2 ⟨omega, hω⟩ ⟨omega_zero, fun _ ↦ omega_succ⟩)
      (omega_subset_of_empty_mem_of_insert_self hz.1.1 hz.1.2))

/-- For an uncountable cardinal `θ`, `ω` belongs to the image of every elementary substructure of
`H_θ`. -/
theorem omega_mem_image_val_elementarySubstructure (hθ : ℵ₀ < θ)
    (X : Language.set.ElementarySubstructure (H_ θ)) :
    omega ∈ Subtype.val '' (X : Set (H_ θ)) := by
  have hω : omega ∈ H_ θ := by
    rw [← Ordinal.toZFSet_omega0, toZFSet_mem_hereditarilyLT_iff]
    exact Cardinal.omega0_lt_ord.2 hθ
  exact ⟨⟨omega, hω⟩, omega_mem_elementarySubstructure X hω, rfl⟩

/-- Every finite subset of an elementary substructure `X` of `H_θ` that belongs to `H_θ` is a
member of `X`. -/
theorem mem_elementarySubstructure_of_finite_of_mem
    (X : Language.set.ElementarySubstructure (H_ θ)) {s : ZFSet.{u}}
    (hsH : s ∈ H_ θ) (hs : (s : Set ZFSet.{u}).Finite)
    (hsub : (s : Set ZFSet.{u}) ⊆ Subtype.val '' (X : Set (H_ θ))) :
    (⟨s, hsH⟩ : H_ θ) ∈ X :=
  induction_on_finite
    (p := fun s ↦ ∀ hsH : s ∈ H_ θ,
      (s : Set ZFSet.{u}) ⊆ Subtype.val '' (X : Set (H_ θ)) → (⟨s, hsH⟩ : H_ θ) ∈ X)
    hs (fun h0 _ ↦ empty_mem_elementarySubstructure X h0)
    (fun a t _ _ ih hmem hsub ↦ by
      obtain ⟨a', ha'X, ha'eq⟩ := hsub (mem_insert a t)
      have htH : t ∈ H_ θ := mem_hereditarilyLT_of_subset (fun _ hz ↦ mem_insert_of_mem a hz) hmem
      have htX := ih htH fun _ hz ↦ hsub (mem_insert_of_mem a hz)
      have hres := insert_mem_elementarySubstructure X ha'X htX (ha'eq.symm ▸ hmem)
      exact (Subtype.ext (congrArg (insert · t) ha'eq) :
        (⟨insert a'.val t, _⟩ : H_ θ) = ⟨insert a t, hmem⟩) ▸ hres)
    hsH hsub

/-- For an infinite cardinal `θ`, every finite subset of an elementary substructure `X` of `H_θ`
belongs to the image of `X`. -/
theorem mem_elementarySubstructure_of_finite (hθ : ℵ₀ ≤ θ)
    (X : Language.set.ElementarySubstructure (H_ θ)) {s : ZFSet.{u}}
    (hs : (s : Set ZFSet.{u}).Finite)
    (hsub : (s : Set ZFSet.{u}) ⊆ Subtype.val '' (X : Set (H_ θ))) :
    s ∈ Subtype.val '' (X : Set (H_ θ)) := by
  have hsH : s ∈ H_ θ :=
    induction_on_finite
      (p := fun s ↦ (s : Set ZFSet.{u}) ⊆ Subtype.val '' (X : Set (H_ θ)) → s ∈ H_ θ)
      hs (fun _ ↦ by
        rw [mem_hereditarilyLT, transitiveClosure_empty, card_empty]
        exact Cardinal.aleph0_pos.trans_le hθ)
      (fun a t _ _ ih hsub ↦ by
        obtain ⟨a', -, ha'eq⟩ := hsub (mem_insert a t)
        have htH := ih fun _ hz ↦ hsub (mem_insert_of_mem a hz)
        rw [mem_hereditarilyLT, transitiveClosure_insert]
        refine card_insert_le.trans_lt (Cardinal.add_lt_of_lt hθ ?_
          (Cardinal.one_lt_aleph0.trans_le hθ))
        exact card_union_le.trans_lt (Cardinal.add_lt_of_lt hθ
          (mem_hereditarilyLT.1 (ha'eq ▸ a'.prop)) (mem_hereditarilyLT.1 htH)))
      hsub
  exact ⟨⟨s, hsH⟩, mem_elementarySubstructure_of_finite_of_mem X hsH hs hsub, rfl⟩

/-- When `θ < ℵ₀`, every elementary substructure of `H_θ` is the whole structure `H_θ`. -/
theorem elementarySubstructure_eq_top_of_lt_aleph0 (hθ : θ < ℵ₀)
    (X : Language.set.ElementarySubstructure (H_ θ)) : X = ⊤ := by
  refine SetLike.ext fun x ↦ ?_
  simp only [ElementarySubstructure.mem_top, iff_true]
  obtain ⟨y, hy⟩ := x
  induction y using ZFSet.inductionOn with
  | h y ih =>
    have hfin : (y : Set ZFSet.{u}).Finite :=
      finite_coe_iff_card_lt_aleph0.2 ((card_lt_of_mem_hereditarilyLT hy).trans hθ)
    refine mem_elementarySubstructure_of_finite_of_mem X hy hfin fun z hz ↦ ?_
    have hzH := (isTransitive_hereditarilyLT θ).mem_trans hz hy
    exact ⟨⟨z, hzH⟩, ih z hz hzH, rfl⟩

/-! ### Downward closure and ordinals -/

/-- Relabelling a `3`-variable formula `φ(a, b, c)` into a `BoundedFormula (Fin 1) 2` with
`a = &0`, `b = var (Sum.inl 0)`, `c = &1`. -/
private def relabel3 (φ : Language.set.Formula (Fin 3)) : Language.set.BoundedFormula (Fin 1) 2 :=
  BoundedFormula.relabel (k := 0) ![Sum.inr 0, Sum.inl 0, Sum.inr 1] φ

/-- Relabelling a `1`-variable formula `φ(a)` into a `BoundedFormula (Fin 1) 1` with `a = &0`. -/
private def relabel1 (φ : Language.set.Formula (Fin 1)) : Language.set.BoundedFormula (Fin 1) 1 :=
  BoundedFormula.relabel (k := 0) ![Sum.inr 0] φ

/-- The formula `∃ f, isSurjFuncFormula(w, x, f)` in parameter `x` and bound variable `w`. -/
private def hasSurjFormula : Language.set.BoundedFormula (Fin 1) 1 :=
  (relabel3 set.isSurjFuncFormula).ex

/-- The formula `∃ f, isInjFuncFormula(w, y, f)` in parameter `y` and bound variable `w`. -/
private def hasInjFormula : Language.set.BoundedFormula (Fin 1) 1 :=
  (relabel3 set.isInjFuncFormula).ex

private theorem realize_relabel3_iff (φ : Language.set.Formula (Fin 3)) (x w f : H_ θ) :
    (relabel3 φ).Realize ![x] ![w, f] ↔ φ.Realize ![w, x, f] := by
  rw [relabel3, Formula.boundedFormula_realize_relabel]
  exact Iff.of_eq (congrArg φ.Realize (by funext i; fin_cases i <;> rfl))

private theorem realize_hasSurjFormula {x w : H_ θ} :
    hasSurjFormula.Realize ![x] ![w] ↔ ∃ f ∈ H_ θ, IsSurjFunc w.val x.val f := by
  simp [hasSurjFormula, realize_relabel3_iff,
    (isTransitive_hereditarilyLT θ).realize_isSurjFuncFormula]

private theorem realize_hasInjFormula {y w : H_ θ} :
    hasInjFormula.Realize ![y] ![w] ↔ ∃ f ∈ H_ θ, IsInjFunc w.val y.val f := by
  simp [hasInjFormula, realize_relabel3_iff,
    (isTransitive_hereditarilyLT θ).realize_isInjFuncFormula]

private theorem realize_relabel1_isOrdinal {x w : H_ θ} :
    (relabel1 set.isOrdinalFormula).Realize ![x] ![w] ↔ w.val.IsOrdinal := by
  have hT := isTransitive_hereditarilyLT θ
  have h : (relabel1 set.isOrdinalFormula).Realize ![x] ![w] ↔
      set.isOrdinalFormula.Realize ![w] := by
    rw [relabel1, Formula.boundedFormula_realize_relabel]
    exact Iff.of_eq (congrArg set.isOrdinalFormula.Realize (by funext i; fin_cases i; rfl))
  exact h.trans (hT.realize_isOrdinalFormula ![w])

/-- A formula asserting `z` is the least ordinal admitting a surjection onto `x` in `H_θ`. -/
private def isLeastSurjCardFormula : Language.set.BoundedFormula (Fin 1) 1 :=
  relabel1 set.isOrdinalFormula ⊓ hasSurjFormula ⊓
    ∀' (mem.boundedFormula₂ &1 &0 ⟹ ∼(hasSurjFormula.liftAt 1 0))

private theorem realize_isLeastSurjCardFormula {X : Language.set.ElementarySubstructure (H_ θ)}
    {x : H_ θ} (hx : x ∈ X) (z : H_ θ) :
    isLeastSurjCardFormula.Realize (Subtype.val ∘ ![⟨x, hx⟩]) ![z] ↔
      z.val.IsOrdinal ∧ (∃ f ∈ H_ θ, IsSurjFunc z.val x.val f) ∧
        ∀ w : H_ θ, w.val ∈ z.val → ¬ (∃ f ∈ H_ θ, IsSurjFunc w.val x.val f) := by
  have hcomp : Subtype.val ∘ ![⟨x, hx⟩] = ![x] := by funext i; fin_cases i; rfl
  rw [hcomp]
  simp only [isLeastSurjCardFormula, realize_inf, realize_all, realize_imp, realize_not,
    realize_rel₂, relMap_mem_coe, Matrix.cons_val_zero, Matrix.cons_val_one,
    realize_relabel1_isOrdinal, realize_hasSurjFormula,
    BoundedFormula.realize_liftAt_one (Nat.zero_le 1),
    Matrix.Fin.snoc_vecCons, Matrix.Fin.snoc_vecEmpty, and_assoc]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun w ↦ ?_
  have hidx : (![z, w] ∘ fun i : Fin 1 ↦ if (i : ℕ) < 0 then Fin.castSucc i else i.succ) = ![w] :=
    by funext i; fin_cases i; rfl
  rw [hidx, realize_hasSurjFormula]
  rfl

/-- When `θ` is infinite and `x ∈ X`, the cardinal ordinal `(card x).ord` belongs to `X` and
admits a surjection onto `x` belonging to `H_θ`. -/
private theorem ord_card_mem_elementarySubstructure (hθ : ℵ₀ ≤ θ)
    (X : Language.set.ElementarySubstructure (H_ θ)) {x : H_ θ} (hx : x ∈ X) :
    ∃ hαH : (card (x : ZFSet.{u})).ord.toZFSet ∈ H_ θ,
      (⟨(card (x : ZFSet.{u})).ord.toZFSet, hαH⟩ : H_ θ) ∈ X ∧
      ∃ f ∈ H_ θ, IsSurjFunc (card (x : ZFSet.{u})).ord.toZFSet x f := by
  let α : Ordinal.{u} := (card (x : ZFSet.{u})).ord
  have hαH : α.toZFSet ∈ H_ θ :=
    toZFSet_mem_hereditarilyLT_iff.2 (lt_ord.2 (by simp [α, card_lt_of_mem_hereditarilyLT x.prop]))
  have hmk : #(α.toZFSet) = #(x : ZFSet.{u}) := by
    rw [cardinalMk_coe_sort, cardinalMk_coe_sort, Ordinal.card_toZFSet, card_ord]
  obtain ⟨e⟩ := Cardinal.eq.1 hmk
  have hf₀H : range (fun a : α.toZFSet ↦ pair a.val (e a).val) ∈ H_ θ :=
    range_pair_mem_hereditarilyLT hθ hαH x.prop e
  have hf₀_surj : IsSurjFunc α.toZFSet x (range fun a : α.toZFSet ↦ pair a.val (e a).val) :=
    isSurjFunc_iff.2 ⟨isFunc_range_pair e, fun b hb ↦ ⟨(e.symm ⟨b, hb⟩).val, by simp⟩⟩
  refine ⟨hαH, mem_of_unique_realize X isLeastSurjCardFormula ![⟨x, hx⟩] ?_ ?_, _, hf₀H, hf₀_surj⟩
  · rw [realize_isLeastSurjCardFormula hx]
    refine ⟨isOrdinal_toZFSet α, ⟨_, hf₀H, hf₀_surj⟩, fun w hw hf_ex ↦ ?_⟩
    obtain ⟨f, -, hf⟩ := hf_ex
    obtain ⟨β, hβα, hβeq⟩ := Ordinal.mem_toZFSet_iff.1 hw
    exact (lt_ord.1 hβα).not_ge (by simpa [← hβeq] using hf.card_le)
  · intro z hz
    rw [realize_isLeastSurjCardFormula hx] at hz
    obtain ⟨β, hβeq⟩ := isOrdinal_iff_mem_range_toZFSet.1 hz.1
    apply Subtype.ext
    have hz_eq : z.val = β.toZFSet := hβeq.symm
    obtain ⟨f, -, hf⟩ := hz.2.1
    have hαle : α ≤ β := Cardinal.ord_le.2 (by simpa [hz_eq] using hf.card_le)
    rcases hαle.eq_or_lt with h | h
    · exact hz_eq.trans (congrArg Ordinal.toZFSet h.symm)
    · exact (hz.2.2 ⟨α.toZFSet, hαH⟩
        (hz_eq ▸ Ordinal.toZFSet_mem_toZFSet_iff.2 h) ⟨_, hf₀H, hf₀_surj⟩).elim

/-- If `x` belongs to an elementary substructure `X` of `H_θ` and every ordinal below
`(card x).ord` belongs to `X`, then `x ⊆ X`. -/
theorem subset_elementarySubstructure_of_forall_toZFSet_mem
    (X : Language.set.ElementarySubstructure (H_ θ)) {x : H_ θ} (hx : x ∈ X)
    (hord : ∀ β < (card (x : ZFSet.{u})).ord, β.toZFSet ∈ Subtype.val '' (X : Set (H_ θ))) :
    ((x : ZFSet.{u}) : Set ZFSet.{u}) ⊆ Subtype.val '' (X : Set (H_ θ)) := by
  have hT := isTransitive_hereditarilyLT θ
  by_cases hθ : ℵ₀ ≤ θ
  · let α : Ordinal.{u} := (card (x : ZFSet.{u})).ord
    obtain ⟨hαH, hα_mem, hf₀H_ex⟩ := ord_card_mem_elementarySubstructure hθ X hx
    let αX : X := ⟨⟨α.toZFSet, hαH⟩, hα_mem⟩
    have hexX : hasSurjFormula.Realize ![⟨x, hx⟩] ![αX] := by
      have h := (X.subtype.map_boundedFormula hasSurjFormula ![⟨x, hx⟩] ![αX]).1
      have hv : X.subtype ∘ ![⟨x, hx⟩] = ![x] := by funext i; fin_cases i; rfl
      have hxs : X.subtype ∘ ![αX] = ![⟨α.toZFSet, hαH⟩] := by funext i; fin_cases i; rfl
      rw [hv, hxs] at h
      exact h (realize_hasSurjFormula.2 hf₀H_ex)
    simp only [hasSurjFormula, realize_ex] at hexX
    obtain ⟨f, hf⟩ := hexX
    have hf_surj : IsSurjFunc α.toZFSet x.val f.val.val := by
      have h := (X.subtype.map_boundedFormula (relabel3 set.isSurjFuncFormula)
        ![⟨x, hx⟩] (Fin.snoc ![αX] f)).2 hf
      have hv : X.subtype ∘ ![⟨x, hx⟩] = ![x] := by funext i; fin_cases i; rfl
      have hxs : X.subtype ∘ Fin.snoc ![αX] f = ![⟨α.toZFSet, hαH⟩, f.val] := by
        funext i; fin_cases i <;> rfl
      rwa [hv, hxs, realize_relabel3_iff, hT.realize_isSurjFuncFormula] at h
    intro y hy
    obtain ⟨a, haα, hay⟩ := hf_surj.exists_mem hy
    obtain ⟨β, hβα, rfl⟩ := Ordinal.mem_toZFSet_iff.1 haα
    obtain ⟨b, hbX, hbeq⟩ := hord β hβα
    have hdef : (X : Set (H_ θ)).Definable₁ Language.set
        {z : H_ θ | pair b (z : ZFSet.{u}) ∈ f.val.val} := by
      have h0 := hT.definable_pair_mem (X : Set (H_ θ))
        (α := (Fin 1 ⊕ Unit) ⊕ Unit) (.inl (.inr ())) (.inl (.inl 0)) (.inr ())
      have h1 := Set.Definable.ofPred_const (L := Language.set)
        (p := fun (v : Fin 1 ⊕ Unit → H_ θ) (g : H_ θ) ↦
          pair (v (.inr ()) : ZFSet.{u}) (v (.inl 0) : ZFSet.{u}) ∈ (g : ZFSet.{u})) h0 f.prop
      have h2 := Set.Definable.ofPred_const (L := Language.set)
        (p := fun (v : Fin 1 → H_ θ) (b' : H_ θ) ↦
          pair (b' : ZFSet.{u}) (v 0 : ZFSet.{u}) ∈ f.val.val) h1 hbX
      exact h2
    obtain ⟨z, hz, hzX⟩ := X.meetsDefinable _ ⟨⟨y, hT.mem_trans hy x.prop⟩, hbeq.symm ▸ hay⟩ hdef
    exact ⟨z, hzX, hf_surj.isFunc.eq_of_pair_mem (hbeq ▸ hz) hay⟩
  · rw [elementarySubstructure_eq_top_of_lt_aleph0 (lt_of_not_ge hθ) X]
    intro y hy
    exact ⟨⟨y, hT.mem_trans hy x.prop⟩, ElementarySubstructure.mem_top _, rfl⟩

/-- Every countable member of an elementary substructure `X` of `H_θ` is included in `X`. -/
theorem subset_elementarySubstructure_of_countable
    (X : Language.set.ElementarySubstructure (H_ θ)) {x : H_ θ} (hx : x ∈ X)
    (hxc : ((x : ZFSet.{u}) : Set ZFSet.{u}).Countable) :
    ((x : ZFSet.{u}) : Set ZFSet.{u}) ⊆ Subtype.val '' (X : Set (H_ θ)) := by
  by_cases hθ : ℵ₀ ≤ θ
  · refine subset_elementarySubstructure_of_forall_toZFSet_mem X hx fun β hβ ↦ ?_
    have hle : card (x : ZFSet.{u}) ≤ ℵ₀ := by
      rw [← lift_le.{u + 1}, ← cardinalMk_coe_sort, lift_aleph0]
      exact mk_le_aleph0_iff.2 hxc
    have hβω : β < ω := hβ.trans_le (Cardinal.ord_le_omega0.2 hle)
    exact omega_subset_elementarySubstructure hθ X
      (Ordinal.toZFSet_omega0 ▸ Ordinal.toZFSet_mem_toZFSet_iff.2 hβω)
  · rw [elementarySubstructure_eq_top_of_lt_aleph0 (lt_of_not_ge hθ) X]
    intro y hy
    exact ⟨⟨y, (isTransitive_hereditarilyLT θ).mem_trans hy x.prop⟩,
      ElementarySubstructure.mem_top _, rfl⟩

/-- If an elementary substructure `X` of `H_θ` contains every ordinal below `μ.ord`, then the
ordinals below `(Order.succ μ).ord` belonging to `X` form a lower set. -/
theorem isLowerSet_ordinals_lt_succ_elementarySubstructure
    (X : Language.set.ElementarySubstructure (H_ θ)) (μ : Cardinal.{u})
    (hμ : ∀ β < μ.ord, β.toZFSet ∈ Subtype.val '' (X : Set (H_ θ))) :
    IsLowerSet {α : Ordinal.{u} |
      α < (Order.succ μ).ord ∧ α.toZFSet ∈ Subtype.val '' (X : Set (H_ θ))} := by
  rintro α₂ α₁ hle ⟨hα₂, hα₂X⟩
  refine ⟨hle.trans_lt hα₂, ?_⟩
  rcases hle.eq_or_lt with rfl | hlt
  · exact hα₂X
  · obtain ⟨x, hxX, hxeq⟩ := hα₂X
    have hcard : card (x : ZFSet.{u}) ≤ μ := by
      rw [hxeq, Ordinal.card_toZFSet]
      exact Ordinal.card_le_iff.2 hα₂
    refine subset_elementarySubstructure_of_forall_toZFSet_mem X hxX
      (fun β hβ ↦ hμ β (hβ.trans_le (ord_le_ord.2 hcard))) ?_
    rw [SetLike.mem_coe, hxeq, Ordinal.toZFSet_mem_toZFSet_iff]
    exact hlt

/-- The countable ordinals belonging to an elementary substructure `X` of `H_θ` form a lower
set. -/
theorem isLowerSet_countable_ordinals_elementarySubstructure
    (X : Language.set.ElementarySubstructure (H_ θ)) :
    IsLowerSet {α : Ordinal.{u} |
      α < (ℵ₁ : Cardinal.{u}).ord ∧ α.toZFSet ∈ Subtype.val '' (X : Set (H_ θ))} := by
  by_cases hθ : ℵ₀ ≤ θ
  · rw [← Cardinal.succ_aleph0]
    exact isLowerSet_ordinals_lt_succ_elementarySubstructure X ℵ₀ fun β hβ ↦
      omega_subset_elementarySubstructure hθ X
        (Ordinal.toZFSet_omega0 ▸ Ordinal.toZFSet_mem_toZFSet_iff.2 (ord_aleph0 ▸ hβ))
  · rintro α₂ α₁ hle ⟨hα₂, hα₂X⟩
    refine ⟨hle.trans_lt hα₂, ?_⟩
    rcases hle.eq_or_lt with rfl | hlt
    · exact hα₂X
    · obtain ⟨x, -, hxeq⟩ := hα₂X
      rw [elementarySubstructure_eq_top_of_lt_aleph0 (lt_of_not_ge hθ) X]
      have hmem : α₁.toZFSet ∈ (x : ZFSet.{u}) :=
        hxeq.symm ▸ Ordinal.toZFSet_mem_toZFSet_iff.2 hlt
      exact ⟨⟨α₁.toZFSet, (isTransitive_hereditarilyLT θ).mem_trans hmem x.prop⟩,
        ElementarySubstructure.mem_top _, rfl⟩

/-- When `ℵ₁ < θ`, every countable ordinal injects into `ω` via a graph belonging to `H_θ`. -/
private theorem exists_mem_hereditarilyLT_isInjFunc_omega (hθ : (ℵ₁ : Cardinal.{u}) < θ)
    {β : Ordinal.{u}} (hβ : β < (ℵ₁ : Cardinal.{u}).ord) :
    ∃ f ∈ H_ θ, IsInjFunc β.toZFSet omega f := by
  have hθ0 : ℵ₀ < θ := Cardinal.aleph0_lt_aleph_one.trans hθ
  have hωH : omega ∈ H_ θ := by
    rw [← Ordinal.toZFSet_omega0, toZFSet_mem_hereditarilyLT_iff]
    exact Cardinal.omega0_lt_ord.2 hθ0
  have hcard : card β.toZFSet ≤ card omega := by
    rw [Ordinal.card_toZFSet, ← Ordinal.toZFSet_omega0, Ordinal.card_toZFSet, Ordinal.card_omega0]
    exact Cardinal.lt_aleph_one_iff.1 (Cardinal.lt_ord.1 hβ)
  rw [card_le_card_iff_mk_le, Cardinal.le_def] at hcard
  obtain ⟨g⟩ := hcard
  have hβH : β.toZFSet ∈ H_ θ := toZFSet_mem_hereditarilyLT_iff.2 (hβ.trans (ord_lt_ord.2 hθ))
  exact ⟨_, range_pair_mem_hereditarilyLT hθ0.le hβH hωH g, isInjFunc_range_pair g.injective⟩

/-- A formula asserting `z` is the least ordinal not injecting into parameter `y` in `H_θ`. -/
private def isLeastNotInjFormula : Language.set.BoundedFormula (Fin 1) 1 :=
  relabel1 set.isOrdinalFormula ⊓ ∼hasInjFormula ⊓
    ∀' (mem.boundedFormula₂ &1 &0 ⟹ hasInjFormula.liftAt 1 0)

private theorem realize_isLeastNotInjFormula {X : Language.set.ElementarySubstructure (H_ θ)}
    {y : H_ θ} (hy : y ∈ X) (z : H_ θ) :
    isLeastNotInjFormula.Realize (Subtype.val ∘ ![⟨y, hy⟩]) ![z] ↔
      z.val.IsOrdinal ∧ ¬ (∃ f ∈ H_ θ, IsInjFunc z.val y.val f) ∧
        ∀ w : H_ θ, w.val ∈ z.val → ∃ f ∈ H_ θ, IsInjFunc w.val y.val f := by
  have hcomp : Subtype.val ∘ ![⟨y, hy⟩] = ![y] := by funext i; fin_cases i; rfl
  rw [hcomp]
  simp only [isLeastNotInjFormula, realize_inf, realize_not, realize_all, realize_imp,
    realize_rel₂, relMap_mem_coe, Matrix.cons_val_zero, Matrix.cons_val_one,
    realize_relabel1_isOrdinal, realize_hasInjFormula,
    BoundedFormula.realize_liftAt_one (Nat.zero_le 1),
    Matrix.Fin.snoc_vecCons, Matrix.Fin.snoc_vecEmpty, and_assoc]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun w ↦ ?_
  have hidx : (![z, w] ∘ fun i : Fin 1 ↦ if (i : ℕ) < 0 then Fin.castSucc i else i.succ) = ![w] :=
    by funext i; fin_cases i; rfl
  rw [hidx, realize_hasInjFormula]
  rfl

/-- Whenever `ℵ₁ < θ`, every elementary substructure of `H_θ` contains `ℵ₁.ord`. -/
theorem toZFSet_ord_alephOne_mem_elementarySubstructure (hθ : (ℵ₁ : Cardinal.{u}) < θ)
    (X : Language.set.ElementarySubstructure (H_ θ)) :
    (ℵ₁ : Cardinal.{u}).ord.toZFSet ∈ Subtype.val '' (X : Set (H_ θ)) := by
  have hωH : omega ∈ H_ θ := by
    rw [← Ordinal.toZFSet_omega0, toZFSet_mem_hereditarilyLT_iff]
    exact Cardinal.omega0_lt_ord.2 (Cardinal.aleph0_lt_aleph_one.trans hθ)
  have hωX : (⟨omega, hωH⟩ : H_ θ) ∈ X := omega_mem_elementarySubstructure X hωH
  have h1H : (ℵ₁ : Cardinal.{u}).ord.toZFSet ∈ H_ θ :=
    toZFSet_mem_hereditarilyLT_iff.2 (ord_lt_ord.2 hθ)
  have hnot_inj : ∀ f, ¬ IsInjFunc (ℵ₁ : Cardinal.{u}).ord.toZFSet omega f := fun f hf ↦ by
    have hle := hf.card_le
    rw [Ordinal.card_toZFSet, card_ord, ← Ordinal.toZFSet_omega0, Ordinal.card_toZFSet,
      Ordinal.card_omega0] at hle
    exact Cardinal.aleph0_lt_aleph_one.not_ge hle
  refine ⟨⟨(ℵ₁ : Cardinal.{u}).ord.toZFSet, h1H⟩,
    mem_of_unique_realize X isLeastNotInjFormula ![⟨⟨omega, hωH⟩, hωX⟩] ?_ ?_, rfl⟩
  · rw [realize_isLeastNotInjFormula hωX]
    refine ⟨isOrdinal_toZFSet _, fun ⟨f, _, hf⟩ ↦ hnot_inj f hf, fun w hw ↦ ?_⟩
    obtain ⟨β, hβ, hβeq⟩ := Ordinal.mem_toZFSet_iff.1 hw
    exact hβeq ▸ exists_mem_hereditarilyLT_isInjFunc_omega hθ hβ
  · intro z hz
    rw [realize_isLeastNotInjFormula hωX] at hz
    obtain ⟨β, hβeq⟩ := isOrdinal_iff_mem_range_toZFSet.1 hz.1
    apply Subtype.ext
    rw [← hβeq] at hz ⊢
    rcases lt_trichotomy β (ℵ₁ : Cardinal.{u}).ord with hlt | rfl | hgt
    · exact (hz.2.1 (exists_mem_hereditarilyLT_isInjFunc_omega hθ hlt)).elim
    · rfl
    · obtain ⟨f, _, hf⟩ := hz.2.2 ⟨(ℵ₁ : Cardinal.{u}).ord.toZFSet, h1H⟩
        (Ordinal.toZFSet_mem_toZFSet_iff.2 hgt)
      exact (hnot_inj f hf).elim

/-! ### Existence of elementary substructures of `H_θ` -/

/-- **Downward Löwenheim–Skolem for `H_θ`.** Every subset `A` of `H_θ` is included in an
elementary substructure of `H_θ` of cardinality at most `max #A ℵ₀`. -/
theorem exists_elementarySubstructure_hereditarilyLT_card_le (θ : Cardinal.{u})
    (A : Set (H_ θ)) :
    ∃ X : Language.set.ElementarySubstructure (H_ θ), A ⊆ X ∧ #X ≤ max #A ℵ₀ := by
  by_cases hθ : ℵ₀ ≤ θ
  · have hθ_le : Cardinal.lift.{u + 1} θ ≤ #(H_ θ) := by
      have hinj : Function.Injective (fun β : Set.Iio θ.ord ↦
          (⟨β.val.toZFSet, toZFSet_mem_hereditarilyLT_iff.2 β.prop⟩ : H_ θ)) :=
        fun _ _ h ↦ Subtype.ext (Ordinal.toZFSet_injective (congrArg Subtype.val h))
      have hcard := mk_le_of_injective hinj
      rwa [Ordinal.cardinalMk_Iio, card_ord] at hcard
    have hle : max #A ℵ₀ ≤ #(H_ θ) :=
      max_le (mk_set_le A) ((aleph0_le_lift.2 hθ).trans hθ_le)
    have hset_card : Language.set.card ≤ ℵ₀ := Cardinal.mk_le_aleph0 (α := Language.set.Symbols)
    have hL : Cardinal.lift.{u + 1} Language.set.card ≤ Cardinal.lift.{0} (max #A ℵ₀) :=
      (Cardinal.lift_le_aleph0.2 hset_card).trans (by simp)
    obtain ⟨X, hAX, hX⟩ := Language.exists_elementarySubstructure_card_eq Language.set A
      (max #A ℵ₀) (le_max_right _ _) (by simp) hL (by simpa using hle)
    exact ⟨X, hAX, (by simpa using hX : #X = max #A ℵ₀).le⟩
  · refine ⟨⊤, fun x _ ↦ ElementarySubstructure.mem_top x, ?_⟩
    calc #((⊤ : Language.set.ElementarySubstructure (H_ θ)))
        = #(H_ θ) := mk_congr (Equiv.Set.univ (H_ θ))
      _ ≤ #(V_ ω) := by
          have hsub : H_ θ ⊆ V_ ω :=
            (hereditarilyLT_mono (lt_of_not_ge hθ).le).trans_eq hereditarilyLT_aleph0
          exact mk_le_mk_of_subset (coe_subset_coe.2 hsub)
      _ = ℵ₀ := by rw [cardinalMk_coe_sort, card_vonNeumann_omega0, lift_aleph0]
      _ ≤ max #A ℵ₀ := le_max_right _ _

/-! ### A club of elementary substructures cutting `κ.ord` in an initial segment -/

/-- The supremum of the successors of ranks below `κ.ord` of elements of `X`. -/
private noncomputable def supOrdBelow (κ : Cardinal.{u})
    (X : Language.set.ElementarySubstructure (H_ θ)) : Ordinal.{u} :=
  ⨆ x : X, if rank (x.val : ZFSet.{u}) < κ.ord then Order.succ (rank (x.val : ZFSet.{u})) else 0

private theorem lt_supOrdBelow {κ : Cardinal.{u}}
    {X : Language.set.ElementarySubstructure (H_ θ)} {β : Ordinal.{u}}
    (hβ : β < κ.ord) (hβX : β.toZFSet ∈ Subtype.val '' (X : Set (H_ θ))) :
    β < supOrdBelow κ X := by
  obtain ⟨x, hxX, hxeq⟩ := hβX
  have hr : rank (x : ZFSet.{u}) = β := by rw [hxeq, Ordinal.rank_toZFSet]
  refine (Order.lt_succ β).trans_le ?_
  calc Order.succ β
      = (if rank (x : ZFSet.{u}) < κ.ord then Order.succ (rank (x : ZFSet.{u})) else 0) := by
        simp [hr, hβ]
    _ ≤ supOrdBelow κ X := le_ciSup Ordinal.bddAbove_of_small (⟨x, hxX⟩ : X)

private theorem supOrdBelow_lt {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    {X : Language.set.ElementarySubstructure (H_ θ)}
    (hX : #X < Cardinal.lift.{u + 1} κ) : supOrdBelow κ X < κ.ord := by
  refine Ordinal.lift_iSup_lt_of_lt_cof ?_ fun x ↦ ?_
  · rw [← Ordinal.lift_cof, hκ.cof_ord, Cardinal.lift_id'.{u, u + 1}]
    exact hX
  · split_ifs with h
    · exact (Cardinal.isSuccLimit_ord hκ.aleph0_le).succ_lt h
    · exact (Cardinal.isSuccLimit_ord hκ.aleph0_le).pos

/-- The union of a nonempty directed family of elementary substructures of `H_θ`, bundled as an
elementary substructure. -/
private noncomputable def iSupElementary {ι : Type*} [Nonempty ι]
    (S : ι → Language.set.ElementarySubstructure (H_ θ))
    (hdir : Directed (· ≤ ·) (fun i ↦ (S i : Language.set.Substructure (H_ θ)))) :
    Language.set.ElementarySubstructure (H_ θ) :=
  ⟨⨆ i, (S i : Language.set.Substructure (H_ θ)),
    aElementary_firstOrder_iff.1 (aElementary_iSup hdir fun i ↦
      aElementary_firstOrder_iff.2 (S i).isElementary)⟩

private theorem mk_iSupElementary_lt {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    {ι : Type (u + 1)} [Nonempty ι]
    (S : ι → Language.set.ElementarySubstructure (H_ θ))
    (hdir : Directed (· ≤ ·) (fun i ↦ (S i : Language.set.Substructure (H_ θ))))
    (hι : #ι < Cardinal.lift.{u + 1} κ)
    (hS : ∀ i, #(S i) < Cardinal.lift.{u + 1} κ) :
    #(iSupElementary S hdir) < Cardinal.lift.{u + 1} κ := by
  have hset : (iSupElementary S hdir : Set (H_ θ)) = ⋃ i, (S i : Set (H_ θ)) := by
    ext x
    exact (Substructure.mem_iSup_of_directed hdir).trans Set.mem_iUnion.symm
  rw [← SetLike.coe_sort_coe, hset]
  exact (Cardinal.card_iUnion_lt_iff_forall_of_isRegular hκ.lift hι).2 hS

private noncomputable def nextElementaryStep {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    (hκ' : ℵ₀ < κ) (hκθ : κ ≤ θ)
    (X : Language.set.ElementarySubstructure (H_ θ)) (hX : #X < Cardinal.lift.{u + 1} κ)
    (ξ : Ordinal.{u}) (hξ : ξ < κ.ord) :
    {X' : Language.set.ElementarySubstructure (H_ θ) //
      X ≤ X' ∧ #X' < Cardinal.lift.{u + 1} κ ∧
      ∀ β < max (Order.succ (supOrdBelow κ X)) (Order.succ ξ),
        β.toZFSet ∈ Subtype.val '' (X' : Set (H_ θ))} := by
  let γ : Ordinal.{u} := max (Order.succ (supOrdBelow κ X)) (Order.succ ξ)
  have hγ_lt : γ < κ.ord :=
    max_lt ((Cardinal.isSuccLimit_ord hκ.aleph0_le).succ_lt (supOrdBelow_lt hκ hX))
      ((Cardinal.isSuccLimit_ord hκ.aleph0_le).succ_lt hξ)
  let B : Set (H_ θ) := {y : H_ θ | ∃ β < γ, (y : ZFSet.{u}) = β.toZFSet}
  have hB_card : #B < Cardinal.lift.{u + 1} κ := by
    let f : Set.Iio γ → H_ θ := fun β ↦
      ⟨β.val.toZFSet, toZFSet_mem_hereditarilyLT_iff.2
        (β.prop.trans (hγ_lt.trans_le (ord_le_ord.2 hκθ)))⟩
    have hB_sub : B ⊆ Set.range f := by
      rintro y ⟨β, hβ, hy⟩
      exact ⟨⟨β, hβ⟩, Subtype.ext hy.symm⟩
    calc #B ≤ #(Set.range f) := mk_le_mk_of_subset hB_sub
      _ ≤ #(Set.Iio γ) := by simpa using mk_range_le_lift (f := f)
      _ = Cardinal.lift.{u + 1} γ.card := Ordinal.cardinalMk_Iio γ
      _ < Cardinal.lift.{u + 1} κ := Cardinal.lift_lt.2 (lt_ord.1 hγ_lt)
  let A : Set (H_ θ) := (X : Set (H_ θ)) ∪ B
  have hA_card : #A < Cardinal.lift.{u + 1} κ :=
    (mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt (aleph0_le_lift.2 hκ.aleph0_le) hX hB_card)
  have hex := exists_elementarySubstructure_hereditarilyLT_card_le θ A
  let X' := Classical.choose hex
  have hX' := Classical.choose_spec hex
  refine ⟨X', fun x hx ↦ hX'.1 (.inl hx), ?_, fun β hβ ↦ ?_⟩
  · exact hX'.2.trans_lt (max_lt hA_card (Cardinal.aleph0_lt_lift.2 hκ'))
  · have hβH : β.toZFSet ∈ H_ θ :=
      toZFSet_mem_hereditarilyLT_iff.2 (hβ.trans (hγ_lt.trans_le (ord_le_ord.2 hκθ)))
    exact ⟨⟨β.toZFSet, hβH⟩, hX'.1 (.inr ⟨β, hβ, rfl⟩), rfl⟩

/-- The `Ordinal`-indexed chain of elementary substructures of `H_θ` built by iterating
`nextElementaryStep` and taking unions at limit ordinals. -/
private noncomputable def elemChain {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hκ' : ℵ₀ < κ)
    (hκθ : κ ≤ θ) (X₀ : Language.set.ElementarySubstructure (H_ θ)) :
    Ordinal.{u} → Language.set.ElementarySubstructure (H_ θ) := fun o ↦
  letI := Classical.propDecidable
  Ordinal.limitRecOn o X₀
    (fun ξ X ↦ if h : ξ < κ.ord ∧ #X < Cardinal.lift.{u + 1} κ then
        (nextElementaryStep hκ hκ' hκθ X h.2 ξ h.1).val
      else X)
    (fun o _ f ↦ if h : Nonempty (Set.Iio o) ∧
          Directed (· ≤ ·)
            (fun i : Set.Iio o ↦ (f i.val i.property : Language.set.Substructure (H_ θ))) then
        letI := h.1
        iSupElementary (fun i : Set.Iio o ↦ f i.val i.property) h.2
      else ⊤)

private theorem elemChain_add_one {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hκ' : ℵ₀ < κ)
    (hκθ : κ ≤ θ) (X₀ : Language.set.ElementarySubstructure (H_ θ))
    {ξ : Ordinal.{u}} (hξ : ξ < κ.ord)
    (hcard : #(elemChain hκ hκ' hκθ X₀ ξ) < Cardinal.lift.{u + 1} κ) :
    elemChain hκ hκ' hκθ X₀ (ξ + 1) =
      (nextElementaryStep hκ hκ' hκθ (elemChain hκ hκ' hκθ X₀ ξ) hcard ξ hξ).val := by
  unfold elemChain
  rw [Ordinal.limitRecOn_add_one]
  exact dite_eq_left ⟨hξ, hcard⟩

private theorem elemChain_limit {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hκ' : ℵ₀ < κ)
    (hκθ : κ ≤ θ) (X₀ : Language.set.ElementarySubstructure (H_ θ))
    {o : Ordinal.{u}} (hlim : Order.IsSuccLimit o)
    (hdir : Directed (· ≤ ·)
      (fun i : Set.Iio o ↦ (elemChain hκ hκ' hκθ X₀ i.val : Language.set.Substructure (H_ θ)))) :
    haveI : Nonempty (Set.Iio o) := ⟨⟨0, hlim.pos⟩⟩
    elemChain hκ hκ' hκθ X₀ o =
      iSupElementary (fun i : Set.Iio o ↦ elemChain hκ hκ' hκθ X₀ i.val) hdir := by
  have hne : Nonempty (Set.Iio o) := ⟨⟨0, hlim.pos⟩⟩
  unfold elemChain
  rw [Ordinal.limitRecOn_limit o _ _ _ hlim]
  exact dite_eq_left ⟨hne, hdir⟩

private theorem directed_elemChain {o : Ordinal.{u}}
    (C : Ordinal.{u} → Language.set.ElementarySubstructure (H_ θ))
    (hmono : ∀ η < o, ∀ ξ < η, C ξ ≤ C η) :
    Directed (· ≤ ·) (fun i : Set.Iio o ↦ (C i.val : Language.set.Substructure (H_ θ))) :=
  (monotone_iff_forall_lt (f := fun i : Set.Iio o ↦ (C i.val : Language.set.Substructure (H_ θ)))
    |>.2 fun _ j hij ↦ hmono _ j.property _ hij).directed_le

private theorem elemChain_spec {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hκ' : ℵ₀ < κ)
    (hκθ : κ ≤ θ) {a : H_ θ} {X₀ : Language.set.ElementarySubstructure (H_ θ)}
    (ha₀ : a ∈ X₀) (hX₀ : #X₀ < Cardinal.lift.{u + 1} κ) {o : Ordinal.{u}} (ho : o < κ.ord) :
    a ∈ elemChain hκ hκ' hκθ X₀ o ∧ #(elemChain hκ hκ' hκθ X₀ o) < Cardinal.lift.{u + 1} κ ∧
      ∀ η < o, elemChain hκ hκ' hκθ X₀ η ≤ elemChain hκ hκ' hκθ X₀ o := by
  induction o using Ordinal.limitRecOn with
  | zero =>
    refine ⟨by simpa [elemChain] using ha₀, by simpa [elemChain] using hX₀,
      fun _ h ↦ (not_lt_bot h).elim⟩
  | add_one ξ ih =>
    have hξ : ξ < κ.ord := (Order.lt_succ ξ).trans ho
    obtain ⟨haξ, hcardξ, hmonoξ⟩ := ih hξ
    rw [elemChain_add_one hκ hκ' hκθ X₀ hξ hcardξ]
    have hprop := (nextElementaryStep hκ hκ' hκθ (elemChain hκ hκ' hκθ X₀ ξ) hcardξ ξ hξ).prop
    refine ⟨hprop.1 haξ, hprop.2.1, fun η hη ↦ ?_⟩
    rcases (Order.lt_succ_iff.1 hη).eq_or_lt with rfl | hlt
    · exact hprop.1
    · exact (hmonoξ η hlt).trans hprop.1
  | limit o hlim ih =>
    have : Nonempty (Set.Iio o) := ⟨⟨0, hlim.pos⟩⟩
    have hdir := directed_elemChain (elemChain hκ hκ' hκθ X₀) fun η hη ↦ (ih η hη (hη.trans ho)).2.2
    rw [elemChain_limit hκ hκ' hκθ X₀ hlim hdir]
    refine ⟨(Substructure.mem_iSup_of_directed hdir).2
        ⟨⟨0, hlim.pos⟩, (ih 0 hlim.pos (hlim.pos.trans ho)).1⟩, ?_,
      fun η hη x hx ↦ (Substructure.mem_iSup_of_directed hdir).2 ⟨⟨η, hη⟩, hx⟩⟩
    refine mk_iSupElementary_lt hκ _ hdir ?_ fun i ↦ (ih i.val i.property (i.property.trans ho)).2.1
    rw [Ordinal.cardinalMk_Iio]
    exact Cardinal.lift_lt.2 (lt_ord.1 ho)

private theorem mem_elemChain_of_isSuccLimit {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hκ' : ℵ₀ < κ)
    (hκθ : κ ≤ θ) {a : H_ θ} {X₀ : Language.set.ElementarySubstructure (H_ θ)}
    (ha₀ : a ∈ X₀) (hX₀ : #X₀ < Cardinal.lift.{u + 1} κ) {o : Ordinal.{u}}
    (ho : o < κ.ord) (hlim : Order.IsSuccLimit o) {x : H_ θ}
    (hx : x ∈ elemChain hκ hκ' hκθ X₀ o) :
    ∃ η < o, x ∈ elemChain hκ hκ' hκθ X₀ η := by
  have : Nonempty (Set.Iio o) := ⟨⟨0, hlim.pos⟩⟩
  have hdir := directed_elemChain (elemChain hκ hκ' hκθ X₀) fun η hη ↦
    (elemChain_spec hκ hκ' hκθ ha₀ hX₀ (hη.trans ho)).2.2
  rw [elemChain_limit hκ hκ' hκθ X₀ hlim hdir] at hx
  obtain ⟨⟨η, hη⟩, hηx⟩ := (Substructure.mem_iSup_of_directed hdir).1 hx
  exact ⟨η, hη, hηx⟩

private theorem isNormal_supOrdBelow_elemChain {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    (hκ' : ℵ₀ < κ) (hκθ : κ ≤ θ) {a : H_ θ} {X₀ : Language.set.ElementarySubstructure (H_ θ)}
    (ha₀ : a ∈ X₀) (hX₀ : #X₀ < Cardinal.lift.{u + 1} κ) :
    Order.IsNormal (fun ξ : Set.Iio κ.ord ↦
      (⟨supOrdBelow κ (elemChain hκ hκ' hκθ X₀ ξ.val),
        supOrdBelow_lt hκ (elemChain_spec hκ hκ' hκθ ha₀ hX₀ ξ.property).2.1⟩ :
          Set.Iio κ.ord)) := by
  let chain := elemChain hκ hκ' hκθ X₀
  have hmono : ∀ {η ξ : Ordinal.{u}}, η ≤ ξ → ξ < κ.ord → chain η ≤ chain ξ := fun hle hξ ↦
    map_le_of_lt_imp_le_of_le ((elemChain_spec hκ hκ' hκθ ha₀ hX₀ hξ).2.2 _) hle
  rw [Order.isNormal_iff]
  refine ⟨fun η ξ hlt ↦ ?_, fun o ho b hb ↦ ?_⟩
  · have hcardη := (elemChain_spec hκ hκ' hκθ ha₀ hX₀ η.property).2.1
    have hstep := elemChain_add_one hκ hκ' hκθ X₀ η.property hcardη
    obtain ⟨y, hy, hyeq⟩ :=
      (nextElementaryStep hκ hκ' hκθ (chain η.val) hcardη η.val η.property).prop.2.2
        (supOrdBelow κ (chain η.val)) (lt_of_lt_of_le (Order.lt_succ _) (le_max_left _ _))
    have hy' : y ∈ chain (Order.succ η.val) := by
      rw [Order.succ_eq_add_one]
      dsimp only [chain]
      rwa [hstep]
    exact lt_supOrdBelow (supOrdBelow_lt hκ hcardη)
      ⟨y, hmono (Order.succ_le_of_lt hlt) ξ.property hy', hyeq⟩
  · have : Nonempty (chain o.val) :=
      ⟨⟨a, (elemChain_spec hκ hκ' hκθ ha₀ hX₀ o.property).1⟩⟩
    refine Subtype.mk_le_mk.2 (ciSup_le fun x ↦ ?_)
    obtain ⟨η, hηo, hηx⟩ :=
      mem_elemChain_of_isSuccLimit hκ hκ' hκθ ha₀ hX₀ o.property (ho.subtypeVal (.Iio _)) x.prop
    exact (le_ciSup Ordinal.bddAbove_of_small (⟨x.val, hηx⟩ : chain η)).trans
      (Subtype.mk_le_mk.1 (hb ⟨η, hηo.trans o.property⟩ hηo))

/-- For a regular uncountable cardinal `κ ≤ θ` and `a ∈ H_θ`, the ordinals `α < κ.ord` realized
as `{β < κ.ord | β.toZFSet ∈ X}` for some elementary substructure `X` of `H_θ` containing `a` and
of cardinality below `κ` include a closed unbounded subset of `Set.Iio κ.ord`. -/
theorem exists_isClub_elementarySubstructure_hereditarilyLT {κ : Cardinal.{u}}
    (hκ : κ.IsRegular) (hκ' : ℵ₀ < κ) (hκθ : κ ≤ θ) (a : H_ θ) :
    ∃ C : Set (Set.Iio κ.ord), IsClub C ∧ ∀ α ∈ C,
      ∃ X : Language.set.ElementarySubstructure (H_ θ),
        a ∈ X ∧ #X < Cardinal.lift.{u + 1} κ ∧
        {β : Ordinal.{u} | β < κ.ord ∧ β.toZFSet ∈ Subtype.val '' (X : Set (H_ θ))} =
          Set.Iio α.val := by
  have h0_ex := exists_elementarySubstructure_hereditarilyLT_card_le θ {a}
  let X₀ : Language.set.ElementarySubstructure (H_ θ) := Classical.choose h0_ex
  have hX₀ := Classical.choose_spec h0_ex
  have ha₀ : a ∈ X₀ := hX₀.1 (Set.mem_singleton a)
  have hω_lt : (ℵ₀ : Cardinal.{u + 1}) < Cardinal.lift.{u + 1} κ :=
    Cardinal.aleph0_lt_lift.2 hκ'
  have h1_lt : (1 : Cardinal.{u + 1}) < Cardinal.lift.{u + 1} κ :=
    Cardinal.one_lt_aleph0.trans hω_lt
  have hX₀_card : #X₀ < Cardinal.lift.{u + 1} κ :=
    hX₀.2.trans_lt (max_lt (by rwa [mk_singleton]) hω_lt)
  let chain := elemChain hκ hκ' hκθ X₀
  let f : Set.Iio κ.ord → Set.Iio κ.ord := fun ξ ↦
    ⟨supOrdBelow κ (chain ξ.val),
      supOrdBelow_lt hκ (elemChain_spec hκ hκ' hκθ ha₀ hX₀_card ξ.property).2.1⟩
  have hf_normal : Order.IsNormal f := isNormal_supOrdBelow_elemChain hκ hκ' hκθ ha₀ hX₀_card
  have hcof : Order.cof (Set.Iio κ.ord) ≠ (ℵ₀ : Cardinal.{u + 1}) := by
    rw [Ordinal.cof_Iio, ← Ordinal.lift_cof, hκ.cof_ord, ← Cardinal.lift_aleph0.{u + 1, u}]
    exact (Cardinal.lift_lt.2 hκ').ne'
  refine ⟨f.fixedPoints, hf_normal.isClub_fixedPoints hcof, fun α hα ↦ ?_⟩
  refine ⟨chain α.val, (elemChain_spec hκ hκ' hκθ ha₀ hX₀_card α.property).1,
    (elemChain_spec hκ hκ' hκθ ha₀ hX₀_card α.property).2.1, ?_⟩
  ext β
  simp only [Set.mem_ofPred_eq, Set.mem_Iio]
  refine ⟨fun ⟨hβκ, hβX⟩ ↦ (lt_supOrdBelow hβκ hβX).trans_eq (congrArg Subtype.val hα),
    fun hβα ↦ ?_⟩
  have hβκ : β < κ.ord := hβα.trans α.property
  have hcardβ := (elemChain_spec hκ hκ' hκθ ha₀ hX₀_card hβκ).2.1
  have hstep := elemChain_add_one hκ hκ' hκθ X₀ hβκ hcardβ
  obtain ⟨y, hy, hyeq⟩ :=
    (nextElementaryStep hκ hκ' hκθ (chain β) hcardβ β hβκ).prop.2.2
      β (lt_of_lt_of_le (Order.lt_succ β) (le_max_right _ _))
  have hmono : chain (β + 1) ≤ chain α.val :=
    map_le_of_lt_imp_le_of_le ((elemChain_spec hκ hκ' hκθ ha₀ hX₀_card α.property).2.2 _)
      (Order.succ_le_of_lt hβα)
  have hy' : y ∈ chain (β + 1) := by
    dsimp only [chain]
    rwa [hstep]
  exact ⟨hβκ, ⟨y, hmono hy', hyeq⟩⟩

end ZFSet
