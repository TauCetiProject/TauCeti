/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Notation.Pi.Defs
public import Mathlib.Data.Int.Init
public import Mathlib.Data.Set.Inclusion
public import Mathlib.Logic.Equiv.Set
public import Mathlib.Logic.Function.Basic
public import Mathlib.Logic.Function.DependsOn
public import Mathlib.Order.BoundedOrder.Basic
public import Mathlib.Tactic.Coe

/-!
# Extending functions along injections

A function `a` on `ℕ` extends to `ℤ` along the cast `ℕ → ℤ` by `Function.extend`, with a
fallback function `e` supplying the values off the range of the cast. This file records that the
negative integers lie off that range, so the extension agrees with the fallback there.
Translated extensions can be checked before the anchor and at natural-number offsets.
For a function constant before a natural anchor, extending its tail and translating gives
the same integer function as extending the original function.

A function `g` on a subset `t` extends to the whole type along `Subtype.val`, for instance by
zero. Restricting `g` to a smaller subset `s` before extending does not change the extension at
the points which lie in `s` as soon as they lie in `t`.

A dependent function on the range of an injection `f` extends to the whole index type by a
fallback function off the range (`Function.Injective.piExtend`), so restriction
`g ↦ fun i ↦ g (f i)` of dependent functions along `f` is surjective.

A zero-preserving map commutes with extension by zero. Extensions by zero along postcomposition
vanish on functions having a value outside the range of the postcomposed map.

## Main results

* `Function.extend_apply_of_mem_range`: on the range of any map, extension evaluates the
  original function at the preimage chosen by `Function.invFun`.
* `Function.extend_natCast_of_neg`: the extension of `a` along `ℕ → ℤ` with fallback `e` takes
  the value `e n` at every negative integer `n`.
* `Function.Injective.extend_comp_extend`: extension along a composite `f₂₃ ∘ f₁₂` is the iterated
  extension, provided only the outer map `f₂₃` is injective.
* `Function.extend_eq_of_forall`, `Function.extend_subtypeVal_eq`, and
  `Function.extend_prodMap_subtypeVal_eq`: `Function.extend` evaluates to the fallback at a point
  whenever the extended function agrees with the fallback on every preimage of that point (including
  vacuously off the range).
* `Function.comp_extend_zero`: a zero-preserving map commutes with extension by zero.
* `Function.extend_subtypeVal_comp_inclusion`: extending a function on `t` and extending its
  restriction to `s ⊆ t` agree at every point of `s` and every point outside `t`.
* `Function.extend_comp_eq_of_forall_notMem_range`: a function agreeing with the fallback off
  the range of a map is the extension of its restriction. The version on a set is
  `Function.eqOn_extend_comp_of_forall_notMem_range`.
* `Function.Injective.extend_top_lt_top_iff`: where an extension by `⊤` is smaller than `⊤`.
* `Function.FactorsThrough.extend_restrictPreimage`: restricting an extension of `g` along `f` to a
  set is extending the restriction of `g` to the preimage of the set, if `g` is constant on the
  fibers of `f` over the points of the set.
* `Function.FactorsThrough.apply_extend_eq_apply`: gluing. Functions given on blocks of
  coordinates that agree where the blocks meet glue to one function, at which every functional
  of one block takes its value at that block's function.
* `Function.Injective.surjective_pi_comp_right`: restriction of dependent functions along an
  injection is surjective.
-/

public section

namespace Function

/-- A zero-preserving map commutes with extension by zero. -/
theorem comp_extend_zero {α : Sort*} {β γ δ : Type*} [Zero γ] [Zero δ] (ψ : γ → δ) (hψ : ψ 0 = 0)
    (f : α → β) (w : α → γ) :
    ψ ∘ extend f w 0 = extend f (ψ ∘ w) 0 := by
  have h : ψ ∘ (0 : β → γ) = 0 := funext fun _ ↦ hψ
  funext b
  rw [comp_apply, apply_extend ψ, h]

/-- On the range of `e`, the extension `Function.extend e f g` is `f` composed with the chosen
preimage `Function.invFun e`: both are defined through `Classical.choose` of the same existence
statement `∃ a, e a = j`. -/
theorem extend_apply_of_mem_range {α : Sort*} {β : Type*} {γ : Sort*} [Nonempty α]
    (e : α → β) (f : α → γ) (g : β → γ) {j : β} (h : j ∈ Set.range e) :
    Function.extend e f g j = f (Function.invFun e j) := by
  classical
  have h' : ∃ a, e a = j := Set.mem_range.1 h
  simp [Function.extend_def, Function.invFun, h']

/-- An extension takes values in the prescribed sets if both the original function and
the fallback do so at their respective indices. -/
theorem extend_mem {α β : Sort*} {γ : Type*} (f : α → β) {u : α → γ} {v : β → γ}
    {S : β → Set γ} (hu : ∀ a, u a ∈ S (f a)) (hv : ∀ b, v b ∈ S b) (b : β) :
    extend f u v b ∈ S b := by
  classical
  rw [extend_def]
  split
  · rename_i h
    simpa only [h.choose_spec] using hu h.choose
  · exact hv b

/-- The extension of a function on `ℕ` along the cast to `ℤ` agrees with the fallback at
negative integers. -/
theorem extend_natCast_of_neg {α : Sort*} (a : ℕ → α) (e : ℤ → α) {n : ℤ} (hn : n < 0) :
    extend ((↑) : ℕ → ℤ) a e n = e n :=
  extend_apply' _ _ _ fun ⟨_, _⟩ => by omega

/-- To prove a property of a translated natural-number extension, it suffices to check
integers below the anchor and natural-number offsets from it. -/
@[elab_as_elim]
theorem extend_natCast_sub_induction {α : Sort*} (a : ℕ → α) (e : α) (s n : ℤ)
    {P : ℤ → α → Prop} (hlt : ∀ n, n < s → P n e)
    (hadd : ∀ k : ℕ, P (s + k) (a k)) :
    P n (extend ((↑) : ℕ → ℤ) a (fun _ => e) (n - s)) := by
  rcases lt_or_ge n s with hn | hn
  · rw [extend_natCast_of_neg _ _ (by omega)]
    exact hlt n hn
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = s + k := ⟨(n - s).toNat, by omega⟩
    have hoff : s + (k : ℤ) - s = (k : ℤ) := by omega
    rw [hoff, Injective.extend_apply (fun _ _ h => Int.natCast_inj.mp h)]
    exact hadd k

/-- If a natural-indexed function is constant before `s`, its integer extension is
obtained by extending its tail and translating the index by `s`. -/
theorem extend_natCast_sub_natCast {α : Sort*} (a : ℕ → α) (e : α) (s : ℕ)
    (ha : ∀ k < s, a k = e) (n : ℤ) :
    extend ((↑) : ℕ → ℤ) (fun k => a (s + k)) (fun _ => e) (n - (s : ℤ)) =
      extend ((↑) : ℕ → ℤ) a (fun _ => e) n := by
  refine extend_natCast_sub_induction _ e (s : ℤ) n
    (P := fun n y => y = extend ((↑) : ℕ → ℤ) a (fun _ => e) n) ?_ ?_
  · intro n hn
    by_cases hn0 : n < 0
    · rw [extend_natCast_of_neg _ _ hn0]
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = (k : ℤ) := ⟨n.toNat, by omega⟩
      rw [Injective.extend_apply (fun _ _ h => Int.natCast_inj.mp h)]
      exact (ha k (by omega)).symm
  · intro k
    have hcast : (s : ℤ) + (k : ℤ) = ((s + k : ℕ) : ℤ) := by omega
    rw [hcast, Injective.extend_apply (fun _ _ h => Int.natCast_inj.mp h)]

/-- If `g` agrees with the fallback `e` at every preimage of `b` under `f` (including vacuously
when `b` has no preimage), then `Function.extend f g e b = e b`. -/
theorem extend_eq_of_forall {α β γ : Sort*} {f : α → β} (g : α → γ) (e : β → γ) {b : β}
    (hb : ∀ a, f a = b → g a = e b) :
    extend f g e b = e b := by
  classical
  by_cases h : ∃ a, f a = b
  · rw [extend_def, dite_eq_left_of_eq_true (eq_true h)]
    exact hb _ (Classical.choose_spec h)
  · exact extend_apply' g e b h

/-- Extending `g : Subtype p → γ` along `Subtype.val` with fallback `e` gives `e x` whenever `g`
agrees with `e x` on every witness of `p x` (including vacuously when `¬ p x`). -/
theorem extend_subtypeVal_eq {α γ : Sort*} {p : α → Prop} (g : Subtype p → γ) (e : α → γ) {x : α}
    (hg : ∀ hx : p x, g ⟨x, hx⟩ = e x) :
    extend Subtype.val g e x = e x := by
  refine extend_eq_of_forall g e ?_
  rintro ⟨_, hx⟩ rfl
  exact hg hx

/-- Extending `g : Subtype p × β → γ` along `Prod.map Subtype.val id` with fallback `e` gives
`e (x, y)` whenever `g (⟨x, hx⟩, y) = e (x, y)` for every `hx : p x` (including vacuously when
`¬ p x`). -/
theorem extend_prodMap_subtypeVal_eq {α β : Type*} {γ : Sort*} {p : α → Prop}
    (g : Subtype p × β → γ) (e : α × β → γ) {x : α} (y : β)
    (hg : ∀ hx : p x, g (⟨x, hx⟩, y) = e (x, y)) :
    extend (Prod.map Subtype.val id) g e (x, y) = e (x, y) :=
  extend_eq_of_forall g e fun ⟨⟨_, hx⟩, _⟩ h ↦ by
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
    exact hg hx

/-- Extending a function on `t` along `Subtype.val`, or first restricting it to a subset `s ⊆ t`,
gives the same value at a point `a` that lies in `s` whenever it lies in `t`: both are `g a` if
`a ∈ s`, and both are the fallback `e a` if `a ∉ t`. -/
theorem extend_subtypeVal_comp_inclusion {α β : Type*} {s t : Set α} (h : s ⊆ t) (g : t → β)
    (e : α → β) {a : α} (ha : a ∈ t → a ∈ s) :
    extend Subtype.val (g ∘ Set.inclusion h) e a = extend Subtype.val g e a := by
  by_cases hat : a ∈ t
  · exact (Subtype.val_injective.extend_apply _ e ⟨a, ha hat⟩).trans
      (Subtype.val_injective.extend_apply g e ⟨a, hat⟩).symm
  · have has : a ∉ s := fun has ↦ hat (h has)
    rw [extend_apply' _ _ _ fun ⟨b, hb⟩ ↦ has (hb ▸ b.property),
      extend_apply' _ _ _ fun ⟨b, hb⟩ ↦ hat (hb ▸ b.property)]

/-- `Function.extend` along a composite `f₂₃ ∘ f₁₂` is the iterated extension, provided only the
outer map `f₂₃` is injective. The inner extension of `g` along `f₁₂` uses the fallback `e' ∘ f₂₃`,
and the outer extension uses the fallback `e'`. This generalizes Mathlib's
`Function.Injective.extend_comp`, dropping injectivity of the inner map `f₁₂`. -/
theorem Injective.extend_comp_extend {α β γ δ : Type*} {f₁₂ : α → β} {f₂₃ : β → γ}
    (h : Function.Injective f₂₃) (g : α → δ) (e' : γ → δ) :
    extend (f₂₃ ∘ f₁₂) g e' = extend f₂₃ (extend f₁₂ g (e' ∘ f₂₃)) e' := by
  classical
  funext x
  simp only [Function.comp_def]
  by_cases hk : ∃ k, f₂₃ k = x
  · obtain ⟨k, rfl⟩ := hk
    rw [h.extend_apply]
    by_cases hx : ∃ a, f₁₂ a = k
    · have hpred : (fun a => f₂₃ (f₁₂ a) = f₂₃ k) = fun a => f₁₂ a = k :=
        funext fun a => propext h.eq_iff
      rw [extend_def, extend_def]
      simp only [hx, dite_true, hpred]
    · rw [extend_apply' _ _ _ hx,
        extend_apply' _ _ _ (fun ⟨a, ha⟩ => hx ⟨a, h.eq_iff.1 ha⟩)]
  · rw [extend_apply' _ _ _ hk, extend_apply' _ _ _ (fun ⟨a, ha⟩ => hk ⟨_, ha⟩)]

/-- The extension along a map `f` of the restriction `v ∘ f` of a function `v`, with fallback `e`,
has the value `v b` at `b`, if `v` and `e` agree at `b` or `b` lies in the range of `f`. No
injectivity is needed, since `v ∘ f` always factors through `f`. -/
theorem extend_comp_apply_of_notMem_range {α γ : Sort*} {β : Type*} {f : α → β} {v e : β → γ}
    {b : β} (hv : b ∉ Set.range f → v b = e b) : extend f (v ∘ f) e b = v b := by
  by_cases hb : b ∈ Set.range f
  · obtain ⟨a, rfl⟩ := hb
    exact FactorsThrough.extend_apply (fun _ _ h => congrArg v h) e a
  · rw [extend_apply' _ _ _ hb, hv hb]

/-- A function `v` that agrees with the fallback `e` off the range of a map `f` is the extension
along `f` of its restriction `v ∘ f`, with fallback `e`. For instance, a vector vanishing off the
range of `f` is the extension by zero of its restriction. No injectivity is needed, since `v ∘ f`
always factors through `f`. -/
theorem extend_comp_eq_of_forall_notMem_range {α γ : Sort*} {β : Type*} {f : α → β}
    {v e : β → γ} (hv : ∀ b ∉ Set.range f, v b = e b) :
    extend f (v ∘ f) e = v :=
  funext fun b ↦ extend_comp_apply_of_notMem_range (hv b)

/-- A function `v` that agrees with the fallback `e` at the points of a set `s` off the range of a
map `f` is on `s` the extension along `f` of its restriction `v ∘ f`, with fallback `e`. -/
theorem eqOn_extend_comp_of_forall_notMem_range {α : Sort*} {β γ : Type*} {f : α → β}
    {v e : β → γ} {s : Set β} (hv : ∀ b ∈ s, b ∉ Set.range f → v b = e b) :
    Set.EqOn (extend f (v ∘ f) e) v s :=
  fun b hb ↦ extend_comp_apply_of_notMem_range (hv b hb)

/-- The extension of `g` by `⊤` along an injection `f` is smaller than `⊤` exactly at the images of
the points at which `g` is smaller than `⊤`. -/
theorem Injective.extend_top_lt_top_iff {α : Sort*} {β γ : Type*} [Preorder γ] [OrderTop γ]
    {f : α → β} (hf : Injective f) {g : α → γ} {b : β} :
    extend f g ⊤ b < ⊤ ↔ ∃ a, g a < ⊤ ∧ f a = b := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_cases hb : ∃ a, f a = b
    · obtain ⟨a, rfl⟩ := hb
      exact ⟨a, by rwa [hf.extend_apply] at h, rfl⟩
    · rw [extend_apply' _ _ _ hb, Pi.top_apply] at h
      exact (lt_irrefl _ h).elim
  · rintro ⟨a, ha, rfl⟩
    rwa [hf.extend_apply]

/-- If `g` is constant on the fibers of `f` over the points of a set `t`, for instance if `f` is
injective on `f ⁻¹' t`, then the restriction to `t` of the extension of `g` along `f` is the
extension of the restriction of `g` to `f ⁻¹' t`, along the map from `f ⁻¹' t` to `t` induced by
`f`. -/
theorem FactorsThrough.extend_restrictPreimage {α β : Type*} {γ : Sort*} {f : α → β} {g : α → γ}
    {t : Set β} (hg : FactorsThrough (fun x : f ⁻¹' t ↦ g x) (t.restrictPreimage f)) (e : β → γ) :
    extend (t.restrictPreimage f) (fun x ↦ g x) (fun y ↦ e y) = fun y : t ↦ extend f g e y := by
  rw [← extend_comp_eq_of_forall_notMem_range (f := t.restrictPreimage f)
    (v := fun y : t ↦ extend f g e y) (e := fun y ↦ e y)]
  · classical
    congr 1
    funext x
    have h : ∃ a, f a = f x := ⟨x, rfl⟩
    have hmem : h.choose ∈ f ⁻¹' t := by
      rw [Set.mem_preimage, h.choose_spec]
      exact x.property
    rw [comp_apply, Set.restrictPreimage_coe, extend_def, dite_eq_left h]
    exact hg (a := x) (b := ⟨h.choose, hmem⟩) (Subtype.ext h.choose_spec.symm)
  · rw [Set.range_restrictPreimage]
    exact fun y hy ↦ extend_apply' _ _ _ hy

/-- Gluing along `e : κ → α` the functions `V i` given on the blocks `e '' (p ⁻¹' {i})`, which
agree wherever two blocks meet (`fun k => V (p k) (e k)` factors through `e`; for instance, the
blocks are pairwise disjoint when `p` factors through `e`). The function that takes the value
`V (p k) (e k)` at each `e k`, and the value of a fallback `f` off the range of `e`, has the same
image as `V i` under every `F` that depends only on the values on block `i`. -/
theorem FactorsThrough.apply_extend_eq_apply {ι κ α β γ : Type*} {p : κ → ι} {e : κ → α}
    {V : ι → α → β} (hV : (fun k => V (p k) (e k)).FactorsThrough e) (f : α → β)
    {F : (α → β) → γ} {i : ι} (hF : DependsOn F (e '' (p ⁻¹' {i}))) :
    F (extend e (fun k => V (p k) (e k)) f) = F (V i) :=
  hF <| Set.forall_mem_image.2 fun k hk => by
    rw [hV.extend_apply f k, Set.mem_singleton_iff.1 hk]

/-- The dependent extension of a family `k : ∀ i, G (f i)` along an injective map `f`, equal to `k`
on the range of `f` (`Function.Injective.piExtend_apply`) and to a fallback `g₀` off it
(`Function.Injective.piExtend_apply_of_notMem`). This is a dependent version of Mathlib's
`Function.extend`. -/
noncomputable def Injective.piExtend {σ τ : Type*} {G : τ → Sort*} {f : σ → τ} (hf : Injective f)
    (k : ∀ i, G (f i)) (g₀ : ∀ j, G j) : ∀ j, G j := by
  classical
  exact fun j ↦ if hj : j ∈ Set.range f then
    Equiv.piCongrLeft (fun j : Set.range f ↦ G j) (Equiv.ofInjective f hf) k ⟨j, hj⟩ else g₀ j

@[simp]
theorem Injective.piExtend_apply {σ τ : Type*} {G : τ → Sort*} {f : σ → τ} (hf : Injective f)
    (k : ∀ i, G (f i)) (g₀ : ∀ j, G j) (i : σ) : hf.piExtend k g₀ (f i) = k i := by
  simp only [piExtend, Set.mem_range_self, ↓reduceDIte]
  exact Equiv.piCongrLeft_apply_apply (fun j : Set.range f ↦ G j) (Equiv.ofInjective f hf) k i

theorem Injective.piExtend_apply_of_notMem {σ τ : Type*} {G : τ → Sort*} {f : σ → τ}
    (hf : Injective f) (k : ∀ i, G (f i)) (g₀ : ∀ j, G j) {j : τ} (hj : j ∉ Set.range f) :
    hf.piExtend k g₀ j = g₀ j := by
  simp only [piExtend, hj, ↓reduceDIte]

/-- Restriction `g ↦ fun i ↦ g (f i)` of dependent functions along an injective map `f` is
surjective: extend by a fallback `g₀` off the range of `f`. This is the dependent version of
Mathlib's `Function.Injective.surjective_comp_right'`; Mathlib's `Subtype.surjective_restrict` is
the case of `Subtype.val`. -/
theorem Injective.surjective_pi_comp_right {σ τ : Type*} {G : τ → Sort*} {f : σ → τ}
    (hf : Injective f) (g₀ : ∀ j, G j) : Surjective fun (g : ∀ j, G j) i ↦ g (f i) := fun k ↦
  ⟨hf.piExtend k g₀, funext (hf.piExtend_apply k g₀)⟩

end Function

namespace Function

/-- Extension by zero along postcomposition is zero on a function with a value outside the
range of the postcomposed map. -/
theorem extend_comp_eq_zero_of_exists_notMem_range {ι α β γ : Type*} [Zero γ] (f : α → β)
    (E : (ι → α) → γ) {i : ι → β} (hi : ∃ r, i r ∉ Set.range f) :
    extend (f ∘ ·) E 0 i = 0 :=
  extend_apply' _ _ _ (by rintro ⟨j, rfl⟩; simp at hi)

end Function
