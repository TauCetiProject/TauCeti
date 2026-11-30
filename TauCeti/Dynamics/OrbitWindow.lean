/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.BirkhoffSum.Basic
public import Mathlib.Dynamics.TopologicalEntropy.DynamicalEntourage
public import Mathlib.GroupTheory.GroupAction.IterateAct
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-!
# Finite orbit observations

For an action of `M` on `X`, a finite window `F : Finset M` and a label `ξ : X → A`, the
*orbit label* `TauCeti.orbitLabel F ξ x = (g ↦ ξ (g • x))`, indexed by the subtype `F`, records
the labels along the window. The *window sum* `TauCeti.windowSum F f x = ∑ g ∈ F, f (g • x)` adds
an observable along it, and the *orbit entourage*
`TauCeti.orbitEntourage F U = {(x, y) | ∀ g ∈ F, (g • x, g • y) ∈ U}` asks two orbits to stay
`U`-close along it. These need no amenability.

Window sums turn disjoint unions of windows into sums, entourages turn unions of windows into
intersections, and for a monoid action, translating the window on the right by `h` is evaluating
at `h • x` (for window sums, when `(· * h)` is injective on the window, as it is for
`IterateMulAct T`). For the action of
`IterateMulAct T` (`n • x = T^[n] x`) and the window `{0, …, n - 1}`
(`TauCeti.iterateWindow T n`), they are Mathlib's `birkhoffSum` and `Dynamics.dynEntourage`, and
the orbit label reads `ξ (T^[k] x)` at `k < n`. Reindexed along
`TauCeti.iterateWindowEquivFin T n : iterateWindow T n ≃ Fin n`, it is the itinerary
`TauCeti.iteratedPartitionLabel T ξ n` (`TauCeti.orbitLabel_iterateWindow`, in
`TauCeti.Dynamics.Ergodic.MeasureEntropy.Basic`).

## Main definitions

* `TauCeti.orbitLabel F ξ`, `TauCeti.windowSum F f`, `TauCeti.orbitEntourage F U`.
* `TauCeti.iterateWindow T n`: the window `{0, …, n - 1}` of `IterateMulAct T`.
* `TauCeti.iterateWindowEquivFin T n`: its equivalence with `Fin n`.

## Main results

* `TauCeti.measurable_orbitLabel`, `TauCeti.measurable_windowSum`: measurability.
* `TauCeti.windowSum_union`, `TauCeti.orbitEntourage_union`: finite-union laws.
* `TauCeti.windowSum_image_mulRight`, `TauCeti.orbitEntourage_image_mulRight`,
  `TauCeti.orbitLabel_image_mulRight`, `TauCeti.comp_orbitLabel_image_mulRight`: right
  translation of the window for monoid actions.
* `TauCeti.windowSum_iterateWindow`, `TauCeti.orbitEntourage_iterateWindow`: the
  identifications with `birkhoffSum` and `dynEntourage`.
* `TauCeti.orbitLabel_iterateWindow_mk`: the orbit label of `IterateMulAct T` along
  `{0, …, n - 1}` reads `ξ (T^[k] x)` at `k < n`.
-/

public section

open Finset

namespace TauCeti

variable {M X A E : Type*}

section SMul

variable [SMul M X]

/-- The orbit label of `ξ` along the window `F`: `x ↦ (g ↦ ξ (g • x))`, indexed by `F`. -/
def orbitLabel (F : Finset M) (ξ : X → A) (x : X) : F → A :=
  fun g ↦ ξ ((g : M) • x)

@[simp]
theorem orbitLabel_apply (F : Finset M) (ξ : X → A) (x : X) (g : F) :
    orbitLabel F ξ x g = ξ ((g : M) • x) :=
  (rfl)

/-- The window sum of `f` along `F`: `x ↦ ∑ g ∈ F, f (g • x)`. -/
def windowSum [AddCommMonoid E] (F : Finset M) (f : X → E) (x : X) : E :=
  ∑ g ∈ F, f (g • x)

theorem windowSum_def [AddCommMonoid E] (F : Finset M) (f : X → E) (x : X) :
    windowSum F f x = ∑ g ∈ F, f (g • x) :=
  (rfl)

/-- The orbit entourage of `U` along `F`: the pairs whose orbits stay `U`-close along `F`. -/
def orbitEntourage (F : Finset M) (U : SetRel X X) : SetRel X X :=
  {p | ∀ g ∈ F, (g • p.1, g • p.2) ∈ U}

@[simp]
theorem mem_orbitEntourage {F : Finset M} {U : SetRel X X} {x y : X} :
    (x, y) ∈ orbitEntourage F U ↔ ∀ g ∈ F, (g • x, g • y) ∈ U :=
  Iff.rfl

/-- **Check.** The empty window gives the universal entourage. -/
@[simp]
theorem orbitEntourage_empty (U : SetRel X X) : orbitEntourage (∅ : Finset M) U = Set.univ := by
  ext ⟨x, y⟩
  simp

/-- **Check.** The empty window gives a constant label, with values in the one-point type
`∅ → A`. -/
theorem orbitLabel_empty (ξ η : X → A) (x y : X) :
    orbitLabel (∅ : Finset M) ξ x = orbitLabel ∅ η y :=
  funext fun g ↦ (Finset.notMem_empty _ g.property).elim

/-- The empty window gives the window sum `0`. -/
@[simp]
theorem windowSum_empty [AddCommMonoid E] (f : X → E) : windowSum (∅ : Finset M) f = 0 := by
  funext _
  simp [windowSum]

/-- **Check.** A singleton window `{g}` gives the entourage `{(x, y) | (g • x, g • y) ∈ U}`. -/
@[simp]
theorem orbitEntourage_singleton (g : M) (U : SetRel X X) :
    orbitEntourage {g} U = {p | (g • p.1, g • p.2) ∈ U} := by
  ext ⟨x, y⟩
  simp

/-- **Check.** A singleton window `{g}` gives the label `ξ ∘ (g • ·)`, read at its point. -/
theorem orbitLabel_singleton (g : M) (ξ : X → A) (x : X) :
    orbitLabel {g} ξ x ⟨g, mem_singleton_self g⟩ = ξ (g • x) :=
  (rfl)

/-- A singleton window `{g}` gives the sum `f ∘ (g • ·)`. -/
@[simp]
theorem windowSum_singleton [AddCommMonoid E] (g : M) (f : X → E) :
    windowSum {g} f = fun x ↦ f (g • x) := by
  ext x
  simp [windowSum]

/-- Window sums add over disjoint unions of windows. -/
theorem windowSum_union [AddCommMonoid E] [DecidableEq M] {F G : Finset M} (h : Disjoint F G)
    (f : X → E) (x : X) : windowSum (F ∪ G) f x = windowSum F f x + windowSum G f x :=
  sum_union h

/-- The orbit entourage of a union of windows is the intersection of their entourages. -/
theorem orbitEntourage_union [DecidableEq M] (F G : Finset M) (U : SetRel X X) :
    orbitEntourage (F ∪ G) U = orbitEntourage F U ∩ orbitEntourage G U := by
  ext ⟨x, y⟩
  simp only [mem_orbitEntourage, mem_union, Set.mem_inter_iff]
  exact ⟨fun h ↦ ⟨fun g hg ↦ h g (.inl hg), fun g hg ↦ h g (.inr hg)⟩,
    fun h g hg ↦ hg.elim (h.1 g) (h.2 g)⟩

/-- Larger windows give smaller orbit entourages. -/
theorem orbitEntourage_anti {F G : Finset M} (hFG : F ⊆ G) (U : SetRel X X) :
    orbitEntourage G U ⊆ orbitEntourage F U :=
  fun _ h g hg ↦ h g (hFG hg)

/-- Orbit entourages are monotone in the entourage. -/
theorem orbitEntourage_mono (F : Finset M) {U V : SetRel X X} (hUV : U ⊆ V) :
    orbitEntourage F U ⊆ orbitEntourage F V :=
  fun _ h g hg ↦ hUV (h g hg)

/-- Restricting a window restricts the orbit label. -/
theorem orbitLabel_restrict {F G : Finset M} (hFG : F ⊆ G) (ξ : X → A) (x : X) (g : F) :
    orbitLabel G ξ x ⟨g, hFG g.property⟩ = orbitLabel F ξ x g :=
  (rfl)

section Measurable

variable [MeasurableSpace X] [MeasurableSpace A]

/-- The orbit label of a measurable label along a window of measurable maps is measurable. -/
theorem measurable_orbitLabel (F : Finset M) {ξ : X → A} (hξ : Measurable ξ)
    (hsmul : ∀ g ∈ F, Measurable (g • · : X → X)) : Measurable (orbitLabel F ξ) :=
  measurable_pi_iff.2 fun g ↦ hξ.comp (hsmul g g.property)

/-- The window sum of a measurable observable along a window of measurable maps is
measurable. -/
theorem measurable_windowSum [AddCommMonoid E] [MeasurableSpace E] [MeasurableAdd₂ E]
    (F : Finset M) {f : X → E} (hf : Measurable f) (hsmul : ∀ g ∈ F, Measurable (g • · : X → X)) :
    Measurable (windowSum F f) :=
  Finset.measurable_sum F fun g hg ↦ hf.comp (hsmul g hg)

end Measurable

end SMul

section Monoid

variable [Monoid M] [MulAction M X]

/-- **Right translation of a window.** Translating the window on the right by `h`, injectively
on the window, evaluates the window sum at `h • x`. -/
theorem windowSum_image_mulRight [AddCommMonoid E] [DecidableEq M] (F : Finset M) (h : M)
    (hinj : Set.InjOn (· * h) F) (f : X → E) (x : X) :
    windowSum (F.image (· * h)) f x = windowSum F f (h • x) := by
  rw [windowSum, sum_image hinj]
  simp [windowSum, mul_smul]

/-- Translating the window on the right by `h` pulls the orbit entourage back along `h • ·`. -/
theorem orbitEntourage_image_mulRight [DecidableEq M] (F : Finset M) (h : M) (U : SetRel X X) :
    orbitEntourage (F.image (· * h)) U = Prod.map (h • ·) (h • ·) ⁻¹' orbitEntourage F U := by
  ext ⟨x, y⟩
  simp only [mem_orbitEntourage, forall_mem_image, Set.mem_preimage, Prod.map_apply]
  simp [mul_smul]

/-- Translating the window on the right by `h` gives the orbit label at `h • x`, reindexed. -/
theorem orbitLabel_image_mulRight [DecidableEq M] (F : Finset M) (h : M) (ξ : X → A) (x : X)
    (g : F) :
    orbitLabel (F.image (· * h)) ξ x ⟨(g : M) * h, mem_image_of_mem _ g.property⟩ =
      orbitLabel F ξ (h • x) g := by
  simp [mul_smul]

/-- **Right translation of a window**, function-level form. The orbit label along `F * h`, read
at `g * h` for `g ∈ F`, is the orbit label along `F` at `h • x`. -/
theorem comp_orbitLabel_image_mulRight [DecidableEq M] (F : Finset M) (h : M) (ξ : X → A) :
    (fun (v : F.image (· * h) → A) (g : F) ↦ v ⟨(g : M) * h, mem_image_of_mem _ g.property⟩) ∘
        orbitLabel (F.image (· * h)) ξ =
      orbitLabel F ξ ∘ (h • ·) :=
  funext fun x ↦ funext (orbitLabel_image_mulRight F h ξ x)

end Monoid

section Iterate

variable (T : X → X)

/-- The window `{0, …, n - 1}` of `IterateMulAct T`. -/
def iterateWindow (n : ℕ) : Finset (IterateMulAct T) :=
  (range n).map
    ⟨IterateMulAct.mk, Function.LeftInverse.injective (g := IterateMulAct.val) fun _ ↦ rfl⟩

@[simp]
theorem mem_iterateWindow {n : ℕ} {g : IterateMulAct T} : g ∈ iterateWindow T n ↔ g.val < n := by
  constructor
  · rintro hg
    obtain ⟨k, hk, rfl⟩ := mem_map.1 hg
    exact mem_range.1 hk
  · intro hg
    exact mem_map.2 ⟨g.val, mem_range.2 hg, rfl⟩

/-- The window `{0, …, n - 1}` has `n` elements. -/
@[simp]
theorem card_iterateWindow (n : ℕ) : #(iterateWindow T n) = n := by
  simp [iterateWindow]

/-- The window of length `0` is empty. -/
@[simp]
theorem iterateWindow_zero : iterateWindow T 0 = ∅ := by
  simp [iterateWindow]

/-- Longer windows contain shorter ones. -/
theorem iterateWindow_mono : Monotone (iterateWindow T) :=
  fun _ _ hmn _ hg ↦ (mem_iterateWindow T).2 (((mem_iterateWindow T).1 hg).trans_le hmn)

/-- The window `{0, …, n - 1}` of `IterateMulAct T` is equivalent to `Fin n` by `g ↦ g.val`. -/
def iterateWindowEquivFin (n : ℕ) : iterateWindow T n ≃ Fin n where
  toFun g := ⟨(g : IterateMulAct T).val, (mem_iterateWindow T).1 g.property⟩
  invFun k := ⟨IterateMulAct.mk k, (mem_iterateWindow T).2 k.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `iterateWindowEquivFin T n` sends `g` to `g.val`. -/
@[simp]
theorem iterateWindowEquivFin_apply_val (n : ℕ) (g : iterateWindow T n) :
    ((iterateWindowEquivFin T n g : Fin n) : ℕ) = (g : IterateMulAct T).val :=
  (rfl)

/-- The inverse of `iterateWindowEquivFin T n` sends `k` to `IterateMulAct.mk k`. -/
@[simp]
theorem iterateWindowEquivFin_symm_apply_coe (n : ℕ) (k : Fin n) :
    ((iterateWindowEquivFin T n).symm k : IterateMulAct T) = IterateMulAct.mk k :=
  (rfl)

/-- Window sums of `IterateMulAct T` along `{0, …, n - 1}` are Birkhoff sums. -/
@[simp]
theorem windowSum_iterateWindow [AddCommMonoid E] (f : X → E) (n : ℕ) :
    windowSum (iterateWindow T n) f = birkhoffSum T f n := by
  ext x
  simp only [windowSum, iterateWindow, birkhoffSum, sum_map, Function.Embedding.coeFn_mk,
    IterateMulAct.mk_smul]

/-- Orbit entourages of `IterateMulAct T` along `{0, …, n - 1}` are dynamical entourages. -/
@[simp]
theorem orbitEntourage_iterateWindow (U : SetRel X X) (n : ℕ) :
    orbitEntourage (iterateWindow T n) U = Dynamics.dynEntourage T U n := by
  ext ⟨x, y⟩
  rw [mem_orbitEntourage, Dynamics.mem_dynEntourage]
  constructor
  · intro h k hk
    simpa only [IterateMulAct.mk_smul] using h (IterateMulAct.mk k) ((mem_iterateWindow T).2 hk)
  · rintro h ⟨k⟩ hg
    simpa only [IterateMulAct.mk_smul] using h k ((mem_iterateWindow T).1 hg)

/-- The orbit label of `IterateMulAct T` along `{0, …, n - 1}` reads `ξ (T^[k] x)` at
`k < n`. -/
theorem orbitLabel_iterateWindow_mk (ξ : X → A) (n : ℕ) (x : X) (k : ℕ) (hk : k < n) :
    orbitLabel (iterateWindow T n) ξ x ⟨IterateMulAct.mk k, (mem_iterateWindow T).2 hk⟩ =
      ξ (T^[k] x) := by
  rw [orbitLabel_apply, IterateMulAct.mk_smul]

end Iterate

end TauCeti
