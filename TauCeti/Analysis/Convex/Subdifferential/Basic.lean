/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Conjugate.Basic
public import TauCeti.Analysis.Convex.MonotoneSet
public import Mathlib.Analysis.Asymptotics.Defs
import TauCeti.Analysis.Convex.Function.Basic

/-!
# The subdifferential and conjugate-subgradient reciprocity

Let `E` and `F` be real vector spaces paired by `B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ`, written
`⟪x, y⟫ = B x y`, and let `f : E → EReal`. A point `y : F` is a *subgradient* of `f` at `x` when
`f x` is finite and the affine function `x' ↦ f x + ⟪x' - x, y⟫` lies below `f` everywhere; the
set of subgradients is the *subdifferential* `∂f(x)`. It is empty wherever `f` is infinite.

The subdifferential is characterised by equality in the Fenchel–Young inequality: `y ∈ ∂f(x)`
exactly when `f x + f⋆ y = ⟪x, y⟫`, where `f⋆` is the Legendre–Fenchel conjugate of
`TauCeti.Analysis.Convex.Conjugate.Basic`. Equivalently, `f x` is finite and `x` maximises
`x' ↦ ⟪x', y⟫ - f x'`; finiteness is not automatic, as the function `f = +∞` shows.
Since the equality is symmetric in `(f, x)` and `(f⋆, y)` up to the biconjugate, it gives the
*conjugate-subgradient reciprocity*: `y ∈ ∂f(x)` implies `x ∈ ∂f⋆(y)` (for the transposed
pairing), and the converse holds at every point where `f⋆⋆ x = f x`, which is in particular the
case whenever `∂f(x)` is nonempty. Almost nothing here needs `f` convex: the subdifferential of
an arbitrary extended-real function is defined by the same inequality, it is a closed convex
subset of `F` for any topology in which the functionals `B x` are continuous, and it is monotone.
Convexity of `f` enters only to make the set of points at which a fixed `y` is a subgradient
convex.

## Main definitions

* `TauCeti.subdifferential B f x` — the set of `y : F` with `f x` finite and
  `f x + B (x' - x) y ≤ f x'` for every `x'`.
* `TauCeti.subgradientImage B f s` — the subgradient image `⋃ x ∈ s, ∂f(x)` of a set `s`.

## Main statements

* `TauCeti.add_legendreTransformToReal_eq_inner_iff_mem_subdifferential` is the Fenchel–Young
  equality in the real representative, for a real-valued function on an inner product space and a
  point where its conjugate is finite, and `IsMaxOn.legendreTransformToReal_eq` computes that
  representative at a maximizer of the tilted objective.
* `TauCeti.mem_subdifferential_iff_forall_sub_le` — where `f x` is finite, a subgradient at `x` is a
  `y` for which `x` maximises `x' ↦ B x' y - f x'`, and
  `TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq` —
  **the Fenchel–Young equality characterisation** `y ∈ ∂f(x) ↔ f x + f⋆ y = B x y`;
* `TauCeti.mem_subdifferential_coe_iff` — for a real-valued `f` the finiteness condition is
  automatic and membership is the subgradient inequality, and
  `TauCeti.mem_subdifferential_iff_forall_toReal_add_le` is the same statement between real
  representatives on the effective domain, for an `f` that is never `⊥` and a point `x` with
  `f x ≠ ⊤`; its forward direction, for every `f`, is
  `TauCeti.toReal_add_le_toReal_of_mem_subdifferential`;
* `TauCeti.subdifferential_subset_subdifferential_of_le` — if `g ≤ f` and the two functions agree
  at `x`, then `∂g(x) ⊆ ∂f(x)`;
* `TauCeti.subdifferential_coe_const_mul` — `∂(c * g)(x) = c • ∂g(x)` for `c > 0` and a real
  function `g`, for every pairing;
* `TauCeti.mem_subdifferential_ite_iff` — for a real function extended by `⊤` off `Ω`, a
  subgradient at a point of `Ω` is a `y` satisfying the subgradient inequality on `Ω`;
* `TauCeti.add_mem_subdifferential_of_forall_apply_sub_nonpos` — adding an outer normal of the
  effective domain at `x` to a subgradient at `x` gives a subgradient at `x`;
* `TauCeti.mem_subdifferential_add_affine_iff` and `TauCeti.subgradientImage_add_affine` —
  adding the affine function `z ↦ B z q + c` translates subdifferentials and subgradient images
  by `q`, `TauCeti.subdifferential_add_const` — adding a real constant does not change the
  subdifferential, and `TauCeti.convex_epigraph_add_affine_iff` — adding an affine function
  preserves convexity of the real epigraph;
* `TauCeti.apply_le_apply_of_mem_subdifferential` — the subdifferential is monotone, and
  `TauCeti.isMonotoneSet_subdifferential` — its graph is a monotone set;
* `StrictConvexOn.eq_of_mem_subdifferential` — a function strictly convex on `s` has disjoint
  subdifferentials at distinct points of `s`;
* `TauCeti.mem_subdifferential_iff_of_forall_smul` — a subgradient at `x` of a positively
  homogeneous function `f` is a `y` with `B · y ≤ f` and equality at `x`;
* `TauCeti.convex_subdifferential` and `TauCeti.isClosed_subdifferential` — the subdifferential
  is convex, and closed for a topology making every `B x` continuous;
* `TauCeti.convex_setOf_mem_subdifferential` — for a convex `f`, the points at which a fixed `y`
  is a subgradient form a convex set;
* `TauCeti.mem_subdifferential_fenchelConjugate_of_mem_subdifferential` — **conjugate-subgradient
  reciprocity**: `y ∈ ∂f(x)` implies `x ∈ ∂f⋆(y)`;
* `TauCeti.fenchelConjugate_flip_fenchelConjugate_eq_of_mem_subdifferential` — `f⋆⋆ x = f x`
  wherever `f` has a subgradient;
* `TauCeti.mem_subdifferential_fenchelConjugate_iff` — where `f⋆⋆ x = f x`, the two subgradient
  relations are equivalent;
* `TauCeti.mem_subdifferential_fenchelConjugate_flip_of_le` — a subgradient `y` of `f` at `x` is
  a subgradient of `g⋆` for every `g ≥ f⋆` agreeing with `f⋆` at `y`.

## References

* R. T. Rockafellar, *Convex Analysis*, Princeton Mathematical Series 28, 1970, §23, in
  particular Theorem 23.5 and Corollary 23.5.1.
* I. Ekeland and R. Témam, *Convex Analysis and Variational Problems*, Classics in Applied
  Mathematics 28, SIAM 1999, Chapter I, §5.
-/

public section

noncomputable section

namespace TauCeti

section

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]

/-- The subdifferential of `f : E → EReal` at `x` with respect to the pairing `B`: the set of
`y : F` such that `f x` is finite and `f x + B (x' - x) y ≤ f x'` for every `x'`. It is empty
wherever `f` takes an infinite value. -/
def subdifferential (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (f : E → EReal) (x : E) : Set F :=
  {y | f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ ∀ x', f x + (B (x' - x) y : EReal) ≤ f x'}

variable (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) {f : E → EReal} {x : E} {y : F} {r : ℝ}

/-- The defining condition for a subgradient. -/
@[simp]
theorem mem_subdifferential_iff :
    y ∈ subdifferential B f x ↔
      f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ ∀ x', f x + (B (x' - x) y : EReal) ≤ f x' :=
  Iff.rfl

/-- A function has a subgradient at `x` only if it does not take the value `⊥` there. -/
theorem ne_bot_of_mem_subdifferential (h : y ∈ subdifferential B f x) : f x ≠ ⊥ :=
  h.1

/-- A function has a subgradient at `x` only if it does not take the value `⊤` there. -/
theorem ne_top_of_mem_subdifferential (h : y ∈ subdifferential B f x) : f x ≠ ⊤ :=
  h.2.1

/-- The subgradient inequality. -/
theorem add_le_of_mem_subdifferential (h : y ∈ subdifferential B f x) (x' : E) :
    f x + (B (x' - x) y : EReal) ≤ f x' :=
  h.2.2 x'

/-- Subgradients pass to larger functions with the same value: if `g ≤ f` and `f x ≤ g x`, then
every subgradient of `g` at `x` is a subgradient of `f` at `x`. No convexity is needed. -/
theorem subdifferential_subset_subdifferential_of_le {g : E → EReal} (hle : g ≤ f)
    (hx : f x ≤ g x) : subdifferential B g x ⊆ subdifferential B f x := by
  intro y hy
  rw [mem_subdifferential_iff, le_antisymm hx (hle x)]
  exact ⟨hy.1, hy.2.1, fun x' ↦ (hy.2.2 x').trans (hle x')⟩

/-- A function with a subgradient somewhere never takes the value `⊥`: the affine minorant
through the subgradient is real everywhere. -/
theorem apply_ne_bot_of_mem_subdifferential (h : y ∈ subdifferential B f x) (x' : E) :
    f x' ≠ ⊥ := by
  intro hx'
  have h' := add_le_of_mem_subdifferential B h x'
  rw [hx', le_bot_iff, EReal.add_eq_bot_iff] at h'
  exact h'.elim (ne_bot_of_mem_subdifferential B h) (EReal.coe_ne_bot _)

/-- The subdifferential is empty where the function takes the value `⊥`. -/
theorem subdifferential_eq_empty_of_eq_bot (h : f x = ⊥) : subdifferential B f x = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hy => ne_bot_of_mem_subdifferential B hy h

/-- The subdifferential is empty where the function takes the value `⊤`. -/
theorem subdifferential_eq_empty_of_eq_top (h : f x = ⊤) : subdifferential B f x = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hy => ne_top_of_mem_subdifferential B hy h

/-- For a real-valued function, a subgradient is a `y` satisfying the subgradient inequality. -/
-- Not `@[simp]`: `mem_subdifferential_iff` already rewrites the left-hand side, so this lemma
-- fails the `simpNF` linter.
theorem mem_subdifferential_coe_iff (f : E → ℝ) :
    y ∈ subdifferential B (fun x => (f x : EReal)) x ↔ ∀ x', f x + B (x' - x) y ≤ f x' := by
  simp only [mem_subdifferential_iff, ne_eq, EReal.coe_ne_bot, EReal.coe_ne_top,
    not_false_eq_true, true_and, ← EReal.coe_add, EReal.coe_le_coe_iff]

/-- A subgradient of a real-valued function is a linear tilt for which the point is a
global minimizer. -/
theorem mem_subdifferential_coe_iff_isMinOn_sub (f : E → ℝ) :
    y ∈ subdifferential B (fun z => (f z : EReal)) x ↔
      IsMinOn (fun z => f z - B z y) Set.univ x := by
  rw [mem_subdifferential_coe_iff, isMinOn_iff]
  simp only [map_sub, LinearMap.sub_apply, Set.mem_univ, forall_const]
  constructor <;> intro h z <;> have := h z <;> linarith

/-- Adding a real constant does not change the subdifferential. -/
@[simp]
theorem subdifferential_add_const (f : E → EReal) (c : ℝ) (x : E) :
    subdifferential B (fun z => f z + (c : EReal)) x = subdifferential B f x := by
  ext y
  simp only [mem_subdifferential_iff, add_right_comm _ (c : EReal),
    (EReal.addLECancellable_coe c).add_le_add_iff_right, ne_eq, EReal.add_eq_bot_iff,
    EReal.coe_ne_bot, or_false, EReal.add_coe_eq_top_iff]

open scoped Pointwise in
/-- For `c > 0` the subgradients of `c * g` at `x`, for any pairing, are the `c`-multiples of the
subgradients of `g` at `x`. -/
theorem subdifferential_coe_const_mul {c : ℝ} (hc : 0 < c) (g : E → ℝ) (x : E) :
    subdifferential B (fun z => ((c * g z : ℝ) : EReal)) x =
      c • subdifferential B (fun z => (g z : EReal)) x := by
  ext y
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hc.ne', mem_subdifferential_coe_iff,
    mem_subdifferential_coe_iff]
  refine forall_congr' fun z => ?_
  have h : c * (g x + B (z - x) (c⁻¹ • y)) = c * g x + B (z - x) y := by
    rw [map_smul, smul_eq_mul, mul_add, mul_inv_cancel_left₀ hc.ne']
  rw [← h, mul_le_mul_iff_right₀ hc]

/-- For a real function `u` extended by `⊤` off `Ω`, a subgradient at a point `x ∈ Ω` is a `y`
satisfying the subgradient inequality `u x + B (x' - x) y ≤ u x'` at every `x' ∈ Ω`. -/
-- Not `@[simp]`: `mem_subdifferential_iff` already rewrites the left-hand side.
theorem mem_subdifferential_ite_iff {Ω : Set E} [DecidablePred (· ∈ Ω)] {u : E → ℝ}
    (hx : x ∈ Ω) :
    y ∈ subdifferential B (fun x => if x ∈ Ω then (u x : EReal) else ⊤) x ↔
      ∀ x' ∈ Ω, u x + B (x' - x) y ≤ u x' := by
  simp only [mem_subdifferential_iff, hx, ite_true, ne_eq, EReal.coe_ne_bot,
    EReal.coe_ne_top, not_false_eq_true, true_and]
  refine ⟨fun h x' hx' => by
    simpa only [hx', ite_true, ← EReal.coe_add, EReal.coe_le_coe_iff] using h x',
    fun h x' => ?_⟩
  by_cases hx' : x' ∈ Ω
  · simpa only [hx', ite_true, ← EReal.coe_add, EReal.coe_le_coe_iff] using h x' hx'
  · simp [hx']

/-- If `f` never takes the value `⊥` and is finite at `x`, then `y` is a subgradient at `x` exactly
when the subgradient inequality holds between real representatives at every point of the
effective domain. -/
theorem mem_subdifferential_iff_forall_toReal_add_le (hbot : ∀ x', f x' ≠ ⊥) (hx : f x ≠ ⊤) :
    y ∈ subdifferential B f x ↔
      ∀ x', f x' ≠ ⊤ → (f x).toReal + B (x' - x) y ≤ (f x').toReal := by
  have key : ∀ x', f x' ≠ ⊤ →
      (f x + B (x' - x) y ≤ f x' ↔ (f x).toReal + B (x' - x) y ≤ (f x').toReal) := fun x' hx' => by
    conv_lhs => rw [← EReal.coe_toReal hx (hbot x), ← EReal.coe_toReal hx' (hbot x')]
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  rw [mem_subdifferential_iff]
  refine ⟨fun h x' hx' => (key x' hx').1 (h.2.2 x'), fun h => ⟨hbot x, hx, fun x' => ?_⟩⟩
  rcases eq_or_ne (f x') ⊤ with hx' | hx'
  · rw [hx']
    exact le_top
  exact (key x' hx').2 (h x' hx')

/-- The subgradient inequality between real representatives: if `y ∈ ∂f(x)` and `f x'` is finite,
then `(f x).toReal + B (x' - x) y ≤ (f x').toReal`. -/
theorem toReal_add_le_toReal_of_mem_subdifferential (h : y ∈ subdifferential B f x) {x' : E}
    (hx' : f x' ≠ ⊤) : (f x).toReal + B (x' - x) y ≤ (f x').toReal :=
  (mem_subdifferential_iff_forall_toReal_add_le B (apply_ne_bot_of_mem_subdifferential B h)
    (ne_top_of_mem_subdifferential B h)).1 h x' hx'

/-- **Subgradients are monotone.** If `y₁ ∈ ∂f(x₁)` and `y₂ ∈ ∂f(x₂)`, then
`B (x₂ - x₁) y₁ ≤ B (x₂ - x₁) y₂`; for the inner product this is the monotonicity
`⟪x₂ - x₁, y₂ - y₁⟫ ≥ 0` of the subdifferential. -/
theorem apply_le_apply_of_mem_subdifferential {x₁ x₂ : E} {y₁ y₂ : F}
    (h₁ : y₁ ∈ subdifferential B f x₁) (h₂ : y₂ ∈ subdifferential B f x₂) :
    B (x₂ - x₁) y₁ ≤ B (x₂ - x₁) y₂ := by
  have hbot := apply_ne_bot_of_mem_subdifferential B h₁
  have e₁ := (mem_subdifferential_iff_forall_toReal_add_le B hbot
    (ne_top_of_mem_subdifferential B h₁)).1 h₁ x₂ (ne_top_of_mem_subdifferential B h₂)
  have e₂ := (mem_subdifferential_iff_forall_toReal_add_le B hbot
    (ne_top_of_mem_subdifferential B h₂)).1 h₂ x₁ (ne_top_of_mem_subdifferential B h₁)
  rw [← neg_sub x₂ x₁, map_neg, LinearMap.neg_apply] at e₂
  linarith

/-- The graph `{(x, y) | y ∈ ∂f(x)}` of the subdifferential of any extended-real function is a
monotone set for the pairing `B`. -/
theorem isMonotoneSet_subdifferential {F : Type*} [AddCommGroup F] [Module ℝ F]
    (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (f : E → EReal) :
    IsMonotoneSet B {p : E × F | p.2 ∈ subdifferential B f p.1} :=
  isMonotoneSet_iff.2 fun p hp q hq ↦ by
    rw [map_sub (B (p.1 - q.1)), sub_nonneg]
    exact apply_le_apply_of_mem_subdifferential B hq hp

/-- **Strict convexity separates subdifferentials.** If `f` is strictly convex on `s`, two points
of `s` at which `f` has a common subgradient coincide: the subdifferentials of `f` at distinct
points of `s` are disjoint. -/
theorem _root_.StrictConvexOn.eq_of_mem_subdifferential {s : Set E} {f : E → ℝ}
    (hf : StrictConvexOn ℝ s f) {x₁ x₂ : E} (hx₁ : x₁ ∈ s) (hx₂ : x₂ ∈ s)
    (h₁ : y ∈ subdifferential B (fun x => (f x : EReal)) x₁)
    (h₂ : y ∈ subdifferential B (fun x => (f x : EReal)) x₂) : x₁ = x₂ := by
  by_contra hne
  have h₁₂ := hf.add_lt_of_forall_add_le (ℓ := B.flip y) hx₁
    (fun z _ => (mem_subdifferential_coe_iff B f).1 h₁ z) hx₂ (Ne.symm hne)
  have h₂₁ := (mem_subdifferential_coe_iff B f).1 h₂ x₁
  simp only [map_sub, LinearMap.flip_apply, LinearMap.sub_apply] at h₁₂ h₂₁
  linarith

/-! ### Subgradient images -/

/-- The *subgradient image* `∂f(s) = ⋃ x ∈ s, ∂f(x)` of a set `s` with respect to the pairing
`B`: the set of all subgradients of `f` at points of `s`. -/
def subgradientImage (f : E → EReal) (s : Set E) : Set F :=
  ⋃ x ∈ s, subdifferential B f x

/-- A point of the subgradient image is a subgradient at some point of the set. -/
@[simp]
theorem mem_subgradientImage_iff {s : Set E} :
    y ∈ subgradientImage B f s ↔ ∃ x ∈ s, y ∈ subdifferential B f x := by
  simp only [subgradientImage, Set.mem_iUnion, exists_prop]

/-- The subgradient image is monotone in the set. -/
@[gcongr]
theorem subgradientImage_mono {s t : Set E} (h : s ⊆ t) :
    subgradientImage B f s ⊆ subgradientImage B f t :=
  Set.biUnion_subset_biUnion_left h

/-- The subgradient image of the empty set is empty. -/
@[simp]
theorem subgradientImage_empty : subgradientImage B f ∅ = ∅ :=
  Set.biUnion_empty _

/-- The subgradient image of a singleton is the subdifferential at that point. -/
@[simp]
theorem subgradientImage_singleton (x : E) : subgradientImage B f {x} = subdifferential B f x :=
  Set.biUnion_singleton _ _

/-- The subgradient image of a union is the union of the subgradient images. -/
@[simp]
theorem subgradientImage_union (s t : Set E) :
    subgradientImage B f (s ∪ t) = subgradientImage B f s ∪ subgradientImage B f t :=
  Set.biUnion_union s t _

/-- The subgradient image of an indexed union is the union of the subgradient images. -/
@[simp]
theorem subgradientImage_iUnion {ι : Sort*} (s : ι → Set E) :
    subgradientImage B f (⋃ i, s i) = ⋃ i, subgradientImage B f (s i) :=
  Set.biUnion_iUnion s _

/-! ### Subgradients and the conjugate -/

/-- When `f x = r` is real, `y` is a subgradient at `x` exactly when `x` maximises
`x' ↦ B x' y - f x'`, whose value at `x` is `B x y - r`. -/
theorem mem_subdifferential_iff_forall_sub_le (hr : f x = r) :
    y ∈ subdifferential B f x ↔
      ∀ x', (B x' y : EReal) - f x' ≤ ((B x y - r : ℝ) : EReal) := by
  rw [mem_subdifferential_iff, hr]
  simp only [ne_eq, EReal.coe_ne_bot, EReal.coe_ne_top, not_false_eq_true, true_and]
  refine forall_congr' fun x' => ?_
  rw [EReal.coe_sub_le_comm, ← EReal.coe_add, ← EReal.coe_sub, map_sub, LinearMap.sub_apply]
  have h : r + (B x' y - B x y) = B x' y - (B x y - r) := by ring
  rw [h]

/-- At a subgradient, the conjugate is given by the Fenchel–Young equality
`f⋆ y = B x y - f x`. -/
theorem fenchelConjugate_eq_of_mem_subdifferential (h : y ∈ subdifferential B f x) :
    fenchelConjugate B f y = (B x y : EReal) - f x := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ, f x = r :=
    ⟨(f x).toReal, (EReal.coe_toReal (ne_top_of_mem_subdifferential B h)
      (ne_bot_of_mem_subdifferential B h)).symm⟩
  refine le_antisymm (fenchelConjugate_le B fun x' => ?_) (sub_le_fenchelConjugate B f x y)
  rw [hr, ← EReal.coe_sub]
  exact (mem_subdifferential_iff_forall_sub_le B hr).1 h x'

/-- A minimizer of a linearly tilted real function computes its extended-real conjugate. -/
theorem _root_.IsMinOn.fenchelConjugate_coe_eq {h : E → ℝ} {A : E →ₗ[ℝ] F →ₗ[ℝ] ℝ}
    (hx : IsMinOn (fun z ↦ h z - A z y) Set.univ x) :
    fenchelConjugate A (fun z ↦ (h z : EReal)) y = ((A x y - h x : ℝ) : EReal) := by
  rw [EReal.coe_sub]
  exact fenchelConjugate_eq_of_mem_subdifferential A
    ((mem_subdifferential_coe_iff_isMinOn_sub A h).2 hx)

/-- **The Fenchel–Young equality characterisation of subgradients**: `y ∈ ∂f(x)` exactly when
`f x + f⋆ y = B x y`. The equality forces both `f x` and `f⋆ y` to be finite. -/
theorem mem_subdifferential_iff_add_fenchelConjugate_eq :
    y ∈ subdifferential B f x ↔ f x + fenchelConjugate B f y = (B x y : EReal) := by
  constructor
  · intro h
    obtain ⟨r, hr⟩ : ∃ r : ℝ, f x = r :=
      ⟨(f x).toReal, (EReal.coe_toReal (ne_top_of_mem_subdifferential B h)
        (ne_bot_of_mem_subdifferential B h)).symm⟩
    rw [fenchelConjugate_eq_of_mem_subdifferential B h, hr, ← EReal.coe_sub, ← EReal.coe_add,
      add_sub_cancel]
  · intro h
    have hbot : f x ≠ ⊥ := fun hx => by
      rw [hx, EReal.bot_add] at h
      exact EReal.coe_ne_bot _ h.symm
    have htop : f x ≠ ⊤ := fun hx => by
      rw [hx] at h
      rcases eq_or_ne (fenchelConjugate B f y) ⊥ with hy | hy
      · rw [hy, EReal.add_bot] at h
        exact EReal.coe_ne_bot _ h.symm
      · rw [EReal.top_add_of_ne_bot hy] at h
        exact EReal.coe_ne_top _ h.symm
    obtain ⟨r, hr⟩ : ∃ r : ℝ, f x = r := ⟨(f x).toReal, (EReal.coe_toReal htop hbot).symm⟩
    have hF : fenchelConjugate B f y = ((B x y - r : ℝ) : EReal) := by
      rw [hr] at h
      rw [EReal.coe_sub, ← h, EReal.add_sub_cancel_left]
    exact (mem_subdifferential_iff_forall_sub_le B hr).2 fun x' =>
      hF ▸ sub_le_fenchelConjugate B f x' y

/-- On the subdifferential graph, `f⋆ y` is finite. -/
theorem fenchelConjugate_ne_top_of_mem_subdifferential (h : y ∈ subdifferential B f x) :
    fenchelConjugate B f y ≠ ⊤ := by
  rw [fenchelConjugate_eq_of_mem_subdifferential B h,
    ← EReal.coe_toReal (ne_top_of_mem_subdifferential B h) (ne_bot_of_mem_subdifferential B h),
    ← EReal.coe_sub]
  exact EReal.coe_ne_top _

/-- On the subdifferential graph, the Fenchel–Young equality holds between the real
representatives of `f x` and `f⋆ y`: `(f x).toReal + (f⋆ y).toReal = B x y`. -/
theorem toReal_add_toReal_fenchelConjugate_eq_of_mem_subdifferential
    (h : y ∈ subdifferential B f x) :
    (f x).toReal + (fenchelConjugate B f y).toReal = B x y := by
  have hF := fenchelConjugate_eq_of_mem_subdifferential B h
  rw [← EReal.coe_toReal (ne_top_of_mem_subdifferential B h) (ne_bot_of_mem_subdifferential B h),
    ← EReal.coe_sub] at hF
  rw [hF, EReal.toReal_coe]
  ring

/-! ### Convexity and closedness -/

/-- Where `f x = r` is real, the subdifferential is the intersection over `x'` of the affine
constraints `r + B (x' - x) y ≤ f x'`. -/
theorem subdifferential_eq_iInter (hr : f x = r) :
    subdifferential B f x = ⋂ x', {y | ((r + B (x' - x) y : ℝ) : EReal) ≤ f x'} := by
  ext y
  simp only [mem_subdifferential_iff, hr, ne_eq, EReal.coe_ne_bot, EReal.coe_ne_top,
    not_false_eq_true, true_and, Set.mem_iInter, Set.mem_ofPred_eq, EReal.coe_add]

/-- **Subgradients of a positively homogeneous function.** If `f (t • x) = t * f x` for all `t > 0`,
then `y` is a subgradient of `f` at `x` exactly when the linear functional `B · y` is at most `f`
everywhere and equals `f` at `x`. Homogeneity is needed only at the point `x`. -/
theorem mem_subdifferential_iff_of_forall_smul
    (hf : ∀ t : ℝ, 0 < t → f (t • x) = t * f x) :
    y ∈ subdifferential B f x ↔ (∀ z, (B z y : EReal) ≤ f z) ∧ f x = B x y := by
  constructor
  · intro h
    obtain ⟨r, hr⟩ : ∃ r : ℝ, f x = r :=
      ⟨(f x).toReal, (EReal.coe_toReal (ne_top_of_mem_subdifferential B h)
        (ne_bot_of_mem_subdifferential B h)).symm⟩
    -- The subgradient inequality at `t • x` reads `r + (t - 1) * B x y ≤ t * r`.
    have key (t : ℝ) (ht : 0 < t) : r + (t - 1) * B x y ≤ t * r := by
      have h' := add_le_of_mem_subdifferential B h (t • x)
      rw [hf t ht, hr] at h'
      have h'' : r + B (t • x - x) y ≤ t * r := by exact_mod_cast h'
      simpa only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        sub_one_mul] using h''
    have hxy : r = B x y := by linarith [key 2 two_pos, key (1 / 2) one_half_pos]
    refine ⟨fun z ↦ ?_, by rw [hr, hxy]⟩
    have hz := add_le_of_mem_subdifferential B h z
    rwa [hr, hxy, ← EReal.coe_add, map_sub, LinearMap.sub_apply, add_sub_cancel] at hz
  · rintro ⟨hle, hx⟩
    refine ⟨hx ▸ EReal.coe_ne_bot _, hx ▸ EReal.coe_ne_top _, fun z ↦ ?_⟩
    rw [hx, ← EReal.coe_add, map_sub, LinearMap.sub_apply, add_sub_cancel]
    exact hle z

/-- The subdifferential is a convex set: it is an intersection of half-spaces, or empty. -/
theorem convex_subdifferential (f : E → EReal) (x : E) : Convex ℝ (subdifferential B f x) := by
  rcases eq_or_ne (f x) ⊥ with hbot | hbot
  · rw [subdifferential_eq_empty_of_eq_bot B hbot]
    exact convex_empty
  rcases eq_or_ne (f x) ⊤ with htop | htop
  · rw [subdifferential_eq_empty_of_eq_top B htop]
    exact convex_empty
  obtain ⟨r, hr⟩ : ∃ r : ℝ, f x = r := ⟨(f x).toReal, (EReal.coe_toReal htop hbot).symm⟩
  rw [subdifferential_eq_iInter B hr]
  refine convex_iInter fun x' => ?_
  generalize f x' = z
  induction z with
  | bot =>
    simp only [le_bot_iff, EReal.coe_ne_bot, Set.ofPred_false]
    exact convex_empty
  | coe s =>
    simp only [EReal.coe_le_coe_iff, ← le_sub_iff_add_le']
    exact convex_halfSpace_le (B (x' - x)).isLinear (s - r)
  | top =>
    simp only [le_top, Set.ofPred_true]
    exact convex_univ

/-- For an `f` with convex real epigraph, the set of points at which `y` is a subgradient is convex:
it is the set of minimisers `x` of the convex function `x ↦ f x - B x y` at which `f x` is
finite. -/
theorem convex_setOf_mem_subdifferential (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (y : F) :
    Convex ℝ {x | y ∈ subdifferential B f x} := by
  intro x₁ h₁ x₂ h₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq] at h₁ h₂ ⊢
  have hbot := apply_ne_bot_of_mem_subdifferential B h₁
  have ht₁ := ne_top_of_mem_subdifferential B h₁
  have ht₂ := ne_top_of_mem_subdifferential B h₂
  -- By convexity, `f` lies below the chord at the convex combination.
  have hz : f (a • x₁ + b • x₂) ≤ ((a * (f x₁).toReal + b * (f x₂).toReal : ℝ) : EReal) := by
    simpa using hf (x := (x₁, (f x₁).toReal)) (y := (x₂, (f x₂).toReal))
      (by simp [EReal.coe_toReal ht₁ (hbot x₁)]) (by simp [EReal.coe_toReal ht₂ (hbot x₂)])
      ha hb hab
  have hzt : f (a • x₁ + b • x₂) ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hz
  have hzr := EReal.toReal_le_toReal hz (hbot _) (EReal.coe_ne_top _)
  rw [EReal.toReal_coe] at hzr
  -- The subgradient inequality at the combination is the combination of those at `x₁`, `x₂`.
  refine (mem_subdifferential_iff_forall_toReal_add_le B hbot hzt).2 fun x' hx' => ?_
  have e₁ := (mem_subdifferential_iff_forall_toReal_add_le B hbot ht₁).1 h₁ x' hx'
  have e₂ := (mem_subdifferential_iff_forall_toReal_add_le B hbot ht₂).1 h₂ x' hx'
  have hlin : B (x' - (a • x₁ + b • x₂)) y = a * B (x' - x₁) y + b * B (x' - x₂) y := by
    have : x' - (a • x₁ + b • x₂) = a • (x' - x₁) + b • (x' - x₂) := by
      conv_lhs => rw [← one_smul ℝ x', ← hab, add_smul]
      simp only [smul_sub]
      abel
    simp [this]
  have hsplit : (f x').toReal = a * (f x').toReal + b * (f x').toReal := by
    rw [← add_mul, hab, one_mul]
  rw [hlin]
  nlinarith [mul_le_mul_of_nonneg_left e₁ ha, mul_le_mul_of_nonneg_left e₂ hb]

/-- The subdifferential is closed for every topology on `F` in which each functional `B x` is
continuous: it is an intersection of closed half-spaces, or empty. -/
theorem isClosed_subdifferential [TopologicalSpace F] (hB : ∀ x, Continuous (B x))
    (f : E → EReal) (x : E) : IsClosed (subdifferential B f x) := by
  rcases eq_or_ne (f x) ⊥ with hbot | hbot
  · rw [subdifferential_eq_empty_of_eq_bot B hbot]
    exact isClosed_empty
  rcases eq_or_ne (f x) ⊤ with htop | htop
  · rw [subdifferential_eq_empty_of_eq_top B htop]
    exact isClosed_empty
  obtain ⟨r, hr⟩ : ∃ r : ℝ, f x = r := ⟨(f x).toReal, (EReal.coe_toReal htop hbot).symm⟩
  rw [subdifferential_eq_iInter B hr]
  exact isClosed_iInter fun x' =>
    isClosed_le (continuous_coe_real_ereal.comp (continuous_const.add (hB _))) continuous_const

end

section

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) {f : E → EReal} {x : E} {y : F}

/-- **Outer normals of the effective domain are recession directions of the subdifferential.** If
`y` is a subgradient of `f` at `x` and `B (x' - x) v ≤ 0` for every `x'` in the effective domain,
then `y + v` is a subgradient of `f` at `x`. -/
theorem add_mem_subdifferential_of_forall_apply_sub_nonpos {v : F}
    (hy : y ∈ subdifferential B f x) (hv : ∀ x', f x' ≠ ⊤ → B (x' - x) v ≤ 0) :
    y + v ∈ subdifferential B f x := by
  refine ⟨hy.1, hy.2.1, fun x' => ?_⟩
  rcases eq_or_ne (f x') ⊤ with hx' | hx'
  · exact hx' ▸ le_top
  · refine le_trans (add_le_add_right (EReal.coe_le_coe_iff.2 ?_) _) (hy.2.2 x')
    rw [map_add]
    exact add_le_of_nonpos_right (hv x' hx')

/-! ### Adding an affine function -/

/-- Adding the affine function `z ↦ B z q + c` to `f` translates its subdifferential by `q`. -/
-- Not `@[simp]`: `mem_subdifferential_iff` already rewrites the left-hand side.
theorem mem_subdifferential_add_affine_iff (q : F) (c : ℝ) :
    y ∈ subdifferential B (fun z => f z + ((B z q + c : ℝ) : EReal)) x ↔
      y - q ∈ subdifferential B f x := by
  rcases eq_or_ne (f x) ⊥ with hbot | hbot
  · simp [hbot]
  rcases eq_or_ne (f x) ⊤ with htop | htop
  · simp [htop]
  obtain ⟨r, hr⟩ : ∃ r : ℝ, f x = r := ⟨(f x).toReal, (EReal.coe_toReal htop hbot).symm⟩
  simp only [mem_subdifferential_iff, hr, ← EReal.coe_add, ne_eq, EReal.coe_ne_bot,
    EReal.coe_ne_top, not_false_eq_true, true_and]
  refine forall_congr' fun x' => ?_
  generalize f x' = z
  induction z with
  | bot => simp only [EReal.bot_add, le_bot_iff, EReal.coe_ne_bot]
  | top => simp only [EReal.top_add_coe, le_top]
  | coe s =>
    rw [← EReal.coe_add, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
    simp only [map_sub, LinearMap.sub_apply]
    constructor <;> intro h <;> linarith

/-- Adding the affine function `z ↦ B z q + c` to `f` translates its subgradient images by `q`;
the right-hand side is written as a preimage under `y ↦ y - q`. -/
theorem subgradientImage_add_affine (q : F) (c : ℝ) (s : Set E) :
    subgradientImage B (fun z => f z + ((B z q + c : ℝ) : EReal)) s =
      (· - q) ⁻¹' subgradientImage B f s := by
  ext y
  simp only [mem_subgradientImage_iff, Set.mem_preimage, mem_subdifferential_add_affine_iff]

/-- Adding the affine function `z ↦ B z q + c` to `f` preserves convexity of the real epigraph,
in both directions. -/
theorem convex_epigraph_add_affine_iff (q : F) (c : ℝ) :
    Convex ℝ {p : E × ℝ | f p.1 + ((B p.1 q + c : ℝ) : EReal) ≤ p.2} ↔
      Convex ℝ {p : E × ℝ | f p.1 ≤ p.2} := by
  -- The forward implication, for every function and affine function.
  have key (g : E → EReal) (q : F) (c : ℝ) (hg : Convex ℝ {p : E × ℝ | g p.1 ≤ p.2}) :
      Convex ℝ {p : E × ℝ | g p.1 + ((B p.1 q + c : ℝ) : EReal) ≤ p.2} := by
    let L : E × ℝ →ₗ[ℝ] E × ℝ :=
      (LinearMap.fst ℝ E ℝ).prod (LinearMap.snd ℝ E ℝ - B.flip q ∘ₗ LinearMap.fst ℝ E ℝ)
    convert (hg.translate_preimage_right ((0 : E), -c)).linear_preimage L using 1
    ext ⟨z, t⟩
    simp only [Set.mem_ofPred_eq, Set.preimage_ofPred_eq, Prod.fst_add, zero_add, Prod.snd_add,
      LinearMap.prod_apply, LinearMap.coe_fst, Function.prod_apply, LinearMap.sub_apply,
      LinearMap.snd_apply, LinearMap.coe_comp, Function.comp_apply, LinearMap.flip_apply, L]
    rw [← EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _)),
      ← EReal.coe_sub]
    congr! 2
    ring
  refine ⟨fun h => ?_, key f q c⟩
  convert key (fun z => f z + ((B z q + c : ℝ) : EReal)) (-q) (-c) h using 4 with p
  induction f p.1 with
  | bot => simp
  | top => simp
  | coe r =>
    simp only [← EReal.coe_add, map_neg, EReal.coe_eq_coe_iff]
    ring

/-! ### Conjugate-subgradient reciprocity -/

/-- **Conjugate-subgradient reciprocity.** If `y` is a subgradient of `f` at `x`, then `x` is a
subgradient of the conjugate `f⋆` at `y`, for the transposed pairing. -/
theorem mem_subdifferential_fenchelConjugate_of_mem_subdifferential
    (h : y ∈ subdifferential B f x) :
    x ∈ subdifferential B.flip (fenchelConjugate B f) y := by
  have htop := ne_top_of_mem_subdifferential B h
  have hy : fenchelConjugate B f y ≠ ⊥ := fenchelConjugate_ne_bot B htop y
  have hy' := fenchelConjugate_ne_top_of_mem_subdifferential B h
  rw [mem_subdifferential_iff_add_fenchelConjugate_eq, LinearMap.flip_apply]
  -- Fenchel–Young for `f⋆` gives `≥`; the biconjugate inequality `f⋆⋆ ≤ f` gives `≤`.
  refine le_antisymm ?_ (le_add_fenchelConjugate B.flip hy
    (fenchelConjugate_ne_bot B.flip hy' x))
  calc fenchelConjugate B f y + fenchelConjugate B.flip (fenchelConjugate B f) x
      ≤ fenchelConjugate B f y + f x :=
        add_le_add le_rfl (fenchelConjugate_flip_fenchelConjugate_le B f x)
    _ = (B x y : EReal) := by
        rw [add_comm, ← mem_subdifferential_iff_add_fenchelConjugate_eq]
        exact h

/-- Wherever `f` has a subgradient, `f` agrees with its biconjugate. -/
theorem fenchelConjugate_flip_fenchelConjugate_eq_of_mem_subdifferential
    (h : y ∈ subdifferential B f x) :
    fenchelConjugate B.flip (fenchelConjugate B f) x = f x := by
  have hx := mem_subdifferential_fenchelConjugate_of_mem_subdifferential B h
  have h₁ := (mem_subdifferential_iff_add_fenchelConjugate_eq B).1 h
  have h₂ := (mem_subdifferential_iff_add_fenchelConjugate_eq B.flip).1 hx
  rw [LinearMap.flip_apply, ← h₁, add_comm (f x)] at h₂
  obtain ⟨t, ht⟩ : ∃ t : ℝ, fenchelConjugate B f y = t :=
    ⟨(fenchelConjugate B f y).toReal, (EReal.coe_toReal (ne_top_of_mem_subdifferential B.flip hx)
      (ne_bot_of_mem_subdifferential B.flip hx)).symm⟩
  rw [ht] at h₂
  calc fenchelConjugate B.flip (fenchelConjugate B f) x
      = (t : EReal) + fenchelConjugate B.flip (fenchelConjugate B f) x - t :=
        EReal.add_sub_cancel_left.symm
    _ = (t : EReal) + f x - t := by rw [h₂]
    _ = f x := EReal.add_sub_cancel_left

/-- **Conjugate-subgradient reciprocity**, both ways: at a point where `f` agrees with its
biconjugate, `x` is a subgradient of `f⋆` at `y` exactly when `y` is a subgradient of `f` at
`x`. -/
theorem mem_subdifferential_fenchelConjugate_iff
    (hx : fenchelConjugate B.flip (fenchelConjugate B f) x = f x) :
    x ∈ subdifferential B.flip (fenchelConjugate B f) y ↔ y ∈ subdifferential B f x := by
  rw [mem_subdifferential_iff_add_fenchelConjugate_eq,
    mem_subdifferential_iff_add_fenchelConjugate_eq, hx, LinearMap.flip_apply, add_comm]

end

section

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]
  (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) {f : E → EReal} {x : E} {y : F}

/-- **Subgradients survive raising the conjugate away from them.** Let `g ≥ f⋆` agree with `f⋆`
at `y`. If `y ∈ ∂f(x)`, then `y` is also a subgradient at `x` of the conjugate `g⋆` (for the
transposed pairing), which lies below `f` and agrees with `f` at `x`. Taking `g = f⋆` on a set
`K ∋ y` and `g = ⊤` off it gives a function below `f` that keeps the slope `y`; on a Hilbert space
with `K` closed and convex, all its slopes lie in `K`
(`TauCeti.subdifferential_fenchelConjugate_subset_of_eq_top`). -/
theorem mem_subdifferential_fenchelConjugate_flip_of_le {g : F → EReal}
    (hg : fenchelConjugate B f ≤ g) (hgy : g y ≤ fenchelConjugate B f y)
    (h : y ∈ subdifferential B f x) :
    y ∈ subdifferential B (fenchelConjugate B.flip g) x := by
  -- Reciprocity needs `F` to be a group; every real module is one.
  let : AddCommGroup F := Module.addCommMonoidToAddCommGroup ℝ
  -- Reciprocity gives `x ∈ ∂f⋆(y)`; raising `f⋆` to `g` away from `y` keeps this subgradient.
  have h' := mem_subdifferential_fenchelConjugate_of_mem_subdifferential B h
  have hx : x ∈ subdifferential B.flip g y :=
    subdifferential_subset_subdifferential_of_le B.flip hg hgy h'
  simpa using mem_subdifferential_fenchelConjugate_of_mem_subdifferential B.flip hx

end

section InnerProduct

open Set
open scoped InnerProductSpace

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] {H : E → ℝ}

/-- At any point of finite conjugate value, equality in real Fenchel–Young is equivalent to
membership in the convex subdifferential of the original function. -/
theorem add_legendreTransformToReal_eq_inner_iff_mem_subdifferential {p q : E}
    (hq : fenchelConjugate (innerₗ E) (fun p ↦ (H p : EReal)) q ≠ ⊤) :
    H p + legendreTransformToReal H q = ⟪p, q⟫_ℝ ↔
      q ∈ subdifferential (innerₗ E) (fun x ↦ (H x : EReal)) p := by
  rw [mem_subdifferential_iff_add_fenchelConjugate_eq, ← coe_legendreTransformToReal hq,
    ← EReal.coe_add, innerₗ_apply_apply, EReal.coe_eq_coe_iff]

/-- A maximizer of the tilted objective computes the real Legendre transform. -/
theorem _root_.IsMaxOn.legendreTransformToReal_eq {p q : E}
    (hp : IsMaxOn (fun x ↦ ⟪x, q⟫_ℝ - H x) univ p) :
    legendreTransformToReal H q = ⟪p, q⟫_ℝ - H p := by
  have hp' : IsMinOn (fun x ↦ H x - innerₗ E x q) univ p := by
    simpa only [innerₗ_apply_apply, neg_sub] using hp.neg
  rw [legendreTransformToReal_apply, hp'.fenchelConjugate_coe_eq, innerₗ_apply_apply,
    EReal.toReal_coe]

end InnerProduct

section SubdifferentialNhds

open Filter
open scoped Topology

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [AddCommMonoid F]
  [Module ℝ F] {B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ} {f : E → EReal} {x : E}

variable (B) in
/-- The filter of pairs `(x', y')`, with `y'` a subgradient of `f : E → EReal` at `x'` for the
pairing `B`, as `x'` tends to `x`: the restriction of `comap Prod.fst (𝓝 x) = 𝓝 x ×ˢ ⊤` to the
graph of the subdifferential. Asymptotic statements about the subdifferential near `x`, such as its
first-order expansion
`(fun p ↦ p.2 - y - A (p.1 - x)) =o[subdifferentialNhds B f x] fun p ↦ p.1 - x`,
are `Asymptotics` statements along this filter. -/
def subdifferentialNhds (f : E → EReal) (x : E) : Filter (E × F) :=
  comap Prod.fst (𝓝 x) ⊓ 𝓟 {p | p.2 ∈ subdifferential B f p.1}

theorem subdifferentialNhds_def :
    subdifferentialNhds B f x = comap Prod.fst (𝓝 x) ⊓ 𝓟 {p | p.2 ∈ subdifferential B f p.1} :=
  (rfl)

theorem eventually_subdifferentialNhds {P : E × F → Prop} :
    (∀ᶠ p in subdifferentialNhds B f x, P p) ↔
      ∀ᶠ x' in 𝓝 x, ∀ y' ∈ subdifferential B f x', P (x', y') := by
  simp only [subdifferentialNhds, eventually_inf_principal, eventually_comap,
    Set.mem_ofPred_eq]
  refine eventually_congr (Eventually.of_forall fun x' => ⟨fun h y' hy' => h _ rfl hy',
    fun h p hp hp' => ?_⟩)
  subst hp
  exact h _ hp'

theorem mem_subdifferentialNhds_iff {s : Set (E × F)} :
    s ∈ subdifferentialNhds B f x ↔ ∀ᶠ x' in 𝓝 x, ∀ y' ∈ subdifferential B f x', (x', y') ∈ s :=
  eventually_subdifferentialNhds

theorem eventually_mem_subdifferentialNhds :
    ∀ᶠ p in subdifferentialNhds B f x, p.2 ∈ subdifferential B f p.1 :=
  mem_inf_of_right (mem_principal_self _)

/-- A map `h` tends to `subdifferentialNhds B f x` along `l` exactly when its first coordinate
tends to `x` and its second coordinate is eventually a subgradient of `f` at the first. -/
theorem tendsto_subdifferentialNhds_iff {α : Type*} {l : Filter α} {h : α → E × F} :
    Tendsto h l (subdifferentialNhds B f x) ↔
      Tendsto (fun a => (h a).1) l (𝓝 x) ∧ ∀ᶠ a in l, (h a).2 ∈ subdifferential B f (h a).1 := by
  rw [subdifferentialNhds_def, tendsto_inf, tendsto_comap_iff, tendsto_principal]
  rfl

theorem tendsto_fst_subdifferentialNhds : Tendsto Prod.fst (subdifferentialNhds B f x) (𝓝 x) :=
  (tendsto_subdifferentialNhds_iff.1 tendsto_id).1

/-- If `u` tends to `x` along `l` and `g a` is eventually a subgradient of `f` at `u a`, then
`a ↦ (u a, g a)` tends to `subdifferentialNhds B f x`. -/
theorem tendsto_subdifferentialNhds {α : Type*} {l : Filter α} {u : α → E} {g : α → F}
    (hu : Tendsto u l (𝓝 x)) (hg : ∀ᶠ a in l, g a ∈ subdifferential B f (u a)) :
    Tendsto (fun a => (u a, g a)) l (subdifferentialNhds B f x) :=
  tendsto_subdifferentialNhds_iff.2 ⟨hu, hg⟩

end SubdifferentialNhds

section SubdifferentialNhdsNormed

open Filter
open scoped Topology

variable {E F G : Type*} [SeminormedAddCommGroup E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]
  [SeminormedAddCommGroup G] {B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ} {f : E → EReal} {x : E}

/-- A function `g` of the pairs `(x', y')` is `o(‖x' - x‖)` along `subdifferentialNhds B f x`
exactly when, for every `ε > 0`, every subgradient `y'` of `f` at every point `x'` close enough to
`x` satisfies `‖g (x', y')‖ ≤ ε * ‖x' - x‖`. -/
theorem isLittleO_subdifferentialNhds_iff {g : E × F → G} :
    g =o[subdifferentialNhds B f x] (fun p => p.1 - x) ↔
      ∀ ε > 0, ∀ᶠ x' in 𝓝 x, ∀ y' ∈ subdifferential B f x', ‖g (x', y')‖ ≤ ε * ‖x' - x‖ := by
  simp only [Asymptotics.isLittleO_iff, eventually_subdifferentialNhds]

end SubdifferentialNhdsNormed

end TauCeti

end

end
