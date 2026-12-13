/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Group.Nat.Defs
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Combinatorics.Quiver.Path.Vertices
public import Mathlib.Combinatorics.Quiver.Path.Weight

/-!
# Path weights

Supplementary lemmas for Mathlib's multiplicative (`Quiver.Path.weight`) and additive
(`Quiver.Path.addWeight`) path weights on a quiver:

* single-arrow paths (`Quiver.Path.weight_toPath`, `Quiver.Path.addWeight_toPath`),
* constant weights (`Quiver.Path.weight_const`, `Quiver.Path.addWeight_const`),
* extensionality in the arrow weight (`Quiver.Path.weight_congr`, `Quiver.Path.addWeight_congr`),
* pointwise products and sums of arrow weights in a commutative monoid
  (`Quiver.Path.weight_mul`, `Quiver.Path.addWeight_add`),
* monoid homomorphisms commuting with path weights (`Quiver.Path.map_weight`,
  `Quiver.Path.map_addWeight`),
* telescoping two-sided vertex corrections (`Quiver.Path.weight_inv_mul_mul`,
  `Quiver.Path.addWeight_neg_add_add`),
* converting between `Multiplicative`-valued multiplicative weights and additive weights
  (`Quiver.Path.weight_ofAdd`),
* intermediate values for `{0, 1}`-valued natural-number weights
  (`Quiver.Path.exists_eq_comp_of_le_addWeight`), and
* pulling back arrow weights along a prefunctor (`Prefunctor.weight_mapPath`,
  `Prefunctor.addWeight_mapPath`).
-/

public section

variable {V : Type*} [Quiver V]

namespace Quiver.Path

section Monoid

variable {M : Type*} [Monoid M]

/-- The weight of a single-arrow path is the weight of that arrow. -/
@[to_additive (attr := simp) addWeight_toPath
/-- The additive weight of a single-arrow path is the weight of that arrow. -/]
theorem weight_toPath (w : ∀ {a b : V}, (a ⟶ b) → M) {a b : V} (e : a ⟶ b) :
    e.toPath.weight w = w e := by
  simp [Quiver.Hom.toPath]

/-- With every arrow of weight `c`, a path has weight `c ^ p.length`. -/
@[to_additive (attr := simp) addWeight_const
/-- **A constant weight counts arrows**: with every arrow of weight `c`, a path has weight
`p.length • c`. -/]
theorem weight_const (c : M) {a b : V} (p : Quiver.Path a b) :
    p.weight (fun _ => c) = c ^ p.length := by
  induction p with
  | nil => simp
  | cons p e ih => simp [ih, pow_succ]

/-- Path weights agree if the arrow weights agree whenever both endpoints are vertices
of the path. -/
@[to_additive addWeight_congr_of_mem_vertices
/-- Additive path weights agree if the arrow weights agree whenever both endpoints
are vertices of the path. -/]
theorem weight_congr_of_mem_vertices {w₁ w₂ : ∀ {a b : V}, (a ⟶ b) → M}
    {a b : V} (p : Quiver.Path a b)
    (h : ∀ {u v : V} (e : u ⟶ v), u ∈ p.vertices → v ∈ p.vertices → w₁ e = w₂ e) :
    p.weight w₁ = p.weight w₂ := by
  induction p with
  | nil => simp
  | cons p e ih =>
    have hprefix {z : V} (hz : z ∈ p.vertices) :=
      (p.mem_vertices_cons e).2 (.inl hz)
    rw [weight_cons, weight_cons, ih (fun f hu hv => h f (hprefix hu) (hprefix hv)),
      h e (hprefix p.end_mem_vertices) (p.cons e).end_mem_vertices]

/-- Pointwise equal arrow weights give equal path weights. -/
@[to_additive addWeight_congr
/-- Pointwise equal arrow weights give equal additive path weights. -/]
theorem weight_congr {w₁ w₂ : ∀ {a b : V}, (a ⟶ b) → M}
    (h : ∀ {a b : V} (e : a ⟶ b), w₁ e = w₂ e) {a b : V} (p : Quiver.Path a b) :
    p.weight w₁ = p.weight w₂ :=
  p.weight_congr_of_mem_vertices fun e _ _ => h e

end Monoid

section CommMonoid

variable {M : Type*} [CommMonoid M]

/-- The weight under a pointwise product of arrow weights is the product of the weights. -/
@[to_additive addWeight_add
/-- The additive weight under a pointwise sum of arrow weights is the sum of the weights. -/]
theorem weight_mul (w₁ w₂ : ∀ {a b : V}, (a ⟶ b) → M) {a b : V} (p : Quiver.Path a b) :
    p.weight (fun e => w₁ e * w₂ e) = p.weight w₁ * p.weight w₂ := by
  induction p with
  | nil => simp
  | cons p e ih => simp [ih, mul_mul_mul_comm]

end CommMonoid

section Hom

/-- A monoid homomorphism sends the weight of a path to its weight for the composed arrow
weight. -/
@[to_additive map_addWeight
/-- An additive monoid homomorphism sends the additive weight of a path to its additive weight
for the composed arrow weight. -/]
theorem map_weight {N P F : Type*} [Monoid N] [Monoid P] [FunLike F N P] [MonoidHomClass F N P]
    (f : F) (wt : ∀ {a b : V}, (a ⟶ b) → N) {a b : V} (p : Quiver.Path a b) :
    f (p.weight wt) = p.weight fun e => f (wt e) := by
  induction p with
  | nil => simp
  | cons p e ih => simp [ih]

end Hom

section Group

/-- Multiplying each arrow weight by vertex factors on both ends gives the path weight
with the corresponding factors at its endpoints. -/
@[to_additive addWeight_neg_add_add
/-- Adding `-t a` on the left and `t b` on the right of each arrow weight gives the additive
path weight with `-t x` and `t y` added at its endpoints. -/]
theorem weight_inv_mul_mul {G : Type*} [Group G]
    (t : V → G) (w : ∀ {x y : V}, (x ⟶ y) → G) {x y : V} (p : Quiver.Path x y) :
    p.weight (fun {a b} e => (t a)⁻¹ * w e * t b) = (t x)⁻¹ * p.weight w * t y := by
  induction p with
  | nil => simp
  | cons p e ih =>
    rw [weight_cons, weight_cons, ih]
    simp [mul_assoc]

end Group

/-- A multiplicative weight valued in `Multiplicative M` is the additive weight of the underlying
additive arrow weights. -/
@[simp]
theorem weight_ofAdd {M : Type*} [AddMonoid M]
    (w : ∀ {a b : V}, (a ⟶ b) → M) {a b : V} (p : Quiver.Path a b) :
    p.weight (fun e => Multiplicative.ofAdd (w e)) = Multiplicative.ofAdd (p.addWeight w) := by
  induction p with
  | nil => simp
  | cons p e ih => simp [ih]

/-- For natural-number arrow weights bounded by one, a path whose weight is at least `n` has
a prefix of weight exactly `n`. -/
theorem exists_eq_comp_of_le_addWeight {i j : V} (p : Path i j)
    (wt : ∀ {a b : V}, (a ⟶ b) → ℕ) (hwt : ∀ {a b : V} (e : a ⟶ b), wt e ≤ 1)
    {n : ℕ} (hn : n ≤ p.addWeight wt) :
    ∃ (l : V) (p₁ : Path i l) (p₂ : Path l j),
      p = p₁.comp p₂ ∧ p₁.addWeight wt = n := by
  induction p with
  | nil => exact ⟨_, nil, nil, rfl, by simp at hn; simp [hn]⟩
  | cons p a ih =>
    by_cases hp : n ≤ p.addWeight wt
    · obtain ⟨l, p₁, p₂, rfl, rfl⟩ := ih hp
      exact ⟨l, p₁, p₂.cons a, by simp, rfl⟩
    · refine ⟨_, p.cons a, nil, by simp, ?_⟩
      have := hwt a
      simp only [addWeight_cons] at hn ⊢
      omega

end Quiver.Path

namespace Prefunctor

variable {W : Type*} [Quiver W]

/-- **Pushing a path pulls back its arrow weight**: the multiplicative weight of the image path is
the product of the image-arrow weights along the original path. -/
@[to_additive (attr := simp) addWeight_mapPath
/-- **Pushing a path pulls back its arrow weight**: the weight of the image path is the sum of the
image-arrow weights along the original path. -/]
theorem weight_mapPath {M : Type*} [Monoid M] (φ : V ⥤q W)
    (wt : ∀ {a b : W}, (a ⟶ b) → M) {a b : V} (p : Quiver.Path a b) :
    (φ.mapPath p).weight wt = p.weight fun e => wt (φ.map e) := by
  induction p with
  | nil => simp
  | cons p e ih => simp [ih]

end Prefunctor
