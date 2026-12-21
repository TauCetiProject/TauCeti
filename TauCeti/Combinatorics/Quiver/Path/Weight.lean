/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Group.Nat.Defs
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Combinatorics.Quiver.Path.Vertices
public import Mathlib.Combinatorics.Quiver.Path.Weight
import Mathlib.Algebra.Group.Hom.Basic
import TauCeti.Combinatorics.Quiver.Vertices

/-!
# Path weights

Supplementary lemmas for Mathlib's multiplicative (`Quiver.Path.weight`) and additive
(`Quiver.Path.addWeight`) path weights on a quiver:

* single-arrow paths (`Quiver.Path.weight_toPath`, `Quiver.Path.addWeight_toPath`),
* constant weights (`Quiver.Path.weight_const`, `Quiver.Path.addWeight_const`),
* lower bounds from arrow weights (`Quiver.Path.one_le_weight`, `Quiver.Path.addWeight_nonneg`),
* extensionality in the arrow weight (`Quiver.Path.weight_congr`, `Quiver.Path.addWeight_congr`),
* pointwise products and sums of arrow weights in a commutative monoid
  (`Quiver.Path.weight_mul`, `Quiver.Path.addWeight_add`), and pointwise quotients and
  differences in a division commutative monoid (`Quiver.Path.weight_div`,
  `Quiver.Path.weightOfEPs_div`, `Quiver.Path.addWeight_sub`, `Quiver.Path.addWeightOfEPs_sub`),
* endpoint weights read off from vertex images, which depend only on the image of the vertex list
  (`Quiver.Path.weightOfEPs_eq_of_map_vertices_eq`,
  `Quiver.Path.weightOfEPs_eq_mul_mul_of_map_vertices_eq` and their additive versions),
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

The endpoint-weight results read off from vertex images and the additive endpoint difference
`Quiver.Path.addWeightOfEPs_sub` follow `Mei/Combinatorics/Quiver/Path.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei),
commit `b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
Original copyright (c) 2026 Mei contributors.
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

/-- In an ordered monoid, if every arrow has weight at least `1`, so does every path. -/
@[to_additive addWeight_nonneg
/-- In an ordered additive monoid, if every arrow has nonnegative weight, so does every path. -/]
theorem one_le_weight [Preorder M] [MulLeftMono M] {w : ∀ {a b : V}, (a ⟶ b) → M}
    (hw : ∀ {a b : V} (e : a ⟶ b), 1 ≤ w e) {a b : V} (p : Quiver.Path a b) :
    1 ≤ p.weight w := by
  induction p with
  | nil => simp
  | cons p e ih => simpa only [weight_cons] using one_le_mul ih (hw e)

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

section Vertices

variable {M : Type*} [Monoid M] {X : Type*}

/-- **Endpoint weights see only the vertex list.** Two paths, possibly in different quivers, whose
vertex lists have equal images in `X` have equal weights for an endpoint weight read off in `X`. -/
@[to_additive addWeightOfEPs_eq_of_map_vertices_eq
/-- **Additive endpoint weights see only the vertex list.** Two paths, possibly in different
quivers, whose vertex lists have equal images in `X` have equal additive weights for an endpoint
weight read off in `X`. -/]
theorem weightOfEPs_eq_of_map_vertices_eq {W : Type*} [Quiver W] {φ : V → X} {ψ : W → X}
    (f : X → X → M) {a b : V} {a' b' : W} (p : Quiver.Path a b) (q : Quiver.Path a' b')
    (h : p.vertices.map φ = q.vertices.map ψ) :
    p.weightOfEPs (fun u v => f (φ u) (φ v)) = q.weightOfEPs (fun u v => f (ψ u) (ψ v)) := by
  induction p generalizing a' b' with
  | nil =>
    cases q with
    | nil => simp only [weightOfEPs_nil]
    | cons q e => simpa using congrArg List.length h
  | cons p e ih =>
    cases q with
    | nil => simpa using congrArg List.length h
    | cons q e' =>
      obtain ⟨h', hc⟩ := (map_vertices_cons_eq_iff φ ψ p e q e').mp h
      rw [weightOfEPs_cons, weightOfEPs_cons, ih q h', map_end_eq_of_map_vertices_eq h', hc]

/-- A path whose vertex list has image `[x₀, x₁, x₂, x₃]` has endpoint weight
`f x₀ x₁ * f x₁ x₂ * f x₂ x₃` for an endpoint weight read off in `X`. -/
@[to_additive addWeightOfEPs_eq_add_add_of_map_vertices_eq
/-- A path whose vertex list has image `[x₀, x₁, x₂, x₃]` has additive endpoint weight
`f x₀ x₁ + f x₁ x₂ + f x₂ x₃` for an endpoint weight read off in `X`. -/]
theorem weightOfEPs_eq_mul_mul_of_map_vertices_eq {φ : V → X} (f : X → X → M) {a b : V}
    (p : Quiver.Path a b) {x₀ x₁ x₂ x₃ : X} (h : p.vertices.map φ = [x₀, x₁, x₂, x₃]) :
    p.weightOfEPs (fun u v => f (φ u) (φ v)) = f x₀ x₁ * f x₁ x₂ * f x₂ x₃ := by
  match p, h with
  | .cons (.cons (.cons .nil e₀₁) e₁₂) e₂₃, h =>
    simp only [vertices_cons, vertices_nil, List.concat_eq_append, List.cons_append,
      List.nil_append, List.map_cons, List.map_nil, List.cons.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, -⟩ := h
    simp only [weightOfEPs_cons, weightOfEPs_nil, one_mul]
  | .nil, h | .cons .nil _, h | .cons (.cons .nil _) _, h
  | .cons (.cons (.cons (.cons _ _) _) _) _, h =>
    simpa using congrArg List.length h

end Vertices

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

section DivisionCommMonoid

variable {G : Type*} [DivisionCommMonoid G]

/-- The weight under a pointwise quotient of arrow weights is the quotient of the weights. -/
@[to_additive addWeight_sub
/-- The additive weight under a pointwise difference of arrow weights is the difference of the
weights. -/]
theorem weight_div (w₁ w₂ : ∀ {a b : V}, (a ⟶ b) → G) {a b : V} (p : Quiver.Path a b) :
    p.weight (fun e => w₁ e / w₂ e) = p.weight w₁ / p.weight w₂ := by
  simp only [div_eq_mul_inv, weight_mul]
  congr 1
  exact (map_weight (invMonoidHom : G →* G) w₂ p).symm

/-- The endpoint weight under a pointwise quotient of weight functions is the quotient of the
endpoint weights. -/
@[to_additive (attr := simp) addWeightOfEPs_sub
/-- The additive endpoint weight under a pointwise difference of weight functions is the
difference of the additive endpoint weights. -/]
theorem weightOfEPs_div (f g : V → V → G) {a b : V} (p : Quiver.Path a b) :
    p.weightOfEPs (fun u v => f u v / g u v) = p.weightOfEPs f / p.weightOfEPs g :=
  weight_div _ _ p

end DivisionCommMonoid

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
