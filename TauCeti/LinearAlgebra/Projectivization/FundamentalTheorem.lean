/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Projectivization.Collineation
public import TauCeti.LinearAlgebra.Projectivization.MapEq

/-!
# The fundamental theorem of projective geometry

Let `K` and `L` be division rings, `V` a `K`-vector space of rank at least three and `W` an
`L`-vector space. This file proves that every surjective map
`f : Projectivization K V → Projectivization L W` preserving lines
(`Projectivization.PreservesLines`) is induced by a bijective semilinear map `S : V → W` over a
ring isomorphism `σ : K ≃+* L` (`Projectivization.PreservesLines.exists_map_eq`).

* When `L` is a field, `σ` is determined by `f`
  (`Projectivization.PreservesLines.existsUnique_ringEquiv`), and `S` is determined up to a
  nonzero scalar (`Projectivization.map_eq_map_iff`). Over a noncommutative `L`, `σ` is determined
  only up to an inner automorphism (`Projectivization.exists_smul_eq_of_map_eq_map`).
* When `K` has no ring endomorphism other than the identity, as for `ℝ`, the map `S` is linear
  (`Projectivization.PreservesLines.exists_linearMap_map_eq`).

Conversely, maps induced by injective semilinear maps preserve lines
(`Projectivization.preservesLines_map`). The rank hypothesis cannot be dropped: `ℙ ℝ ℝ²` has a
single line, so every bijection of it preserves lines, but a bijection fixing three points and
moving a fourth is not induced by a linear map, because a linear map fixing three distinct points
of `ℙ ℝ ℝ²` is a scalar.

## Implementation notes

Choose a representative `g x` of `f [x]` for each nonzero vector `x`, and fix a nonzero `v₀`.
For `x` outside the line `K ∙ v₀`, the point `f [v₀ + x]` lies on the line through `f [v₀]` and
`f [x]` and is different from both, so `f [x]` has a unique representative `S₀ x` with
`g v₀ + S₀ x` representing `f [v₀ + x]`. Comparing the representatives of `f [v₀ + x + y]` that
come from the lines through `f [v₀ + x]` and `f [y]`, and through `f [v₀ + y]` and `f [x]`, shows
that `S₀` is additive on vectors `x`, `y` with `v₀`, `x`, `y` linearly independent; the rank
hypothesis extends this to all `x`, `y` with `x`, `y`, `x + y` outside `K ∙ v₀`. The differences
`S₀ (x + z) - S₀ z` then define an additive map `S` on all of `V` with `S x` spanning the line of
`f [x]`, and comparing `S (a • x)` with `S x` defines the ring homomorphism `σ`. Surjectivity of
`f` makes `σ` and `S` surjective.

## References

* E. Artin, *Geometric Algebra*, Chapter II, Theorem 2.26.
-/

public section

namespace Projectivization

open Submodule

section LinearAlgebra

variable {R M : Type*} [DivisionRing R] [AddCommGroup M] [Module R M]

/-- Two vectors `a ≠ 0` and `b ∉ R ∙ a` admit only the trivial vanishing combination. -/
private lemma smul_add_smul_eq_zero {a b : M} (ha : a ≠ 0) (hb : b ∉ R ∙ a) {c d : R}
    (h : c • a + d • b = 0) : c = 0 ∧ d = 0 :=
  LinearIndependent.pair_iff.1
    ((LinearIndependent.pair_iff' ha).2 fun e he ↦ hb (mem_span_singleton.2 ⟨e, he⟩)) c d h

/-- Coefficients with respect to two vectors `a ≠ 0` and `b ∉ R ∙ a` are unique. -/
private lemma smul_add_smul_inj {a b : M} (ha : a ≠ 0) (hb : b ∉ R ∙ a) {c d c' d' : R}
    (h : c • a + d • b = c' • a + d' • b) : c = c' ∧ d = d' := by
  have h₀ := smul_add_smul_eq_zero ha hb (c := c - c') (d := d - d') (by
    rw [sub_smul, sub_smul, ← sub_eq_zero.2 h]
    abel)
  exact ⟨sub_eq_zero.1 h₀.1, sub_eq_zero.1 h₀.2⟩

/-- Coefficients with respect to three vectors `a ≠ 0`, `b ∉ R ∙ a` and `c ∉ span R {a, b}` are
unique. -/
private lemma smul_add_smul_add_smul_inj {a b c : M} (ha : a ≠ 0) (hb : b ∉ R ∙ a)
    (hc : c ∉ span R {a, b}) {p q r p' q' r' : R}
    (h : p • a + q • b + r • c = p' • a + q' • b + r' • c) : p = p' ∧ q = q' ∧ r = r' := by
  have hr : r = r' := by
    by_contra hr
    have hr' : r - r' ≠ 0 := sub_ne_zero.2 hr
    refine hc ?_
    have hc' : (r - r') • c = (p' - p) • a + (q' - q) • b := by
      simp only [sub_smul]
      rw [← sub_eq_zero] at h ⊢
      rw [← h]
      abel
    rw [← inv_smul_smul₀ hr' c, hc']
    exact smul_mem _ _ (mem_span_pair.2 ⟨_, _, rfl⟩)
  subst hr
  exact (smul_add_smul_inj ha hb (add_right_cancel h)).imp_right fun h ↦ ⟨h, rfl⟩

/-- A vector in the span of `a, b` and in the span of `a, c` lies on the line of `a`, when `a`,
`b` and `c` are linearly independent. -/
private lemma mem_span_singleton_of_mem_span_pair {a b c u : M} (ha : a ≠ 0) (hb : b ∉ R ∙ a)
    (hc : c ∉ span R {a, b}) (hub : u ∈ span R {a, b}) (huc : u ∈ span R {a, c}) :
    u ∈ R ∙ a := by
  obtain ⟨p, q, rfl⟩ := mem_span_pair.1 hub
  obtain ⟨p', r, h⟩ := mem_span_pair.1 huc
  have := smul_add_smul_add_smul_inj ha hb hc (p := p) (q := q) (r := 0) (p' := p') (q' := 0)
    (r' := r) (by rw [zero_smul, add_zero, zero_smul, add_zero, h])
  rw [this.2.1, zero_smul, add_zero]
  exact smul_mem _ _ (mem_span_singleton_self a)

/-- Membership in a line through a nonzero vector is symmetric. -/
private lemma notMem_span_singleton_symm {x y : M} (hy : y ≠ 0) (h : x ∉ R ∙ y) :
    y ∉ R ∙ x := by
  intro hyx
  obtain ⟨c, rfl⟩ := mem_span_singleton.1 hyx
  have hc : c ≠ 0 := by
    rintro rfl
    simp at hy
  exact h (mem_span_singleton.2 ⟨c⁻¹, inv_smul_smul₀ hc x⟩)

/-- A nonzero vector on a line spans it. -/
private lemma span_singleton_eq_of_mem {u r : M} (hu : u ∈ R ∙ r) (hu₀ : u ≠ 0) :
    R ∙ u = R ∙ r := by
  obtain ⟨m, rfl⟩ := mem_span_singleton.1 hu
  have hm : m ≠ 0 := by
    rintro rfl
    simp at hu₀
  exact span_singleton_smul_eq (IsUnit.mk0 m hm) r

/-- A vector spanning the same line as a nonzero vector is nonzero. -/
private lemma ne_zero_of_span_singleton_eq {s t : M} (h : R ∙ s = R ∙ t) (ht : t ≠ 0) : s ≠ 0 := by
  rintro rfl
  rw [span_zero_singleton, eq_comm, span_singleton_eq_bot] at h
  exact ht h

/-- The span of two vectors depends only on the lines they span. -/
private lemma span_pair_eq_of_span_singleton_eq {a b a' b' : M} (ha : R ∙ a = R ∙ a')
    (hb : R ∙ b = R ∙ b') : span R {a, b} = span R {a', b'} := by
  rw [span_insert, span_insert, ha, hb]

/-- In a module of rank at least three, no two vectors span the whole module. -/
private lemma exists_notMem_span_pair (hM : 3 ≤ Module.rank R M) (x y : M) :
    ∃ z, z ∉ span R {x, y} := by
  by_contra! h
  have hle := rank_span_le (R := R) ({x, y} : Set M)
  rw [eq_top_iff'.2 h, rank_top] at hle
  have h₂ : Cardinal.mk ({x, y} : Set M) ≤ 2 := by
    refine Cardinal.mk_insert_le.trans ?_
    rw [Cardinal.mk_singleton]
    norm_num
  have := hM.trans (hle.trans h₂)
  norm_num at this

end LinearAlgebra

section Construction

/-! ### The construction of the semilinear map from representatives -/

variable {K L V W : Type*} [DivisionRing K] [DivisionRing L]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module L W]

variable (K L) in
/-- A map of vectors that vanishes exactly at zero and preserves and reflects membership in the
span of two nonzero vectors. A choice of representatives of a line-preserving map of projective
spaces is such a map. -/
private structure IsLineMap (g : V → W) : Prop where
  eq_zero_iff : ∀ x, g x = 0 ↔ x = 0
  mem_span_pair_iff : ∀ x y z, x ≠ 0 → y ≠ 0 → (z ∈ span K {x, y} ↔ g z ∈ span L {g x, g y})

variable {g : V → W}

private lemma IsLineMap.ne_zero (hg : IsLineMap K L g) {x : V} (hx : x ≠ 0) : g x ≠ 0 :=
  fun h ↦ hx ((hg.eq_zero_iff x).1 h)

private lemma IsLineMap.map_zero (hg : IsLineMap K L g) : g 0 = 0 :=
  (hg.eq_zero_iff 0).2 rfl

private lemma IsLineMap.mem_span_singleton_iff (hg : IsLineMap K L g) {x : V} (hx : x ≠ 0)
    (y : V) : y ∈ K ∙ x ↔ g y ∈ L ∙ g x := by
  simpa only [Set.pair_eq_singleton] using hg.mem_span_pair_iff x x y hx hx

/-- `g` maps the span of two nonzero vectors into the span of their images. -/
private lemma IsLineMap.mem_span_pair (hg : IsLineMap K L g) {x y z : V} (hx : x ≠ 0)
    (hy : y ≠ 0) (hz : z ∈ span K {x, y}) : g z ∈ span L {g x, g y} :=
  (hg.mem_span_pair_iff x y z hx hy).1 hz

private lemma ne_zero_of_notMem {x : V} {P : Submodule K V} (hx : x ∉ P) : x ≠ 0 := by
  rintro rfl
  exact hx (zero_mem P)

private lemma add_notMem_span_singleton {v₀ x : V} (hx : x ∉ K ∙ v₀) : v₀ + x ∉ K ∙ v₀ := by
  rwa [Submodule.add_mem_iff_right _ (mem_span_singleton_self v₀)]

private lemma add_mem_span_pair_left (x y : V) : x + y ∈ span K {x, y} :=
  add_mem (subset_span (by simp)) (subset_span (by simp))

private lemma span_singleton_le_span_pair (x y : V) : K ∙ x ≤ span K {x, y} :=
  span_mono (by simp)

private lemma mem_span_pair_right (x y : V) : y ∈ span K {x, y} :=
  subset_span (by simp)

variable (L) in
open scoped Classical in
/-- For `x` outside `K ∙ v₀`, the representative `t` of the line of `g x` such that `g v₀ + t`
spans the line of `g (v₀ + x)`. -/
private noncomputable def base (g : V → W) (v₀ x : V) : W :=
  if h : ∃ t ∈ L ∙ g x, g v₀ + t ∈ L ∙ g (v₀ + x) then h.choose else 0

variable {v₀ : V}

private lemma exists_base (hg : IsLineMap K L g) (hv₀ : v₀ ≠ 0) {x : V} (hx : x ∉ K ∙ v₀) :
    ∃ t ∈ L ∙ g x, g v₀ + t ∈ L ∙ g (v₀ + x) := by
  have hx₀ := ne_zero_of_notMem hx
  obtain ⟨α, β, hαβ⟩ := mem_span_pair.1 (hg.mem_span_pair hv₀ hx₀ (add_mem_span_pair_left v₀ x))
  have hα : α ≠ 0 := by
    rintro rfl
    rw [zero_smul, zero_add] at hαβ
    have h : v₀ + x ∈ K ∙ x := (hg.mem_span_singleton_iff hx₀ _).2 (mem_span_singleton.2 ⟨β, hαβ⟩)
    refine notMem_span_singleton_symm hv₀ hx ?_
    simpa using sub_mem h (mem_span_singleton_self x)
  refine ⟨(α⁻¹ * β) • g x, smul_mem _ _ (mem_span_singleton_self _),
    mem_span_singleton.2 ⟨α⁻¹, ?_⟩⟩
  rw [← hαβ, smul_add, smul_smul, inv_mul_cancel₀ hα, one_smul, smul_smul]

private lemma base_spec (hg : IsLineMap K L g) (hv₀ : v₀ ≠ 0) {x : V} (hx : x ∉ K ∙ v₀) :
    base L g v₀ x ∈ L ∙ g x ∧ g v₀ + base L g v₀ x ∈ L ∙ g (v₀ + x) := by
  have h := exists_base hg hv₀ hx
  simp only [base, h, ↓reduceDIte]
  exact h.choose_spec

private lemma base_ne_zero (hg : IsLineMap K L g) (hv₀ : v₀ ≠ 0) {x : V} (hx : x ∉ K ∙ v₀) :
    base L g v₀ x ≠ 0 := by
  intro h
  have h' := (base_spec hg hv₀ hx).2
  rw [h, add_zero] at h'
  have hx₀' : v₀ + x ∉ K ∙ v₀ := add_notMem_span_singleton hx
  obtain ⟨c, hc⟩ :=
    mem_span_singleton.1 ((hg.mem_span_singleton_iff (ne_zero_of_notMem hx₀') v₀).2 h')
  have hc₀ : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hc
    exact hv₀ hc.symm
  apply hx
  have hx' : x = c⁻¹ • v₀ - v₀ := by
    calc x = c⁻¹ • (c • (v₀ + x)) - v₀ := by rw [inv_smul_smul₀ hc₀, add_sub_cancel_left]
      _ = c⁻¹ • v₀ - v₀ := by rw [hc]
  rw [hx']
  exact sub_mem (smul_mem _ _ (mem_span_singleton_self _)) (mem_span_singleton_self _)

private lemma span_base (hg : IsLineMap K L g) (hv₀ : v₀ ≠ 0) {x : V} (hx : x ∉ K ∙ v₀) :
    L ∙ base L g v₀ x = L ∙ g x :=
  span_singleton_eq_of_mem (base_spec hg hv₀ hx).1 (base_ne_zero hg hv₀ hx)

private lemma notMem_span_singleton_image (hg : IsLineMap K L g) (hv₀ : v₀ ≠ 0) {x : V}
    (hx : x ∉ K ∙ v₀) : g x ∉ L ∙ g v₀ :=
  (hg.mem_span_singleton_iff hv₀ x).not.1 hx

private lemma span_add_base (hg : IsLineMap K L g) (hv₀ : v₀ ≠ 0) {x : V} (hx : x ∉ K ∙ v₀) :
    L ∙ (g v₀ + base L g v₀ x) = L ∙ g (v₀ + x) := by
  refine span_singleton_eq_of_mem (base_spec hg hv₀ hx).2 fun h ↦ ?_
  refine notMem_span_singleton_symm (hg.ne_zero hv₀) (notMem_span_singleton_image hg hv₀ hx) ?_
  rw [eq_neg_of_add_eq_zero_left h]
  exact neg_mem (base_spec hg hv₀ hx).1

/-- The images under `base` of `x` and `y` keep `g v₀`, `x`, `y` linearly independent. -/
private lemma base_notMem (hg : IsLineMap K L g) (hv₀ : v₀ ≠ 0) {x y : V}
    (hx : x ∉ K ∙ v₀) (hy : y ∉ span K {v₀, x}) :
    base L g v₀ x ∉ L ∙ g v₀ ∧ base L g v₀ y ∉ span L {g v₀, base L g v₀ x} := by
  have hyP : y ∉ K ∙ v₀ := fun h ↦ hy (span_singleton_le_span_pair v₀ x h)
  refine ⟨fun h ↦ notMem_span_singleton_image hg hv₀ hx ?_, fun h ↦ hy ?_⟩
  · rw [← span_singleton_le_iff_mem, ← span_base hg hv₀ hx, span_singleton_le_iff_mem]
    exact h
  · rw [span_pair_eq_of_span_singleton_eq rfl (span_base hg hv₀ hx), ← span_singleton_le_iff_mem,
      span_base hg hv₀ hyP, span_singleton_le_iff_mem] at h
    exact (hg.mem_span_pair_iff v₀ x y hv₀ (ne_zero_of_notMem hx)).2 h

/-- When `v₀`, `x`, `y` are linearly independent, `g v₀ + base x + base y` spans the line of
`g (v₀ + x + y)`. -/
private lemma mem_span_add_base_add_base (hg : IsLineMap K L g) (hv₀ : v₀ ≠ 0) {x y : V}
    (hx : x ∉ K ∙ v₀) (hy : y ∉ span K {v₀, x}) :
    g (v₀ + x + y) ∈ L ∙ (g v₀ + base L g v₀ x + base L g v₀ y) := by
  have hyP : y ∉ K ∙ v₀ := fun h ↦ hy (span_singleton_le_span_pair v₀ x h)
  have hy₀ := ne_zero_of_notMem hyP
  obtain ⟨ha, hb⟩ := base_notMem hg hv₀ hx hy
  -- `f [v₀ + x + y]` lies on the line through `f [v₀ + x]` and `f [y]`
  have h₁ : g (v₀ + x + y) ∈ span L {g v₀ + base L g v₀ x, base L g v₀ y} := by
    rw [span_pair_eq_of_span_singleton_eq (span_add_base hg hv₀ hx) (span_base hg hv₀ hyP)]
    exact hg.mem_span_pair (ne_zero_of_notMem (add_notMem_span_singleton hx)) hy₀
      (add_mem_span_pair_left _ _)
  -- and on the line through `f [v₀ + y]` and `f [x]`
  have h₂ : g (v₀ + x + y) ∈ span L {g v₀ + base L g v₀ y, base L g v₀ x} := by
    rw [span_pair_eq_of_span_singleton_eq (span_add_base hg hv₀ hyP) (span_base hg hv₀ hx),
      add_right_comm]
    exact hg.mem_span_pair (ne_zero_of_notMem (add_notMem_span_singleton hyP))
      (ne_zero_of_notMem hx) (add_mem_span_pair_left _ _)
  obtain ⟨α, β, hαβ⟩ := mem_span_pair.1 h₁
  obtain ⟨γ, δ, hγδ⟩ := mem_span_pair.1 h₂
  have key : α • g v₀ + α • base L g v₀ x + β • base L g v₀ y =
      γ • g v₀ + δ • base L g v₀ x + γ • base L g v₀ y := by
    rw [smul_add] at hαβ hγδ
    rw [hαβ, ← hγδ]
    abel
  obtain ⟨h₁, -, h₃⟩ := smul_add_smul_add_smul_inj (hg.ne_zero hv₀) ha hb key
  refine mem_span_singleton.2 ⟨α, ?_⟩
  rw [← hαβ, h₃, ← h₁]
  simp only [smul_add]

/-- `base` is additive on vectors `x`, `y` with `v₀`, `x`, `y` linearly independent. -/
private lemma base_add_of_notMem_span (hg : IsLineMap K L g) (hv₀ : v₀ ≠ 0) {x y : V}
    (hx : x ∉ K ∙ v₀) (hy : y ∉ span K {v₀, x}) :
    base L g v₀ (x + y) = base L g v₀ x + base L g v₀ y := by
  have hyP : y ∉ K ∙ v₀ := fun h ↦ hy (span_singleton_le_span_pair v₀ x h)
  have hxyP : x + y ∉ K ∙ v₀ := fun h ↦ hy (by
    simpa using sub_mem (span_singleton_le_span_pair v₀ x h) (mem_span_pair_right v₀ x))
  obtain ⟨ha, hb⟩ := base_notMem hg hv₀ hx hy
  -- `base (x + y)` lies on the line through `f [x]` and `f [y]`
  have h₁ : base L g v₀ (x + y) ∈ span L {base L g v₀ x, base L g v₀ y} := by
    rw [span_pair_eq_of_span_singleton_eq (span_base hg hv₀ hx) (span_base hg hv₀ hyP)]
    refine (span_singleton_le_iff_mem _ _).2 ?_ (base_spec hg hv₀ hxyP).1
    exact hg.mem_span_pair (ne_zero_of_notMem hx) (ne_zero_of_notMem hyP)
      (add_mem_span_pair_left x y)
  obtain ⟨p, q, hpq⟩ := mem_span_pair.1 h₁
  -- `g v₀ + base (x + y)` is a multiple of `g v₀ + base x + base y`
  have h₂ : g v₀ + base L g v₀ (x + y) ∈ L ∙ (g v₀ + base L g v₀ x + base L g v₀ y) := by
    refine (span_singleton_le_iff_mem _ _).2 ?_ (base_spec hg hv₀ hxyP).2
    rw [← add_assoc]
    exact mem_span_add_base_add_base hg hv₀ hx hy
  obtain ⟨c, hc⟩ := mem_span_singleton.1 h₂
  have key : c • g v₀ + c • base L g v₀ x + c • base L g v₀ y =
      (1 : L) • g v₀ + p • base L g v₀ x + q • base L g v₀ y := by
    rw [← smul_add, ← smul_add, hc, one_smul, ← hpq, add_assoc]
  obtain ⟨h₁, h₂, h₃⟩ := smul_add_smul_add_smul_inj (hg.ne_zero hv₀) ha hb key
  rw [← hpq, ← h₂, ← h₃, h₁, one_smul, one_smul]

/-- `base` is additive on vectors `x`, `y` with `x`, `y` and `x + y` outside `K ∙ v₀`. -/
private lemma base_add (hg : IsLineMap K L g) (h₃ : ∀ x y : V, ∃ z, z ∉ span K {x, y})
    (hv₀ : v₀ ≠ 0) {x y : V} (hx : x ∉ K ∙ v₀) (hy : y ∉ K ∙ v₀) (hxy : x + y ∉ K ∙ v₀) :
    base L g v₀ (x + y) = base L g v₀ x + base L g v₀ y := by
  by_cases hyx : y ∈ span K {v₀, x}
  swap
  · exact base_add_of_notMem_span hg hv₀ hx hyx
  obtain ⟨z, hz⟩ := h₃ v₀ x
  have hle : ∀ u ∈ span K {v₀, x}, span K {v₀, u} ≤ span K {v₀, x} := fun u hu ↦
    span_le.2 (Set.insert_subset (subset_span (by simp)) (Set.singleton_subset_iff.2 hu))
  have e₁ := base_add_of_notMem_span hg hv₀ hxy (y := z) fun h ↦
    hz (hle _ (add_mem (mem_span_pair_right v₀ x) hyx) h)
  have e₂ := base_add_of_notMem_span hg hv₀ hx (y := y + z) fun h ↦
    hz (by convert sub_mem h hyx using 1; abel)
  have e₃ := base_add_of_notMem_span hg hv₀ hy (y := z) fun h ↦ hz (hle _ hyx h)
  rw [add_assoc, e₂, e₃] at e₁
  rw [← add_assoc] at e₁
  exact (add_right_cancel e₁).symm

/-- Three translates of the line `K ∙ v₀` do not cover a space of rank at least three. -/
private lemma exists_notMem_add_notMem (h₃ : ∀ x y : V, ∃ z, z ∉ span K {x, y}) (a b : V) :
    ∃ z, z ∉ K ∙ v₀ ∧ a + z ∉ K ∙ v₀ ∧ b + z ∉ K ∙ v₀ := by
  -- a vector `u` outside the plane of `v₀` and `a` avoids the first two translates
  obtain ⟨u, hu⟩ := h₃ v₀ a
  have hu₁ : u ∉ K ∙ v₀ := fun h ↦ hu (span_singleton_le_span_pair v₀ a h)
  have hu₂ : a + u ∉ K ∙ v₀ := fun h ↦ hu (by
    convert sub_mem (span_singleton_le_span_pair v₀ a h) (mem_span_pair_right v₀ a) using 1
    abel)
  by_cases hub : b + u ∈ K ∙ v₀
  swap
  · exact ⟨u, hu₁, hu₂, hub⟩
  -- a vector `u'` outside the plane of `v₀` and `u` avoids the first and third translates
  obtain ⟨u', hu'⟩ := h₃ v₀ u
  have hu'₁ : u' ∉ K ∙ v₀ := fun h ↦ hu' (span_singleton_le_span_pair v₀ u h)
  have hu'₃ : b + u' ∉ K ∙ v₀ := fun h ↦ hu' (by
    convert add_mem (span_singleton_le_span_pair v₀ u (sub_mem h hub))
      (mem_span_pair_right v₀ u) using 1
    abel)
  by_cases hu'a : a + u' ∈ K ∙ v₀
  swap
  · exact ⟨u', hu'₁, hu'a, hu'₃⟩
  -- otherwise `u + u'` avoids all three
  refine ⟨u + u', fun h ↦ hu' ?_, fun h ↦ hu₁ ?_, fun h ↦ hu'₁ ?_⟩
  · convert sub_mem (span_singleton_le_span_pair v₀ u h) (mem_span_pair_right v₀ u) using 1
    abel
  · convert sub_mem h hu'a using 1
    abel
  · convert sub_mem h hub using 1
    abel

/-- The differences `base (x + z) - base z` do not depend on `z` when consecutive choices differ
by a vector outside `K ∙ v₀`. -/
private lemma base_sub_base_eq_of_sub (hg : IsLineMap K L g)
    (h₃ : ∀ x y : V, ∃ z, z ∉ span K {x, y}) (hv₀ : v₀ ≠ 0) {x z z' : V}
    (hz : z ∉ K ∙ v₀) (hxz : x + z ∉ K ∙ v₀) (hz' : z' ∉ K ∙ v₀) (hxz' : x + z' ∉ K ∙ v₀)
    (hzz' : z - z' ∉ K ∙ v₀) :
    base L g v₀ (x + z) - base L g v₀ z = base L g v₀ (x + z') - base L g v₀ z' := by
  have e₁ := base_add hg h₃ hv₀ hxz' hzz' (by rwa [add_add_sub_cancel])
  have e₂ := base_add hg h₃ hv₀ hz' hzz' (by rwa [add_sub_cancel])
  rw [add_add_sub_cancel] at e₁
  rw [add_sub_cancel] at e₂
  rw [e₁, e₂, add_sub_add_right_eq_sub]

private lemma base_sub_base_eq (hg : IsLineMap K L g) (h₃ : ∀ x y : V, ∃ z, z ∉ span K {x, y})
    (hv₀ : v₀ ≠ 0) {x z z' : V} (hz : z ∉ K ∙ v₀) (hxz : x + z ∉ K ∙ v₀) (hz' : z' ∉ K ∙ v₀)
    (hxz' : x + z' ∉ K ∙ v₀) :
    base L g v₀ (x + z) - base L g v₀ z = base L g v₀ (x + z') - base L g v₀ z' := by
  by_cases hzz' : z - z' ∈ K ∙ v₀
  swap
  · exact base_sub_base_eq_of_sub hg h₃ hv₀ hz hxz hz' hxz' hzz'
  obtain ⟨u, hu, hxu, hzu⟩ := exists_notMem_add_notMem (v₀ := v₀) h₃ x (-z)
  have hzu' : z - u ∉ K ∙ v₀ := fun h ↦ hzu (by
    convert neg_mem h using 1
    abel)
  have huz' : u - z' ∉ K ∙ v₀ := fun h ↦ hzu (by
    convert sub_mem h hzz' using 1
    abel)
  rw [base_sub_base_eq_of_sub hg h₃ hv₀ hz hxz hu hxu hzu',
    base_sub_base_eq_of_sub hg h₃ hv₀ hu hxu hz' hxz' huz']

variable (K L) in
open scoped Classical in
/-- The additive map with `liftMap x` spanning the line of `g x`: it agrees with `base` outside
`K ∙ v₀`, and is extended to `K ∙ v₀` by additivity. -/
private noncomputable def liftMap (g : V → W) (v₀ x : V) : W :=
  if h : ∃ z, z ∉ K ∙ v₀ ∧ x + z ∉ K ∙ v₀ then
    base L g v₀ (x + h.choose) - base L g v₀ h.choose
  else 0

private lemma liftMap_eq (hg : IsLineMap K L g) (h₃ : ∀ x y : V, ∃ z, z ∉ span K {x, y})
    (hv₀ : v₀ ≠ 0) {x z : V} (hz : z ∉ K ∙ v₀) (hxz : x + z ∉ K ∙ v₀) :
    liftMap K L g v₀ x = base L g v₀ (x + z) - base L g v₀ z := by
  have h : ∃ z, z ∉ K ∙ v₀ ∧ x + z ∉ K ∙ v₀ := ⟨z, hz, hxz⟩
  simp only [liftMap, h, ↓reduceDIte]
  exact base_sub_base_eq hg h₃ hv₀ h.choose_spec.1 h.choose_spec.2 hz hxz

private lemma liftMap_eq_base (hg : IsLineMap K L g) (h₃ : ∀ x y : V, ∃ z, z ∉ span K {x, y})
    (hv₀ : v₀ ≠ 0) {x : V} (hx : x ∉ K ∙ v₀) : liftMap K L g v₀ x = base L g v₀ x := by
  obtain ⟨z, hz, hxz, -⟩ := exists_notMem_add_notMem (v₀ := v₀) h₃ x 0
  rw [liftMap_eq hg h₃ hv₀ hz hxz, base_add hg h₃ hv₀ hx hz hxz, add_sub_cancel_right]

private lemma liftMap_add (hg : IsLineMap K L g) (h₃ : ∀ x y : V, ∃ z, z ∉ span K {x, y})
    (hv₀ : v₀ ≠ 0) (x y : V) :
    liftMap K L g v₀ (x + y) = liftMap K L g v₀ x + liftMap K L g v₀ y := by
  obtain ⟨z, hz, hxz, hxyz⟩ := exists_notMem_add_notMem (v₀ := v₀) h₃ x (x + y)
  have hyxz : y + (x + z) = x + y + z := by abel
  rw [liftMap_eq hg h₃ hv₀ hz hxyz, liftMap_eq hg h₃ hv₀ hz hxz,
    liftMap_eq hg h₃ hv₀ hxz (by rwa [hyxz]), hyxz]
  abel

private lemma liftMap_zero (hg : IsLineMap K L g) (h₃ : ∀ x y : V, ∃ z, z ∉ span K {x, y})
    (hv₀ : v₀ ≠ 0) : liftMap K L g v₀ 0 = 0 := by
  have h := liftMap_add hg h₃ hv₀ 0 0
  rw [add_zero] at h
  exact left_eq_add.1 h

/-- On `K ∙ v₀`, `liftMap x` lies on the line of `g x` and is nonzero when `x` is. -/
private lemma liftMap_mem_of_mem (hg : IsLineMap K L g) (h₃ : ∀ x y : V, ∃ z, z ∉ span K {x, y})
    (hv₀ : v₀ ≠ 0) {x : V} (hx : x ∈ K ∙ v₀) (hx₀ : x ≠ 0) :
    liftMap K L g v₀ x ∈ L ∙ g x ∧ liftMap K L g v₀ x ≠ 0 := by
  obtain ⟨z₁, hz₁⟩ := h₃ v₀ v₀
  rw [Set.pair_eq_singleton] at hz₁
  obtain ⟨z₂, hz₂⟩ := h₃ v₀ z₁
  have hz₂P : z₂ ∉ K ∙ v₀ := fun h ↦ hz₂ (span_singleton_le_span_pair v₀ z₁ h)
  have hxz : ∀ {z}, z ∉ K ∙ v₀ → x + z ∉ K ∙ v₀ := fun hz ↦ by
    rwa [Submodule.add_mem_iff_right _ hx]
  have hKx : K ∙ x ≤ K ∙ v₀ := (span_singleton_le_iff_mem _ _).2 hx
  -- `liftMap x` lies in the span of `g x` and `g z` for each admissible `z`
  have hmem : ∀ {z}, z ∉ K ∙ v₀ → liftMap K L g v₀ x ∈ span L {g x, g z} := fun {z} hz ↦ by
    rw [liftMap_eq hg h₃ hv₀ hz (hxz hz)]
    have hz₀ := ne_zero_of_notMem hz
    refine sub_mem ((span_singleton_le_iff_mem _ _).2 ?_ (base_spec hg hv₀ (hxz hz)).1)
      ((span_singleton_le_iff_mem _ _).2 (mem_span_pair_right _ _) (base_spec hg hv₀ hz).1)
    exact hg.mem_span_pair hx₀ hz₀ (add_mem_span_pair_left x z)
  have hz₁x : z₁ ∉ K ∙ x := fun h ↦ hz₁ (hKx h)
  have hgz₁ : g z₁ ∉ L ∙ g x := (hg.mem_span_singleton_iff hx₀ z₁).not.1 hz₁x
  have hgz₂ : g z₂ ∉ span L {g x, g z₁} := fun h ↦ hz₂ (by
    refine span_le.2 (Set.insert_subset (hKx.trans (span_singleton_le_span_pair v₀ z₁)
      (mem_span_singleton_self x)) (Set.singleton_subset_iff.2 (mem_span_pair_right v₀ z₁))) ?_
    exact (hg.mem_span_pair_iff x z₁ z₂ hx₀ (ne_zero_of_notMem hz₁)).2 h)
  refine ⟨mem_span_singleton_of_mem_span_pair (hg.ne_zero hx₀) hgz₁ hgz₂ (hmem hz₁) (hmem hz₂P),
    fun h ↦ ?_⟩
  -- if `liftMap x = 0` then `f [x + z₁] = f [z₁]`, so `x` lies on the line of `z₁`
  rw [liftMap_eq hg h₃ hv₀ hz₁ (hxz hz₁), sub_eq_zero] at h
  have hspan := span_base hg hv₀ (hxz hz₁)
  rw [h, span_base hg hv₀ hz₁] at hspan
  have h' : x + z₁ ∈ K ∙ z₁ := (hg.mem_span_singleton_iff (ne_zero_of_notMem hz₁) _).2
    (hspan ▸ mem_span_singleton_self _)
  exact notMem_span_singleton_symm hx₀ hz₁x
    (by simpa using sub_mem h' (mem_span_singleton_self z₁))

/-- `liftMap x` spans the line of `g x`. -/
private lemma span_liftMap (hg : IsLineMap K L g) (h₃ : ∀ x y : V, ∃ z, z ∉ span K {x, y})
    (hv₀ : v₀ ≠ 0) (x : V) : L ∙ liftMap K L g v₀ x = L ∙ g x := by
  by_cases hx₀ : x = 0
  · rw [hx₀, liftMap_zero hg h₃ hv₀, hg.map_zero]
  by_cases hx : x ∈ K ∙ v₀
  · obtain ⟨h₁, h₂⟩ := liftMap_mem_of_mem hg h₃ hv₀ hx hx₀
    exact span_singleton_eq_of_mem h₁ h₂
  · rw [liftMap_eq_base hg h₃ hv₀ hx, span_base hg hv₀ hx]

private lemma liftMap_ne_zero (hg : IsLineMap K L g) (h₃ : ∀ x y : V, ∃ z, z ∉ span K {x, y})
    (hv₀ : v₀ ≠ 0) {x : V} (hx : x ≠ 0) : liftMap K L g v₀ x ≠ 0 :=
  ne_zero_of_span_singleton_eq (span_liftMap hg h₃ hv₀ x) (hg.ne_zero hx)

/-- `liftMap` keeps every pair `x, y` with `x ≠ 0` and `y ∉ K ∙ x` linearly independent. -/
private lemma liftMap_notMem (hg : IsLineMap K L g) (h₃ : ∀ x y : V, ∃ z, z ∉ span K {x, y})
    (hv₀ : v₀ ≠ 0) {x y : V} (hx : x ≠ 0) (hy : y ∉ K ∙ x) :
    liftMap K L g v₀ y ∉ L ∙ liftMap K L g v₀ x := by
  rw [← span_singleton_le_iff_mem, span_liftMap hg h₃ hv₀, span_liftMap hg h₃ hv₀,
    span_singleton_le_iff_mem]
  exact (hg.mem_span_singleton_iff hx y).not.1 hy

/-- If `liftMap` scales `x` and `y` by `c` and `d` along `a`, with `x ≠ 0` and `y ∉ K ∙ x`, then
`c = d`. -/
private lemma eq_of_liftMap_smul (hg : IsLineMap K L g) (h₃ : ∀ x y : V, ∃ z, z ∉ span K {x, y})
    (hv₀ : v₀ ≠ 0) {x y : V} (hx : x ≠ 0) (hy : y ∉ K ∙ x) {a : K} {c d : L}
    (hc : liftMap K L g v₀ (a • x) = c • liftMap K L g v₀ x)
    (hd : liftMap K L g v₀ (a • y) = d • liftMap K L g v₀ y) : c = d := by
  have hmem : liftMap K L g v₀ (a • (x + y)) ∈ L ∙ liftMap K L g v₀ (x + y) := by
    rw [span_liftMap hg h₃ hv₀]
    by_cases hxy : x + y = 0
    · rw [hxy, smul_zero, liftMap_zero hg h₃ hv₀]
      exact zero_mem _
    rw [← span_singleton_le_iff_mem, span_liftMap hg h₃ hv₀, span_singleton_le_iff_mem]
    exact (hg.mem_span_singleton_iff hxy _).1 (smul_mem _ _ (mem_span_singleton_self _))
  obtain ⟨e, he⟩ := mem_span_singleton.1 hmem
  rw [liftMap_add hg h₃ hv₀, smul_add, smul_add, liftMap_add hg h₃ hv₀, hc, hd] at he
  have := smul_add_smul_inj (liftMap_ne_zero hg h₃ hv₀ hx) (liftMap_notMem hg h₃ hv₀ hx hy) he
  exact this.1.symm.trans this.2

/-- `liftMap (a • x)` lies on the line of `liftMap x`. -/
private lemma liftMap_smul_mem (hg : IsLineMap K L g) (h₃ : ∀ x y : V, ∃ z, z ∉ span K {x, y})
    (hv₀ : v₀ ≠ 0) (a : K) (x : V) : liftMap K L g v₀ (a • x) ∈ L ∙ liftMap K L g v₀ x := by
  by_cases hx : x = 0
  · rw [hx, smul_zero, liftMap_zero hg h₃ hv₀]
    exact zero_mem _
  rw [← span_singleton_le_iff_mem, span_liftMap hg h₃ hv₀, span_liftMap hg h₃ hv₀,
    span_singleton_le_iff_mem]
  exact (hg.mem_span_singleton_iff hx _).1 (smul_mem _ _ (mem_span_singleton_self _))

variable (K L) in
open scoped Classical in
/-- The scalar by which `liftMap` multiplies along `a` at `v₀`. -/
private noncomputable def scal (g : V → W) (v₀ : V) (a : K) : L :=
  if h : ∃ c : L, liftMap K L g v₀ (a • v₀) = c • liftMap K L g v₀ v₀ then h.choose else 0

private lemma liftMap_smul_self (hg : IsLineMap K L g) (h₃ : ∀ x y : V, ∃ z, z ∉ span K {x, y})
    (hv₀ : v₀ ≠ 0) (a : K) :
    liftMap K L g v₀ (a • v₀) = scal K L g v₀ a • liftMap K L g v₀ v₀ := by
  have h : ∃ c : L, liftMap K L g v₀ (a • v₀) = c • liftMap K L g v₀ v₀ := by
    obtain ⟨c, hc⟩ := mem_span_singleton.1 (liftMap_smul_mem hg h₃ hv₀ a v₀)
    exact ⟨c, hc.symm⟩
  simp only [scal, h, ↓reduceDIte]
  exact h.choose_spec

private lemma liftMap_smul (hg : IsLineMap K L g) (h₃ : ∀ x y : V, ∃ z, z ∉ span K {x, y})
    (hv₀ : v₀ ≠ 0) (a : K) (x : V) :
    liftMap K L g v₀ (a • x) = scal K L g v₀ a • liftMap K L g v₀ x := by
  have hex : ∀ y, ∃ c : L, liftMap K L g v₀ (a • y) = c • liftMap K L g v₀ y := fun y ↦ by
    obtain ⟨c, hc⟩ := mem_span_singleton.1 (liftMap_smul_mem hg h₃ hv₀ a y)
    exact ⟨c, hc.symm⟩
  by_cases hx₀ : x = 0
  · rw [hx₀, smul_zero, liftMap_zero hg h₃ hv₀, smul_zero]
  obtain ⟨c, hc⟩ := hex x
  rw [hc]
  congr 1
  have hself := liftMap_smul_self hg h₃ hv₀ a
  by_cases hx : x ∈ K ∙ v₀
  · -- compare both `x` and `v₀` with a vector `z` off the line `K ∙ v₀`
    obtain ⟨z, hz⟩ := h₃ v₀ v₀
    rw [Set.pair_eq_singleton] at hz
    obtain ⟨d, hd⟩ := hex z
    have hzx : z ∉ K ∙ x := fun h ↦ hz ((span_singleton_le_iff_mem _ _).2 hx h)
    rw [eq_of_liftMap_smul hg h₃ hv₀ hx₀ hzx hc hd, eq_of_liftMap_smul hg h₃ hv₀ hv₀ hz hself hd]
  · exact (eq_of_liftMap_smul hg h₃ hv₀ hv₀ hx hself hc).symm

/-- A map of vectors vanishing exactly at zero and preserving and reflecting membership in spans
of two nonzero vectors, on a space of rank at least three, is pointwise proportional to a
semilinear map. -/
private lemma IsLineMap.exists_semilinearMap (hg : IsLineMap K L g)
    (h₃ : ∀ x y : V, ∃ z, z ∉ span K {x, y}) :
    ∃ (σ : K →+* L) (S : V →ₛₗ[σ] W), ∀ x, L ∙ S x = L ∙ g x := by
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : V, v₀ ≠ 0 := by
    obtain ⟨z, hz⟩ := h₃ 0 0
    exact ⟨z, ne_zero_of_notMem hz⟩
  have hl₀ := liftMap_ne_zero hg h₃ hv₀ hv₀
  have hinj := smul_left_injective L hl₀
  have hs := liftMap_smul_self hg h₃ hv₀
  let σ : K →+* L :=
    { toFun := scal K L g v₀
      map_one' := hinj (by dsimp only; rw [← hs, one_smul, one_smul])
      map_mul' a b := hinj (by
        dsimp only
        rw [← hs, mul_smul, mul_smul, liftMap_smul hg h₃ hv₀, hs])
      map_zero' := hinj (by dsimp only; rw [← hs, zero_smul, zero_smul, liftMap_zero hg h₃ hv₀])
      map_add' a b := hinj (by
        dsimp only
        rw [← hs, add_smul, add_smul, liftMap_add hg h₃ hv₀, hs, hs]) }
  exact ⟨σ,
    { toFun := liftMap K L g v₀
      map_add' := liftMap_add hg h₃ hv₀
      map_smul' := liftMap_smul hg h₃ hv₀ },
    span_liftMap hg h₃ hv₀⟩

/-- If every line of `W` is the line of some `g u`, then the ring homomorphism of a semilinear map
pointwise proportional to `g` is surjective. -/
private lemma IsLineMap.ringHom_surjective (hg : IsLineMap K L g)
    (h₃ : ∀ x y : V, ∃ z, z ∉ span K {x, y}) {σ : K →+* L} {S : V →ₛₗ[σ] W}
    (hS : ∀ x, L ∙ S x = L ∙ g x) (hgs : ∀ w : W, w ≠ 0 → ∃ u, L ∙ g u = L ∙ w) :
    Function.Surjective σ := by
  have hS₀ : ∀ {x}, x ≠ 0 → S x ≠ 0 := fun {x} hx ↦
    ne_zero_of_span_singleton_eq (hS x) (hg.ne_zero hx)
  have hSnm : ∀ {x y}, x ≠ 0 → y ∉ K ∙ x → S y ∉ L ∙ S x := fun {x y} hx hy ↦ by
    rw [← span_singleton_le_iff_mem, hS, hS, span_singleton_le_iff_mem]
    exact (hg.mem_span_singleton_iff hx y).not.1 hy
  intro c
  obtain ⟨v, hv⟩ := h₃ 0 0
  have hv₀ := ne_zero_of_notMem hv
  obtain ⟨z, hz⟩ := h₃ v v
  rw [Set.pair_eq_singleton] at hz
  have hz₀ := ne_zero_of_notMem hz
  -- the line of `S v + c • S z` is the line of some `S u`
  have hw₀ : S v + c • S z ≠ 0 := fun h ↦ one_ne_zero
    (smul_add_smul_eq_zero (hS₀ hv₀) (hSnm hv₀ hz) (c := 1) (d := c)
      (by rw [one_smul]; exact h)).1
  obtain ⟨u, hu⟩ := hgs _ hw₀
  rw [← hS] at hu
  have hSu : S u ∈ L ∙ (S v + c • S z) := by
    rw [← hu]
    exact mem_span_singleton_self _
  obtain ⟨m, hm⟩ := mem_span_singleton.1 hSu
  have hm₀ : m ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hm
    rw [← hm, span_zero_singleton] at hu
    exact hw₀ (span_singleton_eq_bot.1 hu.symm)
  -- so `u` lies in the span of `v` and `z`
  have hSu' : S u ∈ span L {g v, g z} := by
    rw [← span_pair_eq_of_span_singleton_eq (hS v) (hS z)]
    exact (span_singleton_le_iff_mem _ _).2
      (Submodule.mem_span_pair.2 ⟨1, c, by rw [one_smul]⟩) hSu
  have hu' : u ∈ span K {v, z} := (hg.mem_span_pair_iff v z u hv₀ hz₀).2
    ((span_singleton_le_iff_mem _ _).2 hSu' (hS u ▸ mem_span_singleton_self _))
  obtain ⟨α, β, rfl⟩ := Submodule.mem_span_pair.1 hu'
  rw [smul_add, smul_smul, map_add, map_smulₛₗ, map_smulₛₗ] at hm
  obtain ⟨h₁, h₂⟩ := smul_add_smul_inj (hS₀ hv₀) (hSnm hv₀ hz) hm
  refine ⟨α⁻¹ * β, ?_⟩
  rw [map_mul, map_inv₀, ← h₁, ← h₂, inv_mul_cancel_left₀ hm₀]

/-- If every line of `W` is the line of some `g u`, then a semilinear map over a surjective ring
homomorphism that is pointwise proportional to `g` is surjective. -/
private lemma surjective_of_span_singleton_eq {σ : K →+* L} {S : V →ₛₗ[σ] W}
    (hS : ∀ x, L ∙ S x = L ∙ g x) (hgs : ∀ w : W, w ≠ 0 → ∃ u, L ∙ g u = L ∙ w)
    (hσ : Function.Surjective σ) : Function.Surjective S := by
  intro w
  by_cases hw : w = 0
  · exact ⟨0, by rw [hw]; exact S.map_zero⟩
  obtain ⟨u, hu⟩ := hgs w hw
  rw [← hS] at hu
  have hw' : w ∈ L ∙ S u := by
    rw [hu]
    exact mem_span_singleton_self _
  obtain ⟨m, hm⟩ := mem_span_singleton.1 hw'
  obtain ⟨a, rfl⟩ := hσ m
  exact ⟨a • u, by rw [map_smulₛₗ, hm]⟩

end Construction

section Collineation

variable {K L V W : Type*} [DivisionRing K] [DivisionRing L]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module L W]
  {f : Projectivization K V → Projectivization L W}

open scoped Classical in
/-- A choice of representatives of the images under `f` of the points of nonzero vectors. -/
private noncomputable def repMap (f : Projectivization K V → Projectivization L W) (x : V) : W :=
  if hx : x = 0 then 0 else (f (mk K x hx)).rep

private lemma span_repMap {x : V} (hx : x ≠ 0) : L ∙ repMap f x = (f (mk K x hx)).submodule := by
  simp only [repMap, hx, ↓reduceDIte, submodule_eq]

private lemma isLineMap_repMap (hf : PreservesLines f) : IsLineMap K L (repMap f) where
  eq_zero_iff x := by
    by_cases hx : x = 0
    · simp [repMap, hx]
    · simp [repMap, hx, rep_ne_zero]
  mem_span_pair_iff x y z hx hy := by
    by_cases hz : z = 0
    · simp [hz, repMap, zero_mem]
    have h := preservesLines_iff.1 hf (mk K x hx) (mk K y hy) (mk K z hz)
    rw [← span_repMap hx, ← span_repMap hy, ← span_repMap hz, submodule_mk, submodule_mk,
      submodule_mk] at h
    rw [← span_singleton_le_iff_mem, ← span_singleton_le_iff_mem, span_insert, span_insert]
    exact h

/-- **The fundamental theorem of projective geometry.** A surjective line-preserving map
`f : Projectivization K V → Projectivization L W`, with `V` of rank at least three, is induced by a
bijective semilinear map over a ring isomorphism `σ : K ≃+* L`. -/
theorem PreservesLines.exists_map_eq (hf : PreservesLines f) (hsurj : Function.Surjective f)
    (hV : 3 ≤ Module.rank K V) :
    ∃ (σ : K ≃+* L) (S : V →ₛₗ[(σ : K →+* L)] W) (hS : Function.Bijective S),
      map S hS.injective = f := by
  have hg := isLineMap_repMap hf
  have h₃ := exists_notMem_span_pair hV
  obtain ⟨σ, S, hS⟩ := hg.exists_semilinearMap h₃
  have hgs : ∀ w : W, w ≠ 0 → ∃ u, L ∙ repMap f u = L ∙ w := fun w hw ↦ by
    obtain ⟨p, hp⟩ := hsurj (mk L w hw)
    refine ⟨p.rep, ?_⟩
    rw [span_repMap p.rep_ne_zero, mk_rep, hp, submodule_mk]
  have hσ := hg.ringHom_surjective h₃ hS hgs
  have hSs := surjective_of_span_singleton_eq hS hgs hσ
  have hS₀ : ∀ {x}, x ≠ 0 → S x ≠ 0 := fun {x} hx ↦
    ne_zero_of_span_singleton_eq (hS x) (hg.ne_zero hx)
  have hSi : Function.Injective S := (injective_iff_map_eq_zero S).2 fun x hx ↦ by
    by_contra h
    exact hS₀ h hx
  let σ' : K ≃+* L := RingEquiv.ofBijective σ ⟨σ.injective, hσ⟩
  let S' : V →ₛₗ[(σ' : K →+* L)] W :=
    { toFun := S
      map_add' := S.map_add
      map_smul' := S.map_smulₛₗ }
  refine ⟨σ', S', ⟨hSi, hSs⟩, funext fun p ↦ ?_⟩
  induction p using ind with | h v hv =>
  rw [map_mk]
  apply submodule_injective
  rw [submodule_mk, ← span_repMap hv]
  exact hS v

/-- **The fundamental theorem of projective geometry, with uniqueness of the automorphism.** When
`L` is a field, the ring isomorphism `σ` of a bijective semilinear map inducing a surjective
line-preserving map `f`, with `V` of rank at least three, is unique. -/
theorem PreservesLines.existsUnique_ringEquiv {K L V W : Type*} [DivisionRing K] [Field L]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module L W]
    {f : Projectivization K V → Projectivization L W} (hf : PreservesLines f)
    (hsurj : Function.Surjective f) (hV : 3 ≤ Module.rank K V) :
    ∃! σ : K ≃+* L, ∃ (S : V →ₛₗ[(σ : K →+* L)] W) (hS : Function.Bijective S),
      map S hS.injective = f := by
  obtain ⟨σ, S, hS, h⟩ := hf.exists_map_eq hsurj hV
  refine ⟨σ, ⟨S, hS, h⟩, fun σ' ⟨S', hS', h'⟩ ↦ ?_⟩
  have : RingHomSurjective (σ' : K →+* L) := ⟨σ'.surjective⟩
  have hV' : 1 < Module.rank K V := lt_of_lt_of_le (by norm_num) hV
  have hσ := ringHom_eq_of_map_eq_map hV' hS'.injective hS.injective (h'.trans h.symm)
  exact RingEquiv.ext fun a ↦ by simpa using DFunLike.congr_fun hσ a

/-- **The fundamental theorem of projective geometry over `ℝ`.** When `K` has no ring
endomorphism other than the identity, as for `K = ℝ`, a surjective line-preserving map
`f : Projectivization K V → Projectivization K W`, with `V` of rank at least three, is induced by a
bijective linear map. -/
theorem PreservesLines.exists_linearMap_map_eq {K V W : Type*} [DivisionRing K]
    [Subsingleton (K →+* K)] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {f : Projectivization K V → Projectivization K W} (hf : PreservesLines f)
    (hsurj : Function.Surjective f) (hV : 3 ≤ Module.rank K V) :
    ∃ (S : V →ₗ[K] W) (hS : Function.Bijective S), map S hS.injective = f := by
  obtain ⟨σ, S, hS, h⟩ := hf.exists_map_eq hsurj hV
  have hσ : ∀ a, (σ : K →+* K) a = a := fun a ↦
    DFunLike.congr_fun (Subsingleton.elim (σ : K →+* K) (RingHom.id K)) a
  let S' : V →ₗ[K] W :=
    { toFun := S
      map_add' := S.map_add
      map_smul' := fun a x ↦ by rw [S.map_smulₛₗ, hσ, RingHom.id_apply] }
  refine ⟨S', hS, (funext fun p ↦ ?_).trans h⟩
  -- `S'` and `S` have the same underlying function
  induction p using ind with | h v hv => rw [map_mk, map_mk]; rfl

end Collineation

end Projectivization
