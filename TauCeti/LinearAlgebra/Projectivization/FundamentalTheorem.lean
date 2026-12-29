/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Ring.Hom -- for RingEquiv.instSubsingleton
public import TauCeti.LinearAlgebra.Projectivization.Collineation
public import TauCeti.LinearAlgebra.Projectivization.MapEq
import TauCeti.LinearAlgebra.Dimension.ProperSubspace
import TauCeti.LinearAlgebra.LinearIndependent.Triple
import TauCeti.LinearAlgebra.Span.Basic

/-!
# The fundamental theorem of projective geometry

Let `K` and `L` be division rings, `V` a `K`-vector space of rank at least three and `W` an
`L`-vector space. This file proves that every map
`f : Projectivization K V → Projectivization L W` preserving lines
(`Projectivization.PreservesLines`) is induced by an injective semilinear map `S : V → W` over a
ring homomorphism `σ : K →+* L` (`Projectivization.PreservesLines.exists_semilinearMap_map_eq`).
When `f` is surjective, `σ : K ≃+* L` is a ring isomorphism and `S` is bijective
(`Projectivization.PreservesLines.exists_map_eq`).

* When `L` is a field, `σ` is determined by `f`
  (`Projectivization.PreservesLines.existsUnique_ringEquiv`), and `S` is determined up to a
  nonzero scalar (`Projectivization.map_eq_map_iff`). Over a noncommutative `L`, `σ` is determined
  only up to an inner automorphism (`Projectivization.exists_smul_eq_of_map_eq_map`).
* When `L = K` and `K` has no ring automorphism other than the identity, as for `ℝ`, the map `S` is
  linear (`Projectivization.PreservesLines.exists_linearMap_map_eq`).

Conversely, maps induced by injective semilinear maps over a surjective scalar homomorphism
preserve lines (`Projectivization.preservesLines_map`). The rank hypothesis cannot be dropped:
`ℙ ℝ ℝ²` has a single line, so every bijection of it preserves lines, but a bijection fixing three
points and moving a fourth is not induced by a linear map, because a linear map fixing three
distinct points of `ℙ ℝ ℝ²` is a scalar.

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

/-- A map pointwise spanning the same lines as an `IsLineMap` is itself an `IsLineMap`. -/
private lemma IsLineMap.of_span_singleton_eq (hg : IsLineMap K L g) {g' : V → W}
    (h : ∀ x, L ∙ g' x = L ∙ g x) : IsLineMap K L g' where
  eq_zero_iff x := by
    rw [← span_singleton_eq_bot (R := L), h x, span_singleton_eq_bot, hg.eq_zero_iff]
  mem_span_pair_iff x y z hx hy := by
    rw [hg.mem_span_pair_iff x y z hx hy, ← span_singleton_le_iff_mem,
      ← span_singleton_le_iff_mem, h z, span_insert, span_insert, h x, h y]

/-- An `IsLineMap` sends every scalar multiple of `x` into the line of `g x`. -/
private lemma IsLineMap.smul_mem (hg : IsLineMap K L g) (a : K) (x : V) :
    g (a • x) ∈ L ∙ g x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [hg.map_zero]
  · exact (hg.mem_span_singleton_iff hx _).1 (Submodule.smul_mem _ _ (mem_span_singleton_self _))

/-- An `IsLineMap` maps linearly independent pairs to linearly independent pairs. -/
private lemma IsLineMap.linearIndependent_pair (hg : IsLineMap K L g) {x y : V}
    (hx : x ≠ 0) (hy : y ∉ K ∙ x) : LinearIndependent L ![g x, g y] :=
  (LinearIndependent.pair_iff' (hg.ne_zero hx)).2 fun e he ↦
    (hg.mem_span_singleton_iff hx y).not.1 hy (mem_span_singleton.2 ⟨e, he⟩)

/-- A nonzero vector in the line spanned by `w` spans the same line as `w`. -/
private lemma span_singleton_eq_of_mem_of_ne_zero {t w : W} (ht : t ∈ L ∙ w) (h₀ : t ≠ 0) :
    L ∙ t = L ∙ w :=
  le_antisymm ((span_singleton_le_iff_mem _ _).2 ht)
    ((span_singleton_le_iff_mem _ _).2
      (mem_of_mem_span_singleton_of_ne_zero _ (mem_span_singleton_self _) h₀ ht))

variable (L) in
open scoped Classical in
/-- For `x` outside `K ∙ v₀`, the representative `t` of the line of `g x` such that `g v₀ + t`
spans the line of `g (v₀ + x)`. -/
private noncomputable def base (g : V → W) (v₀ x : V) : W :=
  if h : ∃ t ∈ L ∙ g x, g v₀ + t ∈ L ∙ g (v₀ + x) then h.choose else 0

variable {v₀ : V}

private lemma exists_base (hg : IsLineMap K L g) (hv₀ : v₀ ≠ 0) {x : V} (hx : x ∉ K ∙ v₀) :
    ∃ t ∈ L ∙ g x, g v₀ + t ∈ L ∙ g (v₀ + x) := by
  have hx₀ : x ≠ 0 := fun h₀ ↦ hx (h₀ ▸ zero_mem _)
  obtain ⟨α, β, hαβ⟩ := mem_span_pair.1
    (hg.mem_span_pair hv₀ hx₀ (add_mem (subset_span (Set.mem_insert v₀ {x}))
      (subset_span (Set.mem_insert_of_mem v₀ (Set.mem_singleton x)))))
  have hα : α ≠ 0 := by
    rintro rfl
    rw [zero_smul, zero_add] at hαβ
    have h : v₀ + x ∈ K ∙ x := (hg.mem_span_singleton_iff hx₀ _).2 (mem_span_singleton.2 ⟨β, hαβ⟩)
    have hv₀x : v₀ ∈ K ∙ x := by simpa using sub_mem h (mem_span_singleton_self x)
    exact hx (mem_of_mem_span_singleton_of_ne_zero (K ∙ v₀) (mem_span_singleton_self v₀) hv₀ hv₀x)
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
  have hx₀' : v₀ + x ∉ K ∙ v₀ :=
    (Submodule.add_mem_iff_right _ (mem_span_singleton_self v₀)).not.2 hx
  have hxne : v₀ + x ≠ 0 := fun h₀ ↦ hx₀' (h₀ ▸ zero_mem _)
  exact hx₀' (mem_of_mem_span_singleton_of_ne_zero (K ∙ v₀) (mem_span_singleton_self v₀) hv₀
    ((hg.mem_span_singleton_iff hxne v₀).2 h'))

private lemma span_base (hg : IsLineMap K L g) (hv₀ : v₀ ≠ 0) {x : V} (hx : x ∉ K ∙ v₀) :
    L ∙ base L g v₀ x = L ∙ g x :=
  span_singleton_eq_of_mem_of_ne_zero (base_spec hg hv₀ hx).1 (base_ne_zero hg hv₀ hx)

private lemma notMem_span_singleton_image (hg : IsLineMap K L g) (hv₀ : v₀ ≠ 0) {x : V}
    (hx : x ∉ K ∙ v₀) : g x ∉ L ∙ g v₀ :=
  (hg.mem_span_singleton_iff hv₀ x).not.1 hx

private lemma span_add_base (hg : IsLineMap K L g) (hv₀ : v₀ ≠ 0) {x : V} (hx : x ∉ K ∙ v₀) :
    L ∙ (g v₀ + base L g v₀ x) = L ∙ g (v₀ + x) := by
  have hne : g v₀ + base L g v₀ x ≠ 0 := fun h ↦ by
    refine notMem_span_singleton_image hg hv₀ hx ?_
    have hgx : g v₀ ∈ L ∙ g x := by
      rw [eq_neg_of_add_eq_zero_left h]
      exact neg_mem (base_spec hg hv₀ hx).1
    exact mem_of_mem_span_singleton_of_ne_zero (L ∙ g v₀) (mem_span_singleton_self _)
      (hg.ne_zero hv₀) hgx
  exact span_singleton_eq_of_mem_of_ne_zero (base_spec hg hv₀ hx).2 hne

/-- The images under `base` of `x` and `y` keep `g v₀`, `base L g v₀ x`, and `base L g v₀ y`
linearly independent over `L`. -/
private lemma base_linearIndependent (hg : IsLineMap K L g) (hv₀ : v₀ ≠ 0) {x y : V}
    (hx : x ∉ K ∙ v₀) (hy : y ∉ span K {v₀, x}) :
    LinearIndependent L ![g v₀, base L g v₀ x, base L g v₀ y] := by
  have hyP : y ∉ K ∙ v₀ := fun h ↦ hy (span_mono (by simp) h)
  refine LinearIndependent.triple_iff_notMem_span.2 ⟨hg.ne_zero hv₀, ?_, ?_⟩
  · intro h
    refine notMem_span_singleton_image hg hv₀ hx ?_
    rw [← span_singleton_le_iff_mem, ← span_base hg hv₀ hx, span_singleton_le_iff_mem]
    exact h
  · intro h
    refine hy ?_
    rw [span_insert, span_base hg hv₀ hx, ← span_insert, ← span_singleton_le_iff_mem,
      span_base hg hv₀ hyP, span_singleton_le_iff_mem] at h
    exact (hg.mem_span_pair_iff v₀ x y hv₀ (fun h₀ ↦ hx (h₀ ▸ zero_mem _))).2 h

/-- When `v₀`, `x`, `y` are linearly independent, `g v₀ + base x + base y` spans the line of
`g (v₀ + x + y)`. -/
private lemma mem_span_add_base_add_base (hg : IsLineMap K L g) (hv₀ : v₀ ≠ 0) {x y : V}
    (hx : x ∉ K ∙ v₀) (hy : y ∉ span K {v₀, x}) :
    g (v₀ + x + y) ∈ L ∙ (g v₀ + base L g v₀ x + base L g v₀ y) := by
  have hyP : y ∉ K ∙ v₀ := fun h ↦ hy (span_mono (by simp) h)
  have hx₀ : x ≠ 0 := fun h₀ ↦ hx (h₀ ▸ zero_mem _)
  have hy₀ : y ≠ 0 := fun h₀ ↦ hyP (h₀ ▸ zero_mem _)
  -- `f [v₀ + x + y]` lies on the line through `f [v₀ + x]` and `f [y]`
  have h₁ : g (v₀ + x + y) ∈ span L {g v₀ + base L g v₀ x, base L g v₀ y} := by
    rw [span_insert, span_add_base hg hv₀ hx, span_base hg hv₀ hyP, ← span_insert]
    exact hg.mem_span_pair
      (fun h₀ ↦ (Submodule.add_mem_iff_right _ (mem_span_singleton_self v₀)).not.2 hx
        (h₀ ▸ zero_mem _))
      hy₀ (add_mem (subset_span (by simp)) (subset_span (by simp)))
  -- and on the line through `f [v₀ + y]` and `f [x]`
  have h₂ : g (v₀ + x + y) ∈ span L {g v₀ + base L g v₀ y, base L g v₀ x} := by
    rw [span_insert, span_add_base hg hv₀ hyP, span_base hg hv₀ hx, ← span_insert, add_right_comm]
    exact hg.mem_span_pair
      (fun h₀ ↦ (Submodule.add_mem_iff_right _ (mem_span_singleton_self v₀)).not.2 hyP
        (h₀ ▸ zero_mem _))
      hx₀ (add_mem (subset_span (by simp)) (subset_span (by simp)))
  obtain ⟨α, β, hαβ⟩ := mem_span_pair.1 h₁
  obtain ⟨γ, δ, hγδ⟩ := mem_span_pair.1 h₂
  have key : α • g v₀ + α • base L g v₀ x + β • base L g v₀ y =
      γ • g v₀ + δ • base L g v₀ x + γ • base L g v₀ y := by
    rw [smul_add] at hαβ hγδ
    rw [hαβ, ← hγδ]
    abel
  obtain ⟨h₁, -, h₃⟩ := (base_linearIndependent hg hv₀ hx hy).eq_of_triple key
  refine mem_span_singleton.2 ⟨α, ?_⟩
  rw [← hαβ, h₃, ← h₁]
  simp only [smul_add]

/-- `base` is additive on vectors `x`, `y` with `v₀`, `x`, `y` linearly independent. -/
private lemma base_add_of_notMem_span (hg : IsLineMap K L g) (hv₀ : v₀ ≠ 0) {x y : V}
    (hx : x ∉ K ∙ v₀) (hy : y ∉ span K {v₀, x}) :
    base L g v₀ (x + y) = base L g v₀ x + base L g v₀ y := by
  have hyP : y ∉ K ∙ v₀ := fun h ↦ hy (span_mono (by simp) h)
  have hxyP : x + y ∉ K ∙ v₀ := fun h ↦ hy (by
    simpa using sub_mem (span_mono (by simp) h) (subset_span (by simp) : x ∈ span K {v₀, x}))
  -- `base (x + y)` lies on the line through `f [x]` and `f [y]`
  have h₁ : base L g v₀ (x + y) ∈ span L {base L g v₀ x, base L g v₀ y} := by
    rw [span_insert, span_base hg hv₀ hx, span_base hg hv₀ hyP, ← span_insert]
    refine (span_singleton_le_iff_mem _ _).2 ?_ (base_spec hg hv₀ hxyP).1
    exact hg.mem_span_pair (fun h₀ ↦ hx (h₀ ▸ zero_mem _)) (fun h₀ ↦ hyP (h₀ ▸ zero_mem _))
      (add_mem (subset_span (by simp)) (subset_span (by simp)))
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
  obtain ⟨h₁, h₂, h₃⟩ := (base_linearIndependent hg hv₀ hx hy).eq_of_triple key
  rw [← hpq, ← h₂, ← h₃, h₁, one_smul, one_smul]

/-- `base` is additive on vectors `x`, `y` with `x`, `y` and `x + y` outside `K ∙ v₀`. -/
private lemma base_add (hg : IsLineMap K L g) (hV : 3 ≤ Module.rank K V)
    (hv₀ : v₀ ≠ 0) {x y : V} (hx : x ∉ K ∙ v₀) (hy : y ∉ K ∙ v₀) (hxy : x + y ∉ K ∙ v₀) :
    base L g v₀ (x + y) = base L g v₀ x + base L g v₀ y := by
  by_cases hyx : y ∈ span K {v₀, x}
  swap
  · exact base_add_of_notMem_span hg hv₀ hx hyx
  obtain ⟨z, hz⟩ := exists_notMem_span_pair_of_three_le_rank hV v₀ x
  have hle : ∀ u ∈ span K {v₀, x}, span K {v₀, u} ≤ span K {v₀, x} := fun u hu ↦
    span_le.2 (Set.insert_subset (subset_span (by simp)) (Set.singleton_subset_iff.2 hu))
  have e₁ := base_add_of_notMem_span hg hv₀ hxy (y := z) fun h ↦
    hz (hle _ (add_mem (subset_span (by simp)) hyx) h)
  have e₂ := base_add_of_notMem_span hg hv₀ hx (y := y + z) fun h ↦
    hz (by convert sub_mem h hyx using 1; abel)
  have e₃ := base_add_of_notMem_span hg hv₀ hy (y := z) fun h ↦ hz (hle _ hyx h)
  rw [add_assoc, e₂, e₃] at e₁
  rw [← add_assoc] at e₁
  exact (add_right_cancel e₁).symm

/-- The differences `base (x + z) - base z` do not depend on `z` when consecutive choices differ
by a vector outside `K ∙ v₀`. -/
private lemma base_sub_base_eq_of_sub (hg : IsLineMap K L g)
    (hV : 3 ≤ Module.rank K V) (hv₀ : v₀ ≠ 0) {x z z' : V}
    (hz : z ∉ K ∙ v₀) (hxz : x + z ∉ K ∙ v₀) (hz' : z' ∉ K ∙ v₀) (hxz' : x + z' ∉ K ∙ v₀)
    (hzz' : z - z' ∉ K ∙ v₀) :
    base L g v₀ (x + z) - base L g v₀ z = base L g v₀ (x + z') - base L g v₀ z' := by
  have e₁ := base_add hg hV hv₀ hxz' hzz' (by rwa [add_add_sub_cancel])
  have e₂ := base_add hg hV hv₀ hz' hzz' (by rwa [add_sub_cancel])
  rw [add_add_sub_cancel] at e₁
  rw [add_sub_cancel] at e₂
  rw [e₁, e₂, add_sub_add_right_eq_sub]

private lemma base_sub_base_eq (hg : IsLineMap K L g) (hV : 3 ≤ Module.rank K V)
    (hv₀ : v₀ ≠ 0) {x z z' : V} (hz : z ∉ K ∙ v₀) (hxz : x + z ∉ K ∙ v₀) (hz' : z' ∉ K ∙ v₀)
    (hxz' : x + z' ∉ K ∙ v₀) :
    base L g v₀ (x + z) - base L g v₀ z = base L g v₀ (x + z') - base L g v₀ z' := by
  by_cases hzz' : z - z' ∈ K ∙ v₀
  swap
  · exact base_sub_base_eq_of_sub hg hV hv₀ hz hxz hz' hxz' hzz'
  obtain ⟨u, hu, hxu, hzu⟩ :=
    exists_notMem_span_singleton_and_add_of_three_le_rank hV v₀ x (-z)
  have hzu' : z - u ∉ K ∙ v₀ := fun h ↦ hzu (by
    convert neg_mem h using 1
    abel)
  have huz' : u - z' ∉ K ∙ v₀ := fun h ↦ hzu (by
    convert sub_mem h hzz' using 1
    abel)
  rw [base_sub_base_eq_of_sub hg hV hv₀ hz hxz hu hxu hzu',
    base_sub_base_eq_of_sub hg hV hv₀ hu hxu hz' hxz' huz']

variable (K L) in
open scoped Classical in
/-- The additive map with `liftMap x` spanning the line of `g x`: it agrees with `base` outside
`K ∙ v₀`, and is extended to `K ∙ v₀` by additivity. -/
private noncomputable def liftMap (g : V → W) (v₀ x : V) : W :=
  if h : ∃ z, z ∉ K ∙ v₀ ∧ x + z ∉ K ∙ v₀ then
    base L g v₀ (x + h.choose) - base L g v₀ h.choose
  else 0

private lemma liftMap_eq (hg : IsLineMap K L g) (hV : 3 ≤ Module.rank K V)
    (hv₀ : v₀ ≠ 0) {x z : V} (hz : z ∉ K ∙ v₀) (hxz : x + z ∉ K ∙ v₀) :
    liftMap K L g v₀ x = base L g v₀ (x + z) - base L g v₀ z := by
  have h : ∃ z, z ∉ K ∙ v₀ ∧ x + z ∉ K ∙ v₀ := ⟨z, hz, hxz⟩
  simp only [liftMap, h, ↓reduceDIte]
  exact base_sub_base_eq hg hV hv₀ h.choose_spec.1 h.choose_spec.2 hz hxz

private lemma liftMap_eq_base (hg : IsLineMap K L g) (hV : 3 ≤ Module.rank K V)
    (hv₀ : v₀ ≠ 0) {x : V} (hx : x ∉ K ∙ v₀) : liftMap K L g v₀ x = base L g v₀ x := by
  obtain ⟨z, hz, hxz, -⟩ := exists_notMem_span_singleton_and_add_of_three_le_rank hV v₀ x 0
  rw [liftMap_eq hg hV hv₀ hz hxz, base_add hg hV hv₀ hx hz hxz, add_sub_cancel_right]

private lemma liftMap_add (hg : IsLineMap K L g) (hV : 3 ≤ Module.rank K V)
    (hv₀ : v₀ ≠ 0) (x y : V) :
    liftMap K L g v₀ (x + y) = liftMap K L g v₀ x + liftMap K L g v₀ y := by
  obtain ⟨z, hz, hxz, hxyz⟩ :=
    exists_notMem_span_singleton_and_add_of_three_le_rank hV v₀ x (x + y)
  have hyxz : y + (x + z) = x + y + z := by abel
  rw [liftMap_eq hg hV hv₀ hz hxyz, liftMap_eq hg hV hv₀ hz hxz,
    liftMap_eq hg hV hv₀ hxz (by rwa [hyxz]), hyxz]
  abel

private lemma liftMap_zero (hg : IsLineMap K L g) (hV : 3 ≤ Module.rank K V)
    (hv₀ : v₀ ≠ 0) : liftMap K L g v₀ 0 = 0 := by
  have h := liftMap_add hg hV hv₀ 0 0
  rw [add_zero] at h
  exact left_eq_add.1 h

/-- On `K ∙ v₀`, `liftMap x` lies on the line of `g x` and is nonzero when `x` is. -/
private lemma liftMap_mem_of_mem (hg : IsLineMap K L g) (hV : 3 ≤ Module.rank K V)
    (hv₀ : v₀ ≠ 0) {x : V} (hx : x ∈ K ∙ v₀) (hx₀ : x ≠ 0) :
    liftMap K L g v₀ x ∈ L ∙ g x ∧ liftMap K L g v₀ x ≠ 0 := by
  obtain ⟨z₁, hz₁⟩ := exists_notMem_span_pair_of_three_le_rank hV v₀ v₀
  rw [Set.pair_eq_singleton] at hz₁
  obtain ⟨z₂, hz₂⟩ := exists_notMem_span_pair_of_three_le_rank hV v₀ z₁
  have hz₂P : z₂ ∉ K ∙ v₀ := fun h ↦ hz₂ (span_mono (by simp) h)
  have hxz : ∀ {z}, z ∉ K ∙ v₀ → x + z ∉ K ∙ v₀ := fun hz ↦ by
    rwa [Submodule.add_mem_iff_right _ hx]
  have hKx : K ∙ x ≤ K ∙ v₀ := (span_singleton_le_iff_mem _ _).2 hx
  -- `liftMap x` lies in the span of `g x` and `g z` for each admissible `z`
  have hmem : ∀ {z}, z ∉ K ∙ v₀ → liftMap K L g v₀ x ∈ span L {g x, g z} := fun {z} hz ↦ by
    rw [liftMap_eq hg hV hv₀ hz (hxz hz)]
    have hz₀ : z ≠ 0 := fun h₀ ↦ hz (h₀ ▸ zero_mem _)
    refine sub_mem ((span_singleton_le_iff_mem _ _).2 ?_ (base_spec hg hv₀ (hxz hz)).1)
      ((span_singleton_le_iff_mem _ _).2 (subset_span (by simp)) (base_spec hg hv₀ hz).1)
    exact hg.mem_span_pair hx₀ hz₀ (add_mem (subset_span (by simp)) (subset_span (by simp)))
  have hz₁x : z₁ ∉ K ∙ x := fun h ↦ hz₁ (hKx h)
  have hgz₂ : g z₂ ∉ span L {g x, g z₁} := fun h ↦ hz₂ (by
    have hle : span K {x, z₁} ≤ span K {v₀, z₁} :=
      span_le.2 (Set.pair_subset (hKx.trans (span_mono (by simp)) (mem_span_singleton_self x))
        (subset_span (Set.mem_insert_of_mem v₀ (Set.mem_singleton z₁))))
    exact hle ((hg.mem_span_pair_iff x z₁ z₂ hx₀ (fun h₀ ↦ hz₁ (h₀ ▸ zero_mem _))).2 h))
  refine ⟨?_, fun h ↦ ?_⟩
  · by_contra hu
    have h₁ : g z₂ ∈ span L {liftMap K L g v₀ x, g x} :=
      mem_span_insert_exchange (Set.pair_comm (g x) (g z₂) ▸ hmem hz₂P) hu
    exact hgz₂ (span_le.2 (Set.pair_subset (hmem hz₁) (subset_span (Set.mem_insert _ _))) h₁)
  -- if `liftMap x = 0` then `f [x + z₁] = f [z₁]`, so `x` lies on the line of `z₁`
  rw [liftMap_eq hg hV hv₀ hz₁ (hxz hz₁), sub_eq_zero] at h
  have hspan := span_base hg hv₀ (hxz hz₁)
  rw [h, span_base hg hv₀ hz₁] at hspan
  have hz₁₀ : z₁ ≠ 0 := fun h₀ ↦ hz₁ (h₀ ▸ zero_mem _)
  have h' : x + z₁ ∈ K ∙ z₁ := (hg.mem_span_singleton_iff hz₁₀ _).2
    (hspan ▸ mem_span_singleton_self _)
  have hx' : x ∈ K ∙ z₁ := by simpa using sub_mem h' (mem_span_singleton_self z₁)
  exact hz₁x (mem_of_mem_span_singleton_of_ne_zero (K ∙ x) (mem_span_singleton_self x) hx₀ hx')

/-- `liftMap x` spans the line of `g x`. -/
private lemma span_liftMap (hg : IsLineMap K L g) (hV : 3 ≤ Module.rank K V)
    (hv₀ : v₀ ≠ 0) (x : V) : L ∙ liftMap K L g v₀ x = L ∙ g x := by
  by_cases hx₀ : x = 0
  · rw [hx₀, liftMap_zero hg hV hv₀, hg.map_zero]
  by_cases hx : x ∈ K ∙ v₀
  · obtain ⟨h₁, h₂⟩ := liftMap_mem_of_mem hg hV hv₀ hx hx₀
    exact span_singleton_eq_of_mem_of_ne_zero h₁ h₂
  · rw [liftMap_eq_base hg hV hv₀ hx, span_base hg hv₀ hx]

private lemma isLineMap_liftMap (hg : IsLineMap K L g) (hV : 3 ≤ Module.rank K V)
    (hv₀ : v₀ ≠ 0) : IsLineMap K L (liftMap K L g v₀) :=
  hg.of_span_singleton_eq (span_liftMap hg hV hv₀)

/-- If `liftMap` scales `x` and `y` by `c` and `d` along `a`, with `x ≠ 0` and `y ∉ K ∙ x`, then
`c = d`. -/
private lemma eq_of_liftMap_smul (hg : IsLineMap K L g) (hV : 3 ≤ Module.rank K V)
    (hv₀ : v₀ ≠ 0) {x y : V} (hx : x ≠ 0) (hy : y ∉ K ∙ x) {a : K} {c d : L}
    (hc : liftMap K L g v₀ (a • x) = c • liftMap K L g v₀ x)
    (hd : liftMap K L g v₀ (a • y) = d • liftMap K L g v₀ y) : c = d := by
  have hl := isLineMap_liftMap hg hV hv₀
  obtain ⟨e, he⟩ := mem_span_singleton.1 (hl.smul_mem a (x + y))
  rw [liftMap_add hg hV hv₀, smul_add, smul_add, liftMap_add hg hV hv₀, hc, hd] at he
  have hxy : LinearIndependent L ![liftMap K L g v₀ x, liftMap K L g v₀ y] :=
    hl.linearIndependent_pair hx hy
  obtain ⟨h₁, h₂⟩ := hxy.eq_of_pair he
  exact h₁.symm.trans h₂

/-- The scalar by which `liftMap` multiplies along `a` at `v₀`. -/
private noncomputable def scal (hg : IsLineMap K L g) (hV : 3 ≤ Module.rank K V)
    (hv₀ : v₀ ≠ 0) (a : K) : L :=
  LinearEquiv.coord L W (liftMap K L g v₀ v₀) ((isLineMap_liftMap hg hV hv₀).ne_zero hv₀)
    ⟨liftMap K L g v₀ (a • v₀), (isLineMap_liftMap hg hV hv₀).smul_mem a v₀⟩

private lemma liftMap_smul_self (hg : IsLineMap K L g) (hV : 3 ≤ Module.rank K V)
    (hv₀ : v₀ ≠ 0) (a : K) :
    liftMap K L g v₀ (a • v₀) = scal hg hV hv₀ a • liftMap K L g v₀ v₀ :=
  (LinearEquiv.coord_apply_smul L W _ ((isLineMap_liftMap hg hV hv₀).ne_zero hv₀)
    ⟨liftMap K L g v₀ (a • v₀), (isLineMap_liftMap hg hV hv₀).smul_mem a v₀⟩).symm

private lemma liftMap_smul (hg : IsLineMap K L g) (hV : 3 ≤ Module.rank K V)
    (hv₀ : v₀ ≠ 0) (a : K) (x : V) :
    liftMap K L g v₀ (a • x) = scal hg hV hv₀ a • liftMap K L g v₀ x := by
  have hex : ∀ y, ∃ c : L, liftMap K L g v₀ (a • y) = c • liftMap K L g v₀ y := fun y ↦ by
    obtain ⟨c, hc⟩ := mem_span_singleton.1 ((isLineMap_liftMap hg hV hv₀).smul_mem a y)
    exact ⟨c, hc.symm⟩
  by_cases hx₀ : x = 0
  · rw [hx₀, smul_zero, liftMap_zero hg hV hv₀, smul_zero]
  obtain ⟨c, hc⟩ := hex x
  rw [hc]
  congr 1
  have hself := liftMap_smul_self hg hV hv₀ a
  by_cases hx : x ∈ K ∙ v₀
  · -- compare both `x` and `v₀` with a vector `z` off the line `K ∙ v₀`
    obtain ⟨z, hz⟩ := exists_notMem_span_pair_of_three_le_rank hV v₀ v₀
    rw [Set.pair_eq_singleton] at hz
    obtain ⟨d, hd⟩ := hex z
    have hzx : z ∉ K ∙ x := fun h ↦ hz ((span_singleton_le_iff_mem _ _).2 hx h)
    rw [eq_of_liftMap_smul hg hV hv₀ hx₀ hzx hc hd, eq_of_liftMap_smul hg hV hv₀ hv₀ hz hself hd]
  · exact (eq_of_liftMap_smul hg hV hv₀ hv₀ hx hself hc).symm

/-- A map of vectors vanishing exactly at zero and preserving and reflecting membership in spans
of two nonzero vectors, on a space of rank at least three, is pointwise proportional to a
semilinear map. -/
private lemma IsLineMap.exists_semilinearMap (hg : IsLineMap K L g)
    (hV : 3 ≤ Module.rank K V) :
    ∃ (σ : K →+* L) (S : V →ₛₗ[σ] W), ∀ x, L ∙ S x = L ∙ g x := by
  obtain ⟨v₀, hv₀⟩ := rank_pos_iff_exists_ne_zero.mp (lt_of_lt_of_le (by norm_num) hV)
  have hl₀ := (isLineMap_liftMap hg hV hv₀).ne_zero hv₀
  have hinj := smul_left_injective L hl₀
  have hs := liftMap_smul_self hg hV hv₀
  let σ : K →+* L :=
    { toFun := scal hg hV hv₀
      map_one' := hinj (by dsimp only; rw [← hs, one_smul, one_smul])
      map_mul' a b := hinj (by
        dsimp only
        rw [← hs, mul_smul, mul_smul, liftMap_smul hg hV hv₀, hs])
      map_zero' := hinj (by dsimp only; rw [← hs, zero_smul, zero_smul, liftMap_zero hg hV hv₀])
      map_add' a b := hinj (by
        dsimp only
        rw [← hs, add_smul, add_smul, liftMap_add hg hV hv₀, hs, hs]) }
  exact ⟨σ,
    { toFun := liftMap K L g v₀
      map_add' := liftMap_add hg hV hv₀
      map_smul' := liftMap_smul hg hV hv₀ },
    span_liftMap hg hV hv₀⟩

/-- If every line of `W` is the line of some `g u`, then the ring homomorphism of a semilinear map
pointwise proportional to `g` is surjective. -/
private lemma IsLineMap.ringHom_surjective (hg : IsLineMap K L g)
    (hV : 3 ≤ Module.rank K V) {σ : K →+* L} {S : V →ₛₗ[σ] W}
    (hS : ∀ x, L ∙ S x = L ∙ g x) (hgs : ∀ w : W, w ≠ 0 → ∃ u, L ∙ g u = L ∙ w) :
    Function.Surjective σ := by
  have hSl := hg.of_span_singleton_eq hS
  intro c
  obtain ⟨v, hv₀⟩ := rank_pos_iff_exists_ne_zero.mp (lt_of_lt_of_le (by norm_num) hV)
  obtain ⟨z, hz⟩ := exists_notMem_span_pair_of_three_le_rank hV v v
  rw [Set.pair_eq_singleton] at hz
  have hz₀ : z ≠ 0 := fun h₀ ↦ hz (h₀ ▸ zero_mem _)
  have hvz : LinearIndependent L ![S v, S z] := hSl.linearIndependent_pair hv₀ hz
  -- the line of `S v + c • S z` is the line of some `S u`
  have hw₀ : S v + c • S z ≠ 0 := fun h ↦ one_ne_zero
    (hvz.eq_zero_of_pair (s := 1) (t := c) (by rwa [one_smul])).1
  obtain ⟨u, hu⟩ := hgs _ hw₀
  rw [← hS] at hu
  obtain ⟨m, hm⟩ := Submodule.span_singleton_eq_span_singleton.mp hu.symm
  rw [Units.smul_def] at hm
  -- so `u` lies in the span of `v` and `z`
  have hu' : u ∈ span K {v, z} := (hSl.mem_span_pair_iff v z u hv₀ hz₀).2 <| by
    rw [← hm]
    exact Submodule.smul_mem _ (m : L) (Submodule.mem_span_pair.2 ⟨1, c, by rw [one_smul]⟩)
  obtain ⟨α, β, rfl⟩ := Submodule.mem_span_pair.1 hu'
  rw [smul_add, smul_smul, map_add, map_smulₛₗ, map_smulₛₗ] at hm
  obtain ⟨h₁, h₂⟩ := hvz.eq_of_pair hm
  refine ⟨α⁻¹ * β, ?_⟩
  rw [map_mul, map_inv₀, ← h₁, ← h₂, inv_mul_cancel_left₀ m.ne_zero]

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

/-- **The fundamental theorem of projective geometry (injective form).** A line-preserving map
`f : Projectivization K V → Projectivization L W`, with `V` of rank at least three, is induced by
an injective semilinear map over a ring homomorphism `σ : K →+* L`. -/
theorem PreservesLines.exists_semilinearMap_map_eq (hf : PreservesLines f)
    (hV : 3 ≤ Module.rank K V) :
    ∃ (σ : K →+* L) (S : V →ₛₗ[σ] W) (hS : Function.Injective S), map S hS = f := by
  have hg := isLineMap_repMap hf
  obtain ⟨σ, S, hS⟩ := hg.exists_semilinearMap hV
  have hSl := hg.of_span_singleton_eq hS
  have hSi : Function.Injective S :=
    (injective_iff_map_eq_zero S).2 fun x hx ↦ (hSl.eq_zero_iff x).1 hx
  refine ⟨σ, S, hSi, funext fun p ↦ ?_⟩
  induction p using ind with | h v hv =>
  rw [map_mk]
  apply submodule_injective
  rw [submodule_mk, ← span_repMap hv]
  exact hS v

/-- **The fundamental theorem of projective geometry.** A surjective line-preserving map
`f : Projectivization K V → Projectivization L W`, with `V` of rank at least three, is induced by a
bijective semilinear map over a ring isomorphism `σ : K ≃+* L`. -/
theorem PreservesLines.exists_map_eq (hf : PreservesLines f) (hsurj : Function.Surjective f)
    (hV : 3 ≤ Module.rank K V) :
    ∃ (σ : K ≃+* L) (S : V →ₛₗ[(σ : K →+* L)] W) (hS : Function.Bijective S),
      map S hS.injective = f := by
  obtain ⟨σ, S, hSi, hmap⟩ := hf.exists_semilinearMap_map_eq hV
  have hS : ∀ x, L ∙ S x = L ∙ repMap f x := fun x ↦ by
    by_cases hx : x = 0
    · simp [hx, repMap]
    · have h := congrArg Projectivization.submodule (congrFun hmap (mk K x hx))
      simpa [map_mk, submodule_mk, span_repMap hx] using h
  have hg := isLineMap_repMap hf
  have hgs : ∀ w : W, w ≠ 0 → ∃ u, L ∙ repMap f u = L ∙ w := fun w hw ↦ by
    obtain ⟨p, hp⟩ := hsurj (mk L w hw)
    refine ⟨p.rep, ?_⟩
    rw [span_repMap p.rep_ne_zero, mk_rep, hp, submodule_mk]
  have hσ := hg.ringHom_surjective hV hS hgs
  obtain ⟨σ', rfl⟩ : ∃ σ' : K ≃+* L, (σ' : K →+* L) = σ :=
    ⟨RingEquiv.ofBijective σ ⟨σ.injective, hσ⟩, RingHom.ext fun _ ↦ rfl⟩
  have hSs : Function.Surjective S := fun w ↦ by
    rcases eq_or_ne w 0 with rfl | hw
    · exact ⟨0, map_zero S⟩
    · refine (submodule_mk_le_iff hw).1 ((mem_range_map_iff (f := S) hSi _).1 ?_)
      rw [hmap]
      exact hsurj (mk L w hw)
  exact ⟨σ', S, ⟨hSi, hSs⟩, hmap⟩

/-- **The fundamental theorem of projective geometry, with uniqueness of the ring isomorphism.**
When `L` is a field, the ring isomorphism `σ` of a bijective semilinear map inducing a surjective
line-preserving map `f`, with `V` of rank at least three, is unique. -/
theorem PreservesLines.existsUnique_ringEquiv {K L V W : Type*} [DivisionRing K] [Field L]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module L W]
    {f : Projectivization K V → Projectivization L W} (hf : PreservesLines f)
    (hsurj : Function.Surjective f) (hV : 3 ≤ Module.rank K V) :
    ∃! σ : K ≃+* L, ∃ (S : V →ₛₗ[(σ : K →+* L)] W) (hS : Function.Bijective S),
      map S hS.injective = f := by
  obtain ⟨σ, S, hS, h⟩ := hf.exists_map_eq hsurj hV
  refine ⟨σ, ⟨S, hS, h⟩, fun σ' ⟨S', hS', h'⟩ ↦ ?_⟩
  have hV' : 1 < Module.rank K V := lt_of_lt_of_le (by norm_num) hV
  have hσ := ringHom_eq_of_map_eq_map hV' hS'.injective hS.injective (h'.trans h.symm)
  exact RingEquiv.toRingHom_injective hσ

/-- **The fundamental theorem of projective geometry over `ℝ`.** When `K` has no ring
automorphism other than the identity, as for `K = ℝ`, a surjective line-preserving map
`f : Projectivization K V → Projectivization K W`, with `V` of rank at least three, is induced by a
bijective linear map. -/
theorem PreservesLines.exists_linearMap_map_eq {K V W : Type*} [DivisionRing K]
    [Subsingleton (K ≃+* K)] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {f : Projectivization K V → Projectivization K W} (hf : PreservesLines f)
    (hsurj : Function.Surjective f) (hV : 3 ≤ Module.rank K V) :
    ∃ (S : V →ₗ[K] W) (hS : Function.Bijective S), map S hS.injective = f := by
  obtain ⟨σ, S, hS, h⟩ := hf.exists_map_eq hsurj hV
  have hσ : (σ : K →+* K) = RingHom.id K := by
    rw [Subsingleton.elim σ (RingEquiv.refl K), RingEquiv.toRingHom_refl]
  generalize (σ : K →+* K) = τ at S hS h hσ
  subst hσ
  exact ⟨S, hS, h⟩

end Collineation

end Projectivization
