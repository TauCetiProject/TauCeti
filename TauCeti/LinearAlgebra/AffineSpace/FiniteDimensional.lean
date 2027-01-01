/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.LinearAlgebra.AffineSpace.Independent
import TauCeti.LinearAlgebra.Dimension.Submodule

/-!
# Finite-dimensional affine spans and bases

Adding one or two points to an affine subspace preserves properness when its
codimension exceeds the number of added points. The ambient affine space is over
an arbitrary division ring; no topology is needed. An affine subspace whose direction has
dimension one is the line `AffineSubspace.mk' p (k ∙ v)` through a point `p` in a nonzero
direction `v` (`AffineSubspace.exists_eq_mk'_span_singleton`), whose points are the points
`t • v +ᵥ p` (`AffineSubspace.mem_mk'_span_singleton_iff`), each for a single parameter `t`
(`TauCeti.smul_vadd_left_injective`). A set is contained in a line if and only if any three of its
points are (`TauCeti.collinear_iff_forall_triple`). For a nontrivial ring `K` that is an algebra
over a field `k`, the line of `ι → K` spanned by a line of `ι → k` has no further points with
coordinates in `k` (`AffineSubspace.algebraMap_comp_mem_mk'_span_singleton_iff`), so distinct lines
of `ι → k` span distinct lines of `ι → K`
(`AffineSubspace.mk'_span_singleton_eq_of_algebraMap_comp_eq`).

Adding a point outside its affine span to a nonempty set with a finite-dimensional vector span
raises the dimension of the vector span by exactly one
(`Set.Nonempty.finrank_vectorSpan_insert_of_notMem_affineSpan`). For a set of vectors whose affine
span does not contain `0`, this says that the linear span has one more dimension than the affine
span (`Set.Nonempty.finrank_span_eq_finrank_vectorSpan_add_one`). Both hold without finiteness for
the dimension as a cardinal (`Set.Nonempty.rank_vectorSpan_insert_of_notMem_affineSpan` and
`Set.Nonempty.rank_span_eq_rank_vectorSpan_add_one`).

`TauCeti.exists_affineBasis_range_eq_insert` extends a translated affine basis of the kernel of a
linear functional by a transverse point to an affine basis of the ambient space.

Adapted from `Mei/Geometry/Affine/Generic.lean` at commit
`7f1e4c7714fb020473694755ad8748c8f15d0e7f` (Apache 2.0).
Source: https://github.com/yuma-mizuno-lean/Mei/blob/7f1e4c7714fb020473694755ad8748c8f15d0e7f/Mei/Geometry/Affine/Generic.lean

`Set.Nonempty.finrank_span_eq_finrank_vectorSpan_add_one` is adapted from
`finrank_vectorSpan_add_one` in `EnumerativeCombinatorics/Poset/Eulerian/FlagHSpan.lean` of
AxiomMath/EnumerativeCombinatorics (Apache 2.0, by Colin Defant) at commit
`21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, where the set lies in a hyperplane `φ = 1` of a
finite-dimensional space.
Source: https://github.com/AxiomMath/EnumerativeCombinatorics
-/

public section

open Set
open scoped Affine

namespace AffineSubspace

variable {k V P : Type*} [DivisionRing k] [AddCommGroup V] [Module k V] [AffineSpace V P]

/-- Adding one point to a subspace of codimension at least two still gives a
proper affine subspace. -/
theorem affineSpan_insert_ne_top_of_finrank (S : AffineSubspace k P)
    (hS : Module.finrank k S.direction + 1 < Module.finrank k V) (x : P) :
    affineSpan k (insert x (S : Set P)) ≠ ⊤ := by
  intro htop
  have hle := finrank_vectorSpan_insert_le S x
  rw [← direction_affineSpan, htop, direction_top, finrank_top] at hle
  exact (not_le_of_gt hS) hle

/-- Adjoining two points to a subspace of codimension at least three leaves
a proper affine subspace. The two points need not be distinct. -/
theorem affineSpan_pair_union_ne_top_of_finrank (S : AffineSubspace k P)
    (hS : Module.finrank k S.direction + 2 < Module.finrank k V) (x y : P) :
    affineSpan k ({x, y} ∪ (S : Set P)) ≠ ⊤ := by
  have hfirst := finrank_vectorSpan_insert_le S y
  have hsecond := finrank_vectorSpan_insert_le_set k (insert y (S : Set P)) x
  intro he
  have he' : affineSpan k (insert x (insert y (S : Set P))) = ⊤ := by
    simpa only [insert_union, singleton_union] using he
  rw [← direction_affineSpan, he', direction_top, finrank_top] at hsecond
  omega

/-- An affine subspace whose direction has dimension one is a line: the affine subspace through
one of its points whose direction is spanned by a nonzero vector. -/
theorem exists_eq_mk'_span_singleton {s : AffineSubspace k P}
    (hs : Module.finrank k s.direction = 1) : ∃ (p : P) (v : V), v ≠ 0 ∧ s = mk' p (k ∙ v) := by
  have hne : s.direction ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hs
    exact zero_ne_one hs
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨p, hp⟩ := (nonempty_iff_ne_bot s).2 fun h ↦ hne (h ▸ direction_bot k V P)
  exact ⟨p, v, hv0, by rw [← eq_span_singleton_of_mem_of_finrank_eq_one hs hv hv0, mk'_eq hp]⟩

end AffineSubspace

namespace AffineSubspace

section Ring

variable {k V P : Type*} [Ring k] [AddCommGroup V] [Module k V] [AffineSpace V P]

/-- The points of the line `mk' p (k ∙ v)` are the points `t • v +ᵥ p`. -/
theorem mem_mk'_span_singleton_iff {p q : P} {v : V} :
    q ∈ mk' p (k ∙ v) ↔ ∃ t : k, t • v +ᵥ p = q := by
  rw [mem_mk', Submodule.mem_span_singleton]
  exact exists_congr fun t ↦ by rw [eq_comm, ← eq_vadd_iff_vsub_eq, eq_comm]

end Ring

variable {k K ι : Type*} [Field k] [Ring K] [Nontrivial K] [Algebra k K]

/-- Let `K` be a nontrivial ring that is an algebra over a field `k`. A point `x` of `ι → k` lies on
the line through `p` in the direction `v` exactly when its image in `ι → K` lies on the line over
`K` through the image of `p` in the direction of the image of `v`. So the line over `K` spanned by
a line over `k` contains no further points with coordinates in `k`. -/
theorem algebraMap_comp_mem_mk'_span_singleton_iff {p v x : ι → k} :
    algebraMap k K ∘ x ∈ mk' (algebraMap k K ∘ p) (K ∙ (algebraMap k K ∘ v)) ↔
      x ∈ mk' p (k ∙ v) := by
  simp only [mem_mk'_span_singleton_iff, vadd_eq_add]
  refine ⟨fun ⟨t, ht⟩ ↦ ?_, fun ⟨s, hs⟩ ↦ ⟨algebraMap k K s, by
    subst hs
    ext
    simp [Algebra.smul_def]⟩⟩
  -- Applying a `k`-linear form `ℓ : K → k` with `ℓ 1 = 1` to the coordinates of `ht` gives a
  -- parameter in `k`.
  obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_eq_one k (one_ne_zero (α := K))
  refine ⟨ℓ t, funext fun i ↦ ?_⟩
  have hti : v i • t + p i • 1 = algebraMap k K (x i) := by
    simpa [Algebra.smul_def, Algebra.commutes] using congrFun ht i
  simpa [hℓ, Algebra.algebraMap_eq_smul_one, mul_comm] using congrArg ℓ hti

/-- Let `K` be a nontrivial ring that is an algebra over a field `k`. Distinct lines of `ι → k`
span distinct lines of `ι → K`: if the lines over `K` through the images of `p` and `q` in the
directions of the images of `v` and `w` agree, then so do the lines over `k` through `p` and `q`
in the directions `v` and `w`. -/
theorem mk'_span_singleton_eq_of_algebraMap_comp_eq {p q v w : ι → k}
    (h : mk' (algebraMap k K ∘ p) (K ∙ (algebraMap k K ∘ v)) =
      mk' (algebraMap k K ∘ q) (K ∙ (algebraMap k K ∘ w))) :
    mk' p (k ∙ v) = mk' q (k ∙ w) :=
  SetLike.ext fun _ ↦ by
    rw [← algebraMap_comp_mem_mk'_span_singleton_iff (K := K), h,
      algebraMap_comp_mem_mk'_span_singleton_iff]

end AffineSubspace

section Insert

variable {k V P : Type*} [DivisionRing k] [AddCommGroup V] [Module k V] [AffineSpace V P]

/-- Adding a point outside its affine span to a nonempty set raises the dimension of the vector
span, as a cardinal, by exactly one. -/
theorem Set.Nonempty.rank_vectorSpan_insert_of_notMem_affineSpan {s : Set P} (hs : s.Nonempty)
    {p : P} (hp : p ∉ _root_.affineSpan k s) :
    Module.rank k (vectorSpan k (insert p s)) = Module.rank k (vectorSpan k s) + 1 := by
  obtain ⟨q, hq⟩ := hs
  have hq' : q ∈ _root_.affineSpan k s := _root_.subset_affineSpan k s hq
  have hv : p -ᵥ q ∉ vectorSpan k s := by
    rwa [← direction_affineSpan, AffineSubspace.vsub_right_mem_direction_iff_mem hq']
  rw [← TauCeti.rank_sup_span_singleton_eq_add_one hv, sup_comm,
    ← direction_affineSpan k (insert p s), ← affineSpan_insert_affineSpan,
    AffineSubspace.direction_affineSpan_insert hq', direction_affineSpan]

/-- Adding a point outside its affine span to a nonempty set with a finite-dimensional vector span
raises the dimension of the vector span by exactly one. -/
theorem Set.Nonempty.finrank_vectorSpan_insert_of_notMem_affineSpan {s : Set P} (hs : s.Nonempty)
    [FiniteDimensional k (vectorSpan k s)] {p : P} (hp : p ∉ _root_.affineSpan k s) :
    Module.finrank k (vectorSpan k (insert p s)) = Module.finrank k (vectorSpan k s) + 1 := by
  apply Module.finrank_eq_of_rank_eq
  rw [hs.rank_vectorSpan_insert_of_notMem_affineSpan hp, ← Module.finrank_eq_rank,
    Nat.cast_add_one]

/-- If the affine span of a nonempty set of vectors does not contain `0`, for example because a
linear functional takes the value `1` on the set, then the linear span of the set has one more
dimension, as a cardinal, than its affine span. -/
theorem Set.Nonempty.rank_span_eq_rank_vectorSpan_add_one {s : Set V} (hs : s.Nonempty)
    (h₀ : (0 : V) ∉ _root_.affineSpan k s) :
    Module.rank k (Submodule.span k s) = Module.rank k (vectorSpan k s) + 1 := by
  rw [← hs.rank_vectorSpan_insert_of_notMem_affineSpan h₀, ← direction_affineSpan k (insert 0 s),
    affineSpan_insert_zero, Submodule.toAffineSubspace_direction]

/-- If the affine span of a nonempty set of vectors does not contain `0`, for example because a
linear functional takes the value `1` on the set, then the linear span of the set has one more
dimension than its affine span. The affine span is assumed to be finite-dimensional. -/
theorem Set.Nonempty.finrank_span_eq_finrank_vectorSpan_add_one {s : Set V} (hs : s.Nonempty)
    [FiniteDimensional k (vectorSpan k s)] (h₀ : (0 : V) ∉ _root_.affineSpan k s) :
    Module.finrank k (Submodule.span k s) = Module.finrank k (vectorSpan k s) + 1 := by
  apply Module.finrank_eq_of_rank_eq
  rw [hs.rank_span_eq_rank_vectorSpan_add_one h₀, ← Module.finrank_eq_rank, Nat.cast_add_one]

end Insert

namespace TauCeti

open Module

section Line

variable {k V P : Type*} [DivisionRing k] [AddCommGroup V] [Module k V] [AffineSpace V P]

/-- Along a nonzero direction `v`, the parametrisation `t ↦ t • v +ᵥ p` of a line is injective. -/
theorem smul_vadd_left_injective {v : V} (hv : v ≠ 0) (p : P) :
    Function.Injective fun t : k ↦ t • v +ᵥ p :=
  (vadd_right_injective p).comp (smul_left_injective k hv)

/-- A set of points is collinear if and only if any three of its points are collinear. -/
theorem collinear_iff_forall_triple {s : Set P} :
    Collinear k s ↔ ∀ p₁ ∈ s, ∀ p₂ ∈ s, ∀ p₃ ∈ s, Collinear k {p₁, p₂, p₃} := by
  refine ⟨fun h p₁ h₁ p₂ h₂ p₃ h₃ ↦ h.subset (by simp [insert_subset_iff, h₁, h₂, h₃]), fun h ↦ ?_⟩
  rcases s.subsingleton_or_nontrivial with hs | ⟨p₁, h₁, p₂, h₂, hne⟩
  · rcases hs.eq_empty_or_singleton with rfl | ⟨p, rfl⟩
    · exact collinear_empty k P
    · exact collinear_singleton k p
  refine (collinear_iff_of_mem h₁).2 ⟨p₂ -ᵥ p₁, fun p₃ h₃ ↦ ?_⟩
  have hmem : p₃ ∈ line[k, p₁, p₂] := (h p₁ h₁ p₂ h₂ p₃ h₃).mem_affineSpan_of_mem_of_ne
    (by simp) (by simp) (by simp) hne
  obtain ⟨r, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hmem
  exact ⟨r, AffineMap.lineMap_apply _ _ _⟩

end Line

variable {k E : Type*} [DivisionRing k] [AddCommGroup E] [Module k E]

/-- The cone on a translate `x + b₀` of an affine basis `b₀` of the hyperplane direction `ker ℓ`,
with apex `x + δ • v` off the hyperplane, is spanned by an affine basis of `E`. -/
theorem exists_affineBasis_range_eq_insert {ℓ : E →ₗ[k] k} {v : E} (hv : ℓ v = 1)
    (x : E) {δ : k} (hδ : δ ≠ 0)
    (b₀ : AffineBasis (Fin (finrank k (LinearMap.ker ℓ) + 1)) k
      (LinearMap.ker ℓ)) :
    ∃ b : AffineBasis (Fin (finrank k E + 1)) k E, range b =
      insert (x + δ • v) ((fun w : LinearMap.ker ℓ => x + (w : E)) '' range b₀) := by
  let := b₀.finiteDimensional
  let := FiniteDimensional.of_injective ℓ.quotKerEquivRange.toLinearMap
    ℓ.quotKerEquivRange.injective
  let := Module.Finite.of_submodule_quotient (LinearMap.ker ℓ)
  have hdim : finrank k (LinearMap.ker ℓ) + 1 + 1 = finrank k E + 1 := by
    have h := LinearMap.finrank_range_add_finrank_ker ℓ
    rw [LinearMap.range_eq_top.2 fun t => ⟨t • v, by simp [hv]⟩, finrank_top,
      finrank_self] at h
    omega
  let W : Submodule k E := LinearMap.ker ℓ
  -- The translation `w ↦ x + w` of the hyperplane direction onto the hyperplane through `x`.
  let f : W →ᵃ[k] E := AffineMap.const k W x + W.subtype.toAffineMap
  have hf (w : W) : f w = x + w := rfl
  set q : Fin (finrank k W + 1 + 1) → E := Fin.cons (x + δ • v) (f ∘ b₀) with hq
  have hind : AffineIndependent k q := by
    refine affineIndependent_fin_cons.2 ⟨?_, fun hspan => ?_⟩
    · exact b₀.ind.map' f fun w w' h => Subtype.ext (by simpa [hf] using h)
    · -- The base lies in the affine hyperplane `x + W`, while the apex does not.
      have hle : affineSpan k (range (f ∘ b₀)) ≤ AffineSubspace.mk' x W := by
        rw [affineSpan_le]
        rintro _ ⟨i, rfl⟩
        simp [AffineSubspace.mem_mk', hf]
      have := hle hspan
      simp [AffineSubspace.mem_mk', W, hv, hδ] at this
  have htot : affineSpan k (range q) = ⊤ :=
    hind.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by simpa using hdim)
  -- Mathlib has no `AffineBasis.coe_mk`; the coercion of the structure literal is `q`.
  let b : AffineBasis (Fin (finrank k W + 1 + 1)) k E := ⟨q, hind, htot⟩
  have hbq : ⇑b = q := rfl
  refine ⟨b.reindex (finCongr hdim), ?_⟩
  rw [AffineBasis.coe_reindex, EquivLike.range_comp, hbq, hq, Fin.range_cons, range_comp]
  rfl

end TauCeti
