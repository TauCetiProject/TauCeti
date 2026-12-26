/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Submodule.Pi.Basic
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.LocalRing.Module
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Algebraic spans over infinite products of rings

A finitely generated submodule of a product over the product ring is the product of its
components (`Submodule.piRing_component_eq_of_fg`). The finite list of generators allows
the local linear combinations to be assembled without taking a topological closure.

For an adelic group containing a product subgroup of finite index, each coset is a product
of sets. Over local rings, uniformly bounded ranks of the finite free local spans suffice
for the span of such a finite union to be finitely generated. The equality in
`Submodule.span_iUnion_univ_pi_eq_piRing` gives the algebraic
product comparison used in Richard and Yafaev, *Generalised André-Pink-Zannier conjecture
for Shimura varieties of abelian type*, proof of Theorem 4.7, p. 261.
-/

public section

open Set Function TauCeti

namespace Submodule

section Semiring

variable {ι : Type*} {R : ι → Type*} {M : ι → Type*} [∀ i, Semiring (R i)]
  [∀ i, AddCommMonoid (M i)] [∀ i, Module (R i) (M i)]

/-- Projecting a span to one factor gives the span of the projected generators. -/
@[simp]
theorem component_span (s : Set (∀ i, M i)) (i : ι) :
    (span (∀ i, R i) s).component i = span (R i) (eval i '' s) := by
  refine le_antisymm ?_ (span_le.mpr ?_)
  · have h : (span (∀ i, R i) s).component ≤ fun j ↦ span (R j) (eval j '' s) := by
      apply (gc_component_piRing _ _).mpr
      exact span_le.mpr fun x hx ↦ mem_piRing.mpr fun j ↦ subset_span (mem_image_of_mem _ hx)
    exact h i
  · rintro _ ⟨x, hx, rfl⟩
    exact (mem_component _).mpr ⟨x, subset_span hx, rfl⟩

/-- Finite generation suffices for reconstruction from the components even when the
index type is infinite. -/
theorem piRing_component_eq_of_fg (P : Submodule (∀ i, R i) (∀ i, M i)) (h : P.FG) :
    piRing P.component = P := by
  refine le_antisymm ?_ P.le_piRing_component
  obtain ⟨n, v, rfl⟩ := fg_iff_exists_fin_generating_family.mp h
  intro x hx
  have hlocal (i : ι) : x i ∈ span (R i) (range fun k ↦ v k i) := by
    have hi := mem_piRing.mp hx i
    rwa [component_span, ← Set.range_comp] at hi
  choose c hc using fun i ↦ (mem_span_range_iff_exists_fun _).mp (hlocal i)
  refine (mem_span_range_iff_exists_fun _).mpr ⟨fun k i ↦ c i k, ?_⟩
  funext i
  simpa only [Finset.sum_apply, Pi.smul_apply'] using hc i

/-- A common finite number of generators chosen inside each factor gives the same
number of generators for the span of the product. -/
theorem exists_span_range_pi_of_forall (s : ∀ i, Set (M i)) {n : ℕ}
    (h : ∀ i, ∃ v : Fin n → M i, range v ⊆ s i ∧ span (R i) (range v) = span (R i) (s i)) :
    ∃ v : Fin n → ∀ i, M i, range v ⊆ univ.pi s ∧
      span (∀ i, R i) (range v) = span (∀ i, R i) (univ.pi s) := by
  choose w hw hspan using h
  let v : Fin n → ∀ i, M i := fun k i ↦ w i k
  have hv : range v ⊆ univ.pi s := by
    rintro _ ⟨k, rfl⟩ i _
    exact hw i (mem_range_self k)
  refine ⟨v, hv, le_antisymm (span_mono hv) ?_⟩
  rw [← piRing_component_eq_of_fg _ (fg_span (finite_range v))]
  refine span_le.mpr fun x hx ↦ mem_piRing.mpr fun i ↦ ?_
  rw [component_span, ← Set.range_comp]
  exact (hspan i).symm ▸ subset_span (hx i (mem_univ i))

end Semiring

/-- Over local rings, a product of sets whose spans are finite free of uniformly bounded
rank has finitely generated span. The ambient modules need not be finite or free. -/
theorem fg_span_univ_pi_of_finrank_le {ι : Type*} {R : ι → Type*} {M : ι → Type*}
    [∀ i, CommRing (R i)] [∀ i, IsLocalRing (R i)] [∀ i, AddCommGroup (M i)]
    [∀ i, Module (R i) (M i)] (s : ∀ i, Set (M i))
    [∀ i, Module.Finite (R i) (span (R i) (s i))]
    [∀ i, Module.Free (R i) (span (R i) (s i))]
    {n : ℕ} (h : ∀ i, Module.finrank (R i) (span (R i) (s i)) ≤ n) :
    (span (∀ i, R i) (univ.pi s)).FG := by
  classical
  rcases (univ.pi s).eq_empty_or_nonempty with hempty | ⟨x, hx⟩
  · rw [hempty, span_empty]
    exact fg_bot
  suffices ∀ i, ∃ v : Fin n → M i, range v ⊆ s i ∧
      span (R i) (range v) = span (R i) (s i) by
    obtain ⟨v, _, hv⟩ := exists_span_range_pi_of_forall s this
    exact fg_iff_exists_fin_generating_family.mpr ⟨n, v, hv⟩
  intro i
  let P := span (R i) (s i)
  let u : s i → P := fun y ↦ ⟨y, subset_span y.property⟩
  have hu : span (R i) (range u) = ⊤ := by
    rw [← P.span_val_image_eq_iff, ← Set.range_comp]
    exact congrArg (span (R i)) (Subtype.range_coe (s := s i))
  have : Module.FinitePresentation (R i) P := Module.finitePresentation_of_projective _ _
  obtain ⟨κ, a, b, hb⟩ := Module.exists_basis_of_span_of_flat u hu
  have := Module.Finite.finite_basis b
  let := Fintype.ofFinite κ
  obtain ⟨e⟩ := Embedding.nonempty_of_card_le (α := κ) (β := Fin n) (by
    rw [Fintype.card_fin, ← Module.finrank_eq_card_basis b]
    exact h i)
  -- Pad unused slots with a point of the factor, keeping every generator in the set.
  let pad : Fin n → s i := fun _ ↦ ⟨x i, hx i (mem_univ i)⟩
  let w := Function.extend e a pad
  refine ⟨Subtype.val ∘ w, range_subset_iff.mpr fun k ↦ (w k).property, ?_⟩
  apply (P.span_range_subtype_eq_top_iff (s := Subtype.val ∘ w)
    (fun k ↦ subset_span (w k).property)).mp
  refine top_unique (b.span_eq.ge.trans (span_mono ?_))
  rintro _ ⟨j, rfl⟩
  refine ⟨e j, ?_⟩
  rw [hb]
  exact congrArg u (e.injective.extend_apply a pad j)

/-- The algebraic span of a finite union of products is the product of its projected
spans if, for each product, the local spans are finite free of bounded rank over local
rings. The bound can vary between products. In particular this applies to a finite
coset decomposition into translates of a product subgroup. -/
theorem span_iUnion_univ_pi_eq_piRing {ι J : Type*} [Finite J]
    {R : ι → Type*} {M : ι → Type*} [∀ i, CommRing (R i)] [∀ i, IsLocalRing (R i)]
    [∀ i, AddCommGroup (M i)] [∀ i, Module (R i) (M i)] (s : J → ∀ i, Set (M i))
    [∀ j i, Module.Finite (R i) (span (R i) (s j i))]
    [∀ j i, Module.Free (R i) (span (R i) (s j i))]
    (h : ∀ j, ∃ n, ∀ i, Module.finrank (R i) (span (R i) (s j i)) ≤ n) :
    span (∀ i, R i) (⋃ j, univ.pi (s j)) =
      piRing fun i ↦ span (R i) (eval i '' (⋃ j, univ.pi (s j))) := by
  have hfg : (span (∀ i, R i) (⋃ j, univ.pi (s j))).FG := by
    rw [span_iUnion]
    refine fg_iSup _ fun j ↦ ?_
    obtain ⟨n, hn⟩ := h j
    exact fg_span_univ_pi_of_finrank_le (s j) hn
  rw [← piRing_component_eq_of_fg _ hfg]
  exact congrArg piRing (funext fun i ↦ component_span _ i)

end Submodule
