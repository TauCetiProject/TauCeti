/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Submodule.Pi.Basic
public import Mathlib.RingTheory.LocalRing.Module
import TauCeti.RingTheory.LocalRing.Module

/-!
# Algebraic spans over infinite products of rings

A finitely generated submodule of a product over the product ring is the product of its
components (`Submodule.piRing_component_eq_of_fg`). The finite list of generators allows
the local linear combinations to be assembled without taking a topological closure.

For an adelic group containing a product subgroup of finite index, each coset is a product
of sets. The equality in `TauCeti.span_iUnion_univ_pi_eq_piRing` reduces the algebraic
product comparison in Richard and Yafaev, *Generalised André-Pink-Zannier conjecture
for Shimura varieties of abelian type*, proof of Theorem 4.7, p. 261, to a finite decomposition
into products over local rings whose factor spans are finite flat with ranks uniformly
bounded within each product.
-/

public section

open Set Function Submodule

namespace TauCeti

section Semiring

variable {ι : Type*} {R : ι → Type*} {M : ι → Type*} [∀ i, Semiring (R i)]
  [∀ i, AddCommMonoid (M i)] [∀ i, Module (R i) (M i)]

/-- Finite generation suffices for reconstruction from the components even when the
index type is infinite. -/
theorem _root_.Submodule.piRing_component_eq_of_fg
    (P : Submodule (∀ i, R i) (∀ i, M i)) (h : P.FG) :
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
theorem exists_span_range_eq_span_univ_pi (s : ∀ i, Set (M i)) {n : ℕ}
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

/-- Over local rings, a product of sets whose spans are finite flat of uniformly bounded
rank has finitely generated span. The ambient modules need not be finite or free. -/
theorem fg_span_univ_pi_of_finrank_le {ι : Type*} {R : ι → Type*} {M : ι → Type*}
    [∀ i, CommRing (R i)] [∀ i, IsLocalRing (R i)] [∀ i, AddCommGroup (M i)]
    [∀ i, Module (R i) (M i)] (s : ∀ i, Set (M i))
    [∀ i, Module.Finite (R i) (span (R i) (s i))]
    [∀ i, Module.Flat (R i) (span (R i) (s i))]
    {n : ℕ} (h : ∀ i, Module.finrank (R i) (span (R i) (s i)) ≤ n) :
    (span (∀ i, R i) (univ.pi s)).FG := by
  rcases (univ.pi s).eq_empty_or_nonempty with hempty | ⟨x, hx⟩
  · rw [hempty, span_empty]
    exact fg_bot
  suffices ∀ i, ∃ v : Fin n → M i, range v ⊆ s i ∧
      span (R i) (range v) = span (R i) (s i) by
    obtain ⟨v, _, hv⟩ := exists_span_range_eq_span_univ_pi s this
    exact fg_iff_exists_fin_generating_family.mpr ⟨n, v, hv⟩
  exact fun i ↦ Set.Nonempty.exists_span_range_eq_of_finrank_le ⟨x i, hx i (mem_univ i)⟩ (h i)

/-- The algebraic span of a finite union of products is the product of its projected
spans if, for each product, the local spans are finite flat of bounded rank over local
rings. The bound can vary between products. For a finite union of cosets of a
product subgroup, these conditions must hold for the spans of the factor cosets. -/
theorem span_iUnion_univ_pi_eq_piRing {ι J : Type*} [Finite J]
    {R : ι → Type*} {M : ι → Type*} [∀ i, CommRing (R i)] [∀ i, IsLocalRing (R i)]
    [∀ i, AddCommGroup (M i)] [∀ i, Module (R i) (M i)] (s : J → ∀ i, Set (M i))
    [∀ j i, Module.Finite (R i) (span (R i) (s j i))]
    [∀ j i, Module.Flat (R i) (span (R i) (s j i))]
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

end TauCeti
