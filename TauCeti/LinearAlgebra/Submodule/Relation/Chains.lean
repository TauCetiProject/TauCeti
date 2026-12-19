/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.FixedPoints.Kleene
public import Mathlib.RingTheory.Artinian.Defs
public import Mathlib.RingTheory.Finiteness.Basic
public import TauCeti.LinearAlgebra.Submodule.Relation.MapsTo
import Mathlib.Order.OrderIsoNat

/-!
# Backward chains of a linear relation

For a linear relation `C`, `C.relFiniteChain` and `C.relInfiniteChain` are the submodules
usually denoted by C′ and C′′. They are respectively the least and greatest fixed points
of the action of `C` on submodules. The elements of C′ are reachable from zero in finitely
many steps. The elements of C′′ are those admitting an infinite backward chain.
In an Artinian module, an element admits an infinite backward chain if it admits finite
backward chains of every length.

Maps of relations preserve both chain spaces. For graphs we characterise the chain spaces
using surjectivity and the kernel.
See W. Crawley-Boevey, *Classification of modules for infinite-dimensional
string algebras*, Definition 4.1 and Lemma 4.2.
-/

public section

namespace Submodule

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

open OmegaCompletePartialOrder in
/-- Relational image preserves suprema of increasing sequences of submodules. -/
theorem ωScottContinuous_relImageHom {N : Type*} [AddCommMonoid N] [Module R N]
    (C : Submodule R (M × N)) : ωScottContinuous C.relImageHom := by
  apply ωScottContinuous.of_map_ωSup_of_orderHom
  intro c
  rw [← ωSup_eq_of_isLUB (c := c) isLUB_iSup,
    ← ωSup_eq_of_isLUB (c := c.map C.relImageHom) isLUB_iSup, relImageHom_apply]
  apply SetLike.coe_injective
  rw [coe_relImage, coe_iSup_of_directed _ c.directed,
    coe_iSup_of_directed _ (c.map C.relImageHom).directed, SetRel.image_iUnion]
  simp only [Chain.coe_map, Function.comp_apply, relImageHom_apply, coe_relImage]

variable (C : Submodule R (M × M))

/-- Elements reachable from zero by a finite chain of steps in `C`. -/
def relFiniteChain : Submodule R M :=
  ⨆ n : ℕ, C.relImage^[n] ⊥

/-- C′ is the supremum of the iterated images of the zero submodule. -/
theorem relFiniteChain_eq_iSup : C.relFiniteChain = ⨆ n : ℕ, C.relImage^[n] ⊥ := by
  rw [relFiniteChain]

/-- Membership in C′ is witnessed by a finite number of steps. -/
theorem mem_relFiniteChain {x : M} : x ∈ C.relFiniteChain ↔ ∃ n : ℕ, x ∈ C.relImage^[n] ⊥ := by
  rw [relFiniteChain_eq_iSup]
  exact mem_iSup_of_directed _ (C.relImage_mono.monotone_iterate_of_le_map bot_le).directed_le

/-- A finitely generated family of vectors reachable from zero admits a common
bound on the number of steps. -/
theorem exists_le_iterate_relImage_bot {U : Submodule R M}
    (hU : U.FG) (h : U ≤ C.relFiniteChain) : ∃ n : ℕ, U ≤ C.relImage^[n] ⊥ := by
  rw [relFiniteChain_eq_iSup] at h
  have hd := (C.relImage_mono.monotone_iterate_of_le_map bot_le).directed_le
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := (isCompactElement_iff_le_of_directed_sSup_le U).mp
    ((fg_iff_compact U).mp hU) _ (Set.range_nonempty _) hd.directedOn_range h
  exact ⟨n, hn⟩

/-- An element belongs to C′ exactly when it has a backward chain that is eventually zero. -/
theorem mem_relFiniteChain_iff_eventually_zero {x : M} : x ∈ C.relFiniteChain ↔
    ∃ f : ℕ → M, f 0 = x ∧ (∀ n, (f (n + 1), f n) ∈ C) ∧ ∃ N, ∀ n ≥ N, f n = 0 := by
  rw [mem_relFiniteChain]
  constructor
  · rintro ⟨n, hn⟩
    induction n generalizing x with
    | zero =>
      rw [Function.iterate_zero_apply, mem_bot] at hn
      exact ⟨fun _ ↦ 0, hn.symm, fun _ ↦ C.zero_mem, 0, fun _ _ ↦ rfl⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply', mem_relImage] at hn
      obtain ⟨y, hy, hxy⟩ := hn
      obtain ⟨f, rfl, hf, N, hN⟩ := ih hy
      refine ⟨fun i ↦ Nat.casesOn i x f, rfl, ?_, N + 1, ?_⟩
      · rintro (_ | i)
        · exact hxy
        · exact hf i
      · rintro (_ | i) hi
        · exact False.elim (Nat.not_succ_le_zero _ hi)
        · exact hN i (Nat.le_of_succ_le_succ hi)
  · rintro ⟨f, rfl, hf, n, hn⟩
    refine ⟨n, ?_⟩
    induction n generalizing f with
    | zero => simp [hn 0 le_rfl]
    | succ n ih =>
      rw [Function.iterate_succ_apply', mem_relImage]
      exact ⟨f 1, ih (fun i ↦ f (i + 1)) (fun i ↦ hf (i + 1))
        (fun i hi ↦ hn _ (Nat.succ_le_succ hi)), hf 0⟩

/-- The elements reachable from zero form the least fixed point of relational image. -/
theorem relFiniteChain_eq_lfp : C.relFiniteChain = C.relImageHom.lfp := by
  rw [relFiniteChain_eq_iSup, fixedPoints.lfp_eq_sSup_iterate _ C.ωScottContinuous_relImageHom,
    funext C.relImageHom_apply]

/-- Every submodule preserved by the relation contains C′. -/
theorem relFiniteChain_le {U : Submodule R M} (h : C.relImage U ≤ U) : C.relFiniteChain ≤ U :=
  C.relFiniteChain_eq_lfp.le.trans (C.relImageHom.lfp_le (by rwa [relImageHom_apply]))

/-- C′ is fixed by the relation. -/
@[simp]
theorem relImage_relFiniteChain : C.relImage C.relFiniteChain = C.relFiniteChain := by
  rw [relFiniteChain_eq_lfp, ← relImageHom_apply, OrderHom.map_lfp]

/-- Elements admitting an infinite chain of predecessors under `C`. -/
def relInfiniteChain : Submodule R M where
  carrier := {x | ∃ f : ℕ → M, f 0 = x ∧ ∀ n, (f (n + 1), f n) ∈ C}
  zero_mem' := ⟨0, rfl, fun _ ↦ C.zero_mem⟩
  add_mem' := by
    rintro _ _ ⟨f, rfl, hf⟩ ⟨g, rfl, hg⟩
    exact ⟨f + g, rfl, fun n ↦ C.add_mem (hf n) (hg n)⟩
  smul_mem' := by
    rintro a _ ⟨f, rfl, hf⟩
    exact ⟨a • f, rfl, fun n ↦ C.smul_mem a (hf n)⟩

/-- Membership in C′′ is witnessed by a sequence of predecessors. -/
theorem mem_relInfiniteChain {x : M} : x ∈ C.relInfiniteChain ↔
    ∃ f : ℕ → M, f 0 = x ∧ ∀ n, (f (n + 1), f n) ∈ C := Iff.rfl

/-- Elements with an infinite backward chain form the greatest fixed point of image. -/
theorem relInfiniteChain_eq_gfp : C.relInfiniteChain = C.relImageHom.gfp := by
  refine le_antisymm (C.relImageHom.le_gfp ?_) ?_
  · rw [relImageHom_apply]
    intro x hx
    obtain ⟨f, rfl, hf⟩ := C.mem_relInfiniteChain.mp hx
    exact mem_relImage.mpr ⟨f 1, C.mem_relInfiniteChain.mpr
      ⟨fun n ↦ f (n + 1), rfl, fun n ↦ hf (n + 1)⟩, hf 0⟩
  · let U := C.relImageHom.gfp
    have hU : U ≤ C.relImage U := by
      rw [← relImageHom_apply]
      exact C.relImageHom.map_gfp.ge
    have hacc (x : U) : ¬Acc (fun y z : U ↦ (y.val, z.val) ∈ C) x := by
      intro hx
      induction hx with
      | intro z _ ih =>
        obtain ⟨y, hy, hyz⟩ := mem_relImage.mp (hU z.property)
        exact ih ⟨y, hy⟩ hyz
    intro x hx
    obtain ⟨f, h0, hf⟩ := not_acc_iff_exists_descending_chain.mp (hacc ⟨x, hx⟩)
    exact C.mem_relInfiniteChain.mpr ⟨fun i ↦ (f i).val, congrArg Subtype.val h0, hf⟩

/-- If every element of `U` has a predecessor in `U` under `C`, then `U` is contained in C′′. -/
theorem le_relInfiniteChain {U : Submodule R M} (h : U ≤ C.relImage U) : U ≤ C.relInfiniteChain :=
  (C.relImageHom.le_gfp (a := U) (by rwa [relImageHom_apply])).trans C.relInfiniteChain_eq_gfp.ge

/-- C′′ is fixed by the relation. -/
@[simp]
theorem relImage_relInfiniteChain : C.relImage C.relInfiniteChain = C.relInfiniteChain := by
  rw [relInfiniteChain_eq_gfp, ← relImageHom_apply, OrderHom.map_gfp]

/-- C′ is contained in C′′. Every element reachable from zero admits an infinite
backward chain. -/
theorem relFiniteChain_le_relInfiniteChain : C.relFiniteChain ≤ C.relInfiniteChain := by
  rw [relFiniteChain_eq_lfp, relInfiniteChain_eq_gfp]
  exact C.relImageHom.lfp_le_gfp

/-- On an Artinian module, C′′ is the intersection of the successive images of the module. -/
theorem relInfiniteChain_eq_iInf [IsArtinian R M] :
    C.relInfiniteChain = ⨅ n : ℕ, C.relImage^[n] ⊤ := by
  refine le_antisymm (le_iInf fun n ↦ ?_) ?_
  · exact (Function.iterate_fixed C.relImage_relInfiniteChain n).ge.trans
      (C.relImage_mono.iterate n le_top)
  · obtain ⟨n, hn⟩ := WellFoundedLT.antitone_chain_condition
      (C.relImage_mono.antitone_iterate_of_map_le le_top)
    refine (iInf_le _ n).trans (C.le_relInfiniteChain ?_)
    rw [← Function.iterate_succ_apply' C.relImage]
    exact (hn _ (Nat.le_succ n)).le

variable {N : Type*} [AddCommMonoid N] [Module R N]
  (A : Submodule R (M × N)) (B : Submodule R (N × M))

/-- Moving a cut past A transports the submodule reachable from zero. -/
theorem relImage_relFiniteChain_relComp :
    A.relImage (A.relComp B).relFiniteChain = (B.relComp A).relFiniteChain := by
  rw [relFiniteChain_eq_lfp, relFiniteChain_eq_lfp, relImageHom_relComp,
    relImageHom_relComp, ← relImageHom_apply, OrderHom.map_lfp_comp]

/-- Moving a cut past A transports the submodule admitting infinite backward chains. -/
theorem relImage_relInfiniteChain_relComp :
    A.relImage (A.relComp B).relInfiniteChain = (B.relComp A).relInfiniteChain := by
  rw [relInfiniteChain_eq_gfp, relInfiniteChain_eq_gfp, relImageHom_relComp,
    relImageHom_relComp, ← relImageHom_apply, OrderHom.map_gfp_comp]

namespace RelMapsTo

variable {C : Submodule R (M × M)} {D : Submodule R (N × N)} {f : M →ₗ[R] N}

/-- Applying the map to a finite chain from zero gives a finite chain from zero. -/
theorem mem_relFiniteChain (h : C.RelMapsTo D f f) {x : M}
    (hx : x ∈ C.relFiniteChain) : f x ∈ D.relFiniteChain := by
  apply C.relFiniteChain_le (U := D.relFiniteChain.comap f) _ hx
  simpa only [relImage_relFiniteChain] using h.relImage_le_comap (V := D.relFiniteChain) le_rfl

/-- Applying the map termwise preserves an infinite backward chain. -/
theorem mem_relInfiniteChain (h : C.RelMapsTo D f f) {x : M}
    (hx : x ∈ C.relInfiniteChain) : f x ∈ D.relInfiniteChain := by
  obtain ⟨u, rfl, hu⟩ := C.mem_relInfiniteChain.mp hx
  exact D.mem_relInfiniteChain.mpr ⟨f ∘ u, rfl, fun n ↦ relMapsTo_iff.mp h (hu n)⟩

end RelMapsTo

end Submodule

namespace LinearMap

open Submodule

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] (f : M →ₗ[R] M)

/-- Starting at zero and following a linear map only reaches zero. -/
@[simp]
theorem relFiniteChain_graph : f.graph.relFiniteChain = ⊥ := by
  apply eq_bot_iff.mpr
  apply relFiniteChain_le
  simp

/-- Every input has an infinite forward trajectory under a linear map. -/
@[simp]
theorem relInfiniteChain_relInv_graph : f.graph.relInv.relInfiniteChain = ⊤ := by
  apply eq_top_iff.mpr
  apply le_relInfiniteChain
  simp

/-- Existence of an infinite backward chain at every point is equivalent to surjectivity. -/
theorem relInfiniteChain_graph_eq_top_iff :
    f.graph.relInfiniteChain = ⊤ ↔ Function.Surjective f := by
  constructor
  · intro h
    have e := f.graph.relImage_relInfiniteChain
    rwa [h, relImage_graph, Submodule.map_top, range_eq_top] at e
  · intro h
    apply eq_top_iff.mpr
    apply le_relInfiniteChain
    rw [relImage_graph, Submodule.map_top, range_eq_top.mpr h]

/-- The submodule of points eventually mapped to zero is zero exactly when
the kernel is zero. This also works for semimodules. -/
theorem relFiniteChain_relInv_graph_eq_bot_iff :
    f.graph.relInv.relFiniteChain = ⊥ ↔ f.ker = ⊥ := by
  constructor
  · intro h
    have e := f.graph.relInv.relImage_relFiniteChain
    rwa [h, relImage_relInv_graph, Submodule.comap_bot] at e
  · intro h
    apply eq_bot_iff.mpr
    apply relFiniteChain_le
    rw [relImage_relInv_graph, Submodule.comap_bot, h]

end LinearMap

namespace LinearEquiv

open Submodule

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  (e : M ≃ₗ[R] M)

/-- Every element admits an infinite backward trajectory under an automorphism. -/
@[simp]
theorem relInfiniteChain_graph : e.toLinearMap.graph.relInfiniteChain = ⊤ :=
  e.toLinearMap.relInfiniteChain_graph_eq_top_iff.mpr e.surjective

end LinearEquiv
