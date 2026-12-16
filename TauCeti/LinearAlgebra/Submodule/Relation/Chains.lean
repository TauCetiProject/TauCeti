/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.FixedPoints
public import Mathlib.RingTheory.Artinian.Defs
public import TauCeti.LinearAlgebra.Submodule.Relation.Image

/-!
# Backward chains of a linear relation

For a linear relation `C`, `C.relFiniteChain` and `C.relInfiniteChain` are the submodules
usually denoted by C′ and C′′. They are respectively the least and greatest fixed points
of the action of `C` on submodules. The former consists of elements reachable from zero
in finitely many steps, the latter of elements admitting an infinite backward chain.
In an Artinian module, arbitrarily long finite chains suffice for the latter condition.
See W. Crawley-Boevey, *Classification of modules for infinite-dimensional
string algebras*, Definition 4.1 and Lemma 4.2.
-/

public section

namespace Submodule

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  (C : Submodule R (M × M))

/-- The monotone self-map on submodules induced by a linear endorelation. -/
def relImageHom : Submodule R M →o Submodule R M :=
  ⟨C.relImage, C.relImage_mono⟩

/-- The order homomorphism acts by relational image. -/
@[simp]
theorem relImageHom_apply (U : Submodule R M) : C.relImageHom U = C.relImage U := by
  simp [relImageHom]

/-- Elements reachable from zero by a finite chain of steps in `C`. -/
def relFiniteChain : Submodule R M :=
  ⨆ n : ℕ, C.relImage^[n] ⊥

/-- Membership in C′ is witnessed by a finite number of steps. -/
theorem mem_relFiniteChain {x : M} : x ∈ C.relFiniteChain ↔ ∃ n : ℕ, x ∈ C.relImage^[n] ⊥ :=
  mem_iSup_of_directed _ (C.relImage_mono.monotone_iterate_of_le_map bot_le).directed_le

/-- The elements reachable from zero form the least fixed point of relational image. -/
theorem relFiniteChain_eq_lfp : C.relFiniteChain = C.relImageHom.lfp := by
  refine le_antisymm (iSup_le fun n ↦ ?_) (C.relImageHom.lfp_le ?_)
  · induction n with
    | zero => exact bot_le
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact C.relImageHom.map_le_lfp ih
  · intro y hy
    obtain ⟨x, hx, hxy⟩ := mem_relImage.mp hy
    obtain ⟨n, hn⟩ := C.mem_relFiniteChain.mp hx
    exact C.mem_relFiniteChain.mpr ⟨n + 1, by
      rw [Function.iterate_succ_apply']
      exact mem_relImage.mpr ⟨x, hn, hxy⟩⟩

/-- Every submodule preserved by the relation contains C′. -/
theorem relFiniteChain_le {U : Submodule R M} (h : C.relImage U ≤ U) : C.relFiniteChain ≤ U :=
  C.relFiniteChain_eq_lfp.le.trans (C.relImageHom.lfp_le h)

/-- C′ is fixed by the relation. -/
@[simp]
theorem relImage_relFiniteChain : C.relImage C.relFiniteChain = C.relFiniteChain := by
  rw [relFiniteChain_eq_lfp]
  exact C.relImageHom.map_lfp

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
  · rintro _ ⟨f, rfl, hf⟩
    exact mem_relImage.mpr ⟨f 1, ⟨fun n ↦ f (n + 1), rfl, fun n ↦ hf (n + 1)⟩, hf 0⟩
  · let U := C.relImageHom.gfp
    have step (x : U) : ∃ y : U, (y.val, x.val) ∈ C := by
      obtain ⟨y, hy, hyx⟩ := mem_relImage.mp (C.relImageHom.map_gfp.ge x.property)
      exact ⟨⟨y, hy⟩, hyx⟩
    obtain ⟨f, hf⟩ := Classical.axiomOfChoice step
    intro x hx
    refine ⟨fun n ↦ (f^[n] ⟨x, hx⟩).val, rfl, fun n ↦ ?_⟩
    dsimp only
    rw [Function.iterate_succ_apply']
    exact hf _

/-- A submodule in which every element has a predecessor is contained in C′′. -/
theorem le_relInfiniteChain {U : Submodule R M} (h : U ≤ C.relImage U) : U ≤ C.relInfiniteChain :=
  (C.relImageHom.le_gfp h).trans C.relInfiniteChain_eq_gfp.ge

/-- C′′ is fixed by the relation. -/
@[simp]
theorem relImage_relInfiniteChain : C.relImage C.relInfiniteChain = C.relInfiniteChain := by
  rw [relInfiniteChain_eq_gfp]
  exact C.relImageHom.map_gfp

/-- C′ is contained in C′′. Every element reachable from zero admits an infinite
backward chain. -/
theorem relFiniteChain_le_relInfiniteChain : C.relFiniteChain ≤ C.relInfiniteChain := by
  rw [relFiniteChain_eq_lfp, relInfiniteChain_eq_gfp]
  exact C.relImageHom.lfp_le_gfp

/-- On an Artinian module, C′′ is the intersection of the successive images of the module. -/
theorem relInfiniteChain_eq_iInf [IsArtinian R M] :
    C.relInfiniteChain = ⨅ n : ℕ, C.relImage^[n] ⊤ := by
  refine le_antisymm (le_iInf fun n ↦ ?_) ?_
  · induction n with
    | zero => exact le_top
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact C.relImage_relInfiniteChain.ge.trans (C.relImage_mono ih)
  · obtain ⟨n, _, hn⟩ := exists_minimalFor_of_wellFoundedLT (fun _ : ℕ ↦ True)
      (fun n ↦ C.relImage^[n] ⊤) ⟨0, trivial⟩
    refine (iInf_le _ n).trans (C.le_relInfiniteChain ?_)
    rw [← Function.iterate_succ_apply' C.relImage]
    exact hn trivial (C.relImage_mono.antitone_iterate_of_map_le le_top (Nat.le_succ n))

end Submodule
