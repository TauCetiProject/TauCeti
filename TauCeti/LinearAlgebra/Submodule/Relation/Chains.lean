/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Artinian.Defs
public import TauCeti.LinearAlgebra.Submodule.Relation.Image

/-!
# Backward chains of a linear relation

For a linear relation `C` on a module, `C.relFin` and `C.relInf` are the submodules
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

/-- Elements reachable from zero by a finite chain of steps in `C`. -/
def relFin : Submodule R M :=
  ⨆ n : ℕ, C.relImage^[n] ⊥

/-- Membership in C′ is witnessed by a finite number of steps. -/
theorem mem_relFin {x : M} : x ∈ C.relFin ↔ ∃ n : ℕ, x ∈ C.relImage^[n] ⊥ :=
  mem_iSup_of_directed _ (C.relImage_mono.monotone_iterate_of_le_map bot_le).directed_le

/-- Every submodule preserved by `C` contains C′. -/
theorem relFin_le {U : Submodule R M} (h : C.relImage U ≤ U) : C.relFin ≤ U := by
  refine iSup_le fun n ↦ ?_
  induction n with
  | zero => exact bot_le
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (C.relImage_mono ih).trans h

/-- C′ is fixed by the relation. -/
@[simp]
theorem relImage_relFin : C.relImage C.relFin = C.relFin := by
  have h : C.relImage C.relFin ≤ C.relFin := by
    intro y hy
    obtain ⟨x, hx, hxy⟩ := mem_relImage.mp hy
    obtain ⟨n, hn⟩ := C.mem_relFin.mp hx
    exact C.mem_relFin.mpr ⟨n + 1, by
      rw [Function.iterate_succ_apply']
      exact mem_relImage.mpr ⟨x, hn, hxy⟩⟩
  exact le_antisymm h (C.relFin_le (C.relImage_mono h))

/-- Elements admitting an infinite chain of predecessors under `C`. -/
def relInf : Submodule R M where
  carrier := {x | ∃ f : ℕ → M, f 0 = x ∧ ∀ n, (f (n + 1), f n) ∈ C}
  zero_mem' := ⟨0, rfl, fun _ ↦ C.zero_mem⟩
  add_mem' := by
    rintro _ _ ⟨f, rfl, hf⟩ ⟨g, rfl, hg⟩
    exact ⟨f + g, rfl, fun n ↦ C.add_mem (hf n) (hg n)⟩
  smul_mem' := by
    rintro a _ ⟨f, rfl, hf⟩
    exact ⟨a • f, rfl, fun n ↦ C.smul_mem a (hf n)⟩

/-- Membership in C′′ is witnessed by a sequence of predecessors. -/
theorem mem_relInf {x : M} : x ∈ C.relInf ↔
    ∃ f : ℕ → M, f 0 = x ∧ ∀ n, (f (n + 1), f n) ∈ C := Iff.rfl

/-- If each element of `U` has a predecessor in `U`, then it has an infinite backward chain. -/
theorem le_relInf {U : Submodule R M} (h : U ≤ C.relImage U) : U ≤ C.relInf := by
  have step (x : U) : ∃ y : U, (y.val, x.val) ∈ C := by
    obtain ⟨y, hy, hyx⟩ := mem_relImage.mp (h x.property)
    exact ⟨⟨y, hy⟩, hyx⟩
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice step
  intro x hx
  refine ⟨fun n ↦ (f^[n] ⟨x, hx⟩).val, rfl, fun n ↦ ?_⟩
  dsimp only
  rw [Function.iterate_succ_apply']
  exact hf _

/-- C′′ is fixed by the relation. -/
@[simp]
theorem relImage_relInf : C.relImage C.relInf = C.relInf := by
  have h : C.relInf ≤ C.relImage C.relInf := by
    rintro _ ⟨f, rfl, hf⟩
    exact mem_relImage.mpr ⟨f 1, ⟨fun n ↦ f (n + 1), rfl, fun n ↦ hf (n + 1)⟩, hf 0⟩
  exact le_antisymm (C.le_relInf (C.relImage_mono h)) h

/-- A finite chain from zero extends backwards by zero. -/
theorem relFin_le_relInf : C.relFin ≤ C.relInf :=
  C.relFin_le C.relImage_relInf.le

/-- On an Artinian module, C′′ is the intersection of the successive images of the module. -/
theorem relInf_eq_iInf [IsArtinian R M] : C.relInf = ⨅ n : ℕ, C.relImage^[n] ⊤ := by
  refine le_antisymm (le_iInf fun n ↦ ?_) ?_
  · induction n with
    | zero => exact le_top
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact C.relImage_relInf.ge.trans (C.relImage_mono ih)
  · obtain ⟨n, _, hn⟩ := exists_minimalFor_of_wellFoundedLT (fun _ : ℕ ↦ True)
      (fun n ↦ C.relImage^[n] ⊤) ⟨0, trivial⟩
    refine (iInf_le _ n).trans (C.le_relInf ?_)
    rw [← Function.iterate_succ_apply' C.relImage]
    exact hn trivial (C.relImage_mono.antitone_iterate_of_map_le le_top (Nat.le_succ n))

end Submodule
