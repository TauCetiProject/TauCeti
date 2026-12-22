/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Finiteness.Defs
public import TauCeti.Algebra.Module.Trace.Basic
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Generation by a module and its trace

A finitely generated module is a quotient of a finite power of a source module if and only if
the source has full trace in it.

## References

* R. Wisbauer, [*Foundations of Module and Ring Theory*](
  https://www.math.uni-duesseldorf.de/~wisbauer/book.pdf#page=117), §§13.4–13.5.
-/

public section

namespace TauCeti.Module

variable (R : Type*) [Semiring R] (U : Type*) [AddCommMonoid U] [Module R U]
  (M : Type*) [AddCommMonoid M] [Module R M]

section

variable {R U M}

/-- A quotient of a finite power of the source has full trace. -/
theorem trace_eq_top_of_surjective_pi {ι : Type*} [Finite ι]
    (f : (ι → U) →ₗ[R] M) (hf : Function.Surjective f) : trace R U M = ⊤ := by
  classical
  let := Fintype.ofFinite ι
  let e := DirectSum.linearEquivFunOnFintype R ι (fun _ ↦ U)
  have h := trace_le_of_surjective (M := M) (f.comp e.toLinearMap) (hf.comp e.surjective)
  rw [trace_self, trace_directSum_left] at h
  exact top_le_iff.mp (h.trans (iSup_le fun _ ↦ le_rfl))

end

/-- A finitely generated module has full trace from a source exactly when it is a quotient
of a finite power of that source. -/
theorem trace_eq_top_iff_exists_surjective [_root_.Module.Finite R M] :
    trace R U M = ⊤ ↔ ∃ (n : ℕ) (f : (Fin n → U) →ₗ[R] M), Function.Surjective f := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨_, f, hf⟩ ↦ trace_eq_top_of_surjective_pi f hf⟩
  have hcompact : IsCompactElement (⊤ : Submodule R M) :=
    (Submodule.fg_iff_compact _).mp _root_.Module.Finite.fg_top
  have hle : trace R U M ≤ ⨆ f : U →ₗ[R] M, LinearMap.range f :=
    (trace_le_iff _).mpr fun f ↦ le_iSup _ f
  obtain ⟨s, hs⟩ := hcompact.exists_finset_of_le_iSup
    (fun f : U →ₗ[R] M ↦ LinearMap.range f) (h.ge.trans hle)
  let e := Fintype.equivFin s
  refine ⟨Fintype.card s, LinearMap.lsum R _ ℕ (fun i ↦ (e.symm i).val), ?_⟩
  apply LinearMap.range_eq_top.mp
  refine top_le_iff.mp (hs.trans (iSup₂_le fun f hf ↦ ?_))
  rintro _ ⟨u, rfl⟩
  exact ⟨Pi.single (e ⟨f, hf⟩) u, by rw [LinearMap.lsum_piSingle, e.symm_apply_apply]⟩

end TauCeti.Module
