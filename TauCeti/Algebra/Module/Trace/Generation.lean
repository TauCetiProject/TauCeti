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
the source has full trace in it. For a family of sources, full trace is equivalent to
generation by the ranges of finitely many maps from its members.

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

/-- A family has full trace in a finitely generated module precisely when the ranges
of finitely many maps from its members span the module. Labels may repeat. -/
theorem traceFamily_eq_top_iff_exists_fin {ι : Type*} (P : ι → Type*)
    [∀ j, AddCommMonoid (P j)] [∀ j, Module R (P j)] [_root_.Module.Finite R M] :
    traceFamily R P M = ⊤ ↔ ∃ (n : ℕ) (j : Fin n → ι) (f : ∀ k, P (j k) →ₗ[R] M),
      (⨆ k, LinearMap.range (f k)) = ⊤ := by
  classical
  constructor
  · intro h
    let J := Σ i, P i →ₗ[R] M
    let F : J → Submodule R M := fun a ↦ LinearMap.range a.2
    have ht : traceFamily R P M ≤ ⨆ a, F a :=
      (traceFamily_le_iff R P M _).mpr fun i g ↦ le_iSup F ⟨i, g⟩
    have hc : IsCompactElement (⊤ : Submodule R M) :=
      (Submodule.fg_iff_compact _).mp _root_.Module.Finite.fg_top
    obtain ⟨s, hs⟩ := hc.exists_finset_of_le_iSup F (h.ge.trans ht)
    let e := Fintype.equivFin s
    refine ⟨Fintype.card s, fun k ↦ (e.symm k).val.1, fun k ↦ (e.symm k).val.2,
      top_le_iff.mp (hs.trans (iSup₂_le fun a ha ↦ ?_))⟩
    have hle := le_iSup (fun k ↦ F (e.symm k).val) (e ⟨a, ha⟩)
    rw [e.symm_apply_apply] at hle
    exact hle
  · rintro ⟨n, j, f, hf⟩
    exact top_le_iff.mp (hf.ge.trans (iSup_le fun k ↦ range_le_traceFamily R P M (j k) (f k)))

/-- A finitely generated module has full trace from a source exactly when it is a quotient
of a finite power of that source. -/
theorem trace_eq_top_iff_exists_surjective [_root_.Module.Finite R M] :
    trace R U M = ⊤ ↔ ∃ (n : ℕ) (f : (Fin n → U) →ₗ[R] M), Function.Surjective f := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨_, f, hf⟩ ↦ trace_eq_top_of_surjective_pi f hf⟩
  have ht := top_le_iff.mp (h.ge.trans (trace_le_traceFamily R (fun _ : Unit ↦ U) M ()))
  obtain ⟨n, _, f, hf⟩ := (traceFamily_eq_top_iff_exists_fin R M (fun _ : Unit ↦ U)).mp ht
  refine ⟨n, LinearMap.lsum R _ ℕ f, LinearMap.range_eq_top.mp ?_⟩
  refine top_le_iff.mp (hf.ge.trans (iSup_le fun k ↦ ?_))
  rintro _ ⟨u, rfl⟩
  exact ⟨Pi.single k u, by rw [LinearMap.lsum_piSingle]⟩

end TauCeti.Module
