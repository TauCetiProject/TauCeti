/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.RingTheory.Finiteness.Basic

/-!
# Finiteness of a projective module from its dual

A linear map `f : M → P` with injective transpose need not be surjective, but if `M` is finite and
`P` is projective it still forces `P` to be finite (`Module.Finite.of_dualMap_injective`).
-/

public section

/-- **A projective module `P` is finite as soon as some linear map `f : M → P` from a finite module
has injective transpose**, that is, as soon as every functional on `P` which vanishes on the range
of `f` is zero. -/
theorem Module.Finite.of_dualMap_injective {R M P : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] [AddCommMonoid P] [Module R P] [Module.Finite R M] [Module.Projective R P]
    (f : M →ₗ[R] P) (hf : Function.Injective f.dualMap) : Module.Finite R P := by
  classical
  obtain ⟨s, hs⟩ := Module.projective_def'.mp ‹Module.Projective R P›
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := R) (M := M)
  -- The coordinates of `s ∘ f` outside a finite set `T` vanish, hence so do those of `s`.
  let T := S.biUnion fun m ↦ (s (f m)).support
  have hT (t : P) (ht : t ∉ T) (p : P) : s p t = 0 := by
    have h0 : FunLike.evalLinearMap R (P →₀ R) t ∘ₗ s = 0 := by
      refine hf (LinearMap.ext_on hS fun m hm ↦ ?_)
      by_contra h
      exact ht (Finset.mem_biUnion.2 ⟨m, hm, Finsupp.mem_support_iff.2 h⟩)
    exact LinearMap.congr_fun h0 p
  refine ⟨⟨T, eq_top_iff.2 fun p _ ↦ ?_⟩⟩
  rw [← LinearMap.id_apply (R := R) p, ← hs, LinearMap.comp_apply, Finsupp.linearCombination_apply]
  refine Submodule.sum_mem _ fun t ht ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  by_contra h
  exact Finsupp.mem_support_iff.1 ht (hT t h p)
