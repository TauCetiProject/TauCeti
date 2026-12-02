/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Semisimple
import TauCeti.Algebra.Polynomial.Module.AEval
import TauCeti.LinearAlgebra.Charpoly.Aeval.Resultant
import TauCeti.RingTheory.Semisimple.Charpoly

/-!
# Conjugacy of semisimple endomorphisms

`Module.End.IsSemisimple.exists_linearEquiv_comp_eq_iff_charpoly_eq` classifies
semisimple endomorphisms over a field by their characteristic polynomials. It applies the
semisimple module classification by characteristic polynomials to the induced polynomial
module structures.
-/

public section

open Module Polynomial

namespace LinearMap

/-- Two semisimple endomorphisms `f` and `g` of finite-dimensional vector spaces over the
same field have equal characteristic polynomials exactly when a linear equivalence
intertwines them. The characteristic polynomial need not split or be squarefree, and its
equality does not specify a choice of intertwining equivalence. -/
theorem _root_.Module.End.IsSemisimple.exists_linearEquiv_comp_eq_iff_charpoly_eq
    {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    {f : End K V} {g : End K W} (hf : f.IsSemisimple) (hg : g.IsSemisimple) :
    (∃ e : V ≃ₗ[K] W, e.toLinearMap ∘ₗ f = g ∘ₗ e.toLinearMap) ↔
      f.charpoly = g.charpoly := by
  constructor
  · rintro ⟨e, he⟩
    have hc : e.conj f = g := by
      apply LinearMap.ext
      intro x
      rw [LinearEquiv.conj_apply_apply]
      simpa only [comp_apply, LinearEquiv.coe_coe, e.apply_symm_apply] using
        LinearMap.congr_fun he (e.symm x)
    rw [← hc, e.charpoly_conj]
  · intro h
    let : IsSemisimpleModule K[X] (AEval' f) := hf
    let : IsSemisimpleModule K[X] (AEval' g) := hg
    obtain ⟨u⟩ := IsSemisimpleModule.nonempty_linearEquiv_of_forall_charpoly_eq
      (k := K) (A := K[X]) (M := AEval' f) (N := AEval' g) (fun p ↦ by
        simpa only [← conj_aeval f p, ← conj_aeval g p, LinearEquiv.charpoly_conj]
          using charpoly_aeval_eq_of_charpoly_eq h p)
    let e := (AEval'.of f).trans ((u.restrictScalars K).trans (AEval'.of g).symm)
    refine ⟨e, LinearMap.ext fun x ↦ (AEval'.of g).injective ?_⟩
    simp only [comp_apply, LinearEquiv.coe_coe, e, LinearEquiv.trans_apply,
      LinearEquiv.restrictScalars_apply, LinearEquiv.apply_symm_apply]
    rw [← AEval'.X_smul_of f, map_smul, ← AEval'.X_smul_of g,
      LinearEquiv.apply_symm_apply]

end LinearMap
