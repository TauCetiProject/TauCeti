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
semisimple endomorphisms over a field by their characteristic polynomials. It applies
`IsSemisimpleModule.nonempty_linearEquiv_of_forall_charpoly_eq` to the induced `K[X]`-modules.
-/

public section

open Module Polynomial

/-- Two semisimple endomorphisms `f` and `g` of finite-dimensional vector spaces over the
same field have equal characteristic polynomials exactly when a linear equivalence
intertwines them, without any splitting or squarefreeness assumption. -/
theorem Module.End.IsSemisimple.exists_linearEquiv_comp_eq_iff_charpoly_eq {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    {f : End K V} {g : End K W} (hf : f.IsSemisimple) (hg : g.IsSemisimple) :
    (∃ e : V ≃ₗ[K] W, e.toLinearMap ∘ₗ f = g ∘ₗ e.toLinearMap) ↔
      f.charpoly = g.charpoly := by
  constructor
  · rintro ⟨e, he⟩
    have hc : e.conj f = g := by
      rw [e.conj_apply, he, LinearMap.comp_assoc, e.comp_symm, LinearMap.comp_id]
    rw [← hc, e.charpoly_conj]
  · intro h
    let : IsSemisimpleModule K[X] (AEval' f) := hf
    let : IsSemisimpleModule K[X] (AEval' g) := hg
    obtain ⟨u⟩ := IsSemisimpleModule.nonempty_linearEquiv_of_forall_charpoly_eq
      (k := K) (A := K[X]) (M := AEval' f) (N := AEval' g) (fun p ↦ by
        rw [← AEval.conj_aeval_eq_lsmul f p, ← AEval.conj_aeval_eq_lsmul g p,
          LinearEquiv.charpoly_conj, LinearEquiv.charpoly_conj]
        exact f.charpoly_aeval_eq_of_charpoly_eq h p)
    let e := (AEval'.of f).trans ((u.restrictScalars K).trans (AEval'.of g).symm)
    refine ⟨e, LinearMap.ext fun x ↦ ?_⟩
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, e, LinearEquiv.trans_apply,
      LinearEquiv.restrictScalars_apply]
    rw [← AEval'.X_smul_of f, map_smul, AEval'.of_symm_X_smul g]
