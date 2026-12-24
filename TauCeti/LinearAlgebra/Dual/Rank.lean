/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import TauCeti.LinearAlgebra.Dual.BaseChange
import Mathlib.LinearAlgebra.Dimension.ErdosKaplansky

/-!
# Rank of the dual module

The linear dual of a finite projective module has the same rank at every prime of the base
ring. This is the module-theoretic rank identity underlying preservation of rank by Cartier
duality, including over disconnected and nonreduced bases.

The argument uses the scalar-extension evaluation equivalence from
`TauCeti.LinearAlgebra.Dual.BaseChange` and Mathlib's dimension formula for linear duals.

A free module over a nontrivial commutative ring which surjects onto its dual has finite rank
(`Module.Basis.finite_of_surjective_dual`). Over a field this is a consequence of the
Erdős–Kaplansky theorem, and the general case is reduced to it modulo a maximal ideal.
-/

public section

open Cardinal Module in
/-- A free module over a nontrivial commutative ring with a surjective linear map onto its dual, for
instance one given by a bilinear form, has finite rank. -/
theorem Module.Basis.finite_of_surjective_dual {ι R M : Type*} [CommRing R] [Nontrivial R]
    [AddCommGroup M] [Module R M] (b : Basis ι R M) {f : M →ₗ[R] Dual R M}
    (hf : Function.Surjective f) : Finite ι := by
  by_contra hι
  rw [not_finite_iff_infinite] at hι
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R
  let _ : Field (R ⧸ m) := Ideal.Quotient.field m
  -- Modulo `m` the map `f` is a surjection from the finitely supported functions onto all
  -- functions.
  let g : (ι →₀ R ⧸ m) →ₗ[R ⧸ m] ι → R ⧸ m :=
    Finsupp.linearCombination _ fun i j ↦ Ideal.Quotient.mk m (f (b i) (b j))
  have hg : Function.Surjective g := fun y ↦ by
    choose z hz using fun j ↦ Ideal.Quotient.mk_surjective (I := m) (y j)
    obtain ⟨x, hx⟩ := hf (b.constr R z)
    refine ⟨(b.repr x).mapRange (Ideal.Quotient.mk m) (map_zero _), funext fun j ↦ ?_⟩
    have h : f x (b j) = (b.repr x).sum fun i r ↦ r * f (b i) (b j) := by
      conv_lhs => rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply,
        map_finsuppSum, Finsupp.sum, LinearMap.sum_apply]
      simp [Finsupp.sum]
    rw [← hz j, ← b.constr_basis R z j, ← hx, h, Finsupp.linearCombination_apply,
      Finsupp.sum_mapRange_index (by simp), Finsupp.sum, Finsupp.sum, map_sum, Finset.sum_apply]
    simp
  have h := g.rank_le_of_surjective hg
  rw [rank_fun_infinite, rank_finsupp_self, mk_arrow] at h
  exact h.not_gt (cantor' _ (one_lt_lift_iff.2 (one_lt_iff_nontrivial.2 inferInstance)))

namespace TauCeti.Module

/-- A finite projective module and its linear dual have the same rank at every prime. -/
@[simp]
theorem rankAtStalk_dual (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Projective R M] :
    Module.rankAtStalk (R := R) (Module.Dual R M) = Module.rankAtStalk M := by
  ext p
  rw [Module.rankAtStalk_eq, Module.rankAtStalk_eq]
  exact (Dual.baseChangeEvaluationEquiv
    (R := R) (A := p.asIdeal.ResidueField) (M := M)).finrank_eq.trans
      Subspace.dual_finrank_eq

end TauCeti.Module
