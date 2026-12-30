/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Finite.MatrixCoefficient
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.TensorFiltration.Basic

/-!
# Testing a tensor filtration on generators

Strictness propagates equality on a family of comodules to subquotients of their finite direct
sums. Applying this to the tensor powers of a comodule whose coefficients generate the bialgebra
shows that its filtration determines the tensor filtration.
-/

public section

open CategoryTheory MonoidalCategory Limits

namespace TauCeti.TensorFiltration

universe u v

variable {k : Type u} {H : Type v} [Field k] [Semiring H] [Bialgebra k H]
  {F G : TensorFiltration k H}

/-- Agreement at one step on a family passes to every comodule whose matrix coefficients
lie in the sum of the coefficient spaces of the family. -/
theorem step_eq_of_matrixCoefficientSubmodule_le_iSup {ι : Type*}
    {M : ι → FGComoduleCat.{u, v, u} k H} {N : FGComoduleCat.{u, v, u} k H} {a : ℤ}
    (h : ∀ i, F.step (M i) a = G.step (M i) a)
    (hN : Comodule.matrixCoefficientSubmodule (R := k) (C := H) (M := N) ≤
      ⨆ i, Comodule.matrixCoefficientSubmodule (R := k) (C := H) (M := M i)) :
    F.step N a = G.step N a := by
  let _ : AddCommGroup H := Module.addCommMonoidToAddCommGroup k
  -- Reindex a finite subfamily in the universe of the subquotient criterion.
  obtain ⟨s, hs⟩ := ((Submodule.fg_iff_compact _).mp (Module.Finite.iff_fg.mp inferInstance)
    ).exists_finset_of_le_iSup _ hN
  let e := (Fintype.equivFin s).symm
  rw [iSup_subtype', ← e.iSup_comp] at hs
  obtain ⟨κ, _, g, Z, i, p, _, _⟩ :=
    FGComoduleCat.exists_mono_epi_of_matrixCoefficientSubmodule_le_iSup (F := fun j ↦ M (e j)) hs
  have hsum : F.step (⨁ fun j : κ ↦ M (e (g j))) a = G.step (⨁ fun j : κ ↦ M (e (g j))) a := by
    ext x
    simp only [mem_step_biproduct_iff, h]
  rw [← F.map_step_of_epi p a, ← G.map_step_of_epi p a]
  rw [← F.comap_step_of_mono i a, ← G.comap_step_of_mono i a, hsum]

/-- A comodule whose matrix coefficients generate the bialgebra as an algebra determines
every tensor filtration. -/
theorem ext_of_matrixCoefficientSubalgebra_eq_top {M : FGComoduleCat.{u, v, u} k H}
    (hM : Comodule.matrixCoefficientSubalgebra (R := k) (C := H) (M := M) = ⊤)
    (h : ∀ a, F.step M a = G.step M a) : F = G := by
  have hpow (n : ℕ) : ∀ a, F.step (tensorPow M n) a = G.step (tensorPow M n) a := by
    induction n with
    | zero =>
      intro a
      rw [tensorPow_zero, F.step_tensorUnit, G.step_tensorUnit]
    | succ n ih =>
      intro a
      rw [tensorPow_succ, F.step_tensorObj, G.step_tensorObj]
      simp only [h, ih]
  apply TensorFiltration.ext
  funext N a
  refine step_eq_of_matrixCoefficientSubmodule_le_iSup (fun n ↦ hpow n a) ?_
  rw [FGComoduleCat.iSup_matrixCoefficientSubmodule_tensorPow, hM, Algebra.top_toSubmodule]
  exact le_top

end TauCeti.TensorFiltration
