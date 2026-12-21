/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import TauCeti.Analysis.Polynomial.SymmetricPower
import TauCeti.Topology.Instances.Matrix

/-!
# Measurability of symmetric functions of the characteristic roots

A measurable function of `n` complex numbers that is invariant under permutations, evaluated at
the characteristic roots of a complex `n × n` matrix listed with multiplicity in any order, is
measurable in the matrix (`TauCeti.measurable_comp_of_charpoly_eq_prod`). The function descends
along the continuous surjection from roots to the lower coefficients of the monic polynomial they
cut out, and a descended function is measurable by the Lusin–Souslin theorem.
-/

public section

noncomputable section

open Matrix Polynomial

namespace TauCeti

variable {n : ℕ}

/-- A measurable function of `n` complex numbers that is invariant under permutations, evaluated
at the characteristic roots of a matrix listed with multiplicity in any order, is measurable in
the matrix. -/
theorem measurable_comp_of_charpoly_eq_prod {β : Type*} [MeasurableSpace β]
    {F : (Fin n → ℂ) → β} (hF : Measurable F)
    (hsymm : ∀ (σ : Equiv.Perm (Fin n)) (z : Fin n → ℂ), F (z ∘ σ) = F z)
    {Λ : Matrix (Fin n) (Fin n) ℂ → Fin n → ℂ} (hΛ : ∀ A, A.charpoly = ∏ i, (X - C (Λ A i))) :
    Measurable fun A ↦ F (Λ A) := by
  -- `F` descends along the continuous surjection from roots to the lower coefficients of
  -- the monic polynomial they cut out, and a descended function is measurable by Lusin–Souslin.
  let coef : (Fin n → ℂ) → (Fin n → ℂ) := fun z ↦ Sym.coeffEquiv ℂ n (Sym.ofFn z)
  have hcont : Continuous coef := Sym.continuous_coeffEquiv_comp_ofFn
  have hsurj : Function.Surjective coef :=
    (Sym.coeffEquiv ℂ n).surjective.comp Sym.ofFn_surjective
  let G : (Fin n → ℂ) → β := fun c ↦ F (Function.surjInv hsurj c)
  have hGF : G ∘ coef = F := by
    funext z
    obtain ⟨σ, hσ⟩ := Sym.ofFn_eq_ofFn_iff.1
      ((Sym.coeffEquiv ℂ n).injective (Function.surjInv_eq hsurj (coef z)))
    calc G (coef z) = F (Function.surjInv hsurj (coef z) ∘ σ) := (hsymm σ _).symm
      _ = F z := by rw [hσ]
  have hG : Measurable G :=
    (hcont.measurable.measurable_comp_iff_of_surjective hsurj).1 (hGF ▸ hF)
  have hcoef (A : Matrix (Fin n) (Fin n) ℂ) :
      coef (Λ A) = fun i : Fin n ↦ A.charpoly.coeff (i : ℕ) := by
    funext i
    simp only [coef, Sym.coeffEquiv_ofFn_apply, hΛ A]
  have hcomp : (fun A ↦ F (Λ A)) =
      G ∘ fun A : Matrix (Fin n) (Fin n) ℂ ↦ fun i : Fin n ↦ A.charpoly.coeff (i : ℕ) := by
    funext A
    rw [Function.comp_apply, ← hcoef, ← Function.comp_apply (f := G), hGF]
  rw [hcomp]
  exact hG.comp (continuous_pi fun i : Fin n ↦
    continuous_charpoly_coeff (n := Fin n) (R := ℂ) (i : ℕ)).measurable

end TauCeti
