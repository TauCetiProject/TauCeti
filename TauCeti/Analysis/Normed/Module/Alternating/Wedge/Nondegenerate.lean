/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Specializations
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Logic.Equiv.Fintype
import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Covectors
import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Append

/-!
# Nondegeneracy of the wedge pairing

On a real normed space `E` of dimension `k + l`, an alternating `k`-form `φ` with values in a normed
space is determined by its wedge products with the real `l`-forms: if `φ ∧ ω` vanishes on one basis
of `E` for every real `l`-form `ω`, then `φ = 0`
(`ContinuousAlternatingMap.eq_zero_of_forall_pairedWedge_apply_basis_eq_zero`). No inner product and
no orientation is used. The wedge product is taken for any pairing `μ` of the coefficients with `ℝ`
such that `μ x 1 = 0` only for `x = 0`, such as scalar multiplication; for real forms and
multiplication it is `ContinuousAlternatingMap.wedge`.

For distinct basis vectors `b (s 0), …, b (s (k - 1))`, wedging with the product of the coordinate
covectors of the remaining `l` basis vectors reads off the coefficient
`φ (b (s 0), …, b (s (k - 1)))`, up to the sign of a permutation.
-/

public section

open Equiv

namespace ContinuousAlternatingMap

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {k l : ℕ}

/-- **The wedge pairing is nondegenerate.** On a space with a basis `b` indexed by `Fin (k + l)`, a
`k`-form `φ` whose wedge product with every real `l`-form vanishes on `b` is zero. The wedge product
is taken for a pairing `μ` of the coefficients of `φ` with `ℝ` such that `μ x 1 = 0` only for
`x = 0`. -/
theorem eq_zero_of_forall_pairedWedge_apply_basis_eq_zero (μ : F →L[ℝ] ℝ →L[ℝ] G)
    (hμ : ∀ x, μ x 1 = 0 → x = 0) (b : Module.Basis (Fin (k + l)) ℝ E) {φ : E [⋀^Fin k]→L[ℝ] F}
    (h : ∀ ω : E [⋀^Fin l]→L[ℝ] ℝ, pairedWedge μ μ.continuous₂ φ ω b = 0) : φ = 0 := by
  have : FiniteDimensional ℝ E := Module.Finite.of_basis b
  refine toAlternatingMap_injective (b.ext_alternating fun s hs ↦ ?_)
  -- Extend the injective tuple of indices `s` to a permutation `σ` of all indices.
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (Fin.castAdd l) s
    (fun i j h ↦ Fin.ext (by simpa using congrArg Fin.val h)) hs
  -- The product of the coordinate covectors of the remaining basis vectors.
  let ω : E [⋀^Fin l]→L[ℝ] ℝ :=
    wedgeCovectors fun j ↦ LinearMap.toContinuousLinearMap (b.coord (σ (Fin.natAdd k j)))
  have hb : (b ∘ σ : Fin (k + l) → E) =
      Fin.append (fun i ↦ b (s i)) (fun j ↦ b (σ (Fin.natAdd k j))) := by
    funext i
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) i
    · rw [Fin.append_left, Function.comp_apply, hσ]
    · rw [Fin.append_right, Function.comp_apply]
  have hω (y : Fin l → E) (i : Fin k) (j : Fin l) :
      ω (Function.update y j (b (s i))) = 0 := by
    rw [wedgeCovectors_apply]
    refine Matrix.det_eq_zero_of_column_eq_zero j fun m ↦ ?_
    have hne : σ (Fin.castAdd l i) ≠ σ (Fin.natAdd k m) :=
      σ.injective.ne (Fin.ne_of_val_ne (by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega))
    simp [← hσ, Finsupp.single_eq_of_ne hne.symm]
  have hω₁ : ω (fun j ↦ b (σ (Fin.natAdd k j))) = 1 := by
    rw [wedgeCovectors_apply, ← Matrix.det_one (n := Fin l) (R := ℝ)]
    congr 1
    ext m j
    simp [Matrix.one_apply, Finsupp.single_apply]
  have hval : pairedWedge μ μ.continuous₂ φ ω (b ∘ σ) = μ (φ fun i ↦ b (s i)) 1 := by
    rw [hb, pairedWedge_apply_append_of_forall _ _ _ _ _ _ hω, hω₁]
  have hperm : pairedWedge μ μ.continuous₂ φ ω (b ∘ σ) = 0 := by
    have hσ' := (pairedWedge μ μ.continuous₂ φ ω).toAlternatingMap.map_perm b σ
    rw [coe_toAlternatingMap, h ω, smul_zero] at hσ'
    exact hσ'
  exact hμ _ (hval.symm.trans hperm)

end ContinuousAlternatingMap
