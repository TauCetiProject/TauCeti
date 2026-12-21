/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.ExtendScalars.Basic
public import TauCeti.Algebra.Category.FrobeniusModuleCat.Presentation
public import TauCeti.Algebra.Group.Action.Pow
public import TauCeti.Algebra.SkewMonoidAlgebra.Basic

/-!
# Scalar extension of cyclic vectors

The iterated Frobenius basis extends by tensoring with the coefficient field.
The associated monic operator has the images of the original coefficients.
-/

public section

open Module Multiplicative SkewMonoidAlgebra
open scoped ChangeOfRings

universe u

namespace TauCeti.FrobeniusModuleCat

variable {K L : Type u} [Field K] [Field L]
  [MulSemiringAction (Multiplicative ℤ) K] [MulSemiringAction (Multiplicative ℤ) L]

local notation "σK" => MulSemiringAction.toRingEquiv (Multiplicative ℤ) K (ofAdd (1 : ℤ))
local notation "σL" => MulSemiringAction.toRingEquiv (Multiplicative ℤ) L (ofAdd (1 : ℤ))

/-- Extending scalars along a shift-equivariant field embedding sends a cyclic vector `e` to the
cyclic vector `1 ⊗ e`, and applies the coefficient map to its cyclic operator. -/
theorem isCyclicVector_extendScalars (f : K →+* L)
    (hf : f.comp (σK : K →+* K) = (σL : L →+* L).comp f)
    {M : FrobeniusModuleCat (σK : K →+* K)} {n : ℕ} {e : M.carrier}
    (h : IsCyclicVector K M.frobenius.toAddMonoidHom n e) :
    letI := f.toAlgebra
    ∃ h' : IsCyclicVector L ((extendScalars f hf).obj M).frobenius.toAddMonoidHom n
        ((1 : L) ⊗ₜ[K] e),
      SkewPolynomial.toLaurent L (cyclicOperator h') =
        SkewMonoidAlgebra.mapRingHom (mulSemiringActionHomOfComp f hf)
          (SkewPolynomial.toLaurent K (cyclicOperator h)) := by
  let := f.toAlgebra
  let eL : ((extendScalars f hf).obj M).carrier := (1 : L) ⊗ₜ[K] e
  have hiter (j : ℕ) :
      ((extendScalars f hf).obj M).frobenius^[j] eL = (1 : L) ⊗ₜ[K] (M.frobenius^[j] e) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have hstep : ((extendScalars f hf).obj M).frobenius
          (((extendScalars f hf).obj M).frobenius^[j] eL) =
          (1 : L) ⊗ₜ[K] (M.frobenius (M.frobenius^[j] e)) := by
        rw [ih]
        have hf' := extendScalars_frobenius_tmul f hf M 1 (M.frobenius^[j] e)
        rw [map_one (σL : L →+* L)] at hf'
        exact hf'
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hstep]
  let bL : Basis (Fin n) L (((extendScalars f hf).obj M).carrier) := h.basis.baseChange L
  have hbL (j : Fin n) : bL j = ((extendScalars f hf).obj M).frobenius^[j.val] eL := by
    have h1 : bL j = (1 : L) ⊗ₜ[K] h.basis j := h.basis.baseChange_apply L j
    have h2 : h.basis j = M.frobenius^[j.val] e := by
      rw [← LinearMap.toAddMonoidHom_coe M.frobenius]
      exact h.basis_apply j
    rw [h1, h2, ← hiter j.val]
  have h' : IsCyclicVector L ((extendScalars f hf).obj M).frobenius.toAddMonoidHom n eL :=
    IsCyclicVector.of_basis bL fun j ↦
      (hbL j).trans
        (congrFun (AddMonoid.End.coe_pow _
          (((extendScalars f hf).obj M).frobenius.toAddMonoidHom) j.val) eL).symm
  refine ⟨h', ?_⟩
  ext a
  rw [coeff_mapRingHom, ← ofAdd_toAdd a]
  by_cases ha : 0 ≤ a.toAdd
  · rw [SkewPolynomial.coeff_toLaurent_of_nonneg _ ha,
      SkewPolynomial.coeff_toLaurent_of_nonneg _ ha,
      coeff_cyclicOperator h' a.toAdd.toNat, coeff_cyclicOperator h a.toAdd.toNat]
    by_cases hlt : a.toAdd.toNat < n
    · rw [dite_eq_left hlt, dite_eq_left hlt, map_neg]
      congr 1
      have hbasis_eq : h'.basis = bL :=
        Basis.eq_of_apply_eq fun j ↦ by
          rw [hbL, ← LinearMap.toAddMonoidHom_coe ((extendScalars f hf).obj M).frobenius]
          exact h'.basis_apply j
      rw [hbasis_eq, hiter n]
      have hrepr := h.basis.baseChange_repr_tmul L 1 (M.frobenius^[n] e) ⟨a.toAdd.toNat, hlt⟩
      rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra, mul_one] at hrepr
      rw [mulSemiringActionHomOfComp_apply]
      exact hrepr
    · rw [dite_eq_right hlt, dite_eq_right hlt]
      split_ifs <;> simp
  · rw [SkewPolynomial.coeff_toLaurent_eq_zero_of_neg _ (not_le.mp ha),
      SkewPolynomial.coeff_toLaurent_eq_zero_of_neg _ (not_le.mp ha), map_zero]

end TauCeti.FrobeniusModuleCat
