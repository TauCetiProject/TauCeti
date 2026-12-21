/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.ExtendScalars.Basic
public import TauCeti.Algebra.Category.FrobeniusModuleCat.Presentation
public import TauCeti.Algebra.Ring.Action.Int

/-!
# Scalar extension of cyclic vectors

The iterated Frobenius basis extends by tensoring with the target coefficient ring.
The associated monic operator has the images of the original coefficients.
-/

public section

open Module Multiplicative SkewMonoidAlgebra
open scoped ChangeOfRings

universe u

namespace TauCeti.FrobeniusModuleCat

variable {K L : Type u} [CommRing K] [CommRing L]
  [MulSemiringAction (Multiplicative ℤ) K] [MulSemiringAction (Multiplicative ℤ) L]

local notation "σK" => MulSemiringAction.toRingEquiv (Multiplicative ℤ) K (ofAdd (1 : ℤ))
local notation "σL" => MulSemiringAction.toRingEquiv (Multiplicative ℤ) L (ofAdd (1 : ℤ))

private theorem extendScalars_frobenius_iterate_tmul_one (f : K →+* L)
    (hf : f.comp (σK : K →+* K) = (σL : L →+* L).comp f)
    (M : FrobeniusModuleCat (σK : K →+* K)) (j : ℕ) (x : M.carrier) :
    ((extendScalars f hf).obj M).frobenius^[j] ((1 : L) ⊗ₜ[K,f] x) =
      (1 : L) ⊗ₜ[K,f] (M.frobenius^[j] x) := by
  have hs : Function.Semiconj
      (fun x ↦ (1 : L) ⊗ₜ[K,f] x) M.frobenius
      ((extendScalars f hf).obj M).frobenius := by
    intro x
    have hstep := extendScalars_frobenius_tmul f hf M 1 x
    rw [map_one (σL : L →+* L)] at hstep
    exact hstep.symm
  exact (hs.iterate_right j x).symm

private theorem cyclicBasis_baseChange_apply (f : K →+* L)
    (hf : f.comp (σK : K →+* K) = (σL : L →+* L).comp f)
    {M : FrobeniusModuleCat (σK : K →+* K)} {n : ℕ} {e : M.carrier}
    (h : IsCyclicVector K M.frobenius.toAddMonoidHom n e) (j : Fin n) :
    let := f.toAlgebra
    h.basis.baseChange L j =
      ((extendScalars f hf).obj M).frobenius^[j.val] ((1 : L) ⊗ₜ[K] e) := by
  let := f.toAlgebra
  have hb : h.basis j = M.frobenius^[j.val] e := by
    rw [← LinearMap.toAddMonoidHom_coe M.frobenius]
    exact h.basis_apply j
  exact (h.basis.baseChange_apply L j).trans
    ((congrArg (fun y ↦ (1 : L) ⊗ₜ[K] y) hb).trans
      (extendScalars_frobenius_iterate_tmul_one f hf M j.val e).symm)

/-- Equivariant scalar extension sends a cyclic vector `e` to the cyclic vector `1 ⊗ e`. -/
theorem isCyclicVector_extendScalars (f : K →+* L)
    (hf : f.comp (σK : K →+* K) = (σL : L →+* L).comp f)
    {M : FrobeniusModuleCat (σK : K →+* K)} {n : ℕ} {e : M.carrier}
    (h : IsCyclicVector K M.frobenius.toAddMonoidHom n e) :
    IsCyclicVector L ((extendScalars f hf).obj M).frobenius.toAddMonoidHom n
      ((1 : L) ⊗ₜ[K,f] e) := by
  let := f.toAlgebra
  refine IsCyclicVector.of_basis (h.basis.baseChange L) fun j ↦ ?_
  exact (cyclicBasis_baseChange_apply f hf h j).trans
    (congrFun (AddMonoid.End.coe_pow _
      (((extendScalars f hf).obj M).frobenius.toAddMonoidHom) j.val) _).symm

/-- The Laurent cyclic operator of the extended cyclic vector is obtained by mapping the
original coefficients along the equivariant ring homomorphism. -/
theorem toLaurent_cyclicOperator_extendScalars (f : K →+* L)
    (hf : f.comp (σK : K →+* K) = (σL : L →+* L).comp f)
    {M : FrobeniusModuleCat (σK : K →+* K)} {n : ℕ} {e : M.carrier}
    (h : IsCyclicVector K M.frobenius.toAddMonoidHom n e) :
    SkewPolynomial.toLaurent L (cyclicOperator (isCyclicVector_extendScalars f hf h)) =
      SkewMonoidAlgebra.mapRingHom (mulSemiringActionHomOfComp f hf)
        (SkewPolynomial.toLaurent K (cyclicOperator h)) := by
  let := f.toAlgebra
  let h' := isCyclicVector_extendScalars f hf h
  have hbasis_eq : h'.basis = h.basis.baseChange L :=
    Basis.eq_of_apply_eq fun j ↦ (h'.basis_apply j).trans
      ((congrFun (AddMonoid.End.coe_pow _
        (((extendScalars f hf).obj M).frobenius.toAddMonoidHom) j.val) _).trans
        (cyclicBasis_baseChange_apply f hf h j).symm)
  ext a
  rw [coeff_mapRingHom, ← ofAdd_toAdd a]
  by_cases ha : 0 ≤ a.toAdd
  · rw [SkewPolynomial.coeff_toLaurent_of_nonneg _ ha,
      SkewPolynomial.coeff_toLaurent_of_nonneg _ ha,
      coeff_cyclicOperator h' a.toAdd.toNat, coeff_cyclicOperator h a.toAdd.toNat]
    by_cases hlt : a.toAdd.toNat < n
    · rw [dite_eq_left hlt, dite_eq_left hlt, map_neg]
      congr 1
      rw [hbasis_eq, extendScalars_frobenius_iterate_tmul_one f hf M]
      have hrepr := h.basis.baseChange_repr_tmul L 1 (M.frobenius^[n] e) ⟨a.toAdd.toNat, hlt⟩
      rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra, mul_one] at hrepr
      rw [mulSemiringActionHomOfComp_apply]
      exact hrepr
    · rw [dite_eq_right hlt, dite_eq_right hlt]
      split_ifs <;> simp
  · rw [SkewPolynomial.coeff_toLaurent_eq_zero_of_neg _ (not_le.mp ha),
      SkewPolynomial.coeff_toLaurent_eq_zero_of_neg _ (not_le.mp ha), map_zero]

end TauCeti.FrobeniusModuleCat
