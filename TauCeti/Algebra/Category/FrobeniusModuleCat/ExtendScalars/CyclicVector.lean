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
The associated monic operator has the images of the original coefficients. Over a field with
an infinite-order shift, every finite-dimensional module admits a cyclic presentation after
equivariant scalar extension to a nontrivial commutative ring.
-/

public section

open Module Multiplicative SkewMonoidAlgebra
open scoped ChangeOfRings

universe u

namespace TauCeti.FrobeniusModuleCat

section CyclicVector

variable {K L : Type u} [CommRing K] [CommRing L]
  [MulSemiringAction (Multiplicative ℤ) K] [MulSemiringAction (Multiplicative ℤ) L]

local notation "σK" => MulSemiringAction.toRingEquiv (Multiplicative ℤ) K (ofAdd (1 : ℤ))
local notation "σL" => MulSemiringAction.toRingEquiv (Multiplicative ℤ) L (ofAdd (1 : ℤ))

private theorem cyclicBasis_baseChange_apply (f : K →+* L)
    (hf : f.comp (σK : K →+* K) = (σL : L →+* L).comp f)
    {M : FrobeniusModuleCat (σK : K →+* K)} {n : ℕ} {e : M.carrier}
    (h : IsCyclicVector K M.frobenius.toAddMonoidHom n e) (j : Fin n) :
    let := f.toAlgebra
    h.basis.baseChange L j =
      ((extendScalars f hf).obj M).frobenius^[j.val] ((1 : L) ⊗ₜ[K] e) := by
  let := f.toAlgebra
  exact (h.basis.baseChange_apply L j).trans
    ((congrArg (fun y ↦ (1 : L) ⊗ₜ[K] y) (h.basis_apply_frobenius j)).trans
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
    (congrFun (FunLike.coe_pow_eq_iterate (F := AddMonoid.End _)
      (((extendScalars f hf).obj M).frobenius.toAddMonoidHom) j.val) _).symm

/-- The Laurent cyclic operator of the extended cyclic vector is obtained by mapping the
original coefficients along the equivariant ring homomorphism. -/
theorem toLaurent_cyclicOperator_extendScalars (f : K →+* L)
    (hf : f.comp (σK : K →+* K) = (σL : L →+* L).comp f)
    {M : FrobeniusModuleCat (σK : K →+* K)} {n : ℕ} {e : M.carrier}
    (h : IsCyclicVector K M.frobenius.toAddMonoidHom n e) :
    SkewPolynomial.toLaurent L (cyclicOperator (isCyclicVector_extendScalars f hf h)) =
      SkewMonoidAlgebra.mapRingHom (f.toMulSemiringActionHomOfComp hf)
        (SkewPolynomial.toLaurent K (cyclicOperator h)) := by
  let := f.toAlgebra
  let h' := isCyclicVector_extendScalars f hf h
  have hbasis_eq : h'.basis = h.basis.baseChange L := by
    refine Basis.eq_of_apply_eq fun j ↦ ?_
    exact (h'.basis_apply_frobenius j).trans (cyclicBasis_baseChange_apply f hf h j).symm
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
      rw [RingHom.toMulSemiringActionHomOfComp_apply]
      exact hrepr
    · rw [dite_eq_right hlt, dite_eq_right hlt]
      split_ifs <;> simp
  · rw [SkewPolynomial.coeff_toLaurent_eq_zero_of_neg _ (not_le.mp ha),
      SkewPolynomial.coeff_toLaurent_eq_zero_of_neg _ (not_le.mp ha), map_zero]

end CyclicVector

section CyclicPresentation

variable {K : Type u} [Field K] [MulSemiringAction (Multiplicative ℤ) K]

local notation "σK" => MulSemiringAction.toRingEquiv (Multiplicative ℤ) K (ofAdd (1 : ℤ))

/-- A finite-dimensional module over a field with infinite-order shift admits a cyclic
presentation after equivariant scalar extension to a nontrivial commutative ring. -/
theorem hasCyclicPresentation_extendScalars_of_not_isOfFinOrder
    {R : Type u} [CommRing R] [Nontrivial R] [MulSemiringAction (Multiplicative ℤ) R]
    (f : K →+* R)
    (hf : f.comp (σK : K →+* K) =
      (MulSemiringAction.toRingEquiv (Multiplicative ℤ) R (ofAdd (1 : ℤ)) : R →+* R).comp f)
    (M : FrobeniusModuleCat (σK : K →+* K)) [FiniteDimensional K M.carrier]
    (hσK : ¬ IsOfFinOrder σK) : ((extendScalars f hf).obj M).HasCyclicPresentation := by
  obtain ⟨e, he⟩ := exists_cyclicVector M hσK
  exact hasCyclicPresentation_of_isCyclicVector (isCyclicVector_extendScalars f hf he)

end CyclicPresentation

end TauCeti.FrobeniusModuleCat
