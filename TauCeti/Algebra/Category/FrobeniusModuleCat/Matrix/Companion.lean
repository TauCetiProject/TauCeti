/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.Matrix.Category
public import TauCeti.Algebra.SkewPolynomial.Companion
public import TauCeti.LinearAlgebra.CyclicVector

/-!
# Companion systems of skew polynomials

In a companion system of size `n + 1`, the first `n + 1` iterates of the first coordinate
vector give the standard basis. The next iterate is the linear combination of that basis
with coefficients `-p.coeff i` for `i : Fin (n + 1)`. A unique horizontal isomorphism
sends the first coordinate vector to a chosen cyclic vector exactly when the coordinates
of its next iterate in the cyclic basis agree with those coefficients.

For the cyclic presentation of difference modules, see Ramis, Sauloy and Zhang,
*Local analytic classification of q-difference equations*, §2.1.1.
-/

public noncomputable section

open CategoryTheory Function Matrix Module

namespace TauCeti

variable {R : Type*} [CommRing R] {σ : R →+* R} {n : ℕ}
  (p : SkewPolynomial R)

namespace MatrixDifferenceSystem

/-- The size-`n + 1` system with inverse coefficient matrix equal to the companion matrix
of the first `n + 1` coefficients of a skew polynomial with unit constant coefficient.
The coordinate size and matrix are exposed so that the standard basis can be used in the
realization. -/
abbrev ofCompanion (n : ℕ) (σ : R →+* R) (h₀ : IsUnit (p.coeff 0)) : MatrixDifferenceSystem σ :=
  ⟨n + 1, (Matrix.GeneralLinearGroup.mk'' (p.companion (n + 1))
    (by
      rw [SkewPolynomial.det_companion_succ]
      exact ((isUnit_one (M := R)).neg.pow _).mul h₀))⁻¹⟩

/-- The standard coordinate basis of the companion module. -/
def ofCompanionBasis (n : ℕ) (h₀ : IsUnit (p.coeff 0)) :
    Basis (Fin (n + 1)) R (ofCompanion p n σ h₀).toFrobeniusModule.carrier :=
  Pi.basisFun R _

/-- The standard coordinate basis vector is one at its index and zero elsewhere. -/
theorem ofCompanionBasis_apply (h₀ : IsUnit (p.coeff 0)) (i : Fin (n + 1)) :
    ofCompanionBasis p n (σ := σ) h₀ i = Pi.single i 1 := by
  exact Pi.basisFun_apply _ _ _

/-- The system matrix in the companion basis is the defining system matrix. -/
@[simp] theorem systemMatrix_ofCompanionBasis (h₀ : IsUnit (p.coeff 0)) :
    (ofCompanion p n σ h₀).toFrobeniusModule.systemMatrix
      (ofCompanionBasis p n h₀) = (ofCompanion p n σ h₀).matrix :=
  systemMatrix_toFrobeniusModule _

variable (h₀ : IsUnit (p.coeff 0))

local notation "b" => ofCompanionBasis p n (σ := σ) h₀

/-- Frobenius sends each companion basis vector before the last to its successor. -/
@[simp] theorem ofCompanion_frobenius_basis_castSucc (j : Fin n) :
    (ofCompanion p n σ h₀).toFrobeniusModule.frobenius
      (b j.castSucc) = b j.succ := by
  rw [FrobeniusModuleCat.frobenius_basis _ b,
    systemMatrix_ofCompanionBasis, inv_inv, Matrix.GeneralLinearGroup.val_mk'']
  simp only [SkewPolynomial.companion_apply_castSucc]
  rw [Finset.sum_eq_single j.succ]
  · simp only [↓reduceIte, one_smul]
  · intro i _ hi
    simp only [Ne.symm hi, ↓reduceIte, zero_smul]
  · simp

/-- Frobenius sends the last companion basis vector to the combination with coefficients
given by the last column of the companion matrix. -/
@[simp] theorem ofCompanion_frobenius_basis_last :
    (ofCompanion p n σ h₀).toFrobeniusModule.frobenius (b (Fin.last n)) =
      ∑ i : Fin (n + 1), -p.coeff i • b i := by
  rw [FrobeniusModuleCat.frobenius_basis _ b,
    systemMatrix_ofCompanionBasis, inv_inv, Matrix.GeneralLinearGroup.val_mk'']
  simp only [SkewPolynomial.companion_apply_last]

/-- Standard basis vectors are iterates of the first vector. -/
theorem ofCompanion_iterate_basis (j : Fin (n + 1)) :
    (ofCompanion p n σ h₀).toFrobeniusModule.frobenius^[j.val]
      (b 0) = b j := by
  refine Fin.induction rfl (fun j ih ↦ ?_) j
  rw [Fin.val_succ, iterate_succ_apply', ← Fin.val_castSucc, ih]
  exact ofCompanion_frobenius_basis_castSucc p h₀ j

/-- The first coordinate vector is cyclic in the companion system. -/
theorem isCyclicVector_ofCompanion :
    IsCyclicVector R (ofCompanion p n σ h₀).toFrobeniusModule.frobenius.toAddMonoidHom
      (n + 1) (b 0) := by
  apply IsCyclicVector.of_basis b
  intro j
  exact ((congrFun (AddMonoid.End.coe_pow _ _ j.val) _).trans
    (ofCompanion_iterate_basis p (σ := σ) h₀ j)).symm

/-- The next iterate is the linear combination given by the negatives of the first
`n + 1` coefficients of the skew polynomial. -/
theorem ofCompanion_iterate_succ :
    (ofCompanion p n σ h₀).toFrobeniusModule.frobenius^[n + 1] (b 0) =
      ∑ i : Fin (n + 1), -p.coeff i • b i := by
  have hlast := ofCompanion_iterate_basis p (σ := σ) h₀ (Fin.last n)
  simp only [Fin.val_last] at hlast
  rw [iterate_succ_apply', hlast, ofCompanion_frobenius_basis_last]

end MatrixDifferenceSystem

namespace FrobeniusModuleCat

open MatrixDifferenceSystem

variable {M : FrobeniusModuleCat σ} {v : M.carrier}
  (h : IsCyclicVector R M.frobenius.toAddMonoidHom (n + 1) v)

/-- The inverse system matrix in a cyclic basis equals the companion matrix of size `n + 1`
exactly when the first `n + 1` coefficients are the negatives of the coordinates of the next
iterate. -/
theorem systemMatrix_inv_val_eq_companion_iff :
    ((M.systemMatrix h.basis)⁻¹).val = p.companion (n + 1) ↔
      ∀ i : Fin (n + 1), h.basis.repr (M.frobenius^[n + 1] v) i = -p.coeff i := by
  have hb (i : Fin (n + 1)) : h.basis i = M.frobenius^[i.val] v := by
    exact (congrFun (IsCyclicVector.coe_basis h) i).trans
      (congrFun (AddMonoid.End.coe_pow _ _ i.val) v)
  have hentry (i j : Fin (n + 1)) :
      ((M.systemMatrix h.basis)⁻¹).val i j = h.basis.repr (M.frobenius (h.basis j)) i := by
    rw [M.frobenius_basis h.basis j, Basis.repr_sum_self]
  refine ⟨fun hm i ↦ ?_, fun hc ↦ Matrix.ext fun i j ↦ ?_⟩
  · have hlast := congrArg (fun A ↦ A i (Fin.last n)) hm
    simpa only [hentry, hb (Fin.last n), Fin.val_last, ← iterate_succ_apply',
      SkewPolynomial.companion_apply_last] using hlast
  · induction j using Fin.lastCases with
    | last => simpa only [hentry, hb (Fin.last n), Fin.val_last, ← iterate_succ_apply',
        SkewPolynomial.companion_apply_last] using hc i
    | cast j =>
      have hnext : M.frobenius (h.basis j.castSucc) = h.basis j.succ := by
        simp only [hb, Fin.val_castSucc, Fin.val_succ, iterate_succ_apply']
      rw [hentry, hnext, Basis.repr_self_apply, SkewPolynomial.companion_apply_castSucc]

private theorem systemMatrix_eq_ofCompanion (h₀ : IsUnit (p.coeff 0))
    (hc : ∀ i : Fin (n + 1), h.basis.repr (M.frobenius^[n + 1] v) i = -p.coeff i) :
    M.systemMatrix h.basis = (ofCompanion p n σ h₀).matrix := by
  apply inv_injective
  apply Units.ext
  rw [inv_inv, Matrix.GeneralLinearGroup.val_mk'']
  exact (systemMatrix_inv_val_eq_companion_iff p h).mpr hc

/-- The basis map from the companion module to a cyclic module is a horizontal isomorphism
when the coordinates of the next iterate agree with the last column of the companion matrix. -/
def ofCompanionIso (h₀ : IsUnit (p.coeff 0))
    (hc : ∀ i : Fin (n + 1), h.basis.repr (M.frobenius^[n + 1] v) i = -p.coeff i) :
    (ofCompanion p n σ h₀).toFrobeniusModule ≅ M := by
  have hsystem : ofCompanion p n σ h₀ = ⟨n + 1, M.systemMatrix h.basis⟩ :=
    congrArg (fun A ↦ (⟨n + 1, A⟩ : MatrixDifferenceSystem σ))
      (systemMatrix_eq_ofCompanion p h h₀ hc).symm
  exact (realization σ).mapIso (eqToIso hsystem) ≪≫ realizationIso M h.basis

/-- The comparison isomorphism sends the standard basis vectors to the cyclic basis. -/
@[simp] theorem ofCompanionIso_hom_apply (h₀ : IsUnit (p.coeff 0)) (hc) (i : Fin (n + 1)) :
    (ofCompanionIso p h h₀ hc).hom.hom.f.hom (ofCompanionBasis p n h₀ i) =
      h.basis i := by
  have happly (d : Basis (Fin (n + 1)) R M.carrier)
      (A : GL (Fin (n + 1)) R) (hA : M.systemMatrix d = A) :
      ((realization σ).mapIso (eqToIso (congrArg
        (fun B ↦ (⟨n + 1, B⟩ : MatrixDifferenceSystem σ)) hA.symm)) ≪≫
        realizationIso M d).hom.hom.f.hom
        (Pi.basisFun R (Fin (n + 1)) i) = d i := by
    subst A
    rw [eqToIso_refl, Functor.mapIso_refl, Iso.refl_trans, realizationIso_hom_hom_f,
      LinearEquiv.toModuleIso_hom]
    exact (Pi.basisFun R (Fin (n + 1))).equiv_apply i d (Equiv.refl _)
  exact happly h.basis _ (systemMatrix_eq_ofCompanion p h h₀ hc)

/-- A companion realization is isomorphic to a cyclic module by a map of the chosen generators
exactly when the coordinates of the next iterate agree with the last column of the companion
matrix. The generator determines that isomorphism uniquely. -/
theorem existsUnique_ofCompanionIso_iff (h₀ : IsUnit (p.coeff 0)) :
    (∃! e : (ofCompanion p n σ h₀).toFrobeniusModule ≅ M,
      e.hom.hom.f.hom (ofCompanionBasis p n h₀ 0) = v) ↔
    ∀ i : Fin (n + 1), h.basis.repr (M.frobenius^[n + 1] v) i = -p.coeff i := by
  let C := (ofCompanion p n σ h₀).toFrobeniusModule
  let d := ofCompanionBasis p n (σ := σ) h₀
  have he (f : C ⟶ M) (hf : f.hom.f.hom (d 0) = v) (k : ℕ) :
      f.hom.f.hom (C.frobenius^[k] (d 0)) = M.frobenius^[k] v := by
    have hs : Semiconj f.hom.f.hom C.frobenius M.frobenius := map_frobenius f
    rw [hs.iterate_right k (d 0), hf]
  have he_basis (f : C ⟶ M) (hf : f.hom.f.hom (d 0) = v) (j : Fin (n + 1)) :
      f.hom.f.hom (d j) = h.basis j := by
    rw [← ofCompanion_iterate_basis p (σ := σ) h₀ j, he f hf j.val]
    exact (congrFun h.coe_basis j).symm
  refine ⟨?_, fun hc ↦ ⟨ofCompanionIso p h h₀ hc, ?_, ?_⟩⟩
  · rintro ⟨e, he₀, -⟩ i
    have hrel : C.frobenius^[n + 1] (d 0) = ∑ j : Fin (n + 1), -p.coeff j • d j :=
      ofCompanion_iterate_succ p h₀
    have hsum : M.frobenius^[n + 1] v = ∑ j : Fin (n + 1), -p.coeff j • h.basis j := by
      rw [← he e.hom he₀ (n + 1), hrel, map_sum]
      simp only [map_smul, he_basis e.hom he₀]
    rw [hsum, Basis.repr_sum_self]
  · exact (ofCompanionIso_hom_apply p h h₀ hc 0).trans (congrFun h.coe_basis 0)
  · intro e he₀
    apply Iso.ext
    apply hom_ext
    apply ModuleCat.hom_injective
    apply d.ext
    intro j
    exact (he_basis e.hom he₀ j).trans (ofCompanionIso_hom_apply p h h₀ hc j).symm

end FrobeniusModuleCat
end TauCeti
