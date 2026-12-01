/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Basic
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Range

/-!
# Nilpotence detected by joint eigenvectors

On a finite-dimensional space, a commuting endomorphism that kills every joint eigenvector of a
triangularizable commuting family has zero power at the dimension of the space. Indeed, the range
of this power would otherwise contain a joint eigenvector, although the kernel has stabilized.

For a triangularizable representation of a commutative algebra this detects nilpotence by the
characters occurring in the space. For a polynomial it suffices that the operators assigned to the
variables are triangularizable. Over an algebraically closed field these hypotheses are automatic.
-/

public section

open Module

open MvPolynomial in
/-- If each variable acts on a vector by a scalar, each polynomial acts on that vector by its
value at those scalars. -/
theorem MvPolynomial.algHom_apply_eq_aeval_smul_of_jointEigenvector
    {R M ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    (ρ : MvPolynomial ι R →ₐ[R] End R M) {χ : ι → R} {v : M}
    (hχ : ∀ i, ρ (X i) v = χ i • v) (P : MvPolynomial ι R) :
    ρ P v = aeval χ P • v := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [-algebraMap_eq, C_eq_algebraMap, Module.algebraMap_end_apply]
  | add p q hp hq => simp [hp, hq, add_smul]
  | mul_X p i hp => simp [hχ, hp, smul_smul, mul_comm]

private theorem eq_zero_of_pow_eq_zero_of_apply_eq_smul
    {R M : Type*} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M] [IsTorsionFree R M]
    {f : End R M} {n : ℕ} {c : R} {v : M} (hf : f ^ n = 0) (hv : v ≠ 0) (h : f v = c • v) :
    c = 0 :=
  (End.HasEigenvalue.isNilpotent_of_isNilpotent ⟨n, hf⟩
    (End.hasEigenvalue_of_hasEigenvector ⟨End.mem_eigenspace_iff.mpr h, hv⟩)).eq_zero

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- A commuting endomorphism that kills all joint eigenvectors of a commuting triangularizable
family has zero power at the dimension of the space. -/
theorem TauCeti.pow_finrank_eq_zero_of_forall_jointEigenvector_apply_eq_zero {A : ι → End K V}
    (hA : Pairwise fun i j ↦ Commute (A i) (A j))
    (htri : ∀ i, ⨆ μ : K, (A i).maxGenEigenspace μ = ⊤)
    {f : End K V} (hf : ∀ i, Commute f (A i))
    (hkill : ∀ (χ : ι → K) (v : V), v ≠ 0 → (∀ i, A i v = χ i • v) → f v = 0) :
    f ^ finrank K V = 0 := by
  by_contra h
  obtain ⟨χ, v, hv, hχ⟩ := TauCeti.exists_jointEigenvector_mem_range_of_pairwise_commute
    hA htri (fun i ↦ (hf i).pow_left _) h
  have hsucc : (f ^ (finrank K V + 1)) v = 0 := by
    rw [pow_succ', mul_apply_eq_comp]
    exact hkill χ _ hv hχ
  exact hv (End.ker_pow_le_ker_pow_finrank f _ hsucc)

/-- In a finite-dimensional representation of a commutative algebra by triangularizable operators,
the power of an element at the dimension of the representation acts as zero exactly when every
character occurring on a joint eigenvector vanishes on that element. -/
theorem AlgHom.pow_finrank_eq_zero_iff_forall_apply_eq_zero_of_jointEigenvector
    {A : Type*} [CommSemiring A] [Algebra K A] (ρ : A →ₐ[K] Module.End K V)
    (htri : ∀ b, ⨆ μ : K, (ρ b).maxGenEigenspace μ = ⊤) (a : A) :
    ρ a ^ finrank K V = 0 ↔ ∀ χ : A →ₐ[K] K,
      (∃ v : V, v ≠ 0 ∧ ∀ b, ρ b v = χ b • v) → χ a = 0 := by
  constructor
  · rintro hp χ ⟨v, hv, hχ⟩
    exact eq_zero_of_pow_eq_zero_of_apply_eq_smul hp hv (hχ a)
  · intro h
    apply TauCeti.pow_finrank_eq_zero_of_forall_jointEigenvector_apply_eq_zero (A := fun b ↦ ρ b)
      (fun i j _ ↦ (Commute.all i j).map ρ) htri
      (fun b ↦ (Commute.all a b).map ρ)
    intro μ v hv hμ
    let χ := ρ.eigenvalueHomOfJointEigenvector μ v hv (fun b ↦ End.mem_eigenspace_iff.mpr (hμ b))
    have hχ (b : A) : χ b = μ b := ρ.eigenvalueHomOfJointEigenvector_apply μ v hv _ b
    have ha := h χ ⟨v, hv, fun b ↦ (hχ b).symm ▸ hμ b⟩
    rw [hμ, ← hχ, ha, zero_smul]

open MvPolynomial in
/-- For triangularizable images of the variables, a polynomial raised to the space dimension acts
as zero exactly when it vanishes at every tuple of joint eigenvalues. -/
theorem MvPolynomial.pow_finrank_eq_zero_iff_forall_aeval_eq_zero_of_jointEigenvector
    (ρ : MvPolynomial ι K →ₐ[K] End K V)
    (htri : ∀ i, ⨆ μ : K, (ρ (X i)).maxGenEigenspace μ = ⊤) (P : MvPolynomial ι K) :
    ρ P ^ finrank K V = 0 ↔ ∀ χ : ι → K,
      (∃ v : V, v ≠ 0 ∧ ∀ i, ρ (X i) v = χ i • v) → aeval χ P = 0 := by
  constructor
  · rintro hp χ ⟨v, hv, hχ⟩
    exact eq_zero_of_pow_eq_zero_of_apply_eq_smul hp hv
      (algHom_apply_eq_aeval_smul_of_jointEigenvector ρ hχ P)
  · intro h
    apply TauCeti.pow_finrank_eq_zero_of_forall_jointEigenvector_apply_eq_zero
      (A := fun i ↦ ρ (X i)) (fun i j _ ↦ (Commute.all (X i) (X j)).map ρ) htri
      (fun i ↦ (Commute.all P (X i)).map ρ)
    intro χ v hv hχ
    rw [algHom_apply_eq_aeval_smul_of_jointEigenvector ρ hχ, h χ ⟨v, hv, hχ⟩, zero_smul]
