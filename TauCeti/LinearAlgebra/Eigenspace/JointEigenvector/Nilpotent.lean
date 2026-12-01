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

For a representation of a commutative algebra over an algebraically closed field this detects
nilpotence by the characters occurring in the space. For a polynomial in commuting operators it
amounts to vanishing at their joint eigenvalues. The operators can have nontrivial Jordan blocks.
-/

public section

open Module

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- A commuting endomorphism that kills all joint eigenvectors of a commuting triangularizable
family has zero power at the dimension of the space. -/
theorem TauCeti.pow_finrank_eq_zero_of_kills_jointEigenvectors {A : ι → End K V}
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

/-- In a finite-dimensional representation of a commutative algebra over an algebraically closed
field, the power of an element at the dimension of the representation acts as zero exactly when
every occurring eigencharacter vanishes on it. -/
theorem AlgHom.pow_finrank_eq_zero_iff_forall_eigencharacter [IsAlgClosed K]
    {A : Type*} [CommSemiring A] [Algebra K A] (ρ : A →ₐ[K] Module.End K V) (a : A) :
    ρ a ^ finrank K V = 0 ↔ ∀ χ : A →ₐ[K] K,
      (∃ v : V, v ≠ 0 ∧ ∀ b, ρ b v = χ b • v) → χ a = 0 := by
  constructor
  · rintro hp χ ⟨v, hv, hχ⟩
    have h : χ a ^ finrank K V • v = 0 := by
      rw [← map_pow, ← hχ, map_pow, hp, LinearMap.zero_apply]
    exact IsNilpotent.eq_zero ⟨_, (smul_eq_zero.mp h).resolve_right hv⟩
  · intro h
    apply TauCeti.pow_finrank_eq_zero_of_kills_jointEigenvectors (A := fun b ↦ ρ b)
      (fun i j _ ↦ (Commute.all i j).map ρ) (fun b ↦ End.iSup_maxGenEigenspace_eq_top (ρ b))
      (fun b ↦ (Commute.all a b).map ρ)
    intro μ v hv hμ
    let χ := ρ.eigenvalueHomOfJointEigenvector μ v hv (fun b ↦ End.mem_eigenspace_iff.mpr (hμ b))
    have hχ (b : A) : χ b = μ b := ρ.eigenvalueHomOfJointEigenvector_apply μ v hv _ b
    have ha := h χ ⟨v, hv, fun b ↦ (hχ b).symm ▸ hμ b⟩
    rw [hμ, ← hχ, ha, zero_smul]

open MvPolynomial in
/-- A polynomial in commuting operators raised to the space dimension vanishes exactly when the
polynomial vanishes at every tuple of joint eigenvalues. The representation sends the variables
to the operators. -/
theorem MvPolynomial.pow_finrank_eq_zero_iff_forall_jointEigenvalue [IsAlgClosed K]
    (ρ : MvPolynomial ι K →ₐ[K] End K V) (P : MvPolynomial ι K) :
    ρ P ^ finrank K V = 0 ↔ ∀ χ : ι → K,
      (∃ v : V, v ≠ 0 ∧ ∀ i, ρ (X i) v = χ i • v) → aeval χ P = 0 := by
  rw [ρ.pow_finrank_eq_zero_iff_forall_eigencharacter]
  constructor
  · rintro h χ ⟨v, hv, hχ⟩
    apply h (aeval χ) ⟨v, hv, ?_⟩
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C c =>
      rw [aeval_C, C_eq_algebraMap, ρ.commutes, Module.algebraMap_end_apply]
      rfl
    | add p q hp hq => simp [hp, hq, add_smul]
    | mul_X p i hp => simp [hχ, hp, smul_smul, mul_comm]
  · rintro h χ ⟨v, hv, hχ⟩
    rw [aeval_unique χ]
    exact h _ ⟨v, hv, fun i ↦ hχ (X i)⟩
