/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.JonesWenzl
public import TauCeti.Algebra.TemperleyLieb.MarkovTrace
public import TauCeti.RepresentationTheory.Symmetric.TensorAction.Basic
import TauCeti.Data.Nat.Factorial.NatCast
import TauCeti.LinearAlgebra.Matrix.Kronecker.CyclicTrace
import TauCeti.Logic.Function.Swap
import TauCeti.RepresentationTheory.NormDeformation.Basic

/-!
# The Jones–Wenzl projection at loop value `-2` is the symmetrizer

At `q = 1` the loop value `-(q + q⁻¹)` of the spin model `TauCeti.TemperleyLieb.spinRep` is `-2`,
and the generator `e i` acts on `(R²)^⊗n` as `sᵢ - 1`, where `sᵢ` exchanges the tensor factors `i`
and `i + 1`. This file proves that the Jones–Wenzl projection on `n` strands then acts as the
symmetrizer `(n!)⁻¹ ∑ σ`, the projection of `(R²)^⊗n` onto its symmetric tensors. The coefficient
ring is any commutative ring in which `n!` is a unit; this is the condition under which the
quantum integers `[1], …, [n]`, which are `±1, …, ±n` at loop value `-2`, are units.

The proof does not use faithfulness of the spin model. The projection `f` is killed on both sides by
the generators, so its image is unchanged by multiplication with each `sᵢ`, hence with every
permutation, hence with the symmetrizer `s`. On the other side `s` is killed by the image of each
generator, so it absorbs the image of `f` up to the augmentation of `f`, which is `1`.

## Main results

* `TauCeti.TemperleyLieb.commute_spinPerm_kroneckerPower`: permutations of the tensor factors
  commute with a matrix acting in every factor.
* `TauCeti.TemperleyLieb.spinGenerator_one`: at `q = 1` a generator matrix is a transposition of
  tensor factors minus the identity.
* `TauCeti.TemperleyLieb.spinRep_one_jonesWenzl`: the Jones–Wenzl projection acts as the
  symmetrizer.
* `TauCeti.TemperleyLieb.toLin_spinRep_one_jonesWenzl`: the same statement on the tensor power
  `(R²)^⊗n`, for the action of the symmetric group by permutation of the tensor factors.

## References

* G. Kuperberg, *Spiders for rank 2 Lie algebras*, Comm. Math. Phys. 180 (1996), Section 2.
* H. Wenzl, *On sequences of projections*, C. R. Math. Rep. Acad. Sci. Canada 9 (1987), 5-9.
-/

public section

open Equiv Matrix
open scoped TauCeti.TensorWord

namespace TauCeti.TemperleyLieb

variable {R : Type*} {n : ℕ}

/-! ### Permutations of the tensor factors -/

section Permutation

variable [NonAssocSemiring R]

variable (R n) in
/-- The matrix by which a permutation of the strands acts on spin configurations: its entry at
`s` and `t` is `1` when `s = t ∘ σ⁻¹`, and `0` otherwise. In the basis of `(R²)^⊗n` indexed by spin
configurations it moves the tensor factor `i` to the position `σ i`. -/
def spinPerm : Perm (Fin n) →* Matrix (Fin n → Bool) (Fin n → Bool) R :=
  permMatrixHom.comp (MulAction.toPermHom (Perm (Fin n)) (Fin n → Bool))

/-- `spinPerm` is the permutation matrix of the action on spin configurations. -/
theorem spinPerm_eq_permMatrixHom (σ : Perm (Fin n)) :
    spinPerm R n σ = permMatrixHom (piCongrLeft' (fun _ ↦ Bool) σ) := by
  rw [spinPerm, MonoidHom.comp_apply]
  congr 1
  ext s i
  rw [MulAction.toPermHom_apply, MulAction.toPerm_apply, TensorWord.smul_apply, piCongrLeft'_apply]

theorem spinPerm_apply (σ : Perm (Fin n)) (s t : Fin n → Bool) :
    spinPerm R n σ s t = if s = t ∘ σ.symm then 1 else 0 := by
  have h : t = (piCongrLeft' (fun _ ↦ Bool) σ).symm s ↔ s = t ∘ σ.symm := by
    have ht : piCongrLeft' (fun _ ↦ Bool) σ t = t ∘ σ.symm :=
      funext fun i ↦ by rw [piCongrLeft'_apply, Function.comp_apply]
    rw [Equiv.eq_symm_apply, ht, eq_comm]
  rw [spinPerm_eq_permMatrixHom, permMatrixHom_apply, Perm.inv_def, Perm.permMatrix,
    PEquiv.toMatrix_toPEquiv_apply, Pi.single_apply]
  simp only [h]

end Permutation

/-- A matrix that absorbs the adjacent transpositions on the right absorbs all permutations. -/
private theorem mul_spinPerm_eq_self [Semiring R] {A : Matrix (Fin n → Bool) (Fin n → Bool) R}
    (hA : ∀ i : Fin (n - 1),
      A * spinPerm R n (swap ⟨i, by omega⟩ ⟨i + 1, by omega⟩) = A)
    (σ : Perm (Fin n)) : A * spinPerm R n σ = A := by
  cases n with
  | zero => rw [Subsingleton.elim σ 1, map_one, mul_one]
  | succ m =>
    induction (Perm.mclosure_swap_castSucc_succ m).ge (Submonoid.mem_top σ) using
      Submonoid.closure_induction with
    | mem _ h =>
      obtain ⟨i, rfl⟩ := h
      -- By definition, `i.castSucc` and `i.succ` are the elements `i` and `i + 1` of `Fin (m + 1)`.
      exact hA i
    | one => rw [map_one, mul_one]
    | mul σ τ _ _ h h' => rw [map_mul, ← mul_assoc, h, h']

/-- The matrix of a permutation of the tensor factors of `(R²)^⊗n`, in the basis of tensor products
of the standard basis vectors, is `TauCeti.TemperleyLieb.spinPerm`. -/
theorem toLin_spinPerm [CommSemiring R] (σ : Perm (Fin n)) :
    Matrix.toLin (Basis.piTensorProduct fun _ : Fin n ↦ Pi.basisFun R Bool)
        (Basis.piTensorProduct fun _ : Fin n ↦ Pi.basisFun R Bool) (spinPerm R n σ) =
      PiTensorProduct.reindexRepresentation R (Bool → R) (Fin n) σ := by
  rw [spinPerm_eq_permMatrixHom, ← (Pi.basisFun R Bool).toMatrix_reindexRepresentation,
    Matrix.toLin_toMatrix]

/-- Permutations of the tensor factors commute with a matrix acting in every factor. -/
theorem commute_spinPerm_kroneckerPower [CommSemiring R] (σ : Perm (Fin n))
    (g : Matrix Bool Bool R) : Commute (spinPerm R n σ) (g.kroneckerPower (Fin n)) := by
  rw [spinPerm_eq_permMatrixHom, kroneckerPower_eq_kroneckerPi, commute_iff_eq]
  simpa only [symm_symm, Function.comp_def] using
    permMatrixHom_piCongrLeft'_mul_kroneckerPi σ.symm fun _ : Fin n ↦ g

variable [CommRing R]

/-- **At `q = 1` a generator of the spin model is a transposition minus the identity**: the matrix
`cup ⊗ cap` on two strands is the flip of the two tensor factors minus the identity. -/
theorem spinGenerator_one (j k : Fin n) :
    spinGenerator (1 : Rˣ) j k = spinPerm R n (swap j k) - 1 := by
  ext s t
  rw [spinGenerator_apply, Matrix.sub_apply, spinPerm_apply, Matrix.one_apply, symm_swap]
  simp only [Function.eq_comp_swap_iff_forall_notMem_pair j k,
    Function.eq_iff_forall_notMem_pair (f := s) (g := t) j k]
  by_cases h : ∀ l ∉ ({j, k} : Finset (Fin n)), s l = t l
  · simp only [eq_true h, true_and, ite_true]
    cases s j <;> cases s k <;> cases t j <;> cases t k <;> simp
  · rw [ite_eq_right h, ite_eq_right fun h' ↦ h h'.1, ite_eq_right fun h' ↦ h h'.1, sub_zero]

variable {δ : R} (hδ : δ = -(((1 : Rˣ) : R) + (((1 : Rˣ)⁻¹ : Rˣ) : R)))

/-- At `q = 1` the generator `e i` acts as the transposition of the tensor factors `i` and `i + 1`
minus the identity. -/
theorem spinRep_one_e (i : Fin (n - 1)) :
    spinRep (1 : Rˣ) hδ (e δ i) =
      spinPerm R n (swap ⟨i, by omega⟩ ⟨i + 1, by omega⟩) - 1 := by
  rw [spinRep_e, spinGenerator_one]

/-! ### The symmetrizer -/

/-- **The Jones–Wenzl projection is the symmetrizer.** At `q = 1`, so at loop value `-2`, and over
a commutative ring in which `n!` is a unit, the spin model sends the Jones–Wenzl projection on `n`
strands to `(n!)⁻¹ ∑ σ`, the projection of `(R²)^⊗n` onto its symmetric tensors. -/
theorem spinRep_one_jonesWenzl (hn : IsUnit (n.factorial : R)) :
    spinRep (1 : Rˣ) hδ (jonesWenzl δ n) =
      Ring.inverse (n.factorial : R) • ∑ σ : Perm (Fin n), spinPerm R n σ := by
  have hq (j) (hj : j ∈ Finset.Icc 1 n) : IsUnit (qInt R δ j) := by
    rw [show δ = -2 from hδ.trans (by norm_num)]
    exact isUnit_qInt_neg_two_of_isUnit_factorial hn hj
  set ρ := spinRep (n := n) (1 : Rˣ) hδ with hρ
  set S := Ring.inverse (n.factorial : R) • ∑ σ : Perm (Fin n), spinPerm R n σ with hS
  -- The image of the projection absorbs every permutation, hence the symmetrizer.
  have hf : ρ (jonesWenzl δ n) * S = ρ (jonesWenzl δ n) := by
    have h := mul_spinPerm_eq_self (A := ρ (jonesWenzl δ n)) fun i ↦ by
      have := congrArg ρ (jonesWenzl_mul_e hq i)
      rwa [map_mul, map_zero, hρ, spinRep_one_e, mul_sub, mul_one, sub_eq_zero] at this
    calc ρ (jonesWenzl δ n) * S =
          Ring.inverse (n.factorial : R) • ∑ σ, ρ (jonesWenzl δ n) * spinPerm R n σ := by
          rw [hS, mul_smul_comm, Finset.mul_sum]
      _ = Ring.inverse (n.factorial : R) • n.factorial • ρ (jonesWenzl δ n) := by
          simp [h, Fintype.card_perm]
      _ = ρ (jonesWenzl δ n) := inverse_factorial_smul_factorial_nsmul hn _
  -- The symmetrizer is killed by the generators, so it absorbs elements up to their augmentation.
  have he (i : Fin (n - 1)) : ρ (e δ i) * S = 0 := by
    rw [hρ, spinRep_one_e, hS, mul_smul_comm, sub_mul, one_mul, mul_sum_monoidHom, sub_self,
      smul_zero]
  rw [← hf, map_mul_eq_aug_smul_of_map_e_mul_eq_zero ρ he, aug_jonesWenzl, one_smul]

/-- **The Jones–Wenzl projection is the symmetrizer of the tensor power.** In the basis of
`(R²)^⊗n` of tensor products of standard basis vectors, the Jones–Wenzl projection at loop value
`-2` acts as `(n!)⁻¹ ∑ σ`, where `σ` permutes the tensor factors. -/
theorem toLin_spinRep_one_jonesWenzl (hn : IsUnit (n.factorial : R)) :
    Matrix.toLin (Basis.piTensorProduct fun _ : Fin n ↦ Pi.basisFun R Bool)
        (Basis.piTensorProduct fun _ : Fin n ↦ Pi.basisFun R Bool)
        (spinRep (1 : Rˣ) hδ (jonesWenzl δ n)) =
      Ring.inverse (n.factorial : R) •
        ∑ σ : Perm (Fin n), PiTensorProduct.reindexRepresentation R (Bool → R) (Fin n) σ := by
  rw [spinRep_one_jonesWenzl hδ hn, map_smul, map_sum]
  simp_rw [toLin_spinPerm]

end TauCeti.TemperleyLieb
