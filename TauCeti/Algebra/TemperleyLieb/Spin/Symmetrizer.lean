/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.JonesWenzl
public import TauCeti.Algebra.TemperleyLieb.MarkovTrace
public import TauCeti.RepresentationTheory.Symmetric.TensorAction.Basic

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

namespace TauCeti.TemperleyLieb

variable {R : Type*} [CommRing R] {n : ℕ}

/-! ### Permutations of the tensor factors -/

variable (R n) in
/-- The matrix by which a permutation of the strands acts on spin configurations: its entry at
`s` and `t` is `1` when `s = t ∘ σ⁻¹`, and `0` otherwise. In the basis of `(R²)^⊗n` indexed by spin
configurations it moves the tensor factor `i` to the position `σ i`. -/
def spinPerm : Perm (Fin n) →* Matrix (Fin n → Bool) (Fin n → Bool) R where
  toFun σ := permMatrixHom (piCongrLeft' (fun _ ↦ Bool) σ)
  map_one' := (congrArg permMatrixHom (Equiv.ext fun _ ↦ rfl)).trans (map_one permMatrixHom)
  map_mul' σ τ := by
    rw [← map_mul]
    exact congrArg permMatrixHom (Equiv.ext fun _ ↦ rfl)

/-- `spinPerm` is the permutation matrix of the action on spin configurations. -/
theorem spinPerm_eq_permMatrixHom (σ : Perm (Fin n)) :
    spinPerm R n σ = permMatrixHom (piCongrLeft' (fun _ ↦ Bool) σ) := (rfl)

theorem spinPerm_apply (σ : Perm (Fin n)) (s t : Fin n → Bool) :
    spinPerm R n σ s t = if s = t ∘ σ.symm then 1 else 0 := by
  have h : t = (piCongrLeft' (fun _ ↦ Bool) σ).symm s ↔ s = t ∘ σ.symm :=
    (Equiv.eq_symm_apply _).trans eq_comm
  rw [spinPerm_eq_permMatrixHom, permMatrixHom_apply, Perm.permMatrix,
    PEquiv.toMatrix_toPEquiv_apply, Pi.single_apply]
  exact ite_congr (propext h) (fun _ ↦ rfl) fun _ ↦ rfl

/-- **At `q = 1` a generator of the spin model is a transposition minus the identity**: the matrix
`cup ⊗ cap` on two strands is the flip of the two tensor factors minus the identity. -/
theorem spinGenerator_one (j k : Fin n) :
    spinGenerator (1 : Rˣ) j k = spinPerm R n (swap j k) - 1 := by
  ext s t
  have hs : s = t ∘ (swap j k).symm ↔
      (∀ l ∉ ({j, k} : Finset (Fin n)), s l = t l) ∧ s j = t k ∧ s k = t j := by
    rw [funext_iff]
    refine ⟨fun h ↦ ⟨fun l hl ↦ ?_, by simpa using h j, by simpa using h k⟩, fun h l ↦ ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
      simpa [swap_apply_of_ne_of_ne hl.1 hl.2] using h l
    · rcases eq_or_ne l j with rfl | hj
      · simpa using h.2.1
      rcases eq_or_ne l k with rfl | hk
      · simpa using h.2.2
      simpa [swap_apply_of_ne_of_ne hj hk] using h.1 l (by simp [hj, hk])
  have h1 : s = t ↔ (∀ l ∉ ({j, k} : Finset (Fin n)), s l = t l) ∧ s j = t j ∧ s k = t k := by
    rw [funext_iff]
    refine ⟨fun h ↦ ⟨fun l _ ↦ h l, h j, h k⟩, fun h l ↦ ?_⟩
    rcases eq_or_ne l j with rfl | hj
    · exact h.2.1
    rcases eq_or_ne l k with rfl | hk
    · exact h.2.2
    exact h.1 l (by simp [hj, hk])
  rw [spinGenerator_apply, Matrix.sub_apply, spinPerm_apply, Matrix.one_apply]
  simp only [hs, h1]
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

/-- A matrix that absorbs the adjacent transpositions on the right absorbs all permutations. -/
private theorem mul_spinPerm_eq_self {A : Matrix (Fin n → Bool) (Fin n → Bool) R}
    (hA : ∀ i : Fin (n - 1),
      A * spinPerm R n (swap ⟨i, by omega⟩ ⟨i + 1, by omega⟩) = A)
    (σ : Perm (Fin n)) : A * spinPerm R n σ = A := by
  cases n with
  | zero => rw [Subsingleton.elim σ 1, map_one, mul_one]
  | succ m =>
    induction (Perm.mclosure_swap_castSucc_succ m).ge (Submonoid.mem_top σ) using
      Submonoid.closure_induction with
    | mem _ h => obtain ⟨i, rfl⟩ := h; exact hA i
    | one => rw [map_one, mul_one]
    | mul σ τ _ _ h h' => rw [map_mul, ← mul_assoc, h, h']

/-- At loop value `-2` the quantum integers `[1], …, [n]` are units when `n!` is. -/
private theorem isUnit_qInt_of_isUnit_factorial (hδ' : δ = -2) (hn : IsUnit (n.factorial : R)) :
    ∀ k ∈ Finset.Icc 1 n, IsUnit (qInt R δ k) := by
  intro k hk
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
  rw [hδ', qInt_neg_two_left]
  exact (isUnit_one.neg.pow _).mul
    (isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.dvd_factorial h1 h2)) hn)

/-- **The Jones–Wenzl projection is the symmetrizer.** At `q = 1`, so at loop value `-2`, and over
a commutative ring in which `n!` is a unit, the spin model sends the Jones–Wenzl projection on `n`
strands to `(n!)⁻¹ ∑ σ`, the projection of `(R²)^⊗n` onto its symmetric tensors. -/
theorem spinRep_one_jonesWenzl (hn : IsUnit (n.factorial : R)) :
    spinRep (1 : Rˣ) hδ (jonesWenzl δ n) =
      Ring.inverse (n.factorial : R) • ∑ σ : Perm (Fin n), spinPerm R n σ := by
  have hq := isUnit_qInt_of_isUnit_factorial (hδ.trans (by norm_num)) hn
  set ρ := spinRep (n := n) (1 : Rˣ) hδ with hρ
  set S := Ring.inverse (n.factorial : R) • ∑ σ : Perm (Fin n), spinPerm R n σ with hS
  -- The image of the projection absorbs every permutation, hence the symmetrizer.
  have hf : ρ (jonesWenzl δ n) * S = ρ (jonesWenzl δ n) := by
    have h := mul_spinPerm_eq_self (A := ρ (jonesWenzl δ n)) fun i ↦ by
      have := congrArg ρ (jonesWenzl_mul_e hq i)
      rwa [map_mul, map_zero, hρ, spinRep_one_e, mul_sub, mul_one, sub_eq_zero] at this
    rw [hS, mul_smul_comm, Finset.mul_sum, Finset.sum_congr rfl fun σ _ ↦ h σ, Finset.sum_const,
      Finset.card_univ, Fintype.card_perm, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul R, smul_smul,
      Ring.inverse_mul_cancel _ hn, one_smul]
  -- The symmetrizer is killed by the generators, so it absorbs elements up to their augmentation.
  have he (i : Fin (n - 1)) : ρ (e δ i) * S = 0 := by
    rw [hρ, spinRep_one_e, hS, mul_smul_comm, sub_mul, one_mul, Finset.mul_sum]
    generalize swap (⟨i, by omega⟩ : Fin n) ⟨i + 1, by omega⟩ = τ
    have hτ : ∑ σ, spinPerm R n τ * spinPerm R n σ = ∑ σ, spinPerm R n σ := by
      simpa only [Equiv.coe_mulLeft, map_mul] using
        Equiv.sum_comp (Equiv.mulLeft τ) fun σ ↦ spinPerm R n σ
    rw [hτ, sub_self, smul_zero]
  have hx (x : TemperleyLieb R δ n) : ρ x * S = aug x • S := by
    induction x using TemperleyLieb.induction with
    | e i => simp [he]
    | algebraMap r => simp [Algebra.algebraMap_eq_smul_one]
    | add x y hx hy => rw [map_add, add_mul, hx, hy, map_add, add_smul]
    | mul x y hx hy => rw [map_mul, mul_assoc, hy, mul_smul_comm, hx, smul_smul, map_mul, mul_comm]
  rw [← hf, hx, aug_jonesWenzl, one_smul]

/-- The matrix of a permutation of the tensor factors of `(R²)^⊗n`, in the basis of tensor products
of the standard basis vectors, is `TauCeti.TemperleyLieb.spinPerm`. -/
theorem toLin_spinPerm (σ : Perm (Fin n)) :
    Matrix.toLin (Basis.piTensorProduct fun _ : Fin n ↦ Pi.basisFun R Bool)
        (Basis.piTensorProduct fun _ : Fin n ↦ Pi.basisFun R Bool) (spinPerm R n σ) =
      PiTensorProduct.reindexRepresentation R (Bool → R) (Fin n) σ := by
  rw [spinPerm_eq_permMatrixHom,
    ← PiTensorProduct.toMatrix_reindexRepresentation (Pi.basisFun R Bool), Matrix.toLin_toMatrix]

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
