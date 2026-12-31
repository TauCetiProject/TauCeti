/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.DiagramAutomorphism
public import TauCeti.GroupTheory.Coxeter.LongestElement
public import TauCeti.GroupTheory.Perm.Coxeter
import TauCeti.GroupTheory.Coxeter.DiagramAutomorphism.Length

/-!
# Order reversal as the longest element of the symmetric group

Reversing the order of `Fin n` by `Fin.revPerm : i ↦ n - 1 - i` inverts every pair of letters, so
its Coxeter length in `TauCeti.permCoxeterSystem n` is `n.choose 2`. Right multiplication by
`Fin.revPerm` complements the inversion set of any permutation `σ`: a pair `a < b` is inverted by
`σ * Fin.revPerm` precisely when the reversed pair `b.rev < a.rev` is not inverted by `σ`. Hence
`ℓ (σ * Fin.revPerm) + ℓ σ = ℓ Fin.revPerm`, making `Fin.revPerm` the unique longest element of
`TauCeti.permCoxeterSystem n`.

## Main results

* `TauCeti.permCoxeterSystem_length_revPerm`: the Coxeter length of `Fin.revPerm` is `n.choose 2`.
* `TauCeti.isLongest_permCoxeterSystem_revPerm`: `Fin.revPerm` is the longest element of
  `TauCeti.permCoxeterSystem n`.
* `TauCeti.permCoxeterSystem_bruhatLE_revPerm`: every permutation lies below `Fin.revPerm` in the
  Bruhat order of `TauCeti.permCoxeterSystem n`.
* `TauCeti.conj_revPerm_eq_diagramAut`: conjugation by `Fin.revPerm` is the automorphism induced by
  the reversal of the Coxeter diagram.
* `TauCeti.revPerm_mul_mul_revPerm_mem_parabolic_iff`: conjugation by `Fin.revPerm` carries the
  standard parabolic subgroups to those of the reversed sets of generators.

## References

* A. Björner and F. Brenti, *Combinatorics of Coxeter Groups*, Springer GTM 231 (2005),
  Sections 1.5 and 2.3.
-/

public section

namespace TauCeti

/-- The Coxeter length of the order-reversing permutation `Fin.revPerm` is `n.choose 2`. -/
@[simp]
theorem permCoxeterSystem_length_revPerm (n : ℕ) :
    (permCoxeterSystem n).length (Fin.revPerm : Equiv.Perm (Fin n)) = n.choose 2 := by
  have h : (Finset.univ.filter fun p : Fin n × Fin n ↦
      p.1 < p.2 ∧ Fin.revPerm p.2 < Fin.revPerm p.1) =
      Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 :=
    Finset.filter_congr fun p _ ↦ by simp
  rw [permCoxeterSystem_length_eq_card_inversion, h, Fintype.card_product_filter_lt,
    Fintype.card_fin]

/-- **Order reversal is the longest element of the symmetric group.** In the type-`A` Coxeter
system `TauCeti.permCoxeterSystem n`, right multiplication by `Fin.revPerm` complements Coxeter
lengths in `n.choose 2`. -/
theorem isLongest_permCoxeterSystem_revPerm (n : ℕ) :
    (permCoxeterSystem n).IsLongest (Fin.revPerm : Equiv.Perm (Fin n)) := by
  rw [CoxeterSystem.isLongest_iff]
  intro σ
  rw [permCoxeterSystem_length_eq_card_inversion, permCoxeterSystem_length_eq_card_inversion,
    permCoxeterSystem_length_revPerm, ← Finset.inversions_univ, ← Finset.inversions_univ]
  have h : ⇑(σ * Fin.revPerm : Equiv.Perm (Fin n)) = σ ∘ Fin.rev := funext fun i ↦ by simp
  rw [h]
  exact Finset.card_univ_inversions_comp_rev_add_card_univ_inversions σ.injective

/-- Every permutation of `Fin n` lies below `Fin.revPerm` in the Bruhat order of
`TauCeti.permCoxeterSystem n`. -/
theorem permCoxeterSystem_bruhatLE_revPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permCoxeterSystem n).BruhatLE σ Fin.revPerm :=
  (isLongest_permCoxeterSystem_revPerm n).bruhatLE σ

/-- **Conjugation by the order reversal is a diagram automorphism**: it is the automorphism of
`TauCeti.permCoxeterSystem n` induced by the reversal of the simple reflections. -/
theorem conj_revPerm_eq_diagramAut (n : ℕ) :
    MulAut.conj (Fin.revPerm : Equiv.Perm (Fin n)) =
      (permCoxeterSystem n).diagramAut Fin.revPerm (fun i j ↦ by
        simp only [coxeterMatrixA_apply, Fin.revPerm_apply, Fin.val_rev, Fin.rev_inj]
        split_ifs <;> omega) := by
  refine MulEquiv.toMonoidHom_injective <|
    (permCoxeterSystem n).eq_diagramAut_of_forall_apply_simple_eq _ _ _ fun i ↦ ?_
  rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, (isLongest_permCoxeterSystem_revPerm n).inv_eq,
    permCoxeterSystem_simple, BraidGroup.revPerm_mul_transposition_mul_revPerm]
  simp

/-- **Conjugation by the order reversal and parabolic subgroups.** Conjugation by `Fin.revPerm`
carries the standard parabolic subgroup of `J` onto that of the reversed set of generators. -/
@[simp]
theorem revPerm_mul_mul_revPerm_mem_parabolic_iff {n : ℕ} {J : Set (Fin (n - 1))}
    {σ : Equiv.Perm (Fin n)} :
    Fin.revPerm * σ * Fin.revPerm ∈ (permCoxeterSystem n).parabolic (Fin.rev ⁻¹' J) ↔
      σ ∈ (permCoxeterSystem n).parabolic J := by
  have h : Fin.revPerm * σ * Fin.revPerm = MulAut.conj (Fin.revPerm : Equiv.Perm (Fin n)) σ := by
    rw [MulAut.conj_apply, (isLongest_permCoxeterSystem_revPerm n).inv_eq]
  have hJ : Fin.rev ⁻¹' J = Fin.revPerm '' J := by simp
  rw [h, hJ, conj_revPerm_eq_diagramAut, CoxeterSystem.diagramAut_mem_parabolic_image_iff]

end TauCeti
