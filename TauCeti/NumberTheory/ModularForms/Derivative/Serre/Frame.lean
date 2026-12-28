/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Derivative.Wronskian.Basic
public import TauCeti.NumberTheory.ModularForms.VectorValued.WeakFrame
import TauCeti.NumberTheory.ModularForms.Derivative.Basic
import TauCeti.NumberTheory.ModularForms.Derivative.Serre.NormalizedJet

/-!
# Weak frames from a single vector-valued modular form

Let `F` be a full-group form for `ρ` with linearly independent holomorphic components of
at most exponential growth at infinity. For any weight compatible with the central action,
`exists_weakFrame_of_linearIndependent` gives a weak frame for `ρ` of that weight.
Its columns are the successive Serre iterates of `F` scaled by the factors
`E₄^(a j) E₆^(b j) Δ^(-m)` of `exists_weakFrameColumn_of_det_ne_zero`. Its determinant
is the product of these factors times the modular Wronskian of `F`.

The result uses the Wronskian criterion of T. Gannon, *The theory of vector-valued modular
forms for the modular group*, arXiv:1310.4458v1, §2.4, Lemma 2.2(a), as formalized in
`modularWronskian_ne_zero`. It starts with a given form and requires no spectral condition
on translation.
-/

public section

open UpperHalfPlane ModularForm Matrix
open scoped Manifold MatrixGroups

namespace TauCeti

variable {d : ℕ} {F : Fin d → ℍ → ℂ} {k w : ℤ} {ρ : SL(2, ℤ) →* GL (Fin d) ℂ}

/-- Suppose `F` transforms by `ρ` at weight `k` and its components are holomorphic, linearly
independent over `ℂ` and of at most exponential growth at infinity. Then `F` yields a weak
frame at every weight `w` compatible with the central action. Column `j` is the `j`-th Serre
iterate scaled by `E₄^(a j) E₆^(b j) Δ^(-m)`. Its scalar entries are weak forms on the
trivial subgroup, recording holomorphy and exponential growth after every slash.

The frame transforms by `ρ`, and its determinant has weight `d * w` and multiplier `det ρ`.
It equals `Δ^(-m*d) * (∏ j, E₄^(a j) * E₆^(b j)) * modularWronskian k F` and is not
identically zero, though it may vanish at individual points. -/
theorem exists_weakFrame_of_linearIndependent
    (hneg : (ρ (-1)).val = (-1 : ℂ) ^ w • (1 : Matrix (Fin d) (Fin d) ℂ))
    (hF : ∀ i, MDiff (F i))
    (hρ : ∀ γ i, F i ∣[k] γ = ∑ l, (ρ γ).val i l • F l)
    (hgrowth : ∀ i, ∃ C : ℝ, F i =O[atImInfty] fun τ ↦ Real.exp (C * τ.im))
    (hli : LinearIndependent ℂ F) :
    ∃ G : Fin d → ℍ → Fin d → ℂ,
      (∀ j i, IsWeakForm ⊥ w fun τ ↦ G j τ i) ∧
      (∀ j (γ : SL(2, ℤ)) (τ : ℍ) i, ((fun z ↦ G j z i) ∣[w] γ) τ =
        ((ρ γ).val *ᵥ G j τ) i) ∧
      (fun τ ↦ (frameMatrix G τ).det) ≠ 0 ∧
      (∀ (γ : SL(2, ℤ)) (τ : ℍ), (frameMatrix G (γ • τ)).det =
        denom γ τ ^ ((d : ℤ) * w) * (ρ γ).val.det * (frameMatrix G τ).det) ∧
      ∃ m : ℕ, ∃ a b : Fin d → ℕ,
        (∀ j : Fin d, w + 12 * (m : ℤ) - (k + 2 * (j : ℤ)) = 4 * (a j : ℤ) + 6 * (b j : ℤ) ∧
          4 ≤ w + 12 * (m : ℤ) - (k + 2 * (j : ℤ))) ∧
        (∀ j τ i, G j τ i = weakFrameScalar (a j) (b j) m τ * serreIter k j (F i) τ) ∧
        ∀ τ, (frameMatrix G τ).det = (discriminant τ)⁻¹ ^ (m * d) *
          (∏ j, E₄ τ ^ a j * E₆ τ ^ b j) * modularWronskian k F τ := by
  let J (j : Fin d) (τ : ℍ) (i : Fin d) := serreIter k j (F i) τ
  have hdet (τ : ℍ) : (frameMatrix J τ).det = modularWronskian k F τ := by
    rw [modularWronskian_apply]
    congr 1
    ext i j
    simp only [frameMatrix_apply, Matrix.of_apply, J]
  obtain ⟨C, hC⟩ := exists_forall_isBigO_exp_serreIter_slash hF
    (A := fun γ ↦ (ρ γ).val) hρ hgrowth
  have hJ (j i : Fin d) : IsWeakForm ⊥ (k + 2 * (j : ℤ)) (fun τ ↦ J j τ i) := {
    mdifferentiable := mdifferentiable_serreIter (hF i) k j
    slash_eq γ hγ := by rw [Subgroup.mem_bot.mp hγ, SlashAction.slash_one]
    exists_isBigO_exp γ := ⟨C, hC j γ i⟩ }
  have hslash (j : Fin d) (γ : SL(2, ℤ)) (τ : ℍ) (i : Fin d) :
      ((fun z ↦ J j z i) ∣[k + 2 * (j : ℤ)] γ) τ = ((ρ γ).val *ᵥ J j τ) i := by
    simpa only [J, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
      using congrFun (serreIter_slash_eq_sum hF (hρ γ) j i) τ
  -- Compare the two actions of -I on component j. This also works for the empty frame.
  have hpar (j : Fin d) : Even (w - (k + 2 * (j : ℤ))) := by
    have h := hρ (-1) j
    rw [ModularForm.SL_slash_neg, SlashAction.slash_one, hneg] at h
    have heq : (-1 : ℂ) ^ k = (-1 : ℂ) ^ w := by
      apply smul_left_injective ℂ (hli.ne_zero j)
      simpa [Matrix.one_apply] using h
    rw [← sub_sub]
    refine Even.sub ?_ (even_two_mul _)
    rw [Int.even_sub]
    simp only [neg_one_zpow_eq_ite] at heq
    split_ifs at heq <;> norm_num at heq <;> tauto
  obtain ⟨m, a, b, hab, hweak, haut, hfactor, hne⟩ :=
    exists_weakFrameColumn_of_det_ne_zero ρ hpar J hJ hslash
      (by simpa only [hdet] using modularWronskian_ne_zero hF hli k)
  refine ⟨weakFrameColumn J a b m, hweak, haut, hne, ?_, m, a, b, hab,
    weakFrameColumn_apply J a b m, ?_⟩
  · intro γ τ
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      det_frameMatrix_smul (weakFrameColumn J a b m) (fun _ ↦ w) (A := (ρ γ).val)
        (γ := γ) τ (fun j ↦ haut j γ τ)
  · simpa only [hdet, Fintype.card_fin] using hfactor

end TauCeti
