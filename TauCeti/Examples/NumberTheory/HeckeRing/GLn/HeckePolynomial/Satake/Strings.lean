/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.NumberTheory.HeckeRing.GLn.HeckePolynomial.Satake.Strings

/-!
# Repeated and complementary Satake roots in rank two

One length-two block of the trivial character at `q = 4` has roots `4` and `1`.
Two singleton blocks of the same character give a repeated root without
twists. Opposite twists of magnitude one quarter give tops with equal arguments and
squared norms whose product is `16`.
-/

open TauCeti

-- The second position lies one step below the top.
example (e : Fin 2 ≃ Σ _ : Unit, Fin 2) :
    (glnHeckePolynomial 2 ((4 : ℝ) : ℂ) (satakeBlockEigenvalues
      (lengths := fun _ : Unit ↦ 2) 4 (fun _ ↦ 1) (fun _ ↦ 0) e)).roots = {4, 1} := by
  have hpositions : (Finset.univ : Finset (Σ _ : Unit, Fin 2)) = {⟨(), 0⟩, ⟨(), 1⟩} := by decide
  rw [roots_glnHeckePolynomial_satakeBlockEigenvalues _ _ _ (by norm_num),
    Finset.map_univ_equiv, hpositions]
  norm_num [satakeStringTop_def]

variable (e : Fin 2 ≃ Σ _ : Fin 2, Fin 1)

-- The two positions survive as two occurrences of the root 2.
example : (glnHeckePolynomial 2 ((4 : ℝ) : ℂ) (satakeBlockEigenvalues
    (lengths := fun _ : Fin 2 ↦ 1) 4 (fun _ ↦ 1) (fun _ ↦ 0) e)).roots = {2, 2} := by
  have hblocks : Function.Surjective (Sigma.fst : (Σ _ : Fin 2, Fin 1) → Fin 2) :=
    fun a ↦ ⟨⟨a, 0⟩, rfl⟩
  rw [roots_glnHeckePolynomial_satakeBlockEigenvalues_eq_sum _ _ _ (by norm_num),
    Finset.map_univ_equiv, Finset.image_univ_of_surjective hblocks]
  have h : satakeStringTop 4 2 1 1 0 = 2 := by
    norm_num [satakeStringTop_def, ← Real.sqrt_eq_rpow]
  simp [rootStringMultiset_eq_sum, h, two_nsmul]

-- The complementary pair with twists ±1/4.
example :
    let c := satakeStringTop 4 2 1 1 (1 / 4)
    let c' := satakeStringTop 4 2 1 1 (-(1 / 4))
    (glnHeckePolynomial 2 ((4 : ℝ) : ℂ) (satakeBlockEigenvalues
      (lengths := fun _ : Fin 2 ↦ 1) 4 (fun _ ↦ 1) ![1 / 4, -(1 / 4)] e)).roots = {c, c'} ∧
      c.arg = c'.arg ∧ ‖c‖ ^ 2 * ‖c'‖ ^ 2 = 16 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · have hpositions : (Finset.univ : Finset (Σ _ : Fin 2, Fin 1)) = {⟨0, 0⟩, ⟨1, 0⟩} := by decide
    rw [roots_glnHeckePolynomial_satakeBlockEigenvalues _ _ _ (by norm_num),
      Finset.map_univ_equiv, hpositions]
    simp
  · simp [arg_satakeStringTop (by norm_num : (0 : ℝ) < 4)]
  · rw [norm_sq_satakeStringTop_mul_norm_sq_satakeStringTop_neg (by norm_num)]
    norm_num
