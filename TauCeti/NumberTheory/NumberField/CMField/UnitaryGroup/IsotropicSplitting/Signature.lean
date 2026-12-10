/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame
import TauCeti.LinearAlgebra.Matrix.Diagonal.Sign
import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
import TauCeti.NumberTheory.NumberField.CMField.Basic

/-!
# Signs of a hermitian space with an isotropic frame

Let `E` be a CM field and `V = (J, x)` a hermitian space with an adelic frame of signs `s`
(`TauCeti.FramedHermitianSpace`). If a left-invertible `k ∈ M_{n×p}(E)` is isotropic,
`k* J k = 0`, then each sign `±1` occurs at least `p` times in `s`
(`TauCeti.FramedHermitianSpace.card_le_card_preimage_of_isotropic`).

At any infinite place `w`, the frame `x_w` carries `J` to `diag(s)`, so `x_w⁻¹ k` is a
left-invertible complex matrix isotropic for `diag(s)`, and
`TauCeti.card_le_card_preimage_of_leftInv_of_isotropic` applies.

This is the sign count in the splitting of a space along an isotropic frame, and follows
`New.Space.card_le_card_preimage_of_isotropic` in `src/Lib/Adelic/Witt/IwasawaDecomposition.lean`
of grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Matrix NumberField NumberField.IsCMField
open scoped ComplexOrder

namespace TauCeti.FramedHermitianSpace

variable {E ι p : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
  [Fintype p] [DecidableEq p]

open scoped Classical in
/-- **Sign count of an isotropic frame.** If `k ∈ M_{n×p}(E)` is left invertible and isotropic
for the Gram matrix of a space with an adelic frame of signs `s`, then each sign `ε` occurs at
least `p` times in `s`. -/
theorem card_le_card_preimage_of_isotropic {s : ι → ℤˣ} (V : FramedHermitianSpace E s)
    {k : Matrix ι p E} (hk : ∃ L : Matrix p ι E, L * k = 1) (hiso : kᴴ * V.gram * k = 0)
    (ε : ℤˣ) : Fintype.card p ≤ Fintype.card (s ⁻¹' {ε}) := by
  obtain ⟨w⟩ : Nonempty (InfinitePlace E) := inferInstance
  obtain ⟨L, hL⟩ := hk
  let φ := infiniteAdeleToComplex E w
  let A : Matrix ι ι ℂ := (V.frame.1 : Matrix ι ι (InfiniteAdeleRing E)).map φ
  let B : Matrix ι ι ℂ := (↑V.frame.1⁻¹ : Matrix ι ι (InfiniteAdeleRing E)).map φ
  have hAB : A * B = 1 := by
    simp only [A, B, ← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero φ) (map_one φ)]
  have hfr : Aᴴ * V.gram.map w.embedding * A = diagonal fun i ↦ ((s i : ℤ) : ℂ) := by
    have h := congrArg (Matrix.map · φ) V.star_mul_gram_mul_fst
    simp only [Matrix.map_mul, Matrix.map_map, ← RingHom.coe_comp, φ,
      infiniteAdeleToComplex_comp_algebraMap,
      diagonal_map (map_zero _), map_intCast, star_eq_conjTranspose] at h
    simpa only [A, φ, conjTranspose_map _ (infiniteAdeleToComplex_star w)] using h
  have hsc : Function.Semiconj w.embedding star star := fun x ↦ by
    rw [star_eq_complexConj, complexEmbedding_complexConj, Complex.star_def]
  refine card_le_card_preimage_of_leftInv_of_isotropic (X := B * k.map w.embedding)
    ⟨L.map w.embedding * A, ?_⟩ ?_ ε
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc A, hAB, Matrix.one_mul, ← Matrix.map_mul, hL,
      Matrix.map_one _ (map_zero _) (map_one _)]
  · rw [← hfr, conjTranspose_mul, ← conjTranspose_map _ hsc]
    calc (kᴴ.map w.embedding) * Bᴴ * (Aᴴ * V.gram.map w.embedding * A) * (B * k.map w.embedding)
        = kᴴ.map w.embedding * (A * B)ᴴ * V.gram.map w.embedding * (A * B) *
            k.map w.embedding := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = (kᴴ * V.gram * k).map w.embedding := by
          rw [hAB, conjTranspose_one, Matrix.mul_one, Matrix.mul_one, Matrix.map_mul,
            Matrix.map_mul]
      _ = 0 := by rw [hiso, Matrix.map_zero _ (map_zero _)]

end TauCeti.FramedHermitianSpace
