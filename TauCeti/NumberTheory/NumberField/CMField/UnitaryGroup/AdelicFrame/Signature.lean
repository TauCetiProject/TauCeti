/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame
import TauCeti.Data.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.Diagonal.Sign
import TauCeti.NumberTheory.NumberField.CMField.Basic
import TauCeti.LinearAlgebra.Matrix.ConjTranspose
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UnimodularFrame.Reduction

/-!
# Signs of a framed hermitian space with an isotropic frame

Let `E` be a CM field and `V = (J, x)` a hermitian space with an adelic frame of signs `s`
(`TauCeti.FramedHermitianSpace`). If a left-invertible `k ∈ M_{n×p}(E)` is isotropic,
`k* J k = 0`, then each sign `±1` occurs at least `p` times in `s`
(`TauCeti.FramedHermitianSpace.card_le_card_preimage_of_isotropic`).

At any infinite place `w`, the frame `x_w` carries `J` to `diag(s)`
(`TauCeti.FramedHermitianSpace.map_star_mul_gram_mul_fst`), so `x_w⁻¹ k` is a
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
  -- The frame read in `ℂ` at `w`.
  let g : GL ι ℂ := GeneralLinearGroup.map (infiniteAdeleToComplex E w) V.frame.1
  have hfr : star (g : Matrix ι ι ℂ) * V.gram.map w.embedding * g =
      diagonal fun i ↦ ((s i : ℤ) : ℂ) := by
    simpa only [g, GeneralLinearGroup.map, RingHom.toMonoidHom_eq_coe, Units.coe_map,
      MonoidHom.coe_ofClass, RingHom.mapMatrix_apply] using V.map_star_mul_gram_mul_fst w
  refine card_le_card_preimage_of_leftInv_of_isotropic
    (X := (g : Matrix ι ι ℂ)⁻¹ * k.map w.embedding) ?_ ?_ ε
  · rw [← coe_units_inv]
    exact mem_unimodularFrames_iff.mp (mul_mem_unimodularFrames g⁻¹
      (w.embedding.map_mem_unimodularFrames (mem_unimodularFrames_iff.mpr hk)))
  · -- The frame equation at `w` turns the `diag(s)`-pairing into the `J_w`-pairing.
    rw [conjTranspose_inv_mul_mul_mul_inv_mul hfr,
      conjTranspose_map_mul_mul (NumberField.IsCMField.complexEmbedding_complexConj E w.embedding),
      hiso, Matrix.map_zero _ (map_zero _)]

/-- **The Gram form of a space whose signs all agree is anisotropic over `E`.** When every sign of
`s` is the same, at any infinite place `w` the frame diagonalises `J` to the definite matrix
`diag(s)`, so a rational vector `x` with `x* J x = 0` is zero. -/
theorem eq_zero_of_isotropic_of_forall_sign_eq {s : ι → ℤˣ} (V : FramedHermitianSpace E s)
    (hs : ∀ i j, s i = s j) {x : ι → E} (hx : star x ⬝ᵥ V.gram *ᵥ x = 0) : x = 0 := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact Subsingleton.elim x 0
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace E))
  set A : Matrix ι ι ℂ :=
    (V.frame.1 : Matrix ι ι (InfiniteAdeleRing E)).map (infiniteAdeleToComplex E w) with hA
  have hAu : IsUnit A := by
    rw [hA, ← RingHom.mapMatrix_apply]
    exact (Units.isUnit V.frame.1).map ((infiniteAdeleToComplex E w).mapMatrix)
  have hdetA : IsUnit A.det := (isUnit_iff_isUnit_det A).1 hAu
  set y : ι → ℂ := A⁻¹ *ᵥ (w.embedding ∘ x) with hy
  have hAy : A *ᵥ y = w.embedding ∘ x := by
    rw [hy, mulVec_mulVec, mul_nonsing_inv A hdetA, one_mulVec]
  -- The archimedean image of `x* J x = 0`, read in frame coordinates, is `star y ⬝ᵥ diag(s) y`.
  have hmap : star y ⬝ᵥ (diagonal fun i ↦ ((s i : ℤ) : ℂ)) *ᵥ y = 0 := by
    have hcong := congrArg w.embedding hx
    rw [map_zero, RingHom.map_dotProduct_mulVec] at hcong
    rw [show (w.embedding ∘ star x) = star (w.embedding ∘ x) from
      funext fun i ↦ IsCMField.complexEmbedding_star w.embedding (x i), ← hAy,
      ← Matrix.star_dotProduct_conjTranspose_mul_mul_mulVec A (V.gram.map w.embedding) A y y,
      ← star_eq_conjTranspose, V.map_star_mul_gram_mul_fst w] at hcong
    exact hcong
  -- The signs all equal `s i₀`, a unit of `ℤ`, so the diagonal form is `± (star y ⬝ᵥ y)`.
  set i₀ := Classical.arbitrary ι
  have hc₀ : ((s i₀ : ℤ) : ℂ) ≠ 0 := by
    rcases Int.units_eq_one_or (s i₀) with h | h <;> simp [h]
  have hdiag : (diagonal fun i ↦ ((s i : ℤ) : ℂ)) *ᵥ y = ((s i₀ : ℤ) : ℂ) • y := by
    funext j
    rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul, hs j i₀]
  rw [hdiag, dotProduct_smul, smul_eq_mul, mul_eq_zero] at hmap
  have hy0 : y = 0 := dotProduct_star_self_eq_zero.1 (hmap.resolve_left hc₀)
  -- Then `x = 0` because the frame is invertible and the embedding is injective.
  have : w.embedding ∘ x = 0 := by rw [← hAy, hy0, mulVec_zero]
  exact funext fun i ↦ w.embedding.injective (by simpa using congrFun this i)

end TauCeti.FramedHermitianSpace
