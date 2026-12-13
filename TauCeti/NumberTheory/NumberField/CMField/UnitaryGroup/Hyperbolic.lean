/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame
public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Matrix
public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.InvSqrtTwo
public import TauCeti.NumberTheory.NumberField.Global.Adeles.InvertibleTwo
public import Mathlib.Algebra.Lie.Classical

/-!
# The hyperbolic space with an adelic frame

Let `E` be a CM field with maximal real subfield `E⁺`, and `p` a finite set. The **hyperbolic
space** `H_p` has Gram matrix `J = (0 1; 1 0)` on `p ⊕ p` (Mathlib's `LieAlgebra.Orthogonal.JD p
E`). Its form has signature `(|p|, |p|)` at every infinite place, and at every finite place `v` of
`E⁺` it is isometric to the standard form once a finite adele `c` with `conj c · c = −1` and a
finite adele `ε` with `ε + conj ε = 1` are given: at a nonsplit place `v` this is an isometry over
the unique completion of `E` above `v`, while at a split place `v` the isometry acts on the pair
`E_w × E_{conj w}` of conjugate completions above `v` (where `x* J x = 1` couples `x_w` and
`x_{conj w}`). This file makes `H_p` a hermitian space with an adelic frame of signs `+1` on the
first and `−1` on the second copy of `p` (`TauCeti.FramedHermitianSpace.hyperbolic`), with the
frame

```text
x_∞ = (1/√2) (1 −1; 1 1),        x_f = (1 −c; ε c·conj ε).
```

At the infinite places `x_∞* J x_∞ = diag(1, −1)`, and at the finite places `x_f* J x_f = 1`
because `conj c · c = −1` and `ε + conj ε = 1`. The inverses are
`x_∞⁻¹ = (1/√2) (1 1; −1 1)` and `x_f⁻¹ = (conj ε 1; conj c·ε −conj c)`.

When `c` and `ε` are integral, the frame and its inverse are orthonormal at the infinite places and
integral at the finite places (`TauCeti.FramedHermitianSpace.isOrthoIntegral_frame_hyperbolic`,
`TauCeti.FramedHermitianSpace.isOrthoIntegral_inv_frame_hyperbolic`). Such `c` exists when `E`
contains a primitive fourth and a primitive seventh root of unity
(`NumberField.IsCMField.exists_star_mul_self_eq_neg_one`), and such `ε` is supplied by Weil data
(`TauCeti.WeilData.traceOne`).

## Attribution

The space and the two orthonormality statements follow `New.hyperbolicSpace`,
`New.Exchange.isOrthoIntegral_hyperbolicSpace_x` and
`New.Exchange.isOrthoIntegral_hyperbolicSpace_x_inv` in
`src/Lib/Weil/MixedModel/IsotropicSplitting.lean` of grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), where `c` and
`ε` are fixed choices; the formalization here is independent of that code.
-/

public section
noncomputable section

open IsDedekindDomain Matrix NumberField LieAlgebra.Orthogonal
open scoped NumberField.AdeleRing

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  (p : Type*) [Fintype p] [DecidableEq p]

/-! ### The archimedean frame of the hyperbolic space -/

private def hyperbolicFrameInfMat : Matrix (p ⊕ p) (p ⊕ p) (InfiniteAdeleRing E) :=
  invSqrtTwo E • PD p (InfiniteAdeleRing E)

omit [Fintype p] in
private theorem conjTranspose_hyperbolicFrameInfMat :
    (hyperbolicFrameInfMat (E := E) p)ᴴ =
      star (invSqrtTwo E) • (PD p (InfiniteAdeleRing E))ᵀ := by
  simp [hyperbolicFrameInfMat, PD, fromBlocks_conjTranspose, fromBlocks_transpose]

private theorem hyperbolicFrameInfMat_mul_conjTranspose :
    hyperbolicFrameInfMat (E := E) p * (hyperbolicFrameInfMat (E := E) p)ᴴ = 1 := by
  -- `star r * r` is the inverse of two, so this is `pd_inv`.
  have h : star (invSqrtTwo E) * invSqrtTwo E = ⅟(2 : InfiniteAdeleRing E) := by
    rw [star_invSqrtTwo]
    exact (invOf_eq_right_inv (two_mul_invSqrtTwo_mul_self E)).symm
  rw [conjTranspose_hyperbolicFrameInfMat, hyperbolicFrameInfMat, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, ← Matrix.mul_smul, mul_comm (invSqrtTwo E), h]
  exact pd_inv p (InfiniteAdeleRing E)

/-- The archimedean frame `(1/√2) (1 −1; 1 1)` of the hyperbolic space, with inverse
`(1/√2) (1 1; −1 1)`. -/
private def hyperbolicFrameInf : GL (p ⊕ p) (InfiniteAdeleRing E) :=
  Units.mkOfMulEqOne (hyperbolicFrameInfMat p) (star (invSqrtTwo E) • (PD p (InfiniteAdeleRing E))ᵀ)
    (by
      rw [← conjTranspose_hyperbolicFrameInfMat]
      exact hyperbolicFrameInfMat_mul_conjTranspose p)

private theorem val_hyperbolicFrameInf :
    (hyperbolicFrameInf (E := E) p : Matrix (p ⊕ p) (p ⊕ p) (InfiniteAdeleRing E)) =
      hyperbolicFrameInfMat p :=
  Units.val_mkOfMulEqOne ..

private theorem val_inv_hyperbolicFrameInf :
    (↑(hyperbolicFrameInf (E := E) p)⁻¹ : Matrix (p ⊕ p) (p ⊕ p) (InfiniteAdeleRing E)) =
      star (invSqrtTwo E) • (PD p (InfiniteAdeleRing E))ᵀ :=
  Units.inv_eq_of_mul_eq_one_right <| by
    rw [val_hyperbolicFrameInf, ← conjTranspose_hyperbolicFrameInfMat]
    exact hyperbolicFrameInfMat_mul_conjTranspose p

/-! ### The finite frame of the hyperbolic space -/

variable {p}

private def hyperbolicFrameFinMat (c ε : 𝔸ᶠ[E]) : Matrix (p ⊕ p) (p ⊕ p) 𝔸ᶠ[E] :=
  fromBlocks 1 (-c • 1) (ε • 1) ((c * star ε) • 1)

private def hyperbolicFrameFinInvMat (c ε : 𝔸ᶠ[E]) : Matrix (p ⊕ p) (p ⊕ p) 𝔸ᶠ[E] :=
  fromBlocks (star ε • 1) 1 ((star c * ε) • 1) (-star c • 1)

private theorem conjTranspose_hyperbolicFrameFinMat_mul_JD (c ε : 𝔸ᶠ[E]) :
    (hyperbolicFrameFinMat (p := p) c ε)ᴴ * JD p 𝔸ᶠ[E] = hyperbolicFrameFinInvMat c ε := by
  simp [hyperbolicFrameFinMat, hyperbolicFrameFinInvMat, JD, fromBlocks_conjTranspose,
    fromBlocks_multiply, star_mul, mul_comm]

private theorem hyperbolicFrameFinInvMat_mul {c ε : 𝔸ᶠ[E]} (hc : star c * c = -1)
    (hε : ε + star ε = 1) :
    hyperbolicFrameFinInvMat (p := p) c ε * hyperbolicFrameFinMat c ε = 1 := by
  have h₁ : star ε + ε = 1 := by rw [add_comm, hε]
  have h₂ : star c * ε + -(ε * star c) = 0 := by ring
  have h₃ : -(c * (star c * ε)) + -(c * star ε * star c) = 1 := by
    calc -(c * (star c * ε)) + -(c * star ε * star c)
        = -(star c * c) * (ε + star ε) := by ring
      _ = 1 := by rw [hc, hε]; ring
  rw [hyperbolicFrameFinInvMat, hyperbolicFrameFinMat, fromBlocks_multiply, ← fromBlocks_one]
  simp [smul_smul, -neg_smul, ← add_smul, h₁, h₂, h₃]

/-- The finite frame `(1 −c; ε c·conj ε)` of the hyperbolic space, with inverse
`(conj ε 1; conj c·ε −conj c)`, for `conj c · c = −1` and `ε + conj ε = 1`. -/
private def hyperbolicFrameFin {c ε : 𝔸ᶠ[E]} (hc : star c * c = -1) (hε : ε + star ε = 1) :
    GL (p ⊕ p) 𝔸ᶠ[E] :=
  Units.mkOfMulEqOne (hyperbolicFrameFinMat c ε) (hyperbolicFrameFinInvMat c ε)
    (mul_eq_one_comm.mp (hyperbolicFrameFinInvMat_mul hc hε))

private theorem val_hyperbolicFrameFin {c ε : 𝔸ᶠ[E]} (hc : star c * c = -1)
    (hε : ε + star ε = 1) :
    (hyperbolicFrameFin (p := p) hc hε : Matrix (p ⊕ p) (p ⊕ p) 𝔸ᶠ[E]) =
      hyperbolicFrameFinMat c ε :=
  Units.val_mkOfMulEqOne ..

private theorem val_inv_hyperbolicFrameFin {c ε : 𝔸ᶠ[E]} (hc : star c * c = -1)
    (hε : ε + star ε = 1) :
    (↑(hyperbolicFrameFin (p := p) hc hε)⁻¹ : Matrix (p ⊕ p) (p ⊕ p) 𝔸ᶠ[E]) =
      hyperbolicFrameFinInvMat c ε :=
  Units.inv_eq_of_mul_eq_one_right <| by
    rw [val_hyperbolicFrameFin]
    exact mul_eq_one_comm.mp (hyperbolicFrameFinInvMat_mul hc hε)

/-! ### The framed hyperbolic space -/

variable (p)

/-- The **hyperbolic space** `H_p` with an adelic frame of signs `+1` on the first and `−1` on the
second copy of `p`: the Gram matrix `(0 1; 1 0)` on `p ⊕ p`, with the frame
`x_∞ = (1/√2) (1 −1; 1 1)` and `x_f = (1 −c; ε c·conj ε)`, for finite adeles `c` with
`conj c · c = −1` and `ε` with `ε + conj ε = 1`. -/
def hyperbolic {c ε : 𝔸ᶠ[E]} (hc : star c * c = -1) (hε : ε + star ε = 1) :
    FramedHermitianSpace E (Sum.elim (1 : p → ℤˣ) (-1 : p → ℤˣ)) where
  gram := JD p E
  frame := (hyperbolicFrameInf p, hyperbolicFrameFin (p := p) hc hε)
  star_mul_gram_mul_fst := by
    have hJD : (JD p E).map (algebraMap E (InfiniteAdeleRing E)) = JD p (InfiniteAdeleRing E) := by
      simp [JD, fromBlocks_map]
    have h2 : invSqrtTwo E * (star (invSqrtTwo E) * 2) = 1 := by
      rw [star_invSqrtTwo, ← mul_assoc, mul_comm _ 2, two_mul_invSqrtTwo_mul_self]
    rw [val_hyperbolicFrameInf, Matrix.star_eq_conjTranspose, hJD,
      conjTranspose_hyperbolicFrameInfMat, hyperbolicFrameInfMat]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, jd_transform, h2, one_smul]
    ext (i | i) (j | j) <;> simp [s_as_blocks, Matrix.one_apply, Matrix.diagonal_apply, apply_ite]
  star_mul_gram_mul_snd := by
    have hJD : (JD p E).map (algebraMap E 𝔸ᶠ[E]) = JD p 𝔸ᶠ[E] := by
      simp [JD, fromBlocks_map]
    rw [val_hyperbolicFrameFin, Matrix.star_eq_conjTranspose, hJD,
      conjTranspose_hyperbolicFrameFinMat_mul_JD, hyperbolicFrameFinInvMat_mul hc hε]

variable {c ε : 𝔸ᶠ[E]} (hc : star c * c = -1) (hε : ε + star ε = 1)

/-- The Gram matrix of `H_p` is `(0 1; 1 0)`. -/
@[simp]
theorem gram_hyperbolic : (hyperbolic p hc hε).gram = JD p E :=
  (rfl)

/-- The archimedean frame of `H_p` is `(1/√2) (1 −1; 1 1)`. -/
@[simp]
theorem val_frame_fst_hyperbolic :
    ((hyperbolic p hc hε).frame.1 : Matrix (p ⊕ p) (p ⊕ p) (InfiniteAdeleRing E)) =
      invSqrtTwo E • fromBlocks 1 (-1) 1 1 := by
  dsimp only [hyperbolic]
  rw [val_hyperbolicFrameInf, hyperbolicFrameInfMat, PD]

/-- The inverse of the archimedean frame of `H_p` is `(1/√2) (1 1; −1 1)`. -/
@[simp↓]
theorem val_inv_frame_fst_hyperbolic :
    (↑(hyperbolic p hc hε).frame.1⁻¹ : Matrix (p ⊕ p) (p ⊕ p) (InfiniteAdeleRing E)) =
      invSqrtTwo E • fromBlocks 1 1 (-1) 1 := by
  dsimp only [hyperbolic]
  rw [val_inv_hyperbolicFrameInf, star_invSqrtTwo]
  simp [PD, fromBlocks_transpose]

/-- The finite frame of `H_p` is `(1 −c; ε c·conj ε)`. -/
@[simp]
theorem val_frame_snd_hyperbolic :
    ((hyperbolic p hc hε).frame.2 : Matrix (p ⊕ p) (p ⊕ p) 𝔸ᶠ[E]) =
      fromBlocks 1 (-c • 1) (ε • 1) ((c * star ε) • 1) := by
  dsimp only [hyperbolic]
  rw [val_hyperbolicFrameFin, hyperbolicFrameFinMat]

/-- The inverse of the finite frame of `H_p` is `(conj ε 1; conj c·ε −conj c)`. -/
@[simp↓]
theorem val_inv_frame_snd_hyperbolic :
    (↑(hyperbolic p hc hε).frame.2⁻¹ : Matrix (p ⊕ p) (p ⊕ p) 𝔸ᶠ[E]) =
      fromBlocks (star ε • 1) 1 ((star c * ε) • 1) (-star c • 1) := by
  dsimp only [hyperbolic]
  rw [val_inv_hyperbolicFrameFin, hyperbolicFrameFinInvMat]

variable (hcO : c ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E)
  (hεO : ε ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E)
include hcO hεO

/-- **The frame of `H_p` is orthonormal and integral** when `c` and `ε` are integral. -/
theorem isOrthoIntegral_frame_hyperbolic :
    IsOrthoIntegral (((hyperbolic p hc hε).frame.1 : Matrix (p ⊕ p) (p ⊕ p) (InfiniteAdeleRing E)),
      ((hyperbolic p hc hε).frame.2 : Matrix (p ⊕ p) (p ⊕ p) 𝔸ᶠ[E])) where
  conjTranspose_mul_self := by
    have hconj : ((hyperbolic p hc hε).frame.1 : Matrix (p ⊕ p) (p ⊕ p) (InfiniteAdeleRing E))ᴴ =
        ↑(hyperbolic p hc hε).frame.1⁻¹ := by
      dsimp only [hyperbolic]
      rw [val_hyperbolicFrameInf, val_inv_hyperbolicFrameInf]
      exact conjTranspose_hyperbolicFrameInfMat p
    dsimp only
    rw [hconj, Units.inv_mul]
  mem_integralAdeles i j := by
    have hstar := (NumberField.IsCMField.star_mem_integralAdeles_iff (E := E)).2 hεO
    dsimp only
    rw [val_frame_snd_hyperbolic]
    rcases i with i | i <;> rcases j with j | j
    · rw [fromBlocks_apply₁₁]
      exact one_mem (FiniteAdeleRing.integralAdeles (𝓞 E) E).toSubring.matrix i j
    · rw [fromBlocks_apply₁₂, Matrix.smul_one_eq_diagonal]
      exact (Matrix.diagonal_mem_matrix_iff (zero_mem _)).2 (fun _ ↦ neg_mem hcO) i j
    · rw [fromBlocks_apply₂₁, Matrix.smul_one_eq_diagonal]
      exact (Matrix.diagonal_mem_matrix_iff (zero_mem _)).2 (fun _ ↦ hεO) i j
    · rw [fromBlocks_apply₂₂, Matrix.smul_one_eq_diagonal]
      exact (Matrix.diagonal_mem_matrix_iff (zero_mem _)).2 (fun _ ↦ mul_mem hcO hstar) i j

/-- **The inverse of the frame of `H_p` is orthonormal and integral** when `c` and `ε` are
integral. -/
theorem isOrthoIntegral_inv_frame_hyperbolic :
    IsOrthoIntegral
      ((↑(hyperbolic p hc hε).frame.1⁻¹ : Matrix (p ⊕ p) (p ⊕ p) (InfiniteAdeleRing E)),
        (↑(hyperbolic p hc hε).frame.2⁻¹ : Matrix (p ⊕ p) (p ⊕ p) 𝔸ᶠ[E])) where
  conjTranspose_mul_self := by
    have hconj : (↑(hyperbolic p hc hε).frame.1⁻¹ :
        Matrix (p ⊕ p) (p ⊕ p) (InfiniteAdeleRing E))ᴴ = (hyperbolic p hc hε).frame.1 := by
      dsimp only [hyperbolic]
      rw [val_inv_hyperbolicFrameInf, val_hyperbolicFrameInf,
        ← conjTranspose_hyperbolicFrameInfMat p, conjTranspose_conjTranspose]
    dsimp only
    rw [hconj, Units.mul_inv]
  mem_integralAdeles i j := by
    have hfwd := (isOrthoIntegral_frame_hyperbolic p hc hε hcO hεO).mem_integralAdeles
    have hJD : ∀ a b, (JD p 𝔸ᶠ[E]) a b ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E := by
      rintro (a | a) (b | b)
      · exact zero_mem _
      · exact one_mem (FiniteAdeleRing.integralAdeles (𝓞 E) E).toSubring.matrix a b
      · exact one_mem (FiniteAdeleRing.integralAdeles (𝓞 E) E).toSubring.matrix a b
      · exact zero_mem _
    have hinv : (↑(hyperbolic p hc hε).frame.2⁻¹ : Matrix (p ⊕ p) (p ⊕ p) 𝔸ᶠ[E]) =
        ((hyperbolic p hc hε).frame.2 : Matrix (p ⊕ p) (p ⊕ p) 𝔸ᶠ[E])ᴴ * JD p 𝔸ᶠ[E] := by
      dsimp only [hyperbolic]
      rw [val_inv_hyperbolicFrameFin, val_hyperbolicFrameFin]
      exact (conjTranspose_hyperbolicFrameFinMat_mul_JD c ε).symm
    dsimp only
    rw [hinv, Matrix.mul_apply]
    refine sum_mem fun k _ ↦ mul_mem ?_ (hJD k j)
    rw [Matrix.conjTranspose_apply]
    exact (NumberField.IsCMField.star_mem_integralAdeles_iff (E := E)).2 (hfwd k i)

end TauCeti.FramedHermitianSpace
