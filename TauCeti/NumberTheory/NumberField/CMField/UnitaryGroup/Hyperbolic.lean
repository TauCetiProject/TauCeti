/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthoIntegral
public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.InvSqrtTwo
public import Mathlib.Algebra.Lie.Classical
import TauCeti.Data.Matrix.Basic
import Mathlib.Tactic.LinearCombination

/-!
# The hyperbolic space with an adelic frame

Let `E` be a CM field and `p` a finite set. The **hyperbolic space** `H_p` has Gram matrix
`J = (0 1; 1 0)` on `p ⊕ p` (Mathlib's `LieAlgebra.Orthogonal.JD p E`). Its form has signature
`(|p|, |p|)` at every infinite place, and it is isometric to the standard form at every finite place
once a finite adele `c` with `conj c · c = −1` and a finite adele `ε` with `ε + conj ε = 1` are
given. This file makes `H_p` a hermitian space with an adelic frame of signs `+1` on the first and
`−1` on the second copy of `p` (`TauCeti.FramedHermitianSpace.hyperbolic`), with the frame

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

/-- The archimedean frame `(1/√2) (1 −1; 1 1)` of the hyperbolic space, with inverse
`(1/√2) (1 1; −1 1)`. -/
private def hyperbolicFrameInf : GL (p ⊕ p) (InfiniteAdeleRing E) where
  val := InfiniteAdeleRing.invSqrtTwo E • fromBlocks 1 (-1) 1 1
  inv := star (InfiniteAdeleRing.invSqrtTwo E) • fromBlocks 1 1 (-1) 1
  val_inv := by
    have h : star (InfiniteAdeleRing.invSqrtTwo E) * (InfiniteAdeleRing.invSqrtTwo E * (1 + 1)) =
        1 := by linear_combination InfiniteAdeleRing.two_mul_star_invSqrtTwo_mul_self E
    ext (i | i) (j | j) : 1 <;> by_cases hij : i = j <;>
      simp [fromBlocks_multiply, Matrix.one_apply, hij, h]
  inv_val := by
    have h : InfiniteAdeleRing.invSqrtTwo E * (star (InfiniteAdeleRing.invSqrtTwo E) * (1 + 1)) =
        1 := by linear_combination InfiniteAdeleRing.two_mul_invSqrtTwo_mul_star_self E
    ext (i | i) (j | j) : 1 <;> by_cases hij : i = j <;>
      simp [fromBlocks_multiply, Matrix.one_apply, hij, h]

variable {p} in
/-- The finite frame `(1 −c; ε c·conj ε)` of the hyperbolic space, with inverse
`(conj ε 1; conj c·ε −conj c)`, for `conj c · c = −1` and `ε + conj ε = 1`. -/
private def hyperbolicFrameFin {c ε : 𝔸ᶠ[E]} (hc : star c * c = -1) (hε : ε + star ε = 1) :
    GL (p ⊕ p) 𝔸ᶠ[E] where
  val := fromBlocks 1 (-c • 1) (ε • 1) ((c * star ε) • 1)
  inv := fromBlocks (star ε • 1) 1 ((star c * ε) • 1) (-star c • 1)
  val_inv := by
    have h₁ : star ε + -(star c * ε * c) = 1 := by linear_combination hε - ε * hc
    have h₂ : 1 + star c * c = 0 := by linear_combination hc
    have h₃ : star ε * ε + star c * ε * (c * star ε) = 0 := by linear_combination star ε * ε * hc
    have h₄ : ε + -(star c * (c * star ε)) = 1 := by linear_combination hε - star ε * hc
    ext (i | i) (j | j) : 1 <;> by_cases hij : i = j <;>
      simp [fromBlocks_multiply, Matrix.one_apply, hij, h₁, h₂, h₃, h₄]
  inv_val := by
    have h₁ : star ε + ε = 1 := by linear_combination hε
    have h₂ : star c * ε + -(ε * star c) = 0 := by ring
    have h₃ : -(c * (star c * ε)) + -(c * star ε * star c) = 1 := by
      linear_combination -hc - star c * c * hε
    ext (i | i) (j | j) : 1 <;> by_cases hij : i = j <;>
      simp [fromBlocks_multiply, Matrix.one_apply, hij, h₁, h₂, h₃]

/-- The **hyperbolic space** `H_p` with an adelic frame of signs `+1` on the first and `−1` on the
second copy of `p`: the Gram matrix `(0 1; 1 0)` on `p ⊕ p`, with the frame
`x_∞ = (1/√2) (1 −1; 1 1)` and `x_f = (1 −c; ε c·conj ε)`, for finite adeles `c` with
`conj c · c = −1` and `ε` with `ε + conj ε = 1`. -/
def hyperbolic {c ε : 𝔸ᶠ[E]} (hc : star c * c = -1) (hε : ε + star ε = 1) :
    FramedHermitianSpace E (Sum.elim (1 : p → ℤˣ) (-1 : p → ℤˣ)) where
  gram := JD p E
  frame := (hyperbolicFrameInf p, hyperbolicFrameFin (p := p) hc hε)
  star_mul_gram_mul_fst := by
    have h := InfiniteAdeleRing.two_mul_invSqrtTwo_mul_star_self E
    have h₁ : InfiniteAdeleRing.invSqrtTwo E * (star (InfiniteAdeleRing.invSqrtTwo E) * (1 + 1)) =
        1 := by linear_combination h
    have h₂ : InfiniteAdeleRing.invSqrtTwo E * (star (InfiniteAdeleRing.invSqrtTwo E) * (-1 + -1)) =
        -1 := by linear_combination -h
    ext (i | i) (j | j) : 1 <;> by_cases hij : i = j <;>
      simp [hyperbolicFrameInf, fromBlocks_multiply, hij, JD, star_eq_conjTranspose,
        fromBlocks_conjTranspose, fromBlocks_map, h₁, h₂]
  star_mul_gram_mul_snd := by
    have h₁ : star ε + ε = 1 := by linear_combination hε
    have h₂ : star c * ε + -(ε * star c) = 0 := by ring
    have h₃ : -(c * (star c * ε)) + -(c * star ε * star c) = 1 := by
      linear_combination -hc - star c * c * hε
    ext (i | i) (j | j) : 1 <;> by_cases hij : i = j <;>
      simp [hyperbolicFrameFin, fromBlocks_multiply, Matrix.one_apply, hij, JD,
        star_eq_conjTranspose, fromBlocks_conjTranspose, fromBlocks_map, h₁, h₂, h₃]

variable {c ε : 𝔸ᶠ[E]} (hc : star c * c = -1) (hε : ε + star ε = 1)

/-- The Gram matrix of `H_p` is `(0 1; 1 0)`. -/
@[simp]
theorem gram_hyperbolic : (hyperbolic p hc hε).gram = JD p E :=
  (rfl)

/-- The archimedean frame of `H_p` is `(1/√2) (1 −1; 1 1)`. -/
@[simp]
theorem val_frame_fst_hyperbolic :
    ((hyperbolic p hc hε).frame.1 : Matrix (p ⊕ p) (p ⊕ p) (InfiniteAdeleRing E)) =
      InfiniteAdeleRing.invSqrtTwo E • fromBlocks 1 (-1) 1 1 :=
  (rfl)

/-- The inverse of the archimedean frame of `H_p` is `(1/√2) (1 1; −1 1)`, written with the
conjugate of `1/√2`. Not `@[simp]`: `simp` rewrites the coercion of an inverse to the inverse of
the matrix (`Matrix.coe_units_inv`). -/
theorem val_inv_frame_fst_hyperbolic :
    (↑(hyperbolic p hc hε).frame.1⁻¹ : Matrix (p ⊕ p) (p ⊕ p) (InfiniteAdeleRing E)) =
      star (InfiniteAdeleRing.invSqrtTwo E) • fromBlocks 1 1 (-1) 1 :=
  (rfl)

/-- The finite frame of `H_p` is `(1 −c; ε c·conj ε)`. -/
@[simp]
theorem val_frame_snd_hyperbolic :
    ((hyperbolic p hc hε).frame.2 : Matrix (p ⊕ p) (p ⊕ p) 𝔸ᶠ[E]) =
      fromBlocks 1 (-c • 1) (ε • 1) ((c * star ε) • 1) :=
  (rfl)

/-- The inverse of the finite frame of `H_p` is `(conj ε 1; conj c·ε −conj c)`. Not `@[simp]`, as
for `val_inv_frame_fst_hyperbolic`. -/
theorem val_inv_frame_snd_hyperbolic :
    (↑(hyperbolic p hc hε).frame.2⁻¹ : Matrix (p ⊕ p) (p ⊕ p) 𝔸ᶠ[E]) =
      fromBlocks (star ε • 1) 1 ((star c * ε) • 1) (-star c • 1) :=
  (rfl)

variable (hcO : c ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E)
  (hεO : ε ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E)
include hcO hεO

/-- **The frame of `H_p` is orthonormal and integral** when `c` and `ε` are integral. -/
theorem isOrthoIntegral_frame_hyperbolic :
    IsOrthoIntegral (((hyperbolic p hc hε).frame.1 : Matrix (p ⊕ p) (p ⊕ p) (InfiniteAdeleRing E)),
      ((hyperbolic p hc hε).frame.2 : Matrix (p ⊕ p) (p ⊕ p) 𝔸ᶠ[E])) where
  conjTranspose_mul_self := by
    have h : InfiniteAdeleRing.invSqrtTwo E * (star (InfiniteAdeleRing.invSqrtTwo E) * (1 + 1)) =
        1 := by linear_combination InfiniteAdeleRing.two_mul_invSqrtTwo_mul_star_self E
    ext (i | i) (j | j) : 1 <;> by_cases hij : i = j <;>
      simp [fromBlocks_multiply, Matrix.one_apply, hij, fromBlocks_conjTranspose, h]
  mem_integralAdeles i j := by
    have hstar := (NumberField.IsCMField.star_mem_integralAdeles_iff (E := E)).2 hεO
    dsimp only
    rw [val_frame_snd_hyperbolic]
    rcases i with i | i <;> rcases j with j | j
    · rw [fromBlocks_apply₁₁, ← one_smul 𝔸ᶠ[E] (1 : Matrix p p 𝔸ᶠ[E])]
      exact Matrix.smul_one_apply_mem (one_mem _) i j
    · rw [fromBlocks_apply₁₂]
      exact Matrix.smul_one_apply_mem (neg_mem hcO) i j
    · rw [fromBlocks_apply₂₁]
      exact Matrix.smul_one_apply_mem hεO i j
    · rw [fromBlocks_apply₂₂]
      exact Matrix.smul_one_apply_mem (mul_mem hcO hstar) i j

/-- **The inverse of the frame of `H_p` is orthonormal and integral** when `c` and `ε` are
integral. -/
theorem isOrthoIntegral_inv_frame_hyperbolic :
    IsOrthoIntegral
      ((↑(hyperbolic p hc hε).frame.1⁻¹ : Matrix (p ⊕ p) (p ⊕ p) (InfiniteAdeleRing E)),
        (↑(hyperbolic p hc hε).frame.2⁻¹ : Matrix (p ⊕ p) (p ⊕ p) 𝔸ᶠ[E])) where
  conjTranspose_mul_self := by
    dsimp only
    rw [val_inv_frame_fst_hyperbolic]
    have h : star (InfiniteAdeleRing.invSqrtTwo E) * (InfiniteAdeleRing.invSqrtTwo E * (1 + 1)) =
        1 := by linear_combination InfiniteAdeleRing.two_mul_star_invSqrtTwo_mul_self E
    ext (i | i) (j | j) : 1 <;> by_cases hij : i = j <;>
      simp [fromBlocks_multiply, Matrix.one_apply, hij, fromBlocks_conjTranspose, h]
  mem_integralAdeles i j := by
    have hstar := (NumberField.IsCMField.star_mem_integralAdeles_iff (E := E)).2 hεO
    have hstarc := (NumberField.IsCMField.star_mem_integralAdeles_iff (E := E)).2 hcO
    dsimp only
    rw [val_inv_frame_snd_hyperbolic]
    rcases i with i | i <;> rcases j with j | j
    · rw [fromBlocks_apply₁₁]
      exact Matrix.smul_one_apply_mem hstar i j
    · rw [fromBlocks_apply₁₂, ← one_smul 𝔸ᶠ[E] (1 : Matrix p p 𝔸ᶠ[E])]
      exact Matrix.smul_one_apply_mem (one_mem _) i j
    · rw [fromBlocks_apply₂₁]
      exact Matrix.smul_one_apply_mem (mul_mem hstarc hεO) i j
    · rw [fromBlocks_apply₂₂]
      exact Matrix.smul_one_apply_mem (neg_mem hstarc) i j

end TauCeti.FramedHermitianSpace
