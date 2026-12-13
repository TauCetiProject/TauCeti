/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame
public import TauCeti.NumberTheory.NumberField.Global.Adeles.RationalMatrices
import TauCeti.LinearAlgebra.Matrix.ConjTranspose

/-!
# The central character of a rational frame

In the mixed model of a split unitary dual pair the central parameter `M` acts on the
slice indexed by the adelic frame `U` by the character of half the trace of
`(−2 j M) Gram(U)`. The Gram matrix here uses the signature form at infinity and the
identity form at the finite places. For a rational frame `X` written in the coordinates
of a framed hermitian space `V`, this character has rational label `−j • (Xᴴ V.gram X)`.
Consequently multiplication by the coefficient character at `j • β` gives the trivial character
precisely on the Gram fibre at `β` when `j ≠ 0`.

The calculation is the phase computation in `New.Space.Splitting.thetaTerm_radicalCentre_mul`
in [grh-lean, DescentVanishing.lean][phase], used for Fourier extraction in Weil §8.9(a).

[phase]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Weil/Periods/DescentVanishing.lean#L199-L218
-/

public section

noncomputable section

open Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

variable {E ι p q : Type*} [Field E] [NumberField E] [Fintype ι] [DecidableEq ι]

/-- The trace character of the central radical parameter `−2j M` on a frame in model
coordinates. The archimedean Gram matrix uses the signs `s`, the finite one the identity. -/
def centralFramePhase [IsCMField E] [Fintype p] (s : ι → ℤˣ) (j : E)
    (U : Matrix ι p (InfiniteAdeleRing E) × Matrix ι p 𝔸ᶠ[E]) (M : Matrix p p 𝔸[E]) : Circle :=
  let G : Matrix p p 𝔸[E] := (Matrix.prodEquiv p p (InfiniteAdeleRing E) 𝔸ᶠ[E]).symm
    (U.1ᴴ * diagonal (fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) * U.1, U.2ᴴ * U.2)
  GlobalNumberFields.adeleAddChar E
    (algebraMap E 𝔸[E] (2⁻¹ : E) * ((algebraMap E 𝔸[E] (-j * 2) • M) * G).trace)

namespace FramedHermitianSpace

variable [IsCMField E] {s : ι → ℤˣ} (V : FramedHermitianSpace E s)

/-- The columns of a rational matrix in the archimedean and finite coordinates of the frame. -/
def rationalFrameCoords (X : Matrix ι p E) :
    Matrix ι p (InfiniteAdeleRing E) × Matrix ι p 𝔸ᶠ[E] :=
  ((V.frame.1 : Matrix ι ι _)⁻¹ * X.map (algebraMap E _),
    (V.frame.2 : Matrix ι ι _)⁻¹ * X.map (algebraMap E _))

/-- The two local matrix pairings of families of rational columns assemble to the adelic
image of their rational pairing. The families may have different numbers of columns. -/
theorem pairing_rationalFrameCoords (X : Matrix ι p E) (Y : Matrix ι q E) :
    (Matrix.prodEquiv p q (InfiniteAdeleRing E) 𝔸ᶠ[E]).symm
      ((V.rationalFrameCoords X).1ᴴ * diagonal (fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) *
        (V.rationalFrameCoords Y).1, (V.rationalFrameCoords X).2ᴴ * (V.rationalFrameCoords Y).2) =
      (Xᴴ * V.gram * Y).map (algebraMap E 𝔸[E]) := by
  apply (Matrix.prodEquiv p q (InfiniteAdeleRing E) 𝔸ᶠ[E]).symm_apply_eq.mpr
  refine Prod.ext ?_ ?_
  · change _ = (Xᴴ * V.gram * Y).map (algebraMap E (InfiniteAdeleRing E))
    rw [rationalFrameCoords, rationalFrameCoords]
    exact (conjTranspose_inv_mul_mul_mul_inv_mul V.star_mul_gram_mul_fst _ _).trans
      (conjTranspose_map_mul_mul algebraMap_star_comm _ _ _)
  · change _ = (Xᴴ * V.gram * Y).map (algebraMap E 𝔸ᶠ[E])
    rw [rationalFrameCoords, rationalFrameCoords]
    simpa only [Matrix.mul_one] using (conjTranspose_inv_mul_mul_mul_inv_mul
      V.star_mul_gram_mul_snd _ _).trans (conjTranspose_map_mul_mul algebraMap_star_comm _ _ _)

/-- The half trace in frame coordinates is the trace character labelled by the negative
`j`-multiple of the rational Gram matrix. -/
theorem centralFramePhase_rationalFrameCoords [Fintype p] (j : E) (X : Matrix ι p E)
    (M : Matrix p p 𝔸[E]) :
    centralFramePhase s j (V.rationalFrameCoords X) M =
      GlobalNumberFields.adeleAddChar E (((-j • (Xᴴ * V.gram * X)).map (algebraMap E 𝔸[E]) *
        M).trace) := by
  simp only [centralFramePhase, V.pairing_rationalFrameCoords, Matrix.map_smul' _ _ _ (map_mul _),
    Matrix.smul_mul, trace_smul, smul_eq_mul]
  rw [trace_mul_comm M, ← mul_assoc, ← map_mul]
  have h : (2⁻¹ : E) * (-j * 2) = -j := by ring
  rw [h]

/-- Multiplying the central frame phase by the Fourier test character gives the trivial
character exactly when the frequency parameter vanishes or the rational Gram matrix is `β`. -/
theorem forall_mul_centralFramePhase_eq_one_iff [Fintype p] (j : E) (X : Matrix ι p E)
    (β : Matrix p p E) :
    (∀ M : Matrix p p 𝔸[E],
      GlobalNumberFields.adeleAddChar E (((j • β).map (algebraMap E 𝔸[E]) * M).trace) *
        centralFramePhase s j (V.rationalFrameCoords X) M = 1) ↔ j = 0 ∨ Xᴴ * V.gram * X = β := by
  simp only [V.centralFramePhase_rationalFrameCoords, neg_smul,
    Matrix.map_neg (algebraMap E 𝔸[E]) (map_neg _), Matrix.neg_mul, trace_neg,
    AddChar.map_neg_eq_inv, mul_inv_eq_one]
  constructor
  · intro h
    have heq := GlobalNumberFields.adeleAddChar_trace_map_mul_injective (funext h)
    by_cases hj : j = 0
    · exact Or.inl hj
    · exact Or.inr ((smul_right_inj hj).mp heq.symm)
  · rintro (rfl | rfl) M <;> simp

end FramedHermitianSpace

end TauCeti
