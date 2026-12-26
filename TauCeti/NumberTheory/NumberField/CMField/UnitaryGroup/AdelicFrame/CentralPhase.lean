/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame
public import TauCeti.NumberTheory.NumberField.Global.Adeles.RationalMatrices
import TauCeti.Data.Matrix.Basic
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

The frame coordinates `V.rationalFrameCoords X = (x_∞⁻¹ X, x_f⁻¹ X)` of a rational matrix `X`,
assembled into one adelic matrix by `Matrix.prodEquiv`, form `V.adelicFrameInvMul X`, the adelic
matrix `x⁻¹ X` whose unipotent radical appears in the reduction theory of cusps; it equals
`V.adelicFrame⁻¹ * X` over `𝔸` (`FramedHermitianSpace.adelicFrameInvMul_eq`). Its infinite part
determines `X` (`FramedHermitianSpace.map_fst_adelicFrameInvMul_injective`), and the infinite
component of a rational point `x⁻¹ γ x` acts on it as `γ` acts on `X`
(`FramedHermitianSpace.map_fst_adelicFrameInvMul_mul`).

The calculation is the phase computation in `New.Space.Splitting.thetaTerm_radicalCentre_mul`
in [grh-lean, DescentVanishing.lean][phase]. It is the step that extracts the Gram fibre from
the Fourier coefficient of a theta lift along the centre of a unipotent radical: integrating the
character `ψ(tr(b (Q[v] − T)))` over the symmetric matrices `b` keeps only the vectors `v` with
`Q[v] = T`. This is the calculation displayed before Proposition 2.1.1 in Section 2.1 of
P. Walls, *The theta correspondence, periods of automorphic forms and special values of standard
automorphic L-functions*, arXiv:1501.01565 (2015), there for symplectic-orthogonal pairs.

[phase]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Weil/Periods/DescentVanishing.lean#L199-L218
-/

public section

noncomputable section

open Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

variable {E ι p q : Type*} [Field E] [NumberField E] [Fintype ι] [DecidableEq ι]

/-- The standard adelic additive character evaluated at half the trace of the matrix product
`(−2 j M) Gram(U)` for a frame `U` in model coordinates. The archimedean Gram matrix uses the
signs `s` and the finite Gram matrix uses the identity. -/
def centralFramePhase [IsCMField E] [Fintype p] (s : ι → ℤˣ) (j : E)
    (U : Matrix ι p (InfiniteAdeleRing E) × Matrix ι p 𝔸ᶠ[E]) (M : Matrix p p 𝔸[E]) : Circle :=
  let G : Matrix p p 𝔸[E] := (Matrix.prodEquiv p p (InfiniteAdeleRing E) 𝔸ᶠ[E]).symm
    (U.1ᴴ * diagonal (fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) * U.1, U.2ᴴ * U.2)
  GlobalNumberFields.adeleAddChar E
    (algebraMap E 𝔸[E] (2⁻¹ : E) * ((algebraMap E 𝔸[E] (-j * 2) • M) * G).trace)

/-- The central frame phase of any frame `U` unfolded: the standard character of half the trace of
`(−2 j M)` times the Gram matrix of `U`, assembled from its signed archimedean and its finite
Gram matrices. -/
theorem centralFramePhase_def [IsCMField E] [Fintype p] (s : ι → ℤˣ) (j : E)
    (U : Matrix ι p (InfiniteAdeleRing E) × Matrix ι p 𝔸ᶠ[E]) (M : Matrix p p 𝔸[E]) :
    centralFramePhase s j U M =
      let G : Matrix p p 𝔸[E] := (Matrix.prodEquiv p p (InfiniteAdeleRing E) 𝔸ᶠ[E]).symm
        (U.1ᴴ * diagonal (fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) * U.1, U.2ᴴ * U.2)
      GlobalNumberFields.adeleAddChar E
        (algebraMap E 𝔸[E] (2⁻¹ : E) * ((algebraMap E 𝔸[E] (-j * 2) • M) * G).trace) := by
  simp only [centralFramePhase]

/-- The central phase of the zero parameter is one for every adelic frame. -/
@[simp]
theorem centralFramePhase_zero [IsCMField E] [Fintype p] (s : ι → ℤˣ) (j : E)
    (U : Matrix ι p (InfiniteAdeleRing E) × Matrix ι p 𝔸ᶠ[E]) :
    centralFramePhase s j U 0 = 1 := by
  simp [centralFramePhase_def]

/-- Adding two central parameters multiplies their phases at the same adelic frame. -/
theorem centralFramePhase_add [IsCMField E] [Fintype p] (s : ι → ℤˣ) (j : E)
    (U : Matrix ι p (InfiniteAdeleRing E) × Matrix ι p 𝔸ᶠ[E]) (M N : Matrix p p 𝔸[E]) :
    centralFramePhase s j U (M + N) = centralFramePhase s j U M * centralFramePhase s j U N := by
  simp only [centralFramePhase_def, smul_add, Matrix.add_mul, trace_add, mul_add,
    AddChar.map_add_eq_mul]

namespace FramedHermitianSpace

variable [IsCMField E] {s : ι → ℤˣ} (V : FramedHermitianSpace E s)

/-- The columns of a rational matrix in the archimedean and finite coordinates of the frame. -/
def rationalFrameCoords (X : Matrix ι p E) :
    Matrix ι p (InfiniteAdeleRing E) × Matrix ι p 𝔸ᶠ[E] :=
  ((V.frame.1 : Matrix ι ι _)⁻¹ * X.map (algebraMap E _),
    (V.frame.2 : Matrix ι ι _)⁻¹ * X.map (algebraMap E _))

/-- The archimedean coordinates of the columns of a rational matrix. -/
@[simp]
theorem rationalFrameCoords_fst (X : Matrix ι p E) :
    (V.rationalFrameCoords X).1 =
      (V.frame.1 : Matrix ι ι (InfiniteAdeleRing E))⁻¹ * X.map (algebraMap E _) := by
  simp only [rationalFrameCoords]

/-- The finite coordinates of the columns of a rational matrix. -/
@[simp]
theorem rationalFrameCoords_snd (X : Matrix ι p E) :
    (V.rationalFrameCoords X).2 = (V.frame.2 : Matrix ι ι 𝔸ᶠ[E])⁻¹ * X.map (algebraMap E _) := by
  simp only [rationalFrameCoords]

/-- The adelic matrix `x⁻¹ X` of a matrix `X` over `E`, where `x = (x_∞, x_f)` is the adelic frame
of `V`: the frame coordinates `V.rationalFrameCoords X = (x_∞⁻¹ X, x_f⁻¹ X)` assembled into one
adelic matrix. It is `V.adelicFrame⁻¹ * X` over `𝔸` (`adelicFrameInvMul_eq`). -/
noncomputable def adelicFrameInvMul (X : Matrix ι p E) : Matrix ι p 𝔸[E] :=
  (Matrix.prodEquiv ι p (InfiniteAdeleRing E) 𝔸ᶠ[E]).symm (V.rationalFrameCoords X)

/-- Splitting `V.adelicFrameInvMul X` into its infinite and finite parts gives the frame
coordinates `V.rationalFrameCoords X`. -/
theorem prodEquiv_adelicFrameInvMul (X : Matrix ι p E) :
    Matrix.prodEquiv ι p (InfiniteAdeleRing E) 𝔸ᶠ[E] (V.adelicFrameInvMul X) =
      V.rationalFrameCoords X :=
  Equiv.apply_symm_apply _ _

/-- The infinite part of `V.adelicFrameInvMul X` is `x_∞⁻¹ X`. -/
@[simp]
theorem map_fst_adelicFrameInvMul (X : Matrix ι p E) :
    (V.adelicFrameInvMul X).map Prod.fst = (↑V.frame.1⁻¹ : Matrix ι ι (InfiniteAdeleRing E)) *
      X.map (algebraMap E (InfiniteAdeleRing E)) := by
  rw [adelicFrameInvMul, Matrix.map_fst_prodEquiv_symm, rationalFrameCoords_fst, coe_units_inv]

/-- The finite part of `V.adelicFrameInvMul X` is `x_f⁻¹ X`. -/
@[simp]
theorem map_snd_adelicFrameInvMul (X : Matrix ι p E) :
    (V.adelicFrameInvMul X).map Prod.snd =
      (↑V.frame.2⁻¹ : Matrix ι ι 𝔸ᶠ[E]) * X.map (algebraMap E 𝔸ᶠ[E]) := by
  rw [adelicFrameInvMul, Matrix.map_snd_prodEquiv_symm, rationalFrameCoords_snd, coe_units_inv]

/-- The infinite part `x_∞⁻¹ X` of `V.adelicFrameInvMul X` determines `X`. -/
theorem map_fst_adelicFrameInvMul_injective :
    Function.Injective fun X : Matrix ι p E ↦ (V.adelicFrameInvMul X).map Prod.fst := by
  intro X Y h
  have h' := congrArg ((V.frame.1 : Matrix ι ι (InfiniteAdeleRing E)) * ·) h
  simp only [map_fst_adelicFrameInvMul, ← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel,
    Units.val_one, Matrix.one_mul] at h'
  exact Matrix.map_injective (algebraMap E (InfiniteAdeleRing E)).injective h'

/-- If `X ≠ 0`, the infinite part `x_∞⁻¹ X` of `V.adelicFrameInvMul X` is not zero. -/
theorem map_fst_adelicFrameInvMul_ne_zero {X : Matrix ι p E} (hX : X ≠ 0) :
    (V.adelicFrameInvMul X).map Prod.fst ≠ 0 := fun h ↦
  hX <| V.map_fst_adelicFrameInvMul_injective <| h.trans <| by simp

/-- The infinite part of `x⁻¹ (γ X)` for a rational point `γ` is the infinite component of
`x⁻¹ γ x` times the infinite part of `x⁻¹ X`. -/
theorem map_fst_adelicFrameInvMul_mul (γ : unitaryGroupOf V.gram) (X : Matrix ι p E) :
    (V.adelicFrameInvMul (((γ : GL ι E) : Matrix ι ι E) * X)).map Prod.fst =
      (((V.rationalEmbedding γ : adelicUnitaryGroup E s) :
        GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).1 : Matrix ι ι (InfiniteAdeleRing E)) *
        (V.adelicFrameInvMul X).map Prod.fst := by
  simp only [coe_rationalEmbedding, map_fst_adelicFrameInvMul, Units.val_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (V.frame.1 : Matrix ι ι (InfiniteAdeleRing E)), Units.mul_inv,
    Matrix.one_mul, Matrix.map_mul]
  -- The matrix of `GeneralLinearGroup.map f γ` is `γ.map f` by definition.
  rfl

/-- `V.adelicFrameInvMul X` is `x⁻¹ X` over `𝔸`, with `x = V.adelicFrame`. -/
theorem adelicFrameInvMul_eq (X : Matrix ι p E) :
    V.adelicFrameInvMul X =
      ((V.adelicFrame⁻¹ : GL ι 𝔸[E]) : Matrix ι ι 𝔸[E]) * X.map (algebraMap E 𝔸[E]) := by
  -- Compare the infinite and the finite parts, given by the two lemmas above.
  refine (Matrix.mul_eq_of_map_fst_of_map_snd ?_ ?_).symm
  · rw [map_fst_adelicFrameInvMul, ← map_fst_adelicFrame, ← map_inv]
    -- Both factors agree entrywise by `GeneralLinearGroup.map_apply` and
    -- `AdeleRing.algebraMap_fst_def`, which hold by `rfl`.
    congr 1
  · rw [map_snd_adelicFrameInvMul, ← map_snd_adelicFrame, ← map_inv]
    -- Both factors agree entrywise by `GeneralLinearGroup.map_apply` and
    -- `AdeleRing.algebraMap_snd_def`, which hold by `rfl`.
    congr 1

/-- The signed Gram matrix of the archimedean frame coordinates `x_∞⁻¹ X`, `x_∞⁻¹ Y` of two families
of rational columns is the image of their rational pairing `Xᴴ V.gram Y`. -/
theorem pairing_rationalFrameCoords_fst (X : Matrix ι p E) (Y : Matrix ι q E) :
    (((V.frame.1⁻¹ : GL ι _) : Matrix ι ι _) * X.map (algebraMap E _) :
        Matrix ι p (InfiniteAdeleRing E))ᴴ * diagonal (fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) *
          (((V.frame.1⁻¹ : GL ι _) : Matrix ι ι _) * Y.map (algebraMap E _) :
            Matrix ι q (InfiniteAdeleRing E)) =
      (Xᴴ * V.gram * Y).map (algebraMap E (InfiniteAdeleRing E)) := by
  simp only [coe_units_inv]
  exact (conjTranspose_inv_mul_mul_mul_inv_mul V.star_mul_gram_mul_fst _ _).trans
    (conjTranspose_map_mul_mul algebraMap_star_comm _ _ _)

/-- The Gram matrix of the finite frame coordinates `x_f⁻¹ X`, `x_f⁻¹ Y` of two families of rational
columns is the image of their rational pairing `Xᴴ V.gram Y`. -/
theorem pairing_rationalFrameCoords_snd (X : Matrix ι p E) (Y : Matrix ι q E) :
    (((V.frame.2⁻¹ : GL ι _) : Matrix ι ι _) * X.map (algebraMap E 𝔸ᶠ[E]))ᴴ *
        (((V.frame.2⁻¹ : GL ι _) : Matrix ι ι _) * Y.map (algebraMap E 𝔸ᶠ[E])) =
      (Xᴴ * V.gram * Y).map (algebraMap E 𝔸ᶠ[E]) := by
  rw [coe_units_inv]
  simpa only [Matrix.mul_one] using (conjTranspose_inv_mul_mul_mul_inv_mul
    V.star_mul_gram_mul_snd _ _).trans (conjTranspose_map_mul_mul algebraMap_star_comm _ _ _)

/-- The two local matrix pairings of families of rational columns assemble to the adelic
image of their rational pairing. The families may have different numbers of columns. -/
theorem pairing_rationalFrameCoords (X : Matrix ι p E) (Y : Matrix ι q E) :
    (Matrix.prodEquiv p q (InfiniteAdeleRing E) 𝔸ᶠ[E]).symm
      ((V.rationalFrameCoords X).1ᴴ * diagonal (fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) *
        (V.rationalFrameCoords Y).1, (V.rationalFrameCoords X).2ᴴ * (V.rationalFrameCoords Y).2) =
      (Xᴴ * V.gram * Y).map (algebraMap E 𝔸[E]) := by
  rw [Equiv.symm_apply_eq, GlobalNumberFields.prodEquiv_map_algebraMap]
  simp only [rationalFrameCoords_fst, rationalFrameCoords_snd, ← coe_units_inv]
  exact Prod.ext (V.pairing_rationalFrameCoords_fst X Y) (V.pairing_rationalFrameCoords_snd X Y)

/-- The frame coordinates of a rational matrix `X` with `X* J X = 0` are isotropic at both kinds of
places: `X_∞* diag(s) X_∞ = 0` and `X_f* X_f = 0`. -/
theorem pairing_rationalFrameCoords_eq_zero {X : Matrix ι p E} (hX : Xᴴ * V.gram * X = 0) :
    (V.rationalFrameCoords X).1ᴴ * diagonal (fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) *
        (V.rationalFrameCoords X).1 = 0 ∧
      (V.rationalFrameCoords X).2ᴴ * (V.rationalFrameCoords X).2 = 0 := by
  have hG := congrArg (Matrix.prodEquiv _ _ _ _) (V.pairing_rationalFrameCoords X X)
  rw [Equiv.apply_symm_apply, GlobalNumberFields.prodEquiv_map_algebraMap, hX] at hG
  simpa only [Prod.mk.injEq, Matrix.map_zero _ (map_zero _)] using hG

/-- The half trace in frame coordinates is the trace character labelled by the negative
`j`-multiple of the rational Gram matrix. -/
theorem centralFramePhase_rationalFrameCoords [Fintype p] (j : E) (X : Matrix ι p E)
    (M : Matrix p p 𝔸[E]) :
    centralFramePhase s j (V.rationalFrameCoords X) M =
      GlobalNumberFields.adeleAddChar E (((-j • (Xᴴ * V.gram * X)).map (algebraMap E 𝔸[E]) *
        M).trace) := by
  simp only [centralFramePhase_def, V.pairing_rationalFrameCoords,
    Matrix.map_smul' _ _ _ (map_mul _), Matrix.smul_mul, trace_smul, smul_eq_mul]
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
