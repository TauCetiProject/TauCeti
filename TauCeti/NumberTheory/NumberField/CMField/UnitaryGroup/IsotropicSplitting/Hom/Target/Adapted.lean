/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdaptedPoint
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.Hom.Target
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Kronecker
import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Matrix.OrthoIntegral

/-!
# The induced splitting of maps into a base-adapted space is adapted

For a splitting `D` of `V` over `V₀` along `p` and a framed hermitian space `T` on `m`, the induced
splitting `TauCeti.IsotropicSplitting.homTarget` of `Hom(T, V)` over `Hom(T, V₀)` has the frames
`x_V⁻¹ l ⊗ x_Tᵀ`, `x_V⁻¹ k ⊗ (J_T x_T)ᵀ` and `x_V⁻¹ ι x₀ ⊗ 1`. Scaled by
`t = 1 ⊗ (x_T*)ᵀ`, these become the adelic frames of `D` tensored with `1`, the frame `k` tensored
with `diag(t)` at the infinite places, since `x_T* J_T x_T` is `diag(t)` at the infinite places
and `1` at the finite places. So if `D` is base-adapted, the point `1` is adapted to `t` for the
induced splitting.

## Main definitions

* `TauCeti.FramedHermitianSpace.homTargetScaling`: the scaling `t = 1 ⊗ (x_T*)ᵀ`.

## Main results

* `TauCeti.IsotropicSplitting.adelicFramesAt_homTarget_one_homTargetScaling`: the frames of the
  induced splitting seen from `1` and scaled by `t`.
* `TauCeti.IsotropicSplitting.isAdapted_homTarget`: if `D` is base-adapted, `1` is adapted to `t`
  for the induced splitting of `Hom(T, V)`.

## References

This is the target counterpart of `TauCeti.IsotropicSplitting.isAdapted_homSource`, which is
ported from `New.Exchange.isAdapted_homSource` in `src/Lib/Weil/MixedModel/AdaptedSplitting.lean`
of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean). The source has no target counterpart: it
reaches the real part of the terms along a line through `New.Exchange.isAdapted_lineTermSplitting`
in `src/Lib/SiegelWeil/Tower/LineTerms.lean` of that repository, the adaptedness of one composite
splitting; here the composite is replaced by the two induced splittings.
-/

public section
noncomputable section

open Matrix NumberField
open scoped Kronecker NumberField.AdeleRing

namespace TauCeti

namespace FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {m : Type*} [Fintype m]
  [DecidableEq m] {t : m → ℤˣ} (T : FramedHermitianSpace E t) (p : Type*) [Fintype p]
  [DecidableEq p]

/-- The **target scaling of the space of maps** `t = 1 ⊗ (x_T*)ᵀ` in `GL_{p × m}(𝔸)`, by
archimedean and finite components. -/
def homTargetScaling : GL (p × m) (InfiniteAdeleRing E) × GL (p × m) 𝔸ᶠ[E] :=
  (GeneralLinearGroup.kroneckerHom (1, GeneralLinearGroup.inverseTranspose (star T.frame.1)⁻¹),
    GeneralLinearGroup.kroneckerHom (1, GeneralLinearGroup.inverseTranspose (star T.frame.2)⁻¹))

/-- The archimedean component of the target scaling is `1 ⊗ (x_{T,∞}*)ᵀ`. -/
@[simp]
theorem coe_homTargetScaling_fst :
    (((T.homTargetScaling p).1 : GL (p × m) (InfiniteAdeleRing E)) :
        Matrix (p × m) (p × m) (InfiniteAdeleRing E)) =
      (1 : Matrix p p _) ⊗ₖ (star (T.frame.1 : Matrix m m (InfiniteAdeleRing E)))ᵀ := by
  rw [homTargetScaling, GeneralLinearGroup.coe_kroneckerHom,
    GeneralLinearGroup.coe_inverseTranspose, inv_inv, Units.coe_star, Units.val_one]

/-- The finite component of the target scaling is `1 ⊗ (x_{T,f}*)ᵀ`. -/
@[simp]
theorem coe_homTargetScaling_snd :
    (((T.homTargetScaling p).2 : GL (p × m) 𝔸ᶠ[E]) : Matrix (p × m) (p × m) 𝔸ᶠ[E]) =
      (1 : Matrix p p _) ⊗ₖ (star (T.frame.2 : Matrix m m 𝔸ᶠ[E]))ᵀ := by
  rw [homTargetScaling, GeneralLinearGroup.coe_kroneckerHom,
    GeneralLinearGroup.coe_inverseTranspose, inv_inv, Units.coe_star, Units.val_one]

/-- The archimedean component of the inverse of the target scaling is
`1 ⊗ ((x_{T,∞}*)⁻¹)ᵀ`. -/
theorem coe_inv_homTargetScaling_fst :
    (((T.homTargetScaling p).1⁻¹ : GL (p × m) (InfiniteAdeleRing E)) :
        Matrix (p × m) (p × m) (InfiniteAdeleRing E)) =
      (1 : Matrix p p _) ⊗ₖ (star (T.frame.1 : Matrix m m (InfiniteAdeleRing E)))⁻¹ᵀ := by
  rw [homTargetScaling, ← map_inv, Prod.inv_mk, inv_one, ← map_inv,
    GeneralLinearGroup.coe_kroneckerHom, GeneralLinearGroup.coe_inverseTranspose, inv_inv,
    coe_units_inv, Units.coe_star, Units.val_one]

/-- The finite component of the inverse of the target scaling is `1 ⊗ ((x_{T,f}*)⁻¹)ᵀ`. -/
theorem coe_inv_homTargetScaling_snd :
    (((T.homTargetScaling p).2⁻¹ : GL (p × m) 𝔸ᶠ[E]) : Matrix (p × m) (p × m) 𝔸ᶠ[E]) =
      (1 : Matrix p p _) ⊗ₖ (star (T.frame.2 : Matrix m m 𝔸ᶠ[E]))⁻¹ᵀ := by
  rw [homTargetScaling, ← map_inv, Prod.inv_mk, inv_one, ← map_inv,
    GeneralLinearGroup.coe_kroneckerHom, GeneralLinearGroup.coe_inverseTranspose, inv_inv,
    coe_units_inv, Units.coe_star, Units.val_one]

end FramedHermitianSpace

namespace IsotropicSplitting

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n n₀ p m : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p] [Fintype m]
  [DecidableEq m] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {t : m → ℤˣ} {V : FramedHermitianSpace E s}
  {V₀ : FramedHermitianSpace E s₀} (D : IsotropicSplitting V.gram V₀.gram p)
  (T : FramedHermitianSpace E t)

/-- **The frames of the induced splitting of `Hom(T, V)` seen from `1` and scaled by
`t = 1 ⊗ (x_T*)ᵀ`** are the adelic frames of `D` tensored with `1`, except that the frame `k`
is tensored with `diag(t)` at the infinite places. -/
theorem adelicFramesAt_homTarget_one_homTargetScaling :
    (D.homTarget T).adelicFramesAt 1 (T.homTargetScaling p) =
      (fromCols (fromCols (D.infiniteSplitting.l ⊗ₖ (1 : Matrix m m (InfiniteAdeleRing E)))
          (D.infiniteSplitting.k ⊗ₖ diagonal fun i ↦ ((t i : ℤ) : InfiniteAdeleRing E)))
          (D.infiniteSplitting.ι ⊗ₖ (1 : Matrix m m (InfiniteAdeleRing E))),
        fromCols (fromCols (D.finiteSplitting.l ⊗ₖ (1 : Matrix m m 𝔸ᶠ[E]))
          (D.finiteSplitting.k ⊗ₖ (1 : Matrix m m 𝔸ᶠ[E])))
          (D.finiteSplitting.ι ⊗ₖ (1 : Matrix m m 𝔸ᶠ[E]))) := by
  have h_inf := T.star_mul_gram_mul_fst
  have h_fin := T.star_mul_gram_mul_snd
  refine Prod.ext ?_ ?_
  on_goal 1 =>
    rw [adelicFramesAt_fst, adelicFrames_fst_eq_fromCols_infiniteSplitting, frameScaling_def,
      T.coe_inv_homTargetScaling_fst, T.coe_homTargetScaling_fst, homTarget_infiniteSplitting_l,
      homTarget_infiniteSplitting_k, homTarget_infiniteSplitting_ι]
  on_goal 2 =>
    rw [adelicFramesAt_snd, adelicFrames_snd_eq_fromCols_finiteSplitting, frameScaling_def,
      T.coe_inv_homTargetScaling_snd, T.coe_homTargetScaling_snd, homTarget_finiteSplitting_l,
      homTarget_finiteSplitting_k, homTarget_finiteSplitting_ι]
  all_goals simp only [inv_one, OneMemClass.coe_one, Prod.fst_one, Prod.snd_one, Units.val_one,
    Matrix.one_mul, fromCols_mul_fromBlocks, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_one,
    conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul]
  -- `(J x)ᵀ (x*)ᵀ = (x* J x)ᵀ` is `diag(t)` at the infinite places and `1` at the finite places,
  -- and `xᵀ ((x*)⁻¹ᵀ)ᴴ = (x⁻¹ x)ᵀ = 1`.
  all_goals rw [← transpose_mul, ← Matrix.mul_assoc, ‹star _ * _ * _ = _›,
    conjTranspose_transpose_eq_transpose_conjTranspose, conjTranspose_nonsing_inv,
    star_eq_conjTranspose, conjTranspose_conjTranspose, ← transpose_mul,
    nonsing_inv_mul _ (isUnits_det_units _), transpose_one]
  rw [diagonal_transpose]

/-- **The induced splitting of maps into a base-adapted space is adapted**: if `D` is
base-adapted, the point `1` is adapted to the scaling `t = 1 ⊗ (x_T*)ᵀ` for the induced splitting
of `Hom(T, V)` over `Hom(T, V₀)`. -/
theorem isAdapted_homTarget (hD : IsBaseAdapted V V₀ D) :
    (D.homTarget T).IsAdapted 1 (T.homTargetScaling p) := by
  rw [isBaseAdapted_iff, ← Prod.mk.eta (p := adelicFrames V V₀ D),
    adelicFrames_fst_eq_fromCols_infiniteSplitting,
    adelicFrames_snd_eq_fromCols_finiteSplitting] at hD
  -- The frames of `D` tensored with `1`, with the columns `((p ⊕ p) ⊕ n₀) × m` reordered.
  let e : ((p × m) ⊕ (p × m)) ⊕ (n₀ × m) ≃ ((p ⊕ p) ⊕ n₀) × m :=
    ((Equiv.sumProdDistrib p p m).symm.sumCongr (Equiv.refl _)).trans
      (Equiv.sumProdDistrib (p ⊕ p) n₀ m).symm
  have h_kron : IsOrthoIntegral
      (fromCols (fromCols (D.infiniteSplitting.l ⊗ₖ (1 : Matrix m m _))
          (D.infiniteSplitting.k ⊗ₖ (1 : Matrix m m _)))
          (D.infiniteSplitting.ι ⊗ₖ (1 : Matrix m m _)),
        fromCols (fromCols (D.finiteSplitting.l ⊗ₖ (1 : Matrix m m _))
          (D.finiteSplitting.k ⊗ₖ (1 : Matrix m m _)))
          (D.finiteSplitting.ι ⊗ₖ (1 : Matrix m m _))) := by
    convert (hD.kronecker (IsOrthoIntegral.one (E := E) (n := m))).submatrix
      (Equiv.refl _) e.injective using 2 <;>
      ext ⟨i, j⟩ ((⟨k, x⟩ | ⟨k, x⟩) | ⟨k, x⟩) <;> simp [e]
  -- The frames are these products times `diag(1, 1 ⊗ diag(t), 1)`.
  have h_signs := ((IsOrthoIntegral.one (E := E) (n := p × m)).fromBlocks
    ((IsOrthoIntegral.one (n := p)).kronecker (isOrthoIntegral_diagonal_intCast t))).fromBlocks
      (IsOrthoIntegral.one (n := n₀ × m))
  have h := h_kron.mul h_signs
  dsimp only at h
  rw [isAdapted_iff, adelicFramesAt_homTarget_one_homTargetScaling]
  convert h using 2 <;>
    simp only [fromCols_mul_fromBlocks, Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add,
      ← mul_kronecker_mul, Matrix.one_mul, one_kronecker_one]

end IsotropicSplitting

end TauCeti
