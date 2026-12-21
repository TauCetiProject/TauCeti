/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.Hom
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum

/-!
# Maps between framed spaces under relabellings and orthogonal sums

Let `E` be a CM field, `s` signs on `n` and `s′` signs on `n′`. Relabelling the coordinates along
bijections `e : n ≃ n₁` and `e′ : n′ ≃ n₂` (`TauCeti.adelicUnitaryGroup.reindexEquiv`) keeps the
determinant, and relabels the action `x ↦ h x g⁻¹` of `G(s) × G(s′)` on the maps
(`TauCeti.adelicUnitaryGroup.onHom`) along `e′ × e`. The second statement is written with an extra
block over the empty coordinates, the form in which products of spaces of data take it.

If `h ∈ G(s′)` is block diagonal along a splitting `e : n₁ ⊕ n₂ ≃ n′` of the coordinates of the
target, the action `x ↦ h x g⁻¹` is block diagonal along the splitting
`(n₁ × n) ⊕ (n₂ × n) ≃ n′ × n` of the rows, and likewise for `g` and the columns. The same holds for
the frames of the spaces of maps (`TauCeti.FramedHermitianSpace.hom`): the frame of `Hom(S, T)` is
block diagonal when that of `T` or that of `S` is.

## Main results

* `TauCeti.adelicUnitaryGroup.det_reindexEquiv`: relabelling keeps the determinant.
* `TauCeti.adelicUnitaryGroup.coe_onHom_reindexEquiv`: `x ↦ h₁ x g₁⁻¹` for the relabelled points
  is the relabelling of `diag(x ↦ h x g⁻¹, 1)` along `(n′ × n) ⊕ ∅ ≃ n₂ × n₁`.
* `TauCeti.adelicUnitaryGroup.det_eq_mul_of_blocks`: the determinant of a block-diagonal point.
* `TauCeti.adelicUnitaryGroup.coe_onHom_of_target_blocks`,
  `TauCeti.adelicUnitaryGroup.coe_onHom_of_source_blocks`: `x ↦ h x g⁻¹` for block-diagonal `h` or
  `g`.
* `TauCeti.FramedHermitianSpace.frame_hom_of_target_blocks`,
  `TauCeti.FramedHermitianSpace.frame_hom_of_source_blocks`: the frame of `Hom(S, T)` when that of
  `T` or that of `S` is block diagonal.

## Attribution

The block-diagonal statements are adapted from the proofs of `New.pairWeil_boxProd_target`,
`New.pairWeil_boxProd_source`, `New.theta_boxProd_target` and `New.theta_boxProd_source` in
`src/Lib/Weil/DualPair/FiniteAction.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean).
-/

public section

open Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti.adelicUnitaryGroup

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n' n₁ n₂ : Type*} [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype n₁] [DecidableEq n₁] [Fintype n₂]
  [DecidableEq n₂] {s : n → ℤˣ} {s' : n' → ℤˣ} {s₁ : n₁ → ℤˣ} {s₂ : n₂ → ℤˣ}

/-- Relabelling the coordinates keeps the determinant. -/
@[simp]
theorem det_reindexEquiv (e : n ≃ n₁) (g : adelicUnitaryGroup E s) :
    det E (s ∘ e.symm) (reindexEquiv E e s g) = det E s g := by
  refine Subtype.ext ?_
  simp only [coe_det, coe_reindexEquiv, Equiv.det_reindexGL]

/-- `x ↦ h₁ x g₁⁻¹` for the relabelled points `g₁ = reindexEquiv e g`, `h₁ = reindexEquiv e′ h` is
the relabelling of `diag(x ↦ h x g⁻¹, 1)` along `(n′ × n) ⊕ ∅ ≃ n₂ × n₁`. -/
theorem coe_onHom_reindexEquiv (e : n ≃ n₁) (e' : n' ≃ n₂) (g : adelicUnitaryGroup E s)
    (h : adelicUnitaryGroup E s') :
    (onHom E (s ∘ e.symm) (s' ∘ e'.symm) (reindexEquiv E e s g, reindexEquiv E e' s' h) :
        GL (n₂ × n₁) (InfiniteAdeleRing E) × GL (n₂ × n₁) 𝔸ᶠ[E]) =
      reindexEquiv E ((Equiv.sumEmpty _ _).trans (e'.prodCongr e)) (Sum.elim (pairSigns s' s) 1)
        (sumHom E (pairSigns s' s) (1 : Empty → ℤˣ) (onHom E s s' (g, h), 1)) := by
  refine Prod.ext (Units.ext (Matrix.ext fun i j ↦ ?_)) (Units.ext (Matrix.ext fun i j ↦ ?_)) <;>
  -- Entrywise bookkeeping: both sides are the entry `(h x g⁻¹)` at the relabelled indices.
  simp only [coe_onHom, coe_reindexEquiv, GeneralLinearGroup.coe_kroneckerHom,
    Equiv.coe_reindexGL, GeneralLinearGroup.coe_inverseTranspose, ← map_inv, coe_units_inv,
    transpose_submatrix, kroneckerMap_apply, submatrix_apply, transpose_apply, coe_sumHom,
    OneMemClass.coe_one, Prod.fst_one, Prod.snd_one, coe_fromBlocksGL, Units.val_one,
    Equiv.symm_trans_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map,
    Equiv.sumEmpty_symm_apply, fromBlocks_apply₁₁]

/-- **The determinant of a block-diagonal point** `g = diag(g₁, g₂)`, reindexed along
`e : n₁ ⊕ n₂ ≃ n`, is `det g₁ · det g₂`. -/
theorem det_eq_mul_of_blocks {e : n₁ ⊕ n₂ ≃ n} {g : adelicUnitaryGroup E s}
    {g₁ : adelicUnitaryGroup E s₁} {g₂ : adelicUnitaryGroup E s₂}
    (hg : (g : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]) =
      reindexEquiv E e (Sum.elim s₁ s₂) (sumHom E s₁ s₂ (g₁, g₂))) :
    det E s g = det E s₁ g₁ * det E s₂ g₂ := by
  refine Subtype.ext ?_
  rw [Subgroup.coe_mul, coe_det, coe_det, coe_det, hg, coe_reindexEquiv, coe_sumHom]
  simp only [Equiv.det_reindexGL, GeneralLinearGroup.det_fromBlocksGL]
  rw [map_mul, map_mul, mul_mul_mul_comm]

/-- **Maps into a block-diagonal target**: if `h` is `diag(h₁, h₂)` reindexed along
`e : n₁ ⊕ n₂ ≃ n'`, then `x ↦ h x g⁻¹` is `diag(x ↦ h₁ x g⁻¹, x ↦ h₂ x g⁻¹)` reindexed along
`(n₁ × n) ⊕ (n₂ × n) ≃ n' × n`. -/
theorem coe_onHom_of_target_blocks {e : n₁ ⊕ n₂ ≃ n'} (g : adelicUnitaryGroup E s)
    {h : adelicUnitaryGroup E s'} {h₁ : adelicUnitaryGroup E s₁} {h₂ : adelicUnitaryGroup E s₂}
    (hh : (h : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]) =
      reindexEquiv E e (Sum.elim s₁ s₂) (sumHom E s₁ s₂ (h₁, h₂))) :
    (onHom E s s' (g, h) : GL (n' × n) (InfiniteAdeleRing E) × GL (n' × n) 𝔸ᶠ[E]) =
      reindexEquiv E ((Equiv.sumProdDistrib n₁ n₂ n).symm.trans (e.prodCongr (.refl n)))
        (Sum.elim (pairSigns s₁ s) (pairSigns s₂ s))
        (sumHom E _ _ (onHom E s s₁ (g, h₁), onHom E s s₂ (g, h₂))) := by
  simp only [coe_onHom, hh, coe_reindexEquiv, coe_sumHom,
    GeneralLinearGroup.kroneckerHom_reindexGL_fromBlocksGL_left]

/-- **Maps out of a block-diagonal source**: if `g` is `diag(g₁, g₂)` reindexed along
`e : n₁ ⊕ n₂ ≃ n`, then `x ↦ h x g⁻¹` is `diag(x ↦ h x g₁⁻¹, x ↦ h x g₂⁻¹)` reindexed along
`(n' × n₁) ⊕ (n' × n₂) ≃ n' × n`. -/
theorem coe_onHom_of_source_blocks {e : n₁ ⊕ n₂ ≃ n} {g : adelicUnitaryGroup E s}
    {g₁ : adelicUnitaryGroup E s₁} {g₂ : adelicUnitaryGroup E s₂} (h : adelicUnitaryGroup E s')
    (hg : (g : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]) =
      reindexEquiv E e (Sum.elim s₁ s₂) (sumHom E s₁ s₂ (g₁, g₂))) :
    (onHom E s s' (g, h) : GL (n' × n) (InfiniteAdeleRing E) × GL (n' × n) 𝔸ᶠ[E]) =
      reindexEquiv E ((Equiv.prodSumDistrib n' n₁ n₂).symm.trans ((Equiv.refl n').prodCongr e))
        (Sum.elim (pairSigns s' s₁) (pairSigns s' s₂))
        (sumHom E _ _ (onHom E s₁ s' (g₁, h), onHom E s₂ s' (g₂, h))) := by
  simp only [coe_onHom, hg, coe_reindexEquiv, coe_sumHom,
    GeneralLinearGroup.inverseTranspose_reindexGL, GeneralLinearGroup.inverseTranspose_fromBlocksGL,
    GeneralLinearGroup.kroneckerHom_reindexGL_fromBlocksGL_right]

end TauCeti.adelicUnitaryGroup

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n n' n₁ n₂ : Type*} [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype n₁] [DecidableEq n₁] [Fintype n₂]
  [DecidableEq n₂] {s : n → ℤˣ} {s' : n' → ℤˣ} {s₁ : n₁ → ℤˣ} {s₂ : n₂ → ℤˣ}

/-- **The frame of the maps into a split target**: if the frame of `T` is that of `T₁ ⊕ T₂`
reindexed along `e : n₁ ⊕ n₂ ≃ n'`, the frame of `Hom(S, T)` is that of
`Hom(S, T₁) ⊕ Hom(S, T₂)` reindexed along `(n₁ × n) ⊕ (n₂ × n) ≃ n' × n`. -/
theorem frame_hom_of_target_blocks (S : FramedHermitianSpace E s) {T : FramedHermitianSpace E s'}
    {T₁ : FramedHermitianSpace E s₁} {T₂ : FramedHermitianSpace E s₂} {e : n₁ ⊕ n₂ ≃ n'}
    (hT : T.frame = ((T₁.sum T₂).reindex e).frame) :
    (S.hom T).frame = (((S.hom T₁).sum (S.hom T₂)).reindex
      ((Equiv.sumProdDistrib n₁ n₂ n).symm.trans (e.prodCongr (.refl n)))).frame := by
  simp only [frame_hom, hT, frame_reindex, frame_sum,
    GeneralLinearGroup.kroneckerHom_reindexGL_fromBlocksGL_left]

/-- **The frame of the maps out of a split source**: if the frame of `S` is that of `S₁ ⊕ S₂`
reindexed along `e : n₁ ⊕ n₂ ≃ n`, the frame of `Hom(S, T)` is that of
`Hom(S₁, T) ⊕ Hom(S₂, T)` reindexed along `(n' × n₁) ⊕ (n' × n₂) ≃ n' × n`. -/
theorem frame_hom_of_source_blocks {S : FramedHermitianSpace E s} {S₁ : FramedHermitianSpace E s₁}
    {S₂ : FramedHermitianSpace E s₂} (T : FramedHermitianSpace E s') {e : n₁ ⊕ n₂ ≃ n}
    (hS : S.frame = ((S₁.sum S₂).reindex e).frame) :
    (S.hom T).frame = (((S₁.hom T).sum (S₂.hom T)).reindex
      ((Equiv.prodSumDistrib n' n₁ n₂).symm.trans ((Equiv.refl n').prodCongr e))).frame := by
  simp only [frame_hom, hS, frame_reindex, frame_sum,
    GeneralLinearGroup.inverseTranspose_reindexGL, GeneralLinearGroup.inverseTranspose_fromBlocksGL,
    GeneralLinearGroup.kroneckerHom_reindexGL_fromBlocksGL_right]

end TauCeti.FramedHermitianSpace
