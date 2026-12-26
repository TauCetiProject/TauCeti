/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.CompactAction
public import TauCeti.Analysis.HeisenbergModel.Fock.DualPair.Basic
public import TauCeti.Analysis.HeisenbergModel.Fock.Moment
public import TauCeti.Analysis.HeisenbergModel.Fock.Tensor
public import TauCeti.LinearAlgebra.Matrix.MvPolynomial.FamilySubst
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.Analysis.Calculus.ContDiffZPow
-- Non-public: the operator norm of a block diagonal matrix and of a submatrix, in the norm bound
-- only.
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# The unitary pair action over a finite family of places

For a finite type `T` of places, a pair `(h, g)` of families `h_τ ∈ U(ε)`, `g_τ ∈ U(ε')` acts on
the Fock space of the signs `(τ, r, c) ↦ ε r * ε' c` by the determinant character
`∏_τ det(h_τ)^{γ_τ} det(g_τ)^{γ'_τ}` times the Weil operator of the block diagonal element
`(x_τ ↦ h_τ x_τ g_τ⁻¹)_τ`. On external products it is the external product of the actions
`TauCeti.Fock.pairWeil` at the single places. If no `h_τ` and no `g_τ` mixes its signs, the action
sends polynomial vectors to multiples of polynomial vectors.

## Main definitions

* `TauCeti.Fock.piPairCharacter`: the determinant character `∏_τ det(h_τ)^{γ_τ} det(g_τ)^{γ'_τ}`.
* `TauCeti.Fock.piPairHom`: the block diagonal element `(x_τ ↦ h_τ x_τ g_τ⁻¹)_τ`.
* `TauCeti.Fock.piPairWeil`: the determinant-twisted Weil action of the pair of families.

## Main results

* `TauCeti.Fock.continuous_piPairWeil`: the action is jointly continuous.
* `TauCeti.Fock.innerSL_piPairWeil`: it preserves the bounded positive definite form.
* `TauCeti.Fock.contDiff_piPairCharacter`, `TauCeti.Fock.contDiff_piPairHom_apply`: the determinant
  character and the entries of the block diagonal element are smooth along smooth families.
* `TauCeti.Fock.HasFiniteMoments.piPairWeil`: it preserves finite moments.
* `TauCeti.Fock.piPairWeil_piTensor`: it acts on external products factor by factor.
* `TauCeti.Fock.norm_piPairHom_le`: the block diagonal element `(x_τ ↦ h_τ x_τ g_τ⁻¹)_τ` has
  operator norm at most `max_τ ‖h_τ‖ · max_τ ‖g_τ‖`.
* `TauCeti.Fock.norm_piPairHom_pow_le`: for `k ≤ l`, its `k`-th power is at most
  `(max_τ ‖h_τ‖ · max_τ ‖g_τ‖)^l`.
* `TauCeti.Fock.piPairWeil_polyVector_of_signBlocks`: if no `h_τ` and no `g_τ` mixes its signs,
  the action sends the polynomial vector `v_P` to `c • v_{P′}`, for an explicit scalar `c` and an
  explicit linear substitution `P′` of `P` that keeps the places apart.
* `TauCeti.Fock.det_negBlock_piPairHom_one_left`: the determinant of the negative block of
  `(x_τ ↦ x_τ g_τ⁻¹)_τ`.
* `TauCeti.Fock.polynomialAction_complexLinearPart_piPairHom_one_left`: on polynomials in the
  variables of sign `1`, the substitution by the complex-linear part of `(x_τ ↦ x_τ g_τ⁻¹)_τ` is
  `X_τ ↦ X_τ * B τ`, with `B τ` the part of `(g_τ⁻¹)ᵀ` between columns of equal sign.

## Attribution

Adapted from `New.pairHomInf`, `New.realPairWeil` and `New.continuous_realPairWeil` in
`grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC),
commit 72fead102f663d5c7a407964a13dc0cf9d977207, file `grh/src/Lib/Weil/DualPair/WeilAction.lean`:
https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Weil/DualPair/WeilAction.lean
The source fixes `T` to the infinite places of a number field; here `T` is any finite type. The
sign and order conventions differ: the source acts by `(x, y) ↦ det y^γ det x^(-γ')` times
`z ↦ y z x⁻¹`, which is `piPairWeil` at `(y, x)` with weights `(γ, -γ')`.

`TauCeti.Fock.piPairWeil_polyVector_of_signBlocks` is adapted from `New.realPairWeil_polyVector`
in `src/Lib/Weil/DualPair/WeilAction.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from `grh-lean` above), stated here for any finite type `T` of places.
`TauCeti.Fock.HasFiniteMoments.piPairWeil` is adapted from
`New.Exchange.isSchwartzVector_realPairWeil` in
`src/New/Determinant/Exchange/TheoremForPartners.lean` of the same repository and commit, in the
same generality.
`TauCeti.Fock.contDiff_piPairHom_apply` is adapted from `New.Exchange.contDiff_pairHomInf_one_left`
in `src/New/Determinant/Exchange/RealVectors.lean` of the same repository and commit, which treats
the pairs `(1, g)`.
`TauCeti.Fock.norm_piPairHom_le` is adapted from `New.Rows.norm_pairHomInf_le_mul` in
`src/New/OneLift/ComparisonOperator/ThetaKernelEstimates.lean` of the same repository and commit,
for any finite type `T` of places.
`TauCeti.Fock.det_negBlock_piPairHom_one_left` is adapted from
`New.Rows.principalMinor_pairHomInf_neg`, and
`TauCeti.Fock.polynomialAction_complexLinearPart_piPairHom_one_left` from the substitution step
of `New.Rows.polyMatrixCoeff_eq_of_linSubst_eq_smul` in
`src/Lib/SiegelWeil/Reproduction.lean` of the same repository and commit.
-/

public noncomputable section

open Matrix
open scoped ContDiff

namespace TauCeti.Fock

variable {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
  (ε : R → ℤˣ) (ε' : C → ℤˣ) (T : Type*) [Fintype T] (γ γ' : T → ℤ)

/-- The determinant character `∏_τ det(h_τ)^{γ_τ} det(g_τ)^{γ'_τ}` of a pair of families. -/
def piPairCharacter : (T → unitaryGroup ε) × (T → unitaryGroup ε') →* ℂˣ :=
  ∏ τ, (pairCharacter ε ε' (γ τ) (γ' τ)).comp
    ((Pi.evalMonoidHom _ τ).prodMap (Pi.evalMonoidHom _ τ))

/-- The determinant character of a pair of families is the product of the characters at the
places. -/
theorem piPairCharacter_apply (p : (T → unitaryGroup ε) × (T → unitaryGroup ε')) :
    piPairCharacter ε ε' T γ γ' p = ∏ τ, pairCharacter ε ε' (γ τ) (γ' τ) (p.1 τ, p.2 τ) := by
  simp [piPairCharacter, Prod.map]

/-- The determinant character of a pair of families is continuous. -/
theorem continuous_piPairCharacter :
    Continuous fun p ↦ (piPairCharacter ε ε' T γ γ' p : ℂ) := by
  simp only [piPairCharacter_apply, Units.coe_prod]
  exact continuous_finsetProd _ fun τ _ ↦ (continuous_pairCharacter ε ε' (γ τ) (γ' τ)).comp
    (by fun_prop)

variable [DecidableEq T]

/-- The block diagonal element `(x_τ ↦ h_τ x_τ g_τ⁻¹)_τ` of a pair of families of unitary
matrices. -/
def piPairHom :
    (T → unitaryGroup ε) × (T → unitaryGroup ε') →* unitaryGroup (blockSign T (pairSigns ε ε')) :=
  (blockDiagonalHom T).comp <| MonoidHom.pi fun τ ↦
    (pairHom ε ε').comp ((Pi.evalMonoidHom _ τ).prodMap (Pi.evalMonoidHom _ τ))

/-- The block diagonal element has the actions `x ↦ h_τ x g_τ⁻¹` as its blocks. -/
theorem piPairHom_apply (p : (T → unitaryGroup ε) × (T → unitaryGroup ε')) :
    piPairHom ε ε' T p = blockDiagonalHom T fun τ ↦ pairHom ε ε' (p.1 τ, p.2 τ) := (rfl)

/-- The block diagonal element of a pair of families depends continuously on the pair. -/
@[fun_prop]
theorem continuous_piPairHom : Continuous (piPairHom ε ε' T) :=
  (continuous_blockDiagonalHom T).comp <| continuous_pi fun τ ↦
    (continuous_pairHom ε ε').comp (((continuous_apply τ).comp continuous_fst).prodMk
      ((continuous_apply τ).comp continuous_snd))

/-! ### Smoothness of the pair action -/

section Smooth

variable {ε ε' T} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {N : ℕ∞ω}
  {u : X → T → unitaryGroup ε} {v : X → T → unitaryGroup ε'}

omit [DecidableEq T] in
/-- The determinant character is smooth along smooth families of pairs of unitary matrices. -/
theorem contDiff_piPairCharacter (γ γ' : T → ℤ)
    (hu : ∀ w i j, ContDiff ℝ N fun x ↦ ((u x w : GL R ℂ) : Matrix R R ℂ) i j)
    (hv : ∀ w i j, ContDiff ℝ N fun x ↦ ((v x w : GL C ℂ) : Matrix C C ℂ) i j) :
    ContDiff ℝ N fun x ↦ (piPairCharacter ε ε' T γ γ' (u x, v x) : ℂ) := by
  simp only [piPairCharacter_apply, pairCharacter_apply, Units.coe_prod, Units.val_mul,
    Units.val_zpow_eq_zpow_val, GeneralLinearGroup.val_det_apply]
  exact contDiff_prod fun w _ ↦ .mul
    ((ContDiff.matrix_det (hu w)).zpow (.inl fun _ ↦ GeneralLinearGroup.det_ne_zero _))
    ((ContDiff.matrix_det (hv w)).zpow (.inl fun _ ↦ GeneralLinearGroup.det_ne_zero _))

/-- The entries of the block diagonal elements of smooth families of pairs of unitary matrices are
smooth. -/
theorem contDiff_piPairHom_apply
    (hu : ∀ w i j, ContDiff ℝ N fun x ↦ ((u x w : GL R ℂ) : Matrix R R ℂ) i j)
    (hv : ∀ w i j, ContDiff ℝ N fun x ↦ ((v x w : GL C ℂ) : Matrix C C ℂ) i j)
    (i j : T × R × C) :
    ContDiff ℝ N fun x ↦ ((piPairHom ε ε' T (u x, v x) : GL (T × R × C) ℂ) :
      Matrix (T × R × C) (T × R × C) ℂ) i j := by
  simp only [piPairHom_apply, val_blockDiagonalHom, reindex_apply, submatrix_apply,
    blockDiagonal_apply, Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap,
    pairHom_apply, coe_units_inv]
  split_ifs
  · exact (hu _ _ _).mul <| contDiffOn_univ.1 <| ContDiffOn.matrix_inv_apply
      (fun i j ↦ (hv _ i j).contDiffOn) (fun _ _ ↦ GeneralLinearGroup.det_ne_zero _) _ _
  · exact contDiff_const

end Smooth

/-- The determinant-twisted Weil action of a pair of families of unitary matrices on the Fock
space of the signs `(τ, r, c) ↦ ε r * ε' c`. -/
def piPairWeil : (T → unitaryGroup ε) × (T → unitaryGroup ε') →*
    FockSpace (blockSign T (pairSigns ε ε')) →L[ℂ] FockSpace (blockSign T (pairSigns ε ε')) where
  toFun p := (piPairCharacter ε ε' T γ γ' p : ℂ) • weilRep _ (piPairHom ε ε' T p)
  map_one' := by simp
  map_mul' p q := by
    simp only [map_mul, Units.val_mul, smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [mul_comm (piPairCharacter ε ε' T γ γ' q : ℂ)]

/-- Unfold the action of a pair of families into its character and its Weil operator. -/
theorem piPairWeil_def (p : (T → unitaryGroup ε) × (T → unitaryGroup ε')) :
    piPairWeil ε ε' T γ γ' p =
      (piPairCharacter ε ε' T γ γ' p : ℂ) • weilRep _ (piPairHom ε ε' T p) := (rfl)

/-- The action of a pair of families is jointly continuous. -/
@[fun_prop]
theorem continuous_piPairWeil :
    Continuous fun q : ((T → unitaryGroup ε) × (T → unitaryGroup ε')) ×
        FockSpace (blockSign T (pairSigns ε ε')) ↦ piPairWeil ε ε' T γ γ' q.1 q.2 :=
  ((continuous_piPairCharacter ε ε' T γ γ').comp continuous_fst).smul
    ((continuous_weilRep (ε := blockSign T (pairSigns ε ε'))).comp
      (((continuous_piPairHom ε ε' T).comp continuous_fst).prodMk continuous_snd))

open scoped ComplexConjugate in
/-- The action of a pair of families preserves the bounded positive definite form of the Fock
model. -/
@[simp]
theorem innerSL_piPairWeil (p : (T → unitaryGroup ε) × (T → unitaryGroup ε'))
    (v w : FockSpace (blockSign T (pairSigns ε ε'))) :
    ReproducingModel.innerSL (piPairWeil ε ε' T γ γ' p v) (piPairWeil ε ε' T γ γ' p w) =
      ReproducingModel.innerSL v w := by
  have hn : ‖(piPairCharacter ε ε' T γ γ' p : ℂ)‖ = 1 := by
    rw [piPairCharacter_apply, Units.coe_prod, norm_prod]
    exact Finset.prod_eq_one fun τ _ ↦ norm_pairCharacter ε ε' _ _ _
  have hχ :
      (piPairCharacter ε ε' T γ γ' p : ℂ) * conj (piPairCharacter ε ε' T γ γ' p : ℂ) = 1 := by
    rw [Complex.mul_conj', hn, Complex.ofReal_one, one_pow]
  simp only [piPairWeil_def, map_smulₛₗ, FunLike.coe_smul, Pi.smul_apply, RingHom.id_apply,
    smul_eq_mul]
  rw [← mul_assoc, hχ, one_mul]
  exact ReproducingModel.innerSL_weilRep (multiplier _) (piPairHom ε ε' T p) v w cocycle_multiplier

/-- The action of a pair of families preserves finite moments. -/
theorem HasFiniteMoments.piPairWeil {v : FockSpace (blockSign T (pairSigns ε ε'))}
    (hv : HasFiniteMoments v) (p : (T → unitaryGroup ε) × (T → unitaryGroup ε')) :
    HasFiniteMoments (piPairWeil ε ε' T γ γ' p v) := by
  rw [piPairWeil_def, _root_.smul_apply]
  exact (hv.weilRep _).smul _

/-- The action of a pair of families on an external product is the external product of the
actions `TauCeti.Fock.pairWeil` at the single places. -/
theorem piPairWeil_piTensor (p : (T → unitaryGroup ε) × (T → unitaryGroup ε'))
    (v : T → FockSpace (pairSigns ε ε')) :
    piPairWeil ε ε' T γ γ' p (piTensor _ T v) =
      piTensor _ T fun τ ↦ pairWeil ε ε' (γ τ) (γ' τ) (p.1 τ, p.2 τ) (v τ) := by
  simp only [piPairWeil_def, piPairHom_apply, FunLike.coe_smul, Pi.smul_apply,
    weilRep_piTensor, pairWeil_apply, ContinuousMultilinearMap.map_smul_univ,
    piPairCharacter_apply, Units.coe_prod]

/-! ### Polynomial vectors under families that do not mix the signs -/

section PolyVector

open MvPolynomial
open scoped MatrixGroups

variable {ε ε'}

variable {T} in
omit [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C] [Fintype T] [DecidableEq T] in
/-- The sign of the coordinate `(τ, i, c)` is `1` if and only if `i` and `c` have the same sign. -/
theorem blockSign_pairSigns_eq_one_iff {ε : R → ℤˣ} {ε' : C → ℤˣ} {τ : T} {i : R} {c : C} :
    blockSign T (pairSigns ε ε') (τ, i, c) = 1 ↔ ε i = ε' c := by
  rw [show blockSign T (pairSigns ε ε') (τ, i, c) = ε i * ε' c by simp [blockSign, pairSigns_apply],
    mul_eq_one_iff_eq_inv, Int.units_inv_eq_self]

/-- If no `p.1 τ ∈ U(ε)` and no `p.2 τ ∈ U(ε')` mixes its signs, the block diagonal element
`(x_τ ↦ p.1 τ x_τ (p.2 τ)⁻¹)_τ` does not mix the signs `(τ, r, c) ↦ ε r * ε' c`. -/
theorem piPairHom_apply_eq_zero_of_signBlocks (p : (T → unitaryGroup ε) × (T → unitaryGroup ε'))
    (hg : ∀ τ i j, ε i ≠ ε j → ((p.1 τ : GL R ℂ) : Matrix R R ℂ) i j = 0)
    (hh : ∀ τ i j, ε' i ≠ ε' j → ((p.2 τ : GL C ℂ) : Matrix C C ℂ) i j = 0) (a i : T × R × C)
    (hai : blockSign T (pairSigns ε ε') a ≠ blockSign T (pairSigns ε ε') i) :
    ((piPairHom ε ε' T p : GL (T × R × C) ℂ) : Matrix (T × R × C) (T × R × C) ℂ) a i = 0 := by
  rw [piPairHom_apply, val_blockDiagonalHom, reindex_apply, submatrix_apply]
  by_cases h_eq : a.1 = i.1
  · simpa [blockDiagonal_apply, h_eq] using
      pairHom_apply_eq_zero_of_signBlocks _ _ (hg i.1) (hh i.1) _ _ hai
  · simp [blockDiagonal_apply, h_eq]

/-- If no `p.1 τ ∈ U(ε)` and no `p.2 τ ∈ U(ε')` mixes its signs, the matrix of the linear
substitution by which `(x_τ ↦ p.1 τ x_τ (p.2 τ)⁻¹)_τ` acts on polynomial vectors is zero between
different places, and at the place `τ` it is the matrix of
`TauCeti.Fock.complexLinearPart_pairHom_inv_of_signBlocks` for `(p.1 τ, p.2 τ)`. -/
theorem complexLinearPart_piPairHom_inv_of_signBlocks
    (p : (T → unitaryGroup ε) × (T → unitaryGroup ε'))
    (hg : ∀ τ i j, ε i ≠ ε j → ((p.1 τ : GL R ℂ) : Matrix R R ℂ) i j = 0)
    (hh : ∀ τ i j, ε' i ≠ ε' j → ((p.2 τ : GL C ℂ) : Matrix C C ℂ) i j = 0) :
    complexLinearPart (blockSign T (pairSigns ε ε'))
        (((((piPairHom ε ε' T p)⁻¹ : unitaryGroup _) : GL (T × R × C) ℂ) :
          Matrix (T × R × C) (T × R × C) ℂ).map (starRingEnd ℂ)) =
      Matrix.of fun a i : T × R × C ↦ if a.1 = i.1 then
          if ε a.2.1 = ε' a.2.2 then ((p.1 a.1 : GL R ℂ) : Matrix R R ℂ) i.2.1 a.2.1 *
            (((p.2 a.1 : GL C ℂ)⁻¹ : GL C ℂ) : Matrix C C ℂ) a.2.2 i.2.2
          else (((p.1 a.1 : GL R ℂ)⁻¹ : GL R ℂ) : Matrix R R ℂ) a.2.1 i.2.1 *
            ((p.2 a.1 : GL C ℂ) : Matrix C C ℂ) i.2.2 a.2.2
        else 0 := by
  ext ⟨τ, a⟩ ⟨τ', i⟩
  rw [← map_inv, piPairHom_apply, val_blockDiagonalHom]
  by_cases h_eq : τ = τ'
  · subst h_eq
    -- Reduce to the single place `τ`.
    have h_place := congrFun (congrFun (complexLinearPart_pairHom_inv_of_signBlocks (p.1 τ)
      (p.2 τ) (hg τ) (hh τ)) a) i
    rw [← map_inv, Prod.inv_mk, of_apply] at h_place
    simp only [of_apply, ↓reduceIte]
    rw [← h_place]
    simp [complexLinearPart_apply, blockSign, blockDiagonal_apply_eq]
  · simp [complexLinearPart_apply, blockDiagonal_apply, h_eq]

/-- **The action of block diagonal families on polynomial vectors.** If no `p.1 τ ∈ U(ε)` and no
`p.2 τ ∈ U(ε')` mixes its signs, the action of the pair of families `p` over the finite type `T`
sends the Fock vector `v_P` of a polynomial `P` to `c • v_{P′}`: `c` is the product over `τ` of
the scalars of `TauCeti.Fock.pairWeil_polyVector_of_signBlocks`, and `P′` substitutes the
variables at each `τ` as there, by combinations of the variables at the same `τ`. -/
theorem piPairWeil_polyVector_of_signBlocks (p : (T → unitaryGroup ε) × (T → unitaryGroup ε'))
    (hg : ∀ τ i j, ε i ≠ ε j → ((p.1 τ : GL R ℂ) : Matrix R R ℂ) i j = 0)
    (hh : ∀ τ i j, ε' i ≠ ε' j → ((p.2 τ : GL C ℂ) : Matrix C C ℂ) i j = 0)
    (P : MvPolynomial (T × R × C) ℂ) :
    piPairWeil ε ε' T γ γ' p (polyVector (blockSign T (pairSigns ε ε')) P) =
      (∏ τ, ∏ σ : ℤˣ, (((p.1 τ : GL R ℂ) : Matrix R R ℂ).toSquareBlock ε σ).det ^
          (γ τ - Fintype.card {c // ε' c = -σ}) *
        (((p.2 τ : GL C ℂ) : Matrix C C ℂ).toSquareBlock ε' σ).det ^
          (γ' τ + Fintype.card {r // ε r = -σ})) •
      polyVector (blockSign T (pairSigns ε ε')) (linearSubst (Matrix.of fun a i : T × R × C ↦
        if a.1 = i.1 then
          if ε a.2.1 = ε' a.2.2 then ((p.1 a.1 : GL R ℂ) : Matrix R R ℂ) i.2.1 a.2.1 *
            (((p.2 a.1 : GL C ℂ)⁻¹ : GL C ℂ) : Matrix C C ℂ) a.2.2 i.2.2
          else (((p.1 a.1 : GL R ℂ)⁻¹ : GL R ℂ) : Matrix R R ℂ) a.2.1 i.2.1 *
            ((p.2 a.1 : GL C ℂ) : Matrix C C ℂ) i.2.2 a.2.2
        else 0) P) := by
  rw [piPairWeil_def, FunLike.coe_smul, Pi.smul_apply, weilRep_polyVector_of_signBlocks _ ?_,
    complexLinearPart_piPairHom_inv_of_signBlocks T p hg hh, map_smul, smul_smul, piPairHom_apply,
    multiplier_blockDiagonalHom, piPairCharacter_apply, Units.coe_prod, ← Finset.prod_mul_distrib]
  · simp only [pairCharacter_mul_multiplier_pairHom_of_signBlocks _ _ _ _ (hg _) (hh _)]
  · exact piPairHom_apply_eq_zero_of_signBlocks T p hg hh

open scoped ComplexConjugate in
/-- The negative block of the element `(x_τ ↦ x_τ g_τ⁻¹)_τ` has determinant
`∏_τ ∏_σ conj (det (g_τ|_σ)) ^ #{r : ε r = -σ}`, where `g_τ|_σ` is the block of `g_τ` of sign
`σ`. -/
theorem det_negBlock_piPairHom_one_left (g : T → unitaryGroup ε') :
    (negBlock (blockSign T (pairSigns ε ε'))
      (((piPairHom ε ε' T (1, g) : unitaryGroup (blockSign T (pairSigns ε ε'))) :
        GL (T × R × C) ℂ) : Matrix (T × R × C) (T × R × C) ℂ)).det =
      ∏ τ, ∏ σ : ℤˣ, conj (((g τ : GL C ℂ) : Matrix C C ℂ).toSquareBlock ε' σ).det ^
        Fintype.card {r // ε r = -σ} := by
  -- The negative block is block diagonal over the places, each block that of `1 ⊗ₖ (g_τ⁻¹)ᵀ`.
  have h := congrArg conj (multiplier_blockDiagonalHom (T := T) fun τ ↦ pairHom ε ε' (1, g τ))
  simp only [multiplier_apply, Complex.conj_conj, map_prod] at h
  rw [piPairHom_apply]
  refine h.trans (Finset.prod_congr rfl fun τ _ ↦ ?_)
  rw [pairHom_val, OneMemClass.coe_one, Units.val_one,
    det_negBlock_kronecker_of_signBlocks_left ε ε' 1 _
      fun i j hij ↦ one_apply_ne fun h ↦ hij (congrArg ε h)]
  refine Finset.prod_congr rfl fun σ _ ↦ ?_
  have h_one : (1 : Matrix R R ℂ).toSquareBlock ε σ = 1 := by simp
  rw [h_one, det_one, one_pow, one_mul, ← InvMemClass.coe_inv, det_toSquareBlock_transpose_inv]

/-- On polynomials in the variables of sign `1`, the substitution by the complex-linear part of
the element `(x_τ ↦ x_τ g_τ⁻¹)_τ` is `X_τ ↦ X_τ * B τ`, where `B τ` keeps the entries of
`(g_τ⁻¹)ᵀ` between columns of equal sign. -/
theorem polynomialAction_complexLinearPart_piPairHom_one_left (g : T → unitaryGroup ε')
    {P : MvPolynomial (T × R × C) ℂ}
    (hP : P ∈ supported ℂ {i | blockSign T (pairSigns ε ε') i = 1}) :
    polynomialAction (complexLinearPart (blockSign T (pairSigns ε ε'))
        ((((piPairHom ε ε' T (1, g) : unitaryGroup (blockSign T (pairSigns ε ε'))) :
          GL (T × R × C) ℂ)) : Matrix (T × R × C) (T × R × C) ℂ)) P =
      familyMvPolynomialSubst 1 (fun τ ↦ Matrix.of fun c d ↦ if ε' c = ε' d then
        ((((g τ)⁻¹ : unitaryGroup ε') : GL C ℂ) : Matrix C C ℂ) d c else 0) P := by
  rw [supported_eq_adjoin_X] at hP
  refine (AlgHom.eqOn_adjoin_iff (φ := polynomialAction _)
    (ψ := familyMvPolynomialSubst _ _)).2 ?_ hP
  rintro _ ⟨⟨τ, r, c⟩, hi, rfl⟩
  rw [polynomialAction_X, familyMvPolynomialSubst_X]
  simp only [piPairHom_apply, Pi.one_apply, val_blockDiagonalHom, pairHom_val,
    OneMemClass.coe_one, Units.val_one, coe_units_inv, reindex_apply, Equiv.prodComm_symm,
    Equiv.coe_prodComm, complexLinearPart_apply, submatrix_apply, Prod.swap_prod_mk,
    blockDiagonal_apply, Prod.snd_swap, Prod.fst_swap, kroneckerMap_apply, Matrix.one_apply,
    transpose_apply, ite_mul, one_mul, zero_mul, Fintype.sum_prod_type, InvMemClass.coe_inv,
    Matrix.mul_apply, map_apply, MonoidWithZeroHom.map_ite_one_zero, mvPolynomialX_apply,
    rename_X, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, of_apply]
  -- Only the variables at the place `τ` and the row `r` occur, in the columns of the sign of `c`.
  have hi' : ε r * ε' c = 1 := by
    rw [blockSign_pairSigns_eq_one_iff.1 hi]
    exact Int.units_mul_self _
  rw [Finset.sum_eq_single τ (fun x _ hx ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero
      fun _ _ ↦ by simp [hx]) (by simp),
    Finset.sum_eq_single r (fun x _ hx ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hx]) (by simp)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : ε' k = ε' c
  · simp [blockSign, pairSigns_apply, hk, hi', mul_comm]
  · simp [blockSign, pairSigns_apply, hk]

end PolyVector

section Norm

open scoped Matrix.Norms.L2Operator

/-- The block diagonal element `(x_τ ↦ h_τ x_τ g_τ⁻¹)_τ` has operator norm at most the product of
the largest operator norms of the `h_τ` and of the `g_τ`. -/
theorem norm_piPairHom_le (p : (T → unitaryGroup ε) × (T → unitaryGroup ε')) :
    ‖((piPairHom ε ε' T p : GL (T × R × C) ℂ) : Matrix (T × R × C) (T × R × C) ℂ)‖ ≤
      ‖fun τ ↦ ((p.1 τ : GL R ℂ) : Matrix R R ℂ)‖ *
        ‖fun τ ↦ ((p.2 τ : GL C ℂ) : Matrix C C ℂ)‖ := by
  rw [piPairHom_apply, val_blockDiagonalHom, reindex_apply]
  refine (l2_opNorm_submatrix_le _ (Equiv.injective _) (Equiv.injective _)).trans ?_
  rw [l2_opNorm_blockDiagonal]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun τ ↦ (norm_pairHom_le ε ε' _).trans ?_
  exact mul_le_mul (norm_le_pi_norm (fun τ ↦ ((p.1 τ : GL R ℂ) : Matrix R R ℂ)) τ)
    (norm_le_pi_norm (fun τ ↦ ((p.2 τ : GL C ℂ) : Matrix C C ℂ)) τ) (norm_nonneg _)
    (norm_nonneg _)

/-- For `k ≤ l`, the power `‖σ‖^k` of the operator norm of the block diagonal element
`σ = (x_τ ↦ h_τ x_τ g_τ⁻¹)_τ` is at most `(max_τ ‖h_τ‖ · max_τ ‖g_τ‖)^l`: `σ` lies in an indefinite
unitary group, so its operator norm is at least `1`. -/
theorem norm_piPairHom_pow_le [Nonempty (T × R × C)]
    (p : (T → unitaryGroup ε) × (T → unitaryGroup ε')) {k l : ℕ} (hkl : k ≤ l) :
    ‖((piPairHom ε ε' T p : GL (T × R × C) ℂ) : Matrix (T × R × C) (T × R × C) ℂ)‖ ^ k ≤
      (‖fun τ ↦ ((p.1 τ : GL R ℂ) : Matrix R R ℂ)‖ *
        ‖fun τ ↦ ((p.2 τ : GL C ℂ) : Matrix C C ℂ)‖) ^ l :=
  (pow_le_pow_right₀ (one_le_norm_val_of_mem_unitaryGroupOf signMatrix_mem_unitary
    (piPairHom ε ε' T p).property) hkl).trans
    (pow_le_pow_left₀ (norm_nonneg _) (norm_piPairHom_le ε ε' T p) _)

end Norm

end TauCeti.Fock
