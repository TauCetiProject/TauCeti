/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Chain.Grid.Step
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Chain.Triangle.Lift
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.Flip.Line
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.OrthogonalSum.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.Reindex
import TauCeti.NumberTheory.ModularForms.ThetaLift.Grid.Rank
import TauCeti.NumberTheory.ModularForms.ThetaLift.Grid.Signature

/-!
# Diagonal line kernels and space identifications for the two grids

Throughout this file, `Y^i_j` denotes `gridSpace W 0 false i j` (the ordinary grid `z = false`),
while `Y'^i_j` denotes `gridSpace W 0 true j i` (the enlarged grid `z = true`): the indices of
the enlarged grid are transposed.

A diagonal turn at `(j, j)` of a path through the two grids `Y` and `Y'` replaces `(j, j)` by
`(j + 1, j + 1)` across the common subdiagonal space `S = Y'^(j+1)_j = Y^(j+1)_j`. At each
diagonal node `j ≤ 2 ^ D.e`, the enlarged space `Y'^j_j` is the orthogonal sum of `Y^j_j` and the
signed line `L_j` of sign `(-1) ^ j` (`gridDiagEquiv`, `frame_gridSpace_diag`); at each
subdiagonal node, `Y'^(j+1)_j` is `Y^(j+1)_j` with its basis renumbered (`subdiagEquiv`,
`frame_gridSpace_subdiag`).

The line `L_j` enters the diagonal turn through the theta kernel `columnLineKernel` of `(L_j, S)`
evaluated at `f ^ j` on the line, where `f = W.lineFlipScalar` is the flip scalar of the grid
modulus `𝔪 = ϖ ^ b · Q(ξ)` (`gridRayModulus`), and `L_(j+1)` enters through `rowLineKernel` of
`(S, L_(j+1))` at `f ^ (j + 1)`. This file establishes:

* the line-flip identity (`exists_columnLineKernel_eq`): `columnLineKernel` at a point mass `v` is
  a scalar `C` with `‖C‖ ^ 2 * #(R_𝔪 ^ rk S) = 1` times the finite Fourier transform of
  `rowLineKernel` for an additive character `ψ` of `R_𝔪`, with the polynomial map
  `Fock.pairFlipPoly` independent of the twist;
* the integral form of the line-flip identity (`exists_integral_columnLineKernel_eq`);
* the diagonal embedding `diagEmbed : G(Y^j_j) → G(Y'^j_j)` sending `h` to `h ⊕ f^j`, and the
  continuity of `diagEmbed`, `subdiagGroupEquiv` and the two line kernels;
* the two orthogonal-sum factorisations (`exists_norm_eq_one_modKernel_eq_columnLineKernel_mul` and
  `exists_norm_eq_one_modKernel_eq_rowLineKernel_mul`): the kernels of the edges
  `Y'^j_j → Y'^(j+1)_j` and `Y'^(j+1)_j → Y'^(j+1)_(j+1)` at block-diagonal points factor, up to a
  constant of modulus one, as products of `columnLineKernel` or `rowLineKernel` with the
  corresponding edge kernel in grid `Y` (in the row case, when `υ` is the restriction to the
  norm-one ideles of the splitting character `W.υ`).

## Attribution

Adapted from `New.Data.gridSpace_diag`, `New.Data.gridSpace_subdiag` in
`src/New/Determinant/AuxiliaryForms/PathData.lean`, and `New.Data.subdiagEquiv`,
`New.Data.columnLineKernel`, `New.Data.rowLineKernel`, `New.Data.gridChar_subdiag`,
`New.Data.modKernel_eq_columnLineKernel_mul`, `New.Data.rowLineKernel_mul_modKernel`,
`New.Data.exists_columnLineKernel_eq`, `New.Data.periodPairing_columnLineKernel_eq` in
`src/New/Determinant/AuxiliaryForms/DiagonalTurns.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC, descended from https://github.com/lsernau/grh-lean).
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing MeasureTheory Matrix NumberField
open NumberField.IsCMField TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NNReal NumberField.AdeleRing

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

local notation "E" => P.hostField (22 * D.e)

local notation "U" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom
  (ideleNormMap (maximalRealSubfield (P.hostField (22 * D.e))) (P.hostField (22 * D.e))))

/-! ### Diagonal and subdiagonal space identifications -/

/-- The signed line `L_j` of sign `(-1) ^ j`, attached to the frame unit `P.frameUnit`. -/
abbrev lineSpace (j : ℕ) : FramedHermitianSpace E (fun _ : Unit ↦ (-1 : ℤˣ) ^ j) :=
  FramedHermitianSpace.signed E ((P.frameUnit (22 * D.e) : _) : 𝔸ᶠ[E])
    (coe_star_mul_self_eq_neg_one (P.star_frameUnit_mul_self (22 * D.e)))
    (fun _ : Unit ↦ (-1 : ℤˣ) ^ j)

/-- The block length `5 * 3 ^ D.e'` of the theta-lift grids is positive. -/
private theorem five_mul_three_pow_pos : 0 < 5 * 3 ^ D.e' :=
  Nat.mul_pos (by decide) (Nat.pow_pos (by decide))

/-- On the diagonal, for `j ≤ 2 ^ D.e`, there is a bijection `GridIndex false j j ⊕ Unit ≃
GridIndex true j j` carrying the signs of `Y^j_j ⊕ L_j` to those of `Y'^j_j`. -/
private theorem exists_gridDiagEquiv_aux {j : ℕ} (hj : j ≤ 2 ^ D.e) :
    ∃ e : D.GridIndex false j j ⊕ Unit ≃ D.GridIndex true j j,
      D.gridSign true 0 j j ∘ e =
        Sum.elim (D.gridSign false 0 j j) (fun _ : Unit ↦ (-1 : ℤˣ) ^ j) := by
  have hm : Even (2 ^ D.e) := Nat.even_pow.mpr ⟨even_two, D.e_pos.ne'⟩
  have hr : 3 ^ D.e' + 1 - 2 ^ D.e - 1 + 2 ^ D.e + 1 = (3 ^ D.e' + 1 - 2 ^ D.e) + 2 ^ D.e := by
    have := D.chainLength_le_rank
    omega
  obtain ⟨e, he⟩ := ThetaLift.exists_gridIndex_diag_equiv
    (3 ^ D.e' + 1 - 2 ^ D.e - 1 + 2 ^ D.e) (5 * 3 ^ D.e') j (3 ^ D.e' + 1 - 2 ^ D.e) (2 ^ D.e)
    D.five_mul_three_pow_pos hm hr hj
  refine ⟨e, he.trans ?_⟩
  funext s
  cases s with
  | inl _ => rfl
  | inr _ =>
    simp only [Sum.elim_inr]
    rcases Nat.even_or_odd j with h | h
    · rw [ite_eq_right (Nat.not_odd_iff_even.mpr h), h.neg_one_pow]
    · rw [ite_eq_left h, h.neg_one_pow]

/-- The bijection `Y^j_j ⊕ Unit ≃ Y'^j_j` on the diagonal `j ≤ 2 ^ D.e`: at `j = 0` it agrees with
`lowerChainGridEquiv 0` and `lowerChainCornerEquiv`; for `j ≥ 1` it is chosen to preserve signs. -/
def gridDiagEquiv : ∀ {j : ℕ} (_ : j ≤ 2 ^ D.e),
    D.GridIndex false j j ⊕ Unit ≃ D.GridIndex true j j
  | 0, _ =>
    ((D.lowerChainGridEquiv 0).symm.sumCongr (Equiv.refl Unit)).trans D.lowerChainCornerEquiv
  | _ + 1, hj => (D.exists_gridDiagEquiv_aux hj).choose

/-- At `j = 0`, `gridDiagEquiv` is the composite of
`(lowerChainGridEquiv 0).symm.sumCongr (Equiv.refl Unit)` with `lowerChainCornerEquiv`. -/
@[simp]
theorem gridDiagEquiv_zero (h0 : 0 ≤ 2 ^ D.e) :
    D.gridDiagEquiv h0 =
      ((D.lowerChainGridEquiv 0).symm.sumCongr (Equiv.refl Unit)).trans D.lowerChainCornerEquiv :=
  (rfl)

/-- `gridDiagEquiv` carries the signs of `Y^j_j ⊕ L_j` to those of `Y'^j_j`. -/
theorem gridSign_comp_gridDiagEquiv {j : ℕ} (hj : j ≤ 2 ^ D.e) :
    D.gridSign true 0 j j ∘ D.gridDiagEquiv hj =
      Sum.elim (D.gridSign false 0 j j) (fun _ : Unit ↦ (-1 : ℤˣ) ^ j) := by
  cases j with
  | zero =>
    funext s
    cases s with
    | inl i =>
      simp only [gridDiagEquiv, Function.comp_apply, Equiv.trans_apply, Equiv.sumCongr_apply,
        Sum.map_inl, Sum.elim_inl]
      rw [← D.sumElim_comp_symm_lowerChainCornerEquiv, Function.comp_apply,
        Equiv.symm_apply_apply, Sum.elim_inl, ← D.lowerChainSign_comp_symm_lowerChainGridEquiv 0,
        Function.comp_apply]
    | inr u =>
      simp only [gridDiagEquiv, Function.comp_apply, Equiv.trans_apply, Equiv.sumCongr_apply,
        Sum.map_inr, Equiv.refl_apply, Sum.elim_inr, pow_zero]
      rw [← D.sumElim_comp_symm_lowerChainCornerEquiv, Function.comp_apply,
        Equiv.symm_apply_apply, Sum.elim_inr, Pi.one_apply]
  | succ j => exact (D.exists_gridDiagEquiv_aux hj).choose_spec

/-- The frame of `Y'^j_j` is that of `Y^j_j ⊕ L_j` reindexed along `gridDiagEquiv`. -/
theorem frame_gridSpace_diag (W : WeilData (P.hostCMType (22 * D.e))) {j : ℕ} (hj : j ≤ 2 ^ D.e) :
    (D.gridSpace W 0 true j j).frame =
      (((D.gridSpace W 0 false j j).sum (D.lineSpace j)).reindex (D.gridDiagEquiv hj)).frame := by
  cases j with
  | zero =>
    have hline : (D.lineSpace 0).frame = (FramedHermitianSpace.standard E Unit).frame := by
      ext i j
      · simp [lineSpace, FramedHermitianSpace.frame_standard]
      · simp [lineSpace, FramedHermitianSpace.frame_standard]
    simp only [D.gridSpace_zero_true_zero_zero W, D.gridSpace_zero_false_zero W,
      FramedHermitianSpace.frame_castSigns, FramedHermitianSpace.frame_reindex,
      FramedHermitianSpace.frame_sum, hline, gridDiagEquiv]
    apply Prod.ext <;> apply Units.ext <;> ext i j <;>
      simp only [Equiv.coe_reindexGL, Matrix.submatrix_apply, coe_fromBlocksGL,
        Equiv.symm_trans_apply, Equiv.sumCongr_symm, Equiv.symm_symm, Equiv.refl_symm,
        Equiv.sumCongr_apply, Equiv.coe_refl] <;>
      cases D.lowerChainCornerEquiv.symm i <;> cases D.lowerChainCornerEquiv.symm j <;> simp
  | succ j =>
    rw [D.gridSpace_eq_signed W (Or.inl (Nat.succ_ne_zero j)),
      D.gridSpace_eq_signed W (Or.inl (Nat.succ_ne_zero j))]
    have hsign : Sum.elim (D.gridSign false 0 (j + 1) (j + 1)) (fun _ : Unit ↦ (-1 : ℤˣ) ^ (j + 1))
        ∘ (D.gridDiagEquiv hj).symm = D.gridSign true 0 (j + 1) (j + 1) :=
      ((D.gridDiagEquiv hj).comp_symm_eq _ _).2 (D.gridSign_comp_gridDiagEquiv hj).symm
    rw [FramedHermitianSpace.frame_signed_reindex _ _ (D.gridDiagEquiv hj) hsign,
      FramedHermitianSpace.frame_reindex, FramedHermitianSpace.frame_reindex,
      FramedHermitianSpace.frame_signed_sumElim]

/-- On the subdiagonal, `Y'^(j+1)_j` and `Y^(j+1)_j` have equal rank and the same number of signs
`-1`, so a bijection of their index types preserves signs. -/
private theorem exists_subdiagEquiv_aux (j : ℕ) :
    ∃ e : D.GridIndex true j (j + 1) ≃ D.GridIndex false (j + 1) j,
      D.gridSign false 0 (j + 1) j ∘ e = D.gridSign true 0 j (j + 1) :=
  ThetaLift.exists_gridIndex_subdiag_equiv _ _ j _ D.five_mul_three_pow_pos

/-- The renumbering `Y'^(j+1)_j ≃ Y^(j+1)_j` of the subdiagonal basis indices. -/
def subdiagEquiv (j : ℕ) : D.GridIndex true j (j + 1) ≃ D.GridIndex false (j + 1) j :=
  (D.exists_subdiagEquiv_aux j).choose

/-- `subdiagEquiv` carries the signs of `Y'^(j+1)_j` to those of `Y^(j+1)_j`. -/
theorem gridSign_comp_subdiagEquiv (j : ℕ) :
    D.gridSign false 0 (j + 1) j ∘ D.subdiagEquiv j = D.gridSign true 0 j (j + 1) :=
  (D.exists_subdiagEquiv_aux j).choose_spec

/-- The frame of `Y'^(j+1)_j` is that of `Y^(j+1)_j` reindexed along `(subdiagEquiv j).symm`. -/
theorem frame_gridSpace_subdiag (W : WeilData (P.hostCMType (22 * D.e))) (j : ℕ) :
    (D.gridSpace W 0 true j (j + 1)).frame =
      ((D.gridSpace W 0 false (j + 1) j).reindex (D.subdiagEquiv j).symm).frame := by
  rw [D.gridSpace_eq_signed W (Or.inr ⟨Nat.succ_ne_zero j, Or.inr rfl⟩),
    D.gridSpace_eq_signed W (Or.inl (Nat.succ_ne_zero j))]
  exact FramedHermitianSpace.frame_signed_reindex _ _ (D.subdiagEquiv j).symm
    (by simpa [Equiv.symm_symm] using D.gridSign_comp_subdiagEquiv j)

/-- The isomorphism `G(Y'^(j+1)_j) ≃* G(Y^(j+1)_j)` reindexing adelic matrices along
`subdiagEquiv j`. -/
def subdiagGroupEquiv (j : ℕ) :
    adelicUnitaryGroup E (D.gridSign true 0 j (j + 1)) ≃*
      adelicUnitaryGroup E (D.gridSign false 0 (j + 1) j) :=
  adelicUnitaryGroup.reindexEquivOfEq E (D.subdiagEquiv j) <|
    ((D.subdiagEquiv j).comp_symm_eq _ _).2 (D.gridSign_comp_subdiagEquiv j).symm

/-- `subdiagGroupEquiv j` reindexes both components of an adelic matrix along `subdiagEquiv j`. -/
@[simp]
theorem coe_subdiagGroupEquiv (j : ℕ)
    (g : adelicUnitaryGroup E (D.gridSign true 0 j (j + 1))) :
    (D.subdiagGroupEquiv j g : GL (D.GridIndex false (j + 1) j) (InfiniteAdeleRing E) ×
        GL (D.GridIndex false (j + 1) j) 𝔸ᶠ[E]) =
      ((D.subdiagEquiv j).reindexGL _
          (g : GL (D.GridIndex true j (j + 1)) (InfiniteAdeleRing E) ×
            GL (D.GridIndex true j (j + 1)) 𝔸ᶠ[E]).1,
        (D.subdiagEquiv j).reindexGL _
          (g : GL (D.GridIndex true j (j + 1)) (InfiniteAdeleRing E) ×
            GL (D.GridIndex true j (j + 1)) 𝔸ᶠ[E]).2) :=
  adelicUnitaryGroup.coe_reindexEquivOfEq ..

/-- The inverse of `subdiagGroupEquiv j` reindexes both components along `(subdiagEquiv j).symm`. -/
@[simp]
theorem coe_subdiagGroupEquiv_symm (j : ℕ)
    (g : adelicUnitaryGroup E (D.gridSign false 0 (j + 1) j)) :
    ((D.subdiagGroupEquiv j).symm g : GL (D.GridIndex true j (j + 1)) (InfiniteAdeleRing E) ×
        GL (D.GridIndex true j (j + 1)) 𝔸ᶠ[E]) =
      ((D.subdiagEquiv j).symm.reindexGL _
          (g : GL (D.GridIndex false (j + 1) j) (InfiniteAdeleRing E) ×
            GL (D.GridIndex false (j + 1) j) 𝔸ᶠ[E]).1,
        (D.subdiagEquiv j).symm.reindexGL _
          (g : GL (D.GridIndex false (j + 1) j) (InfiniteAdeleRing E) ×
            GL (D.GridIndex false (j + 1) j) 𝔸ᶠ[E]).2) :=
  adelicUnitaryGroup.coe_reindexEquivOfEq_symm ..

/-- `subdiagGroupEquiv j` is continuous. -/
@[fun_prop]
theorem continuous_subdiagGroupEquiv (j : ℕ) : Continuous (D.subdiagGroupEquiv j) :=
  (D.subdiagEquiv j).continuous_adelicUnitaryGroup_reindexEquivOfEq _

/-- The diagonal embedding `G(Y^j_j) → G(Y'^j_j)` sending `h` to `h ⊕ f^j` reindexed along
`gridDiagEquiv hj`, where `f = W.lineFlipScalar (D.gridRayModulus ξ)`. -/
def diagEmbed (W : WeilData (P.hostCMType (22 * D.e))) {m j : ℕ} (hj : j ≤ 2 ^ D.e)
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m)
    (h : adelicUnitaryGroup E (D.gridSign false 0 j j)) :
    adelicUnitaryGroup E (D.gridSign true 0 j j) :=
  adelicUnitaryGroup.reindexEquivOfEq E (D.gridDiagEquiv hj)
    (((D.gridDiagEquiv hj).comp_symm_eq _ _).2 (D.gridSign_comp_gridDiagEquiv hj).symm)
    (adelicUnitaryGroup.sumHom E _ _
      (h, adelicUnitaryGroup.ofFinite E _ (W.lineFlipScalar (D.gridRayModulus ξ) ^ j)))

/-- `diagEmbed W hj ξ h` is `h ⊕ f^j` reindexed along `gridDiagEquiv hj`, by definition. -/
theorem diagEmbed_def (W : WeilData (P.hostCMType (22 * D.e))) {m j : ℕ} (hj : j ≤ 2 ^ D.e)
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m)
    (h : adelicUnitaryGroup E (D.gridSign false 0 j j)) :
    D.diagEmbed W hj ξ h =
      adelicUnitaryGroup.reindexEquivOfEq E (D.gridDiagEquiv hj)
        (((D.gridDiagEquiv hj).comp_symm_eq _ _).2 (D.gridSign_comp_gridDiagEquiv hj).symm)
        (adelicUnitaryGroup.sumHom E _ _
          (h, adelicUnitaryGroup.ofFinite E _ (W.lineFlipScalar (D.gridRayModulus ξ) ^ j))) :=
  (rfl)

/-- The underlying adelic matrix pair of `diagEmbed`. -/
@[simp]
theorem coe_diagEmbed (W : WeilData (P.hostCMType (22 * D.e))) {m j : ℕ} (hj : j ≤ 2 ^ D.e)
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m)
    (h : adelicUnitaryGroup E (D.gridSign false 0 j j)) :
    (D.diagEmbed W hj ξ h : GL (D.GridIndex true j j) (InfiniteAdeleRing E) ×
        GL (D.GridIndex true j j) 𝔸ᶠ[E]) =
      adelicUnitaryGroup.reindexEquiv E (D.gridDiagEquiv hj)
        (Sum.elim (D.gridSign false 0 j j) (fun _ : Unit ↦ (-1 : ℤˣ) ^ j))
        (adelicUnitaryGroup.sumHom E _ _
          (h, adelicUnitaryGroup.ofFinite E _ (W.lineFlipScalar (D.gridRayModulus ξ) ^ j))) := by
  simp [diagEmbed]

/-- `diagEmbed` is continuous. -/
@[fun_prop]
theorem continuous_diagEmbed (W : WeilData (P.hostCMType (22 * D.e))) {m j : ℕ} (hj : j ≤ 2 ^ D.e)
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) :
    Continuous (D.diagEmbed W hj ξ) := by
  unfold diagEmbed
  fun_prop

/-! ### Edge character identities -/

/-- On the diagonal, the enlarged space `Y'^j_j` has rank one more than `Y^j_j`. -/
private theorem card_gridIndex_true_diag (j : ℕ) :
    Fintype.card (D.GridIndex true j j) = Fintype.card (D.GridIndex false j j) + 1 := by
  simpa only [Nat.card_eq_fintype_card] using
    ThetaLift.card_gridIndex_true_diag_eq_false_add_one
      (r := 3 ^ D.e' + 1 - 2 ^ D.e - 1 + 2 ^ D.e) (j := j) D.five_mul_three_pow_pos

/-- On the subdiagonal, `gridChar` agrees at `Y'^(j+1)_j` and `Y^(j+1)_j`, as their ranks are
equal. -/
theorem gridChar_subdiag {m : ℕ} (υ : U →ₜ* Circle) (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m)
    (c : Bool) (l j : ℕ) :
    D.gridChar υ ξ c l (Fintype.card (D.GridIndex true j (j + 1))) =
      D.gridChar υ ξ c l (Fintype.card (D.GridIndex false (j + 1) j)) := by
  rw [Fintype.card_congr (D.subdiagEquiv j)]

/-- On the subdiagonal, `gridAutChar` agrees at `Y'^(j+1)_j` and `Y^(j+1)_j`. -/
private theorem gridAutChar_subdiag {m : ℕ} (υ : U →ₜ* Circle)
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) (c : Bool) (l j : ℕ)
    (hχ : ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E →
      D.gridChar υ ξ c l (Fintype.card (D.GridIndex false (j + 1) j)) x = 1) :
    D.gridAutChar υ ξ c l (Fintype.card (D.GridIndex true j (j + 1)))
        (by rwa [D.gridChar_subdiag υ ξ c l j]) =
      D.gridAutChar υ ξ c l (Fintype.card (D.GridIndex false (j + 1) j)) hχ := by
  rw [gridAutChar_def, gridAutChar_def]
  ext x
  simp only [circleNormOneAutomorphicCharacter_apply, D.gridChar_subdiag υ ξ c l j]

/-- On the diagonal, the horizontal character `gridChar υ ξ false l` agrees at `Y'^j_j` and
`Y^j_j`, as `rk Y'^j_j = rk Y^j_j + 1` is even. -/
theorem gridChar_false_diag_true {m : ℕ} (υ : U →ₜ* Circle)
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) (l j : ℕ) :
    D.gridChar υ ξ false l (Fintype.card (D.GridIndex true j j)) =
      D.gridChar υ ξ false l (Fintype.card (D.GridIndex false j j)) := by
  have hcard := D.card_gridIndex_true_diag j
  obtain ⟨k, hk⟩ := D.even_card_gridIndex_true j j
  simp only [gridChar_def, Bool.not_false, Bool.toNat_true]
  congr 2
  omega

/-- On the diagonal, the vertical character `gridChar υ ξ true l` at `Y'^j_j` is that at `Y^j_j`
times `υ`, as `rk Y'^j_j = rk Y^j_j + 1` is even. -/
theorem gridChar_true_diag_true {m : ℕ} (υ : U →ₜ* Circle)
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) (l j : ℕ) :
    D.gridChar υ ξ true l (Fintype.card (D.GridIndex true j j)) =
      D.gridChar υ ξ true l (Fintype.card (D.GridIndex false j j)) * υ := by
  have hcard := D.card_gridIndex_true_diag j
  obtain ⟨k, hk⟩ := D.even_card_gridIndex_true j j
  have hdiv : Fintype.card (D.GridIndex true j j) / 2 =
      Fintype.card (D.GridIndex false j j) / 2 + 1 := by omega
  simp only [gridChar_def, Bool.not_true, Bool.toNat_false, Nat.add_zero, hdiv, pow_succ, mul_assoc]

/-! ### Diagonal line kernels, line flip and orthogonal-sum factorisations -/

variable {ζ₄ ζ₇ : P.hostField (22 * D.e)} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  (W : WeilData (P.hostCMType (22 * D.e))) [DecidableEq (InfinitePlace (P.hostField (22 * D.e)))]

/-- The column line kernel on `G(Y'^(j+1)_j)`: the kernel modulo `gridRayModulus ξ` of the pair
`(L_j, Y^(j+1)_j)` with characters `1` and `gridAutChar υ ξ false j`, evaluated at `f ^ j` on the
line (where `f = W.lineFlipScalar`) and `subdiagGroupEquiv j g` on `Y^(j+1)_j`. -/
def columnLineKernel {m : ℕ} (j : ℕ) (υ : U →ₜ* Circle)
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m)
    (hχ : ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E →
      D.gridChar υ ξ false j (Fintype.card (D.GridIndex false (j + 1) j)) x = 1)
    (θ : W.spaceOfData (pairSigns (D.gridSign false 0 (j + 1) j)
      (fun _ : Unit ↦ (-1 : ℤˣ) ^ j)) →L[ℂ] ℂ)
    (Ψ : (D.GridIndex false (j + 1) j × Unit →
      integralAdeles (𝓞 E) E ⧸ completedIdeal E (D.gridRayModulus ξ).finitePart) → ℂ)
    (P : MvPolynomial (InfinitePlace E × D.GridIndex false (j + 1) j × Unit) ℂ)
    (g : adelicUnitaryGroup E (D.gridSign true 0 j (j + 1))) : ℂ :=
  W.modKernel 1 (D.gridAutChar υ ξ false j _ hχ) h₄ h₇ θ (D.isConjFree_gridRayModulus ξ) Ψ P
    (adelicUnitaryGroup.ofFinite E _ (W.lineFlipScalar (D.gridRayModulus ξ) ^ j),
      D.subdiagGroupEquiv j g)

/-- Unfolding lemma for `columnLineKernel`. -/
theorem columnLineKernel_def {m : ℕ} (j : ℕ) (υ : U →ₜ* Circle)
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m)
    (hχ : ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E →
      D.gridChar υ ξ false j (Fintype.card (D.GridIndex false (j + 1) j)) x = 1)
    (θ : W.spaceOfData (pairSigns (D.gridSign false 0 (j + 1) j)
      (fun _ : Unit ↦ (-1 : ℤˣ) ^ j)) →L[ℂ] ℂ)
    (Ψ : (D.GridIndex false (j + 1) j × Unit →
      integralAdeles (𝓞 E) E ⧸ completedIdeal E (D.gridRayModulus ξ).finitePart) → ℂ)
    (P : MvPolynomial (InfinitePlace E × D.GridIndex false (j + 1) j × Unit) ℂ)
    (g : adelicUnitaryGroup E (D.gridSign true 0 j (j + 1))) :
    D.columnLineKernel h₄ h₇ W j υ ξ hχ θ Ψ P g =
      W.modKernel 1 (D.gridAutChar υ ξ false j _ hχ) h₄ h₇ θ (D.isConjFree_gridRayModulus ξ) Ψ P
        (adelicUnitaryGroup.ofFinite E _ (W.lineFlipScalar (D.gridRayModulus ξ) ^ j),
          D.subdiagGroupEquiv j g) :=
  (rfl)

/-- The row line kernel on `G(Y'^(j+1)_j)`: the kernel modulo `gridRayModulus ξ` of the pair
`(Y^(j+1)_j, L_(j+1))` with characters `gridAutChar υ ξ true j` and
`normOneAutomorphicRestriction W.υ` (the restriction of the splitting character of `W`, independent
of the argument `υ`), evaluated at `subdiagGroupEquiv j g` on `Y^(j+1)_j` and `f ^ (j + 1)` on the
line, where `f = W.lineFlipScalar (D.gridRayModulus ξ)`. -/
def rowLineKernel {m : ℕ} (j : ℕ) (υ : U →ₜ* Circle)
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m)
    (hχ : ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E →
      D.gridChar υ ξ true j (Fintype.card (D.GridIndex false (j + 1) j)) x = 1)
    (θ' : W.spaceOfData (pairSigns (fun _ : Unit ↦ (-1 : ℤˣ) ^ (j + 1))
      (D.gridSign false 0 (j + 1) j)) →L[ℂ] ℂ)
    (Ψ : (Unit × D.GridIndex false (j + 1) j →
      integralAdeles (𝓞 E) E ⧸ completedIdeal E (D.gridRayModulus ξ).finitePart) → ℂ)
    (P : MvPolynomial (InfinitePlace E × Unit × D.GridIndex false (j + 1) j) ℂ)
    (g : adelicUnitaryGroup E (D.gridSign true 0 j (j + 1))) : ℂ :=
  W.modKernel (D.gridAutChar υ ξ true j _ hχ) (normOneAutomorphicRestriction W.υ) h₄ h₇ θ'
    (D.isConjFree_gridRayModulus ξ) Ψ P
    (D.subdiagGroupEquiv j g,
      adelicUnitaryGroup.ofFinite E _ (W.lineFlipScalar (D.gridRayModulus ξ) ^ (j + 1)))

/-- Unfolding lemma for `rowLineKernel`. -/
theorem rowLineKernel_def {m : ℕ} (j : ℕ) (υ : U →ₜ* Circle)
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m)
    (hχ : ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E →
      D.gridChar υ ξ true j (Fintype.card (D.GridIndex false (j + 1) j)) x = 1)
    (θ' : W.spaceOfData (pairSigns (fun _ : Unit ↦ (-1 : ℤˣ) ^ (j + 1))
      (D.gridSign false 0 (j + 1) j)) →L[ℂ] ℂ)
    (Ψ : (Unit × D.GridIndex false (j + 1) j →
      integralAdeles (𝓞 E) E ⧸ completedIdeal E (D.gridRayModulus ξ).finitePart) → ℂ)
    (P : MvPolynomial (InfinitePlace E × Unit × D.GridIndex false (j + 1) j) ℂ)
    (g : adelicUnitaryGroup E (D.gridSign true 0 j (j + 1))) :
    D.rowLineKernel h₄ h₇ W j υ ξ hχ θ' Ψ P g =
      W.modKernel (D.gridAutChar υ ξ true j _ hχ) (normOneAutomorphicRestriction W.υ) h₄ h₇ θ'
        (D.isConjFree_gridRayModulus ξ) Ψ P
        (D.subdiagGroupEquiv j g,
          adelicUnitaryGroup.ofFinite E _ (W.lineFlipScalar (D.gridRayModulus ξ) ^ (j + 1))) :=
  (rfl)

/-- `columnLineKernel` is continuous on `G(Y'^(j+1)_j)`. -/
@[fun_prop]
theorem continuous_columnLineKernel {m : ℕ} (j : ℕ) (υ : U →ₜ* Circle)
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m)
    (hχ : ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E →
      D.gridChar υ ξ false j (Fintype.card (D.GridIndex false (j + 1) j)) x = 1)
    (θ : W.spaceOfData (pairSigns (D.gridSign false 0 (j + 1) j)
      (fun _ : Unit ↦ (-1 : ℤˣ) ^ j)) →L[ℂ] ℂ)
    (Ψ : (D.GridIndex false (j + 1) j × Unit →
      integralAdeles (𝓞 E) E ⧸ completedIdeal E (D.gridRayModulus ξ).finitePart) → ℂ)
    (P : MvPolynomial (InfinitePlace E × D.GridIndex false (j + 1) j × Unit) ℂ) :
    Continuous (D.columnLineKernel h₄ h₇ W j υ ξ hχ θ Ψ P) := by
  have hcont := (W.continuous_modKernel 1 (D.gridAutChar υ ξ false j _ hχ) h₄ h₇ θ
    (D.isConjFree_gridRayModulus ξ) Ψ P).comp
    ((continuous_const (y := adelicUnitaryGroup.ofFinite E (fun _ : Unit ↦ (-1 : ℤˣ) ^ j)
      (W.lineFlipScalar (D.gridRayModulus ξ) ^ j))).prodMk (D.continuous_subdiagGroupEquiv j))
  exact hcont.congr fun g ↦ (D.columnLineKernel_def h₄ h₇ W j υ ξ hχ θ Ψ P g).symm

/-- `rowLineKernel` is continuous on `G(Y'^(j+1)_j)`. -/
@[fun_prop]
theorem continuous_rowLineKernel {m : ℕ} (j : ℕ) (υ : U →ₜ* Circle)
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m)
    (hχ : ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E →
      D.gridChar υ ξ true j (Fintype.card (D.GridIndex false (j + 1) j)) x = 1)
    (θ : W.spaceOfData (pairSigns (fun _ : Unit ↦ (-1 : ℤˣ) ^ (j + 1))
      (D.gridSign false 0 (j + 1) j)) →L[ℂ] ℂ)
    (Ψ : (Unit × D.GridIndex false (j + 1) j →
      integralAdeles (𝓞 E) E ⧸ completedIdeal E (D.gridRayModulus ξ).finitePart) → ℂ)
    (P : MvPolynomial (InfinitePlace E × Unit × D.GridIndex false (j + 1) j) ℂ) :
    Continuous (D.rowLineKernel h₄ h₇ W j υ ξ hχ θ Ψ P) := by
  have hcont := (W.continuous_modKernel (D.gridAutChar υ ξ true j _ hχ)
    (normOneAutomorphicRestriction W.υ) h₄ h₇ θ (D.isConjFree_gridRayModulus ξ) Ψ P).comp
    ((D.continuous_subdiagGroupEquiv j).prodMk
      (continuous_const (y := adelicUnitaryGroup.ofFinite E (fun _ : Unit ↦ (-1 : ℤˣ) ^ (j + 1))
        (W.lineFlipScalar (D.gridRayModulus ξ) ^ (j + 1)))))
  exact hcont.congr fun g ↦ (D.rowLineKernel_def h₄ h₇ W j υ ξ hχ θ Ψ P g).symm

/-- Helper for `exists_columnLineKernel_eq`, with the target line sign `r'` generalised so it can
be substituted with `-(fun _ : Unit ↦ (-1 : ℤˣ) ^ j)`. -/
private theorem exists_columnLineKernel_eq_aux {m : ℕ} (j : ℕ) (υ : U →ₜ* Circle)
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m)
    (hχ_false : ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E →
      D.gridChar υ ξ false j (Fintype.card (D.GridIndex false (j + 1) j)) x = 1)
    (hχ_true : ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E →
      D.gridChar υ ξ true j (Fintype.card (D.GridIndex false (j + 1) j)) x = 1)
    {μ : Measure (((D.GridIndex false (j + 1) j × Unit → InfiniteAdeleRing E) ×
        (D.GridIndex false (j + 1) j × Unit → 𝔸ᶠ[E])) ⧸
      ((D.lineSpace j).hom (D.gridSpace W 0 false (j + 1) j)).rationalVectors.range)}
    [IsProbabilityMeasure μ] [μ.IsAddRightInvariant]
    {θ : W.spaceOfData (pairSigns (D.gridSign false 0 (j + 1) j)
      (fun _ : Unit ↦ (-1 : ℤˣ) ^ j)) →L[ℂ] ℂ}
    (hθ : ReproducingModel.IsThetaFunctional
      ((D.lineSpace j).hom (D.gridSpace W 0 false (j + 1) j)).rationalVectors μ θ)
    (r' : Unit → ℤˣ) (hr' : r' = -(fun _ : Unit ↦ (-1 : ℤˣ) ^ j))
    {μ' : Measure (((Unit × D.GridIndex false (j + 1) j → InfiniteAdeleRing E) ×
        (Unit × D.GridIndex false (j + 1) j → 𝔸ᶠ[E])) ⧸
      ((D.gridSpace W 0 false (j + 1) j).hom (FramedHermitianSpace.signed E
        ((P.frameUnit (22 * D.e) : _) : 𝔸ᶠ[E])
        (coe_star_mul_self_eq_neg_one (P.star_frameUnit_mul_self (22 * D.e)))
        r')).rationalVectors.range)}
    [IsProbabilityMeasure μ'] [μ'.IsAddRightInvariant]
    {θ' : W.spaceOfData (pairSigns r' (D.gridSign false 0 (j + 1) j)) →L[ℂ] ℂ}
    (hθ' : ReproducingModel.IsThetaFunctional
      ((D.gridSpace W 0 false (j + 1) j).hom (FramedHermitianSpace.signed E
        ((P.frameUnit (22 * D.e) : _) : 𝔸ᶠ[E])
        (coe_star_mul_self_eq_neg_one (P.star_frameUnit_mul_self (22 * D.e)))
        r')).rationalVectors μ' θ')
    [Fintype (integralAdeles (𝓞 E) E ⧸ completedIdeal E (D.gridRayModulus ξ).finitePart)]
    [DecidableEq (integralAdeles (𝓞 E) E ⧸ completedIdeal E (D.gridRayModulus ξ).finitePart)] :
    ∃ (ψ : AddChar (integralAdeles (𝓞 E) E ⧸
        completedIdeal E (D.gridRayModulus ξ).finitePart) ℂ) (C : ℂ),
      ‖C‖ ^ 2 * Fintype.card (D.GridIndex false (j + 1) j × Unit →
        integralAdeles (𝓞 E) E ⧸ completedIdeal E (D.gridRayModulus ξ).finitePart) = 1 ∧
      ∀ (v : D.GridIndex false (j + 1) j × Unit →
          integralAdeles (𝓞 E) E ⧸ completedIdeal E (D.gridRayModulus ξ).finitePart)
        (P : MvPolynomial (InfinitePlace E × D.GridIndex false (j + 1) j × Unit) ℂ)
        (g : adelicUnitaryGroup E (D.gridSign true 0 j (j + 1))),
        D.columnLineKernel h₄ h₇ W j υ ξ hχ_false θ (Pi.single v 1) P g =
          C * ∑ v' : Unit × D.GridIndex false (j + 1) j →
              integralAdeles (𝓞 E) E ⧸ completedIdeal E (D.gridRayModulus ξ).finitePart,
            ψ (v' ⬝ᵥ fun q ↦ v q.swap) *
              W.modKernel (D.gridAutChar υ ξ true j _ hχ_true) (normOneAutomorphicRestriction W.υ)
                h₄ h₇ θ' (D.isConjFree_gridRayModulus ξ) (Pi.single v' 1)
                (Fock.pairFlipPoly (D.gridSign false 0 (j + 1) j)
                  (fun _ : Unit ↦ (-1 : ℤˣ) ^ j) (InfinitePlace E) ℂ P)
                (D.subdiagGroupEquiv j g,
                  adelicUnitaryGroup.ofFinite E r'
                    (W.lineFlipScalar (D.gridRayModulus ξ) ^ (j + 1))) := by
  subst hr'
  obtain ⟨ψ, C, hC, hflip⟩ :=
    W.exists_modKernel_line_eq_mul_modKernel_line (D.isConjFree_gridRayModulus ξ)
      (P.star_frameUnit_mul_self (22 * D.e)) h₄ h₇ (fun _ : Unit ↦ (-1 : ℤˣ) ^ j)
      (D.gridSpace W 0 false (j + 1) j) hθ hθ'
      (D.gridAutChar υ ξ false j _ hχ_false) (D.gridAutChar υ ξ true j _ hχ_true)
      (W.lineFlipScalar (D.gridRayModulus ξ) ^ j)
  refine ⟨ψ, C, hC, fun v P g ↦ ?_⟩
  rw [columnLineKernel_def, hflip (Pi.single v 1) P (D.subdiagGroupEquiv j g), ← pow_succ]
  congr 1
  have hsum : (fun y ↦ ∑ x, (Pi.single v (1 : ℂ) : _ → ℂ) x * ψ (y ⬝ᵥ fun q ↦ x q.swap)) =
      ∑ v' : Unit × D.GridIndex false (j + 1) j →
          integralAdeles (𝓞 E) E ⧸ completedIdeal E (D.gridRayModulus ξ).finitePart,
        ψ (v' ⬝ᵥ fun q ↦ v q.swap) • (Pi.single v' (1 : ℂ) : _ → ℂ) := by
    funext y
    simp [Pi.single_apply]
  rw [hsum, W.modKernel_sum_smul_left]

/-- **Reversing the diagonal line.** For a twist `ξ` and theta functionals `θ` of
`Hom(L_j, Y^(j+1)_j)` and `θ'` of `Hom(Y^(j+1)_j, L_(j+1))`, there are an additive character `ψ`
of `R_𝔪 = Ô / 𝔪 Ô` and `C : ℂ` with `‖C‖ ^ 2 * #(R_𝔪 ^ rk Y^(j+1)_j) = 1` such that for every
column `v`, polynomial `P` and `g ∈ G(Y'^(j+1)_j)`, `columnLineKernel` at the point mass `v` is `C`
times the Fourier transform of `rowLineKernel` at `Fock.pairFlipPoly ... P`. -/
theorem exists_columnLineKernel_eq {m : ℕ} (j : ℕ) (υ : U →ₜ* Circle)
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m)
    (hχ_false : ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E →
      D.gridChar υ ξ false j (Fintype.card (D.GridIndex false (j + 1) j)) x = 1)
    (hχ_true : ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E →
      D.gridChar υ ξ true j (Fintype.card (D.GridIndex false (j + 1) j)) x = 1)
    {μ : Measure (((D.GridIndex false (j + 1) j × Unit → InfiniteAdeleRing E) ×
        (D.GridIndex false (j + 1) j × Unit → 𝔸ᶠ[E])) ⧸
      ((D.lineSpace j).hom (D.gridSpace W 0 false (j + 1) j)).rationalVectors.range)}
    [IsProbabilityMeasure μ] [μ.IsAddRightInvariant]
    {θ : W.spaceOfData (pairSigns (D.gridSign false 0 (j + 1) j)
      (fun _ : Unit ↦ (-1 : ℤˣ) ^ j)) →L[ℂ] ℂ}
    (hθ : ReproducingModel.IsThetaFunctional
      ((D.lineSpace j).hom (D.gridSpace W 0 false (j + 1) j)).rationalVectors μ θ)
    {μ' : Measure (((Unit × D.GridIndex false (j + 1) j → InfiniteAdeleRing E) ×
        (Unit × D.GridIndex false (j + 1) j → 𝔸ᶠ[E])) ⧸
      ((D.gridSpace W 0 false (j + 1) j).hom (D.lineSpace (j + 1))).rationalVectors.range)}
    [IsProbabilityMeasure μ'] [μ'.IsAddRightInvariant]
    {θ' : W.spaceOfData (pairSigns (fun _ : Unit ↦ (-1 : ℤˣ) ^ (j + 1))
      (D.gridSign false 0 (j + 1) j)) →L[ℂ] ℂ}
    (hθ' : ReproducingModel.IsThetaFunctional
      ((D.gridSpace W 0 false (j + 1) j).hom (D.lineSpace (j + 1))).rationalVectors μ' θ')
    [Fintype (integralAdeles (𝓞 E) E ⧸ completedIdeal E (D.gridRayModulus ξ).finitePart)]
    [DecidableEq (integralAdeles (𝓞 E) E ⧸ completedIdeal E (D.gridRayModulus ξ).finitePart)] :
    ∃ (ψ : AddChar (integralAdeles (𝓞 E) E ⧸
        completedIdeal E (D.gridRayModulus ξ).finitePart) ℂ) (C : ℂ),
      ‖C‖ ^ 2 * Fintype.card (D.GridIndex false (j + 1) j × Unit →
        integralAdeles (𝓞 E) E ⧸ completedIdeal E (D.gridRayModulus ξ).finitePart) = 1 ∧
      ∀ (v : D.GridIndex false (j + 1) j × Unit →
          integralAdeles (𝓞 E) E ⧸ completedIdeal E (D.gridRayModulus ξ).finitePart)
        (P : MvPolynomial (InfinitePlace E × D.GridIndex false (j + 1) j × Unit) ℂ)
        (g : adelicUnitaryGroup E (D.gridSign true 0 j (j + 1))),
        D.columnLineKernel h₄ h₇ W j υ ξ hχ_false θ (Pi.single v 1) P g =
          C * ∑ v' : Unit × D.GridIndex false (j + 1) j →
              integralAdeles (𝓞 E) E ⧸ completedIdeal E (D.gridRayModulus ξ).finitePart,
            ψ (v' ⬝ᵥ fun q ↦ v q.swap) *
              D.rowLineKernel h₄ h₇ W j υ ξ hχ_true θ' (Pi.single v' 1)
                (Fock.pairFlipPoly (D.gridSign false 0 (j + 1) j)
                  (fun _ : Unit ↦ (-1 : ℤˣ) ^ j) (InfinitePlace E) ℂ P) g := by
  simp only [rowLineKernel_def]
  exact D.exists_columnLineKernel_eq_aux h₄ h₇ W j υ ξ hχ_false hχ_true hθ _
    (funext fun _ ↦ by simp [pow_succ]) hθ'

/-- **Integral line-flip identity.** Integrating `exists_columnLineKernel_eq` against any function
`F` on `G(Y'^(j+1)_j)` whose products with the `rowLineKernel` summands are integrable turns the
`columnLineKernel`-weighted integral into `C` times the finite Fourier sum of the
`rowLineKernel`-weighted integrals, with `‖C‖ ^ 2 * #(R_𝔪 ^ rk S) = 1`. -/
theorem exists_integral_columnLineKernel_eq {m : ℕ} (j : ℕ) (υ : U →ₜ* Circle)
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m)
    (hχ_false : ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E →
      D.gridChar υ ξ false j (Fintype.card (D.GridIndex false (j + 1) j)) x = 1)
    (hχ_true : ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E →
      D.gridChar υ ξ true j (Fintype.card (D.GridIndex false (j + 1) j)) x = 1)
    {μθ : Measure (((D.GridIndex false (j + 1) j × Unit → InfiniteAdeleRing E) ×
        (D.GridIndex false (j + 1) j × Unit → 𝔸ᶠ[E])) ⧸
      ((D.lineSpace j).hom (D.gridSpace W 0 false (j + 1) j)).rationalVectors.range)}
    [IsProbabilityMeasure μθ] [μθ.IsAddRightInvariant]
    {θ : W.spaceOfData (pairSigns (D.gridSign false 0 (j + 1) j)
      (fun _ : Unit ↦ (-1 : ℤˣ) ^ j)) →L[ℂ] ℂ}
    (hθ : ReproducingModel.IsThetaFunctional
      ((D.lineSpace j).hom (D.gridSpace W 0 false (j + 1) j)).rationalVectors μθ θ)
    {μθ' : Measure (((Unit × D.GridIndex false (j + 1) j → InfiniteAdeleRing E) ×
        (Unit × D.GridIndex false (j + 1) j → 𝔸ᶠ[E])) ⧸
      ((D.gridSpace W 0 false (j + 1) j).hom (D.lineSpace (j + 1))).rationalVectors.range)}
    [IsProbabilityMeasure μθ'] [μθ'.IsAddRightInvariant]
    {θ' : W.spaceOfData (pairSigns (fun _ : Unit ↦ (-1 : ℤˣ) ^ (j + 1))
      (D.gridSign false 0 (j + 1) j)) →L[ℂ] ℂ}
    (hθ' : ReproducingModel.IsThetaFunctional
      ((D.gridSpace W 0 false (j + 1) j).hom (D.lineSpace (j + 1))).rationalVectors μθ' θ')
    [Fintype (integralAdeles (𝓞 E) E ⧸ completedIdeal E (D.gridRayModulus ξ).finitePart)]
    [DecidableEq (integralAdeles (𝓞 E) E ⧸ completedIdeal E (D.gridRayModulus ξ).finitePart)] :
    ∃ (ψ : AddChar (integralAdeles (𝓞 E) E ⧸
        completedIdeal E (D.gridRayModulus ξ).finitePart) ℂ) (C : ℂ),
      ‖C‖ ^ 2 * Fintype.card (D.GridIndex false (j + 1) j × Unit →
        integralAdeles (𝓞 E) E ⧸ completedIdeal E (D.gridRayModulus ξ).finitePart) = 1 ∧
      ∀ (μ : Measure (adelicUnitaryGroup E (D.gridSign true 0 j (j + 1))))
        (v : D.GridIndex false (j + 1) j × Unit →
          integralAdeles (𝓞 E) E ⧸ completedIdeal E (D.gridRayModulus ξ).finitePart)
        (P : MvPolynomial (InfinitePlace E × D.GridIndex false (j + 1) j × Unit) ℂ)
        (F : adelicUnitaryGroup E (D.gridSign true 0 j (j + 1)) → ℂ),
        (∀ v' : Unit × D.GridIndex false (j + 1) j →
            integralAdeles (𝓞 E) E ⧸ completedIdeal E (D.gridRayModulus ξ).finitePart,
          Integrable (fun g ↦ D.rowLineKernel h₄ h₇ W j υ ξ hχ_true θ' (Pi.single v' 1)
            (Fock.pairFlipPoly (D.gridSign false 0 (j + 1) j)
              (fun _ : Unit ↦ (-1 : ℤˣ) ^ j) (InfinitePlace E) ℂ P) g * F g) μ) →
        ∫ g, D.columnLineKernel h₄ h₇ W j υ ξ hχ_false θ (Pi.single v 1) P g * F g ∂μ =
          C * ∑ v' : Unit × D.GridIndex false (j + 1) j →
              integralAdeles (𝓞 E) E ⧸ completedIdeal E (D.gridRayModulus ξ).finitePart,
            ψ (v' ⬝ᵥ fun q ↦ v q.swap) *
              ∫ g, D.rowLineKernel h₄ h₇ W j υ ξ hχ_true θ' (Pi.single v' 1)
                (Fock.pairFlipPoly (D.gridSign false 0 (j + 1) j)
                  (fun _ : Unit ↦ (-1 : ℤˣ) ^ j) (InfinitePlace E) ℂ P) g * F g ∂μ := by
  obtain ⟨ψ, C, hC, hflip⟩ :=
    D.exists_columnLineKernel_eq h₄ h₇ W j υ ξ hχ_false hχ_true hθ hθ'
  refine ⟨ψ, C, hC, fun μ v P F hint ↦ ?_⟩
  simp_rw [hflip v P, mul_assoc, integral_const_mul, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum Finset.univ fun v' _ ↦ (hint v').const_mul _]
  congr 1
  refine Finset.sum_congr rfl fun v' _ ↦ ?_
  rw [integral_const_mul]

/-- **Factoring the edge kernel `Y'^j_j → Y'^(j+1)_j` at `h ⊕ f^j`.** For `j ≤ 2 ^ D.e`, the kernel
modulo `gridRayModulus ξ` of `(Y'^j_j, Y'^(j+1)_j)` at `(h ⊕ f^j, g)` (with `f = W.lineFlipScalar`)
factors, up to a constant `c` of modulus one, as `columnLineKernel` times the kernel of the edge
`(Y^j_j, Y^(j+1)_j)` at `(h, subdiagGroupEquiv j g)`. -/
theorem exists_norm_eq_one_modKernel_eq_columnLineKernel_mul {m : ℕ} {j : ℕ} (hj : j ≤ 2 ^ D.e)
    {ν : Measure (((D.GridIndex true j (j + 1) × D.GridIndex true j j → InfiniteAdeleRing E) ×
        (D.GridIndex true j (j + 1) × D.GridIndex true j j → 𝔸ᶠ[E])) ⧸
      ((D.gridSpace W 0 true j j).hom (D.gridSpace W 0 true j (j + 1))).rationalVectors.range)}
    [IsProbabilityMeasure ν] [ν.IsAddRightInvariant]
    {θ : W.spaceOfData (pairSigns (D.gridSign true 0 j (j + 1)) (D.gridSign true 0 j j)) →L[ℂ] ℂ}
    (hθ : ReproducingModel.IsThetaFunctional
      ((D.gridSpace W 0 true j j).hom (D.gridSpace W 0 true j (j + 1))).rationalVectors ν θ)
    {ν₁ : Measure (((D.GridIndex false (j + 1) j × D.GridIndex false j j → InfiniteAdeleRing E) ×
        (D.GridIndex false (j + 1) j × D.GridIndex false j j → 𝔸ᶠ[E])) ⧸
      ((D.gridSpace W 0 false j j).hom (D.gridSpace W 0 false (j + 1) j)).rationalVectors.range)}
    [IsProbabilityMeasure ν₁] [ν₁.IsAddRightInvariant]
    {θ₁ : W.spaceOfData (pairSigns (D.gridSign false 0 (j + 1) j)
      (D.gridSign false 0 j j)) →L[ℂ] ℂ}
    (hθ₁ : ReproducingModel.IsThetaFunctional
      ((D.gridSpace W 0 false j j).hom (D.gridSpace W 0 false (j + 1) j)).rationalVectors ν₁ θ₁)
    {ν₂ : Measure (((D.GridIndex false (j + 1) j × Unit → InfiniteAdeleRing E) ×
        (D.GridIndex false (j + 1) j × Unit → 𝔸ᶠ[E])) ⧸
      ((D.lineSpace j).hom (D.gridSpace W 0 false (j + 1) j)).rationalVectors.range)}
    [IsProbabilityMeasure ν₂] [ν₂.IsAddRightInvariant]
    {θ₂ : W.spaceOfData (pairSigns (D.gridSign false 0 (j + 1) j)
      (fun _ : Unit ↦ (-1 : ℤˣ) ^ j)) →L[ℂ] ℂ}
    (hθ₂ : ReproducingModel.IsThetaFunctional
      ((D.lineSpace j).hom (D.gridSpace W 0 false (j + 1) j)).rationalVectors ν₂ θ₂) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ (υ : U →ₜ* Circle) (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m)
      (hχ_diag : ∀ x : normOneIdeles (maximalRealSubfield E) E,
        x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E →
        D.gridChar υ ξ false j (Fintype.card (D.GridIndex false j j)) x = 1)
      (hχ_sub : ∀ x : normOneIdeles (maximalRealSubfield E) E,
        x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E →
        D.gridChar υ ξ false j (Fintype.card (D.GridIndex false (j + 1) j)) x = 1)
      (Ψ₁ : (D.GridIndex false (j + 1) j × D.GridIndex false j j →
        integralAdeles (𝓞 E) E ⧸ completedIdeal E (D.gridRayModulus ξ).finitePart) → ℂ)
      (Ψ₂ : (D.GridIndex false (j + 1) j × Unit →
        integralAdeles (𝓞 E) E ⧸ completedIdeal E (D.gridRayModulus ξ).finitePart) → ℂ)
      (P₁ : MvPolynomial (InfinitePlace E × D.GridIndex false (j + 1) j ×
        D.GridIndex false j j) ℂ)
      (P₂ : MvPolynomial (InfinitePlace E × D.GridIndex false (j + 1) j × Unit) ℂ)
      (h : adelicUnitaryGroup E (D.gridSign false 0 j j))
      (h' : adelicUnitaryGroup E (D.gridSign true 0 j j))
      (g : adelicUnitaryGroup E (D.gridSign true 0 j (j + 1))),
      (h' : GL (D.GridIndex true j j) (InfiniteAdeleRing E) ×
          GL (D.GridIndex true j j) 𝔸ᶠ[E]) =
        adelicUnitaryGroup.reindexEquiv E (D.gridDiagEquiv hj)
          (Sum.elim (D.gridSign false 0 j j) (fun _ : Unit ↦ (-1 : ℤˣ) ^ j))
          (adelicUnitaryGroup.sumHom E _ _
            (h, adelicUnitaryGroup.ofFinite E _ (W.lineFlipScalar (D.gridRayModulus ξ) ^ j))) →
      W.modKernel
          (D.gridAutChar υ ξ false j (Fintype.card (D.GridIndex true j j))
            (by rwa [D.gridChar_false_diag_true υ ξ j j]))
          (D.gridAutChar υ ξ false j (Fintype.card (D.GridIndex true j (j + 1)))
            (by rwa [D.gridChar_subdiag υ ξ false j j])) h₄ h₇ θ
          (D.isConjFree_gridRayModulus ξ)
          (fun r ↦ Ψ₁ (r ∘ Prod.map (D.subdiagEquiv j).symm (D.gridDiagEquiv hj ∘ Sum.inl)) *
            Ψ₂ (r ∘ Prod.map (D.subdiagEquiv j).symm (D.gridDiagEquiv hj ∘ Sum.inr)))
          (MvPolynomial.rename
              (Prod.map id (Prod.map (D.subdiagEquiv j).symm (D.gridDiagEquiv hj ∘ Sum.inl))) P₁ *
            MvPolynomial.rename
              (Prod.map id (Prod.map (D.subdiagEquiv j).symm (D.gridDiagEquiv hj ∘ Sum.inr))) P₂)
          (h', g) =
        c * D.columnLineKernel h₄ h₇ W j υ ξ hχ_sub θ₂ Ψ₂ P₂ g *
          W.modKernel (D.gridAutChar υ ξ false j _ hχ_diag) (D.gridAutChar υ ξ false j _ hχ_sub)
            h₄ h₇ θ₁ (D.isConjFree_gridRayModulus ξ) Ψ₁ P₁ (h, D.subdiagGroupEquiv j g) := by
  -- First reindex the target from `Y'^(j+1)_j` to `Y^(j+1)_j`, then split the source `Y'^j_j`.
  obtain ⟨ν_mid, θ_mid, _, _, hθ_mid⟩ := W.exists_isProbabilityMeasure_isThetaFunctional
    ((D.gridSpace W 0 true j j).hom (D.gridSpace W 0 false (j + 1) j))
  obtain ⟨c₁, hc₁, hreidx⟩ := W.exists_norm_eq_one_modKernel_reindexEquiv (.refl _)
    (D.subdiagEquiv j).symm h₄ h₇ (by simp) (D.frame_gridSpace_subdiag W j) hθ_mid hθ
  obtain ⟨c₂, hc₂, hsplit⟩ := W.exists_norm_eq_one_modKernel_of_source_blocks h₄ h₇
    (D.frame_gridSpace_diag W hj) hθ_mid hθ₁ hθ₂
  refine ⟨c₁ * c₂, by rw [norm_mul, hc₁, hc₂, mul_one],
    fun υ ξ hχ_diag hχ_sub Ψ₁ Ψ₂ P₁ P₂ h h' g hh' ↦ ?_⟩
  have hchar_diag : D.gridAutChar υ ξ false j (Fintype.card (D.GridIndex true j j))
        (by rwa [D.gridChar_false_diag_true υ ξ j j]) =
      D.gridAutChar υ ξ false j (Fintype.card (D.GridIndex false j j)) hχ_diag * 1 := by
    rw [mul_one, gridAutChar_def, gridAutChar_def]; ext x
    simp only [circleNormOneAutomorphicCharacter_apply, D.gridChar_false_diag_true υ ξ j j]
  have hreidx' := hreidx
      (D.gridAutChar υ ξ false j (Fintype.card (D.GridIndex true j j))
        (by rwa [D.gridChar_false_diag_true υ ξ j j]))
      (D.gridAutChar υ ξ false j (Fintype.card (D.GridIndex true j (j + 1)))
        (by rwa [D.gridChar_subdiag υ ξ false j j]))
      (D.gridRayModulus ξ) (D.isConjFree_gridRayModulus ξ)
      (fun r ↦ Ψ₁ (r ∘ Prod.map id (D.gridDiagEquiv hj ∘ Sum.inl)) *
        Ψ₂ (r ∘ Prod.map id (D.gridDiagEquiv hj ∘ Sum.inr)))
      (MvPolynomial.rename (Prod.map id (Prod.map id (D.gridDiagEquiv hj ∘ Sum.inl))) P₁ *
        MvPolynomial.rename (Prod.map id (Prod.map id (D.gridDiagEquiv hj ∘ Sum.inr))) P₂)
      h' (D.subdiagGroupEquiv j g) h' g (by simp) (by simp [coe_subdiagGroupEquiv])
  simp only [Function.comp_assoc, Equiv.prodCongr_apply, Prod.map_comp_map, map_mul,
    MvPolynomial.rename_rename, Equiv.coe_refl, Function.comp_id, Function.id_comp] at hreidx'
  rw [hreidx', hchar_diag, D.gridAutChar_subdiag υ ξ false j j hχ_sub,
    hsplit (D.gridAutChar υ ξ false j _ hχ_diag) 1
      (D.gridAutChar υ ξ false j _ hχ_sub) (D.gridRayModulus ξ) (D.isConjFree_gridRayModulus ξ)
      Ψ₁ Ψ₂ P₁ P₂ h' h (adelicUnitaryGroup.ofFinite E _ (W.lineFlipScalar (D.gridRayModulus ξ) ^ j))
      (D.subdiagGroupEquiv j g) hh', columnLineKernel_def]
  ring

/-- **Factoring the edge kernel `Y'^(j+1)_j → Y'^(j+1)_(j+1)` at `(g, h ⊕ f^(j+1))`.** For
`j < 2 ^ D.e`, when `υ` is the restriction to the norm-one ideles of the splitting character `W.υ`,
the kernel modulo `gridRayModulus ξ` of `(Y'^(j+1)_j, Y'^(j+1)_(j+1))` at `(g, h ⊕ f^(j+1))`
(with `f = W.lineFlipScalar`) factors, up to a constant `c` of modulus one, as `rowLineKernel`
times the kernel of the edge `(Y^(j+1)_j, Y^(j+1)_(j+1))` at `(subdiagGroupEquiv j g, h)`. -/
theorem exists_norm_eq_one_modKernel_eq_rowLineKernel_mul {m : ℕ} {j : ℕ} (hj : j < 2 ^ D.e)
    {ν : Measure (((D.GridIndex true (j + 1) (j + 1) × D.GridIndex true j (j + 1) →
        InfiniteAdeleRing E) ×
        (D.GridIndex true (j + 1) (j + 1) × D.GridIndex true j (j + 1) → 𝔸ᶠ[E])) ⧸
      ((D.gridSpace W 0 true j (j + 1)).hom
        (D.gridSpace W 0 true (j + 1) (j + 1))).rationalVectors.range)}
    [IsProbabilityMeasure ν] [ν.IsAddRightInvariant]
    {θ : W.spaceOfData (pairSigns (D.gridSign true 0 (j + 1) (j + 1))
      (D.gridSign true 0 j (j + 1))) →L[ℂ] ℂ}
    (hθ : ReproducingModel.IsThetaFunctional
      ((D.gridSpace W 0 true j (j + 1)).hom
        (D.gridSpace W 0 true (j + 1) (j + 1))).rationalVectors ν θ)
    {ν₁ : Measure (((D.GridIndex false (j + 1) (j + 1) × D.GridIndex false (j + 1) j →
        InfiniteAdeleRing E) ×
        (D.GridIndex false (j + 1) (j + 1) × D.GridIndex false (j + 1) j → 𝔸ᶠ[E])) ⧸
      ((D.gridSpace W 0 false (j + 1) j).hom
        (D.gridSpace W 0 false (j + 1) (j + 1))).rationalVectors.range)}
    [IsProbabilityMeasure ν₁] [ν₁.IsAddRightInvariant]
    {θ₁ : W.spaceOfData (pairSigns (D.gridSign false 0 (j + 1) (j + 1))
      (D.gridSign false 0 (j + 1) j)) →L[ℂ] ℂ}
    (hθ₁ : ReproducingModel.IsThetaFunctional
      ((D.gridSpace W 0 false (j + 1) j).hom
        (D.gridSpace W 0 false (j + 1) (j + 1))).rationalVectors ν₁ θ₁)
    {ν₂ : Measure (((Unit × D.GridIndex false (j + 1) j → InfiniteAdeleRing E) ×
        (Unit × D.GridIndex false (j + 1) j → 𝔸ᶠ[E])) ⧸
      ((D.gridSpace W 0 false (j + 1) j).hom (D.lineSpace (j + 1))).rationalVectors.range)}
    [IsProbabilityMeasure ν₂] [ν₂.IsAddRightInvariant]
    {θ₂ : W.spaceOfData (pairSigns (fun _ : Unit ↦ (-1 : ℤˣ) ^ (j + 1))
      (D.gridSign false 0 (j + 1) j)) →L[ℂ] ℂ}
    (hθ₂ : ReproducingModel.IsThetaFunctional
      ((D.gridSpace W 0 false (j + 1) j).hom (D.lineSpace (j + 1))).rationalVectors ν₂ θ₂) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ (υ : U →ₜ* Circle) (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m)
      (hυ : ∀ x : normOneIdeles (maximalRealSubfield E) E,
        x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → υ x = 1)
      (_ : circleNormOneAutomorphicCharacter υ hυ = normOneAutomorphicRestriction W.υ)
      (hχ_sub : ∀ x : normOneIdeles (maximalRealSubfield E) E,
        x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E →
        D.gridChar υ ξ true j (Fintype.card (D.GridIndex false (j + 1) j)) x = 1)
      (hχ_diag : ∀ x : normOneIdeles (maximalRealSubfield E) E,
        x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E →
        D.gridChar υ ξ true j (Fintype.card (D.GridIndex false (j + 1) (j + 1))) x = 1)
      (Ψ₁ : (D.GridIndex false (j + 1) (j + 1) × D.GridIndex false (j + 1) j →
        integralAdeles (𝓞 E) E ⧸ completedIdeal E (D.gridRayModulus ξ).finitePart) → ℂ)
      (Ψ₂ : (Unit × D.GridIndex false (j + 1) j →
        integralAdeles (𝓞 E) E ⧸ completedIdeal E (D.gridRayModulus ξ).finitePart) → ℂ)
      (P₁ : MvPolynomial (InfinitePlace E × D.GridIndex false (j + 1) (j + 1) ×
        D.GridIndex false (j + 1) j) ℂ)
      (P₂ : MvPolynomial (InfinitePlace E × Unit × D.GridIndex false (j + 1) j) ℂ)
      (g : adelicUnitaryGroup E (D.gridSign true 0 j (j + 1)))
      (h : adelicUnitaryGroup E (D.gridSign false 0 (j + 1) (j + 1)))
      (h' : adelicUnitaryGroup E (D.gridSign true 0 (j + 1) (j + 1))),
      (h' : GL (D.GridIndex true (j + 1) (j + 1)) (InfiniteAdeleRing E) ×
          GL (D.GridIndex true (j + 1) (j + 1)) 𝔸ᶠ[E]) =
        adelicUnitaryGroup.reindexEquiv E (D.gridDiagEquiv hj)
          (Sum.elim (D.gridSign false 0 (j + 1) (j + 1)) (fun _ : Unit ↦ (-1 : ℤˣ) ^ (j + 1)))
          (adelicUnitaryGroup.sumHom E _ _
            (h, adelicUnitaryGroup.ofFinite E _
              (W.lineFlipScalar (D.gridRayModulus ξ) ^ (j + 1)))) →
      W.modKernel
          (D.gridAutChar υ ξ true j (Fintype.card (D.GridIndex true j (j + 1)))
            (by rwa [D.gridChar_subdiag υ ξ true j j]))
          (D.gridAutChar υ ξ true j (Fintype.card (D.GridIndex true (j + 1) (j + 1)))
            (fun x hx ↦ by
              rw [D.gridChar_true_diag_true υ ξ j (j + 1), _root_.mul_apply,
                hχ_diag x hx, hυ x hx, one_mul])) h₄ h₇ θ
          (D.isConjFree_gridRayModulus ξ)
          (fun r ↦ Ψ₁ (r ∘ Prod.map (D.gridDiagEquiv hj ∘ Sum.inl) (D.subdiagEquiv j).symm) *
            Ψ₂ (r ∘ Prod.map (D.gridDiagEquiv hj ∘ Sum.inr) (D.subdiagEquiv j).symm))
          (MvPolynomial.rename
              (Prod.map id (Prod.map (D.gridDiagEquiv hj ∘ Sum.inl) (D.subdiagEquiv j).symm)) P₁ *
            MvPolynomial.rename
              (Prod.map id (Prod.map (D.gridDiagEquiv hj ∘ Sum.inr) (D.subdiagEquiv j).symm)) P₂)
          (g, h') =
        c * D.rowLineKernel h₄ h₇ W j υ ξ hχ_sub θ₂ Ψ₂ P₂ g *
          W.modKernel (D.gridAutChar υ ξ true j _ hχ_sub) (D.gridAutChar υ ξ true j _ hχ_diag)
            h₄ h₇ θ₁ (D.isConjFree_gridRayModulus ξ) Ψ₁ P₁ (D.subdiagGroupEquiv j g, h) := by
  -- First reindex the source from `Y'^(j+1)_j` to `Y^(j+1)_j`, then split `Y'^(j+1)_(j+1)`.
  obtain ⟨ν_mid, θ_mid, _, _, hθ_mid⟩ := W.exists_isProbabilityMeasure_isThetaFunctional
    ((D.gridSpace W 0 false (j + 1) j).hom (D.gridSpace W 0 true (j + 1) (j + 1)))
  obtain ⟨c₁, hc₁, hreidx⟩ := W.exists_norm_eq_one_modKernel_reindexEquiv
    (D.subdiagEquiv j).symm (.refl _) h₄ h₇ (D.frame_gridSpace_subdiag W j) (by simp) hθ_mid hθ
  obtain ⟨c₂, hc₂, hsplit⟩ := W.exists_norm_eq_one_modKernel_of_target_blocks h₄ h₇
    (D.frame_gridSpace_diag W hj) hθ_mid hθ₁ hθ₂
  refine ⟨c₁ * c₂, by rw [norm_mul, hc₁, hc₂, mul_one],
    fun υ ξ hυ hυ_eq hχ_sub hχ_diag Ψ₁ Ψ₂ P₁ P₂ g h h' hh' ↦ ?_⟩
  have hchar_diag : D.gridAutChar υ ξ true j (Fintype.card (D.GridIndex true (j + 1) (j + 1)))
        (fun x hx ↦ by
          rw [D.gridChar_true_diag_true υ ξ j (j + 1), _root_.mul_apply, hχ_diag x hx,
            hυ x hx, one_mul]) =
      D.gridAutChar υ ξ true j (Fintype.card (D.GridIndex false (j + 1) (j + 1))) hχ_diag *
        normOneAutomorphicRestriction W.υ := by
    simp only [gridAutChar_def, D.gridChar_true_diag_true υ ξ j (j + 1)]
    rw [circleNormOneAutomorphicCharacter_mul hχ_diag hυ, hυ_eq]
  have hreidx' := hreidx
      (D.gridAutChar υ ξ true j (Fintype.card (D.GridIndex true j (j + 1)))
        (by rwa [D.gridChar_subdiag υ ξ true j j]))
      (D.gridAutChar υ ξ true j (Fintype.card (D.GridIndex true (j + 1) (j + 1)))
        (fun x hx ↦ by
          rw [D.gridChar_true_diag_true υ ξ j (j + 1), _root_.mul_apply, hχ_diag x hx,
            hυ x hx, one_mul]))
      (D.gridRayModulus ξ) (D.isConjFree_gridRayModulus ξ)
      (fun r ↦ Ψ₁ (r ∘ Prod.map (D.gridDiagEquiv hj ∘ Sum.inl) id) *
        Ψ₂ (r ∘ Prod.map (D.gridDiagEquiv hj ∘ Sum.inr) id))
      (MvPolynomial.rename (Prod.map id (Prod.map (D.gridDiagEquiv hj ∘ Sum.inl) id)) P₁ *
        MvPolynomial.rename (Prod.map id (Prod.map (D.gridDiagEquiv hj ∘ Sum.inr) id)) P₂)
      (D.subdiagGroupEquiv j g) h' g h' (by simp [coe_subdiagGroupEquiv]) (by simp)
  simp only [Function.comp_assoc, Equiv.prodCongr_apply, Prod.map_comp_map, map_mul,
    MvPolynomial.rename_rename, Equiv.coe_refl, Function.comp_id, Function.id_comp] at hreidx'
  rw [hreidx', D.gridAutChar_subdiag υ ξ true j j hχ_sub, hchar_diag,
    hsplit (D.gridAutChar υ ξ true j _ hχ_sub)
      (D.gridAutChar υ ξ true j _ hχ_diag) (normOneAutomorphicRestriction W.υ) (D.gridRayModulus ξ)
      (D.isConjFree_gridRayModulus ξ) Ψ₁ Ψ₂ P₁ P₂ (D.subdiagGroupEquiv j g) h' h
      (adelicUnitaryGroup.ofFinite E _ (W.lineFlipScalar (D.gridRayModulus ξ) ^ (j + 1))) hh',
    rowLineKernel_def]
  ring

end TauCeti.OneSidedBound.AdmissibleData
