/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Chain.Grid
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Chain.Lower.Space
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Host.FrameUnit
public import TauCeti.NumberTheory.NumberField.CMField.IntegralAdeleNorm
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.Neg
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Compact
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SignedSpace
import TauCeti.Data.Fintype.Fiber.Basic
import TauCeti.NumberTheory.ModularForms.ThetaLift.Grid.Signature

/-!
# The spaces of the nodes of the two grids of the theta chain

The grid `Y` (`z = false`) and the enlarged grid (`z = true`) have at each offset `o` and node
`(i, j)` the signs `gridSign z o i j` on the index type `GridIndex z i j`. This file attaches a
hermitian space with an adelic frame of these signs to every node (`gridSpace`):

* at offset `0`, on the first column `(0, j)` of `Y`, the lower space `Y_j` (`lowerChainSpace`),
  reindexed along a bijection `LowerChainIndex j ≃ GridIndex false 0 j` carrying the signs of
  `Y_j` to those of the node (`lowerChainGridEquiv`): both have `3 ^ e'` indices and the same
  number of signs `-1`;
* at offset `0`, at the corner of the enlarged grid, `Y_0` plus one positive line, reindexed in
  the same way (`lowerChainCornerEquiv`);
* at the corner `(0, 0)` at offset `o + 1`, the negative (`FramedHermitianSpace.neg`) of the space
  at offset `o`, since the next offset negates every sign there (`gridSign_succ_zero_zero`);
* at every other node, the diagonal space of its signs (`FramedHermitianSpace.signed`); for
  `o ≥ 1` these are all nodes other than `(0, 0)`.

The negative coordinates use one finite adele `ν` with `conj ν · ν = -1`, the image of the integral
idele `Parameters.frameUnit`, which exists since the host field contains
primitive fourth and seventh roots of unity.

The Weil data `W` (through the lower spaces) is a parameter, not a canonical choice.

## Main definitions

* `TauCeti.OneSidedBound.AdmissibleData.lowerChainGridEquiv`,
  `TauCeti.OneSidedBound.AdmissibleData.lowerChainCornerEquiv`: the bijections of index types.
* `TauCeti.OneSidedBound.AdmissibleData.gridSpace`: the space of a node.

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.gridSpace_zero_false_zero`,
  `TauCeti.OneSidedBound.AdmissibleData.gridSpace_zero_true_zero_zero`: at offset `0`, on the first
  column of `Y` the space is `Y_j`, and at the corner of the enlarged grid it is `Y_0` plus a line.
* `TauCeti.OneSidedBound.AdmissibleData.finiteRationalPoints_gridSpace_eq_standard_of_le`: from the
  penultimate stage of the lower chain on, the space of the node `(0, j)` at offset `0` has the
  finite rational points of the standard definite space.
* `TauCeti.OneSidedBound.AdmissibleData.gridSpace_eq_signed`: at the other nodes it is the diagonal
  space of the signs.
* `TauCeti.OneSidedBound.AdmissibleData.gridSpace_succ_zero_zero`: at the corner, the space at
  offset `o + 1` is the negative of the space at offset `o`.

## Provenance

Adapted from `New.Data.gridSpace` in `src/New/Determinant/AuxiliaryForms/PathData.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC, descended from https://github.com/lsernau/grh-lean). There the
spaces carry the grid index types directly; here the lower spaces are reindexed along
`lowerChainGridEquiv` and their signs rewritten with `FramedHermitianSpace.castSigns`.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix NumberField NumberField.IsCMField
open scoped NNReal NumberField.AdeleRing

namespace TauCeti

namespace OneSidedBound.AdmissibleData
variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

local notation "m" => (2 ^ D.e : ℕ)
local notation "E" => P.hostField (22 * D.e)

/-- The lower space `Y_j` and the node `(0, j)` of the grid `Y` have the same number of signs
`-1`, so a bijection of their index types carries the signs of one to those of the other. -/
theorem exists_lowerChainGridEquiv (j : ℕ) :
    ∃ σ : D.LowerChainIndex j ≃ D.GridIndex false 0 j,
      D.gridSign false 0 0 j ∘ σ = D.lowerChainSign j := by
  refine Function.exists_equiv_of_card_eq_of_occCount_neg_one_eq ?_ ?_
  · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, card_lowerChainIndex]
    simp [D.three_pow_add_one_sub_two_pow_sub_one_add_two_pow]
  · rw [ThetaLift.occCount_gridSign_neg_one, Function.occCount_eq_card_filter,
      card_filter_lowerChainSign_eq_neg_one]
    have := D.chainLength_le_rank
    simp only [Bool.toNat_false, add_zero]
    omega

/-- The bijection of `exists_lowerChainGridEquiv`. -/
noncomputable def lowerChainGridEquiv (j : ℕ) : D.LowerChainIndex j ≃ D.GridIndex false 0 j :=
  (D.exists_lowerChainGridEquiv j).choose

/-- `lowerChainGridEquiv j` carries the signs of `Y_j` to those of the node `(0, j)` of `Y`. -/
theorem lowerChainSign_comp_symm_lowerChainGridEquiv (j : ℕ) :
    D.lowerChainSign j ∘ (D.lowerChainGridEquiv j).symm = D.gridSign false 0 0 j := by
  rw [← (D.exists_lowerChainGridEquiv j).choose_spec]
  ext i
  simp [lowerChainGridEquiv]

/-- At the final stage `j = 2 ^ D.e`, the archimedean unitary group of `Y_m` is compact. -/
instance compactSpace_infiniteAdelicUnitaryGroup_last [IsCMField (P.hostField (22 * D.e))] :
    CompactSpace (infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e))) := by
  have hs : D.gridSign false 0 0 (2 ^ D.e) = 1 :=
    ThetaLift.gridSign_eq_one_iff.2 (by
      have := D.chainLength_le_rank
      simp only [Bool.toNat_false, add_zero]
      omega)
  rw [hs]
  infer_instance

/-- The lower space `Y_0` plus one positive line and the corner `(0, 0)` of the enlarged grid
have the same number of signs `-1`. -/
theorem exists_lowerChainCornerEquiv :
    ∃ σ : D.LowerChainIndex 0 ⊕ Unit ≃ D.GridIndex true 0 0,
      D.gridSign true 0 0 0 ∘ σ =
        Sum.elim (D.lowerChainSign 0) (1 : Unit → ℤˣ) := by
  refine Function.exists_equiv_of_card_eq_of_occCount_neg_one_eq ?_ ?_
  · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_sum,
      card_lowerChainIndex]
    simp [D.three_pow_add_one_sub_two_pow_sub_one_add_two_pow]
  · rw [ThetaLift.occCount_gridSign_neg_one, Function.occCount_eq_card_filter]
    have hfilter :
        (Finset.univ.filter fun i ↦ Sum.elim (D.lowerChainSign 0) (1 : Unit → ℤˣ) i = -1) =
        (Finset.univ.filter fun i ↦ D.lowerChainSign 0 i = -1).map Function.Embedding.inl := by
      ext (i | i) <;> simp [(by decide : (1 : ℤˣ) ≠ -1)]
    rw [hfilter, Finset.card_map, card_filter_lowerChainSign_eq_neg_one]
    have := D.chainLength_le_rank
    have he : Even m := (Nat.even_pow.mpr ⟨even_two, D.e_pos.ne'⟩)
    simp only [Bool.toNat_true]
    obtain ⟨c, hc⟩ := he
    omega

/-- The bijection of `exists_lowerChainCornerEquiv`. -/
noncomputable def lowerChainCornerEquiv : D.LowerChainIndex 0 ⊕ Unit ≃ D.GridIndex true 0 0 :=
  D.exists_lowerChainCornerEquiv.choose

/-- `lowerChainCornerEquiv` carries the signs of `Y_0` plus a positive line to those of the corner
of the enlarged grid. -/
theorem sumElim_comp_symm_lowerChainCornerEquiv :
    Sum.elim (D.lowerChainSign 0) (1 : Unit → ℤˣ) ∘ D.lowerChainCornerEquiv.symm =
      D.gridSign true 0 0 0 := by
  rw [← D.exists_lowerChainCornerEquiv.choose_spec]
  ext i
  simp [lowerChainCornerEquiv]

/-- At the corner `(0, 0)` the next offset negates every sign
(`ThetaLift.gridSign_succ_zero_zero`). -/
theorem gridSign_succ_zero_zero (z : Bool) (o : ℕ) :
    D.gridSign z (o + 1) 0 0 = -D.gridSign z o 0 0 :=
  ThetaLift.gridSign_succ_zero_zero _ o

/-- **The space of a node** of the grid `Y` (`z = false`) or of the enlarged grid (`z = true`) at
offset `o`. At offset `0`: the lower space `Y_j` on the first column `(0, j)` of `Y`, and `Y_0` plus
a positive line at the corner of the enlarged grid. At the corner `(0, 0)` at offset `o + 1`: the
negative of the space at offset `o`. At every other node, in particular at every node other than
`(0, 0)` for `o ≥ 1`: the diagonal space of its signs, with the finite frame `ν = P.frameUnit` on
the negative coordinates. -/
noncomputable def gridSpace (W : WeilData (P.hostCMType (22 * D.e))) :
    ∀ (o : ℕ) (z : Bool) (i j : ℕ), FramedHermitianSpace E (D.gridSign z o i j)
  | 0, true, 0, 0 =>
    (((D.lowerChainSpace W 0).sum (FramedHermitianSpace.standard E Unit)).reindex
      D.lowerChainCornerEquiv).castSigns D.sumElim_comp_symm_lowerChainCornerEquiv
  | 0, false, 0, j =>
    ((D.lowerChainSpace W j).reindex (D.lowerChainGridEquiv j)).castSigns
      (D.lowerChainSign_comp_symm_lowerChainGridEquiv j)
  | o + 1, z, 0, 0 =>
    ((gridSpace W o z 0 0).neg
      (coe_star_mul_self_eq_neg_one (P.star_frameUnit_mul_self (22 * D.e)))).castSigns
      (D.gridSign_succ_zero_zero z o).symm
  | o, z, i, j =>
    FramedHermitianSpace.signed E ((P.frameUnit (22 * D.e) : _) : 𝔸ᶠ[E])
      (coe_star_mul_self_eq_neg_one (P.star_frameUnit_mul_self (22 * D.e))) (D.gridSign z o i j)

/-- At offset `0`, on the first column `(0, j)` of the grid `Y` (row `0` of the triangle `false`),
the space is the lower space `Y_j` reindexed along `lowerChainGridEquiv j`. -/
theorem gridSpace_zero_false_zero (W : WeilData (P.hostCMType (22 * D.e))) (j : ℕ) :
    D.gridSpace W 0 false 0 j =
      ((D.lowerChainSpace W j).reindex (D.lowerChainGridEquiv j)).castSigns
        (D.lowerChainSign_comp_symm_lowerChainGridEquiv j) := by
  cases j <;> rfl

/-- From the penultimate stage of the lower chain on (`2 ^ D.e - 1 ≤ j`), the space of the node
`(0, j)` of `Y` at offset `0` has Gram matrix `1` and frame `1`, so its finite rational points are
those of the standard definite space. -/
theorem finiteRationalPoints_gridSpace_eq_standard_of_le [IsCMField E]
    (W : WeilData (P.hostCMType (22 * D.e))) {j : ℕ} (hj : m - 1 ≤ j) :
    (D.gridSpace W 0 false 0 j).finiteRationalPoints =
      (FramedHermitianSpace.standard E (D.GridIndex false 0 j)).finiteRationalPoints := by
  have hgram : (D.gridSpace W 0 false 0 j).gram = 1 := by
    simp [D.gridSpace_zero_false_zero, D.lowerChainGram_eq_one_of_le E hj]
  have hframe : (D.gridSpace W 0 false 0 j).frame = 1 := by
    simp [D.gridSpace_zero_false_zero, D.frame_lowerChainSpace_of_le W hj]
  ext g
  simp only [FramedHermitianSpace.finiteRationalPoints_def, MonoidHom.mem_range,
    Subtype.ext_iff, FramedHermitianSpace.coe_finiteRationalEmbedding, hframe,
    FramedHermitianSpace.frame_standard, Prod.snd_one, inv_one, one_mul, mul_one]
  constructor <;> rintro ⟨γ, hγ⟩ <;> exact ⟨⟨γ.val, by simpa [hgram] using γ.prop⟩, hγ⟩

/-- At offset `0`, at the corner of the enlarged grid, the space is `Y_0` plus a positive line,
reindexed along `lowerChainCornerEquiv`. -/
theorem gridSpace_zero_true_zero_zero (W : WeilData (P.hostCMType (22 * D.e))) :
    D.gridSpace W 0 true 0 0 =
      (((D.lowerChainSpace W 0).sum (FramedHermitianSpace.standard E Unit)).reindex
        D.lowerChainCornerEquiv).castSigns D.sumElim_comp_symm_lowerChainCornerEquiv :=
  (rfl)

/-- At the corner `(0, 0)`, the space at offset `o + 1` is the negative of the space at offset
`o`. -/
theorem gridSpace_succ_zero_zero (W : WeilData (P.hostCMType (22 * D.e))) (z : Bool) (o : ℕ) :
    D.gridSpace W (o + 1) z 0 0 =
      ((D.gridSpace W o z 0 0).neg
        (coe_star_mul_self_eq_neg_one (P.star_frameUnit_mul_self (22 * D.e)))).castSigns
        (D.gridSign_succ_zero_zero z o).symm := by
  cases z <;> rfl

/-- At a node `(i, j)` off the first column (`i ≠ 0`), or at a node `(0, j)` with `j ≠ 0` other than
those of the grid `Y` at offset `0`, the space is the diagonal space of its signs. -/
theorem gridSpace_eq_signed (W : WeilData (P.hostCMType (22 * D.e))) {o : ℕ} {z : Bool}
    {i j : ℕ} (h : i ≠ 0 ∨ j ≠ 0 ∧ (o ≠ 0 ∨ z = true)) :
    D.gridSpace W o z i j =
      FramedHermitianSpace.signed E ((P.frameUnit (22 * D.e) : _) : 𝔸ᶠ[E])
        (coe_star_mul_self_eq_neg_one (P.star_frameUnit_mul_self (22 * D.e)))
        (D.gridSign z o i j) := by
  rcases o with _ | o <;> rcases z with _ | _ <;> rcases i with _ | i <;> rcases j with _ | j <;>
    first | rfl | simp at h

end OneSidedBound.AdmissibleData

end TauCeti
