/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.GluedBasis
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Chain.Lower.Frame
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Chain.Lower.Idele
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Auxiliary.ReductionOrder
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.LevelPrime.Idele
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ResidueLevel.Frame

/-!
# The lower spaces of the theta chain

At stage `j` the lower space `Y_j` has the Gram matrix `lowerChainGram`: the identity on a
definite block and a string of length `m - 1 - j` whose reversed pairs are hyperbolic and whose
middle vector, if any, has norm `-N`. Its signs are `-1` on the first `⌊(m - j) / 2⌋` string
coordinates and `+1` elsewhere. This file equips `Y_j` with an adelic frame:

* at the infinite places, the frame of `exists_star_mul_lowerChainGram_mul_eq_diagonal_sign`;
* at the finite places, before the terminal stage, the glued basis `gradedGluedBasis` with the
  chain scale, the chain idele and the level idele, corrected by an integral matrix that is
  trivial at the auxiliary places, so that the lattice of `Y_j` is unimodular;
* from the terminal stage on, the space is the standard one, with frame `1`.

The Weil data `W` (through its idele `α`) and the roots of unity `ζ₄`, `ζ₇` of the host field are
parameters, not canonical choices.

## Main definitions

* `TauCeti.OneSidedBound.AdmissibleData.LowerChainIndex`: the index type of `Y_j`.
* `TauCeti.OneSidedBound.AdmissibleData.lowerChainSign`: the signs of `Y_j`.
* `TauCeti.OneSidedBound.AdmissibleData.lowerChainBasis`: the glued lattice basis of `Y_j`.
* `TauCeti.OneSidedBound.AdmissibleData.spaceY`: the framed hermitian space `Y_j`.

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.gram_spaceY`: its Gram matrix is `lowerChainGram`.
* `TauCeti.OneSidedBound.AdmissibleData.frame_spaceY_of_le`: from the terminal stage on, its
  frame is `1`.
* `TauCeti.OneSidedBound.AdmissibleData.exists_spaceY_frame_snd_eq`: before the terminal stage,
  its finite frame is the glued basis times an integral matrix trivial at the auxiliary places.

## References

`New.Data.spaceY`, `New.Data.exists_space_isStd_of_le_and_gram_eq_of_lt`,
`New.Data.isStd_spaceY_of_le`, `New.Data.spaceY_gram_eq` and `New.Data.exists_spaceY_xFin_eq`
in `New/UpperBound/Objects/Rows.lean` of [lsernau/grh-lean][short-proof] (Apache 2.0,
Copyright 2026 Anthropic, PBC). There the space lives on the grid index `Y j` with the grid signs
and the Gram matrix is read along an index equivalence; here it lives on the index of
`lowerChainGram`.

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Objects/Rows.lean
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix NumberField NumberField.IsCMField
open scoped NNReal NumberField.AdeleRing

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

local notation "m" => (2 ^ D.e : ℕ)
local notation "E" => P.hostField (22 * D.e)

/-- The index type of the lower space `Y_j`: the definite block and the string of
`lowerChainGram`. -/
abbrev LowerChainIndex (j : ℕ) : Type :=
  Fin (D.lowerChainDefiniteRank j) ⊕ Fin (D.lowerChainStringLength j)

/-- The signs of the lower space `Y_j`: `-1` on the first `⌊(m - j) / 2⌋` string coordinates
and `+1` elsewhere. -/
def lowerChainSign (j : ℕ) : D.LowerChainIndex j → ℤˣ :=
  Sum.elim 1 fun i ↦ if (i : ℕ) < (m - j) / 2 then -1 else 1

/-- The signs of `Y_j` are `+1` on the definite block. -/
@[simp]
theorem lowerChainSign_inl (j : ℕ) (i : Fin (D.lowerChainDefiniteRank j)) :
    D.lowerChainSign j (.inl i) = 1 := (rfl)

/-- The signs of `Y_j` on the string: `-1` on its first `⌊(m - j) / 2⌋` coordinates. -/
@[simp]
theorem lowerChainSign_inr (j : ℕ) (i : Fin (D.lowerChainStringLength j)) :
    D.lowerChainSign j (.inr i) = if (i : ℕ) < (m - j) / 2 then -1 else 1 := (rfl)

/-- The lower space `Y_j` has exactly `⌊(m - j) / 2⌋` signs `-1`. -/
theorem card_lowerChainSign_eq_neg_one (j : ℕ) :
    (Finset.univ.filter fun i ↦ D.lowerChainSign j i = -1).card = (m - j) / 2 := by
  have hle : (m - j) / 2 ≤ D.lowerChainStringLength j := by
    rw [lowerChainStringLength_def]
    omega
  have hne : (1 : ℤˣ) ≠ -1 := by decide
  have hfilter : (Finset.univ.filter fun i ↦ D.lowerChainSign j i = -1) =
      (Finset.univ.filter fun i : Fin (D.lowerChainStringLength j) ↦ (i : ℕ) < (m - j) / 2).map
        Function.Embedding.inr := by
    ext (i | i) <;> simp [hne, ite_eq_left_iff]
  rw [hfilter, Finset.card_map, Fin.card_filter_val_lt]
  omega

/-- From the terminal stage on, all signs of `Y_j` are `+1`. -/
theorem lowerChainSign_eq_one_of_le {j : ℕ} (hj : m ≤ j) : D.lowerChainSign j = 1 := by
  ext (i | i)
  · rfl
  · simp [Nat.sub_eq_zero_of_le hj]

/-- The definite block of `Y_j` is nonempty: its rank is positive. -/
theorem lowerChainDefiniteRank_pos (j : ℕ) : 0 < D.lowerChainDefiniteRank j := by
  have := D.chainLength_le_rank
  by_cases hj : j < m
  · rw [D.lowerChainDefiniteRank_of_lt hj]
    omega
  · rw [D.lowerChainDefiniteRank_of_le (not_lt.mp hj)]
    positivity

/-- The definite block of `Y_j` with its last coordinate split off. -/
def lowerChainDefiniteEquiv (j : ℕ) :
    Fin (D.lowerChainDefiniteRank j) ≃ Fin (D.lowerChainDefiniteRank j - 1) ⊕ Unit :=
  (finCongr (Nat.sub_add_cancel (D.lowerChainDefiniteRank_pos j)).symm).trans
    (finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) (Equiv.equivPUnit _)))

/-- The index of `Y_j` with the last coordinate of the definite block split off, in the layout
of `gradedGluedBasis`. -/
def lowerChainGluedEquiv (j : ℕ) :
    D.LowerChainIndex j ≃
      (Fin (D.lowerChainDefiniteRank j - 1) ⊕ Unit) ⊕ Fin (D.lowerChainStringLength j) :=
  Equiv.sumCongr (D.lowerChainDefiniteEquiv j) (Equiv.refl _)

/-- The Gram matrix of `Y_j` is the graded Gram matrix in the layout of `gradedGluedBasis`. -/
theorem lowerChainGram_eq_submatrix (R : Type*) [AddGroupWithOne R] (j : ℕ) :
    D.lowerChainGram R j =
      (gradedGram _ (D.lowerChainStringLength j) (D.N : R)).submatrix
        (D.lowerChainGluedEquiv j) (D.lowerChainGluedEquiv j) := by
  ext (i | i) (k | k) <;>
    simp [lowerChainGram_def, gradedGram_eq_fromBlocks, lowerChainGluedEquiv, Matrix.one_apply,
      (D.lowerChainDefiniteEquiv j).apply_eq_iff_eq]

variable [IsCMField (P.hostField (22 * D.e))]

/-- The **glued lattice basis** of `Y_j`: `gradedGluedBasis` with the chain scale `u_j`, the chain
idele `a` of the Weil data `W` and the level idele `π_N`, read on the index of `Y_j`. -/
noncomputable def lowerChainBasis (W : WeilData (P.hostCMType (22 * D.e))) (j : ℕ) :
    Matrix (D.LowerChainIndex j) (D.LowerChainIndex j) 𝔸ᶠ[E] :=
  (gradedGluedBasis _ _ (D.chainScale W j) (D.chainIdele W) D.levelIdele).submatrix
    (D.lowerChainGluedEquiv j) (D.lowerChainGluedEquiv j)

/-- The glued lattice basis is invertible. -/
theorem isUnit_lowerChainBasis (W : WeilData (P.hostCMType (22 * D.e))) (j : ℕ) :
    IsUnit (D.lowerChainBasis W j) :=
  (isUnit_submatrix_equiv _ _).2 (isUnit_gradedGluedBasis _ _ _)

/-- In the glued lattice basis, the Gram matrix of `Y_j` is the glued Gram matrix, which is
defined over the integral finite adeles. -/
theorem conjTranspose_lowerChainBasis_mul_lowerChainGram_mul
    (W : WeilData (P.hostCMType (22 * D.e))) (j : ℕ) :
    (D.lowerChainBasis W j)ᴴ * D.lowerChainGram 𝔸ᶠ[E] j * D.lowerChainBasis W j =
      ((gradedGluedGram _ _ (D.N : integralAdeles (𝓞 E) E)).submatrix
        (D.lowerChainGluedEquiv j) (D.lowerChainGluedEquiv j)).map
          (integralAdeles (𝓞 E) E).val := by
  rw [lowerChainBasis, lowerChainGram_eq_submatrix, conjTranspose_submatrix,
    submatrix_mul_equiv, submatrix_mul_equiv,
    conjTranspose_gradedGluedBasis_mul_gradedGram_mul D.levelIdele_mul_star, ← submatrix_map]
  congr 1
  rw [show ((integralAdeles (𝓞 E) E).val : _ → 𝔸ᶠ[E]) =
    ⇑(integralAdeles (𝓞 E) E).val.toRingHom from rfl, gradedGluedGram_map]
  simp

variable {ζ₄ ζ₇ : P.hostField (22 * D.e)} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)

include h₄ h₇ in
/-- **Existence of the lower space.** There is a framed hermitian space with the signs of `Y_j`
and the Gram matrix `lowerChainGram` whose frame is `1` from the terminal stage on and, before
it, whose finite frame is the glued lattice basis times an integral matrix that reduces to `1`
at every auxiliary place. -/
theorem exists_lowerChainSpace (W : WeilData (P.hostCMType (22 * D.e))) (j : ℕ) :
    ∃ V : FramedHermitianSpace E (D.lowerChainSign j),
      V.gram = D.lowerChainGram E j ∧ (m ≤ j → V.frame = 1) ∧
      (j < m → ∃ k : GL (D.LowerChainIndex j) (integralAdeles (𝓞 E) E),
        integralGLResiduePi E _ (fun w : D.auxiliaryPrimePlaces ↦ w.val) k = 1 ∧
        (V.frame.2 : Matrix _ _ 𝔸ᶠ[E]) =
          D.lowerChainBasis W j * (k : Matrix _ _ _).map (integralAdeles (𝓞 E) E).val) := by
  by_cases hj : m ≤ j
  · -- From the terminal stage on, the Gram matrix and the signs are trivial.
    have hJ : D.lowerChainGram E j = 1 :=
      D.lowerChainGram_eq_one_of_le E ((Nat.sub_le _ _).trans hj)
    have hs := D.lowerChainSign_eq_one_of_le hj
    refine ⟨⟨D.lowerChainGram E j, 1, ?_, ?_⟩, rfl, fun _ ↦ rfl, fun h ↦ absurd hj h.not_ge⟩
    · simp [hJ, hs]
    · simp [hJ]
  replace hj : j < m := not_le.mp hj
  -- At the infinite places, the frame of the lower space with the signs of `Y_j`.
  obtain ⟨y, hy⟩ := D.exists_star_mul_lowerChainGram_mul_eq_diagonal_sign j
    (D.card_lowerChainSign_eq_neg_one j)
  -- At the finite places, the glued Gram matrix is unimodular over `Ô`, so it has an orthonormal
  -- frame trivial at the auxiliary places.
  set b := (gradedGluedGram _ _ (D.N : integralAdeles (𝓞 E) E)).submatrix
    (D.lowerChainGluedEquiv j) (D.lowerChainGluedEquiv j)
  have hb : b.IsHermitian :=
    (isHermitian_gradedGluedGram (by simp)).submatrix _
  have hdet : IsUnit b.det := by
    rw [det_submatrix_equiv_self]
    exact isUnit_det_gradedGluedGram _
  obtain ⟨k, hk, hred⟩ := hb.exists_conjTranspose_mul_mul_eq_one_and_integralGLResiduePi_eq_one
    h₄ h₇ hdet (w := fun w : D.auxiliaryPrimePlaces ↦ w.val) fun v w h ↦
      D.conjPlace_notMem_auxiliaryPrimePlaces v.property (h ▸ w.property)
  set F := D.lowerChainBasis W j * (k : Matrix _ _ _).map (integralAdeles (𝓞 E) E).val
  have hF : star F * (D.lowerChainGram E j).map (algebraMap E 𝔸ᶠ[E]) * F = 1 := by
    have hk' := congrArg (Matrix.map · (integralAdeles (𝓞 E) E).val) hk
    simp only [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at hk'
    rw [← hk', lowerChainGram_map, star_eq_conjTranspose, conjTranspose_mul, Matrix.mul_assoc,
      Matrix.mul_assoc, ← Matrix.mul_assoc _ (D.lowerChainGram _ j), ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (D.lowerChainBasis W j),
      conjTranspose_lowerChainBasis_mul_lowerChainGram_mul, conjTranspose_map]
    exact fun _ ↦ rfl
  have hFu : IsUnit F := IsUnit.of_mul_eq_one_right _ hF
  exact ⟨⟨D.lowerChainGram E j, (y, hFu.unit), hy, hF⟩, rfl,
    fun h ↦ absurd h hj.not_ge, fun _ ↦ ⟨k, hred, rfl⟩⟩

/-- **The lower space `Y_j`** of the theta chain, with the Weil data `W`: the framed hermitian
space with Gram matrix `lowerChainGram` chosen in `exists_lowerChainSpace`. Its properties are
`gram_spaceY`, `frame_spaceY_of_le` and `exists_spaceY_frame_snd_eq`. -/
noncomputable def spaceY (W : WeilData (P.hostCMType (22 * D.e))) (j : ℕ) :
    FramedHermitianSpace E (D.lowerChainSign j) :=
  (D.exists_lowerChainSpace h₄ h₇ W j).choose

/-- The Gram matrix of `Y_j` is `lowerChainGram`. -/
theorem gram_spaceY (W : WeilData (P.hostCMType (22 * D.e))) (j : ℕ) :
    (D.spaceY h₄ h₇ W j).gram = D.lowerChainGram E j :=
  (D.exists_lowerChainSpace h₄ h₇ W j).choose_spec.1

/-- From the terminal stage on, `Y_j` is the standard definite space: its frame is `1`. -/
theorem frame_spaceY_of_le (W : WeilData (P.hostCMType (22 * D.e))) {j : ℕ} (hj : m ≤ j) :
    (D.spaceY h₄ h₇ W j).frame = 1 :=
  (D.exists_lowerChainSpace h₄ h₇ W j).choose_spec.2.1 hj

/-- Before the terminal stage, the finite frame of `Y_j` is the glued lattice basis times an
integral matrix that reduces to `1` at every auxiliary place. -/
theorem exists_spaceY_frame_snd_eq (W : WeilData (P.hostCMType (22 * D.e))) {j : ℕ}
    (hj : j < m) :
    ∃ k : GL (D.LowerChainIndex j) (integralAdeles (𝓞 E) E),
      integralGLResiduePi E _ (fun w : D.auxiliaryPrimePlaces ↦ w.val) k = 1 ∧
      ((D.spaceY h₄ h₇ W j).frame.2 : Matrix _ _ 𝔸ᶠ[E]) =
        D.lowerChainBasis W j * (k : Matrix _ _ _).map (integralAdeles (𝓞 E) E).val :=
  (D.exists_lowerChainSpace h₄ h₇ W j).choose_spec.2.2 hj

end TauCeti.OneSidedBound.AdmissibleData
