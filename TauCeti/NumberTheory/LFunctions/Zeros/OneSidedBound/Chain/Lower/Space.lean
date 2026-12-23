/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.GluedBasis
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.Signature
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Chain.Lower.Frame
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Chain.Lower.Idele
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Auxiliary.ReductionOrder
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.LevelPrime.Idele
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.GluedFrame

/-!
# The lower spaces of the theta chain

At stage `j` the lower space `Y_j` has the Gram matrix `lowerChainGram`: the identity on a
definite block and a string of length `m - 1 - j` whose reversed pairs are hyperbolic and whose
middle vector, if any, has norm `-N`. Its signs are `+1` on the definite block and
`gradedStringSign` on the string, so `-1` on the first `⌊(m - j) / 2⌋` string coordinates. This
file equips `Y_j` with an adelic frame:

* at the infinite places, the frame of `exists_star_mul_lowerChainGram_mul_eq_diagonal_sign`;
* at the finite places, before the terminal stage, the glued basis `gradedGluedBasis` with the
  chain scale, the chain idele and the level idele, corrected by an integral matrix that is
  trivial at the auxiliary places (`exists_conjTranspose_mul_gradedGram_mul_eq_one_and_
  integralGLResiduePi_eq_one`), so that the lattice of `Y_j` is unimodular;
* from the terminal stage on, the space is the standard one, with frame `1`; there the glued
  basis is already `1` (`lowerChainBasis_eq_one_of_le`).

The Weil data `W` (through its idele `α`) is a parameter, not a canonical choice.

## Main definitions

* `TauCeti.OneSidedBound.AdmissibleData.lowerChainSign`: the signs of `Y_j`.
* `TauCeti.OneSidedBound.AdmissibleData.lowerChainBasis`: the glued lattice basis of `Y_j`.
* `TauCeti.OneSidedBound.AdmissibleData.lowerChainSpace`: the framed hermitian space `Y_j`.

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.gram_lowerChainSpace`: its Gram matrix is
  `lowerChainGram`.
* `TauCeti.OneSidedBound.AdmissibleData.frame_lowerChainSpace_of_le`: from the terminal stage on,
  its frame is `1`.
* `TauCeti.OneSidedBound.AdmissibleData.exists_frame_snd_lowerChainSpace_eq`: its finite frame is
  the glued basis times an integral matrix trivial at the auxiliary places.
* `TauCeti.OneSidedBound.AdmissibleData.mem_lattice_lowerChainSpace_iff`: its lattice is the set
  of vectors with integral coordinates in the glued basis.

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

/-- The signs of the lower space `Y_j`: `+1` on the definite block and `gradedStringSign` on the
string, that is `-1` on its first `⌊(m - j) / 2⌋` coordinates. -/
def lowerChainSign (j : ℕ) : D.LowerChainIndex j → ℤˣ :=
  Sum.elim 1 (gradedStringSign (D.lowerChainStringLength j))

/-- The signs of `Y_j` are `+1` on the definite block. -/
@[simp]
theorem lowerChainSign_inl (j : ℕ) (i : Fin (D.lowerChainDefiniteRank j)) :
    D.lowerChainSign j (.inl i) = 1 := (rfl)

/-- The signs of `Y_j` on the string are `gradedStringSign`. -/
@[simp]
theorem lowerChainSign_inr (j : ℕ) (i : Fin (D.lowerChainStringLength j)) :
    D.lowerChainSign j (.inr i) = gradedStringSign _ i := (rfl)

/-- The lower space `Y_j` has exactly `⌊(m - j) / 2⌋` signs `-1`. -/
theorem card_filter_lowerChainSign_eq_neg_one (j : ℕ) :
    (Finset.univ.filter fun i ↦ D.lowerChainSign j i = -1).card = (m - j) / 2 := by
  refine (card_filter_sumElim_gradedStringSign_eq_neg_one _ _).trans ?_
  rw [lowerChainStringLength_def]
  omega

/-- From the penultimate stage on, all signs of `Y_j` are `+1`: the string is empty. -/
theorem lowerChainSign_eq_one_of_le {j : ℕ} (hj : m - 1 ≤ j) : D.lowerChainSign j = 1 := by
  ext (i | i)
  · rfl
  · exact (Fin.cast (D.lowerChainStringLength_eq_zero_iff.mpr hj) i).elim0

/-- The definite block of `Y_j` with its last coordinate split off. -/
def lowerChainDefiniteEquiv (j : ℕ) :
    Fin (D.lowerChainDefiniteRank j) ≃ Fin (D.lowerChainDefiniteRank j - 1) ⊕ Unit :=
  (finCongr (Nat.sub_add_cancel (D.lowerChainDefiniteRank_pos j)).symm).trans
    (finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) (Equiv.equivPUnit _)))

/-- The first coordinates of the definite block are kept. -/
@[simp]
theorem lowerChainDefiniteEquiv_symm_inl (j : ℕ) (i : Fin (D.lowerChainDefiniteRank j - 1)) :
    (D.lowerChainDefiniteEquiv j).symm (.inl i) = Fin.castLE (Nat.sub_le _ _) i :=
  Fin.ext (rfl)

/-- The split-off coordinate is the last one of the definite block. -/
@[simp]
theorem lowerChainDefiniteEquiv_symm_inr (j : ℕ) :
    (D.lowerChainDefiniteEquiv j).symm (.inr ()) =
      ⟨D.lowerChainDefiniteRank j - 1, Nat.sub_lt (D.lowerChainDefiniteRank_pos j) one_pos⟩ :=
  Fin.ext (rfl)

/-- `lowerChainDefiniteEquiv` keeps the first coordinates of the definite block. -/
@[simp]
theorem lowerChainDefiniteEquiv_castLE (j : ℕ) (i : Fin (D.lowerChainDefiniteRank j - 1)) :
    D.lowerChainDefiniteEquiv j (Fin.castLE (Nat.sub_le _ _) i) = .inl i := by
  rw [← lowerChainDefiniteEquiv_symm_inl, Equiv.apply_symm_apply]

/-- `lowerChainDefiniteEquiv` splits off the last coordinate of the definite block. -/
@[simp]
theorem lowerChainDefiniteEquiv_last (j : ℕ) :
    D.lowerChainDefiniteEquiv j
        ⟨D.lowerChainDefiniteRank j - 1, Nat.sub_lt (D.lowerChainDefiniteRank_pos j) one_pos⟩ =
      .inr () := by
  rw [← lowerChainDefiniteEquiv_symm_inr, Equiv.apply_symm_apply]

/-- The index of `Y_j` with the last coordinate of the definite block split off, in the layout
of `gradedGluedBasis`. -/
def lowerChainGluedEquiv (j : ℕ) :
    D.LowerChainIndex j ≃
      (Fin (D.lowerChainDefiniteRank j - 1) ⊕ Unit) ⊕ Fin (D.lowerChainStringLength j) :=
  Equiv.sumCongr (D.lowerChainDefiniteEquiv j) (Equiv.refl _)

/-- On the definite block, `lowerChainGluedEquiv` is `lowerChainDefiniteEquiv`. -/
@[simp]
theorem lowerChainGluedEquiv_inl (j : ℕ) (i : Fin (D.lowerChainDefiniteRank j)) :
    D.lowerChainGluedEquiv j (.inl i) = .inl (D.lowerChainDefiniteEquiv j i) := (rfl)

/-- On the string, `lowerChainGluedEquiv` is the identity. -/
@[simp]
theorem lowerChainGluedEquiv_inr (j : ℕ) (i : Fin (D.lowerChainStringLength j)) :
    D.lowerChainGluedEquiv j (.inr i) = .inr i := (rfl)

/-- On the definite block, the inverse of `lowerChainGluedEquiv` is the inverse of
`lowerChainDefiniteEquiv`. -/
@[simp]
theorem lowerChainGluedEquiv_symm_inl (j : ℕ) (a : Fin (D.lowerChainDefiniteRank j - 1) ⊕ Unit) :
    (D.lowerChainGluedEquiv j).symm (.inl a) = .inl ((D.lowerChainDefiniteEquiv j).symm a) :=
  (rfl)

/-- On the string, the inverse of `lowerChainGluedEquiv` is the identity. -/
@[simp]
theorem lowerChainGluedEquiv_symm_inr (j : ℕ) (i : Fin (D.lowerChainStringLength j)) :
    (D.lowerChainGluedEquiv j).symm (.inr i) = .inr i := (rfl)

/-- The Gram matrix of `Y_j` is the graded Gram matrix in the layout of `gradedGluedBasis`. -/
theorem lowerChainGram_eq_submatrix (R : Type*) [AddGroupWithOne R] (j : ℕ) :
    D.lowerChainGram R j =
      (gradedGram _ (D.lowerChainStringLength j) (D.N : R)).submatrix
        (D.lowerChainGluedEquiv j) (D.lowerChainGluedEquiv j) := by
  rw [lowerChainGram_def, lowerChainGluedEquiv, gradedGram_submatrix_sumCongr]

/-- The **glued lattice basis** of `Y_j`: `gradedGluedBasis` with the chain scale `u_j`, the chain
idele `a` of the Weil data `W` and the level idele `π_N`, read on the index of `Y_j`. -/
noncomputable def lowerChainBasis (W : WeilData (P.hostCMType (22 * D.e))) (j : ℕ) :
    Matrix (D.LowerChainIndex j) (D.LowerChainIndex j) 𝔸ᶠ[E] :=
  (gradedGluedBasis _ _ (D.chainScale W j) (D.chainIdele W) D.levelIdele).submatrix
    (D.lowerChainGluedEquiv j) (D.lowerChainGluedEquiv j)

/-- The glued lattice basis of `Y_j` is `gradedGluedBasis` read along `lowerChainGluedEquiv`. -/
theorem lowerChainBasis_def (W : WeilData (P.hostCMType (22 * D.e))) (j : ℕ) :
    D.lowerChainBasis W j =
      (gradedGluedBasis _ _ (D.chainScale W j) (D.chainIdele W) D.levelIdele).submatrix
        (D.lowerChainGluedEquiv j) (D.lowerChainGluedEquiv j) := (rfl)

/-- The glued lattice basis is invertible. -/
theorem isUnit_lowerChainBasis (W : WeilData (P.hostCMType (22 * D.e))) (j : ℕ) :
    IsUnit (D.lowerChainBasis W j) :=
  (isUnit_submatrix_equiv _ _).2 (isUnit_gradedGluedBasis _ _ _)

/-- From the penultimate stage on, the string is empty and the glued lattice basis of `Y_j` is
`1`. -/
theorem lowerChainBasis_eq_one_of_le (W : WeilData (P.hostCMType (22 * D.e))) {j : ℕ}
    (hj : m - 1 ≤ j) : D.lowerChainBasis W j = 1 := by
  have h0 := D.lowerChainStringLength_eq_zero_iff.mpr hj
  have hs : Even (D.lowerChainStringLength j) := ⟨0, by rw [h0]⟩
  ext (i | i) (k | k)
  · simp [lowerChainBasis_def, gradedGluedBasis_of_even hs, gradedGluedEvenEquiv_apply,
      Matrix.one_apply, diagonal_apply, (D.lowerChainDefiniteEquiv j).apply_eq_iff_eq]
  all_goals first
    | exact (Fin.cast h0 i).elim0
    | exact (Fin.cast h0 k).elim0

/-- **Existence of the lower space.** There is a framed hermitian space with the signs of `Y_j`
and the Gram matrix `lowerChainGram` whose frame is `1` from the terminal stage on, and whose
finite frame is the glued lattice basis times an integral matrix that reduces to `1` at every
auxiliary place (the matrix `1` from the terminal stage on). -/
private theorem exists_framedHermitianSpace_gram_eq_lowerChainGram
    (W : WeilData (P.hostCMType (22 * D.e))) (j : ℕ) :
    ∃ V : FramedHermitianSpace E (D.lowerChainSign j),
      V.gram = D.lowerChainGram E j ∧ (m ≤ j → V.frame = 1) ∧
      ∃ k : GL ((Fin (D.lowerChainDefiniteRank j - 1) ⊕ Unit) ⊕
          Fin (D.lowerChainStringLength j)) (integralAdeles (𝓞 E) E),
        integralGLResiduePi E _ (fun w : D.auxiliaryPrimePlaces ↦ w.val) k = 1 ∧
        (V.frame.2 : Matrix _ _ 𝔸ᶠ[E]) = D.lowerChainBasis W j *
          (integralGL E _ k : Matrix _ _ 𝔸ᶠ[E]).submatrix
            (D.lowerChainGluedEquiv j) (D.lowerChainGluedEquiv j) := by
  by_cases hj : m ≤ j
  · -- From the terminal stage on, the Gram matrix and the signs are trivial.
    have hJ : D.lowerChainGram E j = 1 :=
      D.lowerChainGram_eq_one_of_le E ((Nat.sub_le _ _).trans hj)
    have hs := D.lowerChainSign_eq_one_of_le ((Nat.sub_le _ _).trans hj)
    refine ⟨⟨D.lowerChainGram E j, 1, ?_, ?_⟩, rfl, fun _ ↦ rfl, 1, map_one _, ?_⟩
    · simp [hJ, hs]
    · simp [hJ]
    · simp [D.lowerChainBasis_eq_one_of_le W ((Nat.sub_le _ _).trans hj)]
  replace hj : j < m := not_le.mp hj
  -- At the infinite places, the frame of the lower space with the signs of `Y_j`.
  obtain ⟨y, hy⟩ := D.exists_star_mul_lowerChainGram_mul_eq_diagonal_sign j
    (D.card_filter_lowerChainSign_eq_neg_one j)
  -- At the finite places, the glued basis corrected by an integral matrix trivial at the
  -- auxiliary places is an orthonormal frame of the graded Gram matrix.
  obtain ⟨ζ₄, h₄⟩ := P.exists_isPrimitiveRoot_hostField (22 * D.e)
    ((by norm_num : 4 ∣ 5040).trans (P.five_thousand_forty_dvd_q₁ _))
  obtain ⟨ζ₇, h₇⟩ := P.exists_isPrimitiveRoot_hostField (22 * D.e)
    ((by norm_num : 7 ∣ 5040).trans (P.five_thousand_forty_dvd_q₁ _))
  have hπ : (D.levelIdele : 𝔸ᶠ[E]) * star (D.levelIdele : 𝔸ᶠ[E]) =
      ((D.N : integralAdeles (𝓞 E) E) : 𝔸ᶠ[E]) := by
    rw [D.levelIdele_mul_star]
    norm_cast
  obtain ⟨k, hk, hred⟩ :=
    exists_conjTranspose_mul_gradedGram_mul_eq_one_and_integralGLResiduePi_eq_one
      (Fin (D.lowerChainDefiniteRank j - 1)) (D.lowerChainStringLength j) h₄ h₇ hπ
      (D.chainScale W j) (D.chainIdele W) (w := fun w : D.auxiliaryPrimePlaces ↦ w.val)
      fun v w h ↦ D.conjPlace_notMem_auxiliaryPrimePlaces v.property (h ▸ w.property)
  set F := D.lowerChainBasis W j * (integralGL E _ k : Matrix _ _ 𝔸ᶠ[E]).submatrix
    (D.lowerChainGluedEquiv j) (D.lowerChainGluedEquiv j)
  have hF : star F * (D.lowerChainGram E j).map (algebraMap E 𝔸ᶠ[E]) * F = 1 := by
    simp only [F, lowerChainBasis_def, submatrix_mul_equiv, star_eq_conjTranspose,
      conjTranspose_submatrix, lowerChainGram_map, D.lowerChainGram_eq_submatrix 𝔸ᶠ[E] j]
    simpa using congrArg (submatrix · (D.lowerChainGluedEquiv j) (D.lowerChainGluedEquiv j)) hk
  have hFu : IsUnit F := IsUnit.of_mul_eq_one_right _ hF
  exact ⟨⟨D.lowerChainGram E j, (y, hFu.unit), hy, hF⟩, rfl,
    fun h ↦ absurd h hj.not_ge, k, hred, rfl⟩

/-- **The lower space `Y_j`** of the theta chain, with the Weil data `W`: a framed hermitian space
with Gram matrix `lowerChainGram`, standard from the terminal stage on. Its finite frame is the
glued lattice basis times some matrix of `GL_n(Ô)` that reduces to `1` at every auxiliary place.
The frame is a choice, so only the properties `gram_lowerChainSpace`,
`frame_lowerChainSpace_of_le` and `exists_frame_snd_lowerChainSpace_eq` should be used. -/
noncomputable def lowerChainSpace (W : WeilData (P.hostCMType (22 * D.e))) (j : ℕ) :
    FramedHermitianSpace E (D.lowerChainSign j) :=
  (D.exists_framedHermitianSpace_gram_eq_lowerChainGram W j).choose

/-- The Gram matrix of `Y_j` is `lowerChainGram`. -/
@[simp]
theorem gram_lowerChainSpace (W : WeilData (P.hostCMType (22 * D.e))) (j : ℕ) :
    (D.lowerChainSpace W j).gram = D.lowerChainGram E j :=
  (D.exists_framedHermitianSpace_gram_eq_lowerChainGram W j).choose_spec.1

/-- From the terminal stage on, `Y_j` is the standard definite space: its frame is `1`. -/
@[simp]
theorem frame_lowerChainSpace_of_le (W : WeilData (P.hostCMType (22 * D.e))) {j : ℕ}
    (hj : m ≤ j) : (D.lowerChainSpace W j).frame = 1 :=
  (D.exists_framedHermitianSpace_gram_eq_lowerChainGram W j).choose_spec.2.1 hj

/-- The finite frame of `Y_j` is the glued lattice basis times an integral matrix, in the layout
of `gradedGluedBasis`, that reduces to `1` at every auxiliary place. -/
theorem exists_frame_snd_lowerChainSpace_eq (W : WeilData (P.hostCMType (22 * D.e))) (j : ℕ) :
    ∃ k : GL ((Fin (D.lowerChainDefiniteRank j - 1) ⊕ Unit) ⊕
        Fin (D.lowerChainStringLength j)) (integralAdeles (𝓞 E) E),
      integralGLResiduePi E _ (fun w : D.auxiliaryPrimePlaces ↦ w.val) k = 1 ∧
      ((D.lowerChainSpace W j).frame.2 : Matrix _ _ 𝔸ᶠ[E]) = D.lowerChainBasis W j *
        (integralGL E _ k : Matrix _ _ 𝔸ᶠ[E]).submatrix
          (D.lowerChainGluedEquiv j) (D.lowerChainGluedEquiv j) :=
  (D.exists_framedHermitianSpace_gram_eq_lowerChainGram W j).choose_spec.2.2

/-- The lattice of `Y_j` consists of the vectors whose coordinates in the glued lattice basis are
integral. -/
theorem mem_lattice_lowerChainSpace_iff (W : WeilData (P.hostCMType (22 * D.e))) (j : ℕ)
    {y : D.LowerChainIndex j → E} :
    y ∈ (D.lowerChainSpace W j).lattice ↔
      ∀ i, ((D.lowerChainBasis W j)⁻¹ *ᵥ (algebraMap E 𝔸ᶠ[E] ∘ y)) i ∈
        integralAdeles (𝓞 E) E := by
  obtain ⟨k, -, hk⟩ := D.exists_frame_snd_lowerChainSpace_eq W j
  -- The integral matrix read on the index of `Y_j` is again integral.
  refine FramedHermitianSpace.mem_lattice_iff_of_frame_snd_eq_mul _
    ⟨GeneralLinearGroup.reindex _ (D.lowerChainGluedEquiv j).symm k, rfl⟩ (hk.trans ?_)
  congr 1
  ext a b
  simp [GeneralLinearGroup.reindex_apply, integralGL_apply]

end TauCeti.OneSidedBound.AdmissibleData
