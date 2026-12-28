/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ThetaLift.CriticalPair.Basic
public import TauCeti.NumberTheory.ModularForms.ThetaLift.DescentPair.Basic
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Tame
import TauCeti.GroupTheory.Index.Pi
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.FrameIndex
import TauCeti.NumberTheory.ModularForms.ThetaLift.DescentPair.Line
import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.AutomorphicOfTame

/-!
# Lift data from `U(1)` to a definite unitary group

Lift data `X` (`TauCeti.ThetaLift.LValueData`) over a CM field `E` with CM type `Φ` and target
rank `n > 1` consist of

* disjoint finite sets of chosen places `C` and twist places `Q`, none conjugate to itself or to
  another;
* row lengths `ρ(τ) ≥ 0` at the infinite places `τ`;
* an automorphic character `μ` of the norm-one ideles of weight `-(ρ(τ) + ⌊n/2⌋)` with tame part
  `(ψ_w)` supported on `C ∪ Q`.

The attached descent pair `X.descentPair` (`TauCeti.ThetaLift.LValueData.descentPair`) lifts from
the standard positive definite line `U(1)` to the standard definite space `V = I_n`, with a
one-row weight of length `ρ(τ)` at each `τ`; the parameter `0` on the line fits this pair
(`TauCeti.ThetaLift.LValueData.fitsParams_descentPair`).

The principal level `X.chosenLevel` of `U(1)` at the chosen places has index
`∏_{w ∈ C} (q_w - 1)` in the integral points (`TauCeti.ThetaLift.LValueData.relIndex_chosenLevel`),
and the level `X.descentPair.levelGroup` of `U(n)` has index
`(∏_{w ∈ C} (q_w ^ n - 1)) · ∏_{w ∈ Q} ∑_{j < n} q_w ^ j`
(`TauCeti.ThetaLift.LValueData.relIndex_levelGroup`). The product of local factors
`X.blockMeanSquare = (∏_{w ∈ C} q_w ^ (-n)) · ∏_{w ∈ Q} (q_w - 1) / q_w` — the value expected to be
the squared norm of the block datum of the rank-one theta-lift norm formula — combined with this
index and the omitted Euler factors `(1 - q_w ^ (-n))⁻¹` at `C ∪ Q` yields
`(∏_{w ∈ Q} q_w) ^ (n - 1)`
(`TauCeti.ThetaLift.LValueData.blockMeanSquare_mul_relIndex_mul_prod_eq_pow`).

Any critical pair `p = (ν, z)` on chosen places `C` together with a tame presentation and a
weight-zero tame character `ξ` on a set of twist places `Q` produces lift data
`LValueData.ofCriticalPair` of rank `2 z` and row lengths `c(τ) - z`, provided `C` and `Q` are
disjoint and their whole union `C ∪ Q` is conjugation-free (no place of `C ∪ Q` is conjugate to
itself or to another place of `C ∪ Q`). This is stronger than asking each of `C` and `Q` to be
conjugation-free on its own: it also forbids a twist place conjugate to a chosen place.

## Main definitions

* `TauCeti.ThetaLift.LValueData`: lift data from `U(1)` to `U(n)`.
* `TauCeti.ThetaLift.LValueData.descentPair`: the rank-one descent pair of `X`.
* `TauCeti.ThetaLift.LValueData.chosenLevel`: the principal level of `U(1)` at `X.chosen`.
* `TauCeti.ThetaLift.LValueData.blockMeanSquare`: the product of local factors expected to be the
  squared norm of the block datum.
* `TauCeti.ThetaLift.LValueData.ofCriticalPair`: the lift data of a twisted critical pair.

## Main results

* `TauCeti.ThetaLift.LValueData.fitsParams_descentPair`: the parameter `0` fits `X.descentPair`.
* `TauCeti.ThetaLift.LValueData.relIndex_chosenLevel`: the index `[K° : J_X]`.
* `TauCeti.ThetaLift.LValueData.relIndex_levelGroup`: the index `[K° : K_{O_X}]`.
* `TauCeti.ThetaLift.LValueData.blockMeanSquare_mul_relIndex_mul_prod_eq_pow`: cancellation of
  local factors into `N(Q) ^ (n - 1)`.

## Attribution

Adapted from `New.LValueData`, `New.LValueData.descentPair`, `New.LValueData.chosenLevel` and
`New.LValueData.fitsParams_descentPair` in `src/New/OneLift/HeckeValues/CharacterLift.lean`, and
from `New.Data.CriticalPair.lValueData`, `New.LValueData.stdLevelIndex_chosenLevel`,
`New.LValueData.relIndex_descentResidueLevel`, `New.LValueData.blockMeanSquare` and
`New.LValueData.blockMeanSquare_mul_relIndex_mul_prod_eq_pow` in
`src/New/OneLift/HeckeValues/CharacterLiftNorm.lean`, of
leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC). Here the level
places are finite sets and the target basis is `Fin n`, matching `TauCeti.ThetaLift.DescentPair`,
and the unit embedding sends `()` to `0 : Fin n`.
-/

public noncomputable section

open IsDedekindDomain Matrix NumberField TauCeti.GlobalNumberFields

namespace TauCeti.ThetaLift

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

local notation "E⁺" => maximalRealSubfield E
local notation "U" => MonoidHom.ker
  (ideleNormMap (maximalRealSubfield E) E : IdeleGroup (𝓞 E) E →* IdeleGroup (𝓞 E⁺) E⁺)

/-- Lift data from `U(1)` to the definite unitary group of rank `n > 1`: disjoint finite sets of
chosen and twist places, none conjugate to itself or to another; row lengths `rowLength τ` at the
infinite places; and an automorphic character `character` of the norm-one ideles of weight
`-(rowLength τ + ⌊n/2⌋)` with tame part `tamePart` on the level places. -/
@[ext]
structure LValueData (Φ : CMType E) (n : ℕ) where
  /-- The chosen places `C`. -/
  chosen : Finset (HeightOneSpectrum (𝓞 E))
  /-- The twist places `Q`. -/
  twist : Finset (HeightOneSpectrum (𝓞 E))
  /-- No place is both chosen and a twist place. -/
  disjoint : Disjoint chosen twist
  /-- The conjugate of a level place is not a level place. -/
  conjPlace_notMem (w : HeightOneSpectrum (𝓞 E)) :
    w ∈ chosen.disjUnion twist disjoint → w.conjPlace ∉ chosen.disjUnion twist disjoint
  /-- The length of the single row of the weight at each infinite place. -/
  rowLength : InfinitePlace E → ℕ
  /-- The character of the norm-one ideles. -/
  character : U →ₜ* Circle
  /-- The character is trivial on the rational norm-one ideles. -/
  apply_principal (x : U) (hx : x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E) : character x = 1
  /-- The tame part of `character` at the level places. -/
  tamePart (w : chosen.disjUnion twist disjoint) :
    (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E))ˣ →* Circle
  /-- `character` has weight `-(rowLength τ + ⌊n/2⌋)` and tame part `tamePart`. -/
  hasWeightTamePart :
    Φ.HasWeightTamePart (fun τ ↦ -((rowLength τ + n / 2 : ℕ) : ℤ)) tamePart character
  /-- The target rank is at least `2`. -/
  one_lt_rank : 1 < n

namespace LValueData

section Basic

variable {Φ : CMType E} {n : ℕ} (X : LValueData Φ n)

/-! ### Level places and the attached descent pair -/

/-- The level places: the disjoint union of the chosen places and the twist places. -/
def levelPlaces : Finset (HeightOneSpectrum (𝓞 E)) := X.chosen.disjUnion X.twist X.disjoint

/-- The level places are `X.chosen.disjUnion X.twist X.disjoint`. -/
theorem levelPlaces_def : X.levelPlaces = X.chosen.disjUnion X.twist X.disjoint :=
  (rfl)

/-- A place is a level place iff it is chosen or a twist place. -/
@[simp]
theorem mem_levelPlaces {w : HeightOneSpectrum (𝓞 E)} :
    w ∈ X.levelPlaces ↔ w ∈ X.chosen ∨ w ∈ X.twist :=
  Finset.mem_disjUnion

/-- The conjugate of a level place is not a level place. -/
theorem conjPlace_notMem_levelPlaces {w : HeightOneSpectrum (𝓞 E)} (hw : w ∈ X.levelPlaces) :
    w.conjPlace ∉ X.levelPlaces :=
  X.conjPlace_notMem w (X.levelPlaces_def ▸ hw)

/-- The descent pair attached to `X`: the source `W` is the standard positive definite line
`U(1)`, embedded as coordinate `0` of `V = I_n`, the weight has `X.rowLength τ` columns of height
`1` at each infinite place `τ` and `k⁻ = 0`, and the character is `X.character`. -/
@[expose] def descentPair : DescentPair Φ Unit n where
  chosen := X.chosen
  twist := X.twist
  disjoint := X.disjoint
  conjPlace_notMem := X.conjPlace_notMem
  signs := 1
  space := FramedHermitianSpace.standard E Unit
  numbering := 0
  embedding := ⟨fun _ ↦ ⟨0, Nat.zero_lt_of_lt X.one_lt_rank⟩, fun _ _ _ ↦ rfl⟩
  card_lt := by simpa using X.one_lt_rank
  colsPlus τ := Pi.single 1 (X.rowLength τ)
  colsMinus := 0
  colsPlus_eq_zero_of_notMem τ i hi := by
    have h1 : i ≠ 1 := fun h ↦ hi ⟨by omega, by have := X.one_lt_rank; omega⟩
    exact Pi.single_eq_of_ne h1 _
  colsMinus_eq_zero_of_notMem _ _ _ := rfl
  character := X.character
  apply_principal := X.apply_principal
  weight τ := -((X.rowLength τ + n / 2 : ℕ) : ℤ)
  tamePart := X.tamePart
  hasWeightTamePart := X.hasWeightTamePart

@[simp] theorem descentPair_chosen : X.descentPair.chosen = X.chosen := (rfl)
@[simp] theorem descentPair_twist : X.descentPair.twist = X.twist := (rfl)
@[simp] theorem descentPair_levelPlaces : X.descentPair.levelPlaces = X.levelPlaces := by
  rw [DescentPair.levelPlaces_def, levelPlaces_def]
  rfl
@[simp] theorem descentPair_signs : X.descentPair.signs = 1 := (rfl)
@[simp] theorem descentPair_space :
    X.descentPair.space = FramedHermitianSpace.standard E Unit := (rfl)
@[simp] theorem descentPair_numbering : X.descentPair.numbering = 0 := (rfl)
@[simp] theorem descentPair_embedding_apply (u : Unit) :
    X.descentPair.embedding u = ⟨0, Nat.zero_lt_of_lt X.one_lt_rank⟩ := (rfl)
@[simp] theorem descentPair_colsPlus (τ : InfinitePlace E) :
    X.descentPair.colsPlus τ = Pi.single 1 (X.rowLength τ) := (rfl)
@[simp] theorem descentPair_colsMinus : X.descentPair.colsMinus = 0 := (rfl)
@[simp] theorem descentPair_character : X.descentPair.character = X.character := (rfl)
@[simp] theorem descentPair_weight (τ : InfinitePlace E) :
    X.descentPair.weight τ = -((X.rowLength τ + n / 2 : ℕ) : ℤ) := (rfl)
@[simp] theorem descentPair_tamePart : X.descentPair.tamePart = X.tamePart := (rfl)

/-- The source line of `X.descentPair` is positive definite, so `negCount = 0`. -/
@[simp]
theorem descentPair_negCount : X.descentPair.negCount = 0 := by
  rw [DescentPair.negCount_def, Fintype.card_eq_zero_iff]
  exact ⟨fun c ↦ by simpa using c.property⟩

/-- The determinant weight of `X.descentPair` vanishes since `colsMinus = 0`. -/
@[simp]
theorem descentPair_detWeight (τ : InfinitePlace E) : X.descentPair.detWeight τ = 0 := by
  simp [DescentPair.detWeight_def]

/-- The column weight of `X.descentPair` at `τ` has `X.rowLength τ` columns of height `1` and no
columns of any other height. -/
@[simp]
theorem descentPair_columnWeight (τ : InfinitePlace E) (i : ℕ) :
    X.descentPair.columnWeight τ i = if i = 1 then X.rowLength τ else 0 := by
  simp [DescentPair.columnWeight_def, Pi.single_apply]

/-- The character `ν_W` of the source line of `X.descentPair` is trivial. -/
@[simp]
theorem descentPair_charW (D : WeilData Φ) : X.descentPair.charW D = 1 := by
  ext x
  simp

/-- The parameter `0` on the positive definite line fits `X.descentPair`. -/
theorem fitsParams_descentPair : X.descentPair.FitsParams 0 :=
  X.descentPair.fitsParams_zero (Fintype.card_unit) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun τ i hi ↦ by simp [Pi.single_eq_of_ne hi]) (fun _ _ ↦ rfl)
    (fun τ ↦ by simp)

/-! ### The principal level of `U(1)`, level indices, and the block mean square -/

/-- The principal level of `U(1)` at the chosen places: integral points reducing to `1` at every
place in `X.chosen`. -/
def chosenLevel : Subgroup (finiteAdelicUnitaryGroup E Unit) :=
  residueLevel E Unit (fun w : X.chosen ↦ w.val) ⊥

/-- `chosenLevel` is the residue level of `⊥` at `X.chosen`. -/
theorem chosenLevel_def :
    X.chosenLevel = residueLevel E Unit (fun w : X.chosen ↦ w.val) ⊥ :=
  (rfl)

/-- The index `[K° : J_X]` of the principal level of `U(1)` at the chosen places is
`∏_{w ∈ X.chosen} (q_w - 1)`, where `q_w = w.asIdeal.absNorm`. -/
theorem relIndex_chosenLevel :
    X.chosenLevel.relIndex (integralAdelicUnitaryGroup E Unit) =
      ∏ w ∈ X.chosen, (w.asIdeal.absNorm - 1) := by
  have hconj (i j : X.chosen) : i.val.conjPlace ≠ j.val := fun h ↦
    X.conjPlace_notMem_levelPlaces (X.mem_levelPlaces.mpr (.inl i.property))
      (h ▸ X.mem_levelPlaces.mpr (.inl j.property))
  rw [chosenLevel_def, relIndex_residueLevel Subtype.val_injective hconj, Subgroup.index_bot,
    Nat.card_pi, ← Finset.prod_coe_sort X.chosen]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  rw [Nat.card_congr (Units.mapEquiv (Matrix.uniqueRingEquiv (m := Unit)
      (A := IsLocalRing.ResidueField (w.val.adicCompletionIntegers E))).toMulEquiv).toEquiv,
    Nat.card_units, w.val.natCard_residueField_adicCompletionIntegers_eq_absNorm]

/-- The residue level group of `X.descentPair` is the product of the column-row fixing subgroup at
each chosen place and the coordinate parabolic `blockTriangularGroup` at each twist place. -/
theorem descentPair_residueLevelGroup_eq :
    X.descentPair.residueLevelGroup =
      Subgroup.pi Set.univ fun
        | .inl w => columnRowFixingSubgroup
            (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E))
            (Set.range X.descentPair.embedding) ∅
        | .inr w => blockTriangularGroup
            (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E))
            (descentLabel (Set.range X.descentPair.embedding)) := by
  classical
  ext h
  rw [DescentPair.residueLevelGroup, mem_columnFixingResidueSubgroup_iff, Subgroup.mem_pi]
  simp only [Set.mem_univ, true_implies, Sum.forall]
  exact Iff.rfl

/-- The index `[K° : K_{O_X}]` of the level of `X.descentPair` in the integral points of `U(n)`
has a factor `q_w ^ n - 1` at each chosen place and `∑_{j < n} q_w ^ j` at each twist place. -/
theorem relIndex_levelGroup :
    X.descentPair.levelGroup.relIndex (integralAdelicUnitaryGroup E (Fin n)) =
      (∏ w ∈ X.chosen, (w.asIdeal.absNorm ^ n - 1)) *
        ∏ w ∈ X.twist, ∑ j ∈ Finset.range n, w.asIdeal.absNorm ^ j := by
  classical
  have hconj (i j : X.descentPair.chosen ⊕ X.descentPair.twist) :
      (columnFixingPlaces X.descentPair.chosen X.descentPair.twist i).conjPlace ≠
        columnFixingPlaces X.descentPair.chosen X.descentPair.twist j :=
    fun h ↦ X.descentPair.conjPlace_notMem_levelPlaces
      (X.descentPair.columnFixingPlaces_mem_levelPlaces i)
      (h ▸ X.descentPair.columnFixingPlaces_mem_levelPlaces j)
  rw [DescentPair.levelGroup_eq_residueLevel,
    relIndex_residueLevel (columnFixingPlaces_injective X.descentPair.disjoint) hconj,
    X.descentPair_residueLevelGroup_eq, subgroup_index_pi_univ, Fintype.prod_sum_type]
  dsimp only
  rw [← Finset.prod_coe_sort X.chosen, ← Finset.prod_coe_sort X.twist]
  have hrange : Set.range X.descentPair.embedding = {⟨0, Nat.zero_lt_of_lt X.one_lt_rank⟩} := by
    ext i
    simp [eq_comm]
  congr 1
  · refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [hrange]
    refine Eq.trans (congrArg Subgroup.index ?_)
      ((index_columnRowFixingSubgroup_singleton_empty (ι := Fin n)
          (D := IsLocalRing.ResidueField (w.val.adicCompletionIntegers E))
          ⟨0, Nat.zero_lt_of_lt X.one_lt_rank⟩).trans (by
        rw [Fintype.card_fin, w.val.natCard_residueField_adicCompletionIntegers_eq_absNorm]))
    ext g
    simp [mem_columnRowFixingSubgroup_iff]
  · refine Finset.prod_congr rfl fun w _ ↦ ?_
    have hlabel : descentLabel (Set.range X.descentPair.embedding) =
        fun i : Fin n ↦ decide (i = ⟨0, Nat.zero_lt_of_lt X.one_lt_rank⟩) := by
      funext i
      rw [Bool.eq_iff_iff, descentLabel_eq_true_iff, decide_eq_true_iff, hrange,
        Set.mem_singleton_iff]
    rw [hlabel]
    refine Eq.trans (congrArg Subgroup.index ?_)
      ((index_blockTriangularGroup_singleton_eq_geom_sum (n := Fin n)
          (k := IsLocalRing.ResidueField (w.val.adicCompletionIntegers E))
          ⟨0, Nat.zero_lt_of_lt X.one_lt_rank⟩).trans (by
        rw [Fintype.card_fin, w.val.natCard_residueField_adicCompletionIntegers_eq_absNorm]))
    ext g
    simp [mem_blockTriangularGroup_iff]

/-- The product of local factors expected to be the squared norm of the block datum of `X`:
`q_w ^ (-n)` at each chosen place and `(q_w - 1) / q_w` at each twist place. This is a product of
local factors, not a norm proved to equal them; `blockMeanSquare_mul_relIndex_mul_prod_eq_pow`
records the cancellation these factors satisfy. -/
def blockMeanSquare : ℂ :=
  (∏ w ∈ X.chosen, ((w.asIdeal.absNorm : ℂ) ^ n)⁻¹) *
    ∏ w ∈ X.twist, (((w.asIdeal.absNorm : ℂ) - 1) / w.asIdeal.absNorm)

/-- The defining formula of `blockMeanSquare`. -/
theorem blockMeanSquare_def :
    X.blockMeanSquare =
      (∏ w ∈ X.chosen, ((w.asIdeal.absNorm : ℂ) ^ n)⁻¹) *
        ∏ w ∈ X.twist, (((w.asIdeal.absNorm : ℂ) - 1) / w.asIdeal.absNorm) :=
  (rfl)

/-- **Local-factor cancellation for a rank-one lift.** Multiplying `X.blockMeanSquare`, the level
index `[K° : K_{O_X}]`, and the omitted Euler factors `(1 - q_w ^ (-n))⁻¹` at `C ∪ Q` cancels all
chosen-place factors and yields `(∏_{w ∈ Q} q_w) ^ (n - 1)`. -/
theorem blockMeanSquare_mul_relIndex_mul_prod_eq_pow :
    X.blockMeanSquare *
        (X.descentPair.levelGroup.relIndex (integralAdelicUnitaryGroup E (Fin n)) : ℂ) *
        ∏ w ∈ X.levelPlaces, (1 - ((w.asIdeal.absNorm : ℂ) ^ n)⁻¹)⁻¹ =
      (∏ w ∈ X.twist, (w.asIdeal.absNorm : ℂ)) ^ (n - 1) := by
  have hn : n ≠ 0 := (Nat.zero_lt_of_lt X.one_lt_rank).ne'
  have hq_gt (w : HeightOneSpectrum (𝓞 E)) : 1 < w.asIdeal.absNorm :=
    Ideal.one_lt_absNorm w.ne_bot w.isPrime.ne_top
  have hq_ne (w : HeightOneSpectrum (𝓞 E)) : (w.asIdeal.absNorm : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by have := hq_gt w; omega)
  have hqn_ne (w : HeightOneSpectrum (𝓞 E)) : (w.asIdeal.absNorm : ℂ) ^ n - 1 ≠ 0 := by
    refine sub_ne_zero.mpr ?_
    exact_mod_cast (one_lt_pow₀ (hq_gt w) hn).ne'
  have hchosen (w : HeightOneSpectrum (𝓞 E)) :
      ((w.asIdeal.absNorm : ℂ) ^ n)⁻¹ * ((w.asIdeal.absNorm ^ n - 1 : ℕ) : ℂ) *
        (1 - ((w.asIdeal.absNorm : ℂ) ^ n)⁻¹)⁻¹ = 1 := by
    have hle : 1 ≤ w.asIdeal.absNorm ^ n := Nat.one_le_pow _ _ (by have := hq_gt w; omega)
    rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_one]
    have h1 := hq_ne w
    have h2 := hqn_ne w
    field_simp
  have htwist (w : HeightOneSpectrum (𝓞 E)) :
      (((w.asIdeal.absNorm : ℂ) - 1) / w.asIdeal.absNorm) *
        (∑ j ∈ Finset.range n, (w.asIdeal.absNorm : ℂ) ^ j) *
        (1 - ((w.asIdeal.absNorm : ℂ) ^ n)⁻¹)⁻¹ = (w.asIdeal.absNorm : ℂ) ^ (n - 1) := by
    rw [div_mul_eq_mul_div, mul_geom_sum]
    have h1 := hq_ne w
    have h2 := hqn_ne w
    field_simp
    rw [mul_pow_sub_one hn]
  rw [blockMeanSquare_def, relIndex_levelGroup, levelPlaces_def, Finset.prod_disjUnion]
  push_cast
  have hrearrange :
      ((∏ w ∈ X.chosen, ((w.asIdeal.absNorm : ℂ) ^ n)⁻¹) *
          ∏ w ∈ X.twist, (((w.asIdeal.absNorm : ℂ) - 1) / w.asIdeal.absNorm)) *
        ((∏ w ∈ X.chosen, ((w.asIdeal.absNorm ^ n - 1 : ℕ) : ℂ)) *
          ∏ w ∈ X.twist, ∑ j ∈ Finset.range n, (w.asIdeal.absNorm : ℂ) ^ j) *
        ((∏ w ∈ X.chosen, (1 - ((w.asIdeal.absNorm : ℂ) ^ n)⁻¹)⁻¹) *
          ∏ w ∈ X.twist, (1 - ((w.asIdeal.absNorm : ℂ) ^ n)⁻¹)⁻¹) =
      (∏ w ∈ X.chosen, ((w.asIdeal.absNorm : ℂ) ^ n)⁻¹ * ((w.asIdeal.absNorm ^ n - 1 : ℕ) : ℂ) *
          (1 - ((w.asIdeal.absNorm : ℂ) ^ n)⁻¹)⁻¹) *
        ∏ w ∈ X.twist, (((w.asIdeal.absNorm : ℂ) - 1) / w.asIdeal.absNorm) *
          (∑ j ∈ Finset.range n, (w.asIdeal.absNorm : ℂ) ^ j) *
          (1 - ((w.asIdeal.absNorm : ℂ) ^ n)⁻¹)⁻¹ := by
    simp only [Finset.prod_mul_distrib]
    ring
  rw [hrearrange, Finset.prod_eq_one fun w _ ↦ hchosen w, one_mul,
    Finset.prod_congr rfl fun w _ ↦ htwist w, Finset.prod_pow]

end Basic

/-! ### Lift data of a twisted critical pair -/

section CriticalPair

variable {Φ : CMType E}

open Classical in
/-- The lift data of a critical pair `p = (ν, z)` on chosen places `C` twisted by a weight-zero
tame character `ξ` on twist places `Q`: target rank `2 z`, row lengths `c(τ) - z`, and character
`ν ξ`. The hypotheses require `C` and `Q` to be disjoint (`hdisj`) and the whole union `C ∪ Q` to
be conjugation-free (`hconj`): no place of `C ∪ Q` is conjugate to itself or to another place of
`C ∪ Q`, which in particular forbids a twist place conjugate to a chosen place. -/
def ofCriticalPair {C Q : Finset (HeightOneSpectrum (𝓞 E))} {t B : ℕ}
    (p : CriticalPair Φ C t B)
    (ψ : (w : C) → (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E))ˣ →* Circle)
    (hψ : Φ.HasWeightTamePart (fun τ ↦ -(p.negWeight τ : ℤ)) ψ p.character)
    (ξ : NormOneTameCharacter E⁺ E Q)
    (hdisj : Disjoint C Q)
    (hconj : ∀ w ∈ C.disjUnion Q hdisj, w.conjPlace ∉ C.disjUnion Q hdisj) :
    LValueData Φ (2 * p.point) where
  chosen := C
  twist := Q
  disjoint := hdisj
  conjPlace_notMem := hconj
  rowLength τ := p.negWeight τ - p.point
  character := p.character * ξ.toContinuousMonoidHom
  apply_principal x hx := by
    rw [mul_apply, p.apply_principal x hx, ξ.apply_principal x hx, one_mul]
  tamePart := CMType.extendTamePart ψ * CMType.extendTamePart ξ.residueCharacter
  hasWeightTamePart := by
    have hmul := (hψ.extendTamePart (S := C.disjUnion Q hdisj)
      (fun _ h ↦ Finset.mem_disjUnion.mpr (.inl h))).mul
      ((ξ.hasWeightTamePart Φ).extendTamePart (S := C.disjUnion Q hdisj)
        (fun _ h ↦ Finset.mem_disjUnion.mpr (.inr h)))
    have hwt : (fun τ ↦ -(p.negWeight τ : ℤ)) + 0 =
        fun τ ↦ -((p.negWeight τ - p.point + 2 * p.point / 2 : ℕ) : ℤ) := by
      funext τ
      have hle : p.point ≤ p.negWeight τ := (p.negWeight_mem_Icc τ).1
      simp only [Pi.add_apply, Pi.zero_apply, add_zero, Nat.mul_div_right _ (by decide : 0 < 2),
        Nat.sub_add_cancel hle]
    rwa [hwt] at hmul
  one_lt_rank := by have := p.point_pos; omega

@[simp]
theorem ofCriticalPair_chosen {C Q : Finset (HeightOneSpectrum (𝓞 E))} {t B : ℕ}
    (p : CriticalPair Φ C t B)
    (ψ : (w : C) → (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E))ˣ →* Circle)
    (hψ : Φ.HasWeightTamePart (fun τ ↦ -(p.negWeight τ : ℤ)) ψ p.character)
    (ξ : NormOneTameCharacter E⁺ E Q) (hdisj : Disjoint C Q)
    (hconj : ∀ w ∈ C.disjUnion Q hdisj, w.conjPlace ∉ C.disjUnion Q hdisj) :
    (ofCriticalPair p ψ hψ ξ hdisj hconj).chosen = C :=
  (rfl)

@[simp]
theorem ofCriticalPair_twist {C Q : Finset (HeightOneSpectrum (𝓞 E))} {t B : ℕ}
    (p : CriticalPair Φ C t B)
    (ψ : (w : C) → (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E))ˣ →* Circle)
    (hψ : Φ.HasWeightTamePart (fun τ ↦ -(p.negWeight τ : ℤ)) ψ p.character)
    (ξ : NormOneTameCharacter E⁺ E Q) (hdisj : Disjoint C Q)
    (hconj : ∀ w ∈ C.disjUnion Q hdisj, w.conjPlace ∉ C.disjUnion Q hdisj) :
    (ofCriticalPair p ψ hψ ξ hdisj hconj).twist = Q :=
  (rfl)

@[simp]
theorem ofCriticalPair_rowLength {C Q : Finset (HeightOneSpectrum (𝓞 E))} {t B : ℕ}
    (p : CriticalPair Φ C t B)
    (ψ : (w : C) → (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E))ˣ →* Circle)
    (hψ : Φ.HasWeightTamePart (fun τ ↦ -(p.negWeight τ : ℤ)) ψ p.character)
    (ξ : NormOneTameCharacter E⁺ E Q) (hdisj : Disjoint C Q)
    (hconj : ∀ w ∈ C.disjUnion Q hdisj, w.conjPlace ∉ C.disjUnion Q hdisj) (τ : InfinitePlace E) :
    (ofCriticalPair p ψ hψ ξ hdisj hconj).rowLength τ = p.negWeight τ - p.point :=
  (rfl)

@[simp]
theorem ofCriticalPair_character {C Q : Finset (HeightOneSpectrum (𝓞 E))} {t B : ℕ}
    (p : CriticalPair Φ C t B)
    (ψ : (w : C) → (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E))ˣ →* Circle)
    (hψ : Φ.HasWeightTamePart (fun τ ↦ -(p.negWeight τ : ℤ)) ψ p.character)
    (ξ : NormOneTameCharacter E⁺ E Q) (hdisj : Disjoint C Q)
    (hconj : ∀ w ∈ C.disjUnion Q hdisj, w.conjPlace ∉ C.disjUnion Q hdisj) :
    (ofCriticalPair p ψ hψ ξ hdisj hconj).character =
      p.character * ξ.toContinuousMonoidHom :=
  (rfl)

end CriticalPair

end LValueData

end TauCeti.ThetaLift
