/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ThetaLift.CriticalPair.Basic
public import TauCeti.NumberTheory.ModularForms.ThetaLift.DescentPair.GramFactor
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Tame
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.FrameIndex
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Card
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
(`TauCeti.ThetaLift.LValueData.relIndex_levelGroup`). The quantity `X.blockMeanSquare`, the block
mass of `X.descentPair` times the index of `X.chosenLevel`, is the product of local factors
`(∏_{w ∈ C} q_w ^ (-n)) · ∏_{w ∈ Q} (q_w - 1) / q_w`
(`TauCeti.ThetaLift.LValueData.blockMeanSquare_eq_prod`), the value expected to be the squared norm
of the block datum of the rank-one theta-lift norm formula. Combined with the index of the level of
`U(n)` and the omitted Euler factors `(1 - q_w ^ (-n))⁻¹` at `C ∪ Q` it yields
`(∏_{w ∈ Q} q_w) ^ (n - 1)`
(`TauCeti.ThetaLift.LValueData.blockMeanSquare_mul_relIndex_mul_prod_eq_pow`).
The level index of `U(n)` and the cancellation are the case `r = 1` of the
results on arbitrary descent pairs in
`TauCeti.NumberTheory.ModularForms.ThetaLift.DescentPair.GramFactor`.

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
* `TauCeti.ThetaLift.LValueData.blockMeanSquare`: the block mass of `X.descentPair` times the index
  of `X.chosenLevel`, expected to be the squared norm of the block datum.
* `TauCeti.ThetaLift.LValueData.ofCriticalPair`: the lift data of a twisted critical pair.

## Main results

* `TauCeti.ThetaLift.LValueData.fitsParams_descentPair`: the parameter `0` fits `X.descentPair`.
* `TauCeti.ThetaLift.LValueData.relIndex_chosenLevel`: the index `[K° : J_X]`.
* `TauCeti.ThetaLift.LValueData.relIndex_levelGroup`: the index `[K° : K_{O_X}]`.
* `TauCeti.ThetaLift.LValueData.blockMeanSquare_eq_prod`: `X.blockMeanSquare` as a product of local
  factors.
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
and the unit embedding sends `()` to `0 : Fin n`; the level index and the cancellation identity
are deduced from the general Gram factor of a descent pair.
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

omit [IsCMField E] in
/-- The order of `GL₁` over the residue field at `w` is `q_w - 1`. -/
private theorem natCard_GL_unit_residueField (w : HeightOneSpectrum (𝓞 E)) :
    Nat.card (GL Unit (IsLocalRing.ResidueField (w.adicCompletionIntegers E))) =
      w.asIdeal.absNorm - 1 := by
  simp [natCard_GL, w.natCard_residueField_adicCompletionIntegers_eq_absNorm]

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
  exact Finset.prod_congr rfl fun w _ ↦ natCard_GL_unit_residueField w.val

/-- The index `[K° : K_{O_X}]` of the level of `X.descentPair` in the integral points of `U(n)`
has a factor `q_w ^ n - 1` at each chosen place and `∑_{j < n} q_w ^ j` at each twist place. -/
theorem relIndex_levelGroup :
    X.descentPair.levelGroup.relIndex (integralAdelicUnitaryGroup E (Fin n)) =
      (∏ w ∈ X.chosen, (w.asIdeal.absNorm ^ n - 1)) *
        ∏ w ∈ X.twist, ∑ j ∈ Finset.range n, w.asIdeal.absNorm ^ j := by
  have hq (w : HeightOneSpectrum (𝓞 E)) : 1 < w.asIdeal.absNorm :=
    Ideal.one_lt_absNorm w.ne_bot w.isPrime.ne_top
  have h := X.descentPair.relIndex_levelGroup_mul_natCard
  simp only [index_stabilizer_submatrix_one, Nat.card_pi, natCard_GL_unit_residueField,
    Fintype.card_unit, Fintype.card_fin, Finset.prod_range_one, pow_zero, Fintype.prod_sum_type,
    columnFixingPlaces_inl, columnFixingPlaces_inr,
    HeightOneSpectrum.natCard_residueField_adicCompletionIntegers_eq_absNorm] at h
  rw [Finset.prod_coe_sort X.descentPair.twist fun w ↦ w.asIdeal.absNorm - 1,
    Finset.prod_coe_sort X.descentPair.chosen fun w ↦ w.asIdeal.absNorm ^ n - 1,
    Finset.prod_coe_sort X.descentPair.twist fun w ↦ w.asIdeal.absNorm ^ n - 1,
    descentPair_chosen, descentPair_twist] at h
  refine Nat.eq_of_mul_eq_mul_right
    (Finset.prod_pos fun w _ ↦ Nat.sub_pos_of_lt (hq w) :
      0 < ∏ w ∈ X.twist, (w.asIdeal.absNorm - 1)) (h.trans ?_)
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  exact congrArg _ (Finset.prod_congr rfl fun w _ ↦ (geom_sum_mul_of_one_le (hq w).le n).symm)

/-- The block mass `X.descentPair.blockMass` times the index `[K° : J_X]` of the principal level
of `U(1)` at the chosen places. By `blockMeanSquare_eq_prod` it is the product of the local factors
expected to be the squared norm of the block datum of `X`; that it is this squared norm is not
proved here. -/
def blockMeanSquare : ℂ :=
  X.descentPair.blockMass * (X.chosenLevel.relIndex (integralAdelicUnitaryGroup E Unit) : ℂ)

/-- The defining formula of `blockMeanSquare`. -/
theorem blockMeanSquare_def :
    X.blockMeanSquare = X.descentPair.blockMass *
      (X.chosenLevel.relIndex (integralAdelicUnitaryGroup E Unit) : ℂ) :=
  (rfl)

/-- `X.blockMeanSquare` has a factor `q_w ^ (-n)` at each chosen place and `(q_w - 1) / q_w` at each
twist place. -/
theorem blockMeanSquare_eq_prod :
    X.blockMeanSquare =
      (∏ w ∈ X.chosen, ((w.asIdeal.absNorm : ℂ) ^ n)⁻¹) *
        ∏ w ∈ X.twist, (((w.asIdeal.absNorm : ℂ) - 1) / w.asIdeal.absNorm) := by
  have hq (w : HeightOneSpectrum (𝓞 E)) : 1 < w.asIdeal.absNorm :=
    Ideal.one_lt_absNorm w.ne_bot w.isPrime.ne_top
  have hq₀ (w : HeightOneSpectrum (𝓞 E)) : (w.asIdeal.absNorm : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt (hq w)).ne'
  have hcard (w : HeightOneSpectrum (𝓞 E)) :
      (Nat.card (GL Unit (IsLocalRing.ResidueField (w.adicCompletionIntegers E))) : ℂ) =
        w.asIdeal.absNorm - 1 := by
    rw [natCard_GL_unit_residueField, Nat.cast_sub (hq w).le, Nat.cast_one]
  have hchosen : ∏ w ∈ X.chosen, ((w.asIdeal.absNorm : ℂ) - 1) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun w _ ↦ sub_ne_zero.mpr (mod_cast (hq w).ne')
  have hindex : (X.chosenLevel.relIndex (integralAdelicUnitaryGroup E Unit) : ℂ) =
      ∏ w ∈ X.chosen, ((w.asIdeal.absNorm : ℂ) - 1) := by
    rw [relIndex_chosenLevel, Nat.cast_prod]
    exact Finset.prod_congr rfl fun w _ ↦ by rw [Nat.cast_sub (hq w).le, Nat.cast_one]
  rw [blockMeanSquare_def, DescentPair.blockMass_def, hindex, Nat.card_fun,
    DescentPair.natCard_quotient_completedIdeal_levelModulus_one]
  simp only [Nat.card_pi, Nat.cast_prod, Nat.cast_pow, hcard, Fintype.card_unit, mul_one,
    Nat.card_eq_fintype_card (α := Fin n × Unit), Fintype.card_prod, Fintype.card_fin,
    Fintype.prod_sum_type, columnFixingPlaces_inl, columnFixingPlaces_inr,
    HeightOneSpectrum.natCard_residueField_adicCompletionIntegers_eq_absNorm]
  rw [Finset.prod_coe_sort X.descentPair.twist fun w ↦ (w.asIdeal.absNorm : ℂ) - 1,
    Finset.prod_coe_sort X.descentPair.chosen fun w ↦ (w.asIdeal.absNorm : ℂ) - 1,
    Finset.prod_coe_sort X.descentPair.chosen fun w ↦ w.asIdeal.absNorm,
    Finset.prod_coe_sort X.descentPair.twist fun w ↦ w.asIdeal.absNorm,
    descentPair_chosen, descentPair_twist, div_mul_cancel₀ _ hchosen, Finset.prod_inv_distrib,
    Finset.prod_pow, Finset.prod_div_distrib, Nat.cast_mul, Nat.cast_prod, Nat.cast_prod]
  have hC : ∏ w ∈ X.chosen, (w.asIdeal.absNorm : ℂ) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun w _ ↦ hq₀ w
  have hQ : ∏ w ∈ X.twist, (w.asIdeal.absNorm : ℂ) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun w _ ↦ hq₀ w
  rw [mul_pow, ← mul_pow_sub_one (Nat.zero_lt_of_lt X.one_lt_rank).ne'
    (∏ w ∈ X.twist, (w.asIdeal.absNorm : ℂ))]
  field_simp

/-- **Local-factor cancellation for a rank-one lift.** Multiplying `X.blockMeanSquare`, the level
index `[K° : K_{O_X}]`, and the omitted Euler factors `(1 - q_w ^ (-n))⁻¹` at `C ∪ Q` cancels all
chosen-place factors and yields `(∏_{w ∈ Q} q_w) ^ (n - 1)`. -/
theorem blockMeanSquare_mul_relIndex_mul_prod_eq_pow :
    X.blockMeanSquare *
        (X.descentPair.levelGroup.relIndex (integralAdelicUnitaryGroup E (Fin n)) : ℂ) *
        ∏ w ∈ X.levelPlaces, (1 - ((w.asIdeal.absNorm : ℂ) ^ n)⁻¹)⁻¹ =
      (∏ w ∈ X.twist, (w.asIdeal.absNorm : ℂ)) ^ (n - 1) := by
  have hq (w : HeightOneSpectrum (𝓞 E)) : 1 < w.asIdeal.absNorm :=
    Ideal.one_lt_absNorm w.ne_bot w.isPrime.ne_top
  have hn : n - 1 + 1 = n := Nat.sub_add_cancel X.one_lt_rank.le
  have hindex : (X.chosenLevel.relIndex (integralAdelicUnitaryGroup E Unit) : ℂ) ≠ 0 := by
    rw [relIndex_chosenLevel]
    exact Nat.cast_ne_zero.mpr
      (Finset.prod_ne_zero_iff.mpr fun w _ ↦ (Nat.sub_pos_of_lt (hq w)).ne')
  have heuler : ∏ w ∈ X.levelPlaces, (1 - ((w.asIdeal.absNorm : ℂ) ^ n)⁻¹) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun w _ ↦ sub_ne_zero.mpr ?_
    rw [ne_comm, Ne, inv_eq_one]
    exact_mod_cast (one_lt_pow₀ (hq w) (Nat.zero_lt_of_lt X.one_lt_rank).ne').ne'
  -- At rank one the general factorization of the Gram factor has the single Euler factor `i = n`.
  have hgram : (X.descentPair.levelGroup.relIndex (integralAdelicUnitaryGroup E (Fin n)) : ℂ) *
      X.descentPair.blockMass * X.chosenLevel.relIndex (integralAdelicUnitaryGroup E Unit) =
      (∏ w ∈ X.twist, (w.asIdeal.absNorm : ℂ)) ^ (n - 1) *
        ∏ w ∈ X.levelPlaces, (1 - ((w.asIdeal.absNorm : ℂ) ^ n)⁻¹) := by
    rw [DescentPair.relIndex_levelGroup_mul_blockMass, DescentPair.gramFactor_div_natCard,
      DescentPair.chosenFactor_def, DescentPair.twistFactor_def, levelPlaces_def,
      Finset.prod_disjUnion]
    simp only [Fintype.card_unit, hn, Finset.Icc_self, Finset.prod_singleton, one_mul, inv_pow,
      natCard_GL_unit_residueField,
      HeightOneSpectrum.natCard_residueField_adicCompletionIntegers_eq_absNorm,
      descentPair_chosen, descentPair_twist, Finset.prod_div_distrib, ← Nat.cast_prod,
      ← relIndex_chosenLevel]
    field_simp
  rw [Finset.prod_inv_distrib, ← div_eq_mul_inv, div_eq_iff heuler, ← hgram, blockMeanSquare_def]
  ring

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

@[simp]
theorem ofCriticalPair_tamePart {C Q : Finset (HeightOneSpectrum (𝓞 E))} {t B : ℕ}
    (p : CriticalPair Φ C t B)
    (ψ : (w : C) → (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E))ˣ →* Circle)
    (hψ : Φ.HasWeightTamePart (fun τ ↦ -(p.negWeight τ : ℤ)) ψ p.character)
    (ξ : NormOneTameCharacter E⁺ E Q) (hdisj : Disjoint C Q)
    (hconj : ∀ w ∈ C.disjUnion Q hdisj, w.conjPlace ∉ C.disjUnion Q hdisj) :
    (ofCriticalPair p ψ hψ ξ hdisj hconj).tamePart =
      CMType.extendTamePart ψ * CMType.extendTamePart ξ.residueCharacter :=
  (rfl)

end CriticalPair

end LValueData

end TauCeti.ThetaLift
