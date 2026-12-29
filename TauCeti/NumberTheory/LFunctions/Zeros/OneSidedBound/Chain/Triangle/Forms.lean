/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Chain.Triangle.Space
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.Neg
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Haar.Product
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PrincipalLevel
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ResidueLevel.Basic

/-!
# The forms of the triangles of the theta chain

The triangle `z` has a node `(i, n)` for every row `i` and column `n`, carrying the space
`gridSpace i z 0 n` of signs `gridSign z i 0 n` (offset `i`, node `(0, n)` of the grid `z`). Its
forms are the automorphic forms of a type on this space: for a Haar measure `μ` and a kernel `e`
on the archimedean unitary group `G_∞`, the forms `formsOfType μ e`. The types of all nodes are
collected in `TriangleTypes`, which asks that at the column `0` the type of row `i + 1` be the
image of that of row `i` under the isomorphism `G_∞(s) ≃ G_∞(-s)` keeping the matrices.

Since the space of `(i + 1, 0)` is the negative of that of `(i, 0)` (`gridSpace_succ_zero_zero`),
the two have the same rational points under `G(s) ≃ G(-s)`, so composing forms with this
isomorphism is a linear isomorphism of forms (`triangleNegStep`); composing `i` of them carries
the forms at the corner to the forms at `(i, 0)` (`triangleNegEquiv`), commuting with right
translation by `G_f`.

The *base* of the triangle (`triangleBase`) is the space of forms at the corner right invariant
under the *base level* (`triangleBaseLevel`): the level of the auxiliary places with trivial
residues for `z = false`, and the principal level of `ϖ ^ b` for `z = true`. It contains the
principal level of the triangle modulus.

## Main definitions

* `TauCeti.OneSidedBound.AdmissibleData.TriangleTypes`: the types of the nodes of the triangles,
  and `TauCeti.OneSidedBound.AdmissibleData.TriangleTypes.ofPlaceHaar`: those with the product
  Haar measure.
* `TauCeti.OneSidedBound.AdmissibleData.TriangleForm`: the forms at a node, and
  `TauCeti.OneSidedBound.AdmissibleData.ConjTriangleForm`: those of the conjugate type.
* `TauCeti.OneSidedBound.AdmissibleData.triangleNegEquiv`: the negations down the column `0`.
* `TauCeti.OneSidedBound.AdmissibleData.triangleBaseLevel`,
  `TauCeti.OneSidedBound.AdmissibleData.triangleBase`: the base level and the base.

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.triangleNegEquiv_toRepresentation`: the negations commute
  with right translation by `G_f`.
* `TauCeti.OneSidedBound.AdmissibleData.toRepresentation_triangleNegEquiv_of_mem_triangleBaseLevel`:
  the copies of a form of the base in every row are invariant under the base level.
* `TauCeti.OneSidedBound.AdmissibleData.principalUnitaryLevel_triangleModulus_le_triangleBaseLevel`:
  the base level contains the principal level of the triangle modulus.

## Provenance

Adapted from `New.Data.TriangleForm`, `New.Data.triangleNegEquiv`, `New.Data.triangleBaseLevel`,
`New.Data.triangleBase` and `New.Data.triangleNegEquiv_triangleRep` in
`src/New/Determinant/Chain/TriangleLifts.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC, descended from https://github.com/lsernau/grh-lean). There the
types of the nodes are fixed; here they are a parameter `TriangleTypes`.

`ConjTriangleForm` is adapted from `New.Data.ConjFormY` in
`grh/src/New/UpperBound/Seesaw/SeesawIdentity.lean` of https://github.com/lsernau/grh-lean at
commit `72fead102f663d5c7a407964a13dc0cf9d977207` (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

noncomputable section

open MeasureTheory IsDedekindDomain NumberField Ideal TauCeti.GlobalNumberFields
open scoped NNReal NumberField.AdeleRing

namespace TauCeti

namespace OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

local notation "E" => P.hostField (22 * D.e)

variable [IsCMField (P.hostField (22 * D.e))]
  (W : WeilData (P.hostCMType (22 * D.e)))

/-- **The types of the triangle**: a measure `μ z i n` and a kernel `e z i n` on the archimedean
unitary group of every node `(i, n)` of the triangle `z`, compatible with the negation from row
`i` to row `i + 1` at the column `0`. -/
structure TriangleTypes where
  /-- The measure at the node `(i, n)` of the triangle `z`. -/
  μ (z : Bool) (i n : ℕ) : Measure (infiniteAdelicUnitaryGroup E (D.gridSign z i 0 n))
  /-- The kernel of the type at the node `(i, n)` of the triangle `z`. -/
  e (z : Bool) (i n : ℕ) : infiniteAdelicUnitaryGroup E (D.gridSign z i 0 n) → ℂ
  /-- The measure of row `i + 1` at the column `0` is the image of that of row `i`. -/
  map_neg (z : Bool) (i : ℕ) : μ z (i + 1) 0 =
    (μ z i 0).map (infiniteAdelicUnitaryGroup.negEquivOfEq (D.gridSign_succ_zero_zero z i))
  /-- The kernel of row `i + 1` at the column `0` is the image of that of row `i`. -/
  comp_neg (z : Bool) (i : ℕ) : e z (i + 1) 0 =
    e z i 0 ∘ (infiniteAdelicUnitaryGroup.negEquivOfEq (D.gridSign_succ_zero_zero z i)).symm
  /-- The measures are Haar measures. -/
  isHaarMeasure (z : Bool) (i n : ℕ) : (μ z i n).IsHaarMeasure

attribute [instance] TriangleTypes.isHaarMeasure

/-- The kernels down the column `0` of the triangle `z`: `e₀ z` at the corner, carried along the
negation from each row to the next. -/
def columnKernel (e₀ : ∀ z, infiniteAdelicUnitaryGroup E (D.gridSign z 0 0 0) → ℂ) (z : Bool)
    (i : ℕ) : infiniteAdelicUnitaryGroup E (D.gridSign z i 0 0) → ℂ :=
  Nat.rec (motive := fun i ↦ infiniteAdelicUnitaryGroup E (D.gridSign z i 0 0) → ℂ) (e₀ z)
    (fun i k ↦ k ∘ (infiniteAdelicUnitaryGroup.negEquivOfEq (D.gridSign_succ_zero_zero z i)).symm)
    i

/-- At row `0` the column kernel is the corner kernel `e₀ z`. -/
@[simp]
theorem columnKernel_zero (e₀ : ∀ z, infiniteAdelicUnitaryGroup E (D.gridSign z 0 0 0) → ℂ)
    (z : Bool) : D.columnKernel e₀ z 0 = e₀ z :=
  (rfl)

/-- The column kernel of row `i + 1` is that of row `i` carried along the negation. -/
@[simp]
theorem columnKernel_succ (e₀ : ∀ z, infiniteAdelicUnitaryGroup E (D.gridSign z 0 0 0) → ℂ)
    (z : Bool) (i : ℕ) :
    D.columnKernel e₀ z (i + 1) = D.columnKernel e₀ z i ∘
      (infiniteAdelicUnitaryGroup.negEquivOfEq (D.gridSign_succ_zero_zero z i)).symm :=
  (rfl)

/-- **Types of the triangle with the product Haar measure**: `placeHaar` at every node, the kernels
`e₀` at the corners carried down the column `0` (`columnKernel`), and arbitrary kernels `e` off the
column `0`. The compatibility of the measures is `map_negEquivOfEq_placeHaar`. -/
def TriangleTypes.ofPlaceHaar (e₀ : ∀ z, infiniteAdelicUnitaryGroup E (D.gridSign z 0 0 0) → ℂ)
    (e : ∀ z i n, infiniteAdelicUnitaryGroup E (D.gridSign z i 0 (n + 1)) → ℂ) :
    D.TriangleTypes where
  μ _ _ _ := infiniteAdelicUnitaryGroup.placeHaar E _
  e z i n := Nat.casesOn (motive := fun n ↦ infiniteAdelicUnitaryGroup E (D.gridSign z i 0 n) → ℂ)
    n (D.columnKernel e₀ z i) (e z i)
  map_neg _ _ := (infiniteAdelicUnitaryGroup.map_negEquivOfEq_placeHaar _).symm
  comp_neg _ _ := rfl
  isHaarMeasure _ _ _ := inferInstance

/-- The measures of `TriangleTypes.ofPlaceHaar` are `placeHaar`. -/
@[simp]
theorem TriangleTypes.ofPlaceHaar_μ
    (e₀ : ∀ z, infiniteAdelicUnitaryGroup E (D.gridSign z 0 0 0) → ℂ)
    (e : ∀ z i n, infiniteAdelicUnitaryGroup E (D.gridSign z i 0 (n + 1)) → ℂ) (z : Bool)
    (i n : ℕ) :
    (TriangleTypes.ofPlaceHaar D e₀ e).μ z i n = infiniteAdelicUnitaryGroup.placeHaar E _ :=
  (rfl)

/-- The kernels of `TriangleTypes.ofPlaceHaar` on the column `0` are the column kernels. -/
@[simp]
theorem TriangleTypes.ofPlaceHaar_e_zero
    (e₀ : ∀ z, infiniteAdelicUnitaryGroup E (D.gridSign z 0 0 0) → ℂ)
    (e : ∀ z i n, infiniteAdelicUnitaryGroup E (D.gridSign z i 0 (n + 1)) → ℂ) (z : Bool)
    (i : ℕ) :
    (TriangleTypes.ofPlaceHaar D e₀ e).e z i 0 = D.columnKernel e₀ z i :=
  (rfl)

/-- The kernels of `TriangleTypes.ofPlaceHaar` off the column `0` are the given ones. -/
@[simp]
theorem TriangleTypes.ofPlaceHaar_e_succ
    (e₀ : ∀ z, infiniteAdelicUnitaryGroup E (D.gridSign z 0 0 0) → ℂ)
    (e : ∀ z i n, infiniteAdelicUnitaryGroup E (D.gridSign z i 0 (n + 1)) → ℂ) (z : Bool)
    (i n : ℕ) :
    (TriangleTypes.ofPlaceHaar D e₀ e).e z i (n + 1) = e z i n :=
  (rfl)

variable {D} (T : D.TriangleTypes)

/-- The forms at the node `(i, n)` of the triangle `z`: the forms of type `T.e z i n` on the space
`gridSpace i z 0 n`. -/
abbrev TriangleForm (z : Bool) (i n : ℕ) : Type :=
  ((D.gridSpace W i z 0 n).formsOfType (T.μ z i n) (T.e z i n)).toSubmodule

/-- The forms of the conjugate type `star (T.e z i n)` at the node `(i, n)` of the triangle `z`,
paired against `TriangleForm W T z i n`. -/
abbrev ConjTriangleForm (z : Bool) (i n : ℕ) : Type :=
  ((D.gridSpace W i z 0 n).formsOfType (T.μ z i n) (star (T.e z i n))).toSubmodule

/-- At the corner, the rational points of row `i + 1` are those of row `i` under the negation. -/
theorem negEquivOfEq_mem_rationalPoints_gridSpace_succ_iff (z : Bool) (i : ℕ)
    (g : adelicUnitaryGroup E (D.gridSign z i 0 0)) :
    adelicUnitaryGroup.negEquivOfEq (D.gridSign_succ_zero_zero z i) g ∈
        (D.gridSpace W (i + 1) z 0 0).rationalPoints ↔
      g ∈ (D.gridSpace W i z 0 0).rationalPoints := by
  rw [D.gridSpace_succ_zero_zero W]
  exact FramedHermitianSpace.negEquivOfEq_mem_rationalPoints_castSigns_neg_iff _ _ _ g

/-- The negation from row `i` to row `i + 1` at the column `0` of the triangle. -/
def triangleNegStep (z : Bool) (i : ℕ) :
    TriangleForm W T z i 0 ≃ₗ[ℂ] TriangleForm W T z (i + 1) 0 :=
  FramedHermitianSpace.formsOfTypeNegEquivOfEq (D.gridSign_succ_zero_zero z i)
    (D.negEquivOfEq_mem_rationalPoints_gridSpace_succ_iff W z i) (T.μ z i 0) (T.e z i 0)
    (T.map_neg z i) (T.comp_neg z i)

/-- The form `triangleNegStep F` takes at `g⁻` the value of `F` at `g`. -/
@[simp]
theorem triangleNegStep_apply (z : Bool) (i : ℕ) (F : TriangleForm W T z i 0)
    (g : adelicUnitaryGroup E (D.gridSign z i 0 0)) :
    (triangleNegStep W T z i F).val
        (adelicUnitaryGroup.negEquivOfEq (D.gridSign_succ_zero_zero z i) g) = F.val g :=
  FramedHermitianSpace.formsOfTypeNegEquivOfEq_apply _ _ _ _ _ _ F g

/-- The inverse of `triangleNegStep` takes `F` to the form whose value at `g` is that of `F` at
`g⁻`. -/
@[simp]
theorem triangleNegStep_symm_apply (z : Bool) (i : ℕ) (F : TriangleForm W T z (i + 1) 0)
    (g : adelicUnitaryGroup E (D.gridSign z i 0 0)) :
    ((triangleNegStep W T z i).symm F).val g =
      F.val (adelicUnitaryGroup.negEquivOfEq (D.gridSign_succ_zero_zero z i) g) := by
  rw [← triangleNegStep_apply W T z i, LinearEquiv.apply_symm_apply]

/-- **The negations of the triangle**: the linear isomorphism from the forms at `(0, 0)` to those
at `(i, 0)`, composed of `i` negations `triangleNegStep`. -/
def triangleNegEquiv (z : Bool) (i : ℕ) :
    TriangleForm W T z 0 0 ≃ₗ[ℂ] TriangleForm W T z i 0 :=
  Nat.rec (motive := fun i ↦ TriangleForm W T z 0 0 ≃ₗ[ℂ] TriangleForm W T z i 0)
    (LinearEquiv.refl ℂ _) (fun i f ↦ f.trans (triangleNegStep W T z i)) i

/-- Row `0` is reached by the identity. -/
@[simp]
theorem triangleNegEquiv_zero (z : Bool) :
    triangleNegEquiv W T z 0 = LinearEquiv.refl ℂ _ :=
  (rfl)

/-- Row `i + 1` is reached from row `i` by one negation. -/
theorem triangleNegEquiv_succ (z : Bool) (i : ℕ) :
    triangleNegEquiv W T z (i + 1) =
      (triangleNegEquiv W T z i).trans (triangleNegStep W T z i) :=
  (rfl)

/-- The copy in row `i + 1` of a form `y` at the corner takes at `g⁻` the value of its copy in
row `i` at `g`. -/
theorem triangleNegEquiv_succ_apply (z : Bool) (i : ℕ) (y : TriangleForm W T z 0 0)
    (g : adelicUnitaryGroup E (D.gridSign z i 0 0)) :
    (triangleNegEquiv W T z (i + 1) y).val
        (adelicUnitaryGroup.negEquivOfEq (D.gridSign_succ_zero_zero z i) g) =
      (triangleNegEquiv W T z i y).val g := by
  rw [triangleNegEquiv_succ, LinearEquiv.trans_apply, triangleNegStep_apply]

variable (D) in
/-- The level at the corner of the triangle: the level of the auxiliary places, trivial residues,
for `z = false`, and the principal level of `ϖ ^ b` for `z = true`. -/
def triangleBaseLevel : ∀ z : Bool, Subgroup (finiteAdelicUnitaryGroup E (D.GridIndex z 0 0))
  | false => residueLevel E _ (fun w : D.auxiliaryPrimePlaces ↦ w.val) ⊥
  | true => principalUnitaryLevel E _ (span {D.auxiliaryLevelFactor} ^ D.b)

variable (D) in
/-- The base level of the triangle `false` is the level of the auxiliary places with trivial
residues. -/
@[simp]
theorem triangleBaseLevel_false :
    D.triangleBaseLevel false = residueLevel E _ (fun w : D.auxiliaryPrimePlaces ↦ w.val) ⊥ :=
  (rfl)

variable (D) in
/-- The base level of the triangle `true` is the principal level of `ϖ ^ b`. -/
@[simp]
theorem triangleBaseLevel_true :
    D.triangleBaseLevel true = principalUnitaryLevel E _ (span {D.auxiliaryLevelFactor} ^ D.b) :=
  (rfl)

/-- The base level consists of integral points. -/
theorem triangleBaseLevel_le_integralAdelicUnitaryGroup (z : Bool) :
    D.triangleBaseLevel z ≤ integralAdelicUnitaryGroup E (D.GridIndex z 0 0) := by
  cases z
  · rw [triangleBaseLevel_false]
    exact residueLevel_le_integralAdelicUnitaryGroup _ _ (fun w : D.auxiliaryPrimePlaces ↦ w.val) ⊥
  · rw [triangleBaseLevel_true]
    exact principalUnitaryLevel_le_integralAdelicUnitaryGroup E _ _

variable (D) in
/-- The principal level of the triangle modulus is contained in the base level. -/
theorem principalUnitaryLevel_triangleModulus_le_triangleBaseLevel {m : ℕ} (z : Bool)
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) :
    principalUnitaryLevel E (D.GridIndex z 0 0) (D.triangleModulus z ξ) ≤
      D.triangleBaseLevel z := by
  classical
  cases z
  · rw [triangleBaseLevel_false]
    exact principalUnitaryLevel_le_residueLevel (w := fun w : D.auxiliaryPrimePlaces ↦ w.val)
      fun w ↦ (triangleModulus_false (D := D) ξ).symm ▸
        (D.twistModulus_le_asIdeal_iff ξ one_ne_zero w.val).mpr (Finset.mem_union_left _ w.prop)
  · rw [triangleBaseLevel_true, triangleModulus_true]

/-- The forms at the corner `(0, 0)` of the triangle `z` fixed by `triangleBaseLevel z`. -/
def triangleBase (z : Bool) : Submodule ℂ (TriangleForm W T z 0 0) :=
  ((D.gridSpace W 0 z 0 0).formsOfTypeOfLevel (T.μ z 0 0) (T.e z 0 0)
    (D.triangleBaseLevel z)).comap (Submodule.subtype _)

/-- A form at the corner lies in `triangleBase z` exactly when it is right invariant under the
level `triangleBaseLevel z`. -/
theorem mem_triangleBase_iff (z : Bool) (v : TriangleForm W T z 0 0) :
    v ∈ triangleBase W T z ↔
      ∀ k : finiteAdelicUnitaryGroup E (D.GridIndex z 0 0), k ∈ D.triangleBaseLevel z →
      (((D.gridSpace W 0 z 0 0).formsOfType (T.μ z 0 0) (T.e z 0 0)).toRepresentation k v) =
        v := by
  unfold triangleBase
  exact Submodule.mem_comap.trans (FramedHermitianSpace.val_mem_formsOfTypeOfLevel_iff _ v)

/-- The negations of the triangle commute with right translation by `G_f`. -/
theorem triangleNegEquiv_toRepresentation (z : Bool)
    (k : finiteAdelicUnitaryGroup E (D.GridIndex z 0 0)) (y : TriangleForm W T z 0 0)
    (i : ℕ) :
    triangleNegEquiv W T z i
        (((D.gridSpace W 0 z 0 0).formsOfType (T.μ z 0 0) (T.e z 0 0)).toRepresentation k y) =
      ((D.gridSpace W i z 0 0).formsOfType (T.μ z i 0) (T.e z i 0)).toRepresentation k
        (triangleNegEquiv W T z i y) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [triangleNegEquiv_succ, LinearEquiv.trans_apply, LinearEquiv.trans_apply, ih]
    exact FramedHermitianSpace.formsOfTypeNegEquivOfEq_toRepresentation _ _ _ _ _ _ k _

/-- The copy in row `i` of a form of `triangleBase z` is right invariant under the base level. -/
theorem toRepresentation_triangleNegEquiv_of_mem_triangleBaseLevel (z : Bool) (i : ℕ)
    (y : triangleBase W T z)
    {k : finiteAdelicUnitaryGroup E (D.GridIndex z 0 0)}
    (hk : k ∈ D.triangleBaseLevel z) :
    ((D.gridSpace W i z 0 0).formsOfType (T.μ z i 0) (T.e z i 0)).toRepresentation k
        (triangleNegEquiv W T z i y) = triangleNegEquiv W T z i y := by
  rw [← triangleNegEquiv_toRepresentation, (mem_triangleBase_iff W T z y).mp y.prop k hk]

end OneSidedBound.AdmissibleData

end TauCeti
