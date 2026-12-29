/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.TwistModulus
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.LiftWeightCompatibility
public import TauCeti.NumberTheory.ModularForms.ThetaLift.Grid.Parameter.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Edge

/-!
# The grids of spaces of admissible data

Let `D` be admissible data with host field `E`, write `k = 3 ^ D.e' + 1 - 2 ^ D.e`,
`m = 2 ^ D.e` lifts, blocks of length `t = 5 * 3 ^ D.e'` and the half-gap `g = (3 ^ D.e') ^ 8`.
The chain of theta lifts of `D` is studied through two grids of hermitian spaces, the grid `Y`
(`z = false`) and the enlarged grid (`z = true`). This file specializes main's grid
combinatorics (`TauCeti.ThetaLift.GridIndex`, `TauCeti.ThetaLift.gridSign`,
`TauCeti.ThetaLift.gridParam`) to `D`, and defines the weights, joint harmonics, characters and
moduli of the edges of the grids: the data of the triangle of lifts of a chain.

At the infinite place `τ` the grid has base weight `D.cutoffWeight τ`. Write
`κ_a = D.liftWeight a τ = D.cutoffWeight τ + (2 a + 1) g` (`liftWeight_eq_cutoffWeight_add`).
Before the lowering of the nodes with `i + j` odd, the `l`-th block of the first kind of a node
is centred at the up centre `κ_{l+1}`, and the `l`-th block of the second kind at the down centre
`-κ_{o+l+1}`, where `o` is the offset.

## Main definitions

* `TauCeti.OneSidedBound.AdmissibleData.GridIndex`, `gridSign`, `gridParam`: the index type,
  signs and doubled parameter of the node `(i, j)` with offset `o` of the grid `z`.
* `TauCeti.OneSidedBound.AdmissibleData.gridWeight`, `gridHarmonic`: the weights and the joint
  harmonic (`TauCeti.jointHarmonic`) of a step between two nodes.
* `TauCeti.OneSidedBound.AdmissibleData.triangleModulus`: the modulus `ϖ Q(ξ)` of the triangle of
  the grid `Y` and `ϖ ^ b` of the enlarged grid.
* `TauCeti.OneSidedBound.AdmissibleData.gridChar`: the character of the norm-one ideles on an
  edge, `μ_{l+1}⁰ ξ ^ (l + 1) υ ^ ⌊r / 2⌋` on a vertical and `μ_{l+1}⁰ υ ^ ⌈r / 2⌉` on a
  horizontal edge.

## Attribution

Adapted from `New.Data.gridParam`, `New.Data.gridWeight` and `New.Data.gridHarmonic` in
`src/New/UpperBound/Objects/Parameters.lean`, and `New.Data.triangleTwist`,
`New.Data.triangleExponent`, `New.Data.triangleModulus` and `New.Data.gridChar` in
`src/New/Determinant/AuxiliaryForms/PathData.lean`, of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC). There the
grids carry their own index types and the parameter is defined from the lift weights; here they
are main's grid combinatorics at the cutoff weight, the twist enters `gridChar` through its tame
character rather than through a power twist, and the triangle modulus is an ideal.
-/

public section

noncomputable section

open Ideal NumberField TauCeti.GlobalNumberFields
open scoped NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

local notation "E" => P.hostField (22 * D.e)

local notation "U" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom
  (ideleNormMap (maximalRealSubfield (P.hostField (22 * D.e))) (P.hostField (22 * D.e))))

/-- The index type of the node `(i, j)` of the grid `z` of `D`
(`TauCeti.ThetaLift.GridIndex`): a base of `3 ^ D.e'` indices (written `k - 1 + m` with
`k = 3 ^ D.e' + 1 - 2 ^ D.e` and `m = 2 ^ D.e`, as main's grid parameters take it), one more in
the grid `true`, then `i` blocks of length `t + z` and `j` blocks of length `t - z`, for
`t = 5 * 3 ^ D.e'`. -/
abbrev GridIndex (z : Bool) (i j : ℕ) : Type :=
  ThetaLift.GridIndex z (3 ^ D.e' + 1 - 2 ^ D.e - 1 + 2 ^ D.e) (5 * 3 ^ D.e') i j

/-- Short-circuit for instance search on the index types of the grid. -/
instance instDecidableEqGridIndex (z : Bool) (i j : ℕ) : DecidableEq (D.GridIndex z i j) :=
  inferInstanceAs (DecidableEq (ThetaLift.GridIndex z _ _ i j))

/-- Short-circuit for instance search on the index types of the grid. -/
instance instFintypeGridIndex (z : Bool) (i j : ℕ) : Fintype (D.GridIndex z i j) :=
  inferInstanceAs (Fintype (ThetaLift.GridIndex z _ _ i j))

/-- The base rank `k - 1 + m` of the grids, with `k = 3 ^ D.e' + 1 - 2 ^ D.e` and `m = 2 ^ D.e`, is
the rank `3 ^ D.e'` of the target space. -/
theorem three_pow_add_one_sub_two_pow_sub_one_add_two_pow :
    3 ^ D.e' + 1 - 2 ^ D.e - 1 + 2 ^ D.e = 3 ^ D.e' := by
  have := D.chainLength_le_rank
  omega

/-- The signs of the node `(i, j)` with offset `o` of a grid of `D`
(`TauCeti.ThetaLift.gridSign` for `k = 3 ^ D.e' + 1 - 2 ^ D.e`). -/
abbrev gridSign (z : Bool) (o i j : ℕ) : D.GridIndex z i j → ℤˣ :=
  ThetaLift.gridSign (3 ^ D.e' + 1 - 2 ^ D.e) o

/-- The doubled parameter at the node `(i, j)` with offset `o` of the grid `z` of `D`, at the
infinite place `τ`: `TauCeti.ThetaLift.gridParam` for the source rank `3 ^ D.e' + 1 - 2 ^ D.e`,
the base weight `D.cutoffWeight` of `τ`, the half-gap `(3 ^ D.e') ^ 8`, `2 ^ D.e` lifts and blocks
of length `5 * 3 ^ D.e'`. Before the lowering, its `l`-th block of the first kind is centred at
`κ_{l+1} = D.liftWeight (l + 1)` and its `l`-th block of the second kind at `-κ_{o+l+1}`. -/
def gridParam (z : Bool) (o i j : ℕ) (τ : InfinitePlace E) : D.GridIndex z i j → ℤ :=
  ThetaLift.gridParam z (3 ^ D.e' + 1 - 2 ^ D.e) (D.cutoffWeight (P.hostPlaceEquiv _ τ))
    (((3 : ℕ) ^ D.e') ^ 8) (2 ^ D.e) (5 * 3 ^ D.e') o i j

/-- Unfolding lemma for `gridParam`. -/
theorem gridParam_def (z : Bool) (o i j : ℕ) (τ : InfinitePlace E) :
    D.gridParam z o i j τ =
      ThetaLift.gridParam z (3 ^ D.e' + 1 - 2 ^ D.e) (D.cutoffWeight (P.hostPlaceEquiv _ τ))
        (((3 : ℕ) ^ D.e') ^ 8) (2 ^ D.e) (5 * 3 ^ D.e') o i j :=
  (rfl)

/-- The weight at an end of rank `r` of an edge of index `l` at the infinite place `τ`:
`⌊r / 2⌋ - κ_{l+1}` for a vertical edge (`c = true`) and `⌈r / 2⌉ - κ_{l+1}` for a horizontal
one, where `κ_{l+1} = D.liftWeight (l + 1)`. -/
def gridWeight (c : Bool) (l r : ℕ) (τ : InfinitePlace E) : ℤ :=
  (((r + (!c).toNat) / 2 : ℕ) : ℤ) - D.liftWeight (l + 1) (P.hostPlaceEquiv _ τ)

/-- Unfolding lemma for `gridWeight`. -/
theorem gridWeight_def (c : Bool) (l r : ℕ) (τ : InfinitePlace E) :
    D.gridWeight c l r τ =
      (((r + (!c).toNat) / 2 : ℕ) : ℤ) - D.liftWeight (l + 1) (P.hostPlaceEquiv _ τ) :=
  (rfl)

/-- The joint harmonic (`TauCeti.jointHarmonic`) of the step from the node `(a, b)` to the node
`(i, j)` of the grid `z` with offset `o`: for the weights `gridWeight c l` of the two ranks and
the parameters `gridParam` of the two nodes, negated if `d`. Here `l` is the weight index: the
weights are taken against `κ_{l+1} = D.liftWeight (l + 1)`, and `c` gives their rounding. -/
def gridHarmonic (o : ℕ) (d c : Bool) (l : ℕ) (z : Bool) (a b i j : ℕ) :
    MvPolynomial (InfinitePlace E × D.GridIndex z i j × D.GridIndex z a b) ℂ :=
  jointHarmonic (D.gridWeight c l (Fintype.card (D.GridIndex z a b)))
    (D.gridWeight c l (Fintype.card (D.GridIndex z i j)))
    (fun τ ↦ bif d then -D.gridParam z o a b τ else D.gridParam z o a b τ)
    (fun τ ↦ bif d then -D.gridParam z o i j τ else D.gridParam z o i j τ)
    (D.gridSign z o a b) (D.gridSign z o i j)

/-- Unfolding lemma for `gridHarmonic`. -/
theorem gridHarmonic_def (o : ℕ) (d c : Bool) (l : ℕ) (z : Bool) (a b i j : ℕ) :
    D.gridHarmonic o d c l z a b i j =
      jointHarmonic (D.gridWeight c l (Fintype.card (D.GridIndex z a b)))
        (D.gridWeight c l (Fintype.card (D.GridIndex z i j)))
        (fun τ ↦ bif d then -D.gridParam z o a b τ else D.gridParam z o a b τ)
        (fun τ ↦ bif d then -D.gridParam z o i j τ else D.gridParam z o i j τ)
        (D.gridSign z o a b) (D.gridSign z o i j) :=
  (rfl)

variable [IsCMField (P.hostField (22 * D.e))]

/-- The modulus of the triangle `z` for the twist `ξ`: the twist modulus `𝔪₁(ξ) = ϖ Q(ξ)` in the
grid `false`, and `𝔪_b(1) = ϖ ^ D.b` (no twist) in the grid `true`, where `ϖ` generates the
auxiliary level ideal (`TauCeti.OneSidedBound.AdmissibleData.twistModulus`). -/
def triangleModulus {m : ℕ} (z : Bool) (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) : Ideal (𝓞 E) :=
  D.twistModulus (bif z then 1 else ξ) (bif z then D.b else 1)

/-- In the grid `false` the triangle modulus is `𝔪₁(ξ)`. -/
@[simp] theorem triangleModulus_false {m : ℕ} (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) :
    D.triangleModulus false ξ = D.twistModulus ξ 1 :=
  (rfl)

/-- In the grid `true` the triangle modulus is `ϖ ^ D.b`, without twist places. -/
@[simp] theorem triangleModulus_true {m : ℕ} (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) :
    D.triangleModulus true ξ = span {D.auxiliaryLevelFactor} ^ D.b := by
  simp [triangleModulus]

/-- The character of the norm-one ideles on an edge of index `l` of a grid, at an end of rank `r`,
for the splitting character `υ` and the twist `ξ`: for a vertical edge (`c = true`)
`μ_{l+1}⁰ · ξ ^ (l + 1) · υ ^ ⌊r / 2⌋`, and for a horizontal edge (`c = false`)
`μ_{l+1}⁰ · υ ^ ⌈r / 2⌉`, without twist. Here `μ_{l+1}⁰ = D.untwistedLiftChar υ (l + 1)`. -/
def gridChar {m : ℕ} (υ : U →ₜ* Circle) (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) (c : Bool)
    (l r : ℕ) : U →ₜ* Circle :=
  D.untwistedLiftChar υ (l + 1) *
      (bif c then (ξ.toTameCharacter ^ (l + 1)).toContinuousMonoidHom else 1) *
    υ ^ ((r + (!c).toNat) / 2)

/-- Unfolding lemma for `gridChar`. -/
theorem gridChar_def {m : ℕ} (υ : U →ₜ* Circle) (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m)
    (c : Bool) (l r : ℕ) :
    D.gridChar υ ξ c l r = D.untwistedLiftChar υ (l + 1) *
        (bif c then (ξ.toTameCharacter ^ (l + 1)).toContinuousMonoidHom else 1) *
      υ ^ ((r + (!c).toNat) / 2) :=
  (rfl)

end TauCeti.OneSidedBound.AdmissibleData
