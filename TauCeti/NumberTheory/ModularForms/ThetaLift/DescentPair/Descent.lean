/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.MulChar.Basic
public import TauCeti.GroupTheory.DoubleCoset.ClassSum
public import TauCeti.NumberTheory.ModularForms.ThetaLift.DescentPair.Fock
public import TauCeti.NumberTheory.ModularForms.ThetaLift.DescentPair.LevelModulus
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.ColumnWeight
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.NamedData.Modulus.Coefficient
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.NamedData.Refinement
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.Rational.Basic
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Residue.Level
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.DefiniteQuotient

/-!
# The theta kernel, block datum and normalised descent of a descent pair

Let `O` be a descent pair (`TauCeti.ThetaLift.DescentPair`) over a CM field `E` with CM type `Φ`
and Weil data `D`, with hermitian space `W` of rank `r` and signs `ε`, definite space `V = I_n`,
embedding `r ↪ Fin n`, and disjoint chosen and twist places `C` and `Q`. This file constructs the
remaining objects attached to `O`:

* the automorphic characters `ν_W = υ^{r₋}` (`TauCeti.ThetaLift.DescentPair.charWAut`) and
  `ν_V = μ υ^{⌊n/2⌋}` (`TauCeti.ThetaLift.DescentPair.charVAut`) of `U(1)`, and the theta kernel
  of `(W, V)` with these characters (`TauCeti.ThetaLift.DescentPair.pairThetaKernel`);
* the **block datum** `Ψ_bl ⊗ vac` on `Hom(W, V)` (`TauCeti.ThetaLift.DescentPair.blockDatum`),
  given at the level places by `TauCeti.ThetaLift.DescentPair.residueBlockDatum` (equal to
  `∏_{w ∈ Q} ψ_w(det of the rows of r)` when the reductions at the chosen places are the inclusion
  matrix of `O.embedding`, and `0` otherwise) and by the vacuum elsewhere, together with the Fock
  datum `v_{P_ξ} ⊗ Ψ_bl ⊗ vac` (`TauCeti.ThetaLift.DescentPair.fockDatum`);
* the conjugate theta kernel (`TauCeti.ThetaLift.DescentPair.conjKernel`) and the **normalised
  descent** (`TauCeti.ThetaLift.DescentPair.normalizedDescent`), mapping an algebraic form `Ξ` on
  `V` (in the tableau-coordinate model `TauCeti.ThetaLift.DescentPair.schurFormsV`, equivalent to
  `O.formsV`) to the class sum over `K_O` of
  `conj θ(ω(g, (1, h))(v_{P_{star ξ}} ⊗ Ψ_bl ⊗ vac))` applied to `Ξ(h)`.

## Main definitions

* `TauCeti.ThetaLift.DescentPair.charWAut`, `TauCeti.ThetaLift.DescentPair.charVAut`: the
  characters `ν_W` and `ν_V` as norm-one automorphic characters.
* `TauCeti.ThetaLift.DescentPair.pairThetaKernel`: the theta kernel of `(W, V)` with `ν_W`, `ν_V`.
* `TauCeti.ThetaLift.DescentPair.levelModulusResidue`: the reduction `Ô ⧸ (M^c Q)Ô →+* 𝔽_w` at a
  level place `w` for `c ≠ 0`.
* `TauCeti.ThetaLift.DescentPair.residueBlockDatum`, `TauCeti.ThetaLift.DescentPair.blockDatumFun`:
  the block datum `Ψ_bl` on residue matrices and modulo `M^c Q`.
* `TauCeti.ThetaLift.DescentPair.blockDatum`, `TauCeti.ThetaLift.DescentPair.fockDatum`: the finite
  datum `Ψ_bl ⊗ vac` and the Fock datum `v_{P_ξ} ⊗ Ψ_bl ⊗ vac` in `𝒮(Hom(W, V))`.
* `TauCeti.ThetaLift.DescentPair.conjKernel`: the linear form
  `ξ ↦ conj θ(ω(g, (1, h))(v_{P_{star ξ}} ⊗ Ψ_bl ⊗ vac))`.
* `TauCeti.ThetaLift.DescentPair.schurWeightRep`, `TauCeti.ThetaLift.DescentPair.schurFormsV`: the
  weight representation and forms on `V` in tableau coordinates.
* `TauCeti.ThetaLift.DescentPair.normalizedDescent`: the normalised descent from `O.schurFormsV` to
  functions on `U(W)(𝔸)`.

## Main results

* `TauCeti.ThetaLift.DescentPair.residueBlockDatum_ne_zero_iff`: `Ψ_bl` is nonzero precisely when
  every chosen-place matrix is the inclusion matrix and every twist-place block on `r` is
  invertible.
* `TauCeti.ThetaLift.DescentPair.blockDatum_mem_finitePart`: `Ψ_bl ⊗ vac` lies in the finite part
  of `𝒮(Hom(W, V))`.
* `TauCeti.ThetaLift.DescentPair.modDatum_blockDatumFun_eq`: reading `Ψ_bl` modulo `M^c Q` for any
  `c ≠ 0` gives the same datum as reading it modulo `M Q`.
* `TauCeti.ThetaLift.DescentPair.fockDatum_eq_realIntegrated`: `v_{P_ξ} ⊗ Ψ_bl ⊗ vac` is the real
  insertion of `v_{P_ξ}` into `Ψ_bl ⊗ vac`.
* `TauCeti.ThetaLift.DescentPair.nonempty_equiv_schurWeightRep_weightRep`: the tableau-coordinate
  weight representation is equivalent to `O.weightRep`.

## Attribution

Adapted from `New.DescentPair.residueBlockDatum`, `New.DescentPair.pairThetaKernel`,
`New.DescentPair.blockDatum`, `New.DescentPair.fockDatum`, `New.DescentPair.conjKernel` and
`New.DescentPair.normalizedDescent` in `src/New/UpperBound/Objects/AuxiliaryPair.lean` of
leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC). Here the level
places are finite sets rather than indexed families, the residue datum is defined via
`TauCeti.WeilData.modDatum` on `Ô ⧸ (M^c Q)Ô`, the theta functional `θ` is a parameter, and the
normalised descent is stated on the tableau-coordinate forms `schurFormsV`.
-/

public noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix NumberField Representation
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter

namespace TauCeti.ThetaLift.DescentPair

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

local notation "E⁺" => maximalRealSubfield E

/-- The residue field of `E` at a finite place `w`. -/
local notation "𝔽" w => IsLocalRing.ResidueField (HeightOneSpectrum.adicCompletionIntegers E w)

variable {Φ : CMType E} {r : Type*} [Fintype r] [DecidableEq r] {n : ℕ} (O : DescentPair Φ r n)

/-! ### The automorphic characters and the theta kernel of `(W, V)` -/

/-- The character `ν_W = υ^{r₋}` is trivial on rational norm-one ideles. -/
theorem charW_apply_of_mem_principalSubgroup (D : WeilData Φ) (x : normOneIdeles E⁺ E)
    (hx : x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E) : O.charW D x = 1 := by
  rw [charW_apply, D.υ.normOneRestriction_apply_of_mem_principalSubgroup x hx, one_pow]

/-- The character `ν_V = μ υ^{⌊n/2⌋}` is trivial on rational norm-one ideles. -/
theorem charV_apply_of_mem_principalSubgroup (D : WeilData Φ) (x : normOneIdeles E⁺ E)
    (hx : x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E) : O.charV D x = 1 := by
  rw [charV_apply, O.apply_principal (normOneIdelesEquivKer E⁺ E x) (by simpa using hx),
    D.υ.normOneRestriction_apply_of_mem_principalSubgroup x hx, one_pow, one_mul]

/-- The character `ν_W = υ^{r₋}` as a norm-one automorphic character. -/
def charWAut (D : WeilData Φ) : normOneAutomorphicCharacters E :=
  circleNormOneAutomorphicCharacter (O.charW D) (O.charW_apply_of_mem_principalSubgroup D)

/-- The character `ν_V = μ υ^{⌊n/2⌋}` as a norm-one automorphic character. -/
def charVAut (D : WeilData Φ) : normOneAutomorphicCharacters E :=
  circleNormOneAutomorphicCharacter (O.charV D) (O.charV_apply_of_mem_principalSubgroup D)

/-- The value of `charWAut` at `x` is `ν_W(x)` viewed in `ℂˣ`. -/
@[simp]
theorem charWAut_apply (D : WeilData Φ) (x : normOneIdeles E⁺ E) :
    (O.charWAut D).val x = Circle.toUnits (O.charW D x) := by
  rw [charWAut, circleNormOneAutomorphicCharacter_apply]

/-- The value of `charVAut` at `x` is `ν_V(x)` viewed in `ℂˣ`. -/
@[simp]
theorem charVAut_apply (D : WeilData Φ) (x : normOneIdeles E⁺ E) :
    (O.charVAut D).val x = Circle.toUnits (O.charV D x) := by
  rw [charVAut, circleNormOneAutomorphicCharacter_apply]

/-- The theta kernel of `(W, V)` with the characters `ν_W = O.charWAut D` and `ν_V = O.charVAut D`,
for a bounded linear form `θ` on `𝒮(Hom(W, V))` invariant under the rational vectors of
`Hom(W, V)`. -/
def pairThetaKernel (D : WeilData Φ) {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
    (h₇ : IsPrimitiveRoot ζ₇ 7) {θ : D.spaceOfData (pairSigns (1 : Fin n → ℤˣ) O.signs) →L[ℂ] ℂ}
    (hθ : ReproducingModel.IsLatticeInvariant
      (O.space.hom (FramedHermitianSpace.standard E (Fin n))).rationalVectors θ) :
    FramedHermitianSpace.ThetaKernel O.space (FramedHermitianSpace.standard E (Fin n))
      (D.spaceOfData (pairSigns (1 : Fin n → ℤˣ) O.signs)) :=
  D.pairThetaKernel (O.charWAut D) (O.charVAut D) h₄ h₇ hθ

/-- The representation of `pairThetaKernel` is `ω_{ν_W, ν_V}`. -/
@[simp]
theorem pairThetaKernel_omega (D : WeilData Φ) {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
    (h₇ : IsPrimitiveRoot ζ₇ 7) {θ : D.spaceOfData (pairSigns (1 : Fin n → ℤˣ) O.signs) →L[ℂ] ℂ}
    (hθ : ReproducingModel.IsLatticeInvariant
      (O.space.hom (FramedHermitianSpace.standard E (Fin n))).rationalVectors θ) :
    (O.pairThetaKernel D h₄ h₇ hθ).ω =
      D.pairWeilRep O.signs (1 : Fin n → ℤˣ) (O.charWAut D) (O.charVAut D) h₄ h₇ :=
  D.pairThetaKernel_omega (O.charWAut D) (O.charVAut D) h₄ h₇ hθ

/-- The linear form of `pairThetaKernel` is `θ`. -/
@[simp]
theorem pairThetaKernel_theta (D : WeilData Φ) {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
    (h₇ : IsPrimitiveRoot ζ₇ 7) {θ : D.spaceOfData (pairSigns (1 : Fin n → ℤˣ) O.signs) →L[ℂ] ℂ}
    (hθ : ReproducingModel.IsLatticeInvariant
      (O.space.hom (FramedHermitianSpace.standard E (Fin n))).rationalVectors θ) :
    (O.pairThetaKernel D h₄ h₇ hθ).θ = θ :=
  D.pairThetaKernel_theta (O.charWAut D) (O.charVAut D) h₄ h₇ hθ

/-! ### Reductions modulo the level modulus and the block datum -/

/-- Every level place divides the finite part of the level modulus `M^c Q` for `c ≠ 0`. -/
theorem finitePart_levelModulus_le_asIdeal {c : ℕ} (hc : c ≠ 0) (i : O.chosen ⊕ O.twist) :
    (O.levelModulus c).finitePart ≤ (columnFixingPlaces O.chosen O.twist i).asIdeal := by
  have hmem : columnFixingPlaces O.chosen O.twist i ∈ (O.levelModulus c).support := by
    rw [O.support_levelModulus hc]
    exact O.columnFixingPlaces_mem_levelPlaces i
  exact Ideal.dvd_iff_le.mp ((Modulus.mem_support_iff _ _).mp hmem)

/-- For `c ≠ 0` and a level place `w`, the ring homomorphism `Ô ⧸ (M^c Q)Ô →+* 𝔽_w` reducing
modulo `w`. -/
def levelModulusResidue {c : ℕ} (hc : c ≠ 0) (i : O.chosen ⊕ O.twist) :
    integralAdeles (𝓞 E) E ⧸ completedIdeal E (O.levelModulus c).finitePart →+*
      𝔽 (columnFixingPlaces O.chosen O.twist i) :=
  (columnFixingPlaces O.chosen O.twist i).quotientCompletedIdealResidue E
    (O.finitePart_levelModulus_le_asIdeal hc i)

/-- Reducing the class of `x ∈ Ô` modulo `M^c Q` at a level place `w` gives the local residue of
`x` at `w`. -/
@[simp]
theorem levelModulusResidue_mk {c : ℕ} (hc : c ≠ 0) (i : O.chosen ⊕ O.twist)
    (x : integralAdeles (𝓞 E) E) :
    O.levelModulusResidue hc i (Ideal.Quotient.mk _ x) =
      IsLocalRing.residue _ (integralProj E (columnFixingPlaces O.chosen O.twist i) x) :=
  (columnFixingPlaces O.chosen O.twist i).quotientCompletedIdealResidue_mk _ x

/-- Increasing the exponent of the chosen places in the level modulus shrinks its finite part. -/
theorem finitePart_levelModulus_le_of_le {c₁ c₂ : ℕ} (h : c₁ ≤ c₂) :
    (O.levelModulus c₂).finitePart ≤ (O.levelModulus c₁).finitePart := by
  rw [finitePart_levelModulus, finitePart_levelModulus]
  exact Ideal.mul_mono_left (Ideal.pow_le_pow_right h)

/-- The reduction `Ô ⧸ (M^{c₂} Q)Ô →+* 𝔽_w` factors through `Ô ⧸ (M^{c₁} Q)Ô` for `0 < c₁ ≤ c₂`. -/
@[simp]
theorem levelModulusResidue_factor {c₁ c₂ : ℕ} (hc₁ : c₁ ≠ 0) (h : c₁ ≤ c₂)
    (i : O.chosen ⊕ O.twist)
    (x : integralAdeles (𝓞 E) E ⧸ completedIdeal E (O.levelModulus c₂).finitePart) :
    O.levelModulusResidue hc₁ i
        (Ideal.Quotient.factor (completedIdeal_mono E (O.finitePart_levelModulus_le_of_le h)) x) =
      O.levelModulusResidue (Nat.pos_iff_ne_zero.mp (lt_of_lt_of_le (Nat.pos_of_ne_zero hc₁) h)) i
        x := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Ideal.Quotient.factor_mk, levelModulusResidue_mk, levelModulusResidue_mk]

open Classical in
/-- The **block datum `Ψ_bl` on residue matrices**: for a family `X` of `n × r` matrices over the
residue fields at the level places, `Ψ_bl(X)` is `∏_{w ∈ Q} ψ_w(det(X_w|_r))` (extended by `0` on
non-units) if `X_w` is the inclusion matrix of `O.embedding` at every chosen place `w ∈ C`, and
`0` otherwise. -/
def residueBlockDatum
    (X : ∀ i : O.chosen ⊕ O.twist, Matrix (Fin n) r (𝔽 (columnFixingPlaces O.chosen O.twist i))) :
    ℂ :=
  if ∀ w : O.chosen,
      X (.inl w) = Matrix.of (fun a b ↦ if a = O.embedding b then 1 else 0) then
    ∏ w : O.twist,
      MulChar.ofUnitHom (Circle.toUnits.comp (O.twistTamePart w))
        ((X (.inr w)).submatrix O.embedding id).det
  else 0

/-- The defining formula of `residueBlockDatum`. -/
theorem residueBlockDatum_def
    (X : ∀ i : O.chosen ⊕ O.twist, Matrix (Fin n) r (𝔽 (columnFixingPlaces O.chosen O.twist i)))
    [Decidable (∀ w : O.chosen,
      X (.inl w) = Matrix.of (fun a b ↦ if a = O.embedding b then 1 else 0))] :
    O.residueBlockDatum X =
      if ∀ w : O.chosen,
          X (.inl w) = Matrix.of (fun a b ↦ if a = O.embedding b then 1 else 0) then
        ∏ w : O.twist,
          MulChar.ofUnitHom (Circle.toUnits.comp (O.twistTamePart w))
            ((X (.inr w)).submatrix O.embedding id).det
      else 0 := by
  unfold residueBlockDatum
  congr

/-- When every chosen-place matrix is the inclusion matrix of `O.embedding`, `residueBlockDatum`
is the product over the twist places of `ψ_w` of the determinant of the rows indexed by `r`. -/
theorem residueBlockDatum_of_forall_eq
    {X : ∀ i : O.chosen ⊕ O.twist, Matrix (Fin n) r (𝔽 (columnFixingPlaces O.chosen O.twist i))}
    (h : ∀ w : O.chosen,
      X (.inl w) = Matrix.of (fun a b ↦ if a = O.embedding b then 1 else 0)) :
    O.residueBlockDatum X = ∏ w : O.twist,
      MulChar.ofUnitHom (Circle.toUnits.comp (O.twistTamePart w))
        ((X (.inr w)).submatrix O.embedding id).det := by
  classical
  rw [residueBlockDatum_def, ite_eq_left h]

/-- If some chosen-place matrix is not the inclusion matrix of `O.embedding`, `residueBlockDatum`
vanishes. -/
theorem residueBlockDatum_of_not_forall_eq
    {X : ∀ i : O.chosen ⊕ O.twist, Matrix (Fin n) r (𝔽 (columnFixingPlaces O.chosen O.twist i))}
    (h : ¬ ∀ w : O.chosen,
      X (.inl w) = Matrix.of (fun a b ↦ if a = O.embedding b then 1 else 0)) :
    O.residueBlockDatum X = 0 := by
  classical
  rw [residueBlockDatum_def, ite_eq_right h]

/-- `residueBlockDatum X` is nonzero precisely when every chosen-place matrix is the inclusion
matrix of `O.embedding` and every twist-place block on `r` is invertible. -/
theorem residueBlockDatum_ne_zero_iff
    (X : ∀ i : O.chosen ⊕ O.twist, Matrix (Fin n) r (𝔽 (columnFixingPlaces O.chosen O.twist i))) :
    O.residueBlockDatum X ≠ 0 ↔
      (∀ w : O.chosen,
        X (.inl w) = Matrix.of (fun a b ↦ if a = O.embedding b then 1 else 0)) ∧
      ∀ w : O.twist, IsUnit ((X (.inr w)).submatrix O.embedding id) := by
  classical
  by_cases h : ∀ w : O.chosen,
      X (.inl w) = Matrix.of (fun a b ↦ if a = O.embedding b then 1 else 0)
  · rw [residueBlockDatum_of_forall_eq O h, and_iff_right h]
    simp_rw [isUnit_iff_isUnit_det]
    refine ⟨fun hn w ↦ (MulChar.apply_ne_zero_iff
        (χ := MulChar.ofUnitHom (Circle.toUnits.comp (O.twistTamePart w)))).mp fun hz ↦ hn ?_,
      fun hu ↦ ?_⟩
    · exact Finset.prod_eq_zero (Finset.mem_univ w) hz
    · exact Finset.prod_ne_zero_iff.mpr fun w _ ↦
        (MulChar.apply_ne_zero_iff
          (χ := MulChar.ofUnitHom (Circle.toUnits.comp (O.twistTamePart w)))).mpr (hu w)
  · rw [residueBlockDatum_of_not_forall_eq O h]
    exact ⟨fun h0 ↦ absurd rfl h0, fun h' ↦ absurd h'.1 h⟩

/-- The block datum `Ψ_bl` as a function of matrices modulo `M^c Q` (`c ≠ 0`), obtained by reducing
each entry at every level place and applying `residueBlockDatum`. -/
def blockDatumFun {c : ℕ} (hc : c ≠ 0)
    (x : Fin n × r → integralAdeles (𝓞 E) E ⧸ completedIdeal E (O.levelModulus c).finitePart) :
    ℂ :=
  O.residueBlockDatum fun i ↦ Matrix.of fun a b ↦ O.levelModulusResidue hc i (x (a, b))

/-- The defining formula of `blockDatumFun`. -/
theorem blockDatumFun_def {c : ℕ} (hc : c ≠ 0)
    (x : Fin n × r → integralAdeles (𝓞 E) E ⧸ completedIdeal E (O.levelModulus c).finitePart) :
    O.blockDatumFun hc x =
      O.residueBlockDatum fun i ↦ Matrix.of fun a b ↦ O.levelModulusResidue hc i (x (a, b)) :=
  (rfl)

/-- Pulling `blockDatumFun` back from `M^{c₁} Q` to `M^{c₂} Q` (`0 < c₁ ≤ c₂`) recovers
`blockDatumFun` modulo `M^{c₂} Q`. -/
theorem blockDatumFun_comp_factor {c₁ c₂ : ℕ} (hc₁ : c₁ ≠ 0) (h : c₁ ≤ c₂)
    (x : Fin n × r → integralAdeles (𝓞 E) E ⧸ completedIdeal E (O.levelModulus c₂).finitePart) :
    O.blockDatumFun hc₁
        (Ideal.Quotient.factor (completedIdeal_mono E (O.finitePart_levelModulus_le_of_le h)) ∘ x) =
      O.blockDatumFun (Nat.pos_iff_ne_zero.mp (lt_of_lt_of_le (Nat.pos_of_ne_zero hc₁) h)) x := by
  simp only [blockDatumFun_def, Function.comp_apply, O.levelModulusResidue_factor hc₁ h]

/-- The Young diagram `O.weightShape τ` equals `YoungDiagram.columnDiagram n (O.columnWeight τ)`. -/
theorem weightShape_eq_columnDiagram (τ : InfinitePlace E) :
    O.weightShape τ = YoungDiagram.columnDiagram n (O.columnWeight τ) :=
  YoungDiagram.ext (Finset.ext fun ⟨i, j⟩ ↦ by
    simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, weightShape_def,
      YoungDiagram.rowLen_ofColCounts, YoungDiagram.rowLen_columnDiagram])

section Data

variable [DecidableEq (InfinitePlace E)]

/-- The **block datum** `Ψ_bl ⊗ vac` in `𝒮(Hom(W, V))`: the datum modulo `M Q` of `Ψ_bl` and the
Fock vacuum. -/
def blockDatum (D : WeilData Φ) : D.spaceOfData (pairSigns (1 : Fin n → ℤˣ) O.signs) :=
  D.modDatum (ε := pairSigns (1 : Fin n → ℤˣ) O.signs) (O.isConjFree_levelModulus 1)
    (O.blockDatumFun one_ne_zero) ReproducingModel.vacuum

/-- The defining formula of `blockDatum`. -/
theorem blockDatum_def (D : WeilData Φ) :
    O.blockDatum D =
      D.modDatum (ε := pairSigns (1 : Fin n → ℤˣ) O.signs) (O.isConjFree_levelModulus 1)
        (O.blockDatumFun one_ne_zero) ReproducingModel.vacuum :=
  (rfl)

/-- The block datum `Ψ_bl ⊗ vac` lies in the finite part of `𝒮(Hom(W, V))`. -/
theorem blockDatum_mem_finitePart (D : WeilData Φ) :
    O.blockDatum D ∈ D.finitePart (pairSigns (1 : Fin n → ℤˣ) O.signs) :=
  D.modDatum_vacuum_mem_finitePart (O.isConjFree_levelModulus 1) (O.blockDatumFun one_ne_zero)

/-- Reading `Ψ_bl` modulo `M^c Q` for any `c ≠ 0` gives the same datum as reading it modulo `M Q`,
for every real Fock vector `v`. -/
theorem modDatum_blockDatumFun_eq (D : WeilData Φ) {c : ℕ} (hc : c ≠ 0)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns (1 : Fin n → ℤˣ) O.signs))) :
    D.modDatum (ε := pairSigns (1 : Fin n → ℤˣ) O.signs) (O.isConjFree_levelModulus c)
        (O.blockDatumFun hc) v =
      D.modDatum (ε := pairSigns (1 : Fin n → ℤˣ) O.signs) (O.isConjFree_levelModulus 1)
        (O.blockDatumFun one_ne_zero) v := by
  have h1 : 1 ≤ c := Nat.one_le_iff_ne_zero.mpr hc
  have hfun : O.blockDatumFun hc =
      fun x ↦ O.blockDatumFun one_ne_zero
        (Ideal.Quotient.factor (completedIdeal_mono E (O.finitePart_levelModulus_le_of_le h1)) ∘
          x) :=
    funext fun x ↦ (O.blockDatumFun_comp_factor one_ne_zero h1 x).symm
  rw [hfun]
  exact D.modDatum_factor (O.isConjFree_levelModulus c) (O.finitePart_levelModulus_le_of_le h1)
    (O.blockDatumFun one_ne_zero) v

/-- The **Fock datum** `v_{P_ξ} ⊗ Ψ_bl ⊗ vac` in `𝒮(Hom(W, V))` of a vector `ξ` of the Weyl module
of weight `(c_O, e_O)`: the datum modulo `M Q` of `Ψ_bl` and the Fock vector of `P_ξ`. -/
def fockDatum (D : WeilData Φ)
    (ξ : (∀ τ, BoundedSSYT n (O.weightShape τ)) → ℂ) :
    D.spaceOfData (pairSigns (1 : Fin n → ℤˣ) O.signs) :=
  D.modDatum (ε := pairSigns (1 : Fin n → ℤˣ) O.signs) (O.isConjFree_levelModulus 1)
    (O.blockDatumFun one_ne_zero) (Fock.polyVector _ (O.fockPoly ξ))

/-- The defining formula of `fockDatum`. -/
theorem fockDatum_def (D : WeilData Φ)
    (ξ : (∀ τ, BoundedSSYT n (O.weightShape τ)) → ℂ) :
    O.fockDatum D ξ =
      D.modDatum (ε := pairSigns (1 : Fin n → ℤˣ) O.signs) (O.isConjFree_levelModulus 1)
        (O.blockDatumFun one_ne_zero) (Fock.polyVector _ (O.fockPoly ξ)) :=
  (rfl)

/-- The Fock datum `v_{P_ξ} ⊗ Ψ_bl ⊗ vac` is the real insertion of `v_{P_ξ}` into `Ψ_bl ⊗ vac`. -/
theorem fockDatum_eq_realIntegrated (D : WeilData Φ)
    (ξ : (∀ τ, BoundedSSYT n (O.weightShape τ)) → ℂ) :
    O.fockDatum D ξ =
      D.realIntegrated (pairSigns (1 : Fin n → ℤˣ) O.signs)
        (Fock.polyVector _ (O.fockPoly ξ)) (O.blockDatum D) := by
  rw [fockDatum_def, WeilData.modDatum_def, blockDatum_def, WeilData.modDatum_vacuum]

/-- The Fock datum of `0` is `0`. -/
@[simp]
theorem fockDatum_zero (D : WeilData Φ) : O.fockDatum D 0 = 0 := by
  rw [fockDatum_def, map_zero, map_zero, WeilData.modDatum_zero_right]

/-- The Fock datum is additive in `ξ`. -/
theorem fockDatum_add (D : WeilData Φ)
    (ξ η : (∀ τ, BoundedSSYT n (O.weightShape τ)) → ℂ) :
    O.fockDatum D (ξ + η) = O.fockDatum D ξ + O.fockDatum D η := by
  rw [fockDatum_def, map_add, map_add, WeilData.modDatum_add_right, fockDatum_def, fockDatum_def]

/-- The Fock datum is homogeneous in `ξ`. -/
theorem fockDatum_smul (D : WeilData Φ) (c : ℂ)
    (ξ : (∀ τ, BoundedSSYT n (O.weightShape τ)) → ℂ) :
    O.fockDatum D (c • ξ) = c • O.fockDatum D ξ := by
  rw [fockDatum_def, map_smul, map_smul, WeilData.modDatum_smul_right, fockDatum_def]

/-! ### The conjugate theta kernel and the normalised descent -/

/-- The linear form `ξ ↦ conj θ(ω_{ν_W, ν_V}(g, (1, h))(v_{P_{star ξ}} ⊗ Ψ_bl ⊗ vac))` for
`g ∈ U(W)(𝔸)` and finite `h ∈ U(V)(𝔸_f)`. -/
def conjKernel (D : WeilData Φ) {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
    (h₇ : IsPrimitiveRoot ζ₇ 7) (θ : D.spaceOfData (pairSigns (1 : Fin n → ℤˣ) O.signs) →L[ℂ] ℂ)
    (g : adelicUnitaryGroup E O.signs) (h : finiteAdelicUnitaryGroup E (Fin n)) :
    ((∀ τ, BoundedSSYT n (O.weightShape τ)) → ℂ) →ₗ[ℂ] ℂ where
  toFun ξ :=
    star (D.pairTheta (O.charWAut D) (O.charVAut D) h₄ h₇ θ (O.fockDatum D (star ξ))
      (g, adelicUnitaryGroup.ofFinite E 1 h))
  map_add' ξ η := by
    rw [star_add, fockDatum_add, WeilData.pairTheta_add, star_add]
  map_smul' c ξ := by
    rw [star_smul, fockDatum_smul, WeilData.pairTheta_smul, star_mul', star_star,
      RingHom.id_apply, smul_eq_mul]

/-- The value of `conjKernel` at `ξ`. -/
@[simp]
theorem conjKernel_apply (D : WeilData Φ) {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
    (h₇ : IsPrimitiveRoot ζ₇ 7) (θ : D.spaceOfData (pairSigns (1 : Fin n → ℤˣ) O.signs) →L[ℂ] ℂ)
    (g : adelicUnitaryGroup E O.signs) (h : finiteAdelicUnitaryGroup E (Fin n))
    (ξ : (∀ τ, BoundedSSYT n (O.weightShape τ)) → ℂ) :
    O.conjKernel D h₄ h₇ θ g h ξ =
      star (D.pairTheta (O.charWAut D) (O.charVAut D) h₄ h₇ θ (O.fockDatum D (star ξ))
        (g, adelicUnitaryGroup.ofFinite E 1 h)) :=
  (rfl)

/-- The weight representation `z ↦ ρ_{c_O, e_O}(conj z)` of `U(n)^Φ` in the tableau-coordinate
model `DualWeylModule.WeylCoord`. -/
abbrev schurWeightRep [∀ τ, DecidableEq (BoundedSSYT n (O.weightShape τ))] :
    Representation ℂ (infiniteAdelicUnitaryGroup E (1 : Fin n → ℤˣ))
      (DualWeylModule.WeylCoord (fun _ : InfinitePlace E ↦ n) O.weightShape) :=
  Φ.schurWeightRep n O.weightShape O.detWeight

/-- The forms on `V = I_n` of the pair in the tableau-coordinate model: algebraic forms of weight
`(c_O, e_O)` of level `K_O` with the character `O.levelChar`. -/
abbrev schurFormsV [∀ τ, DecidableEq (BoundedSSYT n (O.weightShape τ))] :
    Submodule ℂ (coindV (FramedHermitianSpace.standard E (Fin n)).finiteRationalEmbedding
      ((FramedHermitianSpace.standard E (Fin n)).coefficientRep O.schurWeightRep)) :=
  (FramedHermitianSpace.standard E (Fin n)).algebraicModularFormsOfLevel O.schurWeightRep
    O.levelGroup O.levelChar

/-- The tableau-coordinate weight representation `schurWeightRep` is equivalent to `weightRep`. -/
theorem nonempty_equiv_schurWeightRep_weightRep
    [inst : ∀ τ, DecidableEq (BoundedSSYT n (O.weightShape τ))] :
    Nonempty (O.schurWeightRep.Equiv O.weightRep) := by
  have h : O.weightShape = fun τ ↦ YoungDiagram.columnDiagram n (O.columnWeight τ) :=
    funext O.weightShape_eq_columnDiagram
  dsimp only [schurWeightRep, weightRep]
  generalize O.weightShape = μ at inst h ⊢
  subst h
  exact Φ.nonempty_equiv_schurWeightRep_columnWeightRep

/-- The **normalised descent** of a form `Ξ` on `V` (in tableau coordinates) to a function on
`U(W)(𝔸)`: at `g`, the class sum over `K_O` of
`conj θ(ω_{ν_W, ν_V}(g, (1, h))(v_{P_{star ξ}} ⊗ Ψ_bl ⊗ vac))` applied to `Ξ(h)`. -/
def normalizedDescent [∀ τ, DecidableEq (BoundedSSYT n (O.weightShape τ))]
    (D : WeilData Φ) {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
    (θ : D.spaceOfData (pairSigns (1 : Fin n → ℤˣ) O.signs) →L[ℂ] ℂ) :
    O.schurFormsV →ₗ[ℂ] (adelicUnitaryGroup E O.signs → ℂ) where
  toFun Ξ g :=
    doubleCosetClassSum (FramedHermitianSpace.standard E (Fin n)).finiteRationalPoints
      O.levelGroup fun h ↦ O.conjKernel D h₄ h₇ θ g h (Ξ.val.val h).coords
  map_add' Ξ Ξ' := funext fun g ↦ by
    have : Finite (DoubleCoset.Quotient
        ((FramedHermitianSpace.standard E (Fin n)).finiteRationalPoints :
          Set (finiteAdelicUnitaryGroup E (Fin n))) O.levelGroup) :=
      ((isUnitaryLevel_columnFixingLevel O.chosen O.twist (Set.range O.embedding)
        (descentLabel (Set.range O.embedding))).hasFiniteType_finiteRationalPoints
        (FramedHermitianSpace.standard E (Fin n))).finite_doubleCoset
    have hadd : (fun h ↦ O.conjKernel D h₄ h₇ θ g h ((Ξ + Ξ').val.val h).coords) =
        (fun h ↦ O.conjKernel D h₄ h₇ θ g h (Ξ.val.val h).coords) +
        (fun h ↦ O.conjKernel D h₄ h₇ θ g h (Ξ'.val.val h).coords) :=
      funext fun h ↦ by
        simp only [Submodule.coe_add, Pi.add_apply, DualWeylModule.WeylCoord.coords_add, map_add]
    exact (congrArg _ hadd).trans (doubleCosetClassSum_add _ _)
  map_smul' c Ξ := funext fun g ↦ by
    have hsmul : (fun h ↦ O.conjKernel D h₄ h₇ θ g h ((c • Ξ).val.val h).coords) =
        c • (fun h ↦ O.conjKernel D h₄ h₇ θ g h (Ξ.val.val h).coords) :=
      funext fun h ↦ by
        simp only [SetLike.val_smul, Pi.smul_apply, DualWeylModule.WeylCoord.coords_smul, map_smul]
    exact (congrArg _ hsmul).trans (doubleCosetClassSum_smul c _)

/-- The value of `normalizedDescent Ξ` at `g` is the class sum over `K_O` of `conjKernel` applied
to `Ξ(h)`. -/
@[simp]
theorem normalizedDescent_apply
    [∀ τ, DecidableEq (BoundedSSYT n (O.weightShape τ))]
    (D : WeilData Φ) {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
    (θ : D.spaceOfData (pairSigns (1 : Fin n → ℤˣ) O.signs) →L[ℂ] ℂ)
    (Ξ : O.schurFormsV) (g : adelicUnitaryGroup E O.signs) :
    O.normalizedDescent D h₄ h₇ θ Ξ g =
      doubleCosetClassSum (FramedHermitianSpace.standard E (Fin n)).finiteRationalPoints
        O.levelGroup fun h ↦ O.conjKernel D h₄ h₇ θ g h (Ξ.val.val h).coords :=
  (rfl)

end Data

end TauCeti.ThetaLift.DescentPair
