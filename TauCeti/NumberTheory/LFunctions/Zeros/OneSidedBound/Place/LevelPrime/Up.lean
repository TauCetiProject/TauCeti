/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.SourceForms
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.LatticeShift
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.LevelPrime.Reduction
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.IntegralForms
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitPlace.SplitSet
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Data
public import TauCeti.NumberTheory.NumberField.Global.Adeles.ResidueOverN
public import TauCeti.NumberTheory.ThetaLift.UpOperator

/-!
# The operator `Up` at the level prime

Let `D` be admissible data, `ι : ℂ → F` an embedding into a normed division ring over `ℚ_N`, and
`Σ_N` the conjugates of the primes above the level prime `N` induced through `ι`
(`TauCeti.OneSidedBound.AdmissibleData.conjInducedLevelPlaces`). Write `F_N = ∏_{w ∈ Σ_N} E_w`
and `𝒪_N = ∏_{w ∈ Σ_N} 𝒪_w` for its integers, with the reduction `𝒪_N → (ℤ/N)^{Σ_N}`
(`TauCeti.OneSidedBound.AdmissibleData.levelPrimeReduction`).

The group `GL_{n₀}(F_N)` acts on the forms on the definite source space `X₀` by right translation
through the embedding at the split places `Σ_N`, conjugated by the base point
`δ₀ = levelLatticeShift Σ_N l`, `l` the marked row. So a matrix is read in a basis of the lattice
`L₀ = δ₀ 𝒪^{n₀}` at `Σ_N`. On this representation the operator `Up` is the operator
`TauCeti.ThetaLift.upOperator` for `diag(1, …, 1, N⁻¹)` at the marked row, a chosen `Up`-family and
the additive character `ψ_N(c) = ψ₀(-c/N)` of `(ℤ/N)^{Σ_N}`, where `ψ₀` is the self-dual character
of the finite adeles of a Weil datum and `c/N` is the finite adele `TauCeti.residueOverN`; the
character is defined for any finite set of places (`TauCeti.WeilData.residueAddChar`). The
representation and `Up` live on all coinduced functions, of which the forms, the algebraic modular
forms, are the smooth vectors. Finally `𝒜′` is the
`𝒪_ι`-module of the forms `φ` such that `Up^{m/2} φ` is a source form of gauge at most `1` at `δ₀`,
where `m = 2 ^ D.e` is the length of the chain and `𝒪_ι = {z : ℂ | ‖ι z‖ ≤ 1}`
(`RingHom.integralScalarSubring ι`) is the preimage under `ι` of the valuation ring of `F`.

## Main definitions

* `TauCeti.OneSidedBound.AdmissibleData.levelPrimeEmbed`: `GL_{n₀}(F_N) → G_f`, read in a basis
  of `L₀`.
* `TauCeti.OneSidedBound.AdmissibleData.levelPrimeFormRep`: the forms on `X₀` as a representation
  of `GL_{n₀}(F_N)`.
* `TauCeti.WeilData.residueAddChar`: the additive character `c ↦ ψ₀(-c/N)` of `(ℤ/N)^S` for
  any finite set `S` of finite places; `ψ_N` is the case `S = Σ_N`.
* `TauCeti.OneSidedBound.AdmissibleData.levelPrimeUpFamily`: a chosen `Up`-family.
* `TauCeti.OneSidedBound.AdmissibleData.levelPrimeUp`: the operator `Up`.
* `TauCeti.OneSidedBound.AdmissibleData.upIntegralForms`: the module `𝒜′`.

## Main results

* `TauCeti.residueOverN_add_sub_mem_integralAdeles`: `c/N + c'/N - (c + c')/N` is integral, so
  `TauCeti.WeilData.residueAddChar` is additive.
* `TauCeti.OneSidedBound.AdmissibleData.levelPrimeEmbed_injective`: the embedding is injective.
* `TauCeti.OneSidedBound.AdmissibleData.isUpFamily_levelPrimeUpFamily`: the chosen family is an
  `Up`-family; it is the identity off the vectors with unit marked entry
  (`TauCeti.OneSidedBound.AdmissibleData.levelPrimeUpFamily_of_not_isUnit`).
* `TauCeti.OneSidedBound.AdmissibleData.mem_upIntegralForms`: membership in `𝒜′`.

## References

This follows `New.Data.conjEmbedGL`, `New.Data.formRepAtN` and `New.Data.upIntegralForms` of
`grh/src/New/UpperBound/Divisibility/SetupAtLevel.lean`, and `New.IsSplitLevel.psiN` and
`New.IsSplitLevel.upOperator` of `grh/src/New/UpperBound/Objects/LiftLawsModuloN.lean`, in
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at commit
`72fead102f663d5c7a407964a13dc0cf9d977207` (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public noncomputable section

open IsDedekindDomain HeightOneSpectrum FiniteAdeleRing Matrix NumberField
open TauCeti.DualWeylModule
open scoped NNReal

namespace TauCeti

section ResidueAddChar

variable {E : Type*} [Field E] [NumberField E]

/-- The finite adele `c / N + c' / N - (c + c') / N` is integral: at a place `w` of `S` it is the
carry `⌊(c_w + c'_w) / N⌋`, `c_w` and `c'_w` read in `[0, N)`, and it vanishes elsewhere. -/
theorem residueOverN_add_sub_mem_integralAdeles {S : Finset (HeightOneSpectrum (𝓞 E))} {N : ℕ}
    (c c' : S → ZMod N) :
    residueOverN S N c + residueOverN S N c' - residueOverN S N (c + c') ∈
      integralAdeles (𝓞 E) E := by
  refine mem_integralAdeles.2 fun v ↦ ?_
  by_cases hv : v ∈ S
  · obtain ⟨w, rfl⟩ : ∃ w : S, (w : HeightOneSpectrum (𝓞 E)) = v := ⟨⟨v, hv⟩, rfl⟩
    have key : ((c w).val : E) / N + ((c' w).val : E) / N - (((c + c') w).val : E) / N =
        (((c w).val + (c' w).val) / N : ℕ) := by
      rcases eq_or_ne N 0 with rfl | hN
      · simp
      have : NeZero N := ⟨hN⟩
      have hmod := congrArg (Nat.cast : ℕ → E) (Nat.mod_add_div ((c w).val + (c' w).val) N)
      push_cast at hmod
      rw [Pi.add_apply, ZMod.val_add]
      field_simp
      linear_combination -hmod
    rw [FiniteAdeleRing.sub_apply, FiniteAdeleRing.add_apply, residueOverN_apply_of_mem,
      residueOverN_apply_of_mem, residueOverN_apply_of_mem, ← map_add, ← map_sub, key,
      map_natCast]
    exact natCast_mem _ _
  · rw [FiniteAdeleRing.sub_apply, FiniteAdeleRing.add_apply, residueOverN_apply_of_notMem _ hv,
      residueOverN_apply_of_notMem _ hv, residueOverN_apply_of_notMem _ hv, add_zero, sub_zero]
    exact zero_mem _

namespace WeilData

variable [IsCMField E] {Φ : CMType E} (W : WeilData Φ)

/-- The additive character `c ↦ ψ₀(-c/N)` of `(ℤ/N)^S` for a finite set `S` of finite places,
where `ψ₀` is the self-dual character of the finite adeles and `c / N` is the finite adele
`TauCeti.residueOverN`, with component `c_w / N` at `w ∈ S`, `c_w` read in `[0, N)`, and `0`
elsewhere. It is additive since the carries of `c_w + c'_w` form an integral adele, on which `ψ₀`
is trivial. -/
def residueAddChar (S : Finset (HeightOneSpectrum (𝓞 E))) (N : ℕ) : AddChar (S → ZMod N) ℂ where
  toFun c := W.selfDualAddChar (-residueOverN S N c)
  map_zero_eq_one' := by simp
  map_add_eq_mul' c c' := by
    rw [show -residueOverN S N (c + c') = -residueOverN S N c + -residueOverN S N c' +
        (residueOverN S N c + residueOverN S N c' - residueOverN S N (c + c')) by abel,
      AddChar.map_add_eq_mul,
      W.selfDualAddChar_eq_one_of_mem (residueOverN_add_sub_mem_integralAdeles c c'), mul_one,
      AddChar.map_add_eq_mul, Circle.coe_mul]

/-- The defining formula of the character `c ↦ ψ₀(-c/N)` of `(ℤ/N)^S`. -/
@[simp]
theorem residueAddChar_apply (S : Finset (HeightOneSpectrum (𝓞 E))) (N : ℕ) (c : S → ZMod N) :
    W.residueAddChar S N c = W.selfDualAddChar (-residueOverN S N c) :=
  (rfl)

end WeilData

end ResidueAddChar

end TauCeti

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {C : ℝ≥0} {x : ℕ} (D : AdmissibleData P C x)

local notation "E" => P.hostField (22 * D.e)
local notation "n₀" => ((3 : ℕ) ^ D.e' + 1 - 2 ^ D.e)
local notation "X₀" => FramedHermitianSpace.standard (P.hostField (22 * D.e)) (Fin n₀)

section Up

variable {F : Type*} [NormedDivisionRing F] [Fact D.N.Prime] [NormedAlgebra ℚ_[D.N] F]
  (ι : ℂ →+* F)

local notation "Σ_N" =>
  ((D.conjInducedLevelPlaces ι : Finset (HeightOneSpectrum (𝓞 E))) : Set (HeightOneSpectrum (𝓞 E)))

/-- The embedding `GL_{n₀}(∏_{w ∈ Σ_N} E_w) → G_f` at the split places `Σ_N`, conjugated by the
base point `δ₀ = levelLatticeShift Σ_N l`: a matrix `a` goes to `δ₀ i_{Σ_N}(a) δ₀⁻¹`, so `a` is read
in a basis of the lattice `L₀ = δ₀ 𝒪^{n₀}` at `Σ_N`. -/
def levelPrimeEmbed :
    GL (Fin n₀) (∀ w : Σ_N, w.val.adicCompletion E) →* finiteAdelicUnitaryGroup E (Fin n₀) :=
  (MulAut.conj (D.levelLatticeShift (D.conjInducedLevelPlaces ι) D.sourceRow)).toMonoidHom.comp
    (finiteAdelicUnitaryGroup.ofSplitSet E (Fin n₀) (D.conjInducedLevelPlaces ι).finite_toSet
      fun _ hw ↦ Finset.mem_coe.not.mpr
        (conjPlace_notMem_conjInducedLevelPlaces (Finset.mem_coe.mp hw)))

/-- The embedding at `Σ_N` in a basis of `L₀` is the embedding `i_{Σ_N}` followed by conjugation
by `δ₀`. -/
theorem levelPrimeEmbed_def :
    D.levelPrimeEmbed ι =
      (MulAut.conj (D.levelLatticeShift (D.conjInducedLevelPlaces ι) D.sourceRow)).toMonoidHom.comp
        (finiteAdelicUnitaryGroup.ofSplitSet E (Fin n₀) (D.conjInducedLevelPlaces ι).finite_toSet
          fun _ hw ↦ Finset.mem_coe.not.mpr
            (conjPlace_notMem_conjInducedLevelPlaces (Finset.mem_coe.mp hw))) :=
  (rfl)

/-- The embedding at `Σ_N` in a basis of `L₀` is `a ↦ δ₀ i_{Σ_N}(a) δ₀⁻¹`. -/
theorem levelPrimeEmbed_apply (a : GL (Fin n₀) (∀ w : Σ_N, w.val.adicCompletion E)) :
    D.levelPrimeEmbed ι a =
      D.levelLatticeShift (D.conjInducedLevelPlaces ι) D.sourceRow *
        finiteAdelicUnitaryGroup.ofSplitSet E (Fin n₀) (D.conjInducedLevelPlaces ι).finite_toSet
          (fun _ hw ↦ Finset.mem_coe.not.mpr
        (conjPlace_notMem_conjInducedLevelPlaces (Finset.mem_coe.mp hw))) a *
        (D.levelLatticeShift (D.conjInducedLevelPlaces ι) D.sourceRow)⁻¹ := by
  rw [levelPrimeEmbed, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]

/-- The embedding at `Σ_N` in a basis of `L₀` is injective. -/
theorem levelPrimeEmbed_injective : Function.Injective (D.levelPrimeEmbed ι) :=
  (MulAut.conj _).injective.comp (finiteAdelicUnitaryGroup.ofSplitSet_injective _ _)

open Classical in
/-- A chosen `Up`-family at the marked row for the reduction at `Σ_N`: integral matrices `g y`
whose reductions have `y` as marked column and marked row, whenever the marked entry of `y` is a
unit, and the identity on the other vectors, which `Up` does not use. -/
def levelPrimeUpFamily (y : Fin n₀ → Σ_N → ZMod D.N) : GL (Fin n₀) (piIntegers E Σ_N) :=
  if IsUnit (y D.sourceRow) then
    (ThetaLift.exists_isUpFamily (D.levelPrimeReduction ι) (D.levelPrimeReduction_surjective ι)
      D.sourceRow).choose y
  else 1

/-- On a vector whose marked entry is not a unit, the chosen family is the identity. -/
@[simp]
theorem levelPrimeUpFamily_of_not_isUnit {y : Fin n₀ → Σ_N → ZMod D.N}
    (h : ¬IsUnit (y D.sourceRow)) : D.levelPrimeUpFamily ι y = 1 := by
  rw [levelPrimeUpFamily, ite_eq_right h]

/-- The chosen family is an `Up`-family at the marked row. -/
theorem isUpFamily_levelPrimeUpFamily :
    ThetaLift.IsUpFamily (D.levelPrimeReduction ι) D.sourceRow (D.levelPrimeUpFamily ι) := by
  have h := (ThetaLift.exists_isUpFamily (D.levelPrimeReduction ι)
    (D.levelPrimeReduction_surjective ι) D.sourceRow).choose_spec
  exact ⟨fun y hy ↦ by rw [levelPrimeUpFamily, ite_eq_left hy]; exact h.col_eq y hy,
    fun y hy ↦ by rw [levelPrimeUpFamily, ite_eq_left hy]; exact h.row_eq y hy⟩

variable [DecidableEq (InfinitePlace (P.hostField (22 * D.e)))]
  [∀ τ : InfinitePlace (P.hostField (22 * D.e)),
    DecidableEq (BoundedSSYT ((3 : ℕ) ^ D.e' + 1 - 2 ^ D.e) (D.sourceWeightDiagram τ))]

/-- The forms on `X₀` of the source weight, the ambient space of the source forms, as a
representation of `GL_{n₀}(∏_{w ∈ Σ_N} E_w)` acting by right translation in a basis of `L₀`. -/
def levelPrimeFormRep : Representation ℂ (GL (Fin n₀) (∀ w : Σ_N, w.val.adicCompletion E))
    (Representation.coindV (X₀).finiteRationalEmbedding
      ((X₀).coefficientRep D.sourceWeightRep)) :=
  (Representation.coind (X₀).finiteRationalEmbedding ((X₀).coefficientRep D.sourceWeightRep)).comp
    (D.levelPrimeEmbed ι)

/-- The action at `Σ_N` in a basis of `L₀` is the right translation action of `G_f` on the forms
on `X₀`, composed with the embedding at `Σ_N`. -/
theorem levelPrimeFormRep_def :
    D.levelPrimeFormRep ι =
      (Representation.coind (X₀).finiteRationalEmbedding
        ((X₀).coefficientRep D.sourceWeightRep)).comp (D.levelPrimeEmbed ι) :=
  (rfl)

/-- A matrix `a` at `Σ_N` acts on forms on `X₀` by right translation by `δ₀ i_{Σ_N}(a) δ₀⁻¹`. -/
theorem levelPrimeFormRep_apply_apply (a : GL (Fin n₀) (∀ w : Σ_N, w.val.adicCompletion E))
    (φ : Representation.coindV (X₀).finiteRationalEmbedding
      ((X₀).coefficientRep D.sourceWeightRep)) (g : finiteAdelicUnitaryGroup E (Fin n₀)) :
    (D.levelPrimeFormRep ι a φ).val g = φ.val (g * D.levelPrimeEmbed ι a) := by
  simp [levelPrimeFormRep]

open Classical in
/-- **The operator `Up` at the level prime** on the forms on `X₀`:
`Up = π(diag(1, …, 1, N⁻¹)) ∑_y ψ_N(y_l) π(g_y)`, where `π` is the action of `GL` at `Σ_N` in a
basis of `L₀`, `N⁻¹` sits at the marked row `l`, `g` is the chosen `Up`-family and `y` runs over
the vectors of `((ℤ/N)^{Σ_N})^{n₀}` whose marked entry `y_l` is a unit. -/
def levelPrimeUp (W : WeilData (P.hostCMType (22 * D.e))) :
    Module.End ℂ (Representation.coindV (X₀).finiteRationalEmbedding
      ((X₀).coefficientRep D.sourceWeightRep)) :=
  ThetaLift.upOperator (D.levelPrimeFormRep ι)
    (GeneralLinearGroup.diagonal fun i ↦ if i = D.sourceRow then
      Units.map (algebraMap E _).toMonoidHom
        (Units.mk0 (D.N : E) (Nat.cast_ne_zero.mpr D.prime_N.ne_zero)) else 1)⁻¹
    D.sourceRow (D.levelPrimeUpFamily ι) (W.residueAddChar (D.conjInducedLevelPlaces ι) D.N)

open Classical in
/-- `Up` is the operator `TauCeti.ThetaLift.upOperator` of the action at `Σ_N` in a basis of
`L₀`, for `diag(1, …, 1, N⁻¹)`, the chosen `Up`-family and the character `ψ_N`. -/
theorem levelPrimeUp_def (W : WeilData (P.hostCMType (22 * D.e))) :
    D.levelPrimeUp ι W = ThetaLift.upOperator (D.levelPrimeFormRep ι)
      (GeneralLinearGroup.diagonal fun i ↦ if i = D.sourceRow then
        Units.map (algebraMap E _).toMonoidHom
          (Units.mk0 (D.N : E) (Nat.cast_ne_zero.mpr D.prime_N.ne_zero)) else 1)⁻¹
      D.sourceRow (D.levelPrimeUpFamily ι)
        (W.residueAddChar (D.conjInducedLevelPlaces ι) D.N) :=
  (rfl)

end Up

section Integral

variable {F : Type*} [NormedField F] [IsUltrametricDist F] [Fact D.N.Prime]
  [NormedAlgebra ℚ_[D.N] F] (ι : ℂ →+* F)
  [DecidableEq (InfinitePlace (P.hostField (22 * D.e)))]
  [∀ τ : InfinitePlace (P.hostField (22 * D.e)),
    DecidableEq (BoundedSSYT ((3 : ℕ) ^ D.e' + 1 - 2 ^ D.e) (D.sourceWeightDiagram τ))]

open Classical in
/-- **The module `𝒜′`**: the forms `φ` on `X₀`, that is, the algebraic modular forms, such that
`Up^{m/2} φ`, `m = 2 ^ D.e` the length of the chain, is a source form of gauge at most `1` at the
base point `δ₀ = levelLatticeShift Σ_N l`, that is, integral for `L₀`. It is a module over the ring
`𝒪_ι = {z : ℂ | ‖ι z‖ ≤ 1}` (`RingHom.integralScalarSubring ι`), the preimage under `ι` of the
valuation ring of `F`. -/
def upIntegralForms (W : WeilData (P.hostCMType (22 * D.e))) :
    Submodule (RingHom.integralScalarSubring ι) (Representation.coindV
      (X₀).finiteRationalEmbedding ((X₀).coefficientRep D.sourceWeightRep)) :=
  ((X₀).algebraicModularForms D.sourceWeightRep).toSubmodule.restrictScalars
      (RingHom.integralScalarSubring ι) ⊓
    ((P.hostCMType (22 * D.e)).integralFormsAt D.sourceWeightDiagram 0 D.N ι
        (D.levelLatticeShift (D.conjInducedLevelPlaces ι) D.sourceRow) ⊓
      D.sourceForms.restrictScalars (RingHom.integralScalarSubring ι)).comap
      ((D.levelPrimeUp ι W ^ (2 ^ D.e / 2)).restrictScalars (RingHom.integralScalarSubring ι))

open Classical in
/-- `𝒜′` is the set of forms in the preimage under `Up^{m/2}` of the source forms integral at
`δ₀`. -/
theorem upIntegralForms_def (W : WeilData (P.hostCMType (22 * D.e))) :
    D.upIntegralForms ι W =
      ((X₀).algebraicModularForms D.sourceWeightRep).toSubmodule.restrictScalars
          (RingHom.integralScalarSubring ι) ⊓
        ((P.hostCMType (22 * D.e)).integralFormsAt D.sourceWeightDiagram 0 D.N ι
            (D.levelLatticeShift (D.conjInducedLevelPlaces ι) D.sourceRow) ⊓
          D.sourceForms.restrictScalars (RingHom.integralScalarSubring ι)).comap
          ((D.levelPrimeUp ι W ^ (2 ^ D.e / 2)).restrictScalars
            (RingHom.integralScalarSubring ι)) :=
  (rfl)

open Classical in
/-- A coinduced function lies in `𝒜′` exactly when it is a form and `Up^{m/2}` sends it to a
function that is integral at the base point `δ₀` and is a source form. -/
@[simp]
theorem mem_upIntegralForms (W : WeilData (P.hostCMType (22 * D.e)))
    {φ : Representation.coindV (X₀).finiteRationalEmbedding
      ((X₀).coefficientRep D.sourceWeightRep)} :
    φ ∈ D.upIntegralForms ι W ↔
      φ ∈ (X₀).algebraicModularForms D.sourceWeightRep ∧
        (D.levelPrimeUp ι W ^ (2 ^ D.e / 2)) φ ∈
            (P.hostCMType (22 * D.e)).integralFormsAt D.sourceWeightDiagram 0 D.N ι
              (D.levelLatticeShift (D.conjInducedLevelPlaces ι) D.sourceRow) ∧
          (D.levelPrimeUp ι W ^ (2 ^ D.e / 2)) φ ∈ D.sourceForms := by
  simp only [upIntegralForms, Submodule.mem_inf, Submodule.mem_comap,
    Submodule.restrictScalars_mem, Subrepresentation.mem_toSubmodule,
    LinearMap.restrictScalars_apply]

end Integral

end TauCeti.OneSidedBound.AdmissibleData
