/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.SourceForms
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.LatticeShift
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.LevelPrime.Induced
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.IntegralForms
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitPlace.SplitSet
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Data.ResidueAddChar
public import TauCeti.NumberTheory.NumberField.SplitsCompletely.PiIntegers
public import TauCeti.NumberTheory.ThetaLift.UpOperator

/-!
# The operator `Up` at the level prime

Let `D` be admissible data, `ι : ℂ → F` an embedding into a normed division ring over `ℚ_N`, and
`Σ_N` the conjugates of the primes above the level prime `N` induced through `ι`
(`TauCeti.OneSidedBound.AdmissibleData.conjInducedLevelPlaces`). Write `F_N = ∏_{w ∈ Σ_N} E_w`
and `𝒪_N = ∏_{w ∈ Σ_N} 𝒪_w` for its integers. Every place of `Σ_N` lies above `N`, which splits
completely, so reduction at every place is a reduction `𝒪_N → (ℤ/N)^{Σ_N}`
(`TauCeti.OneSidedBound.AdmissibleData.levelPrimeReduction`), the case `S = Σ_N` of
`IsDedekindDomain.FiniteAdeleRing.piIntegersToZMod`.

Let `κ` be a finite index type, `l : κ` a row, and `G_f` the finite adelic unitary group of the
standard definite space `I_κ`. Let `ρ` be a coefficient representation of the archimedean unitary
group on `W`. The *coinduced functions on `G_f`* are the functions `G_f → W` that are equivariant
under the rational points, which act on `W` through `ρ`; the forms on `I_κ` are their smooth
vectors. The group `GL_κ(F_N)` acts on the coinduced functions on `G_f` by right translation
through the embedding at the split places `Σ_N`, conjugated by the point
`δ = levelLatticeShift Σ_N l`. So a matrix is read in a basis of the lattice `L = δ 𝒪^κ` at `Σ_N`.
For the definite source space `X₀ = I_{n₀}`, the source weight and the marked row `l`, the point
`δ₀ = levelLatticeShift Σ_N l` is the base point and `L₀ = δ₀ 𝒪^{n₀}`; on this representation the
operator `Up` is the operator `TauCeti.ThetaLift.upOperator` for `diag(1, …, 1, N⁻¹)` at the marked
row, a chosen `Up`-family and the additive character `ψ_N(c) = ψ₀(-c/N)` of `(ℤ/N)^{Σ_N}`, where
`ψ₀` is the self-dual character of the finite adeles of a Weil datum and `c/N` is the finite adele
`TauCeti.residueOverN`; the character is defined for any finite set of places
(`TauCeti.WeilData.residueAddChar`). The representation and `Up` live on all coinduced functions on
`G_f`, of which the forms, the algebraic modular forms, are the smooth vectors. Finally `𝒜′` is the
`𝒪_ι`-module of the forms `φ` such that `Up^{m/2} φ` is a source form of gauge at most `1` at `δ₀`,
where `m = 2 ^ D.e` is the length of the chain and `𝒪_ι = {z : ℂ | ‖ι z‖ ≤ 1}`
(`RingHom.integralScalarSubring ι`) is the preimage under `ι` of the valuation ring of `F`.

## Main definitions

* `TauCeti.OneSidedBound.AdmissibleData.levelPrimeReduction`: the reduction `𝒪_N → (ℤ/N)^{Σ_N}`.
* `TauCeti.OneSidedBound.AdmissibleData.levelPrimeEmbed`: `GL_κ(F_N) → G_f`, read in a basis of
  `L = δ 𝒪^κ`, for any finite index type `κ` and row `l : κ`.
* `TauCeti.OneSidedBound.AdmissibleData.levelPrimeFormRep`: the coinduced functions on `G_f`,
  for any coefficient representation, as a representation of `GL_κ(F_N)`.
* `TauCeti.OneSidedBound.AdmissibleData.levelPrimeUpFamily`: a chosen `Up`-family.
* `TauCeti.OneSidedBound.AdmissibleData.levelPrimeUp`: the operator `Up`.
* `TauCeti.OneSidedBound.AdmissibleData.upIntegralForms`: the module `𝒜′`.

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.levelPrimeEmbed_injective`: the embedding is injective.
* `TauCeti.OneSidedBound.AdmissibleData.isUpFamily_levelPrimeUpFamily`: the chosen family is an
  `Up`-family; it is the identity off the vectors with unit marked entry
  (`TauCeti.OneSidedBound.AdmissibleData.levelPrimeUpFamily_of_not_isUnit`).
* `TauCeti.OneSidedBound.AdmissibleData.mem_upIntegralForms`: membership in `𝒜′`.

## References

This follows `New.Data.conjEmbedGL`, `New.Data.formRepAtN` and `New.Data.upIntegralForms` of
`grh/src/New/UpperBound/Divisibility/SetupAtLevel.lean`, and `New.IsSplitLevel.reduction`,
`New.IsSplitLevel.psiN` and `New.IsSplitLevel.upOperator` of
`grh/src/New/UpperBound/Objects/LiftLawsModuloN.lean`, in
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at commit
`72fead102f663d5c7a407964a13dc0cf9d977207` (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public noncomputable section

open IsDedekindDomain HeightOneSpectrum FiniteAdeleRing Matrix NumberField
open TauCeti.DualWeylModule
open scoped NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {C : ℝ≥0} {x : ℕ} (D : AdmissibleData P C x)

local notation "E" => P.hostField (22 * D.e)
local notation "n₀" => ((3 : ℕ) ^ D.e' + 1 - 2 ^ D.e)
local notation "X₀" => FramedHermitianSpace.standard (P.hostField (22 * D.e)) (Fin n₀)

section Up

variable {F : Type*} [NormedDivisionRing F] [Fact D.N.Prime] [NormedAlgebra ℚ_[D.N] F]
  (ι : ℂ →+* F) {κ : Type*} [Fintype κ] [DecidableEq κ]

local notation "Σ_N" =>
  ((D.conjInducedLevelPlaces ι : Finset (HeightOneSpectrum (𝓞 E))) : Set (HeightOneSpectrum (𝓞 E)))

/-- The reduction `∏_{w ∈ Σ_N} 𝒪_w → (ℤ/N)^{Σ_N}`: every place of `Σ_N` lies above the level
prime `N`, which splits completely, so its residue field is `ℤ/N`. -/
abbrev levelPrimeReduction : piIntegers E Σ_N →+* (Σ_N → ZMod D.N) :=
  piIntegersToZMod E Σ_N (fun _ hw ↦ liesOver_of_mem_conjInducedLevelPlaces (Finset.mem_coe.mp hw))
    D.ncard_primesOver_levelPrime

/-- The embedding `GL_κ(∏_{w ∈ Σ_N} E_w) → G_f` at the split places `Σ_N`, conjugated by the
point `δ = levelLatticeShift Σ_N l` for a row `l`: a matrix `a` goes to `δ i_{Σ_N}(a) δ⁻¹`, so
`a` is read in a basis of the lattice `L = δ 𝒪^κ` at `Σ_N`. -/
def levelPrimeEmbed (l : κ) :
    GL κ (∀ w : Σ_N, w.val.adicCompletion E) →* finiteAdelicUnitaryGroup E κ :=
  (MulAut.conj (D.levelLatticeShift (D.conjInducedLevelPlaces ι) l)).toMonoidHom.comp
    (finiteAdelicUnitaryGroup.ofSplitSet E κ (D.conjInducedLevelPlaces ι).finite_toSet
      fun _ hw ↦ Finset.mem_coe.not.mpr
        (conjPlace_notMem_conjInducedLevelPlaces (Finset.mem_coe.mp hw)))

/-- The embedding at `Σ_N` in a basis of `L` is the embedding `i_{Σ_N}` followed by conjugation
by `δ`. -/
theorem levelPrimeEmbed_def (l : κ) :
    D.levelPrimeEmbed ι l =
      (MulAut.conj (D.levelLatticeShift (D.conjInducedLevelPlaces ι) l)).toMonoidHom.comp
        (finiteAdelicUnitaryGroup.ofSplitSet E κ (D.conjInducedLevelPlaces ι).finite_toSet
          fun _ hw ↦ Finset.mem_coe.not.mpr
            (conjPlace_notMem_conjInducedLevelPlaces (Finset.mem_coe.mp hw))) :=
  (rfl)

/-- The embedding at `Σ_N` in a basis of `L` is `a ↦ δ i_{Σ_N}(a) δ⁻¹`. -/
theorem levelPrimeEmbed_apply (l : κ) (a : GL κ (∀ w : Σ_N, w.val.adicCompletion E)) :
    D.levelPrimeEmbed ι l a =
      D.levelLatticeShift (D.conjInducedLevelPlaces ι) l *
        finiteAdelicUnitaryGroup.ofSplitSet E κ (D.conjInducedLevelPlaces ι).finite_toSet
          (fun _ hw ↦ Finset.mem_coe.not.mpr
        (conjPlace_notMem_conjInducedLevelPlaces (Finset.mem_coe.mp hw))) a *
        (D.levelLatticeShift (D.conjInducedLevelPlaces ι) l)⁻¹ := by
  rw [levelPrimeEmbed, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]

/-- The embedding at `Σ_N` in a basis of `L` is injective. -/
theorem levelPrimeEmbed_injective (l : κ) : Function.Injective (D.levelPrimeEmbed ι l) :=
  (MulAut.conj _).injective.comp (finiteAdelicUnitaryGroup.ofSplitSet_injective _ _)

open Classical in
/-- A chosen `Up`-family at the marked row for the reduction at `Σ_N`: integral matrices `g y`
whose reductions have `y` as marked column and marked row, whenever the marked entry of `y` is a
unit, and the identity on the other vectors, which `Up` does not use. -/
def levelPrimeUpFamily (y : Fin n₀ → Σ_N → ZMod D.N) : GL (Fin n₀) (piIntegers E Σ_N) :=
  if IsUnit (y D.sourceRow) then
    (ThetaLift.exists_isUpFamily (D.levelPrimeReduction ι) (piIntegersToZMod_surjective _ _)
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
    (piIntegersToZMod_surjective _ _) D.sourceRow).choose_spec
  exact ⟨fun y hy ↦ by rw [levelPrimeUpFamily, ite_eq_left hy]; exact h.col_eq y hy,
    fun y hy ↦ by rw [levelPrimeUpFamily, ite_eq_left hy]; exact h.row_eq y hy⟩

section FormRep

variable {A W : Type*} [CommSemiring A] [AddCommMonoid W] [Module A W]
  (ρ : Representation A (infiniteAdelicUnitaryGroup (P.hostField (22 * D.e)) (1 : κ → ℤˣ)) W)

/-- The functions `G_f → W` on the finite adelic unitary group `G_f` of the standard definite
space `I_κ`, coinduced from the coefficient representation of `ρ` on the rational points (the forms
on `I_κ` are their smooth vectors), as a representation of `GL_κ(∏_{w ∈ Σ_N} E_w)` acting by right
translation in a basis of `L = δ 𝒪^κ`, where `δ = levelLatticeShift Σ_N l`. -/
def levelPrimeFormRep (l : κ) : Representation A (GL κ (∀ w : Σ_N, w.val.adicCompletion E))
    (Representation.coindV (FramedHermitianSpace.standard E κ).finiteRationalEmbedding
      ((FramedHermitianSpace.standard E κ).coefficientRep ρ)) :=
  (Representation.coind (FramedHermitianSpace.standard E κ).finiteRationalEmbedding
    ((FramedHermitianSpace.standard E κ).coefficientRep ρ)).comp (D.levelPrimeEmbed ι l)

/-- The action at `Σ_N` in a basis of `L` is the right translation action of `G_f` on the
coinduced functions on `G_f`, composed with the embedding at `Σ_N`. -/
theorem levelPrimeFormRep_def (l : κ) :
    D.levelPrimeFormRep ι ρ l =
      (Representation.coind (FramedHermitianSpace.standard E κ).finiteRationalEmbedding
        ((FramedHermitianSpace.standard E κ).coefficientRep ρ)).comp (D.levelPrimeEmbed ι l) :=
  (rfl)

/-- A matrix `a` at `Σ_N` acts on coinduced functions on `G_f` by right translation by
`δ i_{Σ_N}(a) δ⁻¹`. -/
theorem levelPrimeFormRep_apply_apply (l : κ) (a : GL κ (∀ w : Σ_N, w.val.adicCompletion E))
    (φ : Representation.coindV (FramedHermitianSpace.standard E κ).finiteRationalEmbedding
      ((FramedHermitianSpace.standard E κ).coefficientRep ρ))
    (g : finiteAdelicUnitaryGroup E κ) :
    (D.levelPrimeFormRep ι ρ l a φ).val g = φ.val (g * D.levelPrimeEmbed ι l a) := by
  simp [levelPrimeFormRep]

end FormRep

variable [DecidableEq (InfinitePlace (P.hostField (22 * D.e)))]
  [∀ τ : InfinitePlace (P.hostField (22 * D.e)),
    DecidableEq (BoundedSSYT ((3 : ℕ) ^ D.e' + 1 - 2 ^ D.e) (D.sourceWeightDiagram τ))]

open Classical in
/-- **The operator `Up` at the level prime** on the coinduced functions of the source weight on
the finite adelic unitary group `G_f` of `X₀`:
`Up = π(diag(1, …, 1, N⁻¹)) ∑_y ψ_N(y_l) π(g_y)`, where `π` is the action of `GL` at `Σ_N` in a
basis of `L₀`, `N⁻¹` sits at the marked row `l`, `g` is the chosen `Up`-family and `y` runs over
the vectors of `((ℤ/N)^{Σ_N})^{n₀}` whose marked entry `y_l` is a unit. -/
def levelPrimeUp (W : WeilData (P.hostCMType (22 * D.e))) :
    Module.End ℂ (Representation.coindV (X₀).finiteRationalEmbedding
      ((X₀).coefficientRep D.sourceWeightRep)) :=
  ThetaLift.upOperator (D.levelPrimeFormRep ι D.sourceWeightRep D.sourceRow)
    (GeneralLinearGroup.diagonal fun i ↦ if i = D.sourceRow then
      Units.map (algebraMap E _).toMonoidHom
        (Units.mk0 (D.N : E) (Nat.cast_ne_zero.mpr D.prime_N.ne_zero)) else 1)⁻¹
    D.sourceRow (D.levelPrimeUpFamily ι) (W.residueAddChar (D.conjInducedLevelPlaces ι) D.N)

open Classical in
/-- `Up` is the operator `TauCeti.ThetaLift.upOperator` of the action at `Σ_N` in a basis of
`L₀`, for `diag(1, …, 1, N⁻¹)`, the chosen `Up`-family and the character `ψ_N`. -/
theorem levelPrimeUp_def (W : WeilData (P.hostCMType (22 * D.e))) :
    D.levelPrimeUp ι W =
      ThetaLift.upOperator (D.levelPrimeFormRep ι D.sourceWeightRep D.sourceRow)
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
/-- A coinduced function on `G_f` lies in `𝒜′` exactly when it is a form and `Up^{m/2}` sends it
to a function that is integral at the base point `δ₀` and is a source form. -/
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
