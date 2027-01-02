/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.HeckePolynomial.Lift
public import TauCeti.NumberTheory.ModularForms.ThetaLift.DescentLevel.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.Weight
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Determinant
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Edge
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Data
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.BaseChange
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.Restriction
public import TauCeti.RepresentationTheory.DiscreteSeries.BlockRule
import TauCeti.Algebra.Ring.Int.Units
import TauCeti.Data.Finset.Basic
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.TameModulus
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic

/-!
# Descent pairs

A descent pair `O` (`TauCeti.ThetaLift.DescentPair`) over a CM field `E` with CM type `Φ`
consists of

* the level places: finite sets of chosen places `C` and twist places `Q` of `E`, disjoint, with
  no level place equal to its own conjugate or to the conjugate of another;
* a hermitian space `W` with an adelic frame, of rank `r` (a finite type) and signs `ε`, with a
  numbering of its basis vectors;
* an embedding `r ↪ Fin n` into the basis of the definite space `V = I_n`, with `card r < n`;
* column counts `k⁺(τ, i)` and `k⁻(τ, i)` at the infinite places `τ`, for heights `0 < i < n`;
* a character `μ` of the norm-one ideles, trivial on the rational ones, of weight `e_μ` with tame
  part `(ψ_w)` at the level places.

Attached to it are the level `K_O` (`TauCeti.ThetaLift.DescentPair.levelGroup`), the descent level
`TauCeti.ThetaLift.descentLevel` for the image of `r` in the basis of `V`, with its character
`k ↦ ∏_{w ∈ Q} ψ_w⁻¹(det k_{w,00})` (`TauCeti.ThetaLift.DescentPair.levelChar`), the pullback
along reduction of the residue characters `ψ_w⁻¹ ∘ det ∘ (·)_{00}` on the block upper triangular
groups at the twist places (`TauCeti.ThetaLift.DescentPair.residueLevelChar`); the weight
`(c_O, e_O)` with `c_O(τ, i) = k⁺(τ, i) + k⁻(τ, n - i)` and `e_O(τ) = -∑_{1 ≤ i < n} k⁻(τ, i)`;
the representation `z ↦ ρ_{c_O,e_O}(conj z)` of `U(n)^Φ` of this weight
(`TauCeti.ThetaLift.DescentPair.weightRep`, an instance of `TauCeti.CMType.columnWeightRep`);
the forms on `V` of this weight, of level `K_O` with this character
(`TauCeti.ThetaLift.DescentPair.formsV`); the
doubled parameter `l_O` of the weight (`TauCeti.ThetaLift.DescentPair.paramV`); the parameters on
`W` that fit the pair (`TauCeti.ThetaLift.DescentPair.FitsParams`); the characters
`ν_W = υ^{r₋}` and `ν_V = μ υ^{⌊n/2⌋}` (`TauCeti.ThetaLift.DescentPair.charW`,
`TauCeti.ThetaLift.DescentPair.charV`, and as norm-one automorphic characters
`TauCeti.ThetaLift.DescentPair.charWAut`, `TauCeti.ThetaLift.DescentPair.charVAut`), read through
their values `χ(ϖ_w) q^{m/2}` at uniformisers
(`TauCeti.WeilData.frobeniusValue`); and the lift Hecke polynomials of forms on `V`
(`TauCeti.ThetaLift.DescentPair.HasLiftHeckePolynomial`), indexed by the split places `w` such
that neither `w` nor its conjugate is a level place
(`TauCeti.ThetaLift.DescentPair.liftPlaces`), stated through the q-Pochhammer product
`TauCeti.qPochhammer` and the reflected Hecke polynomial `TauCeti.glnHeckePolynomial`.

## Main results

* `TauCeti.ThetaLift.DescentPair.paramV_eq`: `l_O` is twice the Harish-Chandra parameter of
  `μ = columnEmbeddingWeight n c_O e_O`, the highest weight of the Weyl modules from which
  `weightRep` is built, before the pullback by entrywise conjugation.
* `TauCeti.ThetaLift.DescentPair.strictAnti_paramV`: the entries of `l_O` at an infinite place are
  strictly decreasing.
* `TauCeti.ThetaLift.DescentPair.card_signs_eq_one_add_negCount`: the numbers of basis vectors of
  `W` of signs `1` and `-1` add up to the rank.
* `TauCeti.ThetaLift.DescentPair.levelChar_eq_prod_residueLevelChar`: the level character is the
  product of the residue characters of the reductions at the twist places.
* `TauCeti.ThetaLift.DescentPair.levelGroup_eq_residueLevel`,
  `TauCeti.ThetaLift.DescentPair.levelChar_eq_residueLevelGroupChar`: the level is the residue
  level of `residueLevelGroup` at the level places, and its character is the character
  `residueLevelGroupChar` of the reductions.
* `TauCeti.ThetaLift.DescentPair.residuePi_columnFixingPlaces_surjective`: reduction at the level
  places is surjective.
* `TauCeti.ThetaLift.DescentPair.FitsParams.numbering_injOn`,
  `TauCeti.ThetaLift.DescentPair.FitsParams.numbering_lt`,
  `TauCeti.ThetaLift.DescentPair.FitsParams.existsUnique_numbering`: for a fitting parameter the
  numbering of the vectors of each sign is injective with values below the number of vectors of
  that sign, and takes every such value exactly once.
* `TauCeti.ThetaLift.DescentPair.FitsParams.paramsCorrespond`: a fitting parameter and `l_O`
  correspond (`TauCeti.ParamsCorrespond`).
* `TauCeti.ThetaLift.DescentPair.inf_supportedOn_compl_levelPlaces_le_levelGroup`,
  `TauCeti.ThetaLift.DescentPair.levelChar_eq_one_of_mem_supportedOn`: the level contains the
  integral points supported off the level places, and the level character is trivial on the
  elements of the level supported off the twist places.
* `TauCeti.ThetaLift.DescentPair.coind_apply_eq_of_mem_supportedOn`: these points fix the forms of
  the pair.
* `TauCeti.ThetaLift.DescentPair.sphericalSubgroup_le_levelGroup`,
  `TauCeti.ThetaLift.DescentPair.levelChar_eq_one_of_mem_sphericalSubgroup`,
  `TauCeti.ThetaLift.DescentPair.levelGroup_le_integralOn`: at a place `w` of `liftPlaces`, the
  level contains `K_w`, the level character is trivial on `K_w`, and the level is integral.
* `TauCeti.ThetaLift.DescentPair.charVAut_detNormOneIdele_eq_one`: `charVAut` is trivial on
  determinants of integral points that reduce to the identity at the level places.
* `TauCeti.ThetaLift.DescentPair.HasLiftHeckePolynomial.eq`: a nonzero form has the lift Hecke
  polynomial of at most one family `z(w)` indexed by `liftPlaces`, the split places `w` such that
  neither `w` nor its conjugate is a level place; there the Hecke polynomials are unique.

## Provenance

The definitions follow `New.DescentPair`, `New.DescentPair.levelGroup`,
`New.DescentPair.residueLevelChar`, `New.DescentPair.levelChar`, `New.DescentPair.columnCount`,
`New.DescentPair.detExp`, `New.DescentPair.FormV`, `New.DescentPair.charW`,
`New.DescentPair.charV`, `New.DescentPair.HasLiftHeckePolynomial`, `New.DescentPair.paramV` and
`New.DescentPair.FitsParams` in `grh/src/New/UpperBound/Objects/AuxiliaryPair.lean` of
lsernau/grh-lean at revision `72fead1` (Apache 2.0, Copyright 2026 Anthropic, PBC). Here the level
places are finite sets of places rather than indexed families, the basis of `V` is `Fin n`, and the
residue character is applied directly on the level, as in `TauCeti.ThetaLift.descentLevelChar`,
and lives on the twist places only (`TauCeti.ThetaLift.DescentPair.residueLevelChar`).

The level at a place off the level (`TauCeti.ThetaLift.DescentPair.sphericalSubgroup_le_levelGroup`
and `TauCeti.ThetaLift.DescentPair.levelChar_eq_one_of_mem_sphericalSubgroup`) is adapted from the
hypotheses discharged for `New.DescentPair.heckePolyOnForms`, and the reading of the level as a
residue level (`TauCeti.ThetaLift.DescentPair.residueLevelGroup`,
`TauCeti.ThetaLift.DescentPair.residueLevelGroupChar` and
`TauCeti.ThetaLift.DescentPair.levelChar_eq_residueLevelGroupChar`) from
`New.DescentPair.residueLevelChar_firstBlockHom_conj` and its residue level data, in
`src/New/UpperBound/Objects/AuxiliaryPair.lean` of leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public noncomputable section

open IsDedekindDomain Matrix NumberField Representation TauCeti.GlobalNumberFields
open TauCeti.DiscreteSeries
open scoped WithZero

namespace TauCeti.ThetaLift

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

local notation "E⁺" => maximalRealSubfield E
local notation "U" => MonoidHom.ker
  (ideleNormMap (maximalRealSubfield E) E : IdeleGroup (𝓞 E) E →* IdeleGroup (𝓞 E⁺) E⁺)

/-- The units of the residue field of `E` at a finite place `w`. -/
local notation "𝔽ˣ" w => (IsLocalRing.ResidueField (HeightOneSpectrum.adicCompletionIntegers E w))ˣ

/-- A descent pair: disjoint finite sets of chosen and twist places, none conjugate to itself or to
another; a hermitian space `W` of rank `r` with signs, an embedding of the basis indices of `W` in
those of `V = I_n` with `card r < n`, and a numbering of the basis of `W`; column counts `k⁺` and
`k⁻`, zero outside the heights `0 < i < n`; and an automorphic character `μ` of the norm-one
ideles with weight `e_μ` and tame part `(ψ_w)` at the level places, read in the CM type `Φ`. -/
@[ext]
structure DescentPair (Φ : CMType E) (r : Type*) [Fintype r] [DecidableEq r] (n : ℕ) where
  /-- The chosen places `C`. -/
  chosen : Finset (HeightOneSpectrum (𝓞 E))
  /-- The twist places `Q`. -/
  twist : Finset (HeightOneSpectrum (𝓞 E))
  /-- No place is both chosen and a twist place. -/
  disjoint : Disjoint chosen twist
  /-- The conjugate of a level place is not a level place: no level place is fixed by
  conjugation, and no two are conjugate. -/
  conjPlace_notMem (w : HeightOneSpectrum (𝓞 E)) :
    w ∈ chosen.disjUnion twist disjoint → w.conjPlace ∉ chosen.disjUnion twist disjoint
  /-- The signs `ε` of the basis vectors of `W`. -/
  signs : r → ℤˣ
  /-- The hermitian space `W` with an adelic frame of signs `ε`. -/
  space : FramedHermitianSpace E signs
  /-- The numbering of the basis vectors of `W`. -/
  numbering : r → ℕ
  /-- The embedding of the basis indices of `W` in those of `V = I_n`. -/
  embedding : r ↪ Fin n
  /-- `W` has smaller rank than `V`. -/
  card_lt : Fintype.card r < n
  /-- `k⁺(τ, i)`: the number of columns of height `i` at `τ` for the sign `1`. -/
  colsPlus : InfinitePlace E → ℕ → ℕ
  /-- `k⁻(τ, i)`: the number of columns of height `i` at `τ` for the sign `-1`. -/
  colsMinus : InfinitePlace E → ℕ → ℕ
  /-- `k⁺(τ, i) = 0` unless `0 < i < n`. -/
  colsPlus_eq_zero_of_notMem (τ : InfinitePlace E) {i : ℕ} : i ∉ Set.Ioo 0 n → colsPlus τ i = 0
  /-- `k⁻(τ, i) = 0` unless `0 < i < n`. -/
  colsMinus_eq_zero_of_notMem (τ : InfinitePlace E) {i : ℕ} : i ∉ Set.Ioo 0 n → colsMinus τ i = 0
  /-- The character `μ` of the norm-one ideles. -/
  character : U →ₜ* Circle
  /-- `μ` is trivial on the rational norm-one ideles. -/
  apply_principal (x : U) (hx : x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E) : character x = 1
  /-- The weight `e_μ` of `μ`. -/
  weight : InfinitePlace E → ℤ
  /-- The tame part `(ψ_w)` of `μ` at the level places. -/
  tamePart (w : chosen.disjUnion twist disjoint) : (𝔽ˣ w.val) →* Circle
  /-- `μ` has weight `e_μ` and tame part `(ψ_w)`. -/
  hasWeightTamePart : Φ.HasWeightTamePart weight tamePart character

namespace DescentPair

variable {Φ : CMType E} {r : Type*} [Fintype r] [DecidableEq r] {n : ℕ} (O : DescentPair Φ r n)

/-! ### The level and its character -/

/-- The level places: the chosen places and the twist places. -/
def levelPlaces : Finset (HeightOneSpectrum (𝓞 E)) := O.chosen.disjUnion O.twist O.disjoint

/-- The level places are the disjoint union of the chosen places and the twist places, the
index set of `tamePart`. -/
theorem levelPlaces_def : O.levelPlaces = O.chosen.disjUnion O.twist O.disjoint :=
  (rfl)

/-- A level place is a chosen place or a twist place. -/
@[simp]
theorem mem_levelPlaces {w : HeightOneSpectrum (𝓞 E)} :
    w ∈ O.levelPlaces ↔ w ∈ O.chosen ∨ w ∈ O.twist :=
  Finset.mem_disjUnion

/-- The conjugate of a level place is not a level place. -/
theorem conjPlace_notMem_levelPlaces {w : HeightOneSpectrum (𝓞 E)} (hw : w ∈ O.levelPlaces) :
    w.conjPlace ∉ O.levelPlaces :=
  O.conjPlace_notMem w (O.levelPlaces_def ▸ hw)

/-- A level place is split: it is not its own conjugate. -/
theorem conjPlace_ne_of_mem_levelPlaces {w : HeightOneSpectrum (𝓞 E)} (hw : w ∈ O.levelPlaces) :
    w.conjPlace ≠ w :=
  fun h ↦ O.conjPlace_notMem_levelPlaces hw (by rwa [h])

/-- The tame part `ψ_w` of `μ` at a twist place `w`. -/
def twistTamePart (w : O.twist) : (𝔽ˣ w.val) →* Circle :=
  O.tamePart ⟨w.val, Finset.mem_disjUnion.mpr (.inr w.prop)⟩

/-- `ψ_w` at a twist place is the tame part at `w` as a level place. -/
theorem twistTamePart_def (w : O.twist) :
    O.twistTamePart w = O.tamePart ⟨w.val, Finset.mem_disjUnion.mpr (.inr w.prop)⟩ :=
  (rfl)

/-- The tame part `ψ_w` of `μ` at a chosen place `w`. -/
def chosenTamePart (w : O.chosen) : (𝔽ˣ w.val) →* Circle :=
  O.tamePart ⟨w.val, Finset.mem_disjUnion.mpr (.inl w.prop)⟩

/-- `ψ_w` at a chosen place is the tame part at `w` as a level place. -/
theorem chosenTamePart_def (w : O.chosen) :
    O.chosenTamePart w = O.tamePart ⟨w.val, Finset.mem_disjUnion.mpr (.inl w.prop)⟩ :=
  (rfl)

open Classical in
/-- The level `K_O`: the integral points whose reductions fix the basis vectors of `V` indexed by
the image of `r` at the chosen places, and preserve the span of the other basis vectors at the
twist places. -/
abbrev levelGroup : Subgroup (finiteAdelicUnitaryGroup E (Fin n)) :=
  descentLevel O.chosen O.twist (Set.range O.embedding)

open Classical in
/-- The character `k ↦ ∏_{w ∈ Q} ψ_w⁻¹(det k_{w,00})` of the level, where `k_{w,00}` is the
diagonal block, on the basis vectors indexed by the image of `r`, of the reduction of `k` at `w`. -/
def levelChar : O.levelGroup →* ℂ :=
  descentLevelChar fun w ↦ Circle.coeHom.comp (O.twistTamePart w)⁻¹

open Classical in
/-- The value of the level character is the product over the twist places of `ψ_w⁻¹` of the
determinant of the diagonal block indexed by the image of `r`. -/
@[simp]
theorem levelChar_apply (k : O.levelGroup) :
    O.levelChar k = ∏ w : O.twist, ((O.twistTamePart w)⁻¹ (GeneralLinearGroup.det
      (BlockTriangularGroup.diagBlock (descentLabel (Set.range O.embedding)) true
        (columnFixingLevelResidue w k))) : ℂ) := by
  rw [levelChar, descentLevelChar_apply]
  -- Mathlib's `Circle.coeHom_apply` is stated on `Submonoid.unitSphere ℂ`, the type underlying
  -- `Circle`, so `simp` does not fire on it; it applies by unification.
  exact Finset.prod_congr rfl fun w _ ↦ Circle.coeHom_apply _

open Classical in
/-- The residue character `ψ_w⁻¹(det k_{00})` at a twist place `w`, on the block upper triangular
group over the residue field at `w` (the residue factor of `levelGroup` at `w`), with `k_{00}` the
diagonal block indexed by the image of `r`. -/
def residueLevelChar (w : O.twist) : blockTriangularGroup (IsLocalRing.ResidueField
    (w.val.adicCompletionIntegers E)) (descentLabel (Set.range O.embedding)) →* ℂ :=
  (Circle.coeHom.comp (O.twistTamePart w)⁻¹).comp (GeneralLinearGroup.det.comp
    (BlockTriangularGroup.diagBlock (descentLabel (Set.range O.embedding)) true))

open Classical in
/-- The residue character at a twist place is `ψ_w⁻¹` of the determinant of the diagonal block
indexed by the image of `r`. -/
@[simp]
theorem residueLevelChar_apply (w : O.twist) (k : blockTriangularGroup (IsLocalRing.ResidueField
    (w.val.adicCompletionIntegers E)) (descentLabel (Set.range O.embedding))) :
    O.residueLevelChar w k = ((O.twistTamePart w)⁻¹ (GeneralLinearGroup.det
      (BlockTriangularGroup.diagBlock (descentLabel (Set.range O.embedding)) true k)) : ℂ) := by
  rw [residueLevelChar, MonoidHom.comp_apply, MonoidHom.comp_apply, MonoidHom.comp_apply]
  -- As in `levelChar_apply`, `Circle.coeHom_apply` applies by unification, not by `simp`.
  exact Circle.coeHom_apply _

/-- The level character is the pullback along reduction of the residue characters: its value is
the product over the twist places of the residue characters of the reductions. -/
theorem levelChar_eq_prod_residueLevelChar (k : O.levelGroup) :
    O.levelChar k = ∏ w : O.twist, O.residueLevelChar w (columnFixingLevelResidue w k) := by
  simp only [levelChar_apply, residueLevelChar_apply]

/-! ### The level as a residue level -/

/-- The general linear group `GL_n(k_w)` of the residue field at the level place `i`. -/
abbrev residueGL (i : O.chosen ⊕ O.twist) : Type :=
  GL (Fin n) (IsLocalRing.ResidueField
    ((columnFixingPlaces O.chosen O.twist i).adicCompletionIntegers E))

open Classical in
/-- The group of the reductions of the level `K_O` at the level places: at a chosen place the
matrices fixing the standard basis vectors indexed by the image of `r`, and at a twist place
the matrices preserving the span of the other basis vectors. -/
abbrev residueLevelGroup : Subgroup (∀ i, O.residueGL i) :=
  columnFixingResidueSubgroup O.chosen O.twist (Set.range O.embedding)
    (descentLabel (Set.range O.embedding))

/-- The level `K_O` is the residue level of `residueLevelGroup` at the level places. -/
theorem levelGroup_eq_residueLevel :
    O.levelGroup = residueLevel E (Fin n) (columnFixingPlaces O.chosen O.twist)
      O.residueLevelGroup :=
  columnFixingLevel_eq_residueLevel _ _ _ _

/-- The level subgroup of a descent pair is open. -/
theorem isOpen_levelGroup : IsOpen (O.levelGroup : Set (finiteAdelicUnitaryGroup E (Fin n))) := by
  rw [O.levelGroup_eq_residueLevel]
  exact (isUnitaryLevel_residueLevel
    (Set.finite_range (columnFixingPlaces O.chosen O.twist))).isOpen

open Classical in
/-- The component at a twist place `w` of an element of `residueLevelGroup`, a block upper
triangular matrix. -/
def residueLevelGroupProj (w : O.twist) : O.residueLevelGroup →*
    blockTriangularGroup (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E))
      (descentLabel (Set.range O.embedding)) :=
  ((Pi.evalMonoidHom O.residueGL (.inr w)).comp
    O.residueLevelGroup.subtype).codRestrict _ fun h ↦
      (mem_columnFixingResidueSubgroup_iff.mp h.property).2 w

open Classical in
/-- The component at a twist place `w` is the value of the family at `.inr w`. -/
@[simp]
theorem coe_residueLevelGroupProj_apply (w : O.twist) (h : O.residueLevelGroup) :
    (O.residueLevelGroupProj w h :
        GL (Fin n) (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E))) =
      (h : ∀ i, O.residueGL i) (Sum.inr w) :=
  (rfl)

/-- The character `h ↦ ∏_{w ∈ Q} ψ_w⁻¹(det h_{w,00})` of `residueLevelGroup`, of which the
level character `levelChar` is the pullback by reduction. -/
def residueLevelGroupChar : O.residueLevelGroup →* ℂ :=
  ∏ w : O.twist, (O.residueLevelChar w).comp (O.residueLevelGroupProj w)

/-- The value of `residueLevelGroupChar` is the product of the residue characters at the twist
places. -/
@[simp]
theorem residueLevelGroupChar_apply (h : O.residueLevelGroup) :
    O.residueLevelGroupChar h =
      ∏ w : O.twist, O.residueLevelChar w (O.residueLevelGroupProj w h) := by
  simp only [residueLevelGroupChar, _root_.prod_apply, MonoidHom.comp_apply]

open integralAdelicUnitaryGroup in
/-- The level character of an integral point is the character `residueLevelGroupChar` of its
reductions. -/
theorem levelChar_eq_residueLevelGroupChar (g : integralAdelicUnitaryGroup E (Fin n))
    (hg : (g : finiteAdelicUnitaryGroup E (Fin n)) ∈ O.levelGroup)
    (hgH : residuePi E (Fin n) (columnFixingPlaces O.chosen O.twist) g ∈ O.residueLevelGroup) :
    O.levelChar ⟨g, hg⟩ = O.residueLevelGroupChar
      ⟨residuePi E (Fin n) (columnFixingPlaces O.chosen O.twist) g, hgH⟩ := by
  rw [levelChar_eq_prod_residueLevelChar, residueLevelGroupChar_apply]
  refine Finset.prod_congr rfl fun w _ ↦ congrArg (O.residueLevelChar w) (Subtype.ext ?_)
  rw [coe_columnFixingLevelResidue_apply, coe_residueLevelGroupProj_apply]
  -- The right side is the component at `.inr w` of the reduction of `g`.
  change _ = residuePi E (Fin n) (columnFixingPlaces O.chosen O.twist) g (Sum.inr w)
  rw [residuePi_apply]
  -- Both sides are the reduction of `g` at `w`: `Subgroup.inclusion` does not change the point,
  -- and `columnFixingPlaces O.chosen O.twist (.inr w)` is `w.val` (`columnFixingPlaces_inr`).
  rfl

open integralAdelicUnitaryGroup in
/-- The character of a descent pair has open kernel. -/
theorem isOpen_ker_levelChar : IsOpen (O.levelChar.ker : Set O.levelGroup) := by
  let places := columnFixingPlaces O.chosen O.twist
  let K := residueLevel E (Fin n) places ⊥
  have hK : IsOpen (K : Set (finiteAdelicUnitaryGroup E (Fin n))) :=
    (isUnitaryLevel_residueLevel (H := ⊥) (Set.finite_range places)).isOpen
  refine Subgroup.isOpen_mono (H₁ := K.subgroupOf O.levelGroup) ?_
    (O.levelGroup.subgroupOf_isOpen K hK)
  intro g hg
  obtain ⟨hg₀, hg₁⟩ := (mem_residueLevel_iff (w := places) (H := ⊥)).mp hg
  let k : integralAdelicUnitaryGroup E (Fin n) := ⟨g, hg₀⟩
  have hk : residuePi E (Fin n) places k = 1 := Subgroup.mem_bot.mp hg₁
  have hm : residuePi E (Fin n) places k ∈ O.residueLevelGroup := by
    rw [hk]
    exact O.residueLevelGroup.one_mem
  have hone : (⟨residuePi E (Fin n) places k, hm⟩ : O.residueLevelGroup) = 1 := Subtype.ext hk
  rw [MonoidHom.mem_ker, O.levelChar_eq_residueLevelGroupChar k g.property hm, hone, map_one]

/-- Every chosen place and every twist place is a level place. -/
theorem columnFixingPlaces_mem_levelPlaces (i : O.chosen ⊕ O.twist) :
    columnFixingPlaces O.chosen O.twist i ∈ O.levelPlaces := by
  rcases i with w | w
  · exact O.mem_levelPlaces.mpr (.inl w.property)
  · exact O.mem_levelPlaces.mpr (.inr w.property)

open integralAdelicUnitaryGroup in
/-- Reduction at the level places is surjective on the integral points. -/
theorem residuePi_columnFixingPlaces_surjective :
    Function.Surjective (residuePi E (Fin n) (columnFixingPlaces O.chosen O.twist)) :=
  residuePi_surjective (columnFixingPlaces_injective O.disjoint) fun i j h ↦
    O.conjPlace_notMem_levelPlaces (O.columnFixingPlaces_mem_levelPlaces i)
      (h ▸ O.columnFixingPlaces_mem_levelPlaces j)

/-! ### The weight, the forms on `V` and the doubled parameter -/

/-- The column counts `c_O(τ, i) = k⁺(τ, i) + k⁻(τ, n - i)` of the weight of the forms on `V`. -/
def columnWeight (τ : InfinitePlace E) (i : ℕ) : ℕ := O.colsPlus τ i + O.colsMinus τ (n - i)

/-- `c_O(τ, i) = k⁺(τ, i) + k⁻(τ, n - i)`. -/
theorem columnWeight_def (τ : InfinitePlace E) (i : ℕ) :
    O.columnWeight τ i = O.colsPlus τ i + O.colsMinus τ (n - i) :=
  (rfl)

/-- The power `e_O(τ) = -∑_{1 ≤ i < n} k⁻(τ, i)` of the determinant in the weight of the forms
on `V`. -/
def detWeight (τ : InfinitePlace E) : ℤ := -∑ i ∈ Finset.Ico 1 n, (O.colsMinus τ i : ℤ)

/-- `e_O(τ) = -∑_{1 ≤ i < n} k⁻(τ, i)`. -/
theorem detWeight_def (τ : InfinitePlace E) :
    O.detWeight τ = -∑ i ∈ Finset.Ico 1 n, (O.colsMinus τ i : ℤ) :=
  (rfl)

/-- The representation `z ↦ ρ_{c_O,e_O}(conj z)` of `U(n)^Φ` of weight `(c_O, e_O)`. -/
abbrev weightRep :
    Representation ℂ (infiniteAdelicUnitaryGroup E (1 : Fin n → ℤˣ))
      (columnEmbeddingWeight n O.columnWeight O.detWeight).CoefficientSpace :=
  Φ.columnWeightRep n O.columnWeight O.detWeight

/-- The forms on `V = I_n` of the pair: the algebraic forms of weight `(c_O, e_O)` of level `K_O`
with the character of the pair. -/
abbrev formsV :
    Submodule ℂ (coindV (FramedHermitianSpace.standard E (Fin n)).finiteRationalEmbedding
      ((FramedHermitianSpace.standard E (Fin n)).coefficientRep O.weightRep)) :=
  (FramedHermitianSpace.standard E (Fin n)).algebraicModularFormsOfLevel O.weightRep O.levelGroup
    O.levelChar

/-- The doubled Harish-Chandra parameter `l_O` of the weight `(c_O, e_O)` on `V`: at `τ`, the
entry at `i` is `2 μ_i + n - 1 - 2 i` for the highest weight `μ` of `(c_O(τ), e_O(τ))`. -/
def paramV (τ : InfinitePlace E) (i : Fin n) : ℤ :=
  doubledHCParameter n (O.columnWeight τ) (O.detWeight τ) i

/-- The parameter `l_O` lists the doubled Harish-Chandra parameter of `(c_O, e_O)`. -/
theorem isDoubledHCParameter_paramV (τ : InfinitePlace E) :
    IsDoubledHCParameter (O.columnWeight τ) (O.detWeight τ) (O.paramV τ) :=
  isDoubledHCParameter_doubledHCParameter n (O.columnWeight τ) (O.detWeight τ)

/-- `l_O` is twice the Harish-Chandra parameter `μ + ρ` of `μ = columnEmbeddingWeight n c_O e_O`,
the highest weight of the Weyl module from which `weightRep` is built, before the pullback by
entrywise conjugation: `l_{O,τ,i} = 2 μ_{τ,i} + n - 1 - 2 i`. -/
theorem paramV_eq (τ : InfinitePlace E) (i : Fin n) :
    O.paramV τ i =
      2 * (columnEmbeddingWeight n O.columnWeight O.detWeight τ).val i + n - 1 - 2 * i := by
  rw [paramV, columnEmbeddingWeight_apply_coe, doubledHCParameter_def]

/-- The entries of `l_O` at an infinite place are strictly decreasing. -/
theorem strictAnti_paramV (τ : InfinitePlace E) : StrictAnti (O.paramV τ) :=
  (doubledHCParameter_strictAnti n (O.columnWeight τ) (O.detWeight τ)).comp_strictMono
    Fin.val_strictMono

/-! ### Parameters that fit the pair -/

/-- The number `r₋` of basis vectors of `W` of sign `-1`. -/
def negCount : ℕ := Fintype.card {c // O.signs c = -1}

/-- `r₋` is the number of basis vectors of sign `-1`. -/
theorem negCount_def : O.negCount = Fintype.card {c // O.signs c = -1} :=
  (rfl)

/-- The numbers of basis vectors of `W` of sign `1` and of sign `-1` add up to the rank. -/
theorem card_signs_eq_one_add_negCount :
    Fintype.card {c // O.signs c = 1} + O.negCount = Fintype.card r := by
  rw [negCount_def, Fintype.card_subtype, Fintype.card_subtype]
  simpa [Int.units_ne_iff_mul_eq_neg_one] using
    Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun c : r ↦ O.signs c = 1)

/-- A doubled parameter `l` on `W` fits the pair: at every infinite place `τ`, `l` (signs `ε`) and
`l_O` (signs `1`) satisfy the block rule for the weights `r₋` and `⌊n/2⌋ + e_μ(τ)`, with the gap
`500 (card r + n)³`; the numbering lists the basis vectors of each sign by decreasing `±l`; and
`k^±(τ, i) = 0` for `i` above the number of signs `±1` of `W`. -/
structure FitsParams (l : InfinitePlace E → r → ℤ) : Prop where
  /-- `l` and `l_O` correspond at every infinite place. -/
  isBlockRule (τ : InfinitePlace E) :
    IsBlockRule (500 * (Fintype.card r + n) ^ 3) O.signs 1 O.negCount
      ((n / 2 : ℕ) + O.weight τ) (l τ) (O.paramV τ)
  /-- The vectors of each sign `±1` are numbered from `0` by decreasing `±l`. -/
  numbering_eq (τ : InfinitePlace E) (c : r) :
    O.numbering c = (Finset.univ.filter fun c' : r ↦
      O.signs c' = O.signs c ∧ (O.signs c : ℤ) * l τ c < (O.signs c : ℤ) * l τ c').card
  /-- `k⁺(τ, i) = 0` above the number of signs `1` of `W`. -/
  colsPlus_eq_zero (τ : InfinitePlace E) (i : ℕ) :
    Fintype.card {c // O.signs c = 1} < i → O.colsPlus τ i = 0
  /-- `k⁻(τ, i) = 0` above the number `r₋` of signs `-1` of `W`. -/
  colsMinus_eq_zero (τ : InfinitePlace E) (i : ℕ) : O.negCount < i → O.colsMinus τ i = 0

namespace FitsParams

variable {O} {l : InfinitePlace E → r → ℤ}

/-- A fitting parameter `l` (signs `ε`) and `l_O` (signs `1`) correspond for the weights `r₋` and
`⌊n/2⌋ + e_μ(τ)`. -/
theorem paramsCorrespond (h : O.FitsParams l) :
    ParamsCorrespond (fun _ ↦ (O.negCount : ℤ)) (fun τ ↦ ((n / 2 : ℕ) : ℤ) + O.weight τ) l
      O.paramV O.signs 1 :=
  (paramsCorrespond_iff _ _ _ _).mpr fun τ ↦ by
    simpa only [Fintype.card_fin] using h.isBlockRule τ

/-- For a fitting parameter, of two vectors of the same sign `ε`, the one with the larger `ε l` at
some place has the smaller number. -/
theorem numbering_lt_numbering (h : O.FitsParams l) (τ : InfinitePlace E) {c d : r}
    (hcd : O.signs c = O.signs d) (hlt : (O.signs c : ℤ) * l τ c < (O.signs c : ℤ) * l τ d) :
    O.numbering d < O.numbering c := by
  rw [h.numbering_eq τ c, h.numbering_eq τ d, ← hcd]
  -- The vectors above `d` are those above `c` that lie above `d`; `d` itself is not one of them.
  have hsub : Finset.univ.filter (fun c' : r ↦ O.signs c' = O.signs c ∧
        (O.signs c : ℤ) * l τ d < (O.signs c : ℤ) * l τ c') =
      (Finset.univ.filter fun c' : r ↦ O.signs c' = O.signs c ∧
        (O.signs c : ℤ) * l τ c < (O.signs c : ℤ) * l τ c').filter
          fun c' ↦ (O.signs c : ℤ) * l τ d < (O.signs c : ℤ) * l τ c' := by
    rw [Finset.filter_filter]
    exact Finset.filter_congr fun c' _ ↦
      ⟨fun h ↦ ⟨⟨h.1, hlt.trans h.2⟩, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩
  rw [hsub]
  exact Finset.card_lt_card (Finset.filter_ssubset.mpr
    ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcd.symm, hlt⟩, lt_irrefl _⟩)

/-- For a fitting parameter, distinct vectors of the same sign have distinct numbers. -/
theorem numbering_injOn (h : O.FitsParams l) (ε : ℤˣ) :
    Set.InjOn O.numbering {c | O.signs c = ε} := by
  intro c hc d hd hn
  have hcd : O.signs c = O.signs d := hc.trans hd.symm
  obtain ⟨τ⟩ := (inferInstance : Nonempty (InfinitePlace E))
  by_contra hne
  have hl : (O.signs c : ℤ) * l τ c ≠ (O.signs c : ℤ) * l τ d := fun e ↦
    hne ((h.isBlockRule τ).left.injective (mul_left_cancel₀ (O.signs c).ne_zero e))
  rcases hl.lt_or_gt with hlt | hlt
  · exact (h.numbering_lt_numbering τ hcd hlt).ne' hn
  · exact (h.numbering_lt_numbering τ hcd.symm (by rwa [hcd] at hlt)).ne hn

/-- For a fitting parameter, the number of a vector is less than the number of vectors of its
sign. -/
theorem numbering_lt (h : O.FitsParams l) (c : r) :
    O.numbering c < Fintype.card {c' // O.signs c' = O.signs c} := by
  obtain ⟨τ⟩ := (inferInstance : Nonempty (InfinitePlace E))
  rw [h.numbering_eq τ c, Fintype.card_subtype, ← Finset.filter_filter]
  exact Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨c, by simp, lt_irrefl _⟩)

/-- For a fitting parameter, each `m` below the number of vectors of sign `ε` is the number of a
unique vector of sign `ε`. -/
theorem existsUnique_numbering (h : O.FitsParams l) (ε : ℤˣ) {m : ℕ}
    (hm : m < Fintype.card {c // O.signs c = ε}) :
    ∃! c : r, O.signs c = ε ∧ O.numbering c = m := by
  obtain ⟨τ⟩ := (inferInstance : Nonempty (InfinitePlace E))
  have hcard : m < (Finset.univ.filter fun c : r ↦ O.signs c = ε).card := by
    rwa [← Fintype.card_subtype]
  have hinj : Set.InjOn (fun c : r ↦ (ε : ℤ) * l τ c)
      (Finset.univ.filter fun c : r ↦ O.signs c = ε) :=
    ((mul_right_injective₀ ε.ne_zero).comp (h.isBlockRule τ).left.injective).injOn
  obtain ⟨c, hc, hcm⟩ := Finset.exists_card_filter_apply_lt_eq hinj hcard
  have hc' : O.signs c = ε := by simpa using hc
  have hnum : O.numbering c = m := by
    rw [h.numbering_eq τ c, hc', ← Finset.filter_filter]
    exact hcm
  exact ⟨c, ⟨hc', hnum⟩, fun c' hc'' ↦ h.numbering_injOn ε hc''.1 hc' (hc''.2.trans hnum.symm)⟩

end FitsParams

/-! ### The characters of `W` and `V` and the lift Hecke polynomials -/

/-- The character `ν_W = υ^{r₋}` of the norm-one ideles, for `υ` the splitting character of the
Weil data. -/
def charW (D : WeilData Φ) : normOneIdeles E⁺ E →ₜ* Circle :=
  HeckeCharacter.normOneRestriction D.υ ^ O.negCount

/-- `ν_W(x) = υ(x)^{r₋}`. -/
@[simp]
theorem charW_apply (D : WeilData Φ) (x : normOneIdeles E⁺ E) :
    O.charW D x = HeckeCharacter.normOneRestriction D.υ x ^ O.negCount :=
  pow_apply _ _ _

/-- The character `ν_V = μ υ^{⌊n/2⌋}` of the norm-one ideles, the rank twist of `μ`. -/
def charV (D : WeilData Φ) : normOneIdeles E⁺ E →ₜ* Circle :=
  O.character.comp (normOneIdelesEquivKer E⁺ E).toContinuousMonoidHom *
    HeckeCharacter.normOneRestriction D.υ ^ (n / 2)

/-- `ν_V(x) = μ(x) υ(x)^{⌊n/2⌋}`. -/
@[simp]
theorem charV_apply (D : WeilData Φ) (x : normOneIdeles E⁺ E) :
    O.charV D x = O.character (normOneIdelesEquivKer E⁺ E x) *
      HeckeCharacter.normOneRestriction D.υ x ^ (n / 2) := by
  simp only [charV, mul_apply, ContinuousMonoidHom.coe_comp, Function.comp_apply,
    ContinuousMulEquiv.coe_toContinuousMonoidHom, pow_apply]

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
def charWAut (D : WeilData Φ) : HeckeCharacter.normOneAutomorphicCharacters E :=
  HeckeCharacter.circleNormOneAutomorphicCharacter (O.charW D)
    (O.charW_apply_of_mem_principalSubgroup D)

/-- The character `ν_V = μ υ^{⌊n/2⌋}` as a norm-one automorphic character. -/
def charVAut (D : WeilData Φ) : HeckeCharacter.normOneAutomorphicCharacters E :=
  HeckeCharacter.circleNormOneAutomorphicCharacter (O.charV D)
    (O.charV_apply_of_mem_principalSubgroup D)

/-- The value of `charWAut` at `x` is `ν_W(x)` viewed in `ℂˣ`. -/
@[simp]
theorem charWAut_apply (D : WeilData Φ) (x : normOneIdeles E⁺ E) :
    (O.charWAut D).val x = Circle.toUnits (O.charW D x) := by
  rw [charWAut, HeckeCharacter.circleNormOneAutomorphicCharacter_apply]

/-- The value of `charVAut` at `x` is `ν_V(x)` viewed in `ℂˣ`. -/
@[simp]
theorem charVAut_apply (D : WeilData Φ) (x : normOneIdeles E⁺ E) :
    (O.charVAut D).val x = Circle.toUnits (O.charV D x) := by
  rw [charVAut, HeckeCharacter.circleNormOneAutomorphicCharacter_apply]

/-- On an integral finite unitary matrix that reduces to the identity at the level places of `O`,
`O.charVAut D` evaluates to `1` on the determinant. -/
theorem charVAut_detNormOneIdele_eq_one (D : WeilData Φ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {a : finiteAdelicUnitaryGroup E ι}
    (ha : a ∈ residueLevel E ι (fun w : O.levelPlaces ↦ w.val) ⊥) :
    (O.charVAut D).val (finiteAdelicUnitaryGroup.detNormOneIdele E a) = 1 := by
  obtain ⟨ha, hred⟩ := mem_residueLevel_iff.1 ha
  rw [O.charVAut_apply, Units.ext_iff, Circle.toUnits_apply, Units.val_mk0, Units.val_one,
    O.charV_apply]
  have hdet : normOneIdelesEquivKer E⁺ E (finiteAdelicUnitaryGroup.detNormOneIdele E a) =
      finiteAdelicUnitaryGroup.detNormOne E ι (⟨a, ha⟩ : integralAdelicUnitaryGroup E ι) := by
    ext1
    rw [coe_normOneIdelesEquivKer_apply, finiteAdelicUnitaryGroup.coe_detNormOneIdele]
  have hchar : O.character
      (normOneIdelesEquivKer E⁺ E (finiteAdelicUnitaryGroup.detNormOneIdele E a)) = 1 := by
    rw [hdet, O.hasWeightTamePart.apply_detNormOne ⟨a, ha⟩]
    refine Finset.prod_eq_one fun v _ ↦ ?_
    have hv : integralAdelicUnitaryGroup.residueProj E ι v.val ⟨a, ha⟩ = 1 :=
      (integralAdelicUnitaryGroup.residuePi_apply ..).symm.trans <|
        congrFun (Subgroup.mem_bot.1 hred) ⟨v.val, by rw [O.levelPlaces_def]; exact v.property⟩
    rw [hv, map_one, map_one]
  have hυ : D.υ.normOneRestriction (finiteAdelicUnitaryGroup.detNormOneIdele E a) = 1 := by
    have h1 := D.isSplitting.normOneAutomorphicRestriction_detNormOne ha
    rw [HeckeCharacter.normOneAutomorphicRestriction_apply] at h1
    exact Circle.ext (by
      rw [HeckeCharacter.coe_normOneRestriction_apply, finiteAdelicUnitaryGroup.coe_detNormOneIdele,
        Circle.coe_one]
      exact (congrArg Units.val h1).trans Units.val_one)
  rw [hchar, hυ, one_pow, mul_one, Circle.coe_one]

/-- The places at which the lift Hecke polynomials are read: the split places `w` such that
neither `w` nor its conjugate is a level place. -/
def liftPlaces : Set (HeightOneSpectrum (𝓞 E)) :=
  {w | w.conjPlace ≠ w ∧ w ∉ O.levelPlaces ∧ w.conjPlace ∉ O.levelPlaces}

/-- A place is in `liftPlaces` when it is split and neither it nor its conjugate is a level
place. -/
@[simp]
theorem mem_liftPlaces {w : HeightOneSpectrum (𝓞 E)} :
    w ∈ O.liftPlaces ↔ w.conjPlace ≠ w ∧ w ∉ O.levelPlaces ∧ w.conjPlace ∉ O.levelPlaces :=
  Iff.rfl

/-- A place of `liftPlaces` is split. -/
theorem conjPlace_ne_of_mem_liftPlaces {w : HeightOneSpectrum (𝓞 E)} (hw : w ∈ O.liftPlaces) :
    w.conjPlace ≠ w :=
  (O.mem_liftPlaces.mp hw).1

/-- The conjugate of a place off the level is off the level. -/
theorem conjPlace_mem_liftPlaces {w : HeightOneSpectrum (𝓞 E)} (hw : w ∈ O.liftPlaces) :
    w.conjPlace ∈ O.liftPlaces := by
  obtain ⟨hw, hwL, hwL'⟩ := O.mem_liftPlaces.1 hw
  exact O.mem_liftPlaces.2 ⟨HeightOneSpectrum.conjPlace_conjPlace_ne hw, hwL', by simpa using hwL⟩

/-- A level place is neither a place `w` off the level nor its conjugate. -/
theorem notMem_pair_of_mem_liftPlaces {w u : HeightOneSpectrum (𝓞 E)} (hw : w ∈ O.liftPlaces)
    (hu : u ∈ O.levelPlaces) : u ∉ ({w, w.conjPlace} : Set (HeightOneSpectrum (𝓞 E))) := by
  obtain ⟨-, hwL, hwL'⟩ := O.mem_liftPlaces.mp hw
  rintro (rfl | rfl)
  exacts [hwL hu, hwL' hu]

open finiteAdelicUnitaryGroup integralAdelicUnitaryGroup in
/-- An integral point supported off the level places lies in the level `K_O`. -/
theorem inf_supportedOn_compl_levelPlaces_le_levelGroup :
    integralAdelicUnitaryGroup E (Fin n) ⊓ supportedOn E (Fin n) (↑O.levelPlaces)ᶜ ≤
      O.levelGroup := by
  rw [O.levelGroup_eq_residueLevel]
  exact (inf_le_inf_left _ (supportedOn_mono (Set.compl_subset_compl.mpr
    (Set.range_subset_iff.mpr O.columnFixingPlaces_mem_levelPlaces)))).trans
    inf_supportedOn_compl_le_residueLevel

/-- Every twist place is a level place. -/
theorem twist_subset_levelPlaces : O.twist ⊆ O.levelPlaces :=
  fun _ hu ↦ O.mem_levelPlaces.mpr (.inr hu)

open finiteAdelicUnitaryGroup integralAdelicUnitaryGroup in
/-- The level character is trivial on the elements of the level supported off the twist
places. -/
theorem levelChar_eq_one_of_mem_supportedOn (k : O.levelGroup)
    (hk : (k : finiteAdelicUnitaryGroup E (Fin n)) ∈ supportedOn E (Fin n) (↑O.twist)ᶜ) :
    O.levelChar k = 1 := by
  rw [levelChar_apply]
  refine Finset.prod_eq_one fun u _ ↦ ?_
  have : columnFixingLevelResidue u k = 1 := by
    apply Subtype.ext
    rw [coe_columnFixingLevelResidue_apply]
    exact residueProj_eq_one_of_mem_supportedOn (by rwa [Subgroup.coe_inclusion])
      (Set.notMem_compl_iff.2 (Finset.mem_coe.2 u.property))
  simp [this]

/-- The forms of the pair are fixed by the integral points supported off the level places. -/
theorem coind_apply_eq_of_mem_supportedOn {g : finiteAdelicUnitaryGroup E (Fin n)}
    (hg : g ∈ integralAdelicUnitaryGroup E (Fin n) ⊓
      finiteAdelicUnitaryGroup.supportedOn E (Fin n) (↑O.levelPlaces)ᶜ) (y : O.formsV) :
    coind (FramedHermitianSpace.standard E (Fin n)).finiteRationalEmbedding
      ((FramedHermitianSpace.standard E (Fin n)).coefficientRep O.weightRep) g y = y := by
  have h := mem_weightSpace.1
    ((FramedHermitianSpace.standard E (Fin n)).algebraicModularFormsOfLevel_le_weightSpace
      O.weightRep O.levelChar y.property) ⟨g, O.inf_supportedOn_compl_levelPlaces_le_levelGroup hg⟩
  rwa [O.levelChar_eq_one_of_mem_supportedOn ⟨g, _⟩ (finiteAdelicUnitaryGroup.supportedOn_mono
    (Set.compl_subset_compl.mpr (Finset.coe_subset.mpr O.twist_subset_levelPlaces))
    (Subgroup.mem_inf.1 hg).2), one_smul] at h

/-- For `w` off the level, the places `w` and `conj w` are not level places. -/
theorem pair_subset_compl_levelPlaces {w : HeightOneSpectrum (𝓞 E)} (hw : w ∈ O.liftPlaces) :
    {w, w.conjPlace} ⊆ (↑O.levelPlaces : Set (HeightOneSpectrum (𝓞 E)))ᶜ :=
  fun _ hu hmem ↦ O.notMem_pair_of_mem_liftPlaces hw hmem hu

open finiteAdelicUnitaryGroup in
/-- For `w` off the level, `K_w` lies in the level `K_O`. -/
theorem sphericalSubgroup_le_levelGroup {w : HeightOneSpectrum (𝓞 E)} (hw : w ∈ O.liftPlaces) :
    sphericalSubgroup E (Fin n) w (O.conjPlace_ne_of_mem_liftPlaces hw) ≤ O.levelGroup :=
  ((sphericalSubgroup_eq _).trans_le
    (inf_le_inf_left _ (supportedOn_mono (O.pair_subset_compl_levelPlaces hw)))).trans
    O.inf_supportedOn_compl_levelPlaces_le_levelGroup

open finiteAdelicUnitaryGroup in
/-- For `w` off the level, the level character is trivial on `K_w`. -/
theorem levelChar_eq_one_of_mem_sphericalSubgroup {w : HeightOneSpectrum (𝓞 E)}
    (hw : w ∈ O.liftPlaces) (k : O.levelGroup)
    (hk : (k : finiteAdelicUnitaryGroup E (Fin n)) ∈
      sphericalSubgroup E (Fin n) w (O.conjPlace_ne_of_mem_liftPlaces hw)) :
    O.levelChar k = 1 :=
  O.levelChar_eq_one_of_mem_supportedOn k <| supportedOn_mono
    ((O.pair_subset_compl_levelPlaces hw).trans
      (Set.compl_subset_compl.mpr (Finset.coe_subset.mpr O.twist_subset_levelPlaces)))
    ((sphericalSubgroup_eq _).le hk).2

/-- The level `K_O` is integral at every set of places. -/
theorem levelGroup_le_integralOn (S : Set (HeightOneSpectrum (𝓞 E))) :
    O.levelGroup ≤ finiteAdelicUnitaryGroup.integralOn E (Fin n) S :=
  (isUnitaryLevel_columnFixingLevel _ _ _ _).le_integralAdelicUnitaryGroup.trans
    (finiteAdelicUnitaryGroup.integralAdelicUnitaryGroup_le_integralOn S)

/-- A form `y` on `V` has the lift Hecke polynomial of `z`: at every place `w` of `liftPlaces`
(split, with neither `w` nor its conjugate a level place), `y` is spherical at `w`, and for every
`T ∈ ℂ` the operator `∑_{0 ≤ i ≤ n} (-T)^i q^{i(i-1)/2} T_{w,i}` acts on `y` by
`(ν T; q)_{n - card r} · H_{z(w)}(q^{n - card r} ν / ν' · T)`. Here `(x; q)_m` is the
q-Pochhammer product `qPochhammer`, `H_{z(w)}(X) = ∑_{0 ≤ i ≤ card r} (-X)^i q^{i(i-1)/2} z_i(w)`
is the reflected `glnHeckePolynomial`, `q` is the norm of `w`, and `ν`, `ν'` are the Frobenius
values (`TauCeti.WeilData.frobeniusValue`) of `ν_W` in rank `card r` and `ν_V` in rank `n` at the
given uniformiser `ϖ_w`. -/
def HasLiftHeckePolynomial (D : WeilData Φ)
    (ϖ : ∀ w : HeightOneSpectrum (𝓞 E), {π : (w.adicCompletion E)ˣ //
      (Valued.v : Valuation (w.adicCompletion E) ℤᵐ⁰).IsUniformizer (π : w.adicCompletion E)})
    (y : O.formsV) (z : O.liftPlaces → Fin (Fintype.card r + 1) → ℂ) : Prop :=
  ∀ w : O.liftPlaces,
    let π := coind (FramedHermitianSpace.standard E (Fin n)).finiteRationalEmbedding
      ((FramedHermitianSpace.standard E (Fin n)).coefficientRep O.weightRep)
    let hw := O.conjPlace_ne_of_mem_liftPlaces w.prop
    let q : ℂ := Nat.card (𝓞 E ⧸ w.val.asIdeal)
    let ν := D.frobeniusValue (O.charW D) (Fintype.card r) w.val (ϖ w.val)
    let ν' := D.frobeniusValue (O.charV D) n w.val (ϖ w.val)
    y.val ∈ π.splitSphericalVectors w.val hw ∧ ∀ T : ℂ,
      glnHeckePolynomialOperator q (fun i : Fin (n + 1) ↦ π.splitHeckeOperator w.val hw i) T
          y.val =
        (qPochhammer (ν * T) q (n - Fintype.card r) *
          ((glnHeckePolynomial (Fintype.card r) q (z w)).reflect (Fintype.card r)).eval
            (q ^ (n - Fintype.card r) * ν / ν' * T)) • y.val

/-- The defining property of `HasLiftHeckePolynomial`. -/
theorem hasLiftHeckePolynomial_iff (D : WeilData Φ)
    (ϖ : ∀ w : HeightOneSpectrum (𝓞 E), {π : (w.adicCompletion E)ˣ //
      (Valued.v : Valuation (w.adicCompletion E) ℤᵐ⁰).IsUniformizer (π : w.adicCompletion E)})
    (y : O.formsV) (z : O.liftPlaces → Fin (Fintype.card r + 1) → ℂ) :
    O.HasLiftHeckePolynomial D ϖ y z ↔ ∀ w : O.liftPlaces,
      let π := coind (FramedHermitianSpace.standard E (Fin n)).finiteRationalEmbedding
        ((FramedHermitianSpace.standard E (Fin n)).coefficientRep O.weightRep)
      let hw := O.conjPlace_ne_of_mem_liftPlaces w.prop
      let q : ℂ := Nat.card (𝓞 E ⧸ w.val.asIdeal)
      let ν := D.frobeniusValue (O.charW D) (Fintype.card r) w.val (ϖ w.val)
      let ν' := D.frobeniusValue (O.charV D) n w.val (ϖ w.val)
      y.val ∈ π.splitSphericalVectors w.val hw ∧ ∀ T : ℂ,
        glnHeckePolynomialOperator q (fun i : Fin (n + 1) ↦ π.splitHeckeOperator w.val hw i) T
            y.val =
          (qPochhammer (ν * T) q (n - Fintype.card r) *
            ((glnHeckePolynomial (Fintype.card r) q (z w)).reflect (Fintype.card r)).eval
              (q ^ (n - Fintype.card r) * ν / ν' * T)) • y.val :=
  Iff.rfl

namespace HasLiftHeckePolynomial

variable {O}

open Polynomial in
/-- A nonzero form on `V` determines its lift Hecke polynomial at each place of `liftPlaces`: if
`y ≠ 0` has the lift Hecke polynomials of `z` and `z'`, then `z(w) = z'(w)` for every split place
`w` such that neither `w` nor its conjugate is a level place. -/
theorem apply_eq {D : WeilData Φ}
    {ϖ : ∀ w : HeightOneSpectrum (𝓞 E), {π : (w.adicCompletion E)ˣ //
      (Valued.v : Valuation (w.adicCompletion E) ℤᵐ⁰).IsUniformizer (π : w.adicCompletion E)}}
    {y : O.formsV} {z z' : O.liftPlaces → Fin (Fintype.card r + 1) → ℂ}
    (h : O.HasLiftHeckePolynomial D ϖ y z) (h' : O.HasLiftHeckePolynomial D ϖ y z') (hy : y ≠ 0)
    (w : O.liftPlaces) : z w = z' w := by
  set q : ℂ := ((Nat.card (𝓞 E ⧸ w.val.asIdeal) : ℕ) : ℂ)
  have hq : q ≠ 0 := Nat.cast_ne_zero.mpr w.val.natCard_quotient_ne_zero
  set ν := D.frobeniusValue (O.charW D) (Fintype.card r) w.val (ϖ w.val)
  set a := q ^ (n - Fintype.card r) * ν / D.frobeniusValue (O.charV D) n w.val (ϖ w.val)
  have ha : a ≠ 0 := div_ne_zero
    (mul_ne_zero (pow_ne_zero _ hq) (D.frobeniusValue_ne_zero _ _ _ _))
    (D.frobeniusValue_ne_zero _ _ _ _)
  -- The two eigenvalue polynomials `(ν X; q)_m · H_{z(w)}(a X)` agree at every `T`.
  let F (t : Fin (Fintype.card r + 1) → ℂ) : ℂ[X] :=
    qPochhammer (C ν * X) (C q) (n - Fintype.card r) *
      ((glnHeckePolynomial (Fintype.card r) q t).reflect (Fintype.card r)).comp (C a * X)
  have hF : F (z w) = F (z' w) := Polynomial.funext fun T ↦ by
    simp only [F, eval_mul, eval_qPochhammer, eval_comp, eval_C, eval_X]
    exact smul_left_injective ℂ (fun h0 ↦ hy (Subtype.ext h0))
      (((h w).2 T).symm.trans ((h' w).2 T))
  have hA : qPochhammer (C ν * X) (C q) (n - Fintype.card r) ≠ 0 := fun h0 ↦ by
    simpa [eval_qPochhammer, qPochhammer_zero_left] using congrArg (eval 0) h0
  have hP := mul_left_cancel₀ hA hF
  simp only [reflect_glnHeckePolynomial_comp_C_mul_X] at hP
  funext i
  have hi := congrArg (fun p : ℂ[X] ↦ p.coeff i) hP
  simp only [coeff_reflect_glnHeckePolynomial] at hi
  exact mul_left_cancel₀ (pow_ne_zero _ ha) (mul_left_cancel₀
    (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (pow_ne_zero _ hq)) hi)

/-- A nonzero form on `V` has the lift Hecke polynomial of at most one family `z` on
`liftPlaces`. -/
theorem eq {D : WeilData Φ}
    {ϖ : ∀ w : HeightOneSpectrum (𝓞 E), {π : (w.adicCompletion E)ˣ //
      (Valued.v : Valuation (w.adicCompletion E) ℤᵐ⁰).IsUniformizer (π : w.adicCompletion E)}}
    {y : O.formsV} {z z' : O.liftPlaces → Fin (Fintype.card r + 1) → ℂ}
    (h : O.HasLiftHeckePolynomial D ϖ y z) (h' : O.HasLiftHeckePolynomial D ϖ y z')
    (hy : y ≠ 0) : z = z' :=
  funext (h.apply_eq h' hy)

end HasLiftHeckePolynomial

end DescentPair

end TauCeti.ThetaLift
