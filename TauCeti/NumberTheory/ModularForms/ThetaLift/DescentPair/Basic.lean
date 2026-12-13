/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.AlgebraicWeight.Representation
public import TauCeti.NumberTheory.HeckeRing.GLn.HeckePolynomial.Lift
public import TauCeti.NumberTheory.ModularForms.ThetaLift.DescentLevel.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PlaceProduct
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Data
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.Restriction
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.Weight
public import TauCeti.RepresentationTheory.DiscreteSeries.BlockRule
public import TauCeti.RepresentationTheory.DiscreteSeries.RegularParameter.Basic
import Mathlib.Algebra.Polynomial.Roots

/-!
# Descent pairs

A descent pair `O` (`TauCeti.ThetaLift.DescentPair`) over a CM field `E` with CM type `Φ`
consists of

* the level places: finite sets of chosen places `C` and twist places `Q` of `E`, disjoint, with
  no level place equal to its own conjugate or to the conjugate of another;
* a hermitian space `W` with an adelic frame, of rank `r` (a finite type) and signs `ε`, with a
  numbering of its basis vectors;
* an embedding `r ↪ Fin n` into the basis of the definite space `V = I_n`, with `card r < n`;
* column counts `k⁺(τ, i)` and `k⁻(τ, i)` at the infinite places `τ`;
* a character `μ` of the norm-one ideles, trivial on the rational ones, of weight `e_μ` with tame
  part `(ψ_w)` at the level places.

Attached to it are the level `K_O` (`TauCeti.ThetaLift.DescentPair.levelGroup`), the descent level
`TauCeti.ThetaLift.descentLevel` for the image of `r` in the basis of `V`, with its character
`k ↦ ∏_{w ∈ Q} ψ_w⁻¹(det k_{w,00})` (`TauCeti.ThetaLift.DescentPair.levelChar`); the weight
`(c_O, e_O)` with `c_O(τ, i) = k⁺(τ, i) + k⁻(τ, n - i)` and `e_O(τ) = -∑_{1 ≤ i < n} k⁻(τ, i)`;
the representation `z ↦ ρ_{c_O,e_O}(conj z)` of `U(n)^Φ` of this weight
(`TauCeti.ThetaLift.DescentPair.weightRep`, an instance of `TauCeti.ThetaLift.columnWeightRep`);
the forms on `V` of this weight, of level `K_O` with this character
(`TauCeti.ThetaLift.DescentPair.formsV`); the
doubled parameter `l_O` of the weight (`TauCeti.ThetaLift.DescentPair.paramV`); the parameters on
`W` that fit the pair (`TauCeti.ThetaLift.DescentPair.FitsParams`); the characters
`ν_W = υ^{r₋}` and `ν_V = μ υ^{⌊n/2⌋}` (`TauCeti.ThetaLift.DescentPair.charW`,
`TauCeti.ThetaLift.DescentPair.charV`) with their values `χ(ϖ_w) q^{m/2}` at uniformisers
(`TauCeti.ThetaLift.DescentPair.frobeniusValue`); and the lift Hecke polynomials of forms on `V`
(`TauCeti.ThetaLift.DescentPair.HasLiftHeckePolynomial`).

The representation of weight `(κ, e)` is that of AdelicUnitaryGroupsAndAlgebraicModularForms §6.1:
at each infinite place `τ`, the component of `z` read through the embedding `Φ_τ`, conjugated
entrywise, acts on the rational Weyl module of highest weight `μ_{τ,p} = e_τ + ∑_{p<h<n} κ_τ(h)`.

## Main results

* `TauCeti.ThetaLift.DescentPair.paramV_eq`: `l_O` is twice the Harish-Chandra parameter of the
  highest weight of `weightRep`.
* `TauCeti.ThetaLift.DescentPair.FitsParams.numbering_injOn`,
  `TauCeti.ThetaLift.DescentPair.FitsParams.numbering_lt`: for a fitting parameter the numbering
  of the vectors of each sign is a bijection onto an initial segment.
* `TauCeti.ThetaLift.DescentPair.HasLiftHeckePolynomial.eq`: a nonzero form has the lift Hecke
  polynomial of at most one family `z(w)_i`, `i ≤ card r`, at the places off the level.

## Provenance

The definitions follow `New.DescentPair`, `New.DescentPair.levelGroup`,
`New.DescentPair.residueLevelChar`, `New.DescentPair.levelChar`, `New.DescentPair.columnCount`,
`New.DescentPair.detExp`, `New.DescentPair.FormV`, `New.DescentPair.charW`,
`New.DescentPair.charV`, `New.DescentPair.HasLiftHeckePolynomial`, `New.DescentPair.paramV` and
`New.DescentPair.FitsParams` in `grh/src/New/UpperBound/Objects/AuxiliaryPair.lean` of
lsernau/grh-lean at revision `72fead1` (Apache 2.0, Copyright 2026 Anthropic, PBC). Here the level
places are finite sets of places rather than indexed families, the basis of `V` is `Fin n`, and the
residue character is applied directly on the level, as in `TauCeti.ThetaLift.descentLevelChar`.
The value `New.AutChar.frobValue` of `grh/src/Lib/Weil/Unramified/HeckeTransfer.lean` is
`TauCeti.ThetaLift.DescentPair.frobeniusValue`, at a uniformiser given as an argument.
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

/-! ### The representation of a weight -/

/-- The highest weights `μ_{τ,p} = e_τ + ∑_{p<h<n} κ_τ(h)` of the weight `(κ, e)`, with `κ_τ(h)`
columns of height `h` and the `e_τ`-th power of the determinant at each infinite place `τ`. -/
def columnEmbeddingWeight (n : ℕ) (κ : InfinitePlace E → ℕ → ℕ) (e : InfinitePlace E → ℤ) :
    EmbeddingWeight (InfinitePlace E) n :=
  EmbeddingWeight.ofAntitone (fun τ p ↦ columnHighestWeight n (κ τ) (e τ) p) fun τ ↦
    (columnHighestWeight_antitone n (κ τ) (e τ)).comp_monotone Fin.val_strictMono.monotone

omit [NumberField E] [IsCMField E] in
/-- The entries of `columnEmbeddingWeight` are those of `columnHighestWeight`. -/
@[simp]
theorem columnEmbeddingWeight_apply_coe (n : ℕ) (κ : InfinitePlace E → ℕ → ℕ)
    (e : InfinitePlace E → ℤ) (τ : InfinitePlace E) (p : Fin n) :
    (columnEmbeddingWeight n κ e τ).val p = columnHighestWeight n (κ τ) (e τ) p := by
  rw [columnEmbeddingWeight, EmbeddingWeight.ofAntitone_apply_coe]

/-- The representation `ρ(z) = ρ_{κ,e}(conj z)` of `U(n)^Φ` of weight `(κ, e)`: at each
infinite place `τ`, the component of `z` read through the embedding `Φ_τ` of the CM type,
conjugated entrywise, acts on the rational Weyl module of highest weight
`columnEmbeddingWeight n κ e τ`. -/
def columnWeightRep (Φ : CMType E) (n : ℕ) (κ : InfinitePlace E → ℕ → ℕ)
    (e : InfinitePlace E → ℤ) :
    Representation ℂ (infiniteAdelicUnitaryGroup E (1 : Fin n → ℤˣ))
      (columnEmbeddingWeight n κ e).CoefficientSpace :=
  (columnEmbeddingWeight n κ e).coefficientRep.comp <| MonoidHom.pi fun τ ↦
    (GeneralLinearGroup.map (starRingEnd ℂ)).comp ((unitaryGroupOf _).subtype.comp
      (Φ.unitaryAt τ (1 : Fin n → ℤˣ)))

/-- The matrix by which `z` acts at `τ` in `columnWeightRep` is the entrywise conjugate of the
component of `z` read through `Φ_τ`. -/
theorem columnWeightRep_apply (Φ : CMType E) (n : ℕ) (κ : InfinitePlace E → ℕ → ℕ)
    (e : InfinitePlace E → ℤ) (z : infiniteAdelicUnitaryGroup E (1 : Fin n → ℤˣ)) :
    columnWeightRep Φ n κ e z = (columnEmbeddingWeight n κ e).coefficientRep
      (fun τ ↦ GeneralLinearGroup.map (starRingEnd ℂ) (Φ.unitaryAt τ 1 z : GL (Fin n) ℂ)) := by
  rw [columnWeightRep, MonoidHom.comp_apply]
  rfl

/-- A descent pair: disjoint finite sets of chosen and twist places, none conjugate to itself or to
another; a hermitian space `W` of rank `r` with signs, an embedding of the basis indices of `W` in
those of `V = I_n` with `card r < n`, and a numbering of the basis of `W`; column counts `k⁺` and
`k⁻`; and an automorphic character `μ` of the norm-one ideles with weight `e_μ` and tame part
`(ψ_w)` at the level places, read in the CM type `Φ`. -/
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

/-- A level place is a chosen place or a twist place. -/
@[simp]
theorem mem_levelPlaces {w : HeightOneSpectrum (𝓞 E)} :
    w ∈ O.levelPlaces ↔ w ∈ O.chosen ∨ w ∈ O.twist :=
  Finset.mem_disjUnion

/-- A level place is split: it is not its own conjugate. -/
theorem conjPlace_ne_of_mem_levelPlaces {w : HeightOneSpectrum (𝓞 E)} (hw : w ∈ O.levelPlaces) :
    w.conjPlace ≠ w :=
  fun h ↦ O.conjPlace_notMem w hw (by rw [h]; exact hw)

/-- The tame part `ψ_w` of `μ` at a twist place `w`. -/
def twistTamePart (w : O.twist) : (𝔽ˣ w.val) →* Circle :=
  O.tamePart ⟨w.val, Finset.mem_disjUnion.mpr (.inr w.prop)⟩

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
theorem levelChar_apply (k : O.levelGroup) :
    O.levelChar k = ∏ w : O.twist, ((O.twistTamePart w)⁻¹ (GeneralLinearGroup.det
      (BlockTriangularGroup.diagBlock (descentLabel (Set.range O.embedding)) true
        (columnFixingLevelResidue w k))) : ℂ) := by
  rw [levelChar, descentLevelChar_apply]
  -- `Circle.coeHom` is the coercion `Circle → ℂ` by definition, and Mathlib has no `apply` lemma.
  rfl

/-! ### The weight, the forms on `V` and the doubled parameter -/

/-- The column counts `c_O(τ, i) = k⁺(τ, i) + k⁻(τ, n - i)` of the weight of the forms on `V`. -/
def columnWeight (τ : InfinitePlace E) (i : ℕ) : ℕ := O.colsPlus τ i + O.colsMinus τ (n - i)

/-- The power `e_O(τ) = -∑_{1 ≤ i < n} k⁻(τ, i)` of the determinant in the weight of the forms
on `V`. -/
def detWeight (τ : InfinitePlace E) : ℤ := -∑ i ∈ Finset.Ico 1 n, (O.colsMinus τ i : ℤ)

/-- The representation `z ↦ ρ_{c_O,e_O}(conj z)` of `U(n)^Φ` of weight `(c_O, e_O)`. -/
abbrev weightRep :
    Representation ℂ (infiniteAdelicUnitaryGroup E (1 : Fin n → ℤˣ))
      (columnEmbeddingWeight n O.columnWeight O.detWeight).CoefficientSpace :=
  columnWeightRep Φ n O.columnWeight O.detWeight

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

/-- `l_O` is twice the Harish-Chandra parameter `μ + ρ` of the highest weight `μ` of the weight
representation of the pair: `l_{O,τ,i} = 2 μ_{τ,i} + n - 1 - 2 i`. -/
theorem paramV_eq (τ : InfinitePlace E) (i : Fin n) :
    O.paramV τ i =
      2 * (columnEmbeddingWeight n O.columnWeight O.detWeight τ).val i + n - 1 - 2 * i := by
  rw [paramV, columnEmbeddingWeight_apply_coe, doubledHCParameter_def]

/-! ### Parameters that fit the pair -/

/-- The number `r₋` of basis vectors of `W` of sign `-1`. -/
def negCount : ℕ := Fintype.card {c // O.signs c = -1}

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

/-- For a fitting parameter, of two vectors of the same sign `ε`, the one with the larger `ε l` at
some place has the smaller number. -/
theorem numbering_lt_numbering (h : O.FitsParams l) (τ : InfinitePlace E) {c d : r}
    (hcd : O.signs c = O.signs d) (hlt : (O.signs c : ℤ) * l τ c < (O.signs c : ℤ) * l τ d) :
    O.numbering d < O.numbering c := by
  rw [h.numbering_eq τ c, h.numbering_eq τ d, ← hcd]
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun c' hc' ↦ ?_).mpr ⟨d, ?_, ?_⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc' ⊢
    exact ⟨hc'.1, hlt.trans hc'.2⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcd.symm, hlt⟩
  · simp

/-- For a fitting parameter, distinct vectors of the same sign have distinct numbers. -/
theorem numbering_injOn (h : O.FitsParams l) {c d : r} (hcd : O.signs c = O.signs d)
    (hn : O.numbering c = O.numbering d) : c = d := by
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
  rw [h.numbering_eq τ c, Fintype.card_subtype]
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun c' hc' ↦ ?_).mpr ⟨c, ?_, ?_⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc' ⊢
    exact hc'.1
  · simp
  · simp

end FitsParams

/-! ### The characters of `W` and `V` and the lift Hecke polynomials -/

/-- The character `ν_W = υ^{r₋}` of the norm-one ideles, for `υ` the splitting character of the
Weil data. -/
def charW (D : WeilData Φ) : normOneIdeles E⁺ E →ₜ* Circle :=
  HeckeCharacter.normOneRestriction D.υ ^ O.negCount

/-- The character `ν_V = μ υ^{⌊n/2⌋}` of the norm-one ideles, the rank twist of `μ`. -/
def charV (D : WeilData Φ) : normOneIdeles E⁺ E →ₜ* Circle :=
  O.character.comp (normOneIdelesToKer E⁺ E) * HeckeCharacter.normOneRestriction D.υ ^ (n / 2)

/-- The Frobenius value `χ(ϖ) q^{m/2}` for the character `χ(x) = ν(x / conj x) υ(x)^{-m}` of a
space of rank `m` with character `ν`, at a unit `ϖ` of the completion at `w` (a uniformiser in
`HasLiftHeckePolynomial`), with `q` the norm of `w`. -/
def frobeniusValue (D : WeilData Φ) (ν : normOneIdeles E⁺ E →ₜ* Circle) (m : ℕ)
    (w : HeightOneSpectrum (𝓞 E)) (ϖ : (w.adicCompletion E)ˣ) : ℂ :=
  (ν (ideleDivConj (IdeleGroup.ofAdicCompletion (𝓞 E) E w ϖ)) : ℂ) *
    ((D.υ.finiteComponent w ϖ : ℂˣ) : ℂ)⁻¹ ^ m * (Real.sqrt (Nat.card (𝓞 E ⧸ w.asIdeal))) ^ m

/-- A form `y` on `V` has the lift Hecke polynomial of `z`: at every split place `w` such that
neither `w` nor its conjugate is a level place, `y` is spherical at `w`, and for every `T ∈ ℂ`
the operator `∑_{0 ≤ i ≤ n} (-T)^i q^{i(i-1)/2} T_{w,i}` acts on `y` by
`∏_{0 ≤ l < n - card r} (1 - q^l ν T) · H_{z(w)}(q^{n - card r} ν T / ν')`, where
`H_{z(w)}(X) = ∑_{0 ≤ i ≤ card r} (-X)^i q^{i(i-1)/2} z_i(w)`, `q` is the norm of `w`, and
`ν`, `ν'` are the Frobenius values (`frobeniusValue`) of `ν_W` in rank `card r` and `ν_V` in
rank `n` at the given uniformiser `ϖ_w`. -/
def HasLiftHeckePolynomial (D : WeilData Φ)
    (ϖ : ∀ w : HeightOneSpectrum (𝓞 E), {π : (w.adicCompletion E)ˣ //
      (Valued.v : Valuation (w.adicCompletion E) ℤᵐ⁰).IsUniformizer (π : w.adicCompletion E)})
    (y : O.formsV) (z : HeightOneSpectrum (𝓞 E) → ℕ → ℂ) : Prop :=
  ∀ (w : HeightOneSpectrum (𝓞 E)) (hw : w.conjPlace ≠ w), w ∉ O.levelPlaces →
    w.conjPlace ∉ O.levelPlaces →
    let π := coind (FramedHermitianSpace.standard E (Fin n)).finiteRationalEmbedding
      ((FramedHermitianSpace.standard E (Fin n)).coefficientRep O.weightRep)
    let q : ℂ := Nat.card (𝓞 E ⧸ w.asIdeal)
    let ν := frobeniusValue D (O.charW D) (Fintype.card r) w (ϖ w)
    let ν' := frobeniusValue D (O.charV D) n w (ϖ w)
    y.val ∈ π.splitSphericalVectors w hw ∧ ∀ T : ℂ,
      glnHeckePolynomialOperator q (fun i : Fin (n + 1) ↦ π.splitHeckeOperator w hw i) T y.val =
        ((∏ l ∈ Finset.range (n - Fintype.card r), (1 - q ^ l * ν * T)) *
          ∑ i ∈ Finset.range (Fintype.card r + 1),
            (-(q ^ (n - Fintype.card r) * ν * T / ν')) ^ i * q ^ i.choose 2 * z w i) • y.val

open Polynomial in
/-- If `∏_{l<m} (1 - a_l T) · ∑_{i ≤ k} (-(c T / d))^i b_i z_i` does not change when `z` is
replaced by `z'`, for every `T`, with `c`, `d` and the `b_i` nonzero, then `z_i = z'_i` for
`i ≤ k`. -/
private theorem eq_of_forall_prod_mul_sum_eq {m k : ℕ} {a b z z' : ℕ → ℂ} {c d : ℂ} (hc : c ≠ 0)
    (hd : d ≠ 0) (hb : ∀ i, b i ≠ 0)
    (h : ∀ T : ℂ, (∏ l ∈ Finset.range m, (1 - a l * T)) *
        ∑ i ∈ Finset.range (k + 1), (-(c * T / d)) ^ i * b i * z i =
      (∏ l ∈ Finset.range m, (1 - a l * T)) *
        ∑ i ∈ Finset.range (k + 1), (-(c * T / d)) ^ i * b i * z' i)
    {i : ℕ} (hi : i ≤ k) : z i = z' i := by
  let A : ℂ[X] := ∏ l ∈ Finset.range m, (1 - C (a l) * X)
  let P (y : ℕ → ℂ) : ℂ[X] := ∑ j ∈ Finset.range (k + 1), C ((-(c / d)) ^ j * b j * y j) * X ^ j
  have hev (y : ℕ → ℂ) (T : ℂ) : (A * P y).eval T = (∏ l ∈ Finset.range m, (1 - a l * T)) *
      ∑ j ∈ Finset.range (k + 1), (-(c * T / d)) ^ j * b j * y j := by
    rw [eval_mul, eval_prod, eval_finsetSum]
    simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X, eval_pow]
    exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by ring)
  have hA : A ≠ 0 := fun h0 ↦ by simpa [A, eval_prod] using congrArg (eval 0) h0
  have hP : P z = P z' := mul_left_cancel₀ hA (Polynomial.funext fun T ↦ by rw [hev, hev, h])
  have hcoeff := congrArg (fun p : ℂ[X] ↦ p.coeff i) hP
  simp only [P, finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq,
    Finset.mem_range, Nat.lt_succ_of_le hi, ite_true] at hcoeff
  exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr (div_ne_zero hc hd)))
    (hb i)) hcoeff

/-- A nonzero form on `V` has the lift Hecke polynomial of at most one family: if `y ≠ 0` has the
lift Hecke polynomials of `z` and `z'`, then `z_i(w) = z'_i(w)` for `i ≤ card r` at every split
place `w` such that neither `w` nor its conjugate is a level place. -/
theorem HasLiftHeckePolynomial.eq {D : WeilData Φ}
    {ϖ : ∀ w : HeightOneSpectrum (𝓞 E), {π : (w.adicCompletion E)ˣ //
      (Valued.v : Valuation (w.adicCompletion E) ℤᵐ⁰).IsUniformizer (π : w.adicCompletion E)}}
    {y : O.formsV} {z z' : HeightOneSpectrum (𝓞 E) → ℕ → ℂ}
    (h : O.HasLiftHeckePolynomial D ϖ y z) (h' : O.HasLiftHeckePolynomial D ϖ y z') (hy : y ≠ 0)
    {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w) (hO : w ∉ O.levelPlaces)
    (hO' : w.conjPlace ∉ O.levelPlaces) {i : ℕ} (hi : i ≤ Fintype.card r) : z w i = z' w i := by
  have hq : Nat.card (𝓞 E ⧸ w.asIdeal) ≠ 0 := by
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]
    exact Ideal.absNorm_eq_zero_iff.not.mpr w.ne_bot
  have hν (ν : normOneIdeles E⁺ E →ₜ* Circle) (m : ℕ) : frobeniusValue D ν m w (ϖ w) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Circle.coe_ne_zero _) (pow_ne_zero _ (inv_ne_zero (Units.ne_zero _))))
      (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr
        (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq)))))
  have hy' : y.val ≠ 0 := fun h0 ↦ hy (Subtype.ext h0)
  set q : ℂ := ((Nat.card (𝓞 E ⧸ w.asIdeal) : ℕ) : ℂ)
  have hq' : q ≠ 0 := Nat.cast_ne_zero.mpr hq
  refine eq_of_forall_prod_mul_sum_eq (m := n - Fintype.card r)
    (a := fun l ↦ q ^ l * frobeniusValue D (O.charW D) (Fintype.card r) w (ϖ w))
    (b := fun i ↦ q ^ i.choose 2) (z := z w) (z' := z' w)
    (mul_ne_zero (pow_ne_zero (n - Fintype.card r) hq') (hν (O.charW D) (Fintype.card r)))
    (hν (O.charV D) n)
    (fun _ ↦ pow_ne_zero _ hq') (fun T ↦ ?_) hi
  exact smul_left_injective ℂ hy' (((h w hw hO hO').2 T).symm.trans ((h' w hw hO hO').2 T))

end DescentPair

end TauCeti.ThetaLift
