/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Tame.Quotient
public import TauCeti.NumberTheory.LocalField.Unramified.RootsOfUnity
public import TauCeti.RingTheory.Henselian.Teichmuller.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import TauCeti.Algebra.CharP.Frobenius.Basic
import TauCeti.FieldTheory.Finite.Card
import TauCeti.GroupTheory.OrderOfElement.Basic

/-!
# Fundamental characters of tame inertia

A finite field `F` embedded in the residue field of the maximal unramified extension determines a
fundamental character with values in `Fˣ`. Its value at inertia is the reduction of
`σ(α) / α`, where `α` is a `(#F - 1)`-st root of a uniformizer. The chosen residue embedding
identifies this reduction with a unit of `F`. The construction uses the finite projections of the
tame character, so it applies in mixed and equal characteristic. The residue field of the
maximal unramified extension is algebraically closed, so there is a residue embedding at each
positive niveau. The character is trivial at `σ` precisely when `σ` fixes `α`.

The norm law relates fundamental characters at different niveaux, and the Frobenius laws
describe coefficient conjugation and conjugation by an arithmetic Frobenius lift.
`RingHom.fundamentalCharacterTeichmuller` lifts the character to the units of a Henselian local ring
along an embedding of `F` in its residue field.

## References

* J.-P. Serre, *Propriétés galoisiennes des points d'ordre fini des courbes elliptiques*,
  §1.3, Proposition 2 and §§1.7–1.8.
-/

public section

noncomputable section

open ValuativeRel IsLocalRing

namespace RingHom

open TauCeti TauCeti.MaxUnramifiedCompletion

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

variable {F : Type*} [Field F] [_root_.Finite F]

/-- The order `#F - 1` is prime to the residue characteristic of the local field. -/
theorem coprime_fundamentalCharacterLevel (ι : F →+* 𝓀[Unramified K]) :
    (Nat.card F - 1).Coprime (ringChar 𝓀[K]) := by
  have : CharP 𝓀[Unramified K] (ringChar 𝓀[K]) :=
    charP_of_injective_algebraMap' 𝓀[K] _
  have : CharP F (ringChar 𝓀[K]) := ι.charP ι.injective _
  exact natCard_sub_one_coprime_char F (ringChar 𝓀[K])

/-- The prime-to-residue-characteristic index `#F - 1` of the Tate-module projection
defining the fundamental character. -/
abbrev fundamentalCharacterLevel (ι : F →+* 𝓀[Unramified K]) :
    {m : ℕ // m ≠ 0 ∧ m.Coprime (ringChar 𝓀[K])} :=
  ⟨Nat.card F - 1, (Nat.sub_pos_of_lt Finite.one_lt_card).ne', coprime_fundamentalCharacterLevel ι⟩

/-- The fundamental character determined by an embedding of the finite field `F` into the
residue field of the maximal unramified extension. Its niveau is the degree of `F` over the
prime field. -/
def fundamentalCharacter (ι : F →+* 𝓀[Unramified K]) :
    inertiaSubgroup K ⧸ (wildInertiaSubgroup K).subgroupOf (inertiaSubgroup K) →* Fˣ :=
  ((ι : F →* 𝓀[Unramified K]).unitsEquivRootsOfUnity ι.injective).symm.toMonoidHom.comp <|
    (rootsOfUnityReduction (coprime_fundamentalCharacterLevel ι)).toMonoidHom.comp <|
      (PrimeToPTateModule.proj (fundamentalCharacterLevel ι)).comp
        (quotientWildInertiaSubgroupEquiv K).toMulEquiv.toMonoidHom

private theorem fundamentalCharacter_apply (ι : F →+* 𝓀[Unramified K])
    (x : inertiaSubgroup K ⧸ (wildInertiaSubgroup K).subgroupOf (inertiaSubgroup K)) :
    fundamentalCharacter ι x =
      ((ι : F →* 𝓀[Unramified K]).unitsEquivRootsOfUnity ι.injective).symm
        (rootsOfUnityReduction (coprime_fundamentalCharacterLevel ι)
          (PrimeToPTateModule.proj (fundamentalCharacterLevel ι)
            (quotientWildInertiaSubgroupEquiv K x))) := (rfl)

/-- In the chosen residue embedding, the fundamental character is the reduction of the
tame Tate-module projection at order `#F - 1`. -/
theorem coe_fundamentalCharacter (ι : F →+* 𝓀[Unramified K])
    (x : inertiaSubgroup K ⧸ (wildInertiaSubgroup K).subgroupOf (inertiaSubgroup K)) :
    ι (fundamentalCharacter ι x : Fˣ) =
      ((rootsOfUnityReduction (coprime_fundamentalCharacterLevel ι)
        (PrimeToPTateModule.proj (fundamentalCharacterLevel ι)
          (quotientWildInertiaSubgroupEquiv K x)) : 𝓀[Unramified K]ˣ) : 𝓀[Unramified K]) := by
  rw [fundamentalCharacter_apply, ← MonoidHom.coe_ofClass ι,
    MonoidHom.apply_unitsEquivRootsOfUnity_symm]

/-- On a class represented by `σ ∈ I_K`, the fundamental character is the residue of the
Kummer ratio `σ(α) / α` in the chosen embedding, for any `(#F - 1)`-st root `α` of any
uniformizer. -/
theorem fundamentalCharacter_mk_eq_residue (ι : F →+* 𝓀[Unramified K])
    {σ : Gal(AlgebraicClosure K/K)} (hσ : σ ∈ inertiaSubgroup K)
    {π : Kˣ} (hπ : IsUniformizer K π) {α : AlgebraicClosure K}
    (hα : α ^ (Nat.card F - 1) = algebraMap K (AlgebraicClosure K) π)
    {z : 𝒪[Unramified K]}
    (hz : algebraMap (Unramified K) (AlgebraicClosure K)
      (algebraMap 𝒪[Unramified K] (Unramified K) z) = σ α / α) :
    ι (fundamentalCharacter ι (⟨σ, hσ⟩ : inertiaSubgroup K) : Fˣ) = residue 𝒪[Unramified K] z := by
  let m := fundamentalCharacterLevel ι
  let ζ := PrimeToPTateModule.proj m (inertiaTameCharacter K ⟨σ, hσ⟩)
  rw [coe_fundamentalCharacter, quotientWildInertiaSubgroupEquiv_mk]
  exact coe_rootsOfUnityReduction_apply_of_algebraMap_eq m.property.2 ζ
    (hz.trans (coe_proj_inertiaTameCharacter_apply hσ hπ m hα).symm)

/-- The Kummer ratio has an integral representative in the maximal unramified extension whose
residue is the embedded fundamental character value. -/
theorem exists_fundamentalCharacter_mk_eq_residue (ι : F →+* 𝓀[Unramified K])
    {σ : Gal(AlgebraicClosure K/K)} (hσ : σ ∈ inertiaSubgroup K)
    {π : Kˣ} (hπ : IsUniformizer K π) {α : AlgebraicClosure K}
    (hα : α ^ (Nat.card F - 1) = algebraMap K (AlgebraicClosure K) π) :
    ∃ z : 𝒪[Unramified K],
      algebraMap (Unramified K) (AlgebraicClosure K)
        (algebraMap 𝒪[Unramified K] (Unramified K) z) = σ α / α ∧
      ι (fundamentalCharacter ι (⟨σ, hσ⟩ : inertiaSubgroup K) : Fˣ) =
        residue 𝒪[Unramified K] z := by
  let m := fundamentalCharacterLevel ι
  let ζ := PrimeToPTateModule.proj m (inertiaTameCharacter K ⟨σ, hσ⟩)
  have : NeZero (m : ℕ) := ⟨m.property.1⟩
  let z : 𝒪[Unramified K] :=
    ((rootsOfUnityMulEquiv 𝒪[Unramified K] (Unramified K) m).symm
      ((maximalUnramifiedRootsOfUnityEquiv (AlgebraicClosure K) m.property.2).symm ζ) :
      𝒪[Unramified K]ˣ)
  have hz : algebraMap (Unramified K) (AlgebraicClosure K)
      (algebraMap 𝒪[Unramified K] (Unramified K) z) = σ α / α := by
    dsimp only [z]
    rw [algebraMap_rootsOfUnityMulEquiv_symm_apply, IntermediateField.algebraMap_apply,
      coe_maximalUnramifiedRootsOfUnityEquiv_symm_apply,
      coe_proj_inertiaTameCharacter_apply hσ hπ m hα]
  exact ⟨z, hz, ι.fundamentalCharacter_mk_eq_residue hσ hπ hα hz⟩

/-- The fundamental character is trivial at `σ` precisely when `σ` fixes the chosen
`(#F - 1)`-st root of a uniformizer. -/
theorem fundamentalCharacter_mk_eq_one_iff (ι : F →+* 𝓀[Unramified K])
    {σ : Gal(AlgebraicClosure K/K)} (hσ : σ ∈ inertiaSubgroup K)
    {π : Kˣ} (hπ : IsUniformizer K π) {α : AlgebraicClosure K}
    (hα : α ^ (Nat.card F - 1) = algebraMap K (AlgebraicClosure K) π) :
    fundamentalCharacter ι (⟨σ, hσ⟩ : inertiaSubgroup K) = 1 ↔ σ α = α := by
  rw [fundamentalCharacter_apply, quotientWildInertiaSubgroupEquiv_mk,
    MulEquiv.map_eq_one_iff, MulEquiv.map_eq_one_iff,
    inertiaTameCharacter_eq_tameKummerCharacter hπ, proj_tameKummerCharacter_apply]
  exact inertiaKummerCharacter_apply_eq_one_iff hσ hα

/-- Fundamental characters are surjective on tame inertia. -/
theorem fundamentalCharacter_surjective (ι : F →+* 𝓀[Unramified K]) :
    Function.Surjective (fundamentalCharacter ι) := by
  have hproj := (proj_inertiaTameCharacter_surjective K (fundamentalCharacterLevel ι))
  have hsurj : Function.Surjective (PrimeToPTateModule.proj
      (E := AlgebraicClosure K) (fundamentalCharacterLevel ι)) := hproj.of_comp
  rw [funext (fundamentalCharacter_apply ι)]
  exact ((ι : F →* 𝓀[Unramified K]).unitsEquivRootsOfUnity ι.injective).symm.surjective.comp <|
    (rootsOfUnityReduction (coprime_fundamentalCharacterLevel ι)).surjective.comp <|
      hsurj.comp (quotientWildInertiaSubgroupEquiv K).surjective

/-- A fundamental character is locally constant. -/
theorem isLocallyConstant_fundamentalCharacter (ι : F →+* 𝓀[Unramified K]) :
    IsLocallyConstant (fundamentalCharacter ι) := by
  rw [funext (fundamentalCharacter_apply ι)]
  exact ((PrimeToPTateModule.isLocallyConstant_proj (fundamentalCharacterLevel ι)).comp_continuous
    (quotientWildInertiaSubgroupEquiv K).continuous).comp <|
      ((ι : F →* 𝓀[Unramified K]).unitsEquivRootsOfUnity ι.injective).symm ∘
        rootsOfUnityReduction (coprime_fundamentalCharacterLevel ι)

/-- Conjugation by an arithmetic Frobenius lift raises the fundamental character to the
`#𝓀[K]`-th power. -/
theorem _root_.TauCeti.IsArithFrobeniusLift.fundamentalCharacter_conj
    {g : Gal(AlgebraicClosure K/K)} (hg : IsArithFrobeniusLift K g) (ι : F →+* 𝓀[Unramified K])
    {σ : Gal(AlgebraicClosure K/K)} (hσ : σ ∈ inertiaSubgroup K) :
    fundamentalCharacter ι (⟨g * σ * g⁻¹,
      (inertiaSubgroup_normal K).conj_mem σ hσ g⟩ : inertiaSubgroup K) =
        fundamentalCharacter ι (⟨σ, hσ⟩ : inertiaSubgroup K) ^ Nat.card 𝓀[K] := by
  simp only [fundamentalCharacter_apply, quotientWildInertiaSubgroupEquiv_mk,
    inertiaTameCharacter_conj g hσ, hg.smul_eq_pow, map_pow]

/-- The norm of the fundamental character with values in an extension of finite fields is
the fundamental character with values in the smaller field, for the restricted residue
embedding. -/
theorem unitsMap_norm_fundamentalCharacter {F' : Type*} [Field F'] [_root_.Finite F'] [Algebra F F']
    (ι : F' →+* 𝓀[Unramified K])
    (x : inertiaSubgroup K ⧸ (wildInertiaSubgroup K).subgroupOf (inertiaSubgroup K)) :
    Units.map (Algebra.norm F (S := F')) (fundamentalCharacter ι x) =
      fundamentalCharacter (ι.comp (algebraMap F F')) x := by
  apply Units.ext
  apply (ι.comp (algebraMap F F')).injective
  have hnorm :
      (ι.comp (algebraMap F F')) (Units.map (Algebra.norm F (S := F'))
          (fundamentalCharacter ι x) : Fˣ) =
        ι (fundamentalCharacter ι x : F'ˣ) ^ ((Nat.card F' - 1) / (Nat.card F - 1)) := by
    rw [RingHom.comp_apply, Units.coe_map, FiniteField.algebraMap_norm_eq_pow, map_pow]
  rw [hnorm, coe_fundamentalCharacter, coe_fundamentalCharacter]
  exact coe_rootsOfUnityReduction_proj_pow_div (quotientWildInertiaSubgroupEquiv K x)
    (m := fundamentalCharacterLevel ι)
    (n := fundamentalCharacterLevel (ι.comp (algebraMap F F')))
    (FiniteField.card_sub_one_dvd_card_sub_one F F')

/-- Raising the fundamental character to the finite-field norm exponent gives the fundamental
character for the restricted residue embedding, read in the larger field. -/
theorem fundamentalCharacter_pow_div {F' : Type*} [Field F'] [_root_.Finite F'] [Algebra F F']
    (ι : F' →+* 𝓀[Unramified K])
    (x : inertiaSubgroup K ⧸ (wildInertiaSubgroup K).subgroupOf (inertiaSubgroup K)) :
    fundamentalCharacter ι x ^ ((Nat.card F' - 1) / (Nat.card F - 1)) =
      Units.map (algebraMap F F') (fundamentalCharacter (ι.comp (algebraMap F F')) x) := by
  rw [← unitsMap_norm_fundamentalCharacter]
  apply Units.ext
  simpa only [Units.coe_map, MonoidHom.coe_ofClass, Units.val_pow_eq_pow_val] using
    (FiniteField.algebraMap_norm_eq_pow (K := F) (x := (fundamentalCharacter ι x : F'))).symm

/-- Precomposing the residue embedding by a coefficient endomorphism changes the character
by the inverse action of that endomorphism on units. -/
theorem unitsMap_fundamentalCharacter_comp (ι : F →+* 𝓀[Unramified K]) (φ : F →+* F)
    (x : inertiaSubgroup K ⧸ (wildInertiaSubgroup K).subgroupOf (inertiaSubgroup K)) :
    Units.map φ (fundamentalCharacter (ι.comp φ) x) = fundamentalCharacter ι x := by
  apply Units.ext
  apply ι.injective
  rw [Units.coe_map, MonoidHom.coe_ofClass, ← RingHom.comp_apply,
    coe_fundamentalCharacter, coe_fundamentalCharacter]

/-- Precomposing the residue embedding with the `n`-fold coefficient Frobenius changes the
fundamental character by inverse coefficient Frobenius. -/
theorem fundamentalCharacter_comp_iterateFrobenius_pow
    (ι : F →+* 𝓀[Unramified K]) {p : ℕ} [ExpChar F p] (n : ℕ)
    (x : inertiaSubgroup K ⧸ (wildInertiaSubgroup K).subgroupOf (inertiaSubgroup K)) :
    fundamentalCharacter (ι.comp (iterateFrobenius F p n)) x ^ (p ^ n) =
      fundamentalCharacter ι x := by
  simpa only [map_iterateFrobenius_unit_eq_pow] using
    unitsMap_fundamentalCharacter_comp ι (iterateFrobenius F p n) x

variable {R : Type*} [CommRing R] [HenselianLocalRing R]

/-- The Teichmüller lift to `Rˣ` of the fundamental character with coefficient residue
embedding `j`. -/
def fundamentalCharacterTeichmuller (ι : F →+* 𝓀[Unramified K])
    (j : F →+* ResidueField R) :
    inertiaSubgroup K ⧸ (wildInertiaSubgroup K).subgroupOf (inertiaSubgroup K) →* Rˣ :=
  j.teichmullerUnits.comp (fundamentalCharacter ι)

/-- The Teichmüller character evaluates by lifting the fundamental character's value along
the coefficient residue embedding. -/
theorem fundamentalCharacterTeichmuller_apply (ι : F →+* 𝓀[Unramified K])
    (j : F →+* ResidueField R)
    (x : inertiaSubgroup K ⧸ (wildInertiaSubgroup K).subgroupOf (inertiaSubgroup K)) :
    fundamentalCharacterTeichmuller ι j x = j.teichmullerUnits (fundamentalCharacter ι x) := (rfl)

/-- The Teichmüller lift reduces to the fundamental character in the chosen coefficient
residue embedding. -/
@[simp high] theorem unitsMap_residue_fundamentalCharacterTeichmuller
    (ι : F →+* 𝓀[Unramified K]) (j : F →+* ResidueField R)
    (x : inertiaSubgroup K ⧸ (wildInertiaSubgroup K).subgroupOf (inertiaSubgroup K)) :
    Units.map (residue R : R →* ResidueField R) (fundamentalCharacterTeichmuller ι j x) =
      Units.map j (fundamentalCharacter ι x) := by
  rw [fundamentalCharacterTeichmuller_apply, unitsMap_residue_teichmullerUnits]

/-- The reduction of the Teichmüller character is the fundamental character read in the residue
field along the coefficient residue embedding, as characters. -/
@[simp] theorem unitsMap_residue_comp_fundamentalCharacterTeichmuller
    (ι : F →+* 𝓀[Unramified K]) (j : F →+* ResidueField R) :
    (Units.map (residue R : R →* ResidueField R)).comp (fundamentalCharacterTeichmuller ι j) =
      (Units.map (j : F →* ResidueField R)).comp (fundamentalCharacter ι) :=
  MonoidHom.ext (unitsMap_residue_fundamentalCharacterTeichmuller ι j)

/-- A local homomorphism of coefficient rings carries the Teichmüller character to the one
for the induced coefficient residue embedding. -/
@[simp] theorem unitsMap_fundamentalCharacterTeichmuller
    {S : Type*} [CommRing S] [HenselianLocalRing S]
    (ι : F →+* 𝓀[Unramified K]) (j : F →+* ResidueField R) (f : R →+* S) [IsLocalHom f]
    (x : inertiaSubgroup K ⧸ (wildInertiaSubgroup K).subgroupOf (inertiaSubgroup K)) :
    Units.map f (fundamentalCharacterTeichmuller ι j x) =
      fundamentalCharacterTeichmuller ι ((ResidueField.map f).comp j) x := by
  simp only [fundamentalCharacterTeichmuller_apply, unitsMap_teichmullerUnits]

/-- The Teichmüller fundamental character is trivial at `σ` precisely when `σ` fixes the
chosen `(#F - 1)`-st root of a uniformizer. -/
theorem fundamentalCharacterTeichmuller_mk_eq_one_iff
    (ι : F →+* 𝓀[Unramified K]) (j : F →+* ResidueField R)
    {σ : Gal(AlgebraicClosure K/K)} (hσ : σ ∈ inertiaSubgroup K)
    {π : Kˣ} (hπ : IsUniformizer K π) {α : AlgebraicClosure K}
    (hα : α ^ (Nat.card F - 1) = algebraMap K (AlgebraicClosure K) π) :
    fundamentalCharacterTeichmuller ι j (⟨σ, hσ⟩ : inertiaSubgroup K) = 1 ↔
      σ α = α := by
  rw [fundamentalCharacterTeichmuller_apply, map_eq_one_iff _ j.teichmullerUnits_injective,
    fundamentalCharacter_mk_eq_one_iff ι hσ hπ hα]

/-- Raising the Teichmüller character to the finite-field norm exponent gives the
Teichmüller character for the restricted residue embeddings. -/
theorem fundamentalCharacterTeichmuller_pow_div {F' : Type*} [Field F'] [_root_.Finite F']
    [Algebra F F'] (ι : F' →+* 𝓀[Unramified K]) (j : F' →+* ResidueField R)
    (x : inertiaSubgroup K ⧸ (wildInertiaSubgroup K).subgroupOf (inertiaSubgroup K)) :
    fundamentalCharacterTeichmuller ι j x ^ ((Nat.card F' - 1) / (Nat.card F - 1)) =
      fundamentalCharacterTeichmuller (ι.comp (algebraMap F F')) (j.comp (algebraMap F F')) x := by
  rw [fundamentalCharacterTeichmuller_apply, fundamentalCharacterTeichmuller_apply,
    RingHom.teichmullerUnits_comp_apply, ← fundamentalCharacter_pow_div, map_pow]

/-- Simultaneously precomposing both residue embeddings with a coefficient endomorphism
leaves the Teichmüller character unchanged. -/
theorem fundamentalCharacterTeichmuller_comp (ι : F →+* 𝓀[Unramified K])
    (j : F →+* ResidueField R) (φ : F →+* F)
    (x : inertiaSubgroup K ⧸ (wildInertiaSubgroup K).subgroupOf (inertiaSubgroup K)) :
    fundamentalCharacterTeichmuller (ι.comp φ) (j.comp φ) x =
      fundamentalCharacterTeichmuller ι j x := by
  simp only [fundamentalCharacterTeichmuller_apply, RingHom.teichmullerUnits_comp_apply,
    unitsMap_fundamentalCharacter_comp]

/-- Every value of the Teichmüller lift has order dividing `#F - 1`. -/
@[simp] theorem fundamentalCharacterTeichmuller_pow_card_sub_one
    (ι : F →+* 𝓀[Unramified K]) (j : F →+* ResidueField R)
    (x : inertiaSubgroup K ⧸ (wildInertiaSubgroup K).subgroupOf (inertiaSubgroup K)) :
    fundamentalCharacterTeichmuller ι j x ^ (Nat.card F - 1) = 1 := by
  rw [fundamentalCharacterTeichmuller_apply, j.teichmullerUnits_pow_card_sub_one]

/-- The torsion rule for the Teichmüller fundamental character with a `Fintype.card` exponent. -/
@[simp] theorem fundamentalCharacterTeichmuller_pow_fintype_card_sub_one {f : Fintype F}
    (ι : F →+* 𝓀[Unramified K]) (j : F →+* ResidueField R)
    (x : inertiaSubgroup K ⧸ (wildInertiaSubgroup K).subgroupOf (inertiaSubgroup K)) :
    fundamentalCharacterTeichmuller ι j x ^ (@Fintype.card F f - 1) = 1 := by
  rw [Fintype.card_eq_nat_card, fundamentalCharacterTeichmuller_pow_card_sub_one]

/-- The Teichmüller lift of a fundamental character is locally constant. -/
theorem isLocallyConstant_fundamentalCharacterTeichmuller
    (ι : F →+* 𝓀[Unramified K]) (j : F →+* ResidueField R) :
    IsLocallyConstant (fundamentalCharacterTeichmuller ι j) := by
  rw [funext (fundamentalCharacterTeichmuller_apply ι j)]
  exact (isLocallyConstant_fundamentalCharacter ι).comp j.teichmullerUnits

/-- Arithmetic Frobenius acts by the residue-field cardinality power on the Teichmüller lift
of the fundamental character. -/
theorem _root_.TauCeti.IsArithFrobeniusLift.fundamentalCharacterTeichmuller_conj
    {g : Gal(AlgebraicClosure K/K)} (hg : IsArithFrobeniusLift K g)
    (ι : F →+* 𝓀[Unramified K]) (j : F →+* ResidueField R)
    {σ : Gal(AlgebraicClosure K/K)} (hσ : σ ∈ inertiaSubgroup K) :
    fundamentalCharacterTeichmuller ι j (⟨g * σ * g⁻¹,
      (inertiaSubgroup_normal K).conj_mem σ hσ g⟩ : inertiaSubgroup K) =
        fundamentalCharacterTeichmuller ι j (⟨σ, hσ⟩ : inertiaSubgroup K) ^ Nat.card 𝓀[K] := by
  simp only [fundamentalCharacterTeichmuller_apply,
    hg.fundamentalCharacter_conj ι hσ, map_pow]

end RingHom
