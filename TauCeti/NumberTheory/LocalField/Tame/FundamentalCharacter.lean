/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Tame.Quotient
public import TauCeti.NumberTheory.LocalField.Unramified.ResidueField
public import TauCeti.RingTheory.Henselian.Teichmuller.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import TauCeti.Data.Nat.GCD
import TauCeti.NumberTheory.LocalField.Henselian
import TauCeti.RingTheory.Henselian.Integral
import TauCeti.RingTheory.RootsOfUnity.IntegrallyClosed

/-!
# Fundamental characters of tame inertia

A finite field `F` embedded in the residue field of the maximal unramified extension determines a
fundamental character with values in `Fˣ`. Its value at inertia is the reduction of
`σ(α) / α`, where `α` is a `(#F - 1)`-st root of a uniformizer. The chosen residue embedding
identifies this reduction with a unit of `F`. The construction uses the finite projections of the
tame character, so it applies in mixed and equal characteristic. The residue field of the
maximal unramified extension is algebraically closed, so there is a residue embedding at each
positive niveau.

## References

* J.-P. Serre, *Propriétés galoisiennes des points d'ordre fini des courbes elliptiques*,
  §1.3, Proposition 2 and §§1.7–1.8.
-/

public section

noncomputable section

open ValuativeRel IsLocalRing

namespace TauCeti

open MaxUnramifiedCompletion

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- Roots of unity of order prime to the residue characteristic come from the maximal
unramified extension. -/
private def unramifiedRootsEquiv {m : ℕ} (hm : m.Coprime (ringChar 𝓀[K])) :
    rootsOfUnity m (Unramified K) ≃* rootsOfUnity m (AlgebraicClosure K) :=
  MulEquiv.ofBijective (restrictRootsOfUnity (algebraMap (Unramified K) (AlgebraicClosure K)) m)
    ⟨restrictRootsOfUnity_injective _ _
        (algebraMap (Unramified K) (AlgebraicClosure K)).injective,
      fun ζ ↦ by
        have hζ := (mem_rootsOfUnity' m _).1 ζ.property
        have hmem := mem_maximalUnramifiedExtension_of_pow_eq_one
          (K := K) ((CharP.prime_ringChar 𝓀[K]).coprime_iff_not_dvd.1 hm.symm) hζ
        let z : Unramified K := ⟨_, hmem⟩
        have hz : z ^ m = 1 := (algebraMap (Unramified K) (AlgebraicClosure K)).injective
          (by simpa only [map_pow, map_one, IntermediateField.algebraMap_apply, z] using hζ)
        have : NeZero m := ⟨ne_zero_of_coprime_ringChar hm⟩
        exact ⟨rootsOfUnity.mkOfPowEq z hz, Subtype.ext (Units.ext (by
          simp only [restrictRootsOfUnity_coe_apply, rootsOfUnity.coe_mkOfPowEq,
            IntermediateField.algebraMap_apply, z]))⟩⟩

private def integerUnramifiedRootsEquiv {m : ℕ} (hm : m.Coprime (ringChar 𝓀[K])) :
    rootsOfUnity m 𝒪[Unramified K] ≃* rootsOfUnity m (AlgebraicClosure K) :=
  have : NeZero m := ⟨ne_zero_of_coprime_ringChar hm⟩
  (rootsOfUnityMulEquiv 𝒪[Unramified K] (Unramified K) m).trans (unramifiedRootsEquiv hm)

private theorem coe_integerUnramifiedRootsEquiv {m : ℕ} (hm : m.Coprime (ringChar 𝓀[K]))
    (ζ : rootsOfUnity m 𝒪[Unramified K]) :
    (((integerUnramifiedRootsEquiv hm ζ : (AlgebraicClosure K)ˣ) : AlgebraicClosure K)) =
      algebraMap (Unramified K) (AlgebraicClosure K)
        (algebraMap 𝒪[Unramified K] (Unramified K) ((ζ : 𝒪[Unramified K]ˣ) : 𝒪[Unramified K])) := by
  have : NeZero m := ⟨ne_zero_of_coprime_ringChar hm⟩
  have h : integerUnramifiedRootsEquiv hm ζ =
      restrictRootsOfUnity (algebraMap (Unramified K) (AlgebraicClosure K)) m
        (rootsOfUnityMulEquiv 𝒪[Unramified K] (Unramified K) m ζ) := rfl
  rw [h, restrictRootsOfUnity_coe_apply, coe_rootsOfUnityMulEquiv]

private def tameReduction {m : ℕ} (hm : m.Coprime (ringChar 𝓀[K])) :
    rootsOfUnity m (AlgebraicClosure K) ≃* rootsOfUnity m 𝓀[Unramified K] :=
  have : NeZero m := ⟨ne_zero_of_coprime_ringChar hm⟩
  have hunit : IsUnit (m : 𝒪[Unramified K]) := by
    have hu := (isUnit_natCast_iff_not_dvd (R := 𝒪[K])).2
      ((CharP.prime_ringChar 𝓀[K]).coprime_iff_not_dvd.1 hm.symm)
    simpa only [map_natCast] using hu.map (algebraMap 𝒪[K] 𝒪[Unramified K])
  haveI : Algebra.IsIntegral 𝒪[K] 𝒪[Unramified K] :=
    (integerRingEquivIntegralClosure K (Unramified K)).isIntegral_iff.mpr inferInstance
  haveI : HenselianLocalRing 𝒪[Unramified K] :=
    HenselianLocalRing.of_isIntegral 𝒪[K] 𝒪[Unramified K]
  (integerUnramifiedRootsEquiv hm).symm.trans (rootsOfUnityEquivResidueField hunit)

private theorem tameReduction_integerUnramifiedRootsEquiv {m : ℕ}
    (hm : m.Coprime (ringChar 𝓀[K])) (ζ : rootsOfUnity m 𝒪[Unramified K]) :
    tameReduction hm (integerUnramifiedRootsEquiv hm ζ) = rootsOfUnityResidue m ζ := by
  rw [tameReduction, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
  exact rootsOfUnity.coe_injective (by
    simp only [coe_rootsOfUnityEquivResidueField, coe_rootsOfUnityResidue])

private theorem coe_tameReduction {m : ℕ} (hm : m.Coprime (ringChar 𝓀[K]))
    (ζ : rootsOfUnity m (AlgebraicClosure K)) :
    ((tameReduction hm ζ : 𝓀[Unramified K]ˣ) : 𝓀[Unramified K]) =
      residue 𝒪[Unramified K]
        (((integerUnramifiedRootsEquiv hm).symm ζ : 𝒪[Unramified K]ˣ) : 𝒪[Unramified K]) := by
  rw [← coe_rootsOfUnityResidue, ← tameReduction_integerUnramifiedRootsEquiv hm,
    MulEquiv.apply_symm_apply]

private theorem coe_tameReduction_proj_pow_div
    (x : PrimeToPTateModule (ringChar 𝓀[K]) (AlgebraicClosure K))
    {m n : {m : ℕ // m ≠ 0 ∧ m.Coprime (ringChar 𝓀[K])}} (h : (n : ℕ) ∣ (m : ℕ)) :
    ((tameReduction m.property.2 (PrimeToPTateModule.proj m x) : 𝓀[Unramified K]ˣ) :
      𝓀[Unramified K]) ^ ((m : ℕ) / n) =
    ((tameReduction n.property.2 (PrimeToPTateModule.proj n x) : 𝓀[Unramified K]ˣ) :
      𝓀[Unramified K]) := by
  rw [coe_tameReduction, coe_tameReduction, ← map_pow]
  congr 1
  apply (show Function.Injective (algebraMap 𝒪[Unramified K] (Unramified K)) from
    Subtype.val_injective)
  apply (algebraMap (Unramified K) (AlgebraicClosure K)).injective
  simp only [map_pow, ← coe_integerUnramifiedRootsEquiv m.property.2,
    ← coe_integerUnramifiedRootsEquiv n.property.2, MulEquiv.apply_symm_apply]
  simpa only [Units.val_pow_eq_pow_val] using
    congrArg Units.val (PrimeToPTateModule.proj_pow_div x h)

variable {F : Type*} [Field F] [Finite F]

private theorem coprime_fundamentalCharacterLevel (ι : F →+* 𝓀[Unramified K]) :
    (Nat.card F - 1).Coprime (ringChar 𝓀[K]) := by
  have : CharP 𝓀[Unramified K] (ringChar 𝓀[K]) :=
    charP_of_injective_algebraMap' 𝓀[K] _
  have : CharP F (ringChar 𝓀[K]) := ι.charP ι.injective _
  let := Fintype.ofFinite F
  obtain ⟨n, hp, hn⟩ := FiniteField.card F (ringChar 𝓀[K])
  rw [Nat.card_eq_fintype_card, hn]
  exact (Nat.coprime_pow_sub_one hp.ne_zero n.ne_zero).symm

private abbrev fundamentalCharacterLevel (ι : F →+* 𝓀[Unramified K]) :
    {m : ℕ // m ≠ 0 ∧ m.Coprime (ringChar 𝓀[K])} :=
  ⟨Nat.card F - 1, (Nat.sub_pos_of_lt Finite.one_lt_card).ne', coprime_fundamentalCharacterLevel ι⟩

private def residueEmbeddingUnitsEquiv (ι : F →+* 𝓀[Unramified K]) :
    Fˣ ≃* rootsOfUnity (Nat.card F - 1) 𝓀[Unramified K] :=
  (rootsOfUnityEquivUnits F).symm.trans <|
    MulEquiv.ofBijective (restrictRootsOfUnity ι (Nat.card F - 1))
      ⟨restrictRootsOfUnity_injective ι _ ι.injective, fun z ↦ by
        obtain ⟨u, hu⟩ := ((ι : F →* 𝓀[Unramified K]).pow_natCard_sub_one_eq_one_iff_exists
          ι.injective _).1 ((mem_rootsOfUnity' _ _).1 z.property)
        refine ⟨(rootsOfUnityEquivUnits F).symm u, rootsOfUnity.coe_injective ?_⟩
        dsimp only
        rw [restrictRootsOfUnity_coe_apply, ← rootsOfUnityEquivUnits_apply,
          MulEquiv.apply_symm_apply]
        exact hu⟩

private theorem coe_residueEmbeddingUnitsEquiv (ι : F →+* 𝓀[Unramified K]) (z : Fˣ) :
    ((residueEmbeddingUnitsEquiv ι z : 𝓀[Unramified K]ˣ) : 𝓀[Unramified K]) = ι z := by
  have h : residueEmbeddingUnitsEquiv ι z = restrictRootsOfUnity ι (Nat.card F - 1)
      ((rootsOfUnityEquivUnits F).symm z) := rfl
  rw [h, restrictRootsOfUnity_coe_apply, ← rootsOfUnityEquivUnits_apply,
    MulEquiv.apply_symm_apply]

/-- The fundamental character determined by an embedding of the finite field `F` into the
residue field of the maximal unramified extension. Its niveau is the degree of `F` over the
prime field. -/
def fundamentalCharacter (ι : F →+* 𝓀[Unramified K]) :
    inertiaSubgroup K ⧸ (wildInertiaSubgroup K).subgroupOf (inertiaSubgroup K) →* Fˣ :=
  (residueEmbeddingUnitsEquiv ι).symm.toMonoidHom.comp <|
    (tameReduction (coprime_fundamentalCharacterLevel ι)).toMonoidHom.comp <|
      (PrimeToPTateModule.proj (fundamentalCharacterLevel ι)).comp
        (quotientWildInertiaSubgroupEquiv K).toMulEquiv.toMonoidHom

private theorem fundamentalCharacter_apply (ι : F →+* 𝓀[Unramified K])
    (x : inertiaSubgroup K ⧸ (wildInertiaSubgroup K).subgroupOf (inertiaSubgroup K)) :
    fundamentalCharacter ι x = (residueEmbeddingUnitsEquiv ι).symm
      (tameReduction (coprime_fundamentalCharacterLevel ι)
        (PrimeToPTateModule.proj (fundamentalCharacterLevel ι)
          (quotientWildInertiaSubgroupEquiv K x))) := (rfl)

private theorem coe_fundamentalCharacter (ι : F →+* 𝓀[Unramified K])
    (x : inertiaSubgroup K ⧸ (wildInertiaSubgroup K).subgroupOf (inertiaSubgroup K)) :
    ι (fundamentalCharacter ι x : Fˣ) =
      ((tameReduction (coprime_fundamentalCharacterLevel ι)
        (PrimeToPTateModule.proj (fundamentalCharacterLevel ι)
          (quotientWildInertiaSubgroupEquiv K x)) : 𝓀[Unramified K]ˣ) : 𝓀[Unramified K]) := by
  rw [← coe_residueEmbeddingUnitsEquiv, fundamentalCharacter_apply, MulEquiv.apply_symm_apply]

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
  let ξ := (integerUnramifiedRootsEquiv m.property.2).symm ζ
  have hξ : ((ξ : 𝒪[Unramified K]ˣ) : 𝒪[Unramified K]) = z := by
    apply (show Function.Injective (algebraMap 𝒪[Unramified K] (Unramified K)) from
      Subtype.val_injective)
    apply (algebraMap (Unramified K) (AlgebraicClosure K)).injective
    rw [← coe_integerUnramifiedRootsEquiv m.property.2, MulEquiv.apply_symm_apply, hz]
    exact coe_proj_inertiaTameCharacter_apply hσ hπ m hα
  rw [coe_fundamentalCharacter, quotientWildInertiaSubgroupEquiv_mk, coe_tameReduction, hξ]

/-- Fundamental characters are surjective on tame inertia. -/
theorem fundamentalCharacter_surjective (ι : F →+* 𝓀[Unramified K]) :
    Function.Surjective (fundamentalCharacter ι) := by
  have hproj := (proj_inertiaTameCharacter_surjective K (fundamentalCharacterLevel ι))
  have hsurj : Function.Surjective (PrimeToPTateModule.proj
      (E := AlgebraicClosure K) (fundamentalCharacterLevel ι)) := hproj.of_comp
  exact (residueEmbeddingUnitsEquiv ι).symm.surjective.comp <|
    (tameReduction (coprime_fundamentalCharacterLevel ι)).surjective.comp <|
      hsurj.comp (quotientWildInertiaSubgroupEquiv K).surjective

/-- A fundamental character is locally constant. -/
theorem isLocallyConstant_fundamentalCharacter (ι : F →+* 𝓀[Unramified K]) :
    IsLocallyConstant (fundamentalCharacter ι) := by
  exact ((PrimeToPTateModule.isLocallyConstant_proj (fundamentalCharacterLevel ι)).comp_continuous
    (quotientWildInertiaSubgroupEquiv K).continuous).comp <|
      (residueEmbeddingUnitsEquiv ι).symm ∘ tameReduction (coprime_fundamentalCharacterLevel ι)

/-- Conjugation by an arithmetic Frobenius lift raises the fundamental character to the
`#𝓀[K]`-th power. -/
theorem IsArithFrobeniusLift.fundamentalCharacter_conj {g : Gal(AlgebraicClosure K/K)}
    (hg : IsArithFrobeniusLift K g) (ι : F →+* 𝓀[Unramified K])
    {σ : Gal(AlgebraicClosure K/K)} (hσ : σ ∈ inertiaSubgroup K) :
    fundamentalCharacter ι (⟨g * σ * g⁻¹,
      (inertiaSubgroup_normal K).conj_mem σ hσ g⟩ : inertiaSubgroup K) =
        fundamentalCharacter ι (⟨σ, hσ⟩ : inertiaSubgroup K) ^ Nat.card 𝓀[K] := by
  simp only [fundamentalCharacter_apply, quotientWildInertiaSubgroupEquiv_mk,
    inertiaTameCharacter_conj g hσ, hg.smul_eq_pow, map_pow]

/-- The norm of the fundamental character with values in an extension of finite fields is
the fundamental character with values in the smaller field, for the restricted residue
embedding. -/
theorem unitsMap_norm_fundamentalCharacter {F' : Type*} [Field F'] [Finite F'] [Algebra F F']
    (ι : F' →+* 𝓀[Unramified K])
    (x : inertiaSubgroup K ⧸ (wildInertiaSubgroup K).subgroupOf (inertiaSubgroup K)) :
    Units.map (Algebra.norm F (S := F')) (fundamentalCharacter ι x) =
      fundamentalCharacter (ι.comp (algebraMap F F')) x := by
  apply Units.ext
  apply (ι.comp (algebraMap F F')).injective
  have hdvd : Nat.card F - 1 ∣ Nat.card F' - 1 := by
    rw [← Nat.card_units, ← Nat.card_units]
    exact Subgroup.card_dvd_of_injective (Units.map (algebraMap F F'))
      (Units.map_injective (algebraMap F F').injective)
  have hnorm :
      (ι.comp (algebraMap F F')) (Units.map (Algebra.norm F (S := F'))
          (fundamentalCharacter ι x) : Fˣ) =
        ι (fundamentalCharacter ι x : F'ˣ) ^ ((Nat.card F' - 1) / (Nat.card F - 1)) :=
    (congrArg ι (FiniteField.algebraMap_norm_eq_pow (K := F)
      (x := (fundamentalCharacter ι x : F'ˣ).val))).trans (map_pow ι _ _)
  rw [hnorm, coe_fundamentalCharacter, coe_fundamentalCharacter]
  exact coe_tameReduction_proj_pow_div (quotientWildInertiaSubgroupEquiv K x)
    (m := fundamentalCharacterLevel ι)
    (n := fundamentalCharacterLevel (ι.comp (algebraMap F F'))) hdvd

/-- Precomposing the residue embedding with the `p`-power Frobenius on the coefficient field
changes the fundamental character by inverse coefficient Frobenius. -/
theorem pow_fundamentalCharacter_comp_frobenius
    {p : ℕ} [ExpChar F p] (ι : F →+* 𝓀[Unramified K])
    (x : inertiaSubgroup K ⧸ (wildInertiaSubgroup K).subgroupOf (inertiaSubgroup K)) :
    fundamentalCharacter (ι.comp (_root_.frobenius F p)) x ^ p = fundamentalCharacter ι x := by
  apply Units.ext
  apply ι.injective
  rw [Units.val_pow_eq_pow_val, ← frobenius_def, ← RingHom.comp_apply,
    coe_fundamentalCharacter, coe_fundamentalCharacter]

variable {R : Type*} [CommRing R] [HenselianLocalRing R] [Finite (ResidueField R)]

/-- The Teichmüller lift to `Rˣ` of the fundamental character with coefficient residue
embedding `j`. -/
def fundamentalCharacterTeichmuller (ι : F →+* 𝓀[Unramified K])
    (j : F →+* ResidueField R) :
    inertiaSubgroup K ⧸ (wildInertiaSubgroup K).subgroupOf (inertiaSubgroup K) →* Rˣ :=
  (teichmuller R).comp ((Units.map j).comp (fundamentalCharacter ι))

/-- The Teichmüller lift reduces to the fundamental character in the chosen coefficient
residue embedding. -/
@[simp] theorem unitsMap_residue_fundamentalCharacterTeichmuller
    (ι : F →+* 𝓀[Unramified K]) (j : F →+* ResidueField R)
    (x : inertiaSubgroup K ⧸ (wildInertiaSubgroup K).subgroupOf (inertiaSubgroup K)) :
    Units.map (residue R : R →* ResidueField R) (fundamentalCharacterTeichmuller ι j x) =
      Units.map j (fundamentalCharacter ι x) := by
  simp [fundamentalCharacterTeichmuller]

/-- Every value of the Teichmüller lift has order dividing `#F - 1`. -/
theorem fundamentalCharacterTeichmuller_pow_card_sub_one
    (ι : F →+* 𝓀[Unramified K]) (j : F →+* ResidueField R)
    (x : inertiaSubgroup K ⧸ (wildInertiaSubgroup K).subgroupOf (inertiaSubgroup K)) :
    fundamentalCharacterTeichmuller ι j x ^ (Nat.card F - 1) = 1 := by
  have h : fundamentalCharacter ι x ^ (Nat.card F - 1) = 1 := by
    rw [← Nat.card_units, pow_card_eq_one']
  rw [fundamentalCharacterTeichmuller, MonoidHom.comp_apply, MonoidHom.comp_apply,
    ← map_pow, ← map_pow, h, map_one, map_one]

/-- The Teichmüller lift has open kernel since it factors through a finite niveau. -/
theorem isLocallyConstant_fundamentalCharacterTeichmuller
    (ι : F →+* 𝓀[Unramified K]) (j : F →+* ResidueField R) :
    IsLocallyConstant (fundamentalCharacterTeichmuller ι j) :=
  (isLocallyConstant_fundamentalCharacter ι).comp
    (teichmuller R ∘ Units.map (j : F →* ResidueField R))

/-- Arithmetic Frobenius acts by the residue-field cardinality power on the Teichmüller lift
of the fundamental character. -/
theorem IsArithFrobeniusLift.fundamentalCharacterTeichmuller_conj
    {g : Gal(AlgebraicClosure K/K)} (hg : IsArithFrobeniusLift K g)
    (ι : F →+* 𝓀[Unramified K]) (j : F →+* ResidueField R)
    {σ : Gal(AlgebraicClosure K/K)} (hσ : σ ∈ inertiaSubgroup K) :
    fundamentalCharacterTeichmuller ι j (⟨g * σ * g⁻¹,
      (inertiaSubgroup_normal K).conj_mem σ hσ g⟩ : inertiaSubgroup K) =
        fundamentalCharacterTeichmuller ι j (⟨σ, hσ⟩ : inertiaSubgroup K) ^ Nat.card 𝓀[K] := by
  simp only [fundamentalCharacterTeichmuller, MonoidHom.comp_apply,
    hg.fundamentalCharacter_conj ι hσ, map_pow]

end TauCeti
