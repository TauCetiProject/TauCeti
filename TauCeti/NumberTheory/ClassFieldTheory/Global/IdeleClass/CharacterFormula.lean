/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.Inflation
public import TauCeti.NumberTheory.ClassFieldTheory.Global.Reciprocity
public import TauCeti.RepresentationTheory.Homological.TateCohomology.Cup.CharacterCarry
import TauCeti.NumberTheory.ClassFieldTheory.Global.Cyclotomic.Input
import TauCeti.NumberTheory.NumberField.Cyclotomic.Compositum
import TauCeti.NumberTheory.NumberField.Cyclotomic.Frobenius.Basic
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-!
# The character formula for the global Artin map

Let `L/K` be a finite Galois extension of number fields, `χ` a character of `Gal(L/K)` with values
in `ℚ/ℤ` and `c` an idele class of `K`. The carry cocycle `(g, h) ↦ ⌊χ'(g) + χ'(h)⌋ • c`, where
`χ'(g) ∈ [0, 1)` represents `χ(g)`, has values in the idele classes of `L` and represents the cup
product of `c` with the connecting class of `χ`. This file proves that its invariant is the value of
`χ` at the global Artin symbol of `c`.

Every class of `H²(Gal(L/K), C_L)` is of this form after inflation to a cyclotomic extension
`L(μ_m)` of `L`. This holds because for each `n` some `Gal(L(μ_m)/K)` has a character with the value
`1/n`. So a statement about invariants can be checked on carry classes, and there it becomes a
statement about Artin symbols.

## Main results

All in the namespace `TauCeti.ClassFieldTheory`:

* `ideleClassInv_H2π_characterCarryCocycles₂`: the character formula
  `inv (c ∪ δχ) = χ (Art_{L/K} c)`.
* `exists_character_cyclotomicField_apply_eq_one_div`: for each `n`, some `Gal(L(μ_m)/K)` has a
  character with values in `ℚ/ℤ` that takes the value `1/n`.
* `exists_ideleClassInfl_eq_H2π_characterCarryCocycles₂`: every class of `H²(Gal(L/K), C_L)` becomes
  a carry class after inflation to some `L(μ_m)`.

## References

* E. Artin and J. Tate, *Class Field Theory*, Chapter XIV, §3.
* J.-P. Serre, *Local Fields*, Chapter XI, §3.
* J. S. Milne, *Class Field Theory*, v4.03, Chapter VII, Lemma 7.3.
-/

public section

noncomputable section

open IsDedekindDomain NumberField TauCeti.GlobalNumberFields
open _root_.groupCohomology TauCeti.groupCohomology
open scoped AdeleGaloisAction

namespace TauCeti.ClassFieldTheory

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- The character formula in a layer `V ◁ G_K` whose fixed field `E` is identified with `L` by
`φ`. -/
private theorem inv_symm_H2π_characterCarryCocycles₂
    (V : OpenNormalSubgroup (AbsoluteGaloisGroup K))
    {E : IntermediateField K (SeparableClosure K)} [NumberField E]
    (hE : IntermediateField.fixedField (NormalLayer.ofOpenNormal V).top.toSubgroup = E)
    {e : (NormalLayer.ofOpenNormal V).Gal ≃* Gal(E/K)}
    (he : ∀ (u : (NormalLayer.ofOpenNormal V).ground) (x : E),
      ((e u x : E) : SeparableClosure K) = (u : AbsoluteGaloisGroup K) x)
    (φ : L ≃ₐ[K] E) (χ : Additive (Group.Abelianization Gal(L/K)) →+ AddCircle (1 : ℚ))
    (c : IdeleClassGroup (𝓞 K) K) (x : (ideleClassRep K L).ρ.invariants)
    (hx : (x : ideleClassRep K L) = .ofMul (ideleClassExtension K L c)) :
    (globalClassFormation K).inv _
        (((NormalLayer.ofOpenNormal V).ideleClassCohomologyEquiv hE he 2).symm
          (ideleClassCohomologyCongr φ 2 (H2π _ (characterCarryCocycles₂
            (χ.comp Group.Abelianization.of.toAdditive) _ x)))) =
      χ (MulEquiv.toAdditive (e.trans φ.autCongr.symm).abelianizationCongr
        ((globalClassFormation K).artinMap (NormalLayer.ofOpenNormal V)
          (NormalLayer.groundEquivOfOpenNormal (globalFormation K) V
            (globalGroundEquiv K (.ofMul c))))) := by
  set a := NormalLayer.groundEquivOfOpenNormal (globalFormation K) V
    (globalGroundEquiv K (.ofMul c))
  set χ' := χ.comp
    (MulEquiv.toAdditive (e.trans φ.autCongr.symm).abelianizationCongr).toAddMonoidHom
  refine Eq.trans ?_ ((globalClassFormation K).character_artinMap _ a χ')
  rw [← LinearEquiv.apply_symm_apply
    ((NormalLayer.ofOpenNormal V).groundLevelEquiv (globalFormation K)) a,
    NormalLayer.artinCharacterCup_groundLevelEquiv_eq_H2π, ideleClassCohomologyCongr_apply,
    NormalLayer.ideleClassCohomologyEquiv_symm_apply, mapIso_hom, mapIso_hom, H2π_comp_map_apply,
    H2π_comp_map_apply]
  congr 2
  refine cocycles₂_ext fun g h ↦ ?_
  rw [mapCocycles₂_apply, mapCocycles₂_apply, characterCarryCocycles₂_apply,
    characterCarryCocycles₂_apply, map_zsmul, map_zsmul]
  congr 1
  · have hχ' : χ'.comp Group.Abelianization.of.toAdditive =
        (χ.comp Group.Abelianization.of.toAdditive).comp
          (e.trans φ.autCongr.symm).toMonoidHom.toAdditive :=
      AddMonoidHom.ext fun u ↦ rfl
    rw [hχ']
    exact (ContCohomology.characterCarry_comp _ (e.trans φ.autCongr.symm).toMonoidHom g h).symm
  · refine Subtype.ext ?_
    rw [NormalLayer.groundLevelEquiv_symm_apply_coe, NormalLayer.groundEquivOfOpenNormal_apply_coe,
      hx]
    have hφ := ideleClassEquiv_ideleClassExtension K L (e := RingEquiv.refl K) (f := (φ : L ≃+* E))
      (fun y ↦ φ.commutes y) c
    rw [ideleClassEquiv_refl, MulEquiv.refl_apply] at hφ
    refine (congrArg (fun y ↦ (ideleClassLevelEquiv hE (.ofMul y) :
      (globalFormation K).toRep.V)) hφ).trans ?_
    -- Compare the two levels through the bottom subextension.
    let B : IntermediateField K (SeparableClosure K) :=
      (⊥ : FiniteGaloisIntermediateField K (SeparableClosure K))
    have : NumberField B := inferInstanceAs
      (NumberField (⊥ : FiniteGaloisIntermediateField K (SeparableClosure K)))
    let := (IntermediateField.inclusion (bot_le : B ≤ E)).toRingHom.toAlgebra
    have : IsScalarTower B E (SeparableClosure K) := .of_algebraMap_eq fun _ ↦ rfl
    have : IsScalarTower K B E := .of_algebraMap_eq fun _ ↦ rfl
    induction c using QuotientGroup.induction_on with | H b => ?_
    rw [ideleClassExtension_mk, ideleClassLevelEquiv_mk, globalGroundEquiv_mk,
      ← ideleExtension_comp K B E, MonoidHom.comp_apply,
      ideleCoeffOfIntermediateField_ideleExtension, ideleCoeffOfIntermediateField_coe]

/-- **The character formula for the global Artin map.** Let `χ` be a character of `Gal(L/K)ᵃᵇ` with
values in `ℚ/ℤ`, and let `x` be the image in `C_L` of an idele class `c` of `K`. The class of the
carry cocycle `(g, h) ↦ ⌊χ'(g) + χ'(h)⌋ • x`, which is the cup product `x ∪ δχ`, has invariant
`χ (Art_{L/K} c)`. -/
theorem ideleClassInv_H2π_characterCarryCocycles₂ [IsGalois K L]
    (ι : L →ₐ[K] SeparableClosure K)
    (χ : Additive (Group.Abelianization Gal(L/K)) →+ AddCircle (1 : ℚ))
    (c : IdeleClassGroup (𝓞 K) K) (x : (ideleClassRep K L).ρ.invariants)
    (hx : (x : ideleClassRep K L) = .ofMul (ideleClassExtension K L c)) :
    ideleClassInv K L (H2π _ (characterCarryCocycles₂
      (χ.comp Group.Abelianization.of.toAdditive) _ x)) = χ (globalArtinMap K L ι (.ofMul c)) := by
  have := NumberField.of_ringEquiv _ _ ι.equivFieldRange.toRingEquiv
  rw [← (globalLayerCohomologyEquiv ι 2).apply_symm_apply (H2π _ _),
    AlgHom.ideleClassInv_globalLayerCohomologyEquiv, ← globalClassFormation_inv,
    globalLayerCohomologyEquiv_symm_apply, globalArtinMap_apply, globalArtinEquiv_mk]
  refine (inv_symm_H2π_characterCarryCocycles₂ _ _ _ ι.equivFieldRange χ c x hx).trans ?_
  have he : ((layerGalEquiv ι).trans ι.equivFieldRange.autCongr).trans
      ι.equivFieldRange.autCongr.symm = layerGalEquiv ι :=
    MulEquiv.ext fun _ ↦ by simp only [MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
  rw [he]

/-! ### Classes that become carry classes -/

variable (K L)

omit [NumberField K] in
/-- **Characters with a prescribed value.** For each `n` there is a cyclotomic extension `L(μ_m)` of
`L` such that some character of `Gal(L(μ_m)/K)` takes the value `1/n`. For `n ≠ 0`, `m = q ^ n - 1`
for the norm `q` of a prime of `L`, and the value is taken at an arithmetic Frobenius of this
prime. -/
theorem exists_character_cyclotomicField_apply_eq_one_div (n : ℕ) :
    ∃ (m : ℕ) (_ : NeZero m) (χ : Additive Gal(CyclotomicField m L/K) →+ AddCircle (1 : ℚ))
      (σ : Gal(CyclotomicField m L/K)), χ (.ofMul σ) = ((1 / n : ℚ) : AddCircle (1 : ℚ)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact ⟨1, inferInstance, 0, 1, by simp⟩
  let v : HeightOneSpectrum (𝓞 L) := Classical.arbitrary _
  obtain ⟨q, hqv⟩ : ∃ q, q = Ideal.absNorm v.asIdeal := ⟨_, rfl⟩
  have hq : 1 < q := hqv ▸ Ideal.one_lt_absNorm v.ne_bot v.isPrime.ne_top
  have : NeZero (q ^ n - 1) := ⟨(Nat.sub_pos_of_lt (Nat.one_lt_pow hn hq)).ne'⟩
  let M := CyclotomicField (q ^ n - 1) L
  have : IsGalois L M := IsCyclotomicExtension.isGalois {q ^ n - 1} L M
  have hζ := IsCyclotomicExtension.zeta_spec (q ^ n - 1) L M
  obtain ⟨χ, hχ⟩ := hζ.exists_character_autToPow_apply (K := K) hq
  obtain ⟨w, hw⟩ := HeightOneSpectrum.under_surjective (𝓞 L) (𝓞 M) v
  have : w.asIdeal.LiesOver v.asIdeal := hw ▸ inferInstance
  have : Finite (𝓞 M ⧸ w.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ w.ne_bot
  -- An arithmetic Frobenius at `w` raises the root of unity to its `q`-th power.
  obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 L) Gal(M/L) w.asIdeal
  refine ⟨q ^ n - 1, ‹_›, χ, σ.restrictScalars K, hχ _ ?_⟩
  refine ((hσ.apply_eq_pow_absNorm_of_pow_eq_one hζ.pow_eq_one v (fun h ↦ v.isPrime.ne_top ?_)
    w.asIdeal).trans (congrArg _ hqv.symm)).symm
  -- `q` lies in `v`, so `q ^ n - 1` does not.
  have hqv' : (q : 𝓞 L) ∈ v.asIdeal := hqv ▸ Ideal.absNorm_mem _
  rw [Ideal.eq_top_iff_one]
  rw [Nat.cast_pred (Nat.pow_pos (by lia)), Nat.cast_pow] at h
  simpa using sub_mem (Ideal.pow_mem_of_mem _ hqv' n (by lia)) h

/-- **Every class becomes a carry class.** For each class of `H²(Gal(L/K), C_L)` there are a
cyclotomic extension `M = L(μ_m)`, a character `χ` of `Gal(M/K)ᵃᵇ` and an idele class `c` of `K`
such that the inflation of the class to `M` is the class of the carry cocycle of `χ` and `c`. -/
theorem exists_ideleClassInfl_eq_H2π_characterCarryCocycles₂ [IsGalois K L]
    (x : groupCohomology (ideleClassRep K L) 2) :
    ∃ (m : ℕ) (_ : NeZero m)
      (χ : Additive (Group.Abelianization Gal(CyclotomicField m L/K)) →+ AddCircle (1 : ℚ))
      (c : IdeleClassGroup (𝓞 K) K) (y : (ideleClassRep K (CyclotomicField m L)).ρ.invariants),
      (y : ideleClassRep K (CyclotomicField m L)) = .ofMul (ideleClassExtension K _ c) ∧
      ideleClassInfl K L (CyclotomicField m L) 2 x =
        H2π _ (characterCarryCocycles₂ (χ.comp Group.Abelianization.of.toAdditive) _ y) := by
  obtain ⟨m, _, χ, σ, hχ⟩ := exists_character_cyclotomicField_apply_eq_one_div K L
    (Module.finrank K L)
  let M := CyclotomicField m L
  have : IsGalois K M :=
    IsCyclotomicExtension.isGalois_of_isGalois_of_isCyclotomicExtension K L M {m}
  let ι : M →ₐ[K] SeparableClosure K := IsSepClosed.lift
  let χ' : Additive (Group.Abelianization Gal(M/K)) →+ AddCircle (1 : ℚ) :=
    (Group.Abelianization.lift (AddMonoidHom.toMultiplicativeRight χ)).toAdditiveLeft
  obtain ⟨c, hc⟩ := surjective_globalArtinMap K M ι (.ofMul (Group.Abelianization.of σ))
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1
    (zmultiples_ideleClassFundamentalClass K L ▸ AddSubgroup.mem_top x)
  let y : (ideleClassRep K M).ρ.invariants := ⟨.ofMul (ideleClassExtension K M c.toMul), fun σ ↦
    congrArg Additive.ofMul (smul_ideleClassExtension σ c.toMul)⟩
  refine ⟨m, ‹_›, k • χ', c.toMul, y, rfl, ideleClassInv_injective K M ?_⟩
  rw [ideleClassInv_ideleClassInfl, ideleClassInv_H2π_characterCarryCocycles₂ ι _ _ _ rfl, ← hk,
    map_zsmul, ideleClassInv_ideleClassFundamentalClass, ← hχ, ofMul_toMul, hc]
  -- By definition, `χ'` is `χ` on the class of `σ` in the abelianization.
  rfl

end TauCeti.ClassFieldTheory
