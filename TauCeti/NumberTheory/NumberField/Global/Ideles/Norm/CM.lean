/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.CMField
public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Extension
public import TauCeti.NumberTheory.NumberField.Global.Ideles.GaloisAction
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Congruence
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Relative
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Compatibility
import TauCeti.Analysis.RCLike.Basic
import TauCeti.NumberTheory.ClassFieldTheory.Global.Ideles.Hilbert90
import TauCeti.NumberTheory.NumberField.CMField.IntegralNormOne
import TauCeti.NumberTheory.NumberField.ComplexConjugation.MaximalRealSubfield
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Galois.Basic
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Galois.Invariance

/-!
# The norm-one ideles of a CM field

The principal ideles in a congruence subgroup whose norm to the maximal real subfield is one
are the diagonal images of the roots of unity congruent to one. At modulus one this computes
where a character on the integral norm-one ideles must be trivial to extend to an automorphic
character. This is the compatibility condition in `New.AutChar.exists_hasWeight_of_prod_eq_one`
in `Lib/ClassField/HeckeCharacter/Basic.lean` of lsernau/grh-lean (revision `72fead1`).

The kernel of the idele norm to the maximal real subfield consists of the ideles satisfying
`x * conj(x) = 1`. These are the adelic points of the norm-one torus. Division by the conjugate
is a continuous surjection onto this kernel, so pullback distinguishes characters of the torus.
Since the relative norm preserves the idele norm, the ideles of this kernel have idele norm
(module) `1` (`TauCeti.GlobalNumberFields.ideleNorm_eq_one_of_mul_complexConj_smul_eq_one`).

For a CM field `L`, the finite part of the norm `N_{L/L⁺}(y)` of an idele `y`, read in `L`, is
`y_f · conj y_f`
(`NumberField.IdeleGroup.coe_toFiniteIdele_ideleExtension_ideleNormMap`), where `conj` is the star
structure on the finite adeles. This is the finite part of
`TauCeti.GlobalNumberFields.ideleExtension_ideleNormMap_eq_mul_complexConj_smul`: the full norm,
read in `L`, is `y · conj y`.

At a finite place `w`, the coordinate of `conj x` has the valuation of the coordinate of `x` at
`conj w` (`IsDedekindDomain.HeightOneSpectrum.valued_ideleFiniteCoord_complexConj_smul`). If
`conj w = w`, then `w` is the only place above the place `v` of `L⁺` below it, so an idele of `L⁺`
concentrated at `v` extends to an idele concentrated at `w`
(`TauCeti.GlobalNumberFields.ideleExtension_ofAdicCompletion_under`).

The applications are those of `New.divStar_surjective`,
`New.exists_snd_div_divStar_finIdeleIncl_eq_one` and `New.AutChar.baseChange_injective` in
`Lib/ClassField/HeckeCharacter/Basic.lean` of lsernau/grh-lean (revision `72fead1`); the
statement that norm-one ideles have module `1` is `New.ideleAbs_eq_one_of_mem_unitary` in
`Lib/Adelic/Adeles/IdeleModulus.lean` there.
-/

public section

open IsDedekindDomain NumberField NumberField.IsCMField
  NumberField.InfinitePlace NumberField.InfinitePlace.Completion
open scoped AdeleGaloisAction

namespace TauCeti.GlobalNumberFields

section IntegralPrincipal

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

/-- The principal idele of an integral unit of a CM field has norm one to the maximal real
subfield exactly when the unit is a root of unity. -/
@[simp↓]
theorem _root_.Units.ideleNormMap_unitEmbedding_ringOfIntegers_eq_one_iff (u : (𝓞 E)ˣ) :
    ideleNormMap (maximalRealSubfield E) E
      (IdeleGroup.unitEmbedding (𝓞 E) E (Units.map (algebraMap (𝓞 E) E) u)) = 1 ↔
      u ∈ NumberField.Units.torsion E := by
  let F := maximalRealSubfield E
  have hinj : Function.Injective (IdeleGroup.unitEmbedding (𝓞 F) F) :=
    Units.map_injective (AdeleRing.algebraMap_injective (𝓞 F) F)
  rw [ideleNormMap_unitEmbedding, map_eq_one_iff _ hinj]
  simpa only [Units.ext_iff, Units.val_one, Algebra.coe_normUnits, Units.coe_map,
    MonoidHom.coe_ofClass, NumberField.Units.coe_coe] using
    u.mem_torsion_iff_norm_maximalRealSubfield_eq_one.symm

/-- At any modulus of a CM field, the principal ideles in the congruence subgroup whose norm
to the maximal real subfield is one are the diagonal image of the congruence roots of unity.
At modulus one this is the diagonal image of all roots of unity. -/
theorem ideleCongruenceSubgroup_inf_principalSubgroup_inf_normOneIdeles (𝔪 : Modulus E) :
    (ideleCongruenceSubgroup 𝔪 ⊓ IdeleGroup.principalSubgroup (𝓞 E) E) ⊓
      normOneIdeles (maximalRealSubfield E) E =
      (unitsCongruenceTorsion 𝔪).map
        ((IdeleGroup.unitEmbedding (𝓞 E) E).comp (Units.map (algebraMap (𝓞 E) E))) := by
  ext x
  simp only [Subgroup.mem_inf, mem_normOneIdeles_iff]
  constructor
  · rintro ⟨⟨hx, hprincipal⟩, hnorm⟩
    obtain ⟨a, rfl⟩ := MonoidHom.mem_range.mp hprincipal
    obtain ⟨u, hu, rfl⟩ := Subgroup.mem_map.mp (unitEmbedding_mem_ideleCongruenceSubgroup_iff.mp hx)
    exact Subgroup.mem_map.mpr ⟨u, mem_unitsCongruenceTorsion.mpr
      ⟨hu, u.ideleNormMap_unitEmbedding_ringOfIntegers_eq_one_iff.mp hnorm⟩,
      MonoidHom.comp_apply _ _ _⟩
  · intro hx
    obtain ⟨u, hu, hux⟩ := Subgroup.mem_map.mp hx
    rw [MonoidHom.comp_apply] at hux
    subst x
    obtain ⟨hu, htor⟩ := mem_unitsCongruenceTorsion.mp hu
    exact ⟨⟨unitEmbedding_mem_ideleCongruenceSubgroup_iff.mpr (Subgroup.mem_map.mpr ⟨u, hu, rfl⟩),
      MonoidHom.mem_range.mpr ⟨_, rfl⟩⟩,
      u.ideleNormMap_unitEmbedding_ringOfIntegers_eq_one_iff.mpr htor⟩

end IntegralPrincipal

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

/-- **Norm-one ideles have module one.** An idele `x` of a CM field with `x * conj(x) = 1` has
idele norm `1`: its relative norm to the maximal real subfield is `1`, and the relative norm
preserves the idele norm. -/
theorem ideleNorm_eq_one_of_mul_complexConj_smul_eq_one {x : IdeleGroup (𝓞 E) E}
    (hx : x * (complexConj E • x) = 1) : ideleNorm x = 1 := by
  have h := (ideleNormMap_eq_one_iff_mul_smul_eq_one (complexConj_ne_one E) x).mpr hx
  rw [← ideleNorm_ideleNormMap (K := maximalRealSubfield E), h, map_one]

/-- **Idele norms of a CM field.** For an idele `y` of a CM field `L`, the idele norm
`N_{L/L⁺}(y)`, extended to `L`, is `y · conj y`. -/
theorem ideleExtension_ideleNormMap_eq_mul_complexConj_smul {L : Type*} [Field L] [NumberField L]
    [IsCMField L] (y : IdeleGroup (𝓞 L) L) :
    ideleExtension (maximalRealSubfield L) L (ideleNormMap (maximalRealSubfield L) L y) =
      y * complexConj L • y :=
  ideleExtension_ideleNormMap_eq_mul_smul (complexConj_ne_one L) y

/-- **The finite part of a CM idele norm.** For an idele `y` of a CM field `L`, the finite part of
the idele norm `N_{L/L⁺}(y)`, extended to `L`, is `y_f · conj y_f`: the Galois group of `L / L⁺` is
`{1, conj}`. -/
theorem _root_.NumberField.IdeleGroup.coe_toFiniteIdele_ideleExtension_ideleNormMap
    {L : Type*} [Field L] [NumberField L] [IsCMField L] (y : IdeleGroup (𝓞 L) L) :
    (IdeleGroup.toFiniteIdele (𝓞 L) L
        (ideleExtension (maximalRealSubfield L) L (ideleNormMap (maximalRealSubfield L) L y)) :
        FiniteAdeleRing (𝓞 L) L) =
      IdeleGroup.toFiniteIdele (𝓞 L) L y *
        star (IdeleGroup.toFiniteIdele (𝓞 L) L y : FiniteAdeleRing (𝓞 L) L) := by
  rw [ideleExtension_ideleNormMap_eq_mul_complexConj_smul, map_mul, toFiniteIdele_smul,
    Units.val_mul, Units.coe_map]
  simp [finiteAdeleGaloisAction_apply, ← finiteAdeleConj_def]

/-- Division by the complex conjugate, as a continuous homomorphism from the ideles of a CM
field to the adelic points of its norm-one torus. -/
noncomputable def ideleDivConj :
    IdeleGroup (𝓞 E) E →ₜ* normOneIdeles (maximalRealSubfield E) E where
  toMonoidHom := (complexConj E).normOneIdeleDivSmul
  continuous_toFun := continuous_induced_rng.2 <|
    (continuous_id.div' (continuous_idele_smul (complexConj E))).congr
      (fun y ↦ ((complexConj E).coe_normOneIdeleDivSmul_apply y).symm)

/-- The image under `ideleDivConj` has underlying idele `y / conj(y)`. -/
@[simp]
theorem coe_ideleDivConj_apply (y : IdeleGroup (𝓞 E) E) :
    (ideleDivConj y : IdeleGroup (𝓞 E) E) = y / (complexConj E • y) :=
  (complexConj E).coe_normOneIdeleDivSmul_apply y

/-- The conjugate of an idele has the conjugate complex coordinate at each infinite place. -/
theorem _root_.NumberField.InfinitePlace.extensionEmbedding_ideleInfiniteCoord_complexConj_smul
    (w : InfinitePlace E) (y : IdeleGroup (𝓞 E) E) :
    extensionEmbedding w (w.ideleInfiniteCoord (complexConj E • y) : w.Completion) =
      (starRingEnd ℂ) (extensionEmbedding w (w.ideleInfiniteCoord y : w.Completion)) := by
  simp only [coe_ideleInfiniteCoord, coe_idele_smul, adeleGaloisAction_fst]
  rw [infiniteAdeleGaloisAction_apply, ← infiniteAdeleConj_def, infiniteAdeleConj_apply]
  exact InfiniteAdeleRing.extensionEmbedding_star_apply _ w

/-- At a finite place `w`, the coordinate of the conjugate of an idele `x` has the valuation of
the coordinate of `x` at the conjugate place `conj w`. -/
theorem _root_.IsDedekindDomain.HeightOneSpectrum.valued_ideleFiniteCoord_complexConj_smul
    (w : HeightOneSpectrum (𝓞 E)) (x : IdeleGroup (𝓞 E) E) :
    Valued.v (w.ideleFiniteCoord (complexConj E • x) : w.adicCompletion E) =
      Valued.v (w.conjPlace.ideleFiniteCoord x : w.conjPlace.adicCompletion E) := by
  have h : (IdeleGroup.toFiniteIdele (𝓞 E) E (complexConj E • x) : FiniteAdeleRing (𝓞 E) E) =
      star (IdeleGroup.toFiniteIdele (𝓞 E) E x : FiniteAdeleRing (𝓞 E) E) := by
    simp [toFiniteIdele_smul, finiteAdeleGaloisAction_apply, ← finiteAdeleConj_def]
  rw [HeightOneSpectrum.coe_ideleFiniteCoord, HeightOneSpectrum.coe_ideleFiniteCoord,
    ← IdeleGroup.coe_toFiniteIdele, ← IdeleGroup.coe_toFiniteIdele, h,
    FiniteAdeleRing.valued_star_apply]

open HeightOneSpectrum in
/-- **Ideles at a place fixed by conjugation.** Let `w` be a finite place of the CM field `E` with
`conj w = w`, over the place `v` of `E⁺`. Extended to `E`, the idele of `E⁺` with coordinate `u` at
`v` and `1` elsewhere is the idele with coordinate `u` at `w` and `1` elsewhere. -/
theorem ideleExtension_ofAdicCompletion_under {w : HeightOneSpectrum (𝓞 E)}
    (hw : w.conjPlace = w) (u : ((w.under (𝓞 (maximalRealSubfield E))).adicCompletion
      (maximalRealSubfield E))ˣ) :
    ideleExtension (maximalRealSubfield E) E
        (IdeleGroup.ofAdicCompletion _ _ (w.under (𝓞 (maximalRealSubfield E))) u) =
      IdeleGroup.ofAdicCompletion (𝓞 E) E w (Units.map (adicCompletionExtension
        (maximalRealSubfield E) E (w.under (𝓞 (maximalRealSubfield E))) w).toMonoidHom u) := by
  -- `w` is the only place of `E` above `v`, since the other candidate `conj w` is `w`
  let : Unique {w' : HeightOneSpectrum (𝓞 E) //
      w'.asIdeal.LiesOver (w.under (𝓞 (maximalRealSubfield E))).asIdeal} :=
    { default := ⟨w, inferInstance⟩
      uniq := fun ⟨w', hw'⟩ ↦ Subtype.ext <| HeightOneSpectrum.ext <| by
        have : w'.asIdeal.LiesOver (w.asIdeal.under (𝓞 (maximalRealSubfield E))) := hw'
        rcases eq_or_eq_conjPlace_of_liesOver_under_maximalRealSubfield w (Q := w'.asIdeal) with
          h | h
        · exact h
        · rw [h, hw] }
  rw [ideleExtension_ofAdicCompletion, finprod_unique]
  -- the unique place above `v` is `w` by construction
  rfl

/-- At a complex place, division by conjugation squares the unit-modulus part of the idele
coordinate. The complex coordinate is oriented by the place's chosen embedding. -/
theorem _root_.NumberField.InfinitePlace.extensionEmbedding_ideleInfiniteCoord_ideleDivConj
    (w : InfinitePlace E) (y : IdeleGroup (𝓞 E) E) :
    extensionEmbedding w (w.ideleInfiniteCoord (ideleDivConj y).val : w.Completion) =
      (extensionEmbedding w (w.ideleInfiniteCoord y : w.Completion) /
        ‖extensionEmbedding w (w.ideleInfiniteCoord y : w.Completion)‖) ^ 2 := by
  rw [coe_ideleDivConj_apply, map_div, Units.val_div_eq_div_val, map_div₀,
    w.extensionEmbedding_ideleInfiniteCoord_complexConj_smul]
  exact RCLike.div_conj_eq_div_norm_sq _

/-- Every adelic point of the CM norm-one torus is a quotient by complex conjugation. -/
theorem ideleDivConj_surjective : Function.Surjective (ideleDivConj (E := E)) := by
  intro ⟨x, hx⟩
  obtain ⟨y, hy⟩ := (ideleNormMap_eq_one_iff_exists_div_smul (σ := complexConj E)
    (fun τ ↦ by simp [zpowers_complexConj_eq_top]) x).1
      (mem_normOneIdeles_iff.mp hx)
  exact ⟨y, Subtype.ext ((coe_ideleDivConj_apply y).trans hy)⟩

/-- Pullback along `ideleDivConj` distinguishes continuous characters of the norm-one torus. -/
theorem injective_comp_ideleDivConj {A : Type*} [Monoid A] [TopologicalSpace A] :
    Function.Injective fun χ : normOneIdeles (maximalRealSubfield E) E →ₜ* A ↦
      χ.comp ideleDivConj := by
  intro χ ψ h
  ext x
  obtain ⟨y, rfl⟩ := ideleDivConj_surjective x
  exact DFunLike.congr_fun h y

/-- To obtain the finite part of an adelic point of the norm-one torus, it suffices to divide
a finite idele by its conjugate. -/
theorem exists_finiteIdele_div_conj_eq (x : normOneIdeles (maximalRealSubfield E) E) :
    ∃ y : (FiniteAdeleRing (𝓞 E) E)ˣ,
      y / Units.map (finiteAdeleGaloisAction (maximalRealSubfield E) E (complexConj E) : _ →* _) y =
        IdeleGroup.toFiniteIdele (𝓞 E) E x := by
  obtain ⟨y, rfl⟩ := ideleDivConj_surjective x
  refine ⟨IdeleGroup.toFiniteIdele (𝓞 E) E y, ?_⟩
  rw [coe_ideleDivConj_apply, map_div, toFiniteIdele_smul]

end TauCeti.GlobalNumberFields
