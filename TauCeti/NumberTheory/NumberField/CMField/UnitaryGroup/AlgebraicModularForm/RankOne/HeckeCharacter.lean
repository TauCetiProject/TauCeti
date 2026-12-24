/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.MostFrobenii.Basic
public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.RankOne.Eigenform
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.Weight
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.DivConj
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.DeterminantCharacter
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitPlace.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Support
public import TauCeti.NumberTheory.NumberField.CMType.IdeleWeight
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.FiniteComponent
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.InfinityType
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.InfinityType
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.OfType
public import TauCeti.NumberTheory.NumberField.Global.InfinityType.Basic
import TauCeti.Analysis.RCLike.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unique
import TauCeti.NumberTheory.AlgebraicWeight.Representation
import TauCeti.RepresentationTheory.WeightSpace
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

/-!
# The Hecke character of a rank-one eigenform

Let `E` be a CM field with a CM type `Φ` and let `f` be a nonzero algebraic modular form of
weight `(0, e)` on the standard definite hermitian space of rank one. In rank one `U(1)(𝔸_f)` is
commutative and the weight is the character `z ↦ ∏_τ det (conj (Φ_τ z)) ^ e τ`
(`TauCeti.CMType.columnWeightRep_fin_one_apply`). If `f` is an eigenvector of `U(1)(𝔸_f)` with
character `η`, then `y ↦ η(y / star y)`, through the homomorphism
`TauCeti.finiteAdelicUnitaryGroup.scalarFiniteIdeleDivConj` from the finite ideles to `U(1)(𝔸_f)`,
is a Hecke character of the finite ideles of type `2 e'`
(`TauCeti.RankOne.isHeckeOfType_comp_scalarFiniteIdeleDivConj`), where `e' = Φ.weightToDefault e`,
that is `e' w = ± e w` with `+` when `w.embedding ∈ Φ`. Its Hecke character `θ` has infinity type
`normOneInfinityType e'`, that is `σ ↦ ± e σ` with `+` on `Φ`, its local components at split places
are the eigenvalues of `f`, and the Hecke polynomial of `f` at a split place `w` where `f` is
spherical is `X - θ_w(ϖ)`.

## Main results

* `TauCeti.RankOne.isHeckeOfType_comp_scalarFiniteIdeleDivConj`: the character of a rank-one
  eigenform, read through `scalarFiniteIdeleDivConj`, is a Hecke character of type `2 e'`.
* `TauCeti.RankOne.exists_isSplitHeckeEigenform_heckeCharacter`: for a split place `w` there are
  a rank-one split Hecke eigenform `φ` of weight `(0, e)`, spherical at `w`, and an algebraic Hecke
  character `θ` of type `normOneInfinityType (Φ.weightToDefault e)`, unramified at `w`, with
  Hecke polynomials `X - θ(ϖ)` at `w` and at most Frobenius data.

## Attribution

Adapted from `New.IsRankOneCharacter` and `New.exists_isRankOneCharacter_of_mem_forms` in
`src/Lib/GaloisRep/Main/AttachedRepresentations.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC). There the
character of the finite ideles is obtained from the eigenvalues of `x ↦ x / star x` on `f`; here
`f` is an eigenvector of all of `U(1)(𝔸_f)`
(`TauCeti.FramedHermitianSpace.exists_isSphericalOff_character_rank_one`) and the character is
read off directly.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Matrix Representation
open TauCeti.finiteAdelicUnitaryGroup TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing Polynomial WithZero
open Polynomial (X C)

namespace TauCeti.RankOne

variable {E : Type} [Field E] [NumberField E] [IsCMField E] (Φ : CMType E)
  (e : InfinitePlace E → ℤ)

/-- The representation of `G_f` on coinduced functions of weight `(0, e)` in rank one. -/
noncomputable abbrev coindRep :=
  coind (FramedHermitianSpace.standard E (Fin 1)).finiteRationalEmbedding
    ((FramedHermitianSpace.standard E (Fin 1)).coefficientRep (Φ.columnWeightRep 1 0 e))

variable {Φ e}

/-- A nonzero coinduced function that is an eigenvector of `G_f` with character `η` has, at a
rational point `γ`, the eigenvalue by which `γ_∞` acts in the weight. -/
theorem character_finiteRationalEmbedding_eq_prod {η : finiteAdelicUnitaryGroup E (Fin 1) →* ℂˣ}
    {f : coindV (FramedHermitianSpace.standard E (Fin 1)).finiteRationalEmbedding
      ((FramedHermitianSpace.standard E (Fin 1)).coefficientRep (Φ.columnWeightRep 1 0 e))}
    (hf0 : f ≠ 0) (hη : ∀ g, coindRep Φ e g f = (η g : ℂ) • f)
    (γ : unitaryGroupOf (FramedHermitianSpace.standard E (Fin 1)).gram) :
    (η ((FramedHermitianSpace.standard E (Fin 1)).finiteRationalEmbedding γ) : ℂ) =
      ∏ τ, (↑(GeneralLinearGroup.det (GeneralLinearGroup.map (starRingEnd ℂ)
        (Φ.unitaryAt τ 1 ((FramedHermitianSpace.standard E (Fin 1)).infiniteRationalEmbedding γ) :
          GL (Fin 1) ℂ)) ^ e τ) : ℂ) := by
  obtain ⟨x, hx⟩ : ∃ x, f.val x ≠ 0 := by
    by_contra h
    push Not at h
    exact hf0 (Subtype.ext (funext h))
  set g := (FramedHermitianSpace.standard E (Fin 1)).finiteRationalEmbedding γ
  have h1 : f.val (x * g) = (η g : ℂ) • f.val x := by
    have := congrFun (congrArg Subtype.val (hη g)) x
    rwa [coe_coind_apply] at this
  have h2 : f.val (x * g) = Φ.columnWeightRep 1 0 e
      ((FramedHermitianSpace.standard E (Fin 1)).infiniteRationalEmbedding γ) (f.val x) := by
    have hc : x * g = g * x :=
      Subtype.ext (Matrix.GeneralLinearGroup.commute_of_subsingleton (x : GL (Fin 1) 𝔸ᶠ[E]) g).eq
    rw [hc, ← FramedHermitianSpace.coefficientRep_apply]
    exact f.property γ x
  rw [h2, CMType.columnWeightRep_fin_one_apply] at h1
  exact (smul_left_injective ℂ hx h1).symm

/-- The determinant of the conjugate of the `τ`-component of the rational point `x / star x`, whose
`e τ`-th power is the weight factor at `τ`, is `Φ_τ(x / star x)⁻¹`. -/
private theorem det_unitaryAt_scalarRationalDivConj (τ : InfinitePlace E) (x : Eˣ) :
    (↑(GeneralLinearGroup.det (GeneralLinearGroup.map (starRingEnd ℂ)
      (Φ.unitaryAt τ 1 ((FramedHermitianSpace.standard E (Fin 1)).infiniteRationalEmbedding
        (scalarRationalDivConj (Fin 1) x)) : GL (Fin 1) ℂ))) : ℂ) =
      (Φ.embedding τ ((x : E) / star (x : E)))⁻¹ := by
  have hγ : ((FramedHermitianSpace.standard E (Fin 1)).infiniteRationalEmbedding
      (scalarRationalDivConj (Fin 1) x) : GL (Fin 1) (InfiniteAdeleRing E)) =
      GeneralLinearGroup.map (algebraMap E _) (GeneralLinearGroup.scalar (Fin 1) (x / star x)) := by
    rw [FramedHermitianSpace.coe_infiniteRationalEmbedding, FramedHermitianSpace.frame_standard,
      coe_scalarRationalDivConj, Prod.fst_one, inv_one, one_mul, mul_one]
  have hc : ((x / star x : Eˣ) : E) = (x : E) / star (x : E) := by
    rw [Units.val_div_eq_div_val, Units.coe_star]
  generalize x / star x = c at hγ hc
  rw [GeneralLinearGroup.val_det_apply, Matrix.det_fin_one]
  simp only [GeneralLinearGroup.map_apply, CMType.coe_unitaryAt, hγ]
  simp only [GeneralLinearGroup.val_map_apply, GeneralLinearGroup.coe_scalar, scalar_apply,
    map_zero, diagonal_map, Fin.isValue, map_apply, diagonal_apply_eq,
    CMType.infiniteAdeleToComplex_apply, InfiniteAdeleRing.algebraMap_apply,
    CMType.completionEmbedding_coe, IsCMField.star_eq_complexConj, map_div₀,
    IsCMField.complexEmbedding_complexConj, inv_div]
  rw [hc, map_div₀, map_div₀]
  congr 1
  rw [IsCMField.star_eq_complexConj, IsCMField.complexEmbedding_complexConj, Complex.conj_conj]

/-- The angular factor of `x` at `w` with exponent `2 e'(w)`, `e' = Φ.weightToDefault e`, is
`Φ_w(x / star x) ^ e w`. -/
private theorem angular_zpow_weightToDefault (w : InfinitePlace E) (x : Eˣ) :
    (w.embedding (x : E) / (‖w.embedding (x : E)‖ : ℂ)) ^ (2 * Φ.weightToDefault e w) =
      Φ.embedding w ((x : E) / star (x : E)) ^ e w := by
  have hsq : (w.embedding (x : E) / (‖w.embedding (x : E)‖ : ℂ)) ^ (2 : ℤ) =
      w.embedding ((x : E) / star (x : E)) := by
    rw [zpow_ofNat]
    refine (RCLike.div_conj_eq_div_norm_sq _).symm.trans ?_
    rw [map_div₀, IsCMField.star_eq_complexConj, IsCMField.complexEmbedding_complexConj]
  rw [_root_.zpow_mul, hsq, CMType.weightToDefault_apply]
  by_cases h : w.embedding ∈ Φ
  · rw [ite_eq_left h, Φ.embedding_of_mem h]
  · have hy : star ((x : E) / star (x : E)) = ((x : E) / star (x : E))⁻¹ := by
      rw [star_div₀, star_star, inv_div]
    have hs : (star w.embedding) ((x : E) / star (x : E)) =
        w.embedding ((x : E) / star (x : E))⁻¹ := by
      refine (ComplexEmbedding.conjugate_coe_eq w.embedding _).trans ?_
      rw [← hy, IsCMField.star_eq_complexConj (_ / _),
        IsCMField.complexEmbedding_complexConj]
    rw [ite_eq_right h, Φ.embedding_of_notMem h, hs, map_inv₀, _root_.inv_zpow']

section Local

variable {η : finiteAdelicUnitaryGroup E (Fin 1) →* ℂˣ}
  {f : coindV (FramedHermitianSpace.standard E (Fin 1)).finiteRationalEmbedding
    ((FramedHermitianSpace.standard E (Fin 1)).coefficientRep (Φ.columnWeightRep 1 0 e))}
  (hf0 : f ≠ 0) (hη : ∀ g, coindRep Φ e g f = (η g : ℂ) • f)

include hf0 hη in
/-- If `f` is spherical off `{v}`, its character is trivial on the unit scalars at every split
place `u` with `u, conj u ≠ v`. -/
theorem character_ofSplitPlace_scalar_eq_one {v : HeightOneSpectrum (𝓞 E)}
    {P : HeightOneSpectrum (𝓞 E) → ℂ[X]} (hS : (coindRep Φ e).IsSphericalOff {v} f P)
    {u : HeightOneSpectrum (𝓞 E)} (hu : u.conjPlace ≠ u) (huv : u ≠ v) (hucv : u.conjPlace ≠ v)
    (ξ : (u.adicCompletion E)ˣ) (hξ : Valued.v (ξ : u.adicCompletion E) = 1) :
    η (ofSplitPlace E (Fin 1) u hu (GeneralLinearGroup.scalar (Fin 1) ξ)) = 1 :=
  character_eq_one_of_apply_eq_self hf0 (hη _) ((isSphericalOff_iff.1 hS).2.1 _ (Subgroup.mem_inf.2
    ⟨ofSplitPlace_scalar_mem_integralAdelicUnitaryGroup hu hξ,
      supportedOn_mono (Set.compl_subset_compl.2 (by simp))
        (ofSplitPlace_mem_supportedOn_compl_pair hu huv.symm hucv.symm _)⟩))

end Local

/-- **The character of a rank-one eigenform is a Hecke character.** If a nonzero algebraic
modular form `f` of weight `(0, e)` in rank one is an eigenvector of `G_f` with character `η`, then
`y ↦ η(y / star y)` is a Hecke character of the finite ideles of type `2 e'`, with
`e' = Φ.weightToDefault e` the weight read through the embeddings `w.embedding`. -/
theorem isHeckeOfType_comp_scalarFiniteIdeleDivConj {η : finiteAdelicUnitaryGroup E (Fin 1) →* ℂˣ}
    {f : coindV (FramedHermitianSpace.standard E (Fin 1)).finiteRationalEmbedding
      ((FramedHermitianSpace.standard E (Fin 1)).coefficientRep (Φ.columnWeightRep 1 0 e))}
    (hf : f ∈ (FramedHermitianSpace.standard E (Fin 1)).algebraicModularForms
      (Φ.columnWeightRep 1 0 e))
    (hf0 : f ≠ 0) (hη : ∀ g, coindRep Φ e g f = (η g : ℂ) • f) :
    (η.comp (scalarFiniteIdeleDivConj E (Fin 1))).IsHeckeOfType
      fun w ↦ 2 * Φ.weightToDefault e w where
  isOpen_ker := by
    obtain ⟨U, hU⟩ :=
      ((FramedHermitianSpace.standard E (Fin 1)).mem_algebraicModularForms_iff _).1 hf
    have hηU : ∀ u ∈ U, η u = 1 := fun u hu ↦ character_eq_one_of_apply_eq_self hf0 (hη u)
      (Subtype.ext (funext fun x ↦ by rw [coe_coind_apply]; exact hU u hu x))
    have hopen : IsOpen
        (((U : Subgroup _).comap (scalarFiniteIdeleDivConj E (Fin 1)) : Subgroup _) :
        Set (FiniteAdeleRing (𝓞 E) E)ˣ) := U.isOpen.preimage continuous_scalarFiniteIdeleDivConj
    refine Subgroup.isOpen_mono ?_ hopen
    intro y hy
    exact hηU _ hy
  map_unitEmbedding_mul_prod_eq_one x := by
    rw [MonoidHom.comp_apply, scalarFiniteIdeleDivConj_unitEmbedding,
      character_finiteRationalEmbedding_eq_prod hf0 hη]
    simp only [Units.val_zpow_eq_zpow_val, det_unitaryAt_scalarRationalDivConj,
      angular_zpow_weightToDefault]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun τ _ ↦ ?_
    have hne : Φ.embedding τ ((x : E) / star (x : E)) ≠ 0 :=
      (map_ne_zero _).2 (div_ne_zero x.ne_zero (star_ne_zero.2 x.ne_zero))
    rw [_root_.inv_zpow', ← zpow_add₀ hne, neg_add_cancel, zpow_zero]


section HeckeCharacter

variable {η : finiteAdelicUnitaryGroup E (Fin 1) →* ℂˣ}
  (hT : (η.comp (scalarFiniteIdeleDivConj E (Fin 1))).IsHeckeOfType
    fun w ↦ 2 * Φ.weightToDefault e w)

/-- The Hecke character of `η ∘ scalarFiniteIdeleDivConj` has the infinity type
`normOneInfinityType (Φ.weightToDefault e)`, that is `σ ↦ ± e σ` with `+` on `Φ`. -/
theorem infinityType_toHeckeCharacter :
    hT.toHeckeCharacter.infinityType =
      (HeckeCharacter.normOneInfinityType (Φ.weightToDefault e)).toContinuous :=
  hT.infinityType_toHeckeCharacter _ (fun u ↦ IsTotallyComplex.isComplex u)
    (fun u ↦ HeckeCharacter.normOneInfinityType_add_conjugate _ _) fun u ↦ by
      rw [HeckeCharacter.normOneInfinityType_embedding,
        HeckeCharacter.normOneInfinityType_conjugate]
      ring

/-- The Hecke character of `η ∘ scalarFiniteIdeleDivConj` is unramified at a split place `w`
where `η` is trivial on the unit scalars. -/
theorem conductorExponent_toHeckeCharacter_eq_zero {w : HeightOneSpectrum (𝓞 E)}
    (hw : w.conjPlace ≠ w)
    (h1 : ∀ ξ : (w.adicCompletion E)ˣ, Valued.v (ξ : w.adicCompletion E) = 1 →
      η (ofSplitPlace E (Fin 1) w hw (GeneralLinearGroup.scalar (Fin 1) ξ)) = 1) :
    hT.toHeckeCharacter.conductorExponent w = 0 := by
  refine (hT.toHeckeCharacter.conductorExponent_eq_zero_iff w).2 fun ξ hξ ↦ ?_
  rw [HeightOneSpectrum.mem_unitFiltration_zero_adicCompletion_iff] at hξ
  rw [hT.finiteComponent_toHeckeCharacter_apply, MonoidHom.comp_apply,
    scalarFiniteIdeleDivConj_unitsOfAdicCompletion hw]
  exact h1 ξ hξ

end HeckeCharacter

open TauCeti.GlobalNumberFields.HeckeCharacter Filter Representation in
open scoped Classical in
/-- **Rank-one eigenforms and their Hecke characters.** For a weight `e` and a split place `w`
there is a rank-one algebraic modular form `φ` of weight `(0, e)`, a split Hecke eigenform with
system `P` and spherical at `w`, and an algebraic Hecke character `θ` of type
`normOneInfinityType (Φ.weightToDefault e)`, that is `σ ↦ ± e σ` with `+` on `Φ`, unramified at
`w`, such that the Hecke polynomial of `φ` at `w` and the
polynomials `P` at most Frobenius data are `X - θ(ϖ)` for uniformizers `ϖ`. -/
theorem exists_isSplitHeckeEigenform_heckeCharacter (e : InfinitePlace E → ℤ)
    {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w) :
    ∃ (φ : ((FramedHermitianSpace.standard E (Fin 1)).algebraicModularForms
      (Φ.columnWeightRep 1 0 e)).toSubmodule) (P : HeightOneSpectrum (𝓞 E) → ℂ[X])
      (θ : HeckeCharacter E),
      ((FramedHermitianSpace.standard E (Fin 1)).algebraicModularForms
        (Φ.columnWeightRep 1 0 e)).toRepresentation.IsSplitHeckeEigenform φ P ∧
      (∀ g ∈ integralAdelicUnitaryGroup E (Fin 1) ⊓ supportedOn E (Fin 1) {w, w.conjPlace},
        ((FramedHermitianSpace.standard E (Fin 1)).algebraicModularForms
          (Φ.columnWeightRep 1 0 e)).toRepresentation g φ = φ) ∧
      θ.infinityType = (normOneInfinityType (Φ.weightToDefault e)).toContinuous ∧
      θ.conductorExponent w = 0 ∧
      (∀ ϖ : (w.adicCompletion E)ˣ, Valued.v (ϖ : w.adicCompletion E) = WithZero.exp (-1) →
        ((FramedHermitianSpace.standard E (Fin 1)).algebraicModularForms
          (Φ.columnWeightRep 1 0 e)).toRepresentation.HasSplitHeckePolynomialAt w hw φ
            (X - C (θ.finiteComponent w ϖ : ℂ))) ∧
      ∀ᶠ y : TauCeti.GaloisRep.FrobeniusDatum E in TauCeti.GaloisRep.mostFrobenii E,
        ∀ ϖ : (y.place.adicCompletion E)ˣ,
          Valued.v (ϖ : y.place.adicCompletion E) = WithZero.exp (-1) →
            P y.place = X - C (θ.finiteComponent y.place ϖ : ℂ) := by
  classical
  set R := ((FramedHermitianSpace.standard E (Fin 1)).algebraicModularForms
    (Φ.columnWeightRep 1 0 e)).toRepresentation
  have : Nontrivial (columnEmbeddingWeight 1 0 e).CoefficientSpace := by
    obtain ⟨x, hx, -⟩ := (columnEmbeddingWeight 1 0 e).exists_highestWeightVector
    exact ⟨⟨x, 0, hx⟩⟩
  obtain ⟨η, f, hf, hη, v, P, hvw, hvcw, hS⟩ :=
    (FramedHermitianSpace.standard E (Fin 1)).exists_isSphericalOff_character_rank_one
      (k := ℂ) (Φ.columnWeightRep 1 0 e) w
  have hf0 : f ≠ 0 := (isSphericalOff_iff.1 hS).1
  have hT := RankOne.isHeckeOfType_comp_scalarFiniteIdeleDivConj hf hf0 hη
  set θ₁ := hT.toHeckeCharacter
  let φ : ((FramedHermitianSpace.standard E (Fin 1)).algebraicModularForms
      (Φ.columnWeightRep 1 0 e)).toSubmodule := ⟨f, hf⟩
  have hφ : ∀ g, R g φ = (η g : ℂ) • φ := fun g ↦ Subtype.ext (hη g)
  -- at split places away from `v`
  have h1 : ∀ u (hu : u.conjPlace ≠ u), u ≠ v → u.conjPlace ≠ v →
      ∀ ξ : (u.adicCompletion E)ˣ, Valued.v (ξ : u.adicCompletion E) = 1 →
        η (ofSplitPlace E (Fin 1) u hu (Matrix.GeneralLinearGroup.scalar (Fin 1) ξ)) = 1 :=
    fun u hu huv hucv ξ hξ ↦ RankOne.character_ofSplitPlace_scalar_eq_one hf0 hη hS hu huv hucv ξ hξ
  have hpoly : ∀ u (hu : u.conjPlace ≠ u), u ≠ v → u.conjPlace ≠ v →
      ∀ ϖ : (u.adicCompletion E)ˣ, Valued.v (ϖ : u.adicCompletion E) = WithZero.exp (-1) →
        R.HasSplitHeckePolynomialAt u hu φ (X - C (θ₁.finiteComponent u ϖ : ℂ)) :=
    fun u hu huv hucv ϖ hϖ ↦ by
      rw [hT.finiteComponent_toHeckeCharacter_apply, MonoidHom.comp_apply,
        scalarFiniteIdeleDivConj_unitsOfAdicCompletion hu]
      exact Representation.hasSplitHeckePolynomialAt_of_character hφ (h1 u hu huv hucv) ϖ hϖ
  choose ϖs hϖs using fun u : HeightOneSpectrum (𝓞 E) ↦
    (TauCeti.exists_isUniformizer (u.adicCompletion E)).imp fun _ h ↦ by
      rwa [HeightOneSpectrum.isUniformizer_iff_valued_eq_exp_neg_one] at h
  let P' : HeightOneSpectrum (𝓞 E) → ℂ[X] := fun u ↦ X - C (θ₁.finiteComponent u (ϖs u) : ℂ)
  have hfix : ∀ g ∈ integralAdelicUnitaryGroup E (Fin 1) ⊓
      supportedOn E (Fin 1) ({v} : Set (HeightOneSpectrum (𝓞 E)))ᶜ, R g φ = φ :=
    fun g hg ↦ Subtype.ext ((isSphericalOff_iff.1 hS).2.1 g hg)
  have hS' : R.IsSphericalOff {v} φ P' := isSphericalOff_iff.2
    ⟨fun h ↦ hf0 (congrArg Subtype.val h), hfix,
      fun u hu huS hucS ↦ hpoly u hu huS hucS (ϖs u) (hϖs u)⟩
  refine ⟨φ, P', θ₁, hS'.isSplitHeckeEigenform (Set.finite_singleton v), ?_,
    infinityType_toHeckeCharacter hT,
    conductorExponent_toHeckeCharacter_eq_zero hT hw (h1 w hw (Ne.symm hvw) (Ne.symm hvcw)),
    hpoly w hw (Ne.symm hvw) (Ne.symm hvcw), ?_⟩
  · refine fun g hg ↦ hfix g (Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hg).1,
      supportedOn_mono (fun p hp ↦ ?_) (Subgroup.mem_inf.1 hg).2⟩)
    rcases hp with rfl | rfl
    exacts [Ne.symm hvw, Ne.symm hvcw]
  · filter_upwards [GaloisRep.eventually_mostFrobenii θ₁.eventually_conductorExponent_eq_zero]
      with y hy ϖ hϖ
    simp only [P']
    rw [θ₁.finiteComponent_eq_of_valued_eq hy ((hϖs _).trans hϖ.symm)]

end TauCeti.RankOne
