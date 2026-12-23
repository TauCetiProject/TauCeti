/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.MostFrobenii.Basic
public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.RankOneEigenform
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.Weight
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Determinant
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.DeterminantCharacter
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitPlace.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Support
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.FiniteComponent
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.InfinityType
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.OfType
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Restriction
public import TauCeti.NumberTheory.NumberField.Global.InfinityType.Basic
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Rational
public import TauCeti.RepresentationTheory.DiscreteSeries.RegularParameter.Basic
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.GeneralLinearGroup
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.LocalUnits
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unique
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Projective
import TauCeti.NumberTheory.AlgebraicWeight.Representation
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Scalar

/-!
# The Hecke character of a rank-one eigenform

Let `E` be a CM field with a CM type `Φ` and let `f` be a nonzero algebraic modular form of
weight `(0, e)` on the standard definite hermitian space of rank one. In rank one `U(1)(𝔸_f)` is
commutative and the weight is the character `z ↦ ∏_τ det (conj (Φ_τ z)) ^ e τ`
(`TauCeti.CMType.columnWeightRep_fin_one_apply`). If `f` is an eigenvector of `U(1)(𝔸_f)` with
character `η`, then `y ↦ η(y / star y)` is a Hecke character of the finite ideles of type `2 e'`
(`TauCeti.RankOne.isHeckeOfType`), where `e' w = ± e w` with `+` when `w.embedding ∈ Φ`. Its Hecke
character `θ` has infinity type `σ ↦ ± e σ`, its local components at split places are the
eigenvalues of `f`, and the Hecke polynomial of `f` at a split place `w` where `f` is spherical
is `X - θ_w(ϖ)`.

## Main definitions

* `TauCeti.finiteAdelicUnitaryGroup.finiteDivConjFin`: the continuous homomorphism
  `y ↦ y / star y` from the finite ideles to `U(1)(𝔸_f)`, as scalars indexed by `Fin 1`.

## Main results

* `TauCeti.RankOne.isHeckeOfType`: the character of a rank-one eigenform, read through
  `finiteDivConjFin`, is a Hecke character of type `2 e'`.
* `TauCeti.RankOne.hasSplitHeckePolynomialAt_of_eigen`: an eigenvector of `U(1)(𝔸_f)` whose
  character is trivial on the unit scalars at a split place `u` has Hecke polynomial
  `X - η(ι_u(ϖ))` at `u`.
* `TauCeti.RankOne.exists_isSplitHeckeEigenform_heckeCharacter`: for a split place `w` there are
  a rank-one split Hecke eigenform `φ` of weight `(0, e)`, spherical at `w`, and an algebraic Hecke
  character `θ` of type `σ ↦ ± e σ`, unramified at `w`, with Hecke polynomials `X - θ(ϖ)` at `w`
  and at most Frobenius data.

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

open NumberField TauCeti.GlobalNumberFields
open scoped TensorProduct

namespace MonoidHom

variable {K : Type*} [Field K] [NumberField K]
  {ψ : (IsDedekindDomain.FiniteAdeleRing (𝓞 K) K)ˣ →* ℂˣ} {n : InfinitePlace K → ℤ}

/-- On a totally complex field, the Hecke character of a finite-idele character of angular type `n`
has the algebraic infinity type `a` when `a` has weight `0` at every place and angular frequency
`n`. -/
theorem IsHeckeOfType.infinityType_toHeckeCharacter (hψ : ψ.IsHeckeOfType n)
    (a : AlgebraicInfinityType K) (hK : ∀ w : InfinitePlace K, w.IsComplex)
    (ha : ∀ w : InfinitePlace K, a w.embedding + a (ComplexEmbedding.conjugate w.embedding) = 0)
    (hn : ∀ w : InfinitePlace K, a w.embedding - a (ComplexEmbedding.conjugate w.embedding) = n w) :
    hψ.toHeckeCharacter.infinityType = AlgebraicInfinityType.toContinuous a := by
  rw [HeckeCharacter.infinityType_eq_iff]
  refine ⟨fun w ↦ absurd (hK w.val) (InfinitePlace.not_isComplex_iff_isReal.2 w.property),
    fun w ↦ ?_⟩
  rw [hψ.complexComponent_toHeckeCharacter]
  congr 1
  · simp only [AlgebraicInfinityType.toContinuous_complexExponent]
    exact_mod_cast (ha w.val).symm
  · simp only [AlgebraicInfinityType.toContinuous_complexAngularFrequency]
    exact (hn w.val).symm

end MonoidHom

namespace TauCeti

/-- The Weyl module of a shape with no boxes carries the trivial action. -/
theorem weylRepOfShape_apply_of_card_eq_zero {k : Type*} [CommRing k] [Algebra ℚ k] {n : ℕ}
    {μ : YoungDiagram} (hμ : μ.card = 0) (g : GL (Fin n) k)
    (x : (weylModuleOfShape k n μ).toSubmodule) : weylRepOfShape k n μ g x = x := by
  refine Subtype.ext ?_
  rw [weylRepOfShape_apply_coe]
  have key : ∀ (d : ℕ), d = 0 → ∀ y : ⨂[k]^d (Fin n → k), tensorPowerRep k n d g y = y := by
    rintro d rfl y
    rw [Representation.tensorPower_zero_apply, LinearMap.id_apply]
  exact key _ hμ _

/-- A dominant weight of rank one has no polynomial part. -/
theorem DominantWeight.card_detShiftShape_fin_one (l : DominantWeight 1) :
    l.detShiftShape.card = 0 := by
  have h0 : l.detShiftShape.colLen 0 = 0 := by
    have := DominantWeight.colLen_zero_detShiftShape_le_pred l
    omega
  refine Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun c hc ↦ ?_)
  have h00 : ((0, 0) : ℕ × ℕ) ∈ l.detShiftShape :=
    l.detShiftShape.up_left_mem (Nat.zero_le c.1) (Nat.zero_le c.2) hc
  rw [YoungDiagram.mem_iff_lt_colLen, h0] at h00
  exact Nat.lt_irrefl 0 h00

/-- In rank one the rational Weyl representation of `l` is the character `det ^ l₀`. -/
theorem rationalWeylRep_fin_one_apply {k : Type*} [Field k] [Algebra ℚ k] (l : DominantWeight 1)
    (g : GL (Fin 1) k) (x : (weylModuleOfShape k 1 l.detShiftShape).toSubmodule) :
    rationalWeylRep k 1 l g x =
      (↑(Matrix.GeneralLinearGroup.det g ^ l.val 0) : k) • x := by
  rw [rationalWeylRep_apply, weylRepOfShape_apply_of_card_eq_zero
    (DominantWeight.card_detShiftShape_fin_one l), DominantWeight.detShift_succ]
  rfl

/-- In rank one the coefficient representation of an embedding weight `a` is the character
`g ↦ ∏_i det (g i) ^ (a i)₀`. -/
theorem EmbeddingWeight.coefficientRep_fin_one_apply {ι : Type*} [Fintype ι]
    (a : EmbeddingWeight ι 1) (g : ι → GL (Fin 1) ℂ) (x : a.CoefficientSpace) :
    a.coefficientRep g x =
      (∏ i, (↑(Matrix.GeneralLinearGroup.det (g i) ^ (a i).val 0) : ℂ)) • x := by
  have h : a.coefficientRep g =
      (∏ i, (↑(Matrix.GeneralLinearGroup.det (g i) ^ (a i).val 0) : ℂ)) • LinearMap.id := by
    refine PiTensorProduct.ext (MultilinearMap.ext fun v ↦ ?_)
    rw [LinearMap.compMultilinearMap_apply, LinearMap.compMultilinearMap_apply,
      EmbeddingWeight.coefficientRep_apply_tprod, LinearMap.smul_apply, LinearMap.id_apply]
    simp only [rationalWeylRep_fin_one_apply]
    exact (PiTensorProduct.tprod ℂ).map_smul_univ _ _
  rw [h, LinearMap.smul_apply, LinearMap.id_apply]

/-- In rank one, `z` acts in `columnWeightRep 1 0 e` by the scalar
`∏_τ det (conj (Φ_τ z)) ^ e τ`. -/
theorem CMType.columnWeightRep_fin_one_apply {E : Type*} [Field E] [NumberField E] [IsCMField E]
    (Φ : CMType E) (e : InfinitePlace E → ℤ) (z : infiniteAdelicUnitaryGroup E (1 : Fin 1 → ℤˣ))
    (x : (columnEmbeddingWeight 1 0 e).CoefficientSpace) :
    Φ.columnWeightRep 1 0 e z x = (∏ τ, (↑(Matrix.GeneralLinearGroup.det
      (Matrix.GeneralLinearGroup.map (starRingEnd ℂ) (Φ.unitaryAt τ 1 z : GL (Fin 1) ℂ)) ^
        e τ) : ℂ)) • x := by
  rw [CMType.columnWeightRep_apply, EmbeddingWeight.coefficientRep_fin_one_apply]
  refine congrArg (· • x) (Finset.prod_congr rfl fun τ _ ↦ ?_)
  rw [columnEmbeddingWeight_apply_coe, Fin.val_zero,
    columnHighestWeight_eq_of_le_succ (by norm_num)]

end TauCeti

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix NumberField.IsCMField
open scoped NumberField.AdeleRing

namespace TauCeti.finiteAdelicUnitaryGroup

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

variable (E) in
/-- The finite part `u ↦ u_f` of a norm-one idele, as a scalar point of `U(1)(𝔸_f)` indexed by
`Fin 1`. -/
noncomputable def ofNormOneFin :
    normOneIdeles (maximalRealSubfield E) E →* finiteAdelicUnitaryGroup E (Fin 1) :=
  ((GeneralLinearGroup.scalar (Fin 1)).comp
      ((IdeleGroup.toFiniteIdele (𝓞 E) E).comp (normOneIdeles _ E).subtype)).codRestrict _
    fun x ↦ mem_unitarySubgroup_GL_iff_mem_unitaryGroup.2 <| by
      simpa [GeneralLinearGroup.coe_scalar] using
        (Matrix.UnitaryGroup.scalarHom (Fin 1) 𝔸ᶠ[E]
          ⟨_, toFiniteIdele_mem_unitary_of_mem_normOneIdeles x.property⟩).property

/-- The point `ofNormOneFin E u` is the scalar matrix of the finite part of `u`. -/
@[simp]
theorem coe_ofNormOneFin (x : normOneIdeles (maximalRealSubfield E) E) :
    (ofNormOneFin E x : GL (Fin 1) 𝔸ᶠ[E]) =
      GeneralLinearGroup.scalar (Fin 1) (IdeleGroup.toFiniteIdele (𝓞 E) E x.val) :=
  (rfl)

/-- The finite part `u ↦ u_f` of a norm-one idele is continuous. -/
theorem continuous_ofNormOneFin : Continuous (ofNormOneFin E) := by
  have hf : Continuous fun x : normOneIdeles (maximalRealSubfield E) E ↦
      IdeleGroup.toFiniteIdele (𝓞 E) E x.val :=
    (IdeleGroup.continuous_toFiniteIdele (𝓞 E) E).comp continuous_subtypeVal
  exact Continuous.subtype_mk (GeneralLinearGroup.continuous_scalar.comp hf) _

omit [IsCMField E] in
/-- The scalar `u` placed at `w` is the scalar of the finite idele `u` placed at `w`. -/
theorem ofAdicCompletionGL_scalar_fin_one (w : HeightOneSpectrum (𝓞 E))
    (u : (w.adicCompletion E)ˣ) :
    ofAdicCompletionGL E w (GeneralLinearGroup.scalar (Fin 1) u) =
      GeneralLinearGroup.scalar (Fin 1) (unitsOfAdicCompletion E w u) := by
  refine generalLinearGroup_ext fun v ↦ ?_
  rcases eq_or_ne v w with rfl | hv
  · have h := map_proj_ofAdicCompletionGL_self (K := E) v (GeneralLinearGroup.scalar (Fin 1) u)
    refine h.trans (Units.ext (Matrix.ext fun i j ↦ ?_))
    fin_cases i; fin_cases j
    simp
  · have h := map_proj_ofAdicCompletionGL_of_ne (K := E) hv (GeneralLinearGroup.scalar (Fin 1) u)
    refine h.trans (Units.ext (Matrix.ext fun i j ↦ ?_))
    fin_cases i; fin_cases j
    simp [ofAdicCompletion_apply_of_ne E hv]

/-- The norm-one idele `y / conj y` of the local idele `y` with component `u` at a split place `w`
gives the point `ι_w(u)` of `U(1)(𝔸_f)`. -/
theorem ofNormOneFin_ideleDivConj_ofAdicCompletion {w : HeightOneSpectrum (𝓞 E)}
    (hw : w.conjPlace ≠ w) (u : (w.adicCompletion E)ˣ) :
    ofNormOneFin E (ideleDivConj (IdeleGroup.ofAdicCompletion (𝓞 E) E w u)) =
      ofSplitPlace E (Fin 1) w hw (GeneralLinearGroup.scalar (Fin 1) u) := by
  refine Subtype.ext ?_
  rw [coe_ofNormOneFin, coe_ideleDivConj_ofAdicCompletion, IdeleGroup.toFiniteIdele_ofFiniteIdele,
    coe_ofSplitPlace, ofAdicCompletionGL_scalar_fin_one, map_div, div_eq_mul_inv]
  congr 2
  refine Units.ext (Matrix.ext fun i j ↦ ?_)
  fin_cases i; fin_cases j
  simp [Matrix.star_apply]

variable (E) in
/-- `y ↦ y / star y` from the finite ideles to `U(1)(𝔸_f)`, as scalars indexed by `Fin 1`. -/
noncomputable def finiteDivConjFin :
    (FiniteAdeleRing (𝓞 E) E)ˣ →* finiteAdelicUnitaryGroup E (Fin 1) :=
  (ofNormOneFin E).comp ((ideleDivConj : IdeleGroup (𝓞 E) E →ₜ* _).toMonoidHom.comp
    (IdeleGroup.ofFiniteIdele (𝓞 E) E))

/-- `finiteDivConjFin` is continuous. -/
theorem continuous_finiteDivConjFin : Continuous (finiteDivConjFin E) :=
  continuous_ofNormOneFin.comp
    ((ideleDivConj : IdeleGroup (𝓞 E) E →ₜ* _).continuous.comp
      (IdeleGroup.continuous_ofFiniteIdele (𝓞 E) E))

/-- `finiteDivConjFin E y` is the scalar `y / star y`. -/
theorem coe_finiteDivConjFin (y : (FiniteAdeleRing (𝓞 E) E)ˣ) :
    (finiteDivConjFin E y : GL (Fin 1) 𝔸ᶠ[E]) = GeneralLinearGroup.scalar (Fin 1) (y / star y) := by
  change (ofNormOneFin E (ideleDivConj (IdeleGroup.ofFiniteIdele (𝓞 E) E y)) : GL (Fin 1) 𝔸ᶠ[E]) = _
  rw [coe_ofNormOneFin, coe_ideleDivConj_ofFiniteIdele, IdeleGroup.toFiniteIdele_ofFiniteIdele]

/-- At a split place `w`, `finiteDivConjFin` of the local idele `u` placed at `w` is `ι_w(u)`. -/
theorem finiteDivConjFin_unitsOfAdicCompletion {w : HeightOneSpectrum (𝓞 E)}
    (hw : w.conjPlace ≠ w) (u : (w.adicCompletion E)ˣ) :
    finiteDivConjFin E (unitsOfAdicCompletion E w u) =
      ofSplitPlace E (Fin 1) w hw (GeneralLinearGroup.scalar (Fin 1) u) := by
  rw [← ofNormOneFin_ideleDivConj_ofAdicCompletion hw u,
    HeightOneSpectrum.ofAdicCompletion_eq_ofFiniteIdele]
  rfl

/-- The scalar `x / star x` of `U(1)(E)`, for `x ∈ Eˣ`. -/
noncomputable def rationalDivStar (x : Eˣ) :
    unitaryGroupOf (FramedHermitianSpace.standard E (Fin 1)).gram :=
  ⟨GeneralLinearGroup.scalar (Fin 1) (x / star x), by
    have hx : star ((x : E) / star (x : E)) * ((x : E) / star (x : E)) = 1 := by
      have h1 : (x : E) ≠ 0 := x.ne_zero
      have h2 : star (x : E) ≠ 0 := star_ne_zero.2 h1
      rw [star_div₀, star_star]
      field_simp
    rw [mem_unitaryGroupOf_iff, FramedHermitianSpace.gram_standard, Matrix.mul_one,
      GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.star_eq_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    refine congrArg Matrix.diagonal (funext fun _ ↦ ?_)
    simp only [Pi.star_apply, Units.val_div_eq_div_val, Units.coe_star]
    exact hx⟩

/-- `rationalDivStar x` is the scalar `x / star x`. -/
theorem coe_rationalDivStar (x : Eˣ) :
    (rationalDivStar x : GL (Fin 1) E) = GeneralLinearGroup.scalar (Fin 1) (x / star x) :=
  (rfl)

/-- On principal finite ideles, `finiteDivConjFin` is the finite rational embedding of the
scalar `x / star x`. -/
theorem finiteDivConjFin_unitEmbedding (x : Eˣ) :
    finiteDivConjFin E (unitEmbedding (𝓞 E) E x) =
      (FramedHermitianSpace.standard E (Fin 1)).finiteRationalEmbedding (rationalDivStar x) := by
  refine Subtype.ext ?_
  rw [coe_finiteDivConjFin, FramedHermitianSpace.coe_finiteRationalEmbedding,
    FramedHermitianSpace.frame_standard, star_unitEmbedding, ← map_div, coe_rationalDivStar]
  generalize x / star x = c
  refine Units.ext (Matrix.ext fun i j ↦ ?_)
  fin_cases i; fin_cases j
  simp

end TauCeti.finiteAdelicUnitaryGroup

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
theorem eigenvalue_finiteRationalEmbedding {η : finiteAdelicUnitaryGroup E (Fin 1) →* ℂˣ}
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

omit [IsCMField E] in
/-- The complex conjugate of `Φ_τ(y)` is `Φ_τ(star y)`. -/
theorem starRingEnd_embedding (τ : InfinitePlace E) (y : E) [IsCMField E] :
    starRingEnd ℂ (Φ.embedding τ y) = Φ.embedding τ (star y) := by
  rw [NumberField.IsCMField.star_eq_complexConj, NumberField.IsCMField.complexEmbedding_complexConj]

/-- The weight factor at `τ` of the rational point `x / star x` is `Φ_τ(x / star x)⁻¹`. -/
theorem det_unitaryAt_rationalDivStar (τ : InfinitePlace E) (x : Eˣ) :
    (↑(GeneralLinearGroup.det (GeneralLinearGroup.map (starRingEnd ℂ)
      (Φ.unitaryAt τ 1 ((FramedHermitianSpace.standard E (Fin 1)).infiniteRationalEmbedding
        (rationalDivStar x)) : GL (Fin 1) ℂ))) : ℂ) =
      (Φ.embedding τ ((x : E) / star (x : E)))⁻¹ := by
  have hγ : ((FramedHermitianSpace.standard E (Fin 1)).infiniteRationalEmbedding
      (rationalDivStar x) : GL (Fin 1) (InfiniteAdeleRing E)) =
      GeneralLinearGroup.map (algebraMap E _) (GeneralLinearGroup.scalar (Fin 1) (x / star x)) := by
    rw [FramedHermitianSpace.coe_infiniteRationalEmbedding, FramedHermitianSpace.frame_standard,
      coe_rationalDivStar, Prod.fst_one, inv_one, one_mul, mul_one]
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
  rw [hc, map_div₀, map_div₀, starRingEnd_embedding (Φ := Φ) τ (star (x : E)), star_star]

/-- For `z ≠ 0`, `(z / |z|)² = z / conj z`. -/
theorem div_norm_sq_eq_div_conj {z : ℂ} (hz : z ≠ 0) :
    (z / (‖z‖ : ℂ)) ^ 2 = z / starRingEnd ℂ z := by
  have hc : starRingEnd ℂ z ≠ 0 := (map_ne_zero _).2 hz
  rw [div_pow, ← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  field_simp

variable (Φ e) in
open scoped Classical in
/-- The weight `e` read through `w.embedding`: `e w` if `w.embedding ∈ Φ`, else `-e w`. -/
noncomputable def twistedWeight (w : InfinitePlace E) : ℤ :=
  if w.embedding ∈ Φ then e w else -e w

omit [NumberField E] [IsCMField E] in
/-- `e'(w) = e w` when `w.embedding ∈ Φ`. -/
theorem twistedWeight_of_mem {w : InfinitePlace E} (h : w.embedding ∈ Φ) :
    twistedWeight Φ e w = e w := by
  classical
  exact ite_eq_left h

omit [NumberField E] [IsCMField E] in
/-- `e'(w) = -e w` when `w.embedding ∉ Φ`. -/
theorem twistedWeight_of_notMem {w : InfinitePlace E} (h : w.embedding ∉ Φ) :
    twistedWeight Φ e w = -e w := by
  classical
  exact ite_eq_right h

/-- The angular factor of `x` at `w` with exponent `2 e'(w)` is `Φ_w(x / star x) ^ e w`. -/
theorem angular_zpow_twistedWeight (w : InfinitePlace E) (x : Eˣ) :
    (w.embedding (x : E) / (‖w.embedding (x : E)‖ : ℂ)) ^ (2 * twistedWeight Φ e w) =
      Φ.embedding w ((x : E) / star (x : E)) ^ e w := by
  have hz : w.embedding (x : E) ≠ 0 := (map_ne_zero _).2 x.ne_zero
  have hsq : (w.embedding (x : E) / (‖w.embedding (x : E)‖ : ℂ)) ^ (2 : ℤ) =
      w.embedding ((x : E) / star (x : E)) := by
    rw [zpow_ofNat, div_norm_sq_eq_div_conj hz, map_div₀, IsCMField.star_eq_complexConj,
      IsCMField.complexEmbedding_complexConj]
  rw [_root_.zpow_mul, hsq]
  classical
  by_cases h : w.embedding ∈ Φ
  · rw [twistedWeight, ite_eq_left h, Φ.embedding_of_mem h]
  · have hy : star ((x : E) / star (x : E)) = ((x : E) / star (x : E))⁻¹ := by
      rw [star_div₀, star_star, inv_div]
    have hs : (star w.embedding) ((x : E) / star (x : E)) =
        w.embedding ((x : E) / star (x : E))⁻¹ := by
      change (ComplexEmbedding.conjugate w.embedding) _ = _
      rw [ComplexEmbedding.conjugate_coe_eq, ← hy, IsCMField.star_eq_complexConj (_ / _),
        IsCMField.complexEmbedding_complexConj]
    rw [twistedWeight, ite_eq_right h, Φ.embedding_of_notMem h, hs, map_inv₀, _root_.inv_zpow']

/-- **The character of a rank-one eigenform is a Hecke character.** If a nonzero algebraic
modular form `f` of weight `(0, e)` in rank one is an eigenvector of `G_f` with character `η`, then
`y ↦ η(y / star y)` is a Hecke character of the finite ideles of type `2 e'`, with `e'` the weight
read through the embeddings `w.embedding`. -/
theorem isHeckeOfType {η : finiteAdelicUnitaryGroup E (Fin 1) →* ℂˣ}
    {f : coindV (FramedHermitianSpace.standard E (Fin 1)).finiteRationalEmbedding
      ((FramedHermitianSpace.standard E (Fin 1)).coefficientRep (Φ.columnWeightRep 1 0 e))}
    (hf : f ∈ (FramedHermitianSpace.standard E (Fin 1)).algebraicModularForms
      (Φ.columnWeightRep 1 0 e))
    (hf0 : f ≠ 0) (hη : ∀ g, coindRep Φ e g f = (η g : ℂ) • f) :
    (η.comp (finiteDivConjFin E)).IsHeckeOfType fun w ↦ 2 * twistedWeight Φ e w where
  isOpen_ker := by
    obtain ⟨U, hU⟩ :=
      ((FramedHermitianSpace.standard E (Fin 1)).mem_algebraicModularForms_iff _).1 hf
    have hηU : ∀ u ∈ U, η u = 1 := fun u hu ↦ by
      have hfix : coindRep Φ e u f = f :=
        Subtype.ext (funext fun x ↦ by rw [coe_coind_apply]; exact hU u hu x)
      rw [hη u] at hfix
      exact Units.ext (smul_left_injective ℂ hf0 (hfix.trans (one_smul ℂ f).symm))
    have hopen : IsOpen (((U : Subgroup _).comap (finiteDivConjFin E) : Subgroup _) :
        Set (FiniteAdeleRing (𝓞 E) E)ˣ) := U.isOpen.preimage continuous_finiteDivConjFin
    refine Subgroup.isOpen_mono ?_ hopen
    intro y hy
    exact hηU _ hy
  map_unitEmbedding_mul_prod_eq_one x := by
    rw [MonoidHom.comp_apply, finiteDivConjFin_unitEmbedding,
      eigenvalue_finiteRationalEmbedding hf0 hη]
    simp only [Units.val_zpow_eq_zpow_val, det_unitaryAt_rationalDivStar,
      angular_zpow_twistedWeight]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun τ _ ↦ ?_
    have hne : Φ.embedding τ ((x : E) / star (x : E)) ≠ 0 :=
      (map_ne_zero _).2 (div_ne_zero x.ne_zero (star_ne_zero.2 x.ne_zero))
    rw [_root_.inv_zpow', ← zpow_add₀ hne, neg_add_cancel, zpow_zero]

/-- A unit scalar at a split place `u` gives a point of `K₀`. -/
theorem ofSplitPlace_scalar_mem_integral {u : HeightOneSpectrum (𝓞 E)} (hu : u.conjPlace ≠ u)
    (ξ : (u.adicCompletion E)ˣ) (hξ : Valued.v (ξ : u.adicCompletion E) = 1) :
    ofSplitPlace E (Fin 1) u hu (GeneralLinearGroup.scalar (Fin 1) ξ) ∈
      integralAdelicUnitaryGroup E (Fin 1) := by
  have h1 : (ξ : u.adicCompletion E) ∈ u.adicCompletionIntegers E :=
    (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 E) E u).2 hξ.le
  have h2 : ((ξ⁻¹ : (u.adicCompletion E)ˣ) : u.adicCompletion E) ∈
      u.adicCompletionIntegers E := by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers, Units.val_inv_eq_inv_val, map_inv₀, hξ,
      inv_one]
  let ξ' : (u.adicCompletionIntegers E)ˣ :=
    ⟨⟨ξ, h1⟩, ⟨_, h2⟩, Subtype.ext ξ.mul_inv, Subtype.ext ξ.inv_mul⟩
  rw [ofSplitPlace_mem_integralAdelicUnitaryGroup_iff]
  refine ⟨GeneralLinearGroup.scalar (Fin 1) ξ', Units.ext (Matrix.ext fun i j ↦ ?_)⟩
  fin_cases i; fin_cases j
  simp [ξ']

/-- At a split place `u` with `u, conj u ≠ v`, the image of `ι_u` is trivial at `v`. -/
theorem ofSplitPlace_mem_supportedOn_compl_singleton {u v : HeightOneSpectrum (𝓞 E)}
    (hu : u.conjPlace ≠ u) (huv : u ≠ v) (hucv : u.conjPlace ≠ v)
    (g : GL (Fin 1) (u.adicCompletion E)) :
    ofSplitPlace E (Fin 1) u hu g ∈ supportedOn E (Fin 1) ({v} : Set (HeightOneSpectrum (𝓞 E)))ᶜ :=
  supportedOn_mono (fun p hp ↦ by
    rcases hp with rfl | rfl
    exacts [huv, hucv]) (ofSplitPlace_mem_supportedOn hu g)

/-- **The Hecke polynomial from an eigencharacter, in rank one.** Let `m` be an eigenvector of
`G_f` with character `η`, trivial on the unit scalars at the split place `u`. Then `m` has Hecke
polynomial `X - η(ι_u(ϖ))` at `u`, for every `ϖ` of valuation `exp (-1)`. -/
theorem hasSplitHeckePolynomialAt_of_eigen {M : Type*} [AddCommMonoid M] [Module ℂ M]
    {τ : Representation ℂ (finiteAdelicUnitaryGroup E (Fin 1)) M} {m : M}
    {η : finiteAdelicUnitaryGroup E (Fin 1) →* ℂˣ} (hm : ∀ g, τ g m = (η g : ℂ) • m)
    {u : HeightOneSpectrum (𝓞 E)} (hu : u.conjPlace ≠ u)
    (h1 : ∀ ξ : (u.adicCompletion E)ˣ, Valued.v (ξ : u.adicCompletion E) = 1 →
      η (ofSplitPlace E (Fin 1) u hu (GeneralLinearGroup.scalar (Fin 1) ξ)) = 1)
    (ϖ : (u.adicCompletion E)ˣ) (hϖ : Valued.v (ϖ : u.adicCompletion E) = WithZero.exp (-1)) :
    τ.HasSplitHeckePolynomialAt u hu m
      (X - C (η (ofSplitPlace E (Fin 1) u hu (GeneralLinearGroup.scalar (Fin 1) ϖ)) : ℂ)) := by
  obtain ⟨ϖ₀, hϖ₀⟩ := IsDiscreteValuationRing.exists_irreducible (u.adicCompletionIntegers E)
  have hv₀ := u.valued_algebraMap_eq_exp_neg_one_of_irreducible hϖ₀
  have hne : algebraMap (u.adicCompletionIntegers E) (u.adicCompletion E) ϖ₀ ≠ 0 := by
    intro h
    rw [h, map_zero] at hv₀
    exact WithZero.zero_ne_coe hv₀
  let π := Units.mk0 _ hne
  let χ : (u.adicCompletion E)ˣ →* ℂ := (Units.coeHom ℂ).comp
    (η.comp ((ofSplitPlace E (Fin 1) u hu).comp (GeneralLinearGroup.scalar (Fin 1))))
  have hχ : ∀ ξ : (u.adicCompletionIntegers E)ˣ, χ (Units.map (algebraMap _ _ :
      u.adicCompletionIntegers E →+* u.adicCompletion E).toMonoidHom ξ) = 1 := fun ξ ↦ by
    simp only [χ, MonoidHom.comp_apply, Units.coeHom_apply]
    rw [h1 _ (HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.1 ξ.isUnit),
      Units.val_one]
  have hv : ∀ g, τ (ofSplitPlace E (Fin 1) u hu g) m = χ (GeneralLinearGroup.det g) • m := by
    intro g
    rw [hm]
    conv_lhs => rw [GeneralLinearGroup.eq_scalar_det g]
    rfl
  have h := τ.hasSplitHeckePolynomialAt_of_det_character χ hχ hv hϖ₀ (π := π) rfl
  rw [Finset.prod_range_one, pow_zero, mul_one] at h
  convert h using 3
  -- `ϖ / π` is a unit
  have hq : Valued.v ((ϖ * π⁻¹ : (u.adicCompletion E)ˣ) : u.adicCompletion E) = 1 := by
    rw [Units.val_mul, map_mul, Units.val_inv_eq_inv_val, map_inv₀, hϖ, Units.val_mk0, hv₀,
      mul_inv_cancel₀ (WithZero.exp_ne_zero)]
  have := h1 _ hq
  simp only [χ, MonoidHom.comp_apply, Units.coeHom_apply]
  rw [show ϖ = (ϖ * π⁻¹) * π by group, map_mul, map_mul, map_mul, this, one_mul]

section Local

variable {η : finiteAdelicUnitaryGroup E (Fin 1) →* ℂˣ}
  {f : coindV (FramedHermitianSpace.standard E (Fin 1)).finiteRationalEmbedding
    ((FramedHermitianSpace.standard E (Fin 1)).coefficientRep (Φ.columnWeightRep 1 0 e))}
  (hf0 : f ≠ 0) (hη : ∀ g, coindRep Φ e g f = (η g : ℂ) • f)

include hf0 hη in
/-- An element fixing the eigenvector `f` lies in the kernel of its character. -/
theorem eta_eq_one_of_fixed {g : finiteAdelicUnitaryGroup E (Fin 1)}
    (hg : coindRep Φ e g f = f) : η g = 1 := by
  rw [hη g] at hg
  exact Units.ext (smul_left_injective ℂ hf0 (hg.trans (one_smul ℂ f).symm))

include hf0 hη in
/-- If `f` is spherical off `{v}`, its character is trivial on the unit scalars at every split
place `u` with `u, conj u ≠ v`. -/
theorem eta_ofSplitPlace_eq_one {v : HeightOneSpectrum (𝓞 E)}
    {P : HeightOneSpectrum (𝓞 E) → ℂ[X]} (hS : (coindRep Φ e).IsSphericalOff {v} f P)
    {u : HeightOneSpectrum (𝓞 E)} (hu : u.conjPlace ≠ u) (huv : u ≠ v) (hucv : u.conjPlace ≠ v)
    (ξ : (u.adicCompletion E)ˣ) (hξ : Valued.v (ξ : u.adicCompletion E) = 1) :
    η (ofSplitPlace E (Fin 1) u hu (GeneralLinearGroup.scalar (Fin 1) ξ)) = 1 :=
  eta_eq_one_of_fixed hf0 hη ((isSphericalOff_iff.1 hS).2.1 _ (Subgroup.mem_inf.2
    ⟨ofSplitPlace_scalar_mem_integral hu ξ hξ,
      ofSplitPlace_mem_supportedOn_compl_singleton hu huv hucv _⟩))

end Local


section HeckeCharacter

variable {η : finiteAdelicUnitaryGroup E (Fin 1) →* ℂˣ}
  (hT : (η.comp (finiteDivConjFin E)).IsHeckeOfType fun w ↦ 2 * twistedWeight Φ e w)

open scoped Classical in
/-- The Hecke character of `η ∘ finiteDivConjFin` has infinity type `σ ↦ ± e σ`, with `+` on
`Φ`. -/
theorem infinityType_toHeckeCharacter :
    hT.toHeckeCharacter.infinityType = AlgebraicInfinityType.toContinuous (fun σ ↦
      if σ ∈ Φ then e (InfinitePlace.mk σ) else -e (InfinitePlace.mk σ)) := by
  refine hT.infinityType_toHeckeCharacter _ (fun u ↦ IsTotallyComplex.isComplex u)
    (fun u ↦ ?_) (fun u ↦ ?_) <;>
  · by_cases h : u.embedding ∈ Φ
    · have h' : ComplexEmbedding.conjugate u.embedding ∉ Φ :=
        fun hc ↦ (Φ.star_mem_iff u.embedding).1 hc h
      simp only [twistedWeight_of_mem h, h, h', ↓reduceIte, InfinitePlace.mk_conjugate_eq,
        InfinitePlace.mk_embedding]
      ring
    · have h' : ComplexEmbedding.conjugate u.embedding ∈ Φ := (Φ.star_mem_iff u.embedding).2 h
      simp only [twistedWeight_of_notMem h, h, h', ↓reduceIte, InfinitePlace.mk_conjugate_eq,
        InfinitePlace.mk_embedding]
      ring

/-- The local components of the Hecke character of `η ∘ finiteDivConjFin`. -/
theorem finiteComponent_toHeckeCharacter (u : HeightOneSpectrum (𝓞 E))
    (ξ : (u.adicCompletion E)ˣ) :
    hT.toHeckeCharacter.finiteComponent u ξ =
      η (finiteDivConjFin E (unitsOfAdicCompletion E u ξ)) := by
  rw [← HeckeCharacter.finitePart_unitsOfAdicCompletion, hT.finitePart_toHeckeCharacter]
  rfl

/-- The Hecke character of `η ∘ finiteDivConjFin` is unramified at a split place `w` where `η` is
trivial on the unit scalars. -/
theorem conductorExponent_toHeckeCharacter_eq_zero {w : HeightOneSpectrum (𝓞 E)}
    (hw : w.conjPlace ≠ w)
    (h1 : ∀ ξ : (w.adicCompletion E)ˣ, Valued.v (ξ : w.adicCompletion E) = 1 →
      η (ofSplitPlace E (Fin 1) w hw (GeneralLinearGroup.scalar (Fin 1) ξ)) = 1) :
    hT.toHeckeCharacter.conductorExponent w = 0 := by
  refine (hT.toHeckeCharacter.conductorExponent_eq_zero_iff w).2 fun ξ hξ ↦ ?_
  rw [HeightOneSpectrum.mem_unitFiltration_zero_adicCompletion_iff] at hξ
  rw [finiteComponent_toHeckeCharacter, finiteDivConjFin_unitsOfAdicCompletion hw]
  exact h1 ξ hξ

end HeckeCharacter

open TauCeti.GlobalNumberFields.HeckeCharacter Filter Representation in
open scoped Classical in
/-- **Rank-one eigenforms and their Hecke characters.** For a weight `e` and a split place `w`
there is a rank-one algebraic modular form `φ` of weight `(0, e)`, a split Hecke eigenform with
system `P` and spherical at `w`, and an algebraic Hecke character `θ` of type
`σ ↦ ± e σ` (`+` on `Φ`) unramified at `w`, such that the Hecke polynomial of `φ` at `w` and the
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
      θ.infinityType = AlgebraicInfinityType.toContinuous (fun σ ↦
        if σ ∈ Φ then e (InfinitePlace.mk σ) else -e (InfinitePlace.mk σ)) ∧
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
  have hT := RankOne.isHeckeOfType hf hf0 hη
  set θ₁ := hT.toHeckeCharacter
  let φ : ((FramedHermitianSpace.standard E (Fin 1)).algebraicModularForms
      (Φ.columnWeightRep 1 0 e)).toSubmodule := ⟨f, hf⟩
  have hφ : ∀ g, R g φ = (η g : ℂ) • φ := fun g ↦ Subtype.ext (hη g)
  -- at split places away from `v`
  have h1 : ∀ u (hu : u.conjPlace ≠ u), u ≠ v → u.conjPlace ≠ v →
      ∀ ξ : (u.adicCompletion E)ˣ, Valued.v (ξ : u.adicCompletion E) = 1 →
        η (ofSplitPlace E (Fin 1) u hu (Matrix.GeneralLinearGroup.scalar (Fin 1) ξ)) = 1 :=
    fun u hu huv hucv ξ hξ ↦ RankOne.eta_ofSplitPlace_eq_one hf0 hη hS hu huv hucv ξ hξ
  have hpoly : ∀ u (hu : u.conjPlace ≠ u), u ≠ v → u.conjPlace ≠ v →
      ∀ ϖ : (u.adicCompletion E)ˣ, Valued.v (ϖ : u.adicCompletion E) = WithZero.exp (-1) →
        R.HasSplitHeckePolynomialAt u hu φ (X - C (θ₁.finiteComponent u ϖ : ℂ)) :=
    fun u hu huv hucv ϖ hϖ ↦ by
      rw [finiteComponent_toHeckeCharacter, finiteDivConjFin_unitsOfAdicCompletion hu]
      exact RankOne.hasSplitHeckePolynomialAt_of_eigen hφ hu (h1 u hu huv hucv) ϖ hϖ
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
