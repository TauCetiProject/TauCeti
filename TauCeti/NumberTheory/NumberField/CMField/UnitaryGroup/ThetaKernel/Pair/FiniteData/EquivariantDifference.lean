/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.MatchedFunctions.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.EquivariantLift
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.FiniteData.LargeTranslate
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.FiniteData.SmallTranslate
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.SemilocalCharacter.Basic
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.SplitTame
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Cartan.Symmetric
import TauCeti.LinearAlgebra.Matrix.MatchedFunctions.SameSection
import TauCeti.LinearAlgebra.Matrix.MatchedFunctions.Topology
import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.ProjectPlaces
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Determinant.Splitting
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitPlace.SplitSet
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.TameModulus
import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.SemilocalCharacter.TamePart
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.PiIntegers
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.PiIntegers.MaximalSpectrum
import TauCeti.Topology.Algebra.Support.LeftInverse

/-!
# The equivariant difference of the large and small theta integrals

Let `X` be a framed hermitian space of rank `#n`, `S` a nonempty finite set of finite places of the
CM field `E` disjoint from its conjugate, `σ : b ⊕ a ≃ n` a splitting of the frame, and `ν` a split
tame character whose tame part is defined on `S`. The large theta integral `I_large(v, ·)` of a
pair `(X, V)` takes functions `f` of the `a × n` matrices over `E_S = ∏_{w ∈ S} E_w`, and the small
theta integral `I_small(y, ·)` of a pair `(X, U)` with `U` of rank `#b` takes functions `f'` of the
`n × b` matrices. Through `σ` these read as functions `Φ` of the `a × (b ⊕ a)` matrices and `Ψ`
of the `(b ⊕ a) × b` matrices, and `f` and `f'` are *matched* when `Φ` and `Ψ` are matched functions
for the semilocal integer character of `ν` (`TauCeti.Subring.AreMatrixPartners`).

This file shows that, for every `c ∈ ℂ`, the difference `f' ↦ I_large(v, f) - c · I_small(y, f')`
extends to an equivariant lift (`TauCeti.FramedHermitianSpace.IsEquivariantLift`) for the inverse of
the character `(υ |·|^{1/2})^{#b}`, on a translation-stable space of functions containing every
matched `f'`. The large integral is a function of `f'` there: matched `f` are, up to the row
character of `ν`, translates along the same-section pairs of one function determined by `f'`.

## Main results

* `TauCeti.WeilData.exists_isEquivariantLift_eq_thetaSmall`: the small theta integral agrees with an
  equivariant lift on every space carrying one.
* `TauCeti.WeilData.exists_isEquivariantLift_eq_thetaLarge_sub_smul`: the difference of the theta
  integrals on matched functions is an equivariant lift.

## Attribution

Ported from `New.Exchange.exists_isEquivariantLift_eq_thetaLarge_sub_smul` in
`src/New/Determinant/Exchange/EquivariantDifference.lean` of the community Riemann Hypothesis
repository (https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`,
Apache 2.0, Copyright 2026 Anthropic, PBC; it descends from https://github.com/lsernau/grh-lean).
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open Matrix Matrix.GeneralLinearGroup NumberField MeasureTheory
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing ComplexConjugate Kronecker

namespace TauCeti

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

open ReproducingModel

section Reading

variable {R a b n : Type*} [TopologicalSpace R]

/-- The reading `x ↦ ((i, j) ↦ x i (σ⁻¹ j))` of `a × (b ⊕ a)` matrices as functions on `a × n`,
along `σ : b ⊕ a ≃ n`. -/
private def rowReading (σ : b ⊕ a ≃ n) : Matrix a (b ⊕ a) R ≃ₜ (a × n → R) :=
  (Homeomorph.piCurry.symm : Matrix a (b ⊕ a) R ≃ₜ (a × (b ⊕ a) → R)).trans
    (Homeomorph.piCongrLeft (Y := fun _ ↦ R) ((Equiv.refl a).prodCongr σ))

private theorem rowReading_symm_apply (σ : b ⊕ a ≃ n) (x : a × n → R) :
    (rowReading σ).symm x = Matrix.of fun i c ↦ x (i, σ c) :=
  (rfl)

private theorem rowReading_apply (σ : b ⊕ a ≃ n) (x : Matrix a (b ⊕ a) R) :
    rowReading σ x = fun p ↦ x p.1 (σ.symm p.2) := by
  refine (rowReading σ).symm.injective ?_
  rw [Homeomorph.symm_apply_apply, rowReading_symm_apply]
  ext i c
  simp

variable [CommRing R]

/-- Read along `σ`, the action of `(g, 1)` through `kroneckerHom` is left multiplication by `g`. -/
private theorem rowReading_symm_kroneckerHom_smul_left [Fintype a] [DecidableEq a] [Fintype n]
    [DecidableEq n] (σ : b ⊕ a ≃ n) (g : GL a R) (x : a × n → R) :
    (rowReading σ).symm (kroneckerHom (g, (1 : GL n R)) • x) =
      (g : Matrix a a R) * (rowReading σ).symm x := by
  have h := congrArg (fun Z : Matrix a n R ↦ Z.submatrix id σ)
    (of_curry_kroneckerHom_smul g (1 : GL n R) x)
  simp only [Units.val_one, transpose_one, Matrix.mul_one] at h
  rw [rowReading_symm_apply, rowReading_symm_apply]
  ext i c
  simpa [Matrix.mul_apply] using congrFun (congrFun h i) c

/-- Read along `σ`, the action of `(1, h)` through `kroneckerHom` is right multiplication by the
transpose of `h`, reindexed by `σ`. -/
private theorem rowReading_symm_kroneckerHom_smul_right [Fintype a] [DecidableEq a] [Fintype b]
    [Fintype n] [DecidableEq n] (σ : b ⊕ a ≃ n) (h : GL n R) (x : a × n → R) :
    (rowReading σ).symm (kroneckerHom ((1 : GL a R), h) • x) =
      (rowReading σ).symm x * ((h : Matrix n n R)ᵀ.submatrix σ σ) := by
  have h' := of_curry_kroneckerHom_smul (1 : GL a R) h x
  simp only [Units.val_one, Matrix.one_mul] at h'
  rw [rowReading_symm_apply, rowReading_symm_apply]
  ext i c
  have := congrFun (congrFun h' i) (σ c)
  simp only [of_apply, Function.curry_apply] at this
  rw [of_apply, this, Matrix.mul_apply, Matrix.mul_apply]
  exact (Fintype.sum_equiv σ _ _ fun _ ↦ by simp).symm

/-- If the transpose of the reading of `x` has a left inverse, then so has `xᵀ`. -/
private theorem exists_mul_transpose_eq_one_of_rowReading [Fintype a] [DecidableEq a] [Fintype b]
    [Fintype n] (σ : b ⊕ a ≃ n) {x : a × n → R}
    (hx : ((rowReading σ).symm x)ᵀ ∈ unimodularFrames R (b ⊕ a) a) :
    ∃ L : Matrix a n R, L * (Matrix.of (Function.curry x))ᵀ = 1 := by
  obtain ⟨B, hB⟩ := mem_unimodularFrames_iff.mp hx
  refine ⟨B.submatrix id σ.symm, hB ▸ ?_⟩
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  exact Fintype.sum_equiv σ.symm _ _ fun _ ↦ by simp [rowReading_symm_apply]

omit [TopologicalSpace R] in
/-- A column datum whose reading along `σ` vanishes off the matrices with a left inverse vanishes
off the matrices with a left inverse. -/
private theorem mem_unimodularFrames_of_colReading [Fintype a] [Fintype b] [DecidableEq b]
    [Fintype n] (σ : b ⊕ a ≃ n) {Ψ : (n × b → R) → ℂ}
    (hΨ : ∀ Y : Matrix (b ⊕ a) b R, Ψ (fun p ↦ Y (σ.symm p.1) p.2) ≠ 0 →
      Y ∈ unimodularFrames R (b ⊕ a) b) {y : n × b → R} (hy : Ψ y ≠ 0) :
    Matrix.of (Function.curry y) ∈ unimodularFrames R n b := by
  obtain ⟨B, hB⟩ := mem_unimodularFrames_iff.mp
    (hΨ (Matrix.of fun c l ↦ y (σ c, l)) (by simpa using hy))
  refine mem_unimodularFrames_iff.mpr ⟨B.submatrix id σ.symm, hB ▸ ?_⟩
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  exact (Fintype.sum_equiv σ _ _ fun _ ↦ by simp).symm

omit [TopologicalSpace R] in
/-- Read along `σ : b ⊕ a ≃ n`, the action of `(k, 1)⁻¹` through `kroneckerHom` on `n × b` vectors
is left multiplication of `(b ⊕ a) × b` matrices by the inverse of `k` reindexed by `σ`. -/
private theorem kroneckerHom_inv_smul_colReading [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] [Fintype n] [DecidableEq n] (σ : b ⊕ a ≃ n) (k : GL n R)
    (Y : Matrix (b ⊕ a) b R) :
    (kroneckerHom (k, (1 : GL b R)))⁻¹ • (fun p : n × b ↦ Y (σ.symm p.1) p.2) =
      fun p ↦ ((GeneralLinearGroup.reindex R σ.symm k)⁻¹.val * Y) (σ.symm p.1) p.2 := by
  rw [← map_inv, Prod.inv_mk, inv_one, ← map_inv]
  funext p
  simp [Units.smul_def, Matrix.smul_eq_mulVec, mulVec, dotProduct, Fintype.sum_prod_type,
    kroneckerMap_apply, Matrix.mul_apply, GeneralLinearGroup.reindex, ← σ.sum_comp,
    Matrix.one_apply]

omit [CommRing R] in
/-- A locally constant function with compact support on `a × (b ⊕ a)` matrices is read along `σ`
from one on `a × n`. -/
private theorem exists_eq_comp_rowReading (σ : b ⊕ a ≃ n) {Φ : Matrix a (b ⊕ a) R → ℂ}
    (hl : IsLocallyConstant Φ) (hc : HasCompactSupport Φ) :
    ∃ f : LocallyConstant.compactlySupported ℂ (a × n → R) ℂ, Φ = fun x ↦ f.val (rowReading σ x) :=
  ⟨LocallyConstant.compactlySupported.congrLeftₗ ℂ ℂ (rowReading σ)
      ⟨⟨Φ, hl⟩, LocallyConstant.mem_compactlySupported.2 hc⟩,
    funext fun x ↦ by
      rw [LocallyConstant.compactlySupported.congrLeftₗ_apply, Homeomorph.symm_apply_apply]
      rfl⟩

/-- Read along `σ`, the action of `(1, k⁻ᵀ)⁻¹` through `kroneckerHom` is right multiplication by
`k` reindexed by `σ`. -/
private theorem kroneckerHom_inv_smul_rowReading [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] [Fintype n] [DecidableEq n] (σ : b ⊕ a ≃ n) (k : GL n R)
    (x : Matrix a (b ⊕ a) R) :
    (kroneckerHom ((1 : GL a R), inverseTranspose k))⁻¹ • rowReading σ x =
      rowReading σ (x * (GeneralLinearGroup.reindex R σ.symm k).val) := by
  refine (rowReading σ).symm.injective ?_
  rw [Homeomorph.symm_apply_apply, ← map_inv, Prod.inv_mk, inv_one,
    rowReading_symm_kroneckerHom_smul_right, Homeomorph.symm_apply_apply, ← map_inv,
    coe_inverseTranspose, inv_inv, transpose_transpose]
  rfl

/-- Read along `σ`, the translate of a row datum `f` by `(g⁻¹, 1)` is `x ↦ f(g x)`. -/
private theorem compactlySupportedRep_comp_rowReading_left [IsTopologicalRing R] [Fintype a]
    [DecidableEq a] [Fintype n] [DecidableEq n] (σ : b ⊕ a ≃ n) (g : GL a R)
    (f : LocallyConstant.compactlySupported ℂ (a × n → R) ℂ) :
    (fun x : Matrix a (b ⊕ a) R ↦ f.val (rowReading σ (g.val * x))) =
      fun x ↦ (compactlySupportedRep ℂ (GL (a × n) R) _ ℂ
        (kroneckerHom (g⁻¹, 1)) f).val (rowReading σ x) := by
  funext x
  rw [compactlySupportedRep_apply_coe, ← map_inv, Prod.inv_mk, inv_inv, inv_one]
  congr 1
  refine (rowReading σ).symm.injective ?_
  rw [rowReading_symm_kroneckerHom_smul_left, Homeomorph.symm_apply_apply,
    Homeomorph.symm_apply_apply]

/-- Read along `σ`, the translate of a row datum `f` by `(1, k⁻ᵀ)` is `x ↦ f(x k)`, with `k`
reindexed by `σ`. -/
private theorem compactlySupportedRep_comp_rowReading [IsTopologicalRing R] [Fintype a]
    [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype n] [DecidableEq n] (σ : b ⊕ a ≃ n)
    (k : GL n R) (f : LocallyConstant.compactlySupported ℂ (a × n → R) ℂ) :
    (fun x ↦ f.val (rowReading σ (x * (GeneralLinearGroup.reindex R σ.symm k).val))) =
      fun x ↦ (compactlySupportedRep ℂ (GL (a × n) R) _ ℂ
        (kroneckerHom (1, inverseTranspose k)) f).val (rowReading σ x) := by
  funext x
  rw [compactlySupportedRep_apply_coe, kroneckerHom_inv_smul_rowReading]

/-- The reading `Ψ ↦ (Y ↦ Ψ((i, j) ↦ Y (σ⁻¹ i) j))` of functions on `n × b` as functions of
`(b ⊕ a) × b` matrices, along `σ : b ⊕ a ≃ n`. -/
private def colReading (σ : b ⊕ a ≃ n) :
    LocallyConstant.compactlySupported ℂ (n × b → R) ℂ →ₗ[ℂ] (Matrix (b ⊕ a) b R → ℂ) where
  toFun Ψ Y := Ψ.val fun p ↦ Y (σ.symm p.1) p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [CommRing R] in
private theorem colReading_apply (σ : b ⊕ a ≃ n)
    (Ψ : LocallyConstant.compactlySupported ℂ (n × b → R) ℂ) (Y : Matrix (b ⊕ a) b R) :
    colReading σ Ψ Y = Ψ.val fun p ↦ Y (σ.symm p.1) p.2 :=
  (rfl)

/-- Translating a column datum by `(k, 1)` translates its reading by `k` reindexed by `σ`, so that
same-section pairs read along `σ` are stable under these translations. -/
private theorem translate_mem_sameSectionPairs [IsTopologicalRing R] [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype n] [DecidableEq n] {H : Subgroup (GL a R)}
    {K : Subgroup (GL b R)} {χ : MulChar R ℂ} {r : GL a R ⧸ H → GL a R}
    {r' : GL b R ⧸ K → GL b R} (σ : b ⊕ a ≃ n) {Φ : Matrix a (b ⊕ a) R → ℂ}
    {Ψ : LocallyConstant.compactlySupported ℂ (n × b → R) ℂ}
    (h : (Φ, colReading σ Ψ) ∈ sameSectionPairs χ r r') (k : GL n R) :
    (χ (GeneralLinearGroup.reindex R σ.symm k).val.det •
        fun x ↦ Φ (x * (GeneralLinearGroup.reindex R σ.symm k).val),
      colReading σ (compactlySupportedRep ℂ (GL (n × b) R) _ ℂ (kroneckerHom (k, 1)) Ψ)) ∈
      sameSectionPairs χ r r' := by
  have hcol : colReading σ (compactlySupportedRep ℂ (GL (n × b) R) _ ℂ (kroneckerHom (k, 1)) Ψ) =
      fun Y ↦ colReading σ Ψ ((GeneralLinearGroup.reindex R σ.symm k)⁻¹.val * Y) := by
    funext Y
    rw [colReading_apply, compactlySupportedRep_apply_coe, kroneckerHom_inv_smul_colReading]
    rfl
  rw [hcol]
  exact sameSectionPairs.translate_mem h _

end Reading

namespace WeilData

variable {Φ : CMType E} (W : WeilData Φ) (S : Finset (HeightOneSpectrum (𝓞 E)))

/-- The correction `t ↦ υ(t_S)^{2k} · conj χ_𝔸(t_S)^m` on the units `t` of `E_S`, where `t_S` is
the finite idele with components `t` at `S` and `1` elsewhere. -/
private def correction (k m : ℕ) :
    (∀ w : (S : Set (HeightOneSpectrum (𝓞 E))), w.val.adicCompletion E)ˣ →* ℂˣ :=
  (W.υ.finitePart.toMonoidHom.comp (extendByOneUnits S.finite_toSet)) ^ (2 * k) *
    ((Units.map (starRingEnd ℂ).toMonoidHom).comp
      (W.adelicChar.finitePart.toMonoidHom.comp (extendByOneUnits S.finite_toSet))) ^ m

/-- The character `χ_S(t) · (υ(t_S)^{2k} · conj χ_𝔸(t_S)^m)⁻¹` of `E_S`, for the semilocal
character `χ_S` of `ν`. -/
private def rowCharacter (ν : normOneIdeles (maximalRealSubfield E) E →ₜ* Circle) (k m : ℕ) :
    MulChar (∀ w : (S : Set (HeightOneSpectrum (𝓞 E))), w.val.adicCompletion E) ℂ :=
  MulChar.ofUnitHom ((semilocalCharacter S.finite_toSet ν).toUnitHom * (W.correction S k m)⁻¹)

variable {S}

private theorem rowCharacter_apply_units (ν : normOneIdeles (maximalRealSubfield E) E →ₜ* Circle)
    (k m : ℕ) (t : (∀ w : (S : Set (HeightOneSpectrum (𝓞 E))), w.val.adicCompletion E)ˣ) :
    W.rowCharacter S ν k m t =
      semilocalCharacter S.finite_toSet ν t * ((W.correction S k m t)⁻¹ : ℂˣ) := by
  rw [rowCharacter, MulChar.ofUnitHom_coe, _root_.mul_apply, Units.val_mul,
    MulChar.coe_toUnitHom, inv_apply]

/-- On `∏_{v ∈ S} 𝒪_v` the row character is the integral character of `ν`: the correction is
trivial on units of `Ô`. -/
private theorem domRestrict_rowCharacter
    (ν : normOneIdeles (maximalRealSubfield E) E →ₜ* Circle) (k m : ℕ) :
    (W.rowCharacter S ν k m).domRestrict (piIntegers E (S : Set (HeightOneSpectrum (𝓞 E)))) =
      semilocalIntegerCharacter S.finite_toSet ν := by
  refine MulChar.ext fun u ↦ ?_
  have hu := extendByOneUnits_map_mem_integralUnits (R := 𝓞 E) S.finite_toSet u
  have hc : W.correction S k m
      (Units.map (piIntegers E (S : Set (HeightOneSpectrum (𝓞 E)))).subtype.toMonoidHom u) = 1 := by
    have hυ : W.υ.finitePart (extendByOneUnits S.finite_toSet
        (Units.map (piIntegers E (S : Set (HeightOneSpectrum (𝓞 E)))).subtype.toMonoidHom u)) =
          1 := by
      rw [finitePart_apply, W.isSplitting.apply_ofFiniteIdele hu]
    simp only [correction, _root_.mul_apply, _root_.pow_apply, MonoidHom.comp_apply,
      ContinuousMonoidHom.coe_toMonoidHom, MonoidHom.coe_ofClass, hυ,
      W.finitePart_adelicChar_eq_one_of_mem_integralUnits hu, map_one, one_pow, mul_one]
  rw [semilocalIntegerCharacter_def, MulChar.domRestrict_apply, MulChar.domRestrict_apply]
  have := W.rowCharacter_apply_units ν k m
    (Units.map (piIntegers E (S : Set (HeightOneSpectrum (𝓞 E)))).subtype.toMonoidHom u)
  rw [hc, inv_one, Units.val_one, mul_one] at this
  simpa using this

omit [IsCMField E] in
/-- The determinant of `g_S` for `g ∈ GL_n(𝔸_f)`, as a finite idele, is the idele with components
`det g` at `S` and `1` elsewhere. -/
private theorem det_cutGL_indicatorOne {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : GL ι 𝔸ᶠ[E]) :
    GeneralLinearGroup.det
        ((isIdempotentElem_indicatorOne (S : Set (HeightOneSpectrum (𝓞 E)))).cutGL g) =
      extendByOneUnits S.finite_toSet
      (GeneralLinearGroup.det (GeneralLinearGroup.map (restrictAt E (S : Set _)) g)) := by
  rw [cutGL_indicatorOne_eq_extendByOneGL S.finite_toSet, det_extendByOneGL]

/-- **The character of the pair on determinants.** For `g ∈ G_f` integral outside `S ∪ conj S`,
the character `ν⁻¹ υ₁^k` at `det g`, times `conj χ_𝔸(det g_S)^m`, is the inverse of the row
character at `det g_S`. -/
private theorem apply_det_mul_conj_eq_inv_rowCharacter {e : InfinitePlace E → ℤ}
    {ψ : (v : S) → (IsLocalRing.ResidueField (v.val.adicCompletionIntegers E))ˣ →* Circle}
    {ν : normOneIdeles (maximalRealSubfield E) E →ₜ* Circle} (h : Φ.HasWeightTamePart e ψ ν)
    (hν : ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → ν x = 1)
    (hS : ∀ v ∈ S, v.conjPlace ∉ S) {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → ℤˣ)
    (k m : ℕ) {g : finiteAdelicUnitaryGroup E ι}
    (hg : g ∈ finiteAdelicUnitaryGroup.integralOn E ι
      ((S : Set (HeightOneSpectrum (𝓞 E))) ∪ conjPlace ⁻¹' S)ᶜ) :
    ((((circleNormOneAutomorphicCharacter ν hν)⁻¹ * normOneAutomorphicRestriction W.υ ^ k).val
        (adelicUnitaryGroup.det E s (adelicUnitaryGroup.ofFinite E s g)) : ℂ) *
      conj (W.adelicChar.finitePart (GeneralLinearGroup.det
        ((isIdempotentElem_indicatorOne (S : Set (HeightOneSpectrum (𝓞 E)))).cutGL
          (g : GL ι 𝔸ᶠ[E])) ^ m) : ℂ)) =
      (W.rowCharacter S ν k m (GeneralLinearGroup.det
        (GeneralLinearGroup.map (restrictAt E (S : Set _)) (g : GL ι 𝔸ᶠ[E]))))⁻¹ := by
  have hdet : adelicUnitaryGroup.det E s (adelicUnitaryGroup.ofFinite E s g) =
      finiteAdelicUnitaryGroup.detNormOne E ι g :=
    Subtype.ext (adelicUnitaryGroup.coe_det_ofFinite g)
  have hν' : (ν (finiteAdelicUnitaryGroup.detNormOne E ι g) : ℂ) =
      semilocalCharacter S.finite_toSet ν (GeneralLinearGroup.det
        (GeneralLinearGroup.map (restrictAt E (S : Set _)) (g : GL ι 𝔸ᶠ[E]))) := by
    rw [h.apply_detNormOne_eq_semilocalCharacter_of_mem_integralOn hS hg,
      GeneralLinearGroup.val_det_apply, GeneralLinearGroup.val_map_apply]
  have hυ : (normOneAutomorphicRestriction W.υ).val (finiteAdelicUnitaryGroup.detNormOne E ι g) =
      W.υ.finitePart (extendByOneUnits S.finite_toSet (GeneralLinearGroup.det
        (GeneralLinearGroup.map (restrictAt E (S : Set _)) (g : GL ι 𝔸ᶠ[E])))) ^ 2 := by
    rw [normOneAutomorphicRestriction_apply, finiteAdelicUnitaryGroup.coe_detNormOne,
      ← finitePart_apply, W.isSplitting.finitePart_det_eq_sq
        (indicatorOne_mul_star_eq_zero_iff.2 hS) hg, det_cutGL_indicatorOne]
  rw [W.rowCharacter_apply_units, det_cutGL_indicatorOne]
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_pow, _root_.mul_apply, inv_apply,
    _root_.pow_apply, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
    circleNormOneAutomorphicCharacter_apply, hdet, Circle.toUnits_apply, Units.val_mk0, hν', hυ,
    correction, MonoidHom.comp_apply, ContinuousMonoidHom.coe_toMonoidHom, MonoidHom.coe_ofClass,
    Units.coe_map, RingHom.coe_toMonoidHom, map_pow]
  rw [mul_inv, inv_inv, ← pow_mul, mul_comm 2 k]
  exact mul_assoc _ _ _

/-- `conj χ_𝔸(t) · (υ |·|^{1/2})(t) = 1` on finite ideles. -/
private theorem conj_finitePart_adelicChar_mul_finitePart (t : 𝔸ᶠ[E]ˣ) :
    conj (W.adelicChar.finitePart t : ℂ) * ((W.υ * normPow E 2⁻¹).finitePart t : ℂ) = 1 := by
  have hnorm : (normPow E 2⁻¹).finitePart (star t) = (normPow E 2⁻¹).finitePart t :=
    Units.ext (by rw [finitePart_normPow_apply, finitePart_normPow_apply, Units.coe_star,
      IsCMField.genIndex_star])
  rw [← W.finitePart_adelicChar_star, ← Units.val_mul, Units.val_eq_one]
  simp only [adelicChar_def, map_mul, normPow_neg, map_inv, _root_.mul_apply, inv_apply,
    W.isSplitting.finitePart_star_eq_inv, hnorm]
  rw [mul_mul_mul_comm, inv_mul_cancel, inv_mul_cancel, mul_one]

variable {e : InfinitePlace E → ℤ}
  {ψ : (v : S) → (IsLocalRing.ResidueField (v.val.adicCompletionIntegers E))ˣ →* Circle}
  {ν : normOneIdeles (maximalRealSubfield E) E →ₜ* Circle}
  {n a b : Type*} [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a] [Fintype b]
  {s : n → ℤˣ} {t : a → ℤˣ}

/-- **The scalar of the translation on the side of `V`.** For `g ∈ GL_a(E_S)`, the scalar by which
`ι_S(g⁻¹) ∈ U(V)(𝔸_f)` acts on the large theta integral is the row character at `det g`. -/
private theorem pairCharacter_ofSplitSet_inv (h : Φ.HasWeightTamePart e ψ ν)
    (hν : ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → ν x = 1)
    (hS : ∀ v ∈ S, v.conjPlace ∉ S)
    (g : GL a (∀ w : (S : Set (HeightOneSpectrum (𝓞 E))), w.val.adicCompletion E)) :
    (pairCharacter s t ((circleNormOneAutomorphicCharacter ν hν)⁻¹ *
          normOneAutomorphicRestriction W.υ ^ (Fintype.card n / 2))
        ((circleNormOneAutomorphicCharacter ν hν)⁻¹ *
          normOneAutomorphicRestriction W.υ ^ (Fintype.card n / 2))
        (1, adelicUnitaryGroup.ofFinite E t
          (finiteAdelicUnitaryGroup.ofSplitSet E a S.finite_toSet hS g⁻¹)) : ℂ) *
      conj (W.adelicChar.finitePart (GeneralLinearGroup.det
        ((isIdempotentElem_indicatorOne (S : Set (HeightOneSpectrum (𝓞 E)))).cutGL
          (finiteAdelicUnitaryGroup.ofSplitSet E a S.finite_toSet hS g⁻¹ : GL a 𝔸ᶠ[E])) ^
          Fintype.card n) : ℂ) =
      W.rowCharacter S ν (Fintype.card n / 2) (Fintype.card n) (GeneralLinearGroup.det g) := by
  rw [pairCharacter_apply, map_one, map_one, inv_one, mul_one,
    W.apply_det_mul_conj_eq_inv_rowCharacter h hν hS t _ _
      (finiteAdelicUnitaryGroup.ofSplitSet_mem_integralOn_compl _ hS _),
    finiteAdelicUnitaryGroup.map_restrictAt_ofSplitSet, rowCharacter, MulChar.ofUnitHom_coe,
    MulChar.ofUnitHom_coe, map_inv, map_inv, Units.val_inv_eq_inv_val, inv_inv]

/-- **The scalar of the translation on the side of `X`.** For `g ∈ U(X)(𝔸_f)` integral outside
`S ∪ conj S`, with `n ≃ b ⊕ a`, the scalar of `I_large(v, f)(x g) = c · I_large(v, f(· g_S))(x)`
times `(υ |·|^{1/2})(det g_S)^{#b}` is the row character at `det g_S`. -/
private theorem pairCharacter_mul_finitePart (h : Φ.HasWeightTamePart e ψ ν)
    (hν : ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → ν x = 1)
    (hS : ∀ v ∈ S, v.conjPlace ∉ S) (σ : b ⊕ a ≃ n) {g : finiteAdelicUnitaryGroup E n}
    (hg : g ∈ finiteAdelicUnitaryGroup.integralOn E n
      ((S : Set (HeightOneSpectrum (𝓞 E))) ∪ conjPlace ⁻¹' S)ᶜ) :
    (pairCharacter s t ((circleNormOneAutomorphicCharacter ν hν)⁻¹ *
          normOneAutomorphicRestriction W.υ ^ (Fintype.card n / 2))
        ((circleNormOneAutomorphicCharacter ν hν)⁻¹ *
          normOneAutomorphicRestriction W.υ ^ (Fintype.card n / 2))
        (adelicUnitaryGroup.ofFinite E s g, 1) : ℂ) *
      conj (W.adelicChar.finitePart (GeneralLinearGroup.det
        ((isIdempotentElem_indicatorOne (S : Set (HeightOneSpectrum (𝓞 E)))).cutGL
          (g : GL n 𝔸ᶠ[E])) ^ Fintype.card a)⁻¹ : ℂ) *
      (((W.υ * normPow E 2⁻¹) ^ Fintype.card b).finitePart (GeneralLinearGroup.det
        ((isIdempotentElem_indicatorOne (S : Set (HeightOneSpectrum (𝓞 E)))).cutGL
          (g : GL n 𝔸ᶠ[E]))) : ℂ) =
      W.rowCharacter S ν (Fintype.card n / 2) (Fintype.card n)
        (GeneralLinearGroup.det
          (GeneralLinearGroup.map (restrictAt E (S : Set _)) (g : GL n 𝔸ᶠ[E]))) := by
  set d := GeneralLinearGroup.det
    ((isIdempotentElem_indicatorOne (S : Set (HeightOneSpectrum (𝓞 E)))).cutGL (g : GL n 𝔸ᶠ[E]))
  have hK := W.apply_det_mul_conj_eq_inv_rowCharacter h hν hS s (Fintype.card n / 2)
    (Fintype.card n) hg
  have hJ := W.conj_finitePart_adelicChar_mul_finitePart d
  have hcard : Fintype.card n = Fintype.card b + Fintype.card a := by
    rw [← Fintype.card_congr σ, Fintype.card_sum]
  have hc : conj (W.adelicChar.finitePart d : ℂ) ≠ 0 := by
    rw [map_ne_zero]
    exact Units.ne_zero _
  have hR : W.rowCharacter S ν (Fintype.card n / 2) (Fintype.card n) (GeneralLinearGroup.det
      (GeneralLinearGroup.map (restrictAt E (S : Set _)) (g : GL n 𝔸ᶠ[E]))) ≠ 0 := by
    rw [rowCharacter, MulChar.ofUnitHom_coe]
    exact Units.ne_zero _
  rw [pairCharacter_apply, map_one, map_one, one_mul, Units.val_inv_eq_inv_val]
  simp only [map_inv, map_pow, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, map_inv₀,
    _root_.pow_apply] at hK ⊢
  generalize ((((circleNormOneAutomorphicCharacter ν hν)⁻¹ *
    normOneAutomorphicRestriction W.υ ^ (Fintype.card n / 2)).val
      (adelicUnitaryGroup.det E s (adelicUnitaryGroup.ofFinite E s g)) : ℂˣ) : ℂ) = A at hK ⊢
  generalize conj (W.adelicChar.finitePart d : ℂ) = c at hK hJ hc ⊢
  generalize ((W.υ * normPow E 2⁻¹).finitePart d : ℂ) = u at hJ ⊢
  generalize W.rowCharacter S ν (Fintype.card n / 2) (Fintype.card n) (GeneralLinearGroup.det
    (GeneralLinearGroup.map (restrictAt E (S : Set _)) (g : GL n 𝔸ᶠ[E]))) = R at hK hR ⊢
  have h1 : A * (c ^ Fintype.card n * R) = 1 := by rw [← mul_assoc, hK, inv_mul_cancel₀ hR]
  have hJb : c ^ Fintype.card b * u ^ Fintype.card b = 1 := by rw [← mul_pow, hJ, one_pow]
  rw [eq_inv_of_mul_eq_one_left h1, inv_inv, hcard, pow_add,
    show c ^ Fintype.card b * c ^ Fintype.card a * R * (c ^ Fintype.card a)⁻¹ * u ^ Fintype.card b =
      R * (c ^ Fintype.card b * u ^ Fintype.card b) * (c ^ Fintype.card a * (c ^ Fintype.card a)⁻¹)
      by ring, hJb, mul_inv_cancel₀ (pow_ne_zero _ hc), mul_one, mul_one]

section Translate

variable [DecidableEq (InfinitePlace E)] {X : FramedHermitianSpace E s}
  {V : FramedHermitianSpace E t} {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  [MeasurableSpace (adelicUnitaryGroup E t)] [OpensMeasurableSpace (adelicUnitaryGroup E t)]
  [MeasurableMul₂ (adelicUnitaryGroup E t)] {μ : Measure (adelicUnitaryGroup E t)}
  [Countable V.rationalPoints] [SFinite μ] [μ.IsMulRightInvariant]
  [SMulInvariantMeasure V.rationalPoints (adelicUnitaryGroup E t) μ]
  [HasOrbitCutoff (Measure.count : Measure V.rationalPoints) (adelicUnitaryGroup E t)]
  {θ : W.spaceOfData (pairSigns t s) →L[ℂ] ℂ} (hθ : IsLatticeInvariant (X.hom V).rationalVectors θ)
  (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t s)))

/-- **Translating the datum on the side of `V` by `GL_a(E_S)`.** For `g ∈ GL_a(E_S)`,
`I_large(v, f) = χ(det g) · I_large(v, f(g ·))`, with `χ` the row character. -/
private theorem thetaLarge_eq_rowCharacter_smul (h : Φ.HasWeightTamePart e ψ ν)
    (hν : ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → ν x = 1)
    (hS : ∀ v ∈ S, v.conjPlace ∉ S)
    (f : LocallyConstant.compactlySupported ℂ
      (a × n → ∀ w : (S : Set (HeightOneSpectrum (𝓞 E))), w.val.adicCompletion E) ℂ)
    (g : GL a (∀ w : (S : Set (HeightOneSpectrum (𝓞 E))), w.val.adicCompletion E)) :
    W.thetaLarge h₄ h₇ (circleNormOneAutomorphicCharacter ν hν) S.finite_toSet
        (indicatorOne_mul_star_eq_zero_iff.2 hS) hθ μ v f =
      W.rowCharacter S ν (Fintype.card n / 2) (Fintype.card n) (GeneralLinearGroup.det g) •
        W.thetaLarge h₄ h₇ (circleNormOneAutomorphicCharacter ν hν) S.finite_toSet
          (indicatorOne_mul_star_eq_zero_iff.2 hS) hθ μ v
          (compactlySupportedRep ℂ
            (GL (a × n) (∀ w : (S : Set (HeightOneSpectrum (𝓞 E))), w.val.adicCompletion E)) _ ℂ
            (kroneckerHom (g⁻¹, 1)) f) := by
  have := W.thetaLarge_eq_smul_compactlySupportedRep h₄ h₇ (circleNormOneAutomorphicCharacter ν hν)
    S.finite_toSet (indicatorOne_mul_star_eq_zero_iff.2 hS) (μ := μ) hθ v f
    (finiteAdelicUnitaryGroup.ofSplitSet_mem_integralOn_compl S.finite_toSet hS g⁻¹)
  rwa [finiteAdelicUnitaryGroup.map_restrictAt_ofSplitSet,
    W.pairCharacter_ofSplitSet_inv h hν hS g] at this

/-- **Translating the large theta integral on the side of `X`.** For `g ∈ U(X)(𝔸_f)` integral
outside `S ∪ conj S` and `n ≃ b ⊕ a`, `χ(det g_S) · I_large(v, f(· g_S))(x) =
(υ |·|^{1/2})(det g_S)^{#b} · I_large(v, f)(x g)`, with `χ` the row character. -/
private theorem rowCharacter_mul_thetaLarge (h : Φ.HasWeightTamePart e ψ ν)
    (hν : ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → ν x = 1)
    (hS : ∀ v ∈ S, v.conjPlace ∉ S) (σ : b ⊕ a ≃ n)
    (f : LocallyConstant.compactlySupported ℂ
      (a × n → ∀ w : (S : Set (HeightOneSpectrum (𝓞 E))), w.val.adicCompletion E) ℂ)
    {g : finiteAdelicUnitaryGroup E n}
    (hg : g ∈ finiteAdelicUnitaryGroup.integralOn E n
      ((S : Set (HeightOneSpectrum (𝓞 E))) ∪ conjPlace ⁻¹' S)ᶜ)
    (x : adelicUnitaryGroup E s) :
    W.rowCharacter S ν (Fintype.card n / 2) (Fintype.card n) (GeneralLinearGroup.det
        (GeneralLinearGroup.map (restrictAt E (S : Set _)) (g : GL n 𝔸ᶠ[E]))) *
      W.thetaLarge h₄ h₇ (circleNormOneAutomorphicCharacter ν hν) S.finite_toSet
        (indicatorOne_mul_star_eq_zero_iff.2 hS) hθ μ v
        (compactlySupportedRep ℂ
          (GL (a × n) (∀ w : (S : Set (HeightOneSpectrum (𝓞 E))), w.val.adicCompletion E)) _ ℂ
          (kroneckerHom (1, inverseTranspose
            (GeneralLinearGroup.map (restrictAt E (S : Set _)) (g : GL n 𝔸ᶠ[E])))) f) x =
      (((W.υ * normPow E 2⁻¹) ^ Fintype.card b).finitePart (GeneralLinearGroup.det
        ((isIdempotentElem_indicatorOne (S : Set (HeightOneSpectrum (𝓞 E)))).cutGL
          (g : GL n 𝔸ᶠ[E]))) : ℂ) *
        W.thetaLarge h₄ h₇ (circleNormOneAutomorphicCharacter ν hν) S.finite_toSet
          (indicatorOne_mul_star_eq_zero_iff.2 hS) hθ μ v f
          (x * adelicUnitaryGroup.ofFinite E s g) := by
  rw [W.thetaLarge_mul_ofFinite h₄ h₇ _ _ _ (μ := μ) hθ v f hg x,
    ← W.pairCharacter_mul_finitePart h hν hS σ hg]
  ring

/-- **The large theta integral as a linear map of row data.** For `S` nonempty, `v` of finite
moments and a finite measure on `[U(V)]`, some linear map `Λ` of functions on `a × (b ⊕ a)` matrices
over `E_S` takes `x ↦ f(x)`, read along `σ`, to `I_large(v, f)` when it vanishes unless `xᵀ` has a
left inverse, and satisfies `χ(det g) · Λ(x ↦ Φ(g x)) = Λ(Φ)` for `g ∈ GL_a(E_S)`, the row
character `χ` and every such locally constant `Φ` with compact support. -/
private theorem exists_linearMap_rowCharacter_smul (h : Φ.HasWeightTamePart e ψ ν)
    (hν : ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → ν x = 1)
    (hS : ∀ v ∈ S, v.conjPlace ∉ S) (hne : S.Nonempty) (σ : b ⊕ a ≃ n)
    [IsFiniteMeasure (V.rationalPoints.cutoffMeasure μ)] (hv : Fock.HasFiniteMoments v) :
    ∃ Λ : (Matrix a (b ⊕ a) (∀ w : (S : Set (HeightOneSpectrum (𝓞 E))), w.val.adicCompletion E) →
        ℂ) →ₗ[ℂ] adelicUnitaryGroup E s → ℂ,
      (∀ (g : GL a (∀ w : (S : Set (HeightOneSpectrum (𝓞 E))), w.val.adicCompletion E))
        (Φ : Matrix a (b ⊕ a) (∀ w : (S : Set (HeightOneSpectrum (𝓞 E))), w.val.adicCompletion E) →
          ℂ), IsLocallyConstant Φ → HasCompactSupport Φ →
        (∀ x, Φ x ≠ 0 → xᵀ ∈ unimodularFrames _ (b ⊕ a) a) →
        W.rowCharacter S ν (Fintype.card n / 2) (Fintype.card n) g.val.det •
          Λ (fun x : Matrix a (b ⊕ a)
            (∀ w : (S : Set (HeightOneSpectrum (𝓞 E))), w.val.adicCompletion E) ↦
              Φ (HMul.hMul g.val x)) =
          Λ Φ) ∧
      ∀ f : LocallyConstant.compactlySupported ℂ
          (a × n → ∀ w : (S : Set (HeightOneSpectrum (𝓞 E))), w.val.adicCompletion E) ℂ,
        (∀ x, f.val (rowReading σ x) ≠ 0 → xᵀ ∈ unimodularFrames _ (b ⊕ a) a) →
        Λ (fun x ↦ f.val (rowReading σ x)) =
          W.thetaLarge h₄ h₇ (circleNormOneAutomorphicCharacter ν hν) S.finite_toSet
            (indicatorOne_mul_star_eq_zero_iff.2 hS) hθ μ v f := by
  obtain ⟨ΛL, hΛL⟩ := W.exists_linearMap_eq_thetaLarge h₄ h₇
    (circleNormOneAutomorphicCharacter ν hν) S.finite_toSet (indicatorOne_mul_star_eq_zero_iff.2 hS)
    hθ μ hne hv
  -- `J` forgets that a function is locally constant with compact support; `J'` is a left inverse.
  let J : LocallyConstant.compactlySupported ℂ
      (Matrix a (b ⊕ a) (∀ w : (S : Set (HeightOneSpectrum (𝓞 E))), w.val.adicCompletion E)) ℂ →ₗ[ℂ]
        (Matrix a (b ⊕ a) (∀ w : (S : Set (HeightOneSpectrum (𝓞 E))), w.val.adicCompletion E) →
          ℂ) :=
    { toFun Φ := Φ.val
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  obtain ⟨J', hJ'⟩ := J.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr LocallyConstant.compactlySupported.coeFn_injective)
  let F := (LocallyConstant.compactlySupported.congrLeftₗ ℂ ℂ
    (rowReading (R := ∀ w : (S : Set (HeightOneSpectrum (𝓞 E))), w.val.adicCompletion E)
      σ)).toLinearMap
  -- On row data vanishing unless `xᵀ` has a left inverse, `ΛL ∘ F ∘ J'` is the theta integral.
  have hΛ (f : LocallyConstant.compactlySupported ℂ
      (a × n → ∀ w : (S : Set (HeightOneSpectrum (𝓞 E))), w.val.adicCompletion E) ℂ)
      (hf : ∀ x, f.val (rowReading σ x) ≠ 0 → xᵀ ∈ unimodularFrames _ (b ⊕ a) a) :
      (ΛL ∘ₗ F ∘ₗ J') (fun x ↦ f.val (rowReading σ x)) = W.thetaLarge h₄ h₇
        (circleNormOneAutomorphicCharacter ν hν) S.finite_toSet
        (indicatorOne_mul_star_eq_zero_iff.2 hS) hθ μ v f := by
    have hJf : J ((LocallyConstant.compactlySupported.congrLeftₗ ℂ ℂ (rowReading σ)).symm f) =
        fun x ↦ f.val (rowReading σ x) := by
      funext x
      change ((LocallyConstant.compactlySupported.congrLeftₗ ℂ ℂ (rowReading σ)).symm f).val x = _
      rw [LocallyConstant.compactlySupported.congrLeftₗ_symm,
        LocallyConstant.compactlySupported.congrLeftₗ_apply, Homeomorph.symm_symm]
    rw [← hJf, LinearMap.comp_apply, LinearMap.comp_apply, ← LinearMap.comp_apply J' J, hJ',
      LinearMap.id_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
    refine hΛL _ fun x hx ↦ exists_mul_transpose_eq_one_of_rowReading σ (hf _ ?_)
    rwa [Homeomorph.apply_symm_apply]
  refine ⟨ΛL ∘ₗ F ∘ₗ J', fun g Φ hl hc hs ↦ ?_, hΛ⟩
  obtain ⟨f, rfl⟩ := exists_eq_comp_rowReading σ hl hc
  -- `x ↦ f(g x)` is the translate of `f` by `(g⁻¹, 1)`, which vanishes unless `xᵀ` has a left
  -- inverse.
  have hsg (x) (hx : (compactlySupportedRep ℂ
      (GL (a × n) (∀ w : (S : Set (HeightOneSpectrum (𝓞 E))), w.val.adicCompletion E)) _ ℂ
        (kroneckerHom (g⁻¹, 1)) f).val (rowReading σ x) ≠ 0) :
      xᵀ ∈ unimodularFrames _ (b ⊕ a) a := by
    rw [← congrFun (compactlySupportedRep_comp_rowReading_left σ g f) x] at hx
    have := mul_units_mem_unimodularFrames (hs _ hx) (inverseTranspose g)
    rwa [coe_inverseTranspose, ← transpose_mul, ← Matrix.mul_assoc, ← Units.val_mul,
      inv_mul_cancel, Units.val_one, Matrix.one_mul] at this
  rw [compactlySupportedRep_comp_rowReading_left, hΛ _ hsg, hΛ f hs,
    W.thetaLarge_eq_rowCharacter_smul h₄ h₇ hθ v h hν hS f g, GeneralLinearGroup.val_det_apply]

/-- **Translating same-section pairs on the side of `X`.** Let `T Ψ = Λ Φ` on the same-section
pairs `(Φ, Ψ)` of the row character, where `Λ` is `I_large(v, ·)` on row data read along `σ`. If
the reading of `f` and the reading of `Ψ` form such a pair, then for `g ∈ U(X)(𝔸_f)` integral
outside `S ∪ conj S`, `T(Ψ(g_S⁻¹ ·))(x) = (υ |·|^{1/2})(det g_S)^{#b} · T(Ψ)(x g)`, for the readings
along `σ`. -/
private theorem apply_colReading_compactlySupportedRep [DecidableEq b]
    (h : Φ.HasWeightTamePart e ψ ν)
    (hν : ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → ν x = 1)
    (hS : ∀ v ∈ S, v.conjPlace ∉ S) (σ : b ⊕ a ≃ n)
    {H : Subgroup (GL a (∀ w : (S : Set (HeightOneSpectrum (𝓞 E))), w.val.adicCompletion E))}
    {K : Subgroup (GL b (∀ w : (S : Set (HeightOneSpectrum (𝓞 E))), w.val.adicCompletion E))}
    {r : _ ⧸ H → _} {r' : _ ⧸ K → _}
    {Λ : (Matrix a (b ⊕ a) (∀ w : (S : Set (HeightOneSpectrum (𝓞 E))), w.val.adicCompletion E) →
      ℂ) →ₗ[ℂ] adelicUnitaryGroup E s → ℂ}
    {T : (Matrix (b ⊕ a) b (∀ w : (S : Set (HeightOneSpectrum (𝓞 E))), w.val.adicCompletion E) →
      ℂ) →ₗ[ℂ] adelicUnitaryGroup E s → ℂ}
    (hT : ∀ Φ Ψ, (Φ, Ψ) ∈ sameSectionPairs
      (W.rowCharacter S ν (Fintype.card n / 2) (Fintype.card n)) r r' → T Ψ = Λ Φ)
    (hΛ : ∀ f : LocallyConstant.compactlySupported ℂ
        (a × n → ∀ w : (S : Set (HeightOneSpectrum (𝓞 E))), w.val.adicCompletion E) ℂ,
      (∀ x, f.val (rowReading σ x) ≠ 0 → xᵀ ∈ unimodularFrames _ (b ⊕ a) a) →
      Λ (fun x ↦ f.val (rowReading σ x)) = W.thetaLarge h₄ h₇
        (circleNormOneAutomorphicCharacter ν hν) S.finite_toSet
        (indicatorOne_mul_star_eq_zero_iff.2 hS) hθ μ v f)
    {f : LocallyConstant.compactlySupported ℂ
      (a × n → ∀ w : (S : Set (HeightOneSpectrum (𝓞 E))), w.val.adicCompletion E) ℂ}
    {Ψ : LocallyConstant.compactlySupported ℂ
      (n × b → ∀ w : (S : Set (HeightOneSpectrum (𝓞 E))), w.val.adicCompletion E) ℂ}
    (hp : (fun x ↦ f.val (rowReading σ x), colReading σ Ψ) ∈ sameSectionPairs
      (W.rowCharacter S ν (Fintype.card n / 2) (Fintype.card n)) r r')
    {g : finiteAdelicUnitaryGroup E n}
    (hg : g ∈ finiteAdelicUnitaryGroup.integralOn E n
      ((S : Set (HeightOneSpectrum (𝓞 E))) ∪ conjPlace ⁻¹' S)ᶜ)
    (x : adelicUnitaryGroup E s) :
    T (colReading σ (compactlySupportedRep ℂ
        (GL (n × b) (∀ w : (S : Set (HeightOneSpectrum (𝓞 E))), w.val.adicCompletion E)) _ ℂ
        (kroneckerHom (GeneralLinearGroup.map (restrictAt E (S : Set _)) (g : GL n 𝔸ᶠ[E]), 1))
        Ψ)) x =
      (((W.υ * normPow E 2⁻¹) ^ Fintype.card b).finitePart (GeneralLinearGroup.det
        ((isIdempotentElem_indicatorOne (S : Set (HeightOneSpectrum (𝓞 E)))).cutGL
          (g : GL n 𝔸ᶠ[E]))) : ℂ) *
        T (colReading σ Ψ) (x * adelicUnitaryGroup.ofFinite E s g) := by
  have hs := (mem_sameSectionPairs_iff.mp hp).2.2.1
  have hp' := translate_mem_sameSectionPairs σ hp
    (GeneralLinearGroup.map (restrictAt E (S : Set _)) (g : GL n 𝔸ᶠ[E]))
  rw [compactlySupportedRep_comp_rowReading] at hp'
  have hdet : (GeneralLinearGroup.reindex _ σ.symm (GeneralLinearGroup.map
      (restrictAt E (S : Set _)) (g : GL n 𝔸ᶠ[E]))).val.det = GeneralLinearGroup.det
        (GeneralLinearGroup.map (restrictAt E (S : Set _)) (g : GL n 𝔸ᶠ[E])) := by
    rw [GeneralLinearGroup.val_det_apply]
    exact det_reindex_self _ _
  rw [hT _ _ hp', map_smul, Pi.smul_apply, smul_eq_mul, hΛ, hdet,
    W.rowCharacter_mul_thetaLarge h₄ h₇ hθ v h hν hS σ f hg x, hT _ _ hp, hΛ f hs]
  -- the translate vanishes unless `xᵀ` has a left inverse
  intro y hy
  rw [← congrFun (compactlySupportedRep_comp_rowReading σ _ f) y] at hy
  obtain ⟨B, hB⟩ := hs _ hy
  exact ⟨B * _ᵀ, by rwa [transpose_mul, ← Matrix.mul_assoc] at hB⟩

/-- **The large theta integral as an equivariant lift.** For a split tame character `ν` on `S`,
`v` of finite moments and a finite measure on `[U(V)]`, there are a space `M` of functions of the
`n × b` matrices over `E_S` and an equivariant lift `𝒟` on `M` for `(υ |·|^{1/2})^{#b}` such that
every `f'` matched with a function `f`, both read along `σ : b ⊕ a ≃ n`, lies in `M` and has
`𝒟 f' = I_large(v, f)`. -/
private theorem exists_isEquivariantLift_eq_thetaLarge [DecidableEq b] (h : Φ.IsSplitTame e ψ ν)
    (σ : b ⊕ a ≃ n) [IsFiniteMeasure (V.rationalPoints.cutoffMeasure μ)]
    (hv : Fock.HasFiniteMoments v) :
    ∃ (M : Submodule ℂ (LocallyConstant.compactlySupported ℂ
        (n × b → ∀ w : (S : Set (HeightOneSpectrum (𝓞 E))), w.val.adicCompletion E) ℂ))
      (𝒟 : LocallyConstant.compactlySupported ℂ
        (n × b → ∀ w : (S : Set (HeightOneSpectrum (𝓞 E))), w.val.adicCompletion E) ℂ →ₗ[ℂ]
          adelicUnitaryGroup E s → ℂ),
      X.IsEquivariantLift (S : Set (HeightOneSpectrum (𝓞 E)))
          ((W.υ * normPow E 2⁻¹) ^ Fintype.card b) M 𝒟 ∧
        ∀ f f', (piIntegers E (S : Set (HeightOneSpectrum (𝓞 E)))).AreMatrixPartners
            (semilocalIntegerCharacter S.finite_toSet ν)
            (fun x ↦ f.val fun p ↦ x p.1 (σ.symm p.2)) (fun y ↦ f'.val fun p ↦ y (σ.symm p.1) p.2) →
          f' ∈ M ∧ 𝒟 f' = W.thetaLarge h₄ h₇ (circleNormOneAutomorphicCharacter ν h.apply_principal)
            S.finite_toSet (indicatorOne_mul_star_eq_zero_iff.2 h.conjPlace_notMem) hθ μ v f := by
  have hR := isValuationPair_piIntegers E (S : Set (HeightOneSpectrum (𝓞 E)))
  obtain ⟨Λ, hΛg, hΛf⟩ := W.exists_linearMap_rowCharacter_smul h₄ h₇ (μ := μ) hθ v
    h.hasWeightTamePart h.apply_principal h.conjPlace_notMem h.nonempty σ hv
  obtain ⟨r, hr, -, hr_inv⟩ := hR.exists_isSymm_cosetRep_bijective_inv (n := a)
  obtain ⟨r', hr', -, -⟩ := hR.exists_isSymm_cosetRep_bijective_inv (n := b)
  obtain ⟨T, hT⟩ := sameSectionPairs.exists_linear_factor hR
    (readsAt_restrictAt S.finite_toSet).isOpen (readsAt_restrictAt S.finite_toSet).isCompact
    (isOpen_setOf_isUnit_piIntegers S.finite_toSet) _ hr_inv r' Λ hΛg
  -- `M` is the space of the column data whose reading along `σ` is in a same-section pair.
  let M := (Submodule.map (LinearMap.snd ℂ _ _) (sameSectionPairs
    (W.rowCharacter S ν (Fintype.card n / 2) (Fintype.card n)) r r')).comap (colReading σ)
  have hM {Ψ} : Ψ ∈ M ↔ ∃ Φ, (Φ, colReading σ Ψ) ∈ sameSectionPairs
      (W.rowCharacter S ν (Fintype.card n / 2) (Fintype.card n)) r r' := by
    simp only [M, Submodule.mem_comap, Submodule.mem_map, LinearMap.snd_apply, Prod.exists]
    exact ⟨fun ⟨Φ, _, hp, hΨ⟩ ↦ ⟨Φ, hΨ ▸ hp⟩, fun ⟨Φ, hp⟩ ↦ ⟨Φ, _, hp, rfl⟩⟩
  have hpair {Φ Ψ} (hp : (Φ, Ψ) ∈ sameSectionPairs
      (W.rowCharacter S ν (Fintype.card n / 2) (Fintype.card n)) r r') :
      ∃ f, Φ = (fun x ↦ f.val (rowReading σ x)) ∧ T Ψ = W.thetaLarge h₄ h₇
        (circleNormOneAutomorphicCharacter ν h.apply_principal) S.finite_toSet
        (indicatorOne_mul_star_eq_zero_iff.2 h.conjPlace_notMem) hθ μ v f := by
    obtain ⟨hl, hc, hs, -⟩ := mem_sameSectionPairs_iff.mp hp
    obtain ⟨f, rfl⟩ := exists_eq_comp_rowReading σ hl hc
    exact ⟨f, rfl, (hT _ _ hp).trans (hΛf f hs)⟩
  refine ⟨M, T ∘ₗ colReading σ, ⟨fun hΨ y hy ↦ ?_, fun hΨ ↦ ?_, fun hΨ _ _ ↦ ?_,
    fun hΨ g hg x ↦ ?_⟩, fun f f' hm ↦ ?_⟩
  · obtain ⟨Φ, hp⟩ := hM.1 hΨ
    exact mem_unimodularFrames_of_colReading σ (mem_sameSectionPairs_iff.mp hp).2.2.2.2.2.1 hy
  · obtain ⟨Φ, hp⟩ := hM.1 hΨ
    obtain ⟨f, rfl, hf⟩ := hpair hp
    rw [LinearMap.comp_apply, hf]
    refine W.isAutomorphicFunction_thetaLarge h₄ h₇ _ _ _ hθ μ h.nonempty hv fun x hx ↦
      exists_mul_transpose_eq_one_of_rowReading σ ((mem_sameSectionPairs_iff.mp hp).2.2.1 _ ?_)
    rwa [Homeomorph.apply_symm_apply]
  · obtain ⟨Φ, hp⟩ := hM.1 hΨ
    exact hM.2 ⟨_, translate_mem_sameSectionPairs σ hp _⟩
  · obtain ⟨Φ, hp⟩ := hM.1 hΨ
    obtain ⟨f, rfl, -⟩ := hpair hp
    exact W.apply_colReading_compactlySupportedRep h₄ h₇ hθ v h.hasWeightTamePart h.apply_principal
      h.conjPlace_notMem σ hT hΛf hp hg x
  · have hχ := h.hasWeightTamePart.isLocallyConstant_semilocalIntegerCharacter h.conjPlace_notMem
    rw [← W.domRestrict_rowCharacter ν (Fintype.card n / 2) (Fintype.card n)] at hm hχ
    have hp := hm.mem_sameSectionPairs (readsAt_restrictAt S.finite_toSet).isOpen
      (readsAt_restrictAt S.finite_toSet).isCompact hχ
      (f'.val.isLocallyConstant.comp_continuous (by fun_prop)) hr hr'
    have hf : (fun x ↦ f.val fun p ↦ x p.1 (σ.symm p.2)) = fun x ↦ f.val (rowReading σ x) :=
      funext fun x ↦ by rw [rowReading_apply]
    rw [hf] at hp
    exact ⟨hM.2 ⟨_, hp⟩, (hT _ _ hp).trans (hΛf f (mem_sameSectionPairs_iff.mp hp).2.2.1)⟩

end Translate

/-- **The small theta integral is an equivariant lift.** Let `M` be a space of functions of the
`n × b` matrices over `E_S` on which some equivariant lift is defined, so that `M` is stable under
translation and its functions vanish off the left invertible matrices. For `S` nonempty, a Fock
vector `y` of finite moments and a finite measure on `[U(U)]`, some linear map that agrees with
`I_small(y, ·)` on `M` is an equivariant lift on `M` for `(υ |·|^{1/2})^{#b}`. -/
theorem exists_isEquivariantLift_eq_thetaSmall [DecidableEq (InfinitePlace E)] [DecidableEq b]
    {u : b → ℤˣ}
    {X : FramedHermitianSpace E s} {U : FramedHermitianSpace E u} {ζ₄ ζ₇ : E}
    (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7) (ν : normOneAutomorphicCharacters E)
    {S : Set (HeightOneSpectrum (𝓞 E))} (hSf : S.Finite)
    (hS : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0) (hne : S.Nonempty)
    {θ : W.spaceOfData (pairSigns u s) →L[ℂ] ℂ}
    (hθ : IsLatticeInvariant (X.hom U).rationalVectors θ)
    [MeasurableSpace (adelicUnitaryGroup E u)] [OpensMeasurableSpace (adelicUnitaryGroup E u)]
    [MeasurableMul₂ (adelicUnitaryGroup E u)] (μ : Measure (adelicUnitaryGroup E u))
    [Countable U.rationalPoints] [SFinite μ] [μ.IsMulRightInvariant]
    [SMulInvariantMeasure U.rationalPoints (adelicUnitaryGroup E u) μ]
    [HasOrbitCutoff (Measure.count : Measure U.rationalPoints) (adelicUnitaryGroup E u)]
    [IsFiniteMeasure (U.rationalPoints.cutoffMeasure μ)]
    {y : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns u s))}
    (hy : Fock.HasFiniteMoments y) {ξ : HeckeCharacter E}
    {M : Submodule ℂ
      (LocallyConstant.compactlySupported ℂ (n × b → ∀ w : S, w.val.adicCompletion E) ℂ)}
    {𝒟 : LocallyConstant.compactlySupported ℂ (n × b → ∀ w : S, w.val.adicCompletion E) ℂ →ₗ[ℂ]
      adelicUnitaryGroup E s → ℂ}
    (h𝒟 : X.IsEquivariantLift S ξ M 𝒟) :
    ∃ Λ : LocallyConstant.compactlySupported ℂ (n × b → ∀ w : S, w.val.adicCompletion E) ℂ →ₗ[ℂ]
        adelicUnitaryGroup E s → ℂ,
      X.IsEquivariantLift S ((W.υ * normPow E 2⁻¹) ^ Fintype.card b) M Λ ∧
        ∀ Ψ ∈ M, Λ Ψ = W.thetaSmall h₄ h₇ ν hSf hS hθ μ y Ψ := by
  obtain ⟨Λ, hΛ⟩ := W.exists_linearMap_eq_thetaSmall h₄ h₇ ν hSf hS hθ μ hne hy
  have hsupp {Ψ} (hΨ : Ψ ∈ M) (z) (hz : Ψ.val z ≠ 0) :
      ∃ L : Matrix b n (∀ w : S, w.val.adicCompletion E), L * Matrix.of (Function.curry z) = 1 :=
    mem_unimodularFrames_iff.mp (h𝒟.mem_unimodularFrames hΨ hz)
  refine ⟨Λ, ⟨h𝒟.mem_unimodularFrames, fun hΨ ↦ ?_, h𝒟.translate_mem, fun hΨ g hg x ↦ ?_⟩,
    fun Ψ hΨ ↦ hΛ Ψ (hsupp hΨ)⟩
  · rw [hΛ _ (hsupp hΨ)]
    exact W.isAutomorphicFunction_thetaSmall h₄ h₇ ν hSf hS hθ μ hne hy (hsupp hΨ)
  · rw [hΛ _ (hsupp (h𝒟.translate_mem hΨ hg)), hΛ _ (hsupp hΨ)]
    exact W.thetaSmall_compactlySupportedRep h₄ h₇ ν hSf hS hθ y _ hg x

/-- **The difference of the theta integrals is an equivariant lift.** Let `ν` be a split tame
character with tame part on `S`, `σ : b ⊕ a ≃ n`, `v` and `y` Fock vectors of finite moments for
`(X, V)` and `(X, U)`, the measures on `[U(V)]` and `[U(U)]` finite, and `c ∈ ℂ`. There are a
translation-stable space `M` of functions of the `n × b` matrices over `E_S` and an equivariant lift
`𝒟` on `M` for `(υ |·|^{1/2})^{#b}` such that every `f'` matched with a function `f`, both read
along `σ`, lies in `M` and has `𝒟 f' = I_large(v, f) - c · I_small(y, f')`. -/
theorem exists_isEquivariantLift_eq_thetaLarge_sub_smul [DecidableEq (InfinitePlace E)]
    [DecidableEq b] {u : b → ℤˣ} {X : FramedHermitianSpace E s} {V : FramedHermitianSpace E t}
    {U : FramedHermitianSpace E u} {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
    (h₇ : IsPrimitiveRoot ζ₇ 7) (h : Φ.IsSplitTame e ψ ν) (σ : b ⊕ a ≃ n)
    {θV : W.spaceOfData (pairSigns t s) →L[ℂ] ℂ}
    (hθV : IsLatticeInvariant (X.hom V).rationalVectors θV)
    [MeasurableSpace (adelicUnitaryGroup E t)] [OpensMeasurableSpace (adelicUnitaryGroup E t)]
    [MeasurableMul₂ (adelicUnitaryGroup E t)] (μV : Measure (adelicUnitaryGroup E t))
    [Countable V.rationalPoints] [SFinite μV] [μV.IsMulRightInvariant]
    [SMulInvariantMeasure V.rationalPoints (adelicUnitaryGroup E t) μV]
    [HasOrbitCutoff (Measure.count : Measure V.rationalPoints) (adelicUnitaryGroup E t)]
    [IsFiniteMeasure (V.rationalPoints.cutoffMeasure μV)]
    {θU : W.spaceOfData (pairSigns u s) →L[ℂ] ℂ}
    (hθU : IsLatticeInvariant (X.hom U).rationalVectors θU)
    [MeasurableSpace (adelicUnitaryGroup E u)] [OpensMeasurableSpace (adelicUnitaryGroup E u)]
    [MeasurableMul₂ (adelicUnitaryGroup E u)] (μU : Measure (adelicUnitaryGroup E u))
    [Countable U.rationalPoints] [SFinite μU] [μU.IsMulRightInvariant]
    [SMulInvariantMeasure U.rationalPoints (adelicUnitaryGroup E u) μU]
    [HasOrbitCutoff (Measure.count : Measure U.rationalPoints) (adelicUnitaryGroup E u)]
    [IsFiniteMeasure (U.rationalPoints.cutoffMeasure μU)]
    {v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t s))}
    (hv : Fock.HasFiniteMoments v)
    {y : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns u s))}
    (hy : Fock.HasFiniteMoments y) (c : ℂ) :
    ∃ (M : Submodule ℂ (LocallyConstant.compactlySupported ℂ
        (n × b → ∀ w : (S : Set (HeightOneSpectrum (𝓞 E))), w.val.adicCompletion E) ℂ))
      (𝒟 : LocallyConstant.compactlySupported ℂ
        (n × b → ∀ w : (S : Set (HeightOneSpectrum (𝓞 E))), w.val.adicCompletion E) ℂ →ₗ[ℂ]
          adelicUnitaryGroup E s → ℂ),
      X.IsEquivariantLift (S : Set (HeightOneSpectrum (𝓞 E)))
          ((W.υ * normPow E 2⁻¹) ^ Fintype.card b) M 𝒟 ∧
        ∀ f f', (piIntegers E (S : Set (HeightOneSpectrum (𝓞 E)))).AreMatrixPartners
            (semilocalIntegerCharacter S.finite_toSet ν)
            (fun x ↦ f.val fun p ↦ x p.1 (σ.symm p.2)) (fun y ↦ f'.val fun p ↦ y (σ.symm p.1) p.2) →
          f' ∈ M ∧ 𝒟 f' =
            W.thetaLarge h₄ h₇ (circleNormOneAutomorphicCharacter ν h.apply_principal)
                S.finite_toSet (indicatorOne_mul_star_eq_zero_iff.2 h.conjPlace_notMem) hθV μV v f -
              c • W.thetaSmall h₄ h₇ (circleNormOneAutomorphicCharacter ν h.apply_principal)
                S.finite_toSet (indicatorOne_mul_star_eq_zero_iff.2 h.conjPlace_notMem) hθU μU y
                f' := by
  obtain ⟨M, 𝒟, h𝒟, hm⟩ := W.exists_isEquivariantLift_eq_thetaLarge h₄ h₇ (μ := μV) hθV v h σ hv
  obtain ⟨Λ, hΛ, hΛM⟩ := W.exists_isEquivariantLift_eq_thetaSmall h₄ h₇ _ S.finite_toSet _
    (Finset.coe_nonempty.2 h.nonempty) hθU μU hy h𝒟
  refine ⟨M, 𝒟 - c • Λ, h𝒟.sub (hΛ.smul c), fun f f' hff' ↦ ?_⟩
  obtain ⟨hf', heq⟩ := hm f f' hff'
  exact ⟨hf', by rw [LinearMap.sub_apply, LinearMap.smul_apply, heq, hΛM f' hf']⟩

end WeilData

end TauCeti
