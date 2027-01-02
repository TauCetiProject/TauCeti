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
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.DivConj.HeckeCharacter
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.DeterminantCharacter
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitPlace.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Support
public import TauCeti.NumberTheory.NumberField.CMType.IdeleWeight
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.FiniteComponent
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.InfinityType
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.InfinityType
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.OfType
public import TauCeti.NumberTheory.NumberField.Global.InfinityType.Basic
import TauCeti.FieldTheory.IsAlgClosed.Units
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unique
import TauCeti.NumberTheory.AlgebraicWeight.Representation
import TauCeti.NumberTheory.NumberField.CMField.Split.PlaceAvoidance
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.CentralScalar
import TauCeti.RepresentationTheory.LinearCharacter.Extension
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion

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

## Main definitions

* `TauCeti.RankOne.IsRankOneHeckeCharacter Φ e f θ`: the algebraic Hecke character `θ` has
  infinity type `normOneInfinityType (Φ.weightToDefault e)` and its local component at every split
  place `w` agrees with any scalar eigenvalue of `ι_w(x)` on `f`.

## Main results

* `TauCeti.RankOne.coindRep_finiteRationalEmbedding_eq_smul`: every rational point `γ ∈ U(1)(E⁺)`
  acts on a rank-one coinduced function of weight `(0, e)` by the weight character at `γ_∞`.
* `TauCeti.RankOne.isHeckeOfType_of_eigenvalues`,
  `TauCeti.RankOne.isHeckeOfType_comp_scalarFiniteIdeleDivConj`: a character of `(𝔸_f E)ˣ`
  agreeing with the eigenvalues of `scalarFiniteIdeleDivConj` on a rank-one algebraic modular form
  (in particular, the character of a full `G_f`-eigenform) is a Hecke character of type `2 e'`.
* `TauCeti.RankOne.IsRankOneHeckeCharacter.ne_zero`: any coinduced function matched by a Hecke
  character is nonzero.
* `TauCeti.RankOne.IsRankOneHeckeCharacter.finiteComponent_apply_eq_neg_coeff_zero`: if `θ`
  matches `f` and `f` has split Hecke polynomial `Q` at `w`, then `θ_w(ϖ) = -Q(0)` for every
  uniformizer `ϖ` of `E_w`.
* `TauCeti.RankOne.IsRankOneHeckeCharacter.eq_X_sub_C_of_hasSplitHeckePolynomialAt`,
  `TauCeti.RankOne.IsRankOneHeckeCharacter.eventually_eq_X_sub_C_mostFrobenii`: if `θ` matches `f`,
  any split Hecke polynomial `Q` at `w` equals `X - C (θ_w ϖ)`, and for a split Hecke eigenform
  `f` with system `P` this holds along `mostFrobenii E` for every uniformizer `ϖ`.
* `TauCeti.RankOne.isRankOneHeckeCharacter_toHeckeCharacter`: introduction rule showing that the
  Hecke character built from an eigenvalue character `χ` of `scalarFiniteIdeleDivConj` matches `f`.
* `TauCeti.RankOne.exists_isRankOneHeckeCharacter`: every nonzero rank-one algebraic modular form
  of weight `(0, e)` admits a matching algebraic Hecke character `θ`.
* `TauCeti.RankOne.exists_isSplitHeckeEigenform_heckeCharacter`: for a split place `w` there are
  a rank-one split Hecke eigenform `φ` of weight `(0, e)`, spherical at `w`, and an algebraic Hecke
  character `θ` matching `φ`, unramified at `w`, with Hecke polynomials `X - θ(ϖ)` at `w` and at
  most Frobenius data.

## Attribution

Adapted and generalized from `New.apply_mul_scalarFin_divStar_principalIdele`,
`New.IsRankOneCharacter`, and `New.exists_isRankOneCharacter_of_mem_forms` in
`src/Lib/GaloisRep/Main/AttachedRepresentations.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC). Both the
general eigenvalue-extension construction (`exists_isRankOneHeckeCharacter`) and the full-`G_f`
eigenform specialization (`isHeckeOfType_comp_scalarFiniteIdeleDivConj`,
`exists_isSplitHeckeEigenform_heckeCharacter`) share the common rational-point action and
Hecke-type lemmas here.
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

/-- In rank one, every rational point `γ ∈ U(1)(E⁺)` acts on a coinduced function `f` of weight
`(0, e)` by multiplication by the weight character at `γ_∞`. -/
theorem coindRep_finiteRationalEmbedding_eq_smul (Φ : CMType E) (e : InfinitePlace E → ℤ)
    (f : coindV (FramedHermitianSpace.standard E (Fin 1)).finiteRationalEmbedding
      ((FramedHermitianSpace.standard E (Fin 1)).coefficientRep (Φ.columnWeightRep 1 0 e)))
    (γ : unitaryGroupOf (FramedHermitianSpace.standard E (Fin 1)).gram) :
    coindRep Φ e ((FramedHermitianSpace.standard E (Fin 1)).finiteRationalEmbedding γ) f =
      (∏ τ, (↑(GeneralLinearGroup.det (GeneralLinearGroup.map (starRingEnd ℂ)
        (Φ.unitaryAt τ 1 ((FramedHermitianSpace.standard E (Fin 1)).infiniteRationalEmbedding γ) :
          GL (Fin 1) ℂ)) ^ e τ) : ℂ)) • f := by
  refine Subtype.ext (funext fun x ↦ ?_)
  set g := (FramedHermitianSpace.standard E (Fin 1)).finiteRationalEmbedding γ
  have hc : x * g = g * x :=
    Subtype.ext (Matrix.GeneralLinearGroup.commute_of_subsingleton (x : GL (Fin 1) 𝔸ᶠ[E]) g).eq
  rw [coindRep, coe_coind_apply, hc, f.property γ x, FramedHermitianSpace.coefficientRep_apply,
    CMType.columnWeightRep_fin_one_apply, Submodule.coe_smul, Pi.smul_apply]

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
          GL (Fin 1) ℂ)) ^ e τ) : ℂ) :=
  smul_left_injective ℂ hf0
    ((hη _).symm.trans (coindRep_finiteRationalEmbedding_eq_smul Φ e f γ))

/-- Any homomorphism `χ : (𝔸_f E)ˣ →* ℂˣ` agreeing with the scalar eigenvalues of
`scalarFiniteIdeleDivConj` on a rank-one algebraic modular form `f` of weight `(0, e)` is a Hecke
character of the finite ideles of type `2 * Φ.weightToDefault e`. -/
theorem isHeckeOfType_of_eigenvalues
    {f : coindV (FramedHermitianSpace.standard E (Fin 1)).finiteRationalEmbedding
      ((FramedHermitianSpace.standard E (Fin 1)).coefficientRep (Φ.columnWeightRep 1 0 e))}
    (hf : f ∈ (FramedHermitianSpace.standard E (Fin 1)).algebraicModularForms
      (Φ.columnWeightRep 1 0 e))
    {χ : (FiniteAdeleRing (𝓞 E) E)ˣ →* ℂˣ}
    (hχ : ∀ (x : (FiniteAdeleRing (𝓞 E) E)ˣ) (c : ℂ),
      coindRep Φ e (scalarFiniteIdeleDivConj E (Fin 1) x) f = c • f → (χ x : ℂ) = c) :
    χ.IsHeckeOfType fun w ↦ 2 * Φ.weightToDefault e w where
  isOpen_ker := by
    rw [FramedHermitianSpace.algebraicModularForms_def, mem_smoothVectors_iff] at hf
    refine Subgroup.isOpen_mono
      (H₁ := ((coindRep Φ e).stabilizer f).comap (scalarFiniteIdeleDivConj E (Fin 1)))
      (fun y hy ↦ MonoidHom.mem_ker.2 (Units.ext ?_))
      (hf.preimage continuous_scalarFiniteIdeleDivConj)
    exact hχ y 1 ((Representation.mem_stabilizer.1 (Subgroup.mem_comap.1 hy)).trans
      (one_smul ℂ f).symm)
  map_unitEmbedding_mul_prod_eq_one x := by
    have hval := hχ (unitEmbedding (𝓞 E) E x) _ (by
      rw [scalarFiniteIdeleDivConj_unitEmbedding]
      exact coindRep_finiteRationalEmbedding_eq_smul Φ e f _)
    rw [hval]
    simp only [Units.val_zpow_eq_zpow_val,
      CMType.val_det_map_starRingEnd_unitaryAt_scalarRationalDivConj,
      CMType.angular_zpow_weightToDefault]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun τ _ ↦ ?_
    have hne : Φ.embedding τ ((x : E) / star (x : E)) ≠ 0 :=
      (map_ne_zero _).2 (div_ne_zero x.ne_zero (star_ne_zero.2 x.ne_zero))
    rw [_root_.inv_zpow', ← zpow_add₀ hne, neg_add_cancel, zpow_zero]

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
      fun w ↦ 2 * Φ.weightToDefault e w :=
  isHeckeOfType_of_eigenvalues hf fun x _ hc ↦
    smul_left_injective ℂ hf0 ((hη (scalarFiniteIdeleDivConj E (Fin 1) x)).symm.trans hc)

/-- An algebraic Hecke character `θ` of `E` **matches** a rank-one coinduced function `f` of
weight `(0, e)` if its infinity type is `normOneInfinityType (Φ.weightToDefault e)` (`e v` at
`Φ_v` and `-e v` at the conjugate embedding) and its local component `θ_w(x)` at every split
place `w` agrees with any scalar eigenvalue of `ι_w(x)` on `f`. -/
structure IsRankOneHeckeCharacter (Φ : CMType E) (e : InfinitePlace E → ℤ)
    (f : coindV (FramedHermitianSpace.standard E (Fin 1)).finiteRationalEmbedding
      ((FramedHermitianSpace.standard E (Fin 1)).coefficientRep (Φ.columnWeightRep 1 0 e)))
    (θ : HeckeCharacter E) : Prop where
  /-- The infinity type of `θ` is `normOneInfinityType (Φ.weightToDefault e)`. -/
  infinityType_eq :
    θ.infinityType = (HeckeCharacter.normOneInfinityType (Φ.weightToDefault e)).toContinuous
  /-- At a split place `w`, if `ι_w(x)` multiplies `f` by `c`, then `θ_w(x) = c`. -/
  finiteComponent_apply_eq {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w)
    (x : (w.adicCompletion E)ˣ) {c : ℂ}
    (hc : coindRep Φ e (ofSplitPlace E (Fin 1) w hw (.scalar (Fin 1) x)) f = c • f) :
    (θ.finiteComponent w x : ℂ) = c

/-- A rank-one coinduced function matched by an algebraic Hecke character is nonzero. -/
theorem IsRankOneHeckeCharacter.ne_zero {Φ : CMType E} {e : InfinitePlace E → ℤ}
    {f : coindV (FramedHermitianSpace.standard E (Fin 1)).finiteRationalEmbedding
      ((FramedHermitianSpace.standard E (Fin 1)).coefficientRep (Φ.columnWeightRep 1 0 e))}
    {θ : HeckeCharacter E} (hθ : IsRankOneHeckeCharacter Φ e f θ) : f ≠ 0 := by
  obtain ⟨w, hw⟩ := (TauCeti.NumberField.IsCMField.infinite_setOf_conjPlace_ne E).nonempty
  exact fun h ↦ (θ.finiteComponent w 1).ne_zero (hθ.finiteComponent_apply_eq hw 1 (by simp [h]))

/-- At a split place `w` where `f` has Hecke polynomial `Q`, a matching Hecke character `θ`
evaluates to `-Q(0)` on every uniformizer `ϖ` of `E_w`. -/
theorem IsRankOneHeckeCharacter.finiteComponent_apply_eq_neg_coeff_zero {Φ : CMType E}
    {e : InfinitePlace E → ℤ}
    {f : coindV (FramedHermitianSpace.standard E (Fin 1)).finiteRationalEmbedding
      ((FramedHermitianSpace.standard E (Fin 1)).coefficientRep (Φ.columnWeightRep 1 0 e))}
    {θ : HeckeCharacter E} (hθ : IsRankOneHeckeCharacter Φ e f θ)
    {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w) {ϖ : (w.adicCompletion E)ˣ}
    (hϖ : Valued.v (ϖ : w.adicCompletion E) = WithZero.exp (-1)) {Q : ℂ[X]}
    (hQ : (coindRep Φ e).HasSplitHeckePolynomialAt w hw f Q) :
    (θ.finiteComponent w ϖ : ℂ) = -Q.coeff 0 := by
  obtain ⟨ϖ₀, hϖ₀, hval⟩ := TauCeti.exists_irreducible_algebraMap_eq_of_valued_eq_exp_neg_one hϖ
  exact hθ.finiteComponent_apply_eq hw ϖ (hQ.apply_ofSplitPlace_scalar_fin_one hϖ₀ hval)

/-- At a split place `w` where a rank-one coinduced function `f` has split Hecke polynomial `Q`,
a matching Hecke character `θ` satisfies `Q = X - C (θ_w ϖ)` for every uniformizer `ϖ` of `E_w`. -/
theorem IsRankOneHeckeCharacter.eq_X_sub_C_of_hasSplitHeckePolynomialAt {Φ : CMType E}
    {e : InfinitePlace E → ℤ}
    {f : coindV (FramedHermitianSpace.standard E (Fin 1)).finiteRationalEmbedding
      ((FramedHermitianSpace.standard E (Fin 1)).coefficientRep (Φ.columnWeightRep 1 0 e))}
    {θ : HeckeCharacter E} (hθ : IsRankOneHeckeCharacter Φ e f θ)
    {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w) {ϖ : (w.adicCompletion E)ˣ}
    (hϖ : Valued.v (ϖ : w.adicCompletion E) = WithZero.exp (-1)) {Q : ℂ[X]}
    (hQ : (coindRep Φ e).HasSplitHeckePolynomialAt w hw f Q) :
    Q = X - C (θ.finiteComponent w ϖ : ℂ) := by
  have hmon := hQ.monic (smul_left_injective ℂ hθ.ne_zero)
  have hdeg := hQ.natDegree_eq (smul_left_injective ℂ hθ.ne_zero)
  rw [hmon.eq_X_add_C hdeg, hθ.finiteComponent_apply_eq_neg_coeff_zero hw hϖ hQ,
    Polynomial.C_neg, sub_neg_eq_add]

/-- If `θ` matches a rank-one split Hecke eigenform `f` with polynomial system `P`, then along
`mostFrobenii E` we have `P y.place = X - C (θ.finiteComponent y.place ϖ)` for every uniformizer
`ϖ` of `E_{y.place}`. -/
theorem IsRankOneHeckeCharacter.eventually_eq_X_sub_C_mostFrobenii {Φ : CMType E}
    {e : InfinitePlace E → ℤ}
    {f : coindV (FramedHermitianSpace.standard E (Fin 1)).finiteRationalEmbedding
      ((FramedHermitianSpace.standard E (Fin 1)).coefficientRep (Φ.columnWeightRep 1 0 e))}
    {θ : HeckeCharacter E} (hθ : IsRankOneHeckeCharacter Φ e f θ)
    {P : HeightOneSpectrum (𝓞 E) → ℂ[X]} (hf_eig : (coindRep Φ e).IsSplitHeckeEigenform f P) :
    ∀ᶠ y : TauCeti.GaloisRep.FrobeniusDatum E in TauCeti.GaloisRep.mostFrobenii E,
      ∀ ϖ : (y.place.adicCompletion E)ˣ,
        Valued.v (ϖ : y.place.adicCompletion E) = WithZero.exp (-1) →
          P y.place = X - C (θ.finiteComponent y.place ϖ : ℂ) := by
  filter_upwards [TauCeti.GaloisRep.eventually_mostFrobenii hf_eig.eventually] with y hy ϖ hϖ
  obtain ⟨hw, hQ⟩ := hy y.prime_natCard
  exact hθ.eq_X_sub_C_of_hasSplitHeckePolynomialAt hw hϖ hQ

/-- If `χ : (𝔸_f E)ˣ →* ℂˣ` agrees with the eigenvalues of `scalarFiniteIdeleDivConj` on `f` and
has Hecke type `2 * Φ.weightToDefault e`, then `hT.toHeckeCharacter` matches `f`. -/
theorem isRankOneHeckeCharacter_toHeckeCharacter {Φ : CMType E} {e : InfinitePlace E → ℤ}
    {f : coindV (FramedHermitianSpace.standard E (Fin 1)).finiteRationalEmbedding
      ((FramedHermitianSpace.standard E (Fin 1)).coefficientRep (Φ.columnWeightRep 1 0 e))}
    {χ : (FiniteAdeleRing (𝓞 E) E)ˣ →* ℂˣ}
    (hT : χ.IsHeckeOfType fun w ↦ 2 * Φ.weightToDefault e w)
    (hχ : ∀ (x : (FiniteAdeleRing (𝓞 E) E)ˣ) (c : ℂ),
      coindRep Φ e (scalarFiniteIdeleDivConj E (Fin 1) x) f = c • f → (χ x : ℂ) = c) :
    IsRankOneHeckeCharacter Φ e f hT.toHeckeCharacter where
  infinityType_eq := hT.infinityType_toHeckeCharacter_eq_normOneInfinityType
  finiteComponent_apply_eq := fun {_} hw x {_} hc ↦ by
    rw [hT.finiteComponent_toHeckeCharacter_apply]
    exact hχ (unitsOfAdicCompletion E _ x) _
      (by rwa [scalarFiniteIdeleDivConj_unitsOfAdicCompletion hw])

/-- **Existence of a matching algebraic Hecke character.** Every nonzero algebraic modular form `f`
of weight `(0, e)` on `U(1)` admits an algebraic Hecke character `θ` satisfying
`IsRankOneHeckeCharacter Φ e f θ`. -/
theorem exists_isRankOneHeckeCharacter {Φ : CMType E} {e : InfinitePlace E → ℤ}
    {f : coindV (FramedHermitianSpace.standard E (Fin 1)).finiteRationalEmbedding
      ((FramedHermitianSpace.standard E (Fin 1)).coefficientRep (Φ.columnWeightRep 1 0 e))}
    (hf : f ∈ (FramedHermitianSpace.standard E (Fin 1)).algebraicModularForms
      (Φ.columnWeightRep 1 0 e)) (hf0 : f ≠ 0) :
    ∃ θ : HeckeCharacter E, IsRankOneHeckeCharacter Φ e f θ := by
  let := TauCeti.IsAlgClosed.unitsIsRootableByNat (k := ℂ)
  obtain ⟨χ, hχ⟩ := Representation.exists_monoidHom_coe_eq_of_apply_eq_smul
    ((coindRep Φ e).comp (scalarFiniteIdeleDivConj E (Fin 1))) hf0
  exact ⟨_, isRankOneHeckeCharacter_toHeckeCharacter (isHeckeOfType_of_eigenvalues hf hχ) hχ⟩

open TauCeti.GlobalNumberFields.HeckeCharacter Filter Representation in
open scoped Classical in
/-- **Rank-one eigenforms and their Hecke characters.** For a weight `e` and a split place `w`
there is a rank-one algebraic modular form `φ` of weight `(0, e)`, a split Hecke eigenform with
system `P` and spherical at `w`, and an algebraic Hecke character `θ` matching `φ`
(`IsRankOneHeckeCharacter Φ e φ.val θ`, in particular of infinity type
`normOneInfinityType (Φ.weightToDefault e)`), unramified at `w`, such that the Hecke polynomial of
`φ` at `w` and the polynomials `P` at most Frobenius data are `X - θ(ϖ)` for uniformizers `ϖ`. -/
theorem exists_isSplitHeckeEigenform_heckeCharacter (Φ : CMType E) (e : InfinitePlace E → ℤ)
    {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w) :
    ∃ (φ : ((FramedHermitianSpace.standard E (Fin 1)).algebraicModularForms
      (Φ.columnWeightRep 1 0 e)).toSubmodule) (P : HeightOneSpectrum (𝓞 E) → ℂ[X])
      (θ : HeckeCharacter E),
      ((FramedHermitianSpace.standard E (Fin 1)).algebraicModularForms
        (Φ.columnWeightRep 1 0 e)).toRepresentation.IsSplitHeckeEigenform φ P ∧
      φ ∈ ((FramedHermitianSpace.standard E (Fin 1)).algebraicModularForms
        (Φ.columnWeightRep 1 0 e)).toRepresentation.splitSphericalVectors w hw ∧
      IsRankOneHeckeCharacter Φ e φ.val θ ∧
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
  have hf0 : f ≠ 0 := hS.ne_zero
  have hT := RankOne.isHeckeOfType_comp_scalarFiniteIdeleDivConj hf hf0 hη
  have hθ₁ : IsRankOneHeckeCharacter Φ e f hT.toHeckeCharacter :=
    isRankOneHeckeCharacter_toHeckeCharacter hT
      fun _ _ hc ↦ smul_left_injective ℂ hf0 ((hη _).symm.trans hc)
  set θ₁ := hT.toHeckeCharacter
  let φ : ((FramedHermitianSpace.standard E (Fin 1)).algebraicModularForms
      (Φ.columnWeightRep 1 0 e)).toSubmodule := ⟨f, hf⟩
  have hφ : ∀ g, R g φ = (η g : ℂ) • φ := fun g ↦ Subtype.ext (hη g)
  -- at split places away from `v`
  have h1 : ∀ u (hu : u.conjPlace ≠ u), u ≠ v → u.conjPlace ≠ v →
      ∀ ξ : (u.adicCompletion E)ˣ, Valued.v (ξ : u.adicCompletion E) = 1 →
        η (ofSplitPlace E (Fin 1) u hu (Matrix.GeneralLinearGroup.scalar (Fin 1) ξ)) = 1 :=
    fun u hu huv hucv ξ hξ ↦ Representation.linearCharacter_ofSplitPlace_scalar_eq_one hf0 hη
      ((mem_splitSphericalVectors_iff hu).1
        (hS.hasSplitHeckePolynomialAt hu huv hucv).mem_splitSphericalVectors) hξ
  have hpoly : ∀ u (hu : u.conjPlace ≠ u), u ≠ v → u.conjPlace ≠ v →
      ∀ ϖ : (u.adicCompletion E)ˣ, Valued.v (ϖ : u.adicCompletion E) = WithZero.exp (-1) →
        R.HasSplitHeckePolynomialAt u hu φ (X - C (θ₁.finiteComponent u ϖ : ℂ)) :=
    fun u hu huv hucv ϖ hϖ ↦ by
      rw [hT.finiteComponent_toHeckeCharacter_apply, MonoidHom.comp_apply,
        scalarFiniteIdeleDivConj_unitsOfAdicCompletion hu]
      exact Representation.hasSplitHeckePolynomialAt_of_character hφ (h1 u hu huv hucv) ϖ hϖ
  choose ϖs hϖs using fun u : HeightOneSpectrum (𝓞 E) ↦ u.exists_unit_valued_eq_exp E (-1)
  let P' : HeightOneSpectrum (𝓞 E) → ℂ[X] := fun u ↦ X - C (θ₁.finiteComponent u (ϖs u) : ℂ)
  have hfix : ∀ g ∈ integralAdelicUnitaryGroup E (Fin 1) ⊓
      supportedOn E (Fin 1) ({v} : Set (HeightOneSpectrum (𝓞 E)))ᶜ, R g φ = φ :=
    fun g hg ↦ Subtype.ext ((isSphericalOff_iff.1 hS).2.1 g hg)
  have hS' : R.IsSphericalOff {v} φ P' := isSphericalOff_iff.2
    ⟨fun h ↦ hf0 (congrArg Subtype.val h), hfix,
      fun u hu huS hucS ↦ hpoly u hu huS hucS (ϖs u) (hϖs u)⟩
  have heig : R.IsSplitHeckeEigenform φ P' := hS'.isSplitHeckeEigenform (Set.finite_singleton v)
  exact ⟨φ, P', θ₁, heig,
    (hS'.hasSplitHeckePolynomialAt hw (Ne.symm hvw) (Ne.symm hvcw)).mem_splitSphericalVectors,
    hθ₁, conductorExponent_toHeckeCharacter_eq_zero hT hw (h1 w hw (Ne.symm hvw) (Ne.symm hvcw)),
    hpoly w hw (Ne.symm hvw) (Ne.symm hvcw),
    hθ₁.eventually_eq_X_sub_C_mostFrobenii
      ((Subrepresentation.isSplitHeckeEigenform_toRepresentation_iff _).1 heig)⟩

end TauCeti.RankOne
