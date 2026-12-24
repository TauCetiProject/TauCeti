/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Determinant
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PlaceProduct
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitPlace.Basic
import TauCeti.Algebra.Star.Unitary.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unique
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup

/-!
# The scalars `y / star y` in the finite adelic unitary group

Let `E` be a CM field and `G_f = U(1_n)(𝔸_f)` its finite adelic unitary group. For a finite idele
`y` of `E`, the finite idele `y / star y` has norm one, so it is a unitary scalar, and
`y ↦ y / star y` is a continuous homomorphism from the finite ideles to the scalars of `G_f`: the
scalar matrices of `TauCeti.GlobalNumberFields.finiteIdeleDivConj`, which has values in the norm-one
finite ideles. In rank one it pulls characters of `U(1)(𝔸_f)` back to characters of the finite
ideles of `E`.

On the local ideles at a split place `w` it is the scalar homomorphism `u ↦ ι_w(u)`, and on the
principal ideles it is the embedding of the rational scalar `x / star x`; in rank one, its
archimedean components have determinants `Φ_τ(x / star x)⁻¹` after conjugation.

## Main definitions

* `TauCeti.finiteAdelicUnitaryGroup.scalarFiniteIdeleDivConj`: the homomorphism `y ↦ y / star y`
  from the finite ideles to the scalars of `G_f`.
* `TauCeti.finiteAdelicUnitaryGroup.scalarRationalDivConj`: the homomorphism `x ↦ x / star x`
  from `Eˣ` to the scalars of the rational unitary group of the standard space.

## Main results

* `TauCeti.finiteAdelicUnitaryGroup.continuous_scalarFiniteIdeleDivConj`:
  `scalarFiniteIdeleDivConj` is continuous.
* `TauCeti.finiteAdelicUnitaryGroup.scalarFiniteIdeleDivConj_unitsOfAdicCompletion`: at a split
  place `w` its value at the local idele `u` is `ι_w(u)`.
* `TauCeti.finiteAdelicUnitaryGroup.scalarFiniteIdeleDivConj_unitEmbedding`: its value at the
  principal idele of `x` is the finite rational embedding of `scalarRationalDivConj ι x`.
* `TauCeti.CMType.det_unitaryAt_scalarRationalDivConj`: in rank one, the conjugate of the
  `τ`-component of the rational point `x / star x` has determinant `Φ_τ(x / star x)⁻¹`.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix NumberField NumberField.IsCMField
open TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing

namespace TauCeti.finiteAdelicUnitaryGroup

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

variable (E ι) in
/-- `y ↦ y / star y` from the finite ideles to the scalars of `G_f`; in rank one, a homomorphism to
`U(1)(𝔸_f)`. -/
noncomputable def scalarFiniteIdeleDivConj :
    (FiniteAdeleRing (𝓞 E) E)ˣ →* finiteAdelicUnitaryGroup E ι :=
  (ofNormOne E).comp ((ideleDivConj : IdeleGroup (𝓞 E) E →ₜ* _).toMonoidHom.comp
    (IdeleGroup.ofFiniteIdele (𝓞 E) E))

/-- `scalarFiniteIdeleDivConj E ι y` is the scalar of the finite part of the norm-one idele
`y / conj y`. -/
theorem scalarFiniteIdeleDivConj_apply (y : (FiniteAdeleRing (𝓞 E) E)ˣ) :
    scalarFiniteIdeleDivConj E ι y =
      ofNormOne E (ideleDivConj (IdeleGroup.ofFiniteIdele (𝓞 E) E y)) :=
  (rfl)

/-- `scalarFiniteIdeleDivConj E ι y` is the scalar `y / star y`. -/
@[simp]
theorem coe_scalarFiniteIdeleDivConj (y : (FiniteAdeleRing (𝓞 E) E)ˣ) :
    (scalarFiniteIdeleDivConj E ι y : GL ι 𝔸ᶠ[E]) = GeneralLinearGroup.scalar ι (y / star y) := by
  rw [scalarFiniteIdeleDivConj_apply, coe_ofNormOne, coe_ideleDivConj_ofFiniteIdele,
    IdeleGroup.toFiniteIdele_ofFiniteIdele]

/-- `scalarFiniteIdeleDivConj` is continuous. -/
theorem continuous_scalarFiniteIdeleDivConj : Continuous (scalarFiniteIdeleDivConj E ι) :=
  continuous_ofNormOne.comp ((ideleDivConj : IdeleGroup (𝓞 E) E →ₜ* _).continuous.comp
    (IdeleGroup.continuous_ofFiniteIdele (𝓞 E) E))

/-- At a split place `w`, `scalarFiniteIdeleDivConj` of the local idele `u` placed at `w` is
`ι_w(u)`. -/
theorem scalarFiniteIdeleDivConj_unitsOfAdicCompletion {w : HeightOneSpectrum (𝓞 E)}
    (hw : w.conjPlace ≠ w) (u : (w.adicCompletion E)ˣ) :
    scalarFiniteIdeleDivConj E ι (unitsOfAdicCompletion E w u) =
      ofSplitPlace E ι w hw (GeneralLinearGroup.scalar ι u) := by
  refine Subtype.ext ?_
  rw [coe_scalarFiniteIdeleDivConj, coe_ofSplitPlace, ofAdicCompletionGL_scalar, map_div,
    div_eq_mul_inv]
  congr 2
  refine Units.ext ?_
  simp [star_eq_conjTranspose, GeneralLinearGroup.coe_scalar]

variable (ι) in
/-- The homomorphism `x ↦ x / star x` from `Eˣ` to the scalars of the rational unitary group of the
standard space. -/
noncomputable def scalarRationalDivConj :
    Eˣ →* unitaryGroupOf (FramedHermitianSpace.standard E ι).gram :=
  (unitaryGroupOf.scalarHom _).comp (unitarySubgroupUnitsEquiv.toMonoidHom.comp
    ((MonoidHom.id Eˣ).mulStarInv fun _ _ ↦ Commute.all _ _))

/-- `scalarRationalDivConj ι x` is the scalar `x / star x`. -/
@[simp]
theorem coe_scalarRationalDivConj (x : Eˣ) :
    (scalarRationalDivConj ι x : GL ι E) = GeneralLinearGroup.scalar ι (x / star x) := by
  refine Units.ext ?_
  rw [scalarRationalDivConj, MonoidHom.comp_apply, unitaryGroupOf.val_scalarHom,
    GeneralLinearGroup.coe_scalar]
  simp [div_eq_mul_inv]

/-- The standard space has the trivial frame, so its finite rational embedding maps the matrix
entries into `𝔸_f`. -/
private theorem coe_finiteRationalEmbedding_standard
    (γ : unitaryGroupOf (FramedHermitianSpace.standard E ι).gram) :
    ((FramedHermitianSpace.standard E ι).finiteRationalEmbedding γ : GL ι 𝔸ᶠ[E]) =
      GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) γ := by
  rw [FramedHermitianSpace.coe_finiteRationalEmbedding, FramedHermitianSpace.frame_standard,
    Prod.snd_one, inv_one, one_mul, mul_one]

/-- The standard space has the trivial frame, so its infinite rational embedding maps the matrix
entries into `E_∞`. -/
private theorem coe_infiniteRationalEmbedding_standard
    (γ : unitaryGroupOf (FramedHermitianSpace.standard E ι).gram) :
    ((FramedHermitianSpace.standard E ι).infiniteRationalEmbedding γ :
        GL ι (InfiniteAdeleRing E)) =
      GeneralLinearGroup.map (algebraMap E (InfiniteAdeleRing E)) γ := by
  rw [FramedHermitianSpace.coe_infiniteRationalEmbedding, FramedHermitianSpace.frame_standard,
    Prod.fst_one, inv_one, one_mul, mul_one]

/-- On principal finite ideles, `scalarFiniteIdeleDivConj` is the finite rational embedding of the
scalar `x / star x`. -/
theorem scalarFiniteIdeleDivConj_unitEmbedding (x : Eˣ) :
    scalarFiniteIdeleDivConj E ι (unitEmbedding (𝓞 E) E x) =
      (FramedHermitianSpace.standard E ι).finiteRationalEmbedding (scalarRationalDivConj ι x) := by
  refine Subtype.ext ?_
  rw [coe_scalarFiniteIdeleDivConj, coe_finiteRationalEmbedding_standard, star_unitEmbedding,
    ← map_div, coe_scalarRationalDivConj, GeneralLinearGroup.map_scalar]
  exact congrArg _ (Units.ext (unitEmbedding_apply (𝓞 E) _))

end TauCeti.finiteAdelicUnitaryGroup

namespace TauCeti.CMType

open TauCeti.finiteAdelicUnitaryGroup

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

/-- The determinant of the conjugate of the `τ`-component of the rational point `x / star x`, whose
`e τ`-th power is the weight factor at `τ`, is `Φ_τ(x / star x)⁻¹`. -/
theorem det_unitaryAt_scalarRationalDivConj (Φ : CMType E) (τ : InfinitePlace E) (x : Eˣ) :
    (↑(GeneralLinearGroup.det (GeneralLinearGroup.map (starRingEnd ℂ)
      (Φ.unitaryAt τ 1 ((FramedHermitianSpace.standard E (Fin 1)).infiniteRationalEmbedding
        (scalarRationalDivConj (Fin 1) x)) : GL (Fin 1) ℂ))) : ℂ) =
      (Φ.embedding τ ((x : E) / star (x : E)))⁻¹ := by
  -- the `τ`-component of the scalar `x / star x` has determinant `Φ_τ(x / star x)`
  have hdet : (GeneralLinearGroup.det (Φ.unitaryAt τ 1
      ((FramedHermitianSpace.standard E (Fin 1)).infiniteRationalEmbedding
        (scalarRationalDivConj (Fin 1) x)) : GL (Fin 1) ℂ) : ℂ) =
      Φ.embedding τ ((x : E) / star (x : E)) := by
    rw [GeneralLinearGroup.val_det_apply, CMType.coe_unitaryAt, ← RingHom.mapMatrix_apply,
      ← RingHom.map_det, ← GeneralLinearGroup.val_det_apply, coe_infiniteRationalEmbedding_standard,
      coe_scalarRationalDivConj, GeneralLinearGroup.val_det_map,
      GeneralLinearGroup.det_scalar_of_unique, Φ.infiniteAdeleToComplex_algebraMap,
      Units.val_div_eq_div_val, Units.coe_star]
  -- complex conjugation inverts `Φ_τ(x / star x)`
  rw [GeneralLinearGroup.val_det_map, hdet, map_div₀, map_div₀, inv_div,
    IsCMField.star_eq_complexConj, IsCMField.complexEmbedding_complexConj, Complex.conj_conj]

end TauCeti.CMType
