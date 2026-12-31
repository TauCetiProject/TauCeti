/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.GradedBessel.Levi
public import TauCeti.NumberTheory.SecondMoment.Terms
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Algebra.Star.Basic
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.GradedBessel.SplitChar
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Basic

/-!
# Archimedean frame homeomorphism and rational identification of a fitting space

Let `S` be filling data over a CM field `E` (`TauCeti.SecondMoment.Filling`), with `ϱ` hyperbolic
planes, definite index set `κ`, prime `N`, and a Bessel system at each infinite place, and let `Φ`
be a CM type of `E`. Let `V` be a framed hermitian space (`TauCeti.FramedHermitianSpace E ε`) of
signs `ε : BesselIndex ϱ κ → ℤˣ` whose Gram matrix is the split form
`splitGram ϱ (middleGram (S.N : E))` — in particular, this holds whenever `V.gram` carries a
grading `Y` of odd string length `2ϱ + 1` and norm `S.N` indexed by `(gradedSplitEquiv κ ϱ).symm`
(`Matrix.Grading.eq_splitGram`).

This file builds the rational and archimedean identifications between `V` and `S` used to define
and unfold the Poincaré series of a fitting space:

* `TauCeti.SecondMoment.Filling.ratEquiv`: the group isomorphism from the rational unitary group
  `U(splitGram ϱ (middleGram N))(E)` onto the discrete subgroup `V.rationalPoints` of `G(ε)`.
* `TauCeti.SecondMoment.Filling.realHomeomorph`: given a sign frame `p ∈ GL(BesselIndex ϱ κ, ℂ)`
  with `pᴴ · splitGram ϱ (middleGram 1) · p = diag(ε)`, the homeomorphism
  `G_∞(ε) ≃ₜ ∏_v G₁` sending `g` at each infinite place `v` to `d_v⁻¹ x_v g_v p⁻¹`, where
  `d_v = S.basisScaleGL Φ v` is the archimedean rescaling and `x_v` is the `Φ`-component of the
  archimedean frame `V.frame.1`.
  Its inverse is described by `TauCeti.SecondMoment.Filling.coe_unitaryAt_realHomeomorph_symm`.
* `TauCeti.SecondMoment.Filling.realHomeomorph_mul_right`: right translation by `z ∈ G_∞(ε)` acts
  on `realHomeomorph` by right multiplication by `(unitaryGroupOf.frameEquiv hp).symm (z_v)`.
* `TauCeti.SecondMoment.Filling.realHomeomorph_ratEquiv_mul`: left translation by the
  archimedean part of `S.ratEquiv V hJ γ` acts on `realHomeomorph` by left multiplication by
  `S.ratToInf Φ γ`.
* `TauCeti.SecondMoment.Filling.measurePreserving_realHomeomorph`: `realHomeomorph` preserves
  product Haar measures when `(unitaryGroupOf.frameEquiv hp).symm` carries the local measure on
  `U(diag ε)(ℂ)` to a left-invariant measure on `G₁`.
* `TauCeti.SecondMoment.Filling.integral_prod_mul_besselFn`: right convolution of the global
  Bessel function `S.besselFn (realHomeomorph ·) i` against a product kernel `∏_v k_v` reproduces
  it whenever each local kernel `k_v` reproduces `(S.besselSystem v).full`.
* `TauCeti.SecondMoment.Filling.realHomeomorph_besselLeviSection_mul`: for a standardly indexed
  grading `Y` of `V`, left translation by the infinite part of the Levi section
  `V.besselLeviSection Y a` acts on `realHomeomorph` by left multiplication by
  `splitInclusion ϱ 1 (a_v)` at each infinite place `v`.

## References

* Adapted from `New.Filling.Fits.J_eq_ratGram`, `New.Filling.Fits.ratEquiv`,
  `New.Filling.Fits.gram_map_evalInf_point`, `New.Filling.Fits.realHomeomorph`,
  `New.Filling.Fits.realHomeomorph_mul`, `New.Filling.Fits.measurePreserving_realHomeomorph`,
  `New.Filling.Fits.integral_typeKernel_mul_besselFn`, and `New.Filling.Fits.adelicToInf_inclX` in
  `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC),
  revision `72fead102f663d5c7a407964a13dc0cf9d977207`, file
  `grh/src/New/Spanning/Unfolding/PoincareSeries.lean`.
-/

public section
noncomputable section

open Matrix MeasureTheory NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing

namespace TauCeti.SecondMoment.Filling

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ϱ : ℕ}
  {κ : Type*} [Fintype κ] [DecidableEq κ]
  [MeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))]
  {μ μq : Measure (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))}
  (S : Filling E ϱ κ μ μq) {ε : BesselIndex ϱ κ → ℤˣ} (V : FramedHermitianSpace E ε)

/-! ### Rational points of a fitting space -/

/-- The group isomorphism from the rational unitary group of `splitGram ϱ (middleGram (S.N : E))`
onto the discrete subgroup `V.rationalPoints` of `adelicUnitaryGroup E ε`, given by
`V.rationalEmbedding` when `V.gram = splitGram ϱ (middleGram (S.N : E))`. -/
def ratEquiv (hJ : V.gram = splitGram ϱ (middleGram (κ := κ) (S.N : E))) :
    unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E))) ≃* V.rationalPoints :=
  (MulEquiv.subgroupCongr (congrArg unitaryGroupOf hJ.symm)).trans V.rationalPointsEquiv

/-- `ratEquiv` embeds a rational isometry via `V.rationalEmbedding`. -/
@[simp]
theorem coe_ratEquiv (hJ : V.gram = splitGram ϱ (middleGram (κ := κ) (S.N : E)))
    (γ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))) :
    (S.ratEquiv V hJ γ : adelicUnitaryGroup E ε) =
      V.rationalEmbedding (MulEquiv.subgroupCongr (congrArg unitaryGroupOf hJ.symm) γ) := by
  rw [ratEquiv, MulEquiv.trans_apply, V.coe_rationalPointsEquiv]

/-! ### Archimedean frame equation and `realHomeomorph` -/

/-- At each infinite place `v` read through a CM type `Φ`, the archimedean frame component
`x_v = GeneralLinearGroup.map (Φ.infiniteAdeleToComplex v) V.frame.1` pulls the split form
`splitGram ϱ (middleGram (S.N : ℂ))` back to `diag(ε)`. -/
private theorem star_frameInfAt_mul_splitGram_mul (Φ : CMType E)
    (hJ : V.gram = splitGram ϱ (middleGram (κ := κ) (S.N : E))) (v : InfinitePlace E) :
    star ((GeneralLinearGroup.map (Φ.infiniteAdeleToComplex v) V.frame.1 :
        GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) *
      splitGram ϱ (middleGram (κ := κ) (S.N : ℂ)) *
      ((GeneralLinearGroup.map (Φ.infiniteAdeleToComplex v) V.frame.1 :
        GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) =
      diagonal fun i ↦ ((ε i : ℤ) : ℂ) := by
  have h := V.map_star_mul_gram_mul_fst_cmType Φ v
  rwa [hJ, map_splitGram, map_middleGram, map_natCast, ← GeneralLinearGroup.val_map_apply] at h

/-- The left-translation factor `d_v⁻¹ x_v p⁻¹` in `G₁` at an infinite place `v`, where
`d_v = S.basisScaleGL Φ v`, `x_v` is the `Φ`-component of `V.frame.1`, and `p` is a sign frame
carrying `splitGram ϱ (middleGram 1)` to `diag(ε)`. -/
private def realFrameShift (Φ : CMType E)
    (hJ : V.gram = splitGram ϱ (middleGram (κ := κ) (S.N : E)))
    {p : GL (BesselIndex ϱ κ) ℂ}
    (hp : star (p : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) *
      splitGram ϱ (middleGram (κ := κ) (1 : ℂ)) * p =
      diagonal fun i ↦ ((ε i : ℤ) : ℂ))
    (v : InfinitePlace E) :
    unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))) :=
  ⟨(S.basisScaleGL Φ v)⁻¹ * GeneralLinearGroup.map (Φ.infiniteAdeleToComplex v) V.frame.1 * p⁻¹, by
    have hd : star (S.basisScaleGL Φ v).val * splitGram ϱ (middleGram (κ := κ) (S.N : ℂ)) *
        (S.basisScaleGL Φ v).val = splitGram ϱ (middleGram (κ := κ) (1 : ℂ)) :=
      S.conjTranspose_basisScaleGL_mul_splitGram_mul Φ v
    -- `x_v p⁻¹` and `d_v` both pull the form of norm `S.N` back to the form of norm `1`.
    have hxp := Units.star_mul_inv_mul_eq_of_star_mul_mul_eq
      (S.star_frameInfAt_mul_splitGram_mul V Φ hJ v) hp
    simpa [mul_assoc] using inv_mul_mul_mem_unitaryGroupOf hd
      (mem_unitaryGroupOf_iff.2 (Units.star_mul_inv_mul_eq_of_star_mul_mul_eq hxp hd))⟩

/-- The homeomorphism `G_∞(ε) ≃ₜ ∏_v G₁` attached to a space `V` with Gram matrix
`splitGram ϱ (middleGram (S.N : E))`, a CM type `Φ`, and a sign frame `p` with
`pᴴ · splitGram ϱ (middleGram 1) · p = diag(ε)`. At each infinite place `v`, it sends `g` to
`d_v⁻¹ x_v g_v p⁻¹`, where `d_v = S.basisScaleGL Φ v`, `x_v` is the `Φ`-component of `V.frame.1`,
and `g_v = Φ.unitaryAt v ε g`. -/
def realHomeomorph (Φ : CMType E)
    (hJ : V.gram = splitGram ϱ (middleGram (κ := κ) (S.N : E)))
    {p : GL (BesselIndex ϱ κ) ℂ}
    (hp : star (p : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) *
      splitGram ϱ (middleGram (κ := κ) (1 : ℂ)) * p =
      diagonal fun i ↦ ((ε i : ℤ) : ℂ)) :
    infiniteAdelicUnitaryGroup E ε ≃ₜ
      (InfinitePlace E → unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ)))) :=
  (Φ.placeEquiv ε).toHomeomorph.trans <|
    Homeomorph.piCongrRight fun v ↦
      (unitaryGroupOf.frameContinuousMulEquiv hp).symm.toHomeomorph.trans
        (Homeomorph.mulLeft (S.realFrameShift V Φ hJ hp v))

/-- The matrix of `S.realHomeomorph V Φ hJ hp g v` in `GL_r(ℂ)` is `d_v⁻¹ * x_v * g_v * p⁻¹`. -/
@[simp]
theorem coe_realHomeomorph_apply (Φ : CMType E)
    (hJ : V.gram = splitGram ϱ (middleGram (κ := κ) (S.N : E)))
    {p : GL (BesselIndex ϱ κ) ℂ}
    (hp : star (p : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) *
      splitGram ϱ (middleGram (κ := κ) (1 : ℂ)) * p =
      diagonal fun i ↦ ((ε i : ℤ) : ℂ))
    (g : infiniteAdelicUnitaryGroup E ε) (v : InfinitePlace E) :
    (S.realHomeomorph V Φ hJ hp g v : GL (BesselIndex ϱ κ) ℂ) =
      (S.basisScaleGL Φ v)⁻¹ *
        GeneralLinearGroup.map (Φ.infiniteAdeleToComplex v) V.frame.1 *
        (Φ.unitaryAt v ε g : GL (BesselIndex ϱ κ) ℂ) * p⁻¹ := by
  simp [realHomeomorph, realFrameShift, mul_assoc]

/-- The component at `v` of the point of `G_∞(ε)` with image `y` under `realHomeomorph` is
`x_v⁻¹ * d_v * y_v * p`. -/
@[simp]
theorem coe_unitaryAt_realHomeomorph_symm (Φ : CMType E)
    (hJ : V.gram = splitGram ϱ (middleGram (κ := κ) (S.N : E)))
    {p : GL (BesselIndex ϱ κ) ℂ}
    (hp : star (p : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) *
      splitGram ϱ (middleGram (κ := κ) (1 : ℂ)) * p =
      diagonal fun i ↦ ((ε i : ℤ) : ℂ))
    (y : InfinitePlace E → unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))
    (v : InfinitePlace E) :
    (Φ.unitaryAt v ε ((S.realHomeomorph V Φ hJ hp).symm y) : GL (BesselIndex ϱ κ) ℂ) =
      (GeneralLinearGroup.map (Φ.infiniteAdeleToComplex v) V.frame.1)⁻¹ *
        S.basisScaleGL Φ v * (y v : GL (BesselIndex ϱ κ) ℂ) * p := by
  have h := S.coe_realHomeomorph_apply V Φ hJ hp ((S.realHomeomorph V Φ hJ hp).symm y) v
  rw [Homeomorph.apply_symm_apply] at h
  simp [h, mul_assoc]

/-- Right translation in `G_∞(ε)` acts on `realHomeomorph` by right multiplication by
`(unitaryGroupOf.frameEquiv hp).symm (Φ.unitaryAt v ε z)` at each infinite place `v`. -/
theorem realHomeomorph_mul_right (Φ : CMType E)
    (hJ : V.gram = splitGram ϱ (middleGram (κ := κ) (S.N : E)))
    {p : GL (BesselIndex ϱ κ) ℂ}
    (hp : star (p : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) *
      splitGram ϱ (middleGram (κ := κ) (1 : ℂ)) * p =
      diagonal fun i ↦ ((ε i : ℤ) : ℂ))
    (g z : infiniteAdelicUnitaryGroup E ε) (v : InfinitePlace E) :
    S.realHomeomorph V Φ hJ hp (g * z) v =
      S.realHomeomorph V Φ hJ hp g v *
        (unitaryGroupOf.frameEquiv hp).symm (Φ.unitaryAt v ε z) := by
  ext : 1
  simp [coe_realHomeomorph_apply, unitaryGroupOf.coe_frameEquiv_symm, mul_assoc]

/-- Left translation by the archimedean part of `S.ratEquiv V hJ γ` acts on `realHomeomorph` by
left multiplication by `S.ratToInf Φ γ`. -/
theorem realHomeomorph_ratEquiv_mul (Φ : CMType E)
    (hJ : V.gram = splitGram ϱ (middleGram (κ := κ) (S.N : E)))
    {p : GL (BesselIndex ϱ κ) ℂ}
    (hp : star (p : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) *
      splitGram ϱ (middleGram (κ := κ) (1 : ℂ)) * p =
      diagonal fun i ↦ ((ε i : ℤ) : ℂ))
    (γ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E))))
    (g : infiniteAdelicUnitaryGroup E ε) :
    S.realHomeomorph V Φ hJ hp
        (adelicUnitaryGroup.infinitePart E ε (S.ratEquiv V hJ γ) * g) =
      S.ratToInf Φ γ * S.realHomeomorph V Φ hJ hp g := by
  rw [coe_ratEquiv, FramedHermitianSpace.infinitePart_rationalEmbedding]
  funext v
  ext : 1
  have hcomp : (Φ.unitaryAt v ε (V.infiniteRationalEmbedding
      (MulEquiv.subgroupCongr (congrArg unitaryGroupOf hJ.symm) γ)) :
      GL (BesselIndex ϱ κ) ℂ) =
      (GeneralLinearGroup.map (Φ.infiniteAdeleToComplex v) V.frame.1)⁻¹ *
        GeneralLinearGroup.map (Φ.embedding v) (γ : GL (BesselIndex ϱ κ) E) *
        GeneralLinearGroup.map (Φ.infiniteAdeleToComplex v) V.frame.1 := by
    apply Units.ext
    rw [Φ.coe_unitaryAt]
    simp only [FramedHermitianSpace.coe_infiniteRationalEmbedding, Units.val_mul, Matrix.map_mul]
    congr 1
    congr 1
    exact Matrix.ext fun i j ↦ by simp [Φ.infiniteAdeleToComplex_algebraMap]
  simp only [Pi.mul_apply, Subgroup.coe_mul, coe_realHomeomorph_apply, S.coe_ratToInf_apply,
    map_mul, hcomp, mul_assoc, mul_inv_cancel_left]

/-! ### Measure preservation and convolution of the global Bessel function -/

/-- `realHomeomorph` preserves product Haar measures: if `ν` on `G_∞(ε)` is carried by
`Φ.placeEquiv ε` to `Measure.pi (fun _ ↦ μU)`, and `(unitaryGroupOf.frameEquiv hp).symm` carries
`μU` to a left-invariant measure `μG₁` on `G₁`, then `realHomeomorph` carries `ν` to
`Measure.pi (fun _ ↦ μG₁)`. -/
theorem measurePreserving_realHomeomorph (Φ : CMType E)
    (hJ : V.gram = splitGram ϱ (middleGram (κ := κ) (S.N : E)))
    {p : GL (BesselIndex ϱ κ) ℂ}
    (hp : star (p : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) *
      splitGram ϱ (middleGram (κ := κ) (1 : ℂ)) * p =
      diagonal fun i ↦ ((ε i : ℤ) : ℂ))
    [MeasurableSpace (infiniteAdelicUnitaryGroup E ε)]
    [MeasurableSpace (unitaryGroupOf (diagonal fun i ↦ ((ε i : ℤ) : ℂ)))]
    [BorelSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))]
    {ν : Measure (infiniteAdelicUnitaryGroup E ε)}
    {μU : Measure (unitaryGroupOf (diagonal fun i ↦ ((ε i : ℤ) : ℂ)))}
    {μG₁ : Measure (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))}
    [SigmaFinite μG₁] [μG₁.IsMulLeftInvariant]
    (hν : MeasurePreserving (Φ.placeEquiv ε) ν (Measure.pi fun _ : InfinitePlace E ↦ μU))
    (hframe : MeasurePreserving (unitaryGroupOf.frameEquiv hp).symm μU μG₁) :
    MeasurePreserving (S.realHomeomorph V Φ hJ hp) ν
      (Measure.pi fun _ : InfinitePlace E ↦ μG₁) := by
  have hpi : MeasurePreserving
      (fun f : InfinitePlace E → unitaryGroupOf (diagonal fun i ↦ ((ε i : ℤ) : ℂ)) ↦
        fun v ↦ S.realFrameShift V Φ hJ hp v * (unitaryGroupOf.frameEquiv hp).symm (f v))
      (Measure.pi fun _ : InfinitePlace E ↦ μU)
      (Measure.pi fun _ : InfinitePlace E ↦ μG₁) :=
    measurePreserving_pi _ _ fun v ↦ (measurePreserving_mul_left μG₁ _).comp hframe
  have hfun : (S.realHomeomorph V Φ hJ hp : infiniteAdelicUnitaryGroup E ε → _) =
      (fun f : InfinitePlace E → unitaryGroupOf (diagonal fun i ↦ ((ε i : ℤ) : ℂ)) ↦
        fun v ↦ S.realFrameShift V Φ hJ hp v * (unitaryGroupOf.frameEquiv hp).symm (f v)) ∘
        ⇑(Φ.placeEquiv ε) := by
    funext g v
    ext : 1
    simp [coe_realHomeomorph_apply, realFrameShift, unitaryGroupOf.coe_frameEquiv_symm, mul_assoc]
  rw [hfun]
  exact hpi.comp hν

/-- **Right convolution of the global Bessel function with a product kernel.** If `ν` on `G_∞(ε)`
is carried by `Φ.placeEquiv ε` to `Measure.pi (fun _ ↦ μU)`, and at each infinite place `v` right
convolution against a local kernel `k v` fixes `(S.besselSystem v).full`, then right convolution
against `z ↦ ∏ v, k v (Φ.unitaryAt v ε z)` fixes `S.besselFn (S.realHomeomorph V Φ hJ hp ·) i`. -/
theorem integral_prod_mul_besselFn (Φ : CMType E)
    (hJ : V.gram = splitGram ϱ (middleGram (κ := κ) (S.N : E)))
    {p : GL (BesselIndex ϱ κ) ℂ}
    (hp : star (p : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) *
      splitGram ϱ (middleGram (κ := κ) (1 : ℂ)) * p =
      diagonal fun i ↦ ((ε i : ℤ) : ℂ))
    [MeasurableSpace (infiniteAdelicUnitaryGroup E ε)]
    [BorelSpace (infiniteAdelicUnitaryGroup E ε)]
    [MeasurableSpace (unitaryGroupOf (diagonal fun i ↦ ((ε i : ℤ) : ℂ)))]
    [BorelSpace (unitaryGroupOf (diagonal fun i ↦ ((ε i : ℤ) : ℂ)))]
    {ν : Measure (infiniteAdelicUnitaryGroup E ε)}
    {μU : Measure (unitaryGroupOf (diagonal fun i ↦ ((ε i : ℤ) : ℂ)))}
    [SigmaFinite μU]
    (hν : MeasurePreserving (Φ.placeEquiv ε) ν (Measure.pi fun _ : InfinitePlace E ↦ μU))
    (k : InfinitePlace E → unitaryGroupOf (diagonal fun i ↦ ((ε i : ℤ) : ℂ)) → ℂ)
    (hk : ∀ v y i,
      ∫ z, k v z * (S.besselSystem v).full (y * (unitaryGroupOf.frameEquiv hp).symm z) i ∂μU =
        (S.besselSystem v).full y i)
    (x : infiniteAdelicUnitaryGroup E ε) (i : S.BesselCoord) :
    ∫ z, (∏ v, k v (Φ.unitaryAt v ε z)) *
        besselFn (S.realHomeomorph V Φ hJ hp (x * z)) i ∂ν =
      besselFn (S.realHomeomorph V Φ hJ hp x) i := by
  let F (v : InfinitePlace E) (z : unitaryGroupOf (diagonal fun i ↦ ((ε i : ℤ) : ℂ))) : ℂ :=
    k v z * (S.besselSystem v).full
      (S.realHomeomorph V Φ hJ hp x v * (unitaryGroupOf.frameEquiv hp).symm z) (i v)
  have hfn : (fun z ↦ (∏ v, k v (Φ.unitaryAt v ε z)) *
        besselFn (S.realHomeomorph V Φ hJ hp (x * z)) i) =
      fun z ↦ ∏ v, F v (Φ.placeEquiv ε z v) := by
    funext z
    simp only [F, besselFn_apply, S.realHomeomorph_mul_right, CMType.placeEquiv_apply,
      Finset.prod_mul_distrib]
  rw [hfn, hν.integral_comp (Φ.placeEquiv ε).toHomeomorph.measurableEmbedding
      (fun y ↦ ∏ v, F v (y v)),
    integral_fintype_prod_eq_prod (μ := fun _ : InfinitePlace E ↦ μU) F, besselFn_apply]
  exact Finset.prod_congr rfl fun v _ ↦ hk v (S.realHomeomorph V Φ hJ hp x v) (i v)

/-! ### Compatibility with the graded Levi section -/

/-- At an infinite place `v`, conjugating the `Φ`-component of `V.besselLeviSection Y a` by the
archimedean frame yields `splitInclusion ϱ S.N` of the `v`-component of `a`. -/
private theorem conj_frameInfAt_besselLeviSection (Φ : CMType E) {c : E}
    (Y : V.gram.Grading κ (2 * ϱ + 1) (S.N : E) c)
    (hY : Y.indexEquiv = (gradedSplitEquiv κ ϱ).symm)
    (a : adelicUnitaryGroup E (1 : κ → ℤˣ)) (v : InfinitePlace E) :
    GeneralLinearGroup.map (Φ.infiniteAdeleToComplex v) V.frame.1 *
        (Φ.unitaryAt v ε (adelicUnitaryGroup.infinitePart E ε (V.besselLeviSection Y a)) :
          GL (BesselIndex ϱ κ) ℂ) *
        (GeneralLinearGroup.map (Φ.infiniteAdeleToComplex v) V.frame.1)⁻¹ =
      (splitInclusion ϱ (S.N : ℂ)
        (unitaryEquivOfEq (by simp [diagonal_one, unitaryGroupOf_one])
          (Φ.unitaryAt v 1 (adelicUnitaryGroup.infinitePart E 1 a))) :
        GL (BesselIndex ϱ κ) ℂ) := by
  -- The split-form coordinates of the Levi section over `E_∞`, as matrices.
  have h := congrArg (fun u : unitaryGroupOf _ ↦ u.val.val)
    (V.infiniteSplitCoords_besselLeviSection Y a)
  simp only [V.infiniteSplitCoords_apply, Matrix.Grading.coe_unitaryGroupEquiv_symm,
    splitGramGrading_indexEquiv, V.coe_infiniteGradedCoords, hY, submatrix_submatrix,
    Equiv.symm_comp_self, submatrix_id_id, coe_splitInclusion, coe_unitaryEquivOfEq] at h
  -- Read them in `ℂ` through `Φ`.
  apply Units.ext
  have h' := congrArg (Matrix.map · (Φ.infiniteAdeleToComplex v)) h
  simp only [fromBlocks_map, Matrix.map_zero _ (map_zero _),
    Matrix.map_one _ (map_zero _) (map_one _), ← adelicUnitaryGroup.coe_infinitePart,
    Units.val_mul, Matrix.map_mul] at h'
  rw [← map_inv]
  simp only [Units.val_mul, GeneralLinearGroup.val_map_apply, Φ.coe_unitaryAt, coe_splitInclusion,
    coe_unitaryEquivOfEq]
  exact h'

/-- The rescaling `S.basisScaleGL Φ v` fixes the `κ`-block, so it conjugates `splitInclusion ϱ S.N`
to `splitInclusion ϱ 1`. -/
private theorem basisScaleGL_conj_splitInclusion (Φ : CMType E) (v : InfinitePlace E)
    (h : unitaryGroup κ ℂ) :
    (S.basisScaleGL Φ v)⁻¹ * (splitInclusion ϱ (S.N : ℂ) h : GL (BesselIndex ϱ κ) ℂ) *
        S.basisScaleGL Φ v =
      (splitInclusion ϱ (1 : ℂ) h : GL (BesselIndex ϱ κ) ℂ) := by
  rw [mul_assoc, inv_mul_eq_iff_eq_mul]
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, coe_splitInclusion, coe_splitInclusion, S.coe_basisScaleGL]
  -- After `simp`, only the isotropic blocks remain, where both sides vanish unless `i = j`.
  ext (i | (i | ⟨⟩) | i) (j | (j | ⟨⟩) | j) <;> simp [Matrix.one_apply] <;> grind

/-- For a standardly indexed grading `Y` of `V` (`Y.indexEquiv = (gradedSplitEquiv κ ϱ).symm`),
left translation by the infinite part of the Levi section `V.besselLeviSection Y a` acts on
`realHomeomorph` at each infinite place `v` by left multiplication by `splitInclusion ϱ 1 (a_v)`,
because the diagonal rescaling `S.basisScaleGL Φ v` is the identity on the `κ`-block. -/
theorem realHomeomorph_besselLeviSection_mul (Φ : CMType E) {c : E}
    (Y : V.gram.Grading κ (2 * ϱ + 1) (S.N : E) c)
    (hY : Y.indexEquiv = (gradedSplitEquiv κ ϱ).symm)
    {p : GL (BesselIndex ϱ κ) ℂ}
    (hp : star (p : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) *
      splitGram ϱ (middleGram (κ := κ) (1 : ℂ)) * p =
      diagonal fun i ↦ ((ε i : ℤ) : ℂ))
    (a : adelicUnitaryGroup E (1 : κ → ℤˣ)) (g : infiniteAdelicUnitaryGroup E ε)
    (v : InfinitePlace E) :
    S.realHomeomorph V Φ (Y.eq_splitGram hY) hp
        (adelicUnitaryGroup.infinitePart E ε (V.besselLeviSection Y a) * g) v =
      splitInclusion ϱ (1 : ℂ)
          (unitaryEquivOfEq (by simp [diagonal_one, unitaryGroupOf_one])
            (Φ.unitaryAt v 1 (adelicUnitaryGroup.infinitePart E 1 a))) *
        S.realHomeomorph V Φ (Y.eq_splitGram hY) hp g v := by
  apply Subtype.ext
  rw [Subgroup.coe_mul, ← S.basisScaleGL_conj_splitInclusion Φ v,
    ← S.conj_frameInfAt_besselLeviSection V Φ Y hY a v]
  simp only [coe_realHomeomorph_apply, map_mul, Subgroup.coe_mul, mul_assoc,
    mul_inv_cancel_left, inv_mul_cancel_left]

end TauCeti.SecondMoment.Filling
