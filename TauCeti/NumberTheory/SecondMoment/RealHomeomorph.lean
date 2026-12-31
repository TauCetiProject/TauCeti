/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.Bessel.Split
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.GradedBessel.Levi
public import TauCeti.NumberTheory.SecondMoment.Terms
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Basic

/-!
# Archimedean frame homeomorphism and rational identification of a fitting space

Let `S` be filling data over a CM field `E` (`TauCeti.SecondMoment.Filling`), with `ϱ` hyperbolic
planes, definite index set `κ`, prime `N`, and a Bessel system at each infinite place, and let `Φ`
be a CM type of `E`. Let `V` be a framed hermitian space (`TauCeti.FramedHermitianSpace E ε`) of
signs `ε : BesselIndex ϱ κ → ℤˣ` whose Gram matrix is the split form
`splitGram ϱ (middleGram (S.N : E))` — in particular, this holds whenever `V.gram` carries a
grading `Y` of odd string length `2ϱ + 1` and norm `S.N` indexed by `(gradedSplitEquiv κ ϱ).symm`
(`TauCeti.SecondMoment.Filling.gram_eq_splitGram`).

This file builds the rational and archimedean identifications between `V` and `S` used to define
and unfold the Poincaré series of a fitting space:

* `TauCeti.SecondMoment.Filling.ratEquiv`: the group isomorphism from the rational unitary group
  `U(splitGram ϱ (middleGram N))(E)` onto the discrete subgroup `V.rationalPoints` of `G(ε)`.
* `TauCeti.SecondMoment.Filling.realHomeomorph`: given a sign frame `p ∈ GL(BesselIndex ϱ κ, ℂ)`
  with `pᴴ · splitGram ϱ (middleGram 1) · p = diag(ε)`, the homeomorphism
  `G_∞(ε) ≃ₜ ∏_v G₁` sending `g` at each infinite place `v` to `d_v⁻¹ x_v g_v p⁻¹`, where
  `d_v = S.basisScaleGL Φ v` is the archimedean rescaling and `x_v` is the `Φ`-component of the
  archimedean frame `V.frame.1`.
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

/-! ### Gram matrix and rational points of a fitting space -/

/-- If `V.gram` carries a grading `Y` of string length `2ϱ + 1` and norm `S.N` whose index
identification is `(gradedSplitEquiv κ ϱ).symm`, then `V.gram` is the rational split Gram matrix
`splitGram ϱ (middleGram (S.N : E))`. -/
theorem gram_eq_splitGram {c : E} (Y : V.gram.Grading κ (2 * ϱ + 1) (S.N : E) c)
    (hY : Y.indexEquiv = (gradedSplitEquiv κ ϱ).symm) :
    V.gram = splitGram ϱ (middleGram (κ := κ) (S.N : E)) := by
  rw [Y.gram_eq, hY, ← reindex_gradedGram (R := E) (X := κ) ϱ (S.N : E), Matrix.reindex_apply]

/-- The group isomorphism from the rational unitary group of `splitGram ϱ (middleGram (S.N : E))`
onto the discrete subgroup `V.rationalPoints` of `adelicUnitaryGroup E ε`, given by
`V.rationalEmbedding` when `V.gram = splitGram ϱ (middleGram (S.N : E))`. -/
def ratEquiv (hJ : V.gram = splitGram ϱ (middleGram (κ := κ) (S.N : E))) :
    unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E))) ≃* V.rationalPoints :=
  ((MulEquiv.subgroupCongr (congrArg unitaryGroupOf hJ.symm)).trans
    (V.rationalEmbedding.ofInjective V.rationalEmbedding_injective)).trans
    (MulEquiv.subgroupCongr V.rationalPoints_def.symm)

/-- `ratEquiv` embeds a rational isometry via `V.rationalEmbedding`. -/
@[simp]
theorem coe_ratEquiv (hJ : V.gram = splitGram ϱ (middleGram (κ := κ) (S.N : E)))
    (γ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))) :
    (S.ratEquiv V hJ γ : adelicUnitaryGroup E ε) =
      V.rationalEmbedding (MulEquiv.subgroupCongr (congrArg unitaryGroupOf hJ.symm) γ) := by
  simp [ratEquiv]
  rfl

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
  have hstar : (star (V.frame.1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ)
      (InfiniteAdeleRing E))).map (Φ.infiniteAdeleToComplex v) =
      star ((V.frame.1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ)
        (InfiniteAdeleRing E)).map (Φ.infiniteAdeleToComplex v)) := by
    ext i j
    simp [Matrix.star_apply, Φ.infiniteAdeleToComplex_star]
  have hgram : (V.gram.map (algebraMap E (InfiniteAdeleRing E))).map (Φ.infiniteAdeleToComplex v) =
      splitGram ϱ (middleGram (κ := κ) (S.N : ℂ)) := by
    rw [Matrix.map_map, hJ]
    have hcomp : (Φ.infiniteAdeleToComplex v).comp (algebraMap E (InfiniteAdeleRing E)) =
        Φ.embedding v := RingHom.ext (Φ.infiniteAdeleToComplex_algebraMap v)
    rw [show ⇑(Φ.infiniteAdeleToComplex v) ∘ ⇑(algebraMap E (InfiniteAdeleRing E)) =
        ⇑(Φ.embedding v) from congrArg DFunLike.coe hcomp,
      map_splitGram, map_middleGram, map_natCast]
  have hmap := congrArg (Matrix.map · (Φ.infiniteAdeleToComplex v)) V.star_mul_gram_mul_fst
  rw [Matrix.map_mul, Matrix.map_mul, hstar, hgram, Matrix.diagonal_map (map_zero _)] at hmap
  have hval : ((GeneralLinearGroup.map (Φ.infiniteAdeleToComplex v) V.frame.1 :
      GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) =
      (V.frame.1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) (InfiniteAdeleRing E)).map
        (Φ.infiniteAdeleToComplex v) := rfl
  rw [hval]
  simpa only [map_intCast] using hmap

omit [MeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))] in
/-- Inverting a change-of-frame identity `star b * A * b = B` gives
`star b⁻¹ * B * b⁻¹ = A`. -/
private theorem star_inv_mul_eq_of_star_mul {A B : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ}
    {b : GL (BesselIndex ϱ κ) ℂ} (hb : star b.val * A * b.val = B) :
    star (b⁻¹).val * B * (b⁻¹).val = A := by
  have h := conjTranspose_mul_mul_mul_of_star_mul_mul_eq hb (b⁻¹).val (b⁻¹).val
  simpa only [Units.mul_inv, conjTranspose_one, Matrix.one_mul, Matrix.mul_one,
    star_eq_conjTranspose] using h.symm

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
    rw [mem_unitaryGroupOf_iff]
    set d := S.basisScaleGL Φ v
    set x := GeneralLinearGroup.map (Φ.infiniteAdeleToComplex v) V.frame.1
    have hd : star d.val * splitGram ϱ (middleGram (κ := κ) (S.N : ℂ)) * d.val =
        splitGram ϱ (middleGram (κ := κ) (1 : ℂ)) := by
      rw [star_eq_conjTranspose]
      exact S.conjTranspose_basisScaleGL_mul_splitGram_mul Φ v
    calc star ((d⁻¹ * x * p⁻¹).val) * splitGram ϱ (middleGram (1 : ℂ)) * (d⁻¹ * x * p⁻¹).val
        = star (p⁻¹).val * (star x.val *
            (star (d⁻¹).val * splitGram ϱ (middleGram (1 : ℂ)) * (d⁻¹).val) * x.val) *
            (p⁻¹).val := by
            simp only [Units.val_mul, star_mul, mul_assoc]
      _ = splitGram ϱ (middleGram (1 : ℂ)) := by
            rw [star_inv_mul_eq_of_star_mul hd, S.star_frameInfAt_mul_splitGram_mul V Φ hJ v,
              star_inv_mul_eq_of_star_mul hp]⟩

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
      ({ toEquiv := (unitaryGroupOf.frameEquiv hp).symm.toEquiv
         continuous_toFun :=
           (unitaryGroupOf.continuous_frameEquiv (b := p⁻¹)
             (star_inv_mul_eq_of_star_mul hp)).congr fun g ↦ by
             ext : 1
             simp [unitaryGroupOf.coe_frameEquiv]
         continuous_invFun := unitaryGroupOf.continuous_frameEquiv hp } :
        unitaryGroupOf (diagonal fun i ↦ ((ε i : ℤ) : ℂ)) ≃ₜ
          unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ)))).trans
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
archimedean frame and the diagonal rescaling `S.basisScaleGL Φ v` yields `splitInclusion ϱ 1` of
the `v`-component of `a`. -/
private theorem conj_frameInfAt_besselLeviSection (Φ : CMType E) {c : E}
    (Y : V.gram.Grading κ (2 * ϱ + 1) (S.N : E) c)
    (hY : Y.indexEquiv = (gradedSplitEquiv κ ϱ).symm)
    (a : adelicUnitaryGroup E (1 : κ → ℤˣ)) (v : InfinitePlace E) :
    ((S.basisScaleGL Φ v)⁻¹).val *
      ((GeneralLinearGroup.map (Φ.infiniteAdeleToComplex v) V.frame.1).val *
        ((Φ.unitaryAt v ε (adelicUnitaryGroup.infinitePart E ε (V.besselLeviSection Y a)) :
          GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) *
        ((GeneralLinearGroup.map (Φ.infiniteAdeleToComplex v) V.frame.1)⁻¹).val) *
      (S.basisScaleGL Φ v).val =
      ((splitInclusion ϱ (1 : ℂ)
        (unitarySubgroupUnitsEquiv
          (MulEquiv.subgroupCongr (by simp [diagonal_one, unitaryGroupOf_one])
            (Φ.unitaryAt v 1 (adelicUnitaryGroup.infinitePart E 1 a)))) :
        GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) := by
  have hlevi : (V.frame.1.val *
      ((adelicUnitaryGroup.infinitePart E ε (V.besselLeviSection Y a) :
        GL (BesselIndex ϱ κ) (InfiniteAdeleRing E)) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) (InfiniteAdeleRing E)) *
      (V.frame.1⁻¹).val) =
      (fromBlocks
        (((adelicUnitaryGroup.infinitePart E 1 a : GL κ (InfiniteAdeleRing E)) :
          Matrix κ κ (InfiniteAdeleRing E))) 0 0 1).submatrix
        (gradedSplitEquiv κ ϱ).symm (gradedSplitEquiv κ ϱ).symm := by
    have h := congrArg (fun M : Matrix (κ ⊕ Fin (2 * ϱ + 1)) (κ ⊕ Fin (2 * ϱ + 1)) _ ↦
        M.submatrix Y.indexEquiv Y.indexEquiv)
      (congrArg (fun u : unitaryGroupOf _ ↦ (u.val.val : Matrix _ _ _))
        (V.infiniteGradedCoords_besselLeviSection Y a))
    rw [V.coe_infiniteGradedCoords Y, submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id,
      coe_gradedInclusion, coe_unitaryEquivOfEq, hY] at h
    simpa only [adelicUnitaryGroup.coe_infinitePart, Units.val_mul] using h
  have hmap := congrArg (Matrix.map · (Φ.infiniteAdeleToComplex v)) hlevi
  rw [Matrix.map_mul, Matrix.map_mul, ← submatrix_map, fromBlocks_map,
    Matrix.map_zero _ (map_zero _), Matrix.map_zero _ (map_zero _),
    Matrix.map_one _ (map_zero _) (map_one _)] at hmap
  have hmid : (GeneralLinearGroup.map (Φ.infiniteAdeleToComplex v) V.frame.1).val *
      ((Φ.unitaryAt v ε (adelicUnitaryGroup.infinitePart E ε (V.besselLeviSection Y a)) :
        GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) *
      ((GeneralLinearGroup.map (Φ.infiniteAdeleToComplex v) V.frame.1)⁻¹).val =
      (fromBlocks
        (((Φ.unitaryAt v 1 (adelicUnitaryGroup.infinitePart E 1 a) : GL κ ℂ) :
          Matrix κ κ ℂ)) 0 0 1).submatrix
        (gradedSplitEquiv κ ϱ).symm (gradedSplitEquiv κ ϱ).symm := by
    have hval (g : GL (BesselIndex ϱ κ) (InfiniteAdeleRing E)) :
        (GeneralLinearGroup.map (Φ.infiniteAdeleToComplex v) g).val =
          g.val.map (Φ.infiniteAdeleToComplex v) := rfl
    rw [← map_inv (GeneralLinearGroup.map (Φ.infiniteAdeleToComplex v)), hval, hval,
      Φ.coe_unitaryAt, Φ.coe_unitaryAt]
    exact hmap
  rw [hmid, coe_inv_of_coe_eq_diagonal (S.coe_basisScaleGL Φ v), S.coe_basisScaleGL Φ v,
    coe_splitInclusion]
  ext (i | (i | ⟨⟩) | i) (j | (j | ⟨⟩) | j) <;>
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, submatrix_apply,
      gradedSplitEquiv_symm_inl, gradedSplitEquiv_symm_inr_inl_inl,
      gradedSplitEquiv_symm_inr_inl_inr, gradedSplitEquiv_symm_inr_inr,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.one_apply, S.basisScale_inr_inl_inl,
      Pi.inv_apply, mul_zero, zero_mul, one_mul, mul_one, inv_one, Fin.mk.injEq]
  all_goals first
    | rfl
    | (split_ifs <;> first
        | (subst_vars; simp only [mul_one, mul_zero, zero_mul,
            inv_mul_cancel₀ (S.basisScale_ne_zero Φ v _)]; done)
        | (exfalso; grind))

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
    S.realHomeomorph V Φ (S.gram_eq_splitGram V Y hY) hp
        (adelicUnitaryGroup.infinitePart E ε (V.besselLeviSection Y a) * g) v =
      splitInclusion ϱ (1 : ℂ)
          (unitarySubgroupUnitsEquiv
            (MulEquiv.subgroupCongr (by simp [diagonal_one, unitaryGroupOf_one])
              (Φ.unitaryAt v 1 (adelicUnitaryGroup.infinitePart E 1 a)))) *
        S.realHomeomorph V Φ (S.gram_eq_splitGram V Y hY) hp g v := by
  apply unitaryGroupOf.ext
  set d := S.basisScaleGL Φ v
  set x := GeneralLinearGroup.map (Φ.infiniteAdeleToComplex v) V.frame.1
  simp only [Subgroup.coe_mul, coe_realHomeomorph_apply, map_mul, Units.val_mul]
  calc (d⁻¹).val * x.val *
        (((Φ.unitaryAt v ε (adelicUnitaryGroup.infinitePart E ε (V.besselLeviSection Y a)) :
          GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) *
          ((Φ.unitaryAt v ε g : GL (BesselIndex ϱ κ) ℂ) :
            Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)) *
        (p⁻¹).val
      = ((d⁻¹).val *
          (x.val *
            ((Φ.unitaryAt v ε (adelicUnitaryGroup.infinitePart E ε (V.besselLeviSection Y a)) :
              GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) *
            (x⁻¹).val) * d.val) *
        ((d⁻¹).val * x.val *
          ((Φ.unitaryAt v ε g : GL (BesselIndex ϱ κ) ℂ) :
            Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) *
          (p⁻¹).val) := by
          simp [mul_assoc]
    _ = _ := by rw [S.conj_frameInfAt_besselLeviSection V Φ Y hY a v]

end TauCeti.SecondMoment.Filling
