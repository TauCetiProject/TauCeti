/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup
public import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Pi
public import TauCeti.NumberTheory.SecondMoment.Scales
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup

/-!
# The standard-basis unitary group of filling data and its archimedean maps

Fix filling data `S` over a CM field `E` (`TauCeti.SecondMoment.Filling`), with `ϱ` hyperbolic
planes, definite index set `κ`, prime `N`, and a CM type `Φ`.

In the standard basis, the split Hermitian form of the ambient space `V` has Gram matrix
`splitGram ϱ (middleGram N)`, with middle block `diag(1_κ, -N)` on `X₀ ⊕ E z`. For any star
ring `R`, `S.unitaryGroup R` is the unitary group `unitaryGroupOf` of this Gram matrix over `R`.

Diagonal embedding of `E` into the infinite adeles `InfiniteAdeleRing E` and finite adeles `𝔸ᶠ[E]`
gives `S.infiniteRationalEmbedding` and `S.finiteRationalEmbedding`. At each infinite place `v`,
evaluating through `Φ.infiniteAdeleToComplex v` and conjugating by the diagonal normalisation
`S.basisScaleGL Φ v`
(`TauCeti.SecondMoment.Filling.conjTranspose_basisScaleGL_mul_splitGram_mul`) identifies the
topological group `S.unitaryGroup (InfiniteAdeleRing E)` with the product `∏_v G₁` of copies of the
normalised split group `G₁ = U(splitGram ϱ (middleGram 1))` (`S.infiniteAdelicEquiv Φ`). Composing
with `S.infiniteRationalEmbedding` gives the archimedean embedding
`S.archimedeanRationalEmbedding Φ : S.unitaryGroup E →* ∏_v G₁`.

Conjugating a rational element `γ ∈ S.unitaryGroup E` by `S.basisScaleGL Φ v` scales the `(a, b)`
entry of its frame Gram matrix by `κ_v^{ϱ - a} κ_v^{ϱ - b} / N`, and scales every principal
submatrix determinant on frame indices `e` by `∏ a, S.frameScaleSq v (e a)`.

## Main definitions

* `TauCeti.SecondMoment.Filling.unitaryGroup`: the unitary group of `splitGram ϱ (middleGram N)`
  over a star ring `R`.
* `TauCeti.SecondMoment.Filling.infiniteRationalEmbedding`, `finiteRationalEmbedding`: diagonal
  embeddings of rational points into infinite-adelic and finite-adelic points.
* `TauCeti.SecondMoment.Filling.infiniteAdelicEquiv`: isomorphism of topological groups from
  `S.unitaryGroup (InfiniteAdeleRing E)` to `∏_v G₁` via `Φ` and `basisScaleGL`.
* `TauCeti.SecondMoment.Filling.archimedeanRationalEmbedding`: embedding of rational points into
  `∏_v G₁`.

## Main results

* `TauCeti.SecondMoment.Filling.coe_infiniteRationalEmbedding_apply`,
  `coe_finiteRationalEmbedding_apply`, `coe_infiniteAdelicEquiv_apply`,
  `infiniteAdeleToComplex_coe_infiniteAdelicEquiv_symm_apply`,
  `coe_archimedeanRationalEmbedding_apply`: entrywise formulas for the homomorphisms and the
  inverse of `infiniteAdelicEquiv`.
* `TauCeti.SecondMoment.Filling.coe_archimedeanRationalEmbedding`: the matrix at `v` is the
  conjugate by `basisScaleGL` of the image under `Φ.embedding v`.
* `TauCeti.SecondMoment.Filling.infiniteRationalEmbedding_injective`,
  `finiteRationalEmbedding_injective`, `archimedeanRationalEmbedding_injective`: injectivity on
  rational points.
* `TauCeti.SecondMoment.Filling.frameGram_archimedeanRationalEmbedding`: scaling of the frame Gram
  matrix entries at an infinite place.
* `TauCeti.SecondMoment.Filling.det_submatrix_frameGram_archimedeanRationalEmbedding`: scaling of
  principal minors of the frame Gram matrix by `frameScaleSq`.

## References

* Adapted from `New.Filling.G`, `New.Filling.ratToAdelic`, `New.Filling.adelicToInf`,
  `New.Filling.ratToInf`, `New.Filling.adelicToInf_apply`, `New.Filling.ratToInf_apply`,
  `New.Filling.realFrameGram_ratToInf` and `New.Filling.det_submatrix_realFrameGram_ratToInf` in
  `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC),
  revision `72fead102f663d5c7a407964a13dc0cf9d977207`, file
  `grh/src/New/Spanning/Unfolding/Setup.lean`.
-/

public section

open Matrix MeasureTheory NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing

namespace TauCeti.SecondMoment.Filling

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ϱ : ℕ}
  {κ : Type*} [Fintype κ] [DecidableEq κ]
  [MeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))]
  {μ μq : Measure (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))}
  (S : Filling E ϱ κ μ μq)

/-- The **unitary group** of filling data `S` over a star ring `R`, in the standard
basis: `unitaryGroupOf (splitGram ϱ (middleGram (S.N : R)))`. -/
abbrev unitaryGroup (R : Type*) [Ring R] [StarRing R] :
    Subgroup (GL (BesselIndex ϱ κ) R) :=
  unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : R)))

private theorem map_splitGram_middleGram {R R' : Type*} [Ring R] [Ring R'] (f : R →+* R') :
    (splitGram ϱ (middleGram (κ := κ) (S.N : R))).map f =
      splitGram ϱ (middleGram (κ := κ) (S.N : R')) := by
  rw [map_splitGram, map_middleGram, map_natCast]

/-- The diagonal embedding of the rational points `S.unitaryGroup E` into the infinite-adelic
points `S.unitaryGroup (InfiniteAdeleRing E)`. -/
noncomputable def infiniteRationalEmbedding :
    S.unitaryGroup E →* S.unitaryGroup (InfiniteAdeleRing E) :=
  unitaryGroupOf.mapOfEq
    (fun x ↦ by rw [star_eq_complexConj, InfiniteAdeleRing.algebraMap_complexConj])
    (S.map_splitGram_middleGram (algebraMap E (InfiniteAdeleRing E)))

/-- Entrywise formula for `TauCeti.SecondMoment.Filling.infiniteRationalEmbedding`. -/
@[simp]
theorem coe_infiniteRationalEmbedding_apply (γ : S.unitaryGroup E) (i j : BesselIndex ϱ κ) :
    (((S.infiniteRationalEmbedding γ : GL (BesselIndex ϱ κ) (InfiniteAdeleRing E)) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) (InfiniteAdeleRing E)) i j) =
      algebraMap E (InfiniteAdeleRing E) (((γ : GL (BesselIndex ϱ κ) E) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) E) i j) := by
  rw [infiniteRationalEmbedding, unitaryGroupOf.coe_mapOfEq, GeneralLinearGroup.val_map_apply,
    Matrix.map_apply]

/-- The diagonal embedding `S.infiniteRationalEmbedding` is injective. -/
theorem infiniteRationalEmbedding_injective : Function.Injective S.infiniteRationalEmbedding :=
  unitaryGroupOf.mapOfEq_injective _ _ (algebraMap E (InfiniteAdeleRing E)).injective

/-- The diagonal embedding of the rational points `S.unitaryGroup E` into the finite-adelic points
`S.unitaryGroup 𝔸ᶠ[E]`. -/
noncomputable def finiteRationalEmbedding : S.unitaryGroup E →* S.unitaryGroup 𝔸ᶠ[E] :=
  unitaryGroupOf.mapOfEq
    (fun x ↦ by rw [star_eq_complexConj, IsDedekindDomain.FiniteAdeleRing.algebraMap_complexConj])
    (S.map_splitGram_middleGram (algebraMap E 𝔸ᶠ[E]))

/-- Entrywise formula for `TauCeti.SecondMoment.Filling.finiteRationalEmbedding`. -/
@[simp]
theorem coe_finiteRationalEmbedding_apply (γ : S.unitaryGroup E) (i j : BesselIndex ϱ κ) :
    (((S.finiteRationalEmbedding γ : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]) i j) =
      algebraMap E 𝔸ᶠ[E] (((γ : GL (BesselIndex ϱ κ) E) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) E) i j) := by
  rw [finiteRationalEmbedding, unitaryGroupOf.coe_mapOfEq, GeneralLinearGroup.val_map_apply,
    Matrix.map_apply]

/-- The diagonal embedding `S.finiteRationalEmbedding` is injective. -/
theorem finiteRationalEmbedding_injective : Function.Injective S.finiteRationalEmbedding :=
  unitaryGroupOf.mapOfEq_injective _ _
    (IsDedekindDomain.FiniteAdeleRing.algebraMap_injective E (RingOfIntegers.not_isField E))

/-- The isomorphism of topological groups from `S.unitaryGroup (InfiniteAdeleRing E)` to
`∏_v G₁` obtained by evaluating at each infinite place `v` through `Φ.infiniteAdeleToComplex v` and
conjugating by `S.basisScaleGL Φ v`. -/
noncomputable def infiniteAdelicEquiv (Φ : CMType E) :
    S.unitaryGroup (InfiniteAdeleRing E) ≃ₜ*
      (InfinitePlace E → unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ)))) :=
  have hb (v : InfinitePlace E) :
      star (S.basisScaleGL Φ v : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) *
          ((1 : ℂ) • splitGram ϱ (middleGram (κ := κ) (S.N : ℂ))) * S.basisScaleGL Φ v =
        splitGram ϱ (middleGram (κ := κ) (1 : ℂ)) := by
    rw [one_smul, star_eq_conjTranspose, S.conjTranspose_basisScaleGL_mul_splitGram_mul Φ v]
  (unitaryGroupOf.piContinuousMulEquiv Φ.infiniteAdeleRingEquivPi
    Φ.continuous_infiniteAdeleRingEquivPi Φ.continuous_infiniteAdeleRingEquivPi_symm
    (fun r v ↦ by simp only [Φ.infiniteAdeleRingEquivPi_apply, Φ.infiniteAdeleToComplex_star])
    (fun v ↦ by
      simpa only [Φ.infiniteAdeleRingEquivPi_apply] using
        S.map_splitGram_middleGram (Φ.infiniteAdeleToComplex v))).trans
    { MulEquiv.piCongrRight fun v ↦ unitaryGroupOf.conjEquiv one_ne_zero (hb v) with
      continuous_toFun := continuous_pi fun v ↦
        (unitaryGroupOf.continuous_conjEquiv one_ne_zero (hb v)).comp (continuous_apply v)
      continuous_invFun := continuous_pi fun v ↦
        (unitaryGroupOf.continuous_conjEquiv_symm one_ne_zero (hb v)).comp (continuous_apply v) }

/-- Entrywise formula for `TauCeti.SecondMoment.Filling.infiniteAdelicEquiv`: the `(i, j)` entry
at the infinite place `v` is `Φ.infiniteAdeleToComplex v (γ i j)` multiplied by
`S.basisScale Φ v j / S.basisScale Φ v i`. -/
@[simp]
theorem coe_infiniteAdelicEquiv_apply (Φ : CMType E) (γ : S.unitaryGroup (InfiniteAdeleRing E))
    (v : InfinitePlace E) (i j : BesselIndex ϱ κ) :
    (((S.infiniteAdelicEquiv Φ γ v : GL (BesselIndex ϱ κ) ℂ) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) i j) =
      Φ.infiniteAdeleToComplex v
          (((γ : GL (BesselIndex ϱ κ) (InfiniteAdeleRing E)) :
              Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) (InfiniteAdeleRing E)) i j) *
        (S.basisScale Φ v j / S.basisScale Φ v i) := by
  rw [infiniteAdelicEquiv, ContinuousMulEquiv.trans_apply, ContinuousMulEquiv.coe_mk,
    MulEquiv.piCongrRight_apply, unitaryGroupOf.coe_conjEquiv_apply, S.inv_coe_basisScaleGL Φ v,
    S.coe_basisScaleGL Φ v, mul_diagonal, diagonal_mul, Pi.inv_apply,
    unitaryGroupOf.coe_piContinuousMulEquiv, unitaryGroupOf.coe_piEquiv_apply,
    Φ.infiniteAdeleRingEquivPi_apply]
  ring

/-- Entrywise formula for the inverse of `TauCeti.SecondMoment.Filling.infiniteAdelicEquiv`:
reading the `(i, j)` entry of `(S.infiniteAdelicEquiv Φ).symm y` through
`Φ.infiniteAdeleToComplex v` gives `y v i j * (S.basisScale Φ v i / S.basisScale Φ v j)`. -/
theorem infiniteAdeleToComplex_coe_infiniteAdelicEquiv_symm_apply (Φ : CMType E)
    (y : InfinitePlace E → unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))
    (v : InfinitePlace E) (i j : BesselIndex ϱ κ) :
    Φ.infiniteAdeleToComplex v
        ((((S.infiniteAdelicEquiv Φ).symm y : GL (BesselIndex ϱ κ) (InfiniteAdeleRing E)) :
            Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) (InfiniteAdeleRing E)) i j) =
      (((y v : GL (BesselIndex ϱ κ) ℂ) :
          Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) i j) *
        (S.basisScale Φ v i / S.basisScale Φ v j) := by
  have h := S.coe_infiniteAdelicEquiv_apply Φ ((S.infiniteAdelicEquiv Φ).symm y) v i j
  rw [ContinuousMulEquiv.apply_symm_apply] at h
  have hi : S.basisScale Φ v i ≠ 0 := S.basisScale_ne_zero Φ v i
  have hj : S.basisScale Φ v j ≠ 0 := S.basisScale_ne_zero Φ v j
  rw [h]
  field_simp

/-- The homomorphism from the rational points `S.unitaryGroup E` to `∏_v G₁` sending `γ` to its
rescaled images at all infinite places. -/
noncomputable def archimedeanRationalEmbedding (Φ : CMType E) :
    S.unitaryGroup E →*
      (InfinitePlace E → unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ)))) :=
  (S.infiniteAdelicEquiv Φ).toMulEquiv.toMonoidHom.comp S.infiniteRationalEmbedding

/-- `S.archimedeanRationalEmbedding Φ` is the composition of `S.infiniteAdelicEquiv Φ` and
`S.infiniteRationalEmbedding`. -/
theorem archimedeanRationalEmbedding_eq_comp (Φ : CMType E) :
    S.archimedeanRationalEmbedding Φ =
      (S.infiniteAdelicEquiv Φ).toMulEquiv.toMonoidHom.comp S.infiniteRationalEmbedding :=
  (rfl)

/-- Applying `S.archimedeanRationalEmbedding Φ` applies `S.infiniteRationalEmbedding` followed by
`S.infiniteAdelicEquiv Φ`. -/
theorem archimedeanRationalEmbedding_apply (Φ : CMType E) (γ : S.unitaryGroup E) :
    S.archimedeanRationalEmbedding Φ γ = S.infiniteAdelicEquiv Φ (S.infiniteRationalEmbedding γ) :=
  (rfl)

/-- Entrywise formula for `TauCeti.SecondMoment.Filling.archimedeanRationalEmbedding`: the
`(i, j)` entry at the infinite place `v` is
`Φ.embedding v (γ i j) * (S.basisScale Φ v j / S.basisScale Φ v i)`. -/
@[simp]
theorem coe_archimedeanRationalEmbedding_apply (Φ : CMType E) (γ : S.unitaryGroup E)
    (v : InfinitePlace E) (i j : BesselIndex ϱ κ) :
    (((S.archimedeanRationalEmbedding Φ γ v : GL (BesselIndex ϱ κ) ℂ) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) i j) =
      Φ.embedding v (((γ : GL (BesselIndex ϱ κ) E) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) E) i j) *
        (S.basisScale Φ v j / S.basisScale Φ v i) := by
  rw [archimedeanRationalEmbedding_apply, coe_infiniteAdelicEquiv_apply,
    coe_infiniteRationalEmbedding_apply, Φ.infiniteAdeleToComplex_algebraMap]

/-- The matrix of `S.archimedeanRationalEmbedding Φ γ v` is `D⁻¹ * Φ.embedding v (γ) * D`, with
`D = S.basisScaleGL Φ v`. -/
theorem coe_archimedeanRationalEmbedding (Φ : CMType E) (γ : S.unitaryGroup E)
    (v : InfinitePlace E) :
    ((S.archimedeanRationalEmbedding Φ γ v : GL (BesselIndex ϱ κ) ℂ) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) =
      (((S.basisScaleGL Φ v)⁻¹ : GL (BesselIndex ϱ κ) ℂ) :
          Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) *
        ((γ : GL (BesselIndex ϱ κ) E) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) E).map
          (Φ.embedding v) * S.basisScaleGL Φ v := by
  ext i j
  rw [coe_archimedeanRationalEmbedding_apply, coe_units_inv, inv_coe_basisScaleGL,
    coe_basisScaleGL, mul_diagonal, diagonal_mul, Pi.inv_apply, Matrix.map_apply]
  ring

/-- The map `S.archimedeanRationalEmbedding Φ` is injective on rational points. -/
theorem archimedeanRationalEmbedding_injective (Φ : CMType E) :
    Function.Injective (S.archimedeanRationalEmbedding Φ) := by
  have h : ⇑(S.archimedeanRationalEmbedding Φ) =
      (S.infiniteAdelicEquiv Φ) ∘ S.infiniteRationalEmbedding :=
    funext (S.archimedeanRationalEmbedding_apply Φ)
  rw [h]
  exact (S.infiniteAdelicEquiv Φ).injective.comp S.infiniteRationalEmbedding_injective

private theorem frameGram_besselFrameDilation_archimedean (Φ : CMType E)
    (γ : S.unitaryGroup E) (v : InfinitePlace E) :
    frameGram (middleGram (κ := κ)
        (star (S.frameScaleUnit Φ v (Fin.last ϱ) : ℂ) * (S.N : ℂ) *
          S.frameScaleUnit Φ v (Fin.last ϱ)))
      ((((besselFrameDilation (X := κ) (S.frameScaleUnit Φ v))⁻¹ :
          GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) *
        ((γ : GL (BesselIndex ϱ κ) E) :
          Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) E).map (Φ.embedding v) *
        (besselFrameDilation (X := κ) (S.frameScaleUnit Φ v) :
          Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)) =
      frameGram (middleGram (κ := κ) (1 : ℂ))
        ((S.archimedeanRationalEmbedding Φ γ v : GL (BesselIndex ϱ κ) ℂ) :
          Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) := by
  rw [S.star_frameScaleUnit_last_mul_mul, ← S.basisScaleGL_def,
    ← S.coe_archimedeanRationalEmbedding]

private theorem frameGram_middleGram_map (Φ : CMType E) (γ : S.unitaryGroup E)
    (v : InfinitePlace E) :
    frameGram (middleGram (κ := κ) (S.N : ℂ))
      (((γ : GL (BesselIndex ϱ κ) E) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) E).map (Φ.embedding v)) =
      (frameGram (middleGram (κ := κ) (S.N : E))
        ((γ : GL (BesselIndex ϱ κ) E) :
          Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) E)).map (Φ.embedding v) := by
  rw [← map_natCast (Φ.embedding v) S.N, ← map_middleGram, frameGram_map]

private theorem mul_coe_frameScaleUnit (Φ : CMType E) (v : InfinitePlace E)
    (a b : Fin (ϱ + 1)) :
    (S.frameScaleUnit Φ v a : ℂ) * S.frameScaleUnit Φ v b =
      ((S.kappa Φ v ^ (ϱ - (a : ℕ)) * S.kappa Φ v ^ (ϱ - (b : ℕ)) / S.N : ℝ) : ℂ) := by
  have hN : Real.sqrt S.N * Real.sqrt S.N = S.N := Real.mul_self_sqrt (Nat.cast_nonneg S.N)
  rw [coe_frameScaleUnit, coe_frameScaleUnit, ← Complex.ofReal_mul, div_mul_div_comm, hN]

/-- At an infinite place `v`, the `(a, b)` entry of the frame Gram matrix of
`S.archimedeanRationalEmbedding Φ γ v` is
`κ_v^{ϱ - a} κ_v^{ϱ - b} / N` times the image under `Φ.embedding v` of the `(a, b)` entry of the
rational frame Gram matrix of `γ`. -/
theorem frameGram_archimedeanRationalEmbedding (Φ : CMType E) (γ : S.unitaryGroup E)
    (v : InfinitePlace E) (a b : Fin (ϱ + 1)) :
    frameGram (middleGram (κ := κ) (1 : ℂ))
        ((S.archimedeanRationalEmbedding Φ γ v : GL (BesselIndex ϱ κ) ℂ) :
          Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) a b =
      ((S.kappa Φ v ^ (ϱ - (a : ℕ)) * S.kappa Φ v ^ (ϱ - (b : ℕ)) / S.N : ℝ) : ℂ) *
        Φ.embedding v (frameGram (middleGram (κ := κ) (S.N : E))
          ((γ : GL (BesselIndex ϱ κ) E) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) E) a b) := by
  have h := frameGram_besselFrameDilation_conj_apply (S.frameScaleUnit Φ v)
    (fun i ↦ S.star_coe_frameScaleUnit Φ v i.castSucc) (S.N : ℂ)
    (((γ : GL (BesselIndex ϱ κ) E) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) E).map
      (Φ.embedding v)) a b
  rw [S.frameGram_besselFrameDilation_archimedean, S.frameGram_middleGram_map, Matrix.map_apply,
    star_coe_frameScaleUnit, mul_right_comm, S.mul_coe_frameScaleUnit] at h
  exact h

/-- For any finite family `e : n → Fin (ϱ + 1)` of frame indices, the determinant of the `e × e`
submatrix of the frame Gram matrix of `S.archimedeanRationalEmbedding Φ γ v` is
`∏ a, S.frameScaleSq v (e a)` times the image under `Φ.embedding v` of the corresponding
rational minor. -/
theorem det_submatrix_frameGram_archimedeanRationalEmbedding (Φ : CMType E) (γ : S.unitaryGroup E)
    (v : InfinitePlace E) {n : Type*} [Fintype n] [DecidableEq n] (e : n → Fin (ϱ + 1)) :
    ((frameGram (middleGram (κ := κ) (1 : ℂ))
        ((S.archimedeanRationalEmbedding Φ γ v : GL (BesselIndex ϱ κ) ℂ) :
          Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)).submatrix e e).det =
      ((∏ a : n, S.frameScaleSq v (e a) : ℝ) : ℂ) *
        Φ.embedding v ((frameGram (middleGram (κ := κ) (S.N : E))
          ((γ : GL (BesselIndex ϱ κ) E) :
            Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) E)).submatrix e e).det := by
  have h := det_submatrix_frameGram_besselFrameDilation_conj (S.frameScaleUnit Φ v)
    (fun i ↦ S.star_coe_frameScaleUnit Φ v i.castSucc) (S.N : ℂ)
    (((γ : GL (BesselIndex ϱ κ) E) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) E).map
      (Φ.embedding v)) e
  rw [S.frameGram_besselFrameDilation_archimedean, S.frameGram_middleGram_map,
    ← RingHom.map_det_submatrix] at h
  rw [h, Complex.ofReal_prod]
  congr 1
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [star_coe_frameScaleUnit, S.mul_coe_frameScaleUnit, S.frameScaleSq_eq_kappa Φ v (e a),
    ← pow_add, two_mul]

end TauCeti.SecondMoment.Filling
