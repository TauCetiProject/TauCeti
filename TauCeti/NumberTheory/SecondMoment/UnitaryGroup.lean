/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Pi
public import TauCeti.NumberTheory.SecondMoment.Scales
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The standard-basis unitary group of filling data and its archimedean maps

Fix filling data `S` over a CM field `E` (`TauCeti.SecondMoment.Filling`), with `ϱ` hyperbolic
planes, definite index set `κ`, prime `N`, and a CM type `Φ`.

In the standard basis, the split Hermitian form of the ambient space `V` has Gram matrix
`splitGram ϱ (middleGram N)`, with middle block `diag(1_κ, -N)` on `X₀ ⊕ E z`. For any
commutative star ring `R`, `S.unitaryGroup R` is the unitary group `unitaryGroupOf` of this Gram
matrix over `R`.

Diagonal embedding of `E` into the infinite adeles `InfiniteAdeleRing E` and finite adeles `𝔸ᶠ[E]`
gives `S.ratToInfAdelic` and `S.ratToFinAdelic`. At each infinite place `v`, evaluating through
`Φ.infiniteAdeleToComplex v` and conjugating by the diagonal normalisation `S.basisScaleGL Φ v`
(`TauCeti.SecondMoment.Filling.conjTranspose_basisScaleGL_mul_splitGram_mul`) identifies
`S.unitaryGroup (InfiniteAdeleRing E)` with the product `∏_v G₁` of copies of the normalised split
group `G₁ = U(splitGram ϱ (middleGram 1))` (`S.infAdelicEquiv Φ`). Composing with
`S.ratToInfAdelic` gives the archimedean embedding `S.ratToInf Φ : S.unitaryGroup E →* ∏_v G₁`.

Conjugating a rational element `γ ∈ S.unitaryGroup E` by `S.basisScaleGL Φ v` scales the `(a, b)`
entry of its frame Gram matrix by `κ_v^{ϱ - a} κ_v^{ϱ - b} / N`, and scales every principal
submatrix determinant on frame indices `e` by `∏ a, S.frameScaleSq v (e a)`.

## Main definitions

* `TauCeti.SecondMoment.Filling.unitaryGroup`: the unitary group of `splitGram ϱ (middleGram N)`
  over a commutative star ring `R`.
* `TauCeti.SecondMoment.Filling.ratToInfAdelic`, `ratToFinAdelic`: diagonal embeddings of rational
  points into infinite-adelic and finite-adelic points.
* `TauCeti.SecondMoment.Filling.infAdelicEquiv`: isomorphism from
  `S.unitaryGroup (InfiniteAdeleRing E)` to `∏_v G₁` via `Φ` and `basisScaleGL`.
* `TauCeti.SecondMoment.Filling.ratToInf`: embedding of rational points into `∏_v G₁`.

## Main results

* `TauCeti.SecondMoment.Filling.coe_ratToInfAdelic_apply`, `coe_ratToFinAdelic_apply`,
  `coe_infAdelicEquiv_apply`, `infiniteAdeleToComplex_coe_infAdelicEquiv_symm_apply`,
  `coe_ratToInf_apply`: entrywise formulas for the homomorphisms and the inverse of
  `infAdelicEquiv`.
* `TauCeti.SecondMoment.Filling.ratToInfAdelic_injective`, `ratToFinAdelic_injective`,
  `ratToInf_injective`: injectivity on rational points.
* `TauCeti.SecondMoment.Filling.frameGram_ratToInf`: scaling of the frame Gram matrix entries at
  an infinite place.
* `TauCeti.SecondMoment.Filling.det_submatrix_frameGram_ratToInf`: scaling of principal minors of
  the frame Gram matrix by `frameScaleSq`.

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

/-- The **unitary group** of filling data `S` over a commutative star ring `R`, in the standard
basis: `unitaryGroupOf (splitGram ϱ (middleGram (S.N : R)))`. -/
abbrev unitaryGroup (R : Type*) [CommRing R] [StarRing R] :
    Subgroup (GL (BesselIndex ϱ κ) R) :=
  unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : R)))

private theorem map_splitGram_middleGram {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R') :
    (splitGram ϱ (middleGram (κ := κ) (S.N : R))).map f =
      splitGram ϱ (middleGram (κ := κ) (S.N : R')) := by
  rw [map_splitGram, map_middleGram, map_natCast]

/-- The diagonal embedding of the rational points `S.unitaryGroup E` into the infinite-adelic
points `S.unitaryGroup (InfiniteAdeleRing E)`. -/
noncomputable def ratToInfAdelic : S.unitaryGroup E →* S.unitaryGroup (InfiniteAdeleRing E) :=
  (MulEquiv.subgroupCongr (congrArg unitaryGroupOf
    (S.map_splitGram_middleGram (algebraMap E (InfiniteAdeleRing E))))).toMonoidHom.comp
    (unitaryGroupOf.map fun x ↦ by
      rw [star_eq_complexConj, InfiniteAdeleRing.algebraMap_complexConj])

/-- Entrywise formula for `TauCeti.SecondMoment.Filling.ratToInfAdelic`. -/
@[simp]
theorem coe_ratToInfAdelic_apply (γ : S.unitaryGroup E) (i j : BesselIndex ϱ κ) :
    (((S.ratToInfAdelic γ : GL (BesselIndex ϱ κ) (InfiniteAdeleRing E)) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) (InfiniteAdeleRing E)) i j) =
      algebraMap E (InfiniteAdeleRing E) (((γ : GL (BesselIndex ϱ κ) E) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) E) i j) := by
  simp [ratToInfAdelic, unitaryGroupOf.coe_map]

/-- The diagonal embedding `S.ratToInfAdelic` is injective. -/
theorem ratToInfAdelic_injective : Function.Injective S.ratToInfAdelic := by
  intro γ₁ γ₂ h
  ext i j
  have hij := congrArg (fun g : S.unitaryGroup (InfiniteAdeleRing E) ↦
    ((g : GL (BesselIndex ϱ κ) (InfiniteAdeleRing E)) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) (InfiniteAdeleRing E)) i j) h
  simp only [coe_ratToInfAdelic_apply] at hij
  exact (algebraMap E (InfiniteAdeleRing E)).injective hij

/-- The diagonal embedding of the rational points `S.unitaryGroup E` into the finite-adelic points
`S.unitaryGroup 𝔸ᶠ[E]`. -/
noncomputable def ratToFinAdelic : S.unitaryGroup E →* S.unitaryGroup 𝔸ᶠ[E] :=
  (MulEquiv.subgroupCongr (congrArg unitaryGroupOf
    (S.map_splitGram_middleGram (algebraMap E 𝔸ᶠ[E])))).toMonoidHom.comp
    (unitaryGroupOf.map fun x ↦ by
      rw [star_eq_complexConj, IsDedekindDomain.FiniteAdeleRing.algebraMap_complexConj])

/-- Entrywise formula for `TauCeti.SecondMoment.Filling.ratToFinAdelic`. -/
@[simp]
theorem coe_ratToFinAdelic_apply (γ : S.unitaryGroup E) (i j : BesselIndex ϱ κ) :
    (((S.ratToFinAdelic γ : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]) i j) =
      algebraMap E 𝔸ᶠ[E] (((γ : GL (BesselIndex ϱ κ) E) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) E) i j) := by
  simp [ratToFinAdelic, unitaryGroupOf.coe_map]

/-- The diagonal embedding `S.ratToFinAdelic` is injective. -/
theorem ratToFinAdelic_injective : Function.Injective S.ratToFinAdelic := by
  intro γ₁ γ₂ h
  ext i j
  have hij := congrArg (fun g : S.unitaryGroup 𝔸ᶠ[E] ↦
    ((g : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]) i j) h
  simp only [coe_ratToFinAdelic_apply] at hij
  exact IsDedekindDomain.FiniteAdeleRing.algebraMap_injective E (RingOfIntegers.not_isField E) hij

private theorem inv_coe_basisScaleGL (Φ : CMType E) (v : InfinitePlace E) :
    ((S.basisScaleGL Φ v : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ))⁻¹ =
      diagonal fun k ↦ (S.basisScale Φ v k)⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [S.coe_basisScaleGL Φ v, diagonal_mul_diagonal]
  have h1 : (fun k ↦ S.basisScale Φ v k * (S.basisScale Φ v k)⁻¹) = fun _ ↦ 1 :=
    funext fun k ↦ mul_inv_cancel₀ (S.basisScale_ne_zero Φ v k)
  rw [h1, diagonal_one]

/-- The isomorphism from `S.unitaryGroup (InfiniteAdeleRing E)` to `∏_v G₁` obtained by evaluating
at each infinite place `v` through `Φ.infiniteAdeleToComplex v` and conjugating by
`S.basisScaleGL Φ v`. -/
noncomputable def infAdelicEquiv (Φ : CMType E) :
    S.unitaryGroup (InfiniteAdeleRing E) ≃*
      (InfinitePlace E → unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ)))) :=
  let e : InfiniteAdeleRing E ≃+* (InfinitePlace E → ℂ) :=
    RingEquiv.piCongrRight fun v ↦ Φ.completionRingEquiv v
  have he (r : InfiniteAdeleRing E) (v : InfinitePlace E) :
      e r v = Φ.infiniteAdeleToComplex v r := by
    rw [Φ.infiniteAdeleToComplex_apply, ← Φ.completionRingEquiv_apply]
    rfl
  (unitaryGroupOf.piEquiv e
    (fun r v ↦ by rw [he, he, Φ.infiniteAdeleToComplex_star])
    (fun v ↦ by
      simpa only [RingHom.coe_comp, Function.comp_def, Pi.evalRingHom_apply,
        RingEquiv.coe_toRingHom] using
        S.map_splitGram_middleGram ((Pi.evalRingHom _ v).comp e.toRingHom))).trans <|
    MulEquiv.piCongrRight fun v ↦
      unitaryGroupOf.conjEquiv (t := (1 : ℂ)) one_ne_zero (by
        rw [one_smul, star_eq_conjTranspose]
        exact S.conjTranspose_basisScaleGL_mul_splitGram_mul Φ v)

/-- Entrywise formula for `TauCeti.SecondMoment.Filling.infAdelicEquiv`: the `(i, j)` entry at the
infinite place `v` is `Φ.infiniteAdeleToComplex v (γ i j)` multiplied by
`S.basisScale Φ v j / S.basisScale Φ v i`. -/
@[simp]
theorem coe_infAdelicEquiv_apply (Φ : CMType E) (γ : S.unitaryGroup (InfiniteAdeleRing E))
    (v : InfinitePlace E) (i j : BesselIndex ϱ κ) :
    (((S.infAdelicEquiv Φ γ v : GL (BesselIndex ϱ κ) ℂ) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) i j) =
      Φ.infiniteAdeleToComplex v
          (((γ : GL (BesselIndex ϱ κ) (InfiniteAdeleRing E)) :
              Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) (InfiniteAdeleRing E)) i j) *
        (S.basisScale Φ v j / S.basisScale Φ v i) := by
  rw [infAdelicEquiv, MulEquiv.trans_apply, MulEquiv.piCongrRight_apply,
    unitaryGroupOf.coe_conjEquiv_apply, S.inv_coe_basisScaleGL Φ v, S.coe_basisScaleGL Φ v,
    mul_diagonal, diagonal_mul, unitaryGroupOf.coe_piEquiv_apply]
  have he (r : InfiniteAdeleRing E) :
      (RingEquiv.piCongrRight fun w ↦ Φ.completionRingEquiv w :
        InfiniteAdeleRing E ≃+* (InfinitePlace E → ℂ)) r v = Φ.infiniteAdeleToComplex v r := by
    rw [Φ.infiniteAdeleToComplex_apply, ← Φ.completionRingEquiv_apply]
    rfl
  rw [he]
  ring

/-- Entrywise formula for the inverse of `TauCeti.SecondMoment.Filling.infAdelicEquiv`: reading
the `(i, j)` entry of `(S.infAdelicEquiv Φ).symm y` through `Φ.infiniteAdeleToComplex v` gives
`y v i j * (S.basisScale Φ v i / S.basisScale Φ v j)`. -/
theorem infiniteAdeleToComplex_coe_infAdelicEquiv_symm_apply (Φ : CMType E)
    (y : InfinitePlace E → unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))
    (v : InfinitePlace E) (i j : BesselIndex ϱ κ) :
    Φ.infiniteAdeleToComplex v
        ((((S.infAdelicEquiv Φ).symm y : GL (BesselIndex ϱ κ) (InfiniteAdeleRing E)) :
            Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) (InfiniteAdeleRing E)) i j) =
      (((y v : GL (BesselIndex ϱ κ) ℂ) :
          Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) i j) *
        (S.basisScale Φ v i / S.basisScale Φ v j) := by
  have h := S.coe_infAdelicEquiv_apply Φ ((S.infAdelicEquiv Φ).symm y) v i j
  rw [MulEquiv.apply_symm_apply] at h
  have hi : S.basisScale Φ v i ≠ 0 := S.basisScale_ne_zero Φ v i
  have hj : S.basisScale Φ v j ≠ 0 := S.basisScale_ne_zero Φ v j
  rw [h]
  field_simp

/-- The homomorphism from the rational points `S.unitaryGroup E` to `∏_v G₁` sending `γ` to its
rescaled images at all infinite places. -/
noncomputable def ratToInf (Φ : CMType E) :
    S.unitaryGroup E →*
      (InfinitePlace E → unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ)))) :=
  (S.infAdelicEquiv Φ).toMonoidHom.comp S.ratToInfAdelic

/-- `S.ratToInf Φ` is the composition of `S.infAdelicEquiv Φ` and `S.ratToInfAdelic`. -/
theorem ratToInf_eq_comp (Φ : CMType E) :
    S.ratToInf Φ = (S.infAdelicEquiv Φ).toMonoidHom.comp S.ratToInfAdelic :=
  (rfl)

/-- Entrywise formula for `TauCeti.SecondMoment.Filling.ratToInf`: the `(i, j)` entry at the
infinite place `v` is `Φ.embedding v (γ i j) * (S.basisScale Φ v j / S.basisScale Φ v i)`. -/
@[simp]
theorem coe_ratToInf_apply (Φ : CMType E) (γ : S.unitaryGroup E) (v : InfinitePlace E)
    (i j : BesselIndex ϱ κ) :
    (((S.ratToInf Φ γ v : GL (BesselIndex ϱ κ) ℂ) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) i j) =
      Φ.embedding v (((γ : GL (BesselIndex ϱ κ) E) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) E) i j) *
        (S.basisScale Φ v j / S.basisScale Φ v i) := by
  rw [ratToInf, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, S.coe_infAdelicEquiv_apply,
    coe_ratToInfAdelic_apply, Φ.infiniteAdeleToComplex_algebraMap]

/-- The map `S.ratToInf Φ` is injective on rational points. -/
theorem ratToInf_injective (Φ : CMType E) : Function.Injective (S.ratToInf Φ) :=
  (S.infAdelicEquiv Φ).injective.comp S.ratToInfAdelic_injective

/-- At an infinite place `v`, the `(a, b)` entry of the frame Gram matrix of `S.ratToInf Φ γ v` is
`κ_v^{ϱ - a} κ_v^{ϱ - b} / N` times the image under `Φ.embedding v` of the `(a, b)` entry of the
rational frame Gram matrix of `γ`. -/
theorem frameGram_ratToInf (Φ : CMType E) (γ : S.unitaryGroup E) (v : InfinitePlace E)
    (a b : Fin (ϱ + 1)) :
    frameGram (middleGram (κ := κ) (1 : ℂ))
        ((S.ratToInf Φ γ v : GL (BesselIndex ϱ κ) ℂ) :
          Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) a b =
      ((S.kappa Φ v ^ (ϱ - (a : ℕ)) * S.kappa Φ v ^ (ϱ - (b : ℕ)) / S.N : ℝ) : ℂ) *
        Φ.embedding v (frameGram (middleGram (κ := κ) (S.N : E))
          ((γ : GL (BesselIndex ϱ κ) E) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) E) a b) := by
  let D : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ := S.basisScaleGL Φ v
  let M : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ :=
    ((γ : GL (BesselIndex ϱ κ) E) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) E).map
      (Φ.embedding v)
  have hD : Dᴴ * splitGram ϱ (middleGram (κ := κ) (S.N : ℂ)) * D =
      splitGram ϱ (middleGram (κ := κ) (1 : ℂ)) :=
    S.conjTranspose_basisScaleGL_mul_splitGram_mul Φ v
  have hDdiag : D = diagonal (S.basisScale Φ v) := S.coe_basisScaleGL Φ v
  have hinv : D⁻¹ = diagonal fun k ↦ (S.basisScale Φ v k)⁻¹ := S.inv_coe_basisScaleGL Φ v
  have hrat : ((S.ratToInf Φ γ v : GL (BesselIndex ϱ κ) ℂ) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) = D⁻¹ * M * D := by
    ext i j
    rw [S.coe_ratToInf_apply, hinv, hDdiag, mul_diagonal, diagonal_mul]
    simp only [M, Matrix.map_apply]
    ring
  have hmul : splitGram ϱ (middleGram (κ := κ) (1 : ℂ)) * (D⁻¹ * M * D) =
      Dᴴ * (splitGram ϱ (middleGram (κ := κ) (S.N : ℂ)) * M) * D := by
    rw [← hD]
    simp only [Matrix.mul_assoc]
    have hDD : D * D⁻¹ = 1 := by simp [D]
    rw [← Matrix.mul_assoc D D⁻¹, hDD, Matrix.one_mul]
  rw [frameGram_apply, hrat, hmul, hDdiag, diagonal_conjTranspose, mul_diagonal, diagonal_mul,
    Pi.star_apply, S.basisScale_besselFrame Φ v a, S.basisScale_besselFrame Φ v b]
  have hmap : (splitGram ϱ (middleGram (κ := κ) (S.N : ℂ)) * M) (besselFrame a) (besselFrame b) =
      Φ.embedding v (frameGram (middleGram (κ := κ) (S.N : E))
        ((γ : GL (BesselIndex ϱ κ) E) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) E) a b) := by
    simp only [frameGram_apply, M, ← S.map_splitGram_middleGram (Φ.embedding v), ← Matrix.map_mul,
      Matrix.map_apply]
  rw [hmap, Complex.star_def, Complex.conj_ofReal]
  have hN : Real.sqrt S.N * Real.sqrt S.N = S.N := Real.mul_self_sqrt (Nat.cast_nonneg S.N)
  rw [mul_right_comm, ← Complex.ofReal_mul, div_mul_div_comm, hN]

/-- For any finite family `e : n → Fin (ϱ + 1)` of frame indices, the determinant of the `e × e`
submatrix of the frame Gram matrix of `S.ratToInf Φ γ v` is `∏ a, S.frameScaleSq v (e a)` times the
image under `Φ.embedding v` of the corresponding rational minor. -/
theorem det_submatrix_frameGram_ratToInf (Φ : CMType E) (γ : S.unitaryGroup E)
    (v : InfinitePlace E) {n : Type*} [Fintype n] [DecidableEq n] (e : n → Fin (ϱ + 1)) :
    ((frameGram (middleGram (κ := κ) (1 : ℂ))
        ((S.ratToInf Φ γ v : GL (BesselIndex ϱ κ) ℂ) :
          Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)).submatrix e e).det =
      ((∏ a : n, S.frameScaleSq v (e a) : ℝ) : ℂ) *
        Φ.embedding v ((frameGram (middleGram (κ := κ) (S.N : E))
          ((γ : GL (BesselIndex ϱ κ) E) :
            Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) E)).submatrix e e).det := by
  let c : n → ℂ := fun a ↦ ((S.kappa Φ v ^ (ϱ - (e a : ℕ)) / Real.sqrt S.N : ℝ) : ℂ)
  let Z : Matrix n n ℂ :=
    ((frameGram (middleGram (κ := κ) (S.N : E))
      ((γ : GL (BesselIndex ϱ κ) E) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) E)).submatrix e e).map (Φ.embedding v)
  have hN : Real.sqrt S.N * Real.sqrt S.N = S.N := Real.mul_self_sqrt (Nat.cast_nonneg S.N)
  have hsub : (frameGram (middleGram (κ := κ) (1 : ℂ))
      ((S.ratToInf Φ γ v : GL (BesselIndex ϱ κ) ℂ) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)).submatrix e e =
      diagonal c * Z * diagonal c := by
    ext a b
    rw [submatrix_apply, S.frameGram_ratToInf, mul_diagonal, diagonal_mul]
    simp only [Z, Matrix.map_apply, submatrix_apply, c]
    rw [mul_right_comm, ← Complex.ofReal_mul, div_mul_div_comm, hN]
  have hZdet : Z.det = Φ.embedding v ((frameGram (middleGram (κ := κ) (S.N : E))
      ((γ : GL (BesselIndex ϱ κ) E) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) E)).submatrix e e).det :=
    (RingHom.map_det (Φ.embedding v) _).symm
  rw [hsub, det_mul, det_mul, det_diagonal, mul_right_comm, ← Finset.prod_mul_distrib, hZdet]
  congr 1
  rw [Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [S.frameScaleSq_eq_kappa Φ v (e a), ← Complex.ofReal_mul]
  congr 1
  rw [div_mul_div_comm, hN, ← pow_add, two_mul]

end TauCeti.SecondMoment.Filling
