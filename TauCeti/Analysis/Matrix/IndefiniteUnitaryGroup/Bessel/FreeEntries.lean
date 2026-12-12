/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.Analysis.Matrix.SkewAdjoint
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.HomogeneousCoordinates

/-!
# The free entries of the group `U⁰` of the split form and its Lebesgue measure

Let `U⁰ = TauCeti.besselU0 ϱ (middleGram N)` be the group of complex isometries of the split form
of `diag(1_κ, -N)` (basis `e_a`, `x_i`, `z`, `e*_a`) that are block unitriangular for the levels and
fix the frame `(e₀, …, e_{ϱ-1}, z)`, for `N ≠ 0`. The **free entries** of a matrix `u`
(`Matrix.besselFreeEntries`) are

* the complex entries `u (e_a, x_i)`, for `a < ϱ` and `i ∈ κ`;
* the complex entries `u (e_a, e*_b)`, for `a < b < ϱ`;
* the real numbers `Im u (e_a, e*_a)`, for `a < ϱ`.

They take values in `TauCeti.BesselFreeCoords ϱ κ`, a product of copies of `ℂ` and `ℝ` with its
Lebesgue measure. The other entries of an element of `U⁰` are forced by the form: by
`TauCeti.besselU0EquivEichlerParams`, `u` is the Eichler matrix of its coordinates `(ω, μ)`, with
`u (e_a, x_i) = star (ω_{ia})` and `u (e_a, e*_b) = -μ_{ab}`, and `μ + μᴴ = ωᴴ ω` determines the
entries of `μ` below the diagonal and the real parts of its diagonal entries from the free ones
(`TauCeti.besselOmegaOfFreeCoords`, `TauCeti.besselMuOfFreeCoords`). So the free entries are a
homeomorphism from `U⁰` onto `TauCeti.BesselFreeCoords ϱ κ`
(`TauCeti.besselU0FreeEntriesHomeomorph`), and the measure `μ⁰ = TauCeti.besselU0Volume N`, the
pull-back of Lebesgue measure along them, is carried back to Lebesgue measure by the free entries
(`TauCeti.measurePreserving_besselU0FreeEntriesHomeomorph`). For `N = 1`, `U⁰` is the unipotent
group fixing the frame in the real group `G₁`, and `μ⁰` is the measure on it in which integrals
over the Bessel subgroup of `G₁` are written in coordinates.

## Main definitions

* `TauCeti.BesselFreeCoords ϱ κ`: the space of free coordinates.
* `Matrix.besselFreeEntries u`: the free entries of a matrix `u`.
* `TauCeti.besselOmegaOfFreeCoords`, `TauCeti.besselMuOfFreeCoords`: the coordinates `(ω, μ)` of
  the element of `U⁰` with given free entries.
* `TauCeti.besselU0FreeEntriesHomeomorph`: the free entries as a homeomorphism from `U⁰` onto
  `TauCeti.BesselFreeCoords ϱ κ`.
* `TauCeti.besselU0Volume N`: the measure `μ⁰` on `U⁰`.
* `TauCeti.besselFreeCoordsMulCorrection x y`: the correction term of the product law of `U⁰` in
  the free entries.

## Main results

* `TauCeti.besselOmegaOfFreeCoords_besselFreeEntries`,
  `TauCeti.besselMuOfFreeCoords_besselFreeEntries`: the coordinates `(ω, μ)` of an element of `U⁰`
  are given by its free entries.
* `TauCeti.injective_besselFreeEntries`: the free entries are injective on `U⁰`.
* `TauCeti.besselFreeEntries_mul`: the product law of `U⁰` in the free entries, with the correction
  term `TauCeti.besselFreeCoordsMulCorrection`.
* `TauCeti.measurePreserving_besselU0FreeEntriesHomeomorph`, `TauCeti.besselU0Volume_eq_map`: the
  free entries carry `μ⁰` to Lebesgue measure.
* `TauCeti.sigmaFinite_besselU0Volume`: `μ⁰` is σ-finite.

## References

* The free entries and the measure follow the Lean project grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), files
  `src/Lib/DiscreteSeries/Bessel/Basic.lean` and
  `src/Lib/DiscreteSeries/Bessel/UnipotentHaarMeasure.lean`, declarations
  `New.RealPlace.freeEntries`, `New.RealPlace.IsFreeEntry₀`, `New.Shape.besselHaar₀`,
  `New.RealPlace.injective_freeEntries_besselU0` and
  `New.RealPlace.measurePreserving_freeEntries_besselHaar₀`. There `μ⁰` is the image of Lebesgue
  measure under an explicit parametrisation of `U⁰` by a complex `ϱ × κ` matrix and a real
  `ϱ × ϱ` matrix; here it is the pull-back of Lebesgue measure along the free entries, which are
  shown to be a homeomorphism through the Eichler matrices.
* H. Xue, *Bessel models for real unitary groups: the tempered case*, Duke Math. J. 172 (2023).
-/

public section

open Matrix MeasureTheory

namespace TauCeti

/-- The space of the free coordinates of `U⁰`: a complex number for each `(a, i)` with `a < ϱ`
and `i ∈ κ`, a complex number for each `(a, b)` with `a < b < ϱ`, and a real number for each
`a < ϱ`. -/
abbrev BesselFreeCoords (ϱ : ℕ) (κ : Type*) : Type _ :=
  (Fin ϱ → κ → ℂ) × ({p : Fin ϱ × Fin ϱ // p.1 < p.2} → ℂ) × (Fin ϱ → ℝ)

end TauCeti

namespace Matrix

open TauCeti

variable {ϱ : ℕ} {κ : Type*}

/-- The **free entries** of a matrix `u` on the basis of the split form: the entries `u (e_a, x_i)`,
the entries `u (e_a, e*_b)` for `a < b`, and the imaginary parts of the entries `u (e_a, e*_a)`. -/
def besselFreeEntries (u : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) : BesselFreeCoords ϱ κ :=
  (fun a i ↦ u (.inl a) (.inr (.inl (.inl i))),
    fun p ↦ u (.inl p.val.1) (.inr (.inr p.val.2)), fun a ↦ (u (.inl a) (.inr (.inr a))).im)

theorem besselFreeEntries_def (u : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) :
    besselFreeEntries u = (fun a i ↦ u (.inl a) (.inr (.inl (.inl i))),
      fun p ↦ u (.inl p.val.1) (.inr (.inr p.val.2)), fun a ↦ (u (.inl a) (.inr (.inr a))).im) :=
  (rfl)

/-- The free entries depend continuously on the matrix. -/
@[fun_prop]
theorem continuous_besselFreeEntries :
    Continuous (besselFreeEntries : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ → _) := by
  unfold besselFreeEntries
  fun_prop

/-- The Eichler matrix depends continuously on its coordinates. -/
@[fun_prop]
theorem _root_.Continuous.matrix_besselEichler {X R : Type*} [TopologicalSpace X] [Ring R]
    [StarAddMonoid R] [TopologicalSpace R] [ContinuousNeg R] [ContinuousStar R] [DecidableEq κ]
    {ω : X → Matrix κ (Fin ϱ) R} {μ : X → Matrix (Fin ϱ) (Fin ϱ) R} (hω : Continuous ω)
    (hμ : Continuous μ) : Continuous fun x ↦ besselEichler (ω x) (μ x) := by
  simp only [besselEichler_def]
  refine continuous_matrix ?_
  rintro (a | (i | ⟨⟩) | a) (b | (j | ⟨⟩) | b) <;>
    simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      fromCols_apply_inl, fromCols_apply_inr, fromRows_apply_inl, fromRows_apply_inr,
      conjTranspose_apply] <;> fun_prop

/-- The tuple `e* + e a + x c` depends continuously on `(a, c)`. -/
@[fun_prop]
theorem _root_.Continuous.matrix_besselDualCols {X R : Type*} [TopologicalSpace X] [Zero R] [One R]
    [TopologicalSpace R] {a : X → Matrix (Fin ϱ) (Fin ϱ) R} {c : X → Matrix κ (Fin ϱ) R}
    (ha : Continuous a) (hc : Continuous c) : Continuous fun x ↦ besselDualCols (a x) (c x) := by
  refine continuous_matrix ?_
  rintro (i | (i | ⟨⟩) | i) b <;>
    simp only [besselDualCols_def, fromRows_apply_inl, fromRows_apply_inr] <;> fun_prop

end Matrix

namespace TauCeti

variable {ϱ : ℕ} {κ : Type*}

/-- The `x`-coordinates `ω` of the element of `U⁰` with free coordinates `c`:
`ω_{ia} = star (c (a, i))`. -/
def besselOmegaOfFreeCoords (c : BesselFreeCoords ϱ κ) : Matrix κ (Fin ϱ) ℂ :=
  of fun i a ↦ star (c.1 a i)

/-- The entries of `TauCeti.besselOmegaOfFreeCoords c`. -/
@[simp] theorem besselOmegaOfFreeCoords_apply (c : BesselFreeCoords ϱ κ) (i : κ) (a : Fin ϱ) :
    besselOmegaOfFreeCoords c i a = star (c.1 a i) :=
  (rfl)

/-- The coordinates `ω` depend continuously on the free coordinates. -/
@[fun_prop]
theorem continuous_besselOmegaOfFreeCoords :
    Continuous (besselOmegaOfFreeCoords : BesselFreeCoords ϱ κ → _) := by
  refine continuous_matrix fun i a ↦ ?_
  simp only [besselOmegaOfFreeCoords, of_apply]
  fun_prop

/-- The free entries of the Eichler matrix of `(ω, μ)` give back `ω`. -/
@[simp] theorem besselOmegaOfFreeCoords_besselFreeEntries_besselEichler [DecidableEq κ]
    (ω : Matrix κ (Fin ϱ) ℂ) (μ : Matrix (Fin ϱ) (Fin ϱ) ℂ) :
    besselOmegaOfFreeCoords (besselFreeEntries (besselEichler ω μ)) = ω := by
  ext i a
  simp [besselOmegaOfFreeCoords, besselFreeEntries_def, besselEichler_def]

/-- The point of free coordinates `0` has `ω = 0`. -/
@[simp] theorem besselOmegaOfFreeCoords_zero :
    besselOmegaOfFreeCoords (0 : BesselFreeCoords ϱ κ) = 0 := by
  ext i a
  simp

/-- Multiplying the free coordinates `u (e_a, x_i)` by `ρ` multiplies `ω` by `ρ`. -/
theorem besselOmegaOfFreeCoords_dilate (ρ : ℝ) (c : BesselFreeCoords ϱ κ) :
    besselOmegaOfFreeCoords (ρ • c.1, ρ ^ 2 • c.2) = (ρ : ℂ) • besselOmegaOfFreeCoords c := by
  ext i a
  simp [Complex.real_smul]

variable [Fintype κ]

/-- Lebesgue measure on the free coordinates is an additive Haar measure. -/
instance : (volume : Measure (BesselFreeCoords ϱ κ)).IsAddHaarMeasure :=
  have : (volume : Measure (Fin ϱ → κ → ℂ)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  have : (volume : Measure (({p : Fin ϱ × Fin ϱ // p.1 < p.2} → ℂ) × (Fin ϱ → ℝ))).IsAddHaarMeasure
    := Measure.prod.instIsAddHaarMeasure _ _
  Measure.prod.instIsAddHaarMeasure _ _

/-- The `e`-coordinates `μ` of the element of `U⁰` with free coordinates `c`: `μ_{ab} = -c (a, b)`
above the diagonal, and below the diagonal and on its real part the values forced by
`μ + μᴴ = ωᴴ ω` for `ω = TauCeti.besselOmegaOfFreeCoords c`. -/
noncomputable def besselMuOfFreeCoords (c : BesselFreeCoords ϱ κ) : Matrix (Fin ϱ) (Fin ϱ) ℂ :=
  of fun a b ↦
    if h : a < b then -c.2.1 ⟨(a, b), h⟩
    else if h : b < a then
      ((besselOmegaOfFreeCoords c)ᴴ * besselOmegaOfFreeCoords c) a b + star (c.2.1 ⟨(b, a), h⟩)
    else ((besselOmegaOfFreeCoords c)ᴴ * besselOmegaOfFreeCoords c) a a / 2 - Complex.I * c.2.2 a

/-- The entries of `TauCeti.besselMuOfFreeCoords c`. -/
theorem besselMuOfFreeCoords_apply (c : BesselFreeCoords ϱ κ) (a b : Fin ϱ) :
    besselMuOfFreeCoords c a b =
      if h : a < b then -c.2.1 ⟨(a, b), h⟩
      else if h : b < a then
        ((besselOmegaOfFreeCoords c)ᴴ * besselOmegaOfFreeCoords c) a b + star (c.2.1 ⟨(b, a), h⟩)
      else
        ((besselOmegaOfFreeCoords c)ᴴ * besselOmegaOfFreeCoords c) a a / 2 - Complex.I * c.2.2 a :=
  (rfl)

/-- The coordinates `μ` depend continuously on the free coordinates. -/
@[fun_prop]
theorem continuous_besselMuOfFreeCoords :
    Continuous (besselMuOfFreeCoords : BesselFreeCoords ϱ κ → _) := by
  refine continuous_matrix fun a b ↦ ?_
  simp only [besselMuOfFreeCoords, of_apply]
  split_ifs <;> fun_prop

/-- The point of free coordinates `0` has `μ = 0`. -/
@[simp] theorem besselMuOfFreeCoords_zero :
    besselMuOfFreeCoords (0 : BesselFreeCoords ϱ κ) = 0 := by
  ext a b
  simp [besselMuOfFreeCoords_apply]

/-- Multiplying the free coordinates `u (e_a, x_i)` by `ρ` and the others by `ρ²` multiplies `μ` by
`ρ²`. -/
theorem besselMuOfFreeCoords_dilate (ρ : ℝ) (c : BesselFreeCoords ϱ κ) :
    besselMuOfFreeCoords (ρ • c.1, ρ ^ 2 • c.2) = ((ρ : ℂ) ^ 2) • besselMuOfFreeCoords c := by
  ext a b
  rw [besselMuOfFreeCoords_apply, besselOmegaOfFreeCoords_dilate, Matrix.smul_apply,
    besselMuOfFreeCoords_apply]
  split_ifs
  · simp [Complex.real_smul]
  all_goals
    simp only [Matrix.smul_apply, Matrix.smul_mul, Matrix.mul_smul, conjTranspose_smul,
      Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Complex.ofReal_mul, Complex.real_smul,
      Complex.coe_smul, star_trivial, smul_eq_mul, Complex.ofReal_pow, star_mul', star_pow,
      RCLike.star_def, Complex.conj_ofReal]
    ring

/-- The coordinates `(ω, μ)` attached to free coordinates satisfy `μ + μᴴ = ωᴴ ω`. -/
theorem besselMuOfFreeCoords_add_conjTranspose (c : BesselFreeCoords ϱ κ) :
    besselMuOfFreeCoords c + (besselMuOfFreeCoords c)ᴴ =
      (besselOmegaOfFreeCoords c)ᴴ * besselOmegaOfFreeCoords c := by
  have hW := (isHermitian_conjTranspose_mul_self (besselOmegaOfFreeCoords c)).apply
  ext a b
  rcases lt_trichotomy a b with h | rfl | h
  · simp [besselMuOfFreeCoords, h, h.not_gt, hW]
  · simp [besselMuOfFreeCoords, Complex.ext_iff, Complex.conj_eq_iff_im.1 (hW a a)]
  · simp [besselMuOfFreeCoords, h, h.not_gt]

/-- The coordinates `μ` split as the sum of those of the free coordinates `(0, q)`, which are
skew-Hermitian, and those of `(x, 0)`, which depend only on `ω`. -/
theorem besselMuOfFreeCoords_mk_eq_add (x : Fin ϱ → κ → ℂ)
    (q : ({p : Fin ϱ × Fin ϱ // p.1 < p.2} → ℂ) × (Fin ϱ → ℝ)) :
    besselMuOfFreeCoords (x, q) =
      besselMuOfFreeCoords ((0 : Fin ϱ → κ → ℂ), q) + besselMuOfFreeCoords (x, 0) := by
  ext a b
  simp only [besselMuOfFreeCoords_apply, Matrix.add_apply]
  split_ifs <;> simp [besselOmegaOfFreeCoords, Matrix.mul_apply] <;> ring

/-- The free coordinates `(0, q)` have `μ = -S` for the skew-Hermitian matrix
`S = skewAdjointOfStrictUpper q₁ + diag(i q₂)`, with entries `q₁(a, b)` above the diagonal and
`i q₂(a)` on it. -/
theorem neg_besselMuOfFreeCoords_zero_mk
    (q : ({p : Fin ϱ × Fin ϱ // p.1 < p.2} → ℂ) × (Fin ϱ → ℝ)) :
    -besselMuOfFreeCoords ((0 : Fin ϱ → κ → ℂ), q) =
      skewAdjointOfStrictUpper q.1 + Matrix.diagonal fun a ↦ Complex.I * q.2 a := by
  ext a b
  rcases lt_trichotomy a b with h | rfl | h
  · simp [besselMuOfFreeCoords_apply, h, h.ne]
  · simp [besselMuOfFreeCoords_apply, besselOmegaOfFreeCoords, Matrix.mul_apply]
  · simp [besselMuOfFreeCoords_apply, besselOmegaOfFreeCoords, Matrix.mul_apply, h, h.ne',
      h.not_gt]

/-- The free entries of the Eichler matrix attached to free coordinates `c` are `c`. -/
@[simp]
theorem besselFreeEntries_besselEichler_besselOmegaOfFreeCoords_besselMuOfFreeCoords [DecidableEq κ]
    (c : BesselFreeCoords ϱ κ) :
    besselFreeEntries (besselEichler (besselOmegaOfFreeCoords c) (besselMuOfFreeCoords c)) = c := by
  have hW := (isHermitian_conjTranspose_mul_self (besselOmegaOfFreeCoords c)).apply
  refine Prod.ext (funext₂ fun a i ↦ ?_) (Prod.ext (funext fun p ↦ ?_) (funext fun a ↦ ?_))
  · simp [besselFreeEntries_def, besselEichler_def, besselOmegaOfFreeCoords]
  · simp [besselFreeEntries_def, besselEichler_def, besselMuOfFreeCoords, p.property]
  · simp [besselFreeEntries_def, besselEichler_def, besselMuOfFreeCoords,
      Complex.conj_eq_iff_im.1 (hW a a)]

/-- For `μ + μᴴ = ωᴴ ω`, the free entries of the Eichler matrix of `(ω, μ)` give back `μ`. -/
@[simp] theorem besselMuOfFreeCoords_besselFreeEntries_besselEichler [DecidableEq κ]
    {ω : Matrix κ (Fin ϱ) ℂ} {μ : Matrix (Fin ϱ) (Fin ϱ) ℂ} (h : μ + μᴴ = ωᴴ * ω) :
    besselMuOfFreeCoords (besselFreeEntries (besselEichler ω μ)) = μ := by
  ext a b
  have hab := congrFun₂ h a b
  simp only [Matrix.add_apply, conjTranspose_apply, Complex.star_def] at hab
  rw [besselMuOfFreeCoords, of_apply, besselOmegaOfFreeCoords_besselFreeEntries_besselEichler]
  rcases lt_trichotomy a b with h | rfl | h
  · simp [besselFreeEntries_def, besselEichler_def, h]
  · -- the diagonal: `2 Re μ_aa = (ωᴴ ω)_aa`, a real number
    simp only [Complex.ext_iff, Complex.add_re, Complex.add_im, Complex.conj_re,
      Complex.conj_im] at hab
    simp [besselFreeEntries_def, besselEichler_def, Complex.ext_iff, ← hab.1, ← hab.2]
  · simp only [h.not_gt, ↓reduceDIte, h, besselEichler_def, besselFreeEntries_def,
      fromBlocks_apply₁₂, fromCols_apply_inl, conjTranspose_apply, RCLike.star_def,
      fromCols_apply_inr, Matrix.neg_apply, Complex.neg_im, star_neg]
    linear_combination -hab

/-- The **correction term of the product law of `U⁰` in the free entries**: for the free entries
`x = c₁(u)` and `y = c₁(v)` at the positions `(e_a, x_i)` and the matrix `P = x yᴴ`, with entries
`P_{ab} = Σ_i x_{ai} conj(y_{bi})`, the entries `-P_{ab}` for `a < b` and the real numbers
`-Im P_{aa}`. These are the free entries of `-ω(u)ᴴ ω(v)`. -/
def besselFreeCoordsMulCorrection (x y : Fin ϱ → κ → ℂ) :
    ({p : Fin ϱ × Fin ϱ // p.1 < p.2} → ℂ) × (Fin ϱ → ℝ) :=
  (fun p ↦ -(Matrix.of x * (Matrix.of y)ᴴ) p.val.1 p.val.2,
    fun a ↦ -((Matrix.of x * (Matrix.of y)ᴴ) a a).im)

/-- The defining equation of `TauCeti.besselFreeCoordsMulCorrection`. -/
theorem besselFreeCoordsMulCorrection_def (x y : Fin ϱ → κ → ℂ) :
    besselFreeCoordsMulCorrection x y =
      (fun p ↦ -(Matrix.of x * (Matrix.of y)ᴴ) p.val.1 p.val.2,
        fun a ↦ -((Matrix.of x * (Matrix.of y)ᴴ) a a).im) :=
  (rfl)

/-- The entry of the correction term at `(a, b)` with `a < b` is `-Σ_i x_{ai} conj(y_{bi})`. -/
@[simp] theorem besselFreeCoordsMulCorrection_fst_apply (x y : Fin ϱ → κ → ℂ)
    (p : {p : Fin ϱ × Fin ϱ // p.1 < p.2}) :
    (besselFreeCoordsMulCorrection x y).1 p = -∑ i, x p.val.1 i * star (y p.val.2 i) := by
  simp [besselFreeCoordsMulCorrection_def, Matrix.mul_apply]

/-- The entry of the correction term at `a` is `-Im Σ_i x_{ai} conj(y_{ai})`. -/
@[simp] theorem besselFreeCoordsMulCorrection_snd_apply (x y : Fin ϱ → κ → ℂ) (a : Fin ϱ) :
    (besselFreeCoordsMulCorrection x y).2 a = -(∑ i, x a i * star (y a i)).im := by
  simp [besselFreeCoordsMulCorrection_def, Matrix.mul_apply]

/-- The correction term vanishes when its first argument does. -/
@[simp] theorem besselFreeCoordsMulCorrection_zero_left (y : Fin ϱ → κ → ℂ) :
    besselFreeCoordsMulCorrection 0 y = 0 := by
  ext <;> simp

/-- The correction term vanishes when its second argument does. -/
@[simp] theorem besselFreeCoordsMulCorrection_zero_right (x : Fin ϱ → κ → ℂ) :
    besselFreeCoordsMulCorrection x 0 = 0 := by
  ext <;> simp

/-- The correction term depends continuously on the free entries. -/
@[fun_prop]
theorem _root_.Continuous.besselFreeCoordsMulCorrection {X : Type*} [TopologicalSpace X]
    {x y : X → Fin ϱ → κ → ℂ} (hx : Continuous x) (hy : Continuous y) :
    Continuous fun t ↦ besselFreeCoordsMulCorrection (x t) (y t) := by
  simp only [besselFreeCoordsMulCorrection_def, Matrix.mul_apply, conjTranspose_apply, of_apply]
  fun_prop

variable [DecidableEq κ]

/-- **The free coordinates identify `TauCeti.BesselFreeCoords ϱ κ` with the coordinates `(ω, μ)`
of `U⁰`**, the pairs with `μ + μᴴ = ωᴴ ω`. The inverse sends `(ω, μ)` to the free entries of its
Eichler matrix. -/
noncomputable def besselFreeCoordsEquivEichlerParams :
    BesselFreeCoords ϱ κ ≃ besselEichlerParams ℂ ϱ κ where
  toFun c := ⟨(besselOmegaOfFreeCoords c, besselMuOfFreeCoords c),
    mem_besselEichlerParams.2 (besselMuOfFreeCoords_add_conjTranspose c)⟩
  invFun p := besselFreeEntries (besselEichler p.val.1 p.val.2)
  left_inv := besselFreeEntries_besselEichler_besselOmegaOfFreeCoords_besselMuOfFreeCoords
  right_inv p := Subtype.ext (Prod.ext (besselOmegaOfFreeCoords_besselFreeEntries_besselEichler _ _)
    (besselMuOfFreeCoords_besselFreeEntries_besselEichler (mem_besselEichlerParams.1 p.property)))

/-- The pair attached to free coordinates `c` is `(ω, μ)` as given by
`TauCeti.besselOmegaOfFreeCoords` and `TauCeti.besselMuOfFreeCoords`. -/
@[simp] theorem coe_besselFreeCoordsEquivEichlerParams_apply (c : BesselFreeCoords ϱ κ) :
    (besselFreeCoordsEquivEichlerParams c : Matrix κ (Fin ϱ) ℂ × Matrix (Fin ϱ) (Fin ϱ) ℂ) =
      (besselOmegaOfFreeCoords c, besselMuOfFreeCoords c) :=
  (rfl)

/-- The free coordinates attached to a pair `(ω, μ)` are the free entries of its Eichler matrix. -/
@[simp] theorem besselFreeCoordsEquivEichlerParams_symm_apply (p : besselEichlerParams ℂ ϱ κ) :
    besselFreeCoordsEquivEichlerParams.symm p = besselFreeEntries (besselEichler p.val.1 p.val.2) :=
  (rfl)

/-- Reading the free entries off the coordinates `(ω, μ)` of `u ∈ U⁰` gives the free entries of
`u`. -/
private theorem besselFreeEntries_eq_symm_besselU0Equiv {N : ℂ} (hN : IsLeftRegular N)
    (u : besselU0 ϱ (middleGram (κ := κ) N)) :
    besselFreeCoordsEquivEichlerParams.symm (besselU0EquivEichlerParams hN u) =
      besselFreeEntries ((u : GL (BesselIndex ϱ κ) ℂ) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) := by
  rw [besselFreeCoordsEquivEichlerParams_symm_apply, coe_besselU0EquivEichlerParams_apply,
    besselEichler_besselOmega_besselMu hN u.property]

/-- **The free entries are a homeomorphism from `U⁰` onto `TauCeti.BesselFreeCoords ϱ κ`**, for the
split form of `diag(1_κ, -N)` with `N ≠ 0`. -/
noncomputable def besselU0FreeEntriesHomeomorph {N : ℂ} (hN : N ≠ 0) :
    besselU0 ϱ (middleGram (κ := κ) N) ≃ₜ BesselFreeCoords ϱ κ where
  toEquiv :=
    (besselU0EquivEichlerParams (mul_right_injective₀ hN)).trans
      besselFreeCoordsEquivEichlerParams.symm
  continuous_toFun :=
    (continuous_congr fun u ↦
      (besselFreeEntries_eq_symm_besselU0Equiv (mul_right_injective₀ hN) u).symm).1 <|
      continuous_besselFreeEntries.comp
        (Units.continuous_val.comp (continuous_subtypeVal.comp continuous_subtypeVal))
  continuous_invFun := by
    refine Topology.IsInducing.subtypeVal.continuous_iff.2 <|
      Topology.IsInducing.subtypeVal.continuous_iff.2 <| Units.continuous_iff.2 ⟨?_, ?_⟩
    · refine (continuous_congr fun c ↦ ?_).1
        (continuous_besselOmegaOfFreeCoords.matrix_besselEichler continuous_besselMuOfFreeCoords)
      simp
    · refine (continuous_congr fun c ↦ ?_).1
        (continuous_besselOmegaOfFreeCoords.neg.matrix_besselEichler
          ((continuous_besselOmegaOfFreeCoords.matrix_conjTranspose.matrix_mul
            continuous_besselOmegaOfFreeCoords).sub continuous_besselMuOfFreeCoords))
      simp only [Function.comp_apply, Equiv.invFun_as_coe, Equiv.symm_trans_apply,
        Equiv.symm_symm, besselU0EquivEichlerParams_symm_apply]
      exact (coe_inv_besselEichlerU0 N _).symm

/-- The homeomorphism `TauCeti.besselU0FreeEntriesHomeomorph` sends `u` to its free entries. -/
@[simp] theorem besselU0FreeEntriesHomeomorph_apply {N : ℂ} (hN : N ≠ 0)
    (u : besselU0 ϱ (middleGram (κ := κ) N)) :
    besselU0FreeEntriesHomeomorph hN u =
      besselFreeEntries ((u : GL (BesselIndex ϱ κ) ℂ) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) :=
  besselFreeEntries_eq_symm_besselU0Equiv (mul_right_injective₀ hN) u

/-- The inverse of `TauCeti.besselU0FreeEntriesHomeomorph` sends free coordinates `c` to the
Eichler matrix of `(TauCeti.besselOmegaOfFreeCoords c, TauCeti.besselMuOfFreeCoords c)`. -/
@[simp] theorem besselU0FreeEntriesHomeomorph_symm_apply {N : ℂ} (hN : N ≠ 0)
    (c : BesselFreeCoords ϱ κ) :
    (besselU0FreeEntriesHomeomorph (κ := κ) hN).symm c =
      besselEichlerU0 N (besselMuOfFreeCoords_add_conjTranspose c) := by
  rw [← Homeomorph.coe_symm_toEquiv]
  simp only [besselU0FreeEntriesHomeomorph, Equiv.symm_trans_apply, Equiv.symm_symm,
    besselU0EquivEichlerParams_symm_apply, coe_besselFreeCoordsEquivEichlerParams_apply]

/-- The coordinate `ω(u)` of `u ∈ U⁰` is given by its free entries. -/
@[simp] theorem besselOmegaOfFreeCoords_besselFreeEntries {N : ℂ}
    (u : besselU0 ϱ (middleGram (κ := κ) N)) :
    besselOmegaOfFreeCoords (besselFreeEntries ((u : GL (BesselIndex ϱ κ) ℂ) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)) =
      besselOmega ((u : GL (BesselIndex ϱ κ) ℂ) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) := by
  ext i a
  simp [besselFreeEntries_def, apply_inl_x_of_mem_besselU0 u.property]

/-- The coordinate `μ(u)` of `u ∈ U⁰` is given by its free entries. -/
@[simp] theorem besselMuOfFreeCoords_besselFreeEntries {N : ℂ}
    (u : besselU0 ϱ (middleGram (κ := κ) N)) :
    besselMuOfFreeCoords (besselFreeEntries ((u : GL (BesselIndex ϱ κ) ℂ) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)) =
      besselMu ((u : GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) := by
  ext a b
  have hab := congrFun₂ (besselMu_add_conjTranspose ((mem_besselU0 ϱ _).mp u.property).2) a b
  simp only [Matrix.add_apply, conjTranspose_apply, Complex.star_def] at hab
  rw [besselMuOfFreeCoords, of_apply, besselOmegaOfFreeCoords_besselFreeEntries]
  rcases lt_trichotomy a b with h | rfl | h
  · simp [besselFreeEntries_def, h]
  · -- the diagonal: `2 Re μ_aa = (ωᴴ ω)_aa`, a real number
    simp only [Complex.ext_iff, Complex.add_re, Complex.add_im, Complex.conj_re,
      Complex.conj_im] at hab
    simp [besselFreeEntries_def, Complex.ext_iff, ← hab.1, ← hab.2]
  · simp only [h.not_gt, ↓reduceDIte, h, besselFreeEntries_def, besselMu_apply,
      RCLike.star_def, map_neg] at hab ⊢
    linear_combination -hab

/-- **The free entries are injective on `U⁰`**, for the split form of `diag(1_κ, -N)` with
`N ≠ 0`. -/
theorem injective_besselFreeEntries {N : ℂ} (hN : N ≠ 0) :
    Function.Injective fun u : besselU0 ϱ (middleGram (κ := κ) N) ↦
      besselFreeEntries ((u : GL (BesselIndex ϱ κ) ℂ) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) := by
  simpa only [← besselU0FreeEntriesHomeomorph_apply hN] using
    (besselU0FreeEntriesHomeomorph (κ := κ) hN).injective

/-- **The product law of `U⁰` in the free entries**, for the split form of `diag(1_κ, -N)`:
`c(uv) = c(u) + c(v) + (0, q(c₁(u), c₁(v)))`, with `q` the correction term
`TauCeti.besselFreeCoordsMulCorrection`. It is the composition law
`μ(uv) = μ(u) + μ(v) + ω(u)ᴴ ω(v)` of the coordinates `(ω, μ)`, read in the free entries. -/
theorem besselFreeEntries_mul {N : ℂ} (u v : besselU0 ϱ (middleGram (κ := κ) N)) :
    besselFreeEntries (((u * v : besselU0 ϱ (middleGram (κ := κ) N)) : GL (BesselIndex ϱ κ) ℂ) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) =
      besselFreeEntries ((u : GL (BesselIndex ϱ κ) ℂ) :
          Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) +
        besselFreeEntries ((v : GL (BesselIndex ϱ κ) ℂ) :
          Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) +
        (0, besselFreeCoordsMulCorrection
          (besselFreeEntries ((u : GL (BesselIndex ϱ κ) ℂ) :
            Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)).1
          (besselFreeEntries ((v : GL (BesselIndex ϱ κ) ℂ) :
            Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)).1) := by
  have hv := ((mem_besselU0 ϱ _).mp v.property).2
  have hω := besselOmega_mul (besselU0_le_besselU ϱ _ u.property) hv
  have hμ := besselMu_mul u.property hv
  -- the free entries of `w ∈ U⁰` are `star (ω_{ia})`, `-μ_{ab}` and `-Im μ_{aa}`
  have hc (w : besselU0 ϱ (middleGram (κ := κ) N)) :
      besselFreeEntries ((w : GL (BesselIndex ϱ κ) ℂ) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) =
      (fun a i ↦ star (besselOmega ((w : GL (BesselIndex ϱ κ) ℂ) :
          Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) i a),
        fun p ↦ -besselMu ((w : GL (BesselIndex ϱ κ) ℂ) :
          Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) p.val.1 p.val.2,
        fun a ↦ -(besselMu ((w : GL (BesselIndex ϱ κ) ℂ) :
          Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) a a).im) := by
    simp [besselFreeEntries_def, apply_inl_x_of_mem_besselU0 w.property, besselMu_apply]
  rw [hc, hc u, hc v, Subgroup.coe_mul, hω, hμ]
  refine Prod.ext (funext₂ fun a i ↦ ?_) (Prod.ext (funext fun p ↦ ?_) (funext fun a ↦ ?_)) <;>
    simp [Matrix.mul_apply] <;> ring

variable (ϱ κ) in
/-- The measure `μ⁰` on `U⁰`: the pull-back of Lebesgue measure on `TauCeti.BesselFreeCoords ϱ κ`
along the free entries. -/
noncomputable def besselU0Volume (N : ℂ) [MeasurableSpace (besselU0 ϱ (middleGram (κ := κ) N))] :
    Measure (besselU0 ϱ (middleGram (κ := κ) N)) :=
  volume.comap fun u ↦
    besselFreeEntries ((u : GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)

/-- The defining equation of `TauCeti.besselU0Volume`. -/
theorem besselU0Volume_def (N : ℂ) [MeasurableSpace (besselU0 ϱ (middleGram (κ := κ) N))] :
    besselU0Volume ϱ κ N = volume.comap fun u : besselU0 ϱ (middleGram (κ := κ) N) ↦
      besselFreeEntries
        ((u : GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) :=
  (rfl)

/-- **The free entries carry `μ⁰` to Lebesgue measure**, as the measurable equivalence
`TauCeti.besselU0FreeEntriesHomeomorph`, for the split form of `diag(1_κ, -N)` with `N ≠ 0`. -/
theorem measurePreserving_besselU0FreeEntriesHomeomorph {N : ℂ} (hN : N ≠ 0)
    [MeasurableSpace (besselU0 ϱ (middleGram (κ := κ) N))]
    [BorelSpace (besselU0 ϱ (middleGram (κ := κ) N))] :
    MeasurePreserving (besselU0FreeEntriesHomeomorph (ϱ := ϱ) (κ := κ) hN).toMeasurableEquiv
      (besselU0Volume ϱ κ N) volume := by
  have hf := funext (besselU0FreeEntriesHomeomorph_apply (ϱ := ϱ) (κ := κ) hN)
  have he := (besselU0FreeEntriesHomeomorph (ϱ := ϱ) (κ := κ) hN).measurableEmbedding
  refine ⟨(besselU0FreeEntriesHomeomorph hN).toMeasurableEquiv.measurable, ?_⟩
  rw [Homeomorph.toMeasurableEquiv_coe, besselU0Volume_def, ← hf, he.map_comap,
    Homeomorph.range_coe, Measure.restrict_univ]

variable (ϱ κ) in
/-- **`μ⁰` is the image of Lebesgue measure under the inverse of the free entries**, for the split
form of `diag(1_κ, -N)` with `N ≠ 0`. -/
theorem besselU0Volume_eq_map {N : ℂ} (hN : N ≠ 0)
    [MeasurableSpace (besselU0 ϱ (middleGram (κ := κ) N))]
    [BorelSpace (besselU0 ϱ (middleGram (κ := κ) N))] :
    besselU0Volume ϱ κ N = volume.map (besselU0FreeEntriesHomeomorph hN).symm := by
  rw [← Homeomorph.toMeasurableEquiv_symm_coe,
    ((measurePreserving_besselU0FreeEntriesHomeomorph hN).symm _).map_eq]

/-- **`μ⁰` is σ-finite**, being the pull-back of Lebesgue measure along the continuous free
entries. -/
instance sigmaFinite_besselU0Volume {N : ℂ} [MeasurableSpace (besselU0 ϱ (middleGram (κ := κ) N))]
    [OpensMeasurableSpace (besselU0 ϱ (middleGram (κ := κ) N))] :
    SigmaFinite (besselU0Volume ϱ κ N) := by
  rw [besselU0Volume_def]
  exact SigmaFinite.comap _ (continuous_besselFreeEntries.comp (Units.continuous_val.comp
    (continuous_subtypeVal.comp continuous_subtypeVal))).measurable.nullMeasurable

end TauCeti
