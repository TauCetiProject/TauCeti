/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.HyperbolicBasis
public import TauCeti.MeasureTheory.Measure.HermitianPlace.Complex
public import TauCeti.MeasureTheory.Measure.HermitianPlace.Disintegration
public import TauCeti.MeasureTheory.Measure.HermitianPlace.Quadric
import Mathlib.Topology.UrysohnsLemma
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Volume
import TauCeti.LinearAlgebra.Matrix.Hermitian.HyperbolicBasis
import TauCeti.MeasureTheory.Measure.HermitianPlace.SphereFibres
import TauCeti.Topology.Algebra.Star.SkewAdjoint
import TauCeti.Topology.MetricSpace.Polish.LocallyCompact

/-!
# Fibre measures of the standard hermitian form

Let `A` be a place (`TauCeti.HermitianPlace`). The **norm fibre measures** on `A^κ` are the measures
`dx / d(x*x)`: the disintegration of the Haar measure along the standard form `x ↦ x*x`, indexed by
the skew elements `β = δ x*x` (`TauCeti.HermitianPlace.normFiberMeasure`). A disintegration is
unique, so they are determined once one exists. It exists when `#κ ≥ 2` and `-1 = star c * c` for
some `c`: the standard form then splits off a hyperbolic plane, and the fibre measures are images
of the quadric measures of that plane plus an orthonormal part. At the complex place `-1` is not of
this form, but the disintegration by spheres exists for `#κ ≥ 2`.

The members of any disintegration along a form are carried by its quadrics, for every parameter and
not only for almost every one. So the norm fibre measure of `β` is carried by the sphere
`x*x = δ⁻¹β`, and that of `δr`, for a self-adjoint `r`, by the sphere `x*x = r`.

## Main definitions

* `TauCeti.HermitianPlace.normFiberMeasure`: the fibre measures of `x ↦ x*x` on `A^κ`.

## Main results

* `TauCeti.HermitianPlace.IsDisintegration.lintegral_eq_zero`: the member at `β` of a disintegration
  along `J` gives integral zero to test functions supported off the quadric `x*Jx = δ⁻¹β`.
* `TauCeti.HermitianPlace.IsDisintegration.ae_star_dotProduct_mulVec`: a disintegration along `J`
  is carried, at every `β`, by the quadric `x*Jx = δ⁻¹β`.
* `TauCeti.HyperbolicBasis.isDisintegration_map_quadricMeasure`: a hyperbolic basis for `T`, with
  `det T` a unit of modulus `1`, carries quadric measures to a disintegration of the Haar measure
  along `T`.
* `TauCeti.nonempty_hyperbolicBasis_one`: the standard form of rank at least two has a hyperbolic
  basis when `-1 = star c * c` and `1 = τ + star τ`.
* `TauCeti.HermitianPlace.isDisintegration_normFiberMeasure`,
  `TauCeti.HermitianPlace.isDisintegration_normFiberMeasure_complex`: the norm fibre measures
  disintegrate the Haar measure.
* `TauCeti.HyperbolicBasis.normFiberMeasure_eq_map`: the norm fibre measures in a hyperbolic basis.
* `TauCeti.HermitianPlace.ae_normFiberMeasure`,
  `TauCeti.HermitianPlace.ae_normFiberMeasure_quadricIndex`: the norm fibre measures are carried by
  the spheres `x*x = δ⁻¹β`, or `x*x = r` for a self-adjoint `r`.

## Attribution

Adapted from https://github.com/leanprover-community/riemann-hypothesis at commit bc0e48a9c6
(Apache 2.0), files `src/New/Spanning/Frames/FiberMeasures.lean`, declarations
`New.Floors.Place.normFiberMeasure`, `New.Floors.IntegralPlace.isDisintegration_normFiberMeasure`,
`New.Floors.IntegralPlace.normFiberMeasure_eq_map` and
`New.Floors.IntegralPlace.ae_normFiberMeasure_dotProduct_eq`, and
`src/Lib/SiegelWeil/OneVector/StandardQuadrics.lean`, declaration
`New.Floors.IntegralPlace.isDisintegration_of_hyperbolic_basis`. There `A` is a finite place; here
only the element `c` is used, and the statement about the carrier is proved for all disintegrations.
-/

public section

open MeasureTheory Matrix Set
open scoped ENNReal NNReal CompactlySupported

namespace TauCeti

variable {A : Type*} [CommRing A] [StarRing A]

/-- When `star c * c = -1` and `τ + star τ = 1`, the standard form on `A^κ`, `#κ ≥ 2`, has a
hyperbolic basis: one hyperbolic pair and `#κ - 2` orthonormal vectors. -/
theorem nonempty_hyperbolicBasis_one {κ : Type*} [Fintype κ] [DecidableEq κ]
    (hκ : 2 ≤ Fintype.card κ) {c τ : A} (hc : star c * c = -1) (hτ : τ + star τ = 1) :
    Nonempty (HyperbolicBasis (1 : Matrix κ κ A) (Fin (Fintype.card κ - 2)) 0) := by
  obtain ⟨B, hB⟩ := exists_conjTranspose_mul_eq_fromBlocks_hyperbolic hκ hc hτ
  -- put the two vectors of the hyperbolic pair first and last
  let col : SplitIndex 1 (SplitIndex 0 (Fin (Fintype.card κ - 2))) →
      Fin 2 ⊕ Fin (Fintype.card κ - 2) :=
    Sum.elim (fun _ ↦ .inl 0)
      (Sum.elim (Sum.elim Fin.elim0 (Sum.elim .inr Fin.elim0)) fun _ ↦ .inl 1)
  refine ⟨⟨B.submatrix id col, ?_, ?_⟩⟩
  · rw [Matrix.mul_one, conjTranspose_submatrix,
      ← submatrix_mul _ _ col id col Function.bijective_id, hB]
    ext (i | (i | i | i) | i) (j | (j | j | j) | j) <;>
      first
        | exact i.elim0
        | exact j.elim0
        | simp [col, splitGram, Matrix.one_apply, eq_iff_true_of_subsingleton]
  · simp
    omega

variable [TopologicalSpace A] [IsTopologicalRing A] [LocallyCompactSpace A] [MeasureSpace A]
  (P : HermitianPlace A) [ContinuousStar A] [T2Space A] [SecondCountableTopology A] [BorelSpace A]

/-- A hyperbolic basis `F` of `A^μ` for `T`, with `det T` a unit of modulus `1`, carries the
quadric measures of its first hyperbolic plane plus the other basis vectors to a disintegration of
the Haar measure of `A^μ` along `T`. -/
theorem HyperbolicBasis.isDisintegration_map_quadricMeasure {μ ι : Type*} [Fintype μ]
    [DecidableEq μ] [Fintype ι] [DecidableEq ι] {T : Matrix μ μ A} {m : ℕ}
    (F : HyperbolicBasis T ι m) {u : Aˣ} (hu : T.det = u) (h_mod : distribHaarChar A u = 1) :
    P.IsDisintegration T volume fun β ↦
      (P.quadricMeasure (splitGram m (1 : Matrix ι ι A)) β).map F.basisMatrix.mulVec := by
  -- the Gram matrix of `F` has square one, which gives a left inverse of `F`
  have h_left : splitGram 1 (splitGram m (1 : Matrix ι ι A)) * (F.basisMatrixᴴ * T) *
      F.basisMatrix = 1 := by
    rw [Matrix.mul_assoc, F.gram_eq, splitGram_mul_splitGram, splitGram_mul_splitGram]
    simp [fromBlocks_one]
  have h := (P.isDisintegration_quadricMeasure
    (isHermitian_hyperbolicGram (κ := Fin m) (isHermitian_one (n := ι) (α := A)))).map P
    F.gram_eq h_left
  have h_vol := (F.measurePreserving_mulVec P hu h_mod).map_eq
  rwa [h_vol] at h

namespace HermitianPlace

variable {P} {ι : Type*} [Fintype ι]

/-- A compactly supported continuous `f ≥ 0` whose support does not meet the quadric `x*Jx = δ⁻¹β`
has integral zero against the member at `β` of a disintegration along `J`. The integration formula
gives this for almost every parameter near `β`, and continuity in the parameter for `β` itself. -/
theorem IsDisintegration.lintegral_eq_zero {J : Matrix ι ι A} {μ : Measure (ι → A)}
    {l : skewAdjoint A → Measure (ι → A)} (hl : P.IsDisintegration J μ l) {β : skewAdjoint A}
    {f : C_c(ι → A, ℝ≥0)} (hf : ∀ x ∈ tsupport f, star x ⬝ᵥ J *ᵥ x ≠ ↑P.δ⁻¹ * β) :
    ∫⁻ x, f x ∂l β = 0 := by
  have := P.isAddHaarMeasure_ν
  let q : (ι → A) → A := fun x ↦ star x ⬝ᵥ J *ᵥ x
  have hq : Continuous q :=
    continuous_star.dotProduct (continuous_const.matrix_mulVec continuous_id)
  -- the values of the form on the support of `f` stay away from `δ⁻¹β`
  let C : Set A := q '' tsupport f
  have hC : IsClosed C := (f.hasCompactSupport.isCompact.image hq).isClosed
  let W : Set (skewAdjoint A) := {γ | (↑P.δ⁻¹ * γ : A) ∉ C}
  have hW : IsOpen W := hC.isOpen_compl.preimage (by fun_prop)
  have hβ : β ∈ W := fun ⟨x, hx, hxβ⟩ ↦ hf x hx hxβ
  let g : skewAdjoint A → ℝ≥0∞ := fun γ ↦ ∫⁻ x, f x ∂l γ
  have hg : Continuous g := hl.continuous_lintegral f
  -- so the integral of `f` vanishes for almost every parameter in the open set `W`
  have h_int : ∫⁻ γ, W.indicator g γ ∂P.ν = 0 := by
    have h := hl.lintegral_eq (fun p ↦ Cᶜ.indicator 1 p.1 * f p.2)
      (((measurable_one.indicator hC.measurableSet.compl).comp measurable_fst).mul (by fun_prop))
    have h_left (x : ι → A) : Cᶜ.indicator (1 : A → ℝ≥0∞) (q x) * f x = 0 := by
      by_cases hx : x ∈ tsupport f
      · simp [C, mem_image_of_mem q hx]
      · simp [image_eq_zero_of_notMem_tsupport hx]
    have h_right (γ : skewAdjoint A) :
        ∫⁻ x, Cᶜ.indicator (1 : A → ℝ≥0∞) (↑P.δ⁻¹ * γ) * f x ∂l γ = W.indicator g γ := by
      by_cases hγ : (↑P.δ⁻¹ * γ : A) ∈ C <;> simp [W, g, hγ]
    simpa only [q, h_left, h_right, lintegral_zero, eq_comm] using h
  -- and by continuity for every parameter in `W`
  have h_null : P.ν (W ∩ {γ | g γ ≠ 0}) = 0 := by
    have h := (lintegral_eq_zero_iff (hg.measurable.indicator hW.measurableSet)).1 h_int
    refine measure_mono_null (fun γ hγ ↦ ?_) (ae_iff.1 h)
    simpa [indicator_of_mem hγ.1] using hγ
  have h_empty := (hW.inter (isOpen_ne_fun hg continuous_const)).measure_eq_zero_iff P.ν |>.1 h_null
  by_contra h
  exact (h_empty ▸ (⟨hβ, h⟩ : β ∈ W ∩ {γ | g γ ≠ 0}) : β ∈ (∅ : Set _))

/-- The members of a disintegration along `J` are carried by the quadrics of `J`: for **every** skew
`β`, almost every `x` for `l β` satisfies `x*Jx = δ⁻¹β`. -/
theorem IsDisintegration.ae_star_dotProduct_mulVec {J : Matrix ι ι A} {μ : Measure (ι → A)}
    {l : skewAdjoint A → Measure (ι → A)} (hl : P.IsDisintegration J μ l) (β : skewAdjoint A) :
    ∀ᵐ x ∂l β, star x ⬝ᵥ J *ᵥ x = ↑P.δ⁻¹ * β := by
  have := polishSpace_of_weaklyLocallyCompactSpace A
  have := hl.regular P β
  have h_open : IsOpen {x : ι → A | ¬ star x ⬝ᵥ J *ᵥ x = ↑P.δ⁻¹ * β} :=
    isOpen_ne_fun (continuous_star.dotProduct (continuous_const.matrix_mulVec continuous_id))
      continuous_const
  -- it suffices to show that a compact set `K` off the quadric has measure zero
  rw [ae_iff, h_open.measure_eq_iSup_isCompact]
  simp only [ENNReal.iSup_eq_zero]
  intro K hK hK_comp
  -- take `f` equal to `1` on `K` with support off the quadric
  obtain ⟨φ, hφ_one, hφ_comp, hφ_supp, -⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK_comp h_open hK
  let f : C_c(ι → A, ℝ≥0) :=
    ⟨⟨fun x ↦ (φ x).toNNReal, by fun_prop⟩,
      HasCompactSupport.comp_left (g := Real.toNNReal) hφ_comp Real.toNNReal_zero⟩
  have hf_supp : tsupport f ⊆ tsupport φ :=
    closure_mono (Function.support_comp_subset Real.toNNReal_zero φ)
  refine le_antisymm ?_ zero_le
  calc
    l β K = ∫⁻ _ in K, 1 ∂l β := by simp
    _ ≤ ∫⁻ x in K, f x ∂l β :=
      setLIntegral_mono' hK_comp.measurableSet fun x hx ↦ by simp [f, hφ_one hx]
    _ ≤ ∫⁻ x, f x ∂l β := setLIntegral_le_lintegral K _
    _ = 0 := hl.lintegral_eq_zero fun x hx ↦ hφ_supp (hf_supp hx)

variable (P) (κ : Type*) [Fintype κ] [DecidableEq κ]

open Classical in
/-- The **norm fibre measures** `dx / d(x*x)` on `A^κ`: the disintegration of the Haar measure along
the standard form `x ↦ x*x`, indexed by the skew elements `β = δ x*x`, if there is one, and `0`
otherwise. There is at most one (`TauCeti.HermitianPlace.IsDisintegration.normFiberMeasure_eq`). -/
noncomputable def normFiberMeasure : skewAdjoint A → Measure (κ → A) :=
  if h : ∃ l, P.IsDisintegration (1 : Matrix κ κ A) volume l then h.choose else 0

variable {P κ}

omit [ContinuousStar A] [T2Space A] [SecondCountableTopology A] [BorelSpace A] in
/-- If the Haar measure of `A^κ` has a disintegration along the standard form, then the norm fibre
measures are one. -/
theorem IsDisintegration.isDisintegration_normFiberMeasure {l : skewAdjoint A → Measure (κ → A)}
    (hl : P.IsDisintegration (1 : Matrix κ κ A) volume l) :
    P.IsDisintegration (1 : Matrix κ κ A) volume (P.normFiberMeasure κ) := by
  have h : ∃ l, P.IsDisintegration (1 : Matrix κ κ A) volume l := ⟨l, hl⟩
  rw [normFiberMeasure, dite_eq_left h]
  exact h.choose_spec

/-- Every disintegration of the Haar measure of `A^κ` along the standard form is given by the norm
fibre measures. -/
theorem IsDisintegration.normFiberMeasure_eq {l : skewAdjoint A → Measure (κ → A)}
    (hl : P.IsDisintegration (1 : Matrix κ κ A) volume l) : P.normFiberMeasure κ = l :=
  have := polishSpace_of_weaklyLocallyCompactSpace A
  hl.isDisintegration_normFiberMeasure.unique P hl

/-- In a hyperbolic basis of `A^κ` for the standard form, the norm fibre measures are the quadric
measures of the first hyperbolic plane plus the other basis vectors. -/
theorem _root_.TauCeti.HyperbolicBasis.normFiberMeasure_eq_map [DecidableEq ι] {m : ℕ}
    (F : HyperbolicBasis (1 : Matrix κ κ A) ι m) (β : skewAdjoint A) :
    P.normFiberMeasure κ β =
      (P.quadricMeasure (splitGram m (1 : Matrix ι ι A)) β).map F.basisMatrix.mulVec :=
  congrFun (F.isDisintegration_map_quadricMeasure P (u := 1) (by simp)
    (map_one _)).normFiberMeasure_eq β

variable (P) in
/-- If `#κ ≥ 2` and `-1 = star c * c`, then the norm fibre measures disintegrate the Haar measure of
`A^κ` along the standard form. -/
theorem isDisintegration_normFiberMeasure (hκ : 2 ≤ Fintype.card κ) {c : A}
    (hc : star c * c = -1) :
    P.IsDisintegration (1 : Matrix κ κ A) volume (P.normFiberMeasure κ) :=
  have ⟨F⟩ := nonempty_hyperbolicBasis_one hκ hc P.τ_add_star
  (F.isDisintegration_map_quadricMeasure P (u := 1) (by simp)
    (map_one _)).isDisintegration_normFiberMeasure

/-- At the complex place the norm fibre measures disintegrate the Haar measure of `ℂ^κ` along the
standard form when `#κ ≥ 2`. -/
theorem isDisintegration_normFiberMeasure_complex (hκ : 2 ≤ Fintype.card κ) :
    complex.IsDisintegration (1 : Matrix κ κ ℂ) volume (complex.normFiberMeasure κ) :=
  have ⟨_, _, hl, _⟩ := exists_isDisintegration_complex_one hκ
  hl.isDisintegration_normFiberMeasure

variable (P κ) in
/-- The norm fibre measure of `β` is carried by the sphere `x*x = δ⁻¹β`. -/
theorem ae_normFiberMeasure (β : skewAdjoint A) :
    ∀ᵐ x : κ → A ∂P.normFiberMeasure κ β, star x ⬝ᵥ x = ↑P.δ⁻¹ * β := by
  by_cases h : ∃ l, P.IsDisintegration (1 : Matrix κ κ A) volume l
  · simpa using h.choose_spec.isDisintegration_normFiberMeasure.ae_star_dotProduct_mulVec β
  · simp [normFiberMeasure, dite_eq_right h]

variable (P κ) in
/-- For a self-adjoint `r`, the norm fibre measure of the skew element `δr` is carried by the sphere
`x*x = r`. -/
theorem ae_normFiberMeasure_quadricIndex {r : A} (hr : IsSelfAdjoint r) :
    ∀ᵐ x : κ → A ∂P.normFiberMeasure κ (P.quadricIndex r), star x ⬝ᵥ x = r := by
  simpa [P.coe_quadricIndex_of_isSelfAdjoint hr] using P.ae_normFiberMeasure κ (P.quadricIndex r)

end HermitianPlace

end TauCeti
