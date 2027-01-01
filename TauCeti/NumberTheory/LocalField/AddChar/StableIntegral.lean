/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Haar.DistribChar.AbsDet
public import TauCeti.NumberTheory.LocalField.AddChar.Conductor
public import TauCeti.NumberTheory.LocalField.CoordinateBox
public import TauCeti.NumberTheory.HeckeRing.GLn.FractionRing
public import TauCeti.NumberTheory.LocalField.Topology
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Complex.Circle
import TauCeti.Analysis.Fourier.CharacterAnnihilator
import TauCeti.LinearAlgebra.Matrix.OneSubVecMulVec
import TauCeti.MeasureTheory.Integral.AddChar
import TauCeti.MeasureTheory.Measure.Haar.DistribChar.LinearEquiv
import TauCeti.Topology.Algebra.AddChar
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Stable integrals over a nonarchimedean local field

Let `F` be a nonarchimedean local field, `ψ` a nontrivial continuous additive character of `F` with
conductor exponent `ν`, and `i` a coordinate of `F^ι`. Let `f` be a continuous function on `F^ι`
that is invariant under the matrices `1 + eᵢ ᵗc`, `x ↦ x + (c ⬝ x) eᵢ`, for all `c` in the box
`(P ^ r)^ι`. Then the oscillatory integral of `ψ (xᵢ) f x` over a compact subgroup `L` which is
stable under the same matrices only sees the points of `L` in the box `(P ^ (-ν - r))^ι`. In
particular the integrals over large `L` are all equal, although `f` need not be integrable on `F^ι`:
their common value is the *stable integral* of `ψ (xᵢ) f x`.

The proof substitutes `x + (c ⬝ x) eᵢ` for `x`, which multiplies the integrand by `ψ (c ⬝ x)`, and
averages over `c`.

## Main results

* `TauCeti.smul_mem_valuationBox_iff`: `GL_ι(𝒪[F])` preserves the coordinate boxes.
* `TauCeti.exists_mem_integralGL_smul_eq_add_single_dotProduct`,
  `TauCeti.exists_valuationBox_forall_exists_mem_smul_eq_add_single_dotProduct`: the matrix
  `1 + eᵢ ᵗc` is integral for `c ∈ P^ι`, and close to `1` for `c` small.
* `TauCeti.setIntegral_valuationBox_addChar_dotProduct`: the integral of `y ↦ ψ (y ⬝ x)` over a box.
* `TauCeti.setIntegral_addChar_mul_eq_setIntegral_inter`: stability of oscillatory integrals.

## References

* E. Lapid, Z. Mao, *A conjecture on Whittaker–Fourier coefficients of cusp forms*, J. Number
  Theory 146 (2015), 448–505, §2 (stable integrals over unipotent groups).
-/

public section

open Filter HeckeRing.GLn Matrix Matrix.GeneralLinearGroup MeasureTheory Topology ValuativeRel

namespace TauCeti

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Integral matrices and coordinate boxes -/

/-- The matrices in `GL_ι(𝒪[F])` preserve the coordinate boxes. -/
theorem smul_mem_valuationBox_iff {k : GL ι F} (hk : k ∈ integralGL 𝒪[F] F ι) {m : ℤ} {x : ι → F} :
    k • x ∈ valuationBox F ι m ↔ x ∈ valuationBox F ι m := by
  have key {k : GL ι F} (hk : k ∈ integralGL 𝒪[F] F ι) {x : ι → F} (hx : x ∈ valuationBox F ι m) :
      k • x ∈ valuationBox F ι m := by
    obtain ⟨k, rfl⟩ := hk
    refine mem_valuationBox.2 fun i ↦ ?_
    rw [Units.smul_def, smul_eq_mulVec]
    refine (valuation F).map_sum_le fun j _ ↦ ?_
    rw [map_mul]
    exact (mul_le_mul' (k i j).property (mem_valuationBox.1 hx j)).trans_eq (one_mul _)
  exact ⟨fun h ↦ by simpa using key (inv_mem hk) h, key hk⟩

/-! ### The matrices `1 + eᵢ ᵗc` -/

/-- The determinant of `1 + eᵢ ᵗc` is `1 + cᵢ`. -/
private theorem det_one_add_vecMulVec_single {R : Type*} [CommRing R] (i : ι) (c : ι → R) :
    (1 + vecMulVec (Pi.single i 1) c).det = 1 + c i := by
  simpa using det_one_add_smul_vecMulVec 1 (Pi.single i 1) c

/-- The action of `1 + eᵢ ᵗc` on a column vector. -/
private theorem one_add_vecMulVec_single_mulVec {R : Type*} [CommRing R] (i : ι) (c x : ι → R) :
    (1 + vecMulVec (Pi.single i 1) c) *ᵥ x = x + Pi.single i (c ⬝ᵥ x) := by
  simpa [← Pi.single_smul] using one_sub_vecMulVec_mulVec (Pi.single i 1) (-c) x

/-- For `c ∈ P^ι` the map `x ↦ x + (c ⬝ᵥ x) eᵢ` is given by a matrix in `GL_ι(𝒪[F])`. -/
theorem exists_mem_integralGL_smul_eq_add_single_dotProduct (i : ι) {c : ι → F}
    (hc : c ∈ valuationBox F ι 1) :
    ∃ g ∈ integralGL 𝒪[F] F ι, ∀ x, g • x = x + Pi.single (M := fun _ ↦ F) i (c ⬝ᵥ x) := by
  have hc' (j : ι) : valuation F (c j) < 1 :=
    ((mem_valuationBox.1 hc j).trans_eq (zpow_one _)).trans_lt uniformizer_lt_one
  let c₀ (j : ι) : 𝒪[F] := ⟨c j, (Valuation.mem_integer_iff _ _).2 (hc' j).le⟩
  have hu : IsUnit (1 + vecMulVec (Pi.single i 1) c₀).det := by
    rw [det_one_add_vecMulVec_single]
    have hm : -c₀ i ∈ 𝓂[F] := neg_mem ((valuation F).mem_maximalIdeal_iff.2 (hc' i))
    simpa using IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _
      ((IsLocalRing.mem_maximalIdeal _).1 hm)
  refine ⟨_, ⟨((isUnit_iff_isUnit_det _).2 hu).unit, rfl⟩, fun x ↦ ?_⟩
  rw [← one_add_vecMulVec_single_mulVec, Units.smul_def, smul_eq_mulVec]
  congr 1
  ext j k
  rw [GeneralLinearGroup.map_apply]
  rcases eq_or_ne j i with rfl | hj <;> rcases eq_or_ne j k with rfl | hk <;>
    simp [IsUnit.unit_spec, vecMulVec_apply, Algebra.algebraMap_ofSubring, c₀, *]

/-- The matrices of the maps `x ↦ x + (c ⬝ᵥ x) eᵢ` lie in a given neighbourhood of `1` in `GL_ι(F)`
when `c` is small. -/
theorem exists_valuationBox_forall_exists_mem_smul_eq_add_single_dotProduct (i : ι)
    {U : Set (GL ι F)} (hU : U ∈ 𝓝 1) : ∃ r : ℤ, ∀ c ∈ valuationBox F ι r, ∃ g ∈ U,
      ∀ x, g • x = x + Pi.single (M := fun _ ↦ F) i (c ⬝ᵥ x) := by
  let X := valuationBox F ι 1
  choose f _ hfx using fun c : X ↦
    exists_mem_integralGL_smul_eq_add_single_dotProduct i c.property
  have hval (c : X) : (f c : Matrix ι ι F) = 1 + vecMulVec (Pi.single i 1) c.val := by
    refine Matrix.mulVec_injective (funext fun x ↦ ?_)
    rw [one_add_vecMulVec_single_mulVec, ← hfx c x, Units.smul_def, smul_eq_mulVec]
  have h1 (c : X) : 1 + c.val i ≠ 0 := by
    rw [← det_one_add_vecMulVec_single, ← hval]; exact (f c).det.ne_zero
  have hinv (c : X) : ((f c)⁻¹ : GL ι F).val =
      1 - (1 + c.val i)⁻¹ • vecMulVec (Pi.single i 1) c.val := by
    have h := inv_one_sub_vecMulVec (-Units.mk0 _ (h1 c)) (u := Pi.single i 1) (v := -c.val)
      (by simp)
    rw [vecMulVec_neg, sub_neg_eq_add, ← hval] at h
    simpa using h
  have hcont : Continuous f := by
    refine Units.continuous_iff.2 ⟨?_, ?_⟩
    · simp only [Function.comp_def, hval]
      exact continuous_const.add (continuous_const.matrix_vecMulVec continuous_subtypeVal)
    · simp only [hinv]
      exact continuous_const.sub (((continuous_const.add
        ((_root_.continuous_apply i).comp continuous_subtypeVal)).inv₀ h1).smul
          (continuous_const.matrix_vecMulVec continuous_subtypeVal))
  have h0 : f 0 = 1 := Units.ext (by rw [hval]; simp)
  have : f ⁻¹' U ∈ 𝓝 0 := hcont.continuousAt.preimage_mem_nhds (by rwa [h0])
  obtain ⟨s, hs, hsU⟩ := (mem_nhds_subtype _ _ _).1 this
  obtain ⟨r, -, hr⟩ := (hasBasis_nhds_zero_valuationBox F ι).mem_iff.1 hs
  refine ⟨max r 1, fun c hc ↦ ?_⟩
  have hc1 : c ∈ valuationBox F ι 1 := valuationBox_anti (le_max_right r 1) hc
  exact ⟨f ⟨c, hc1⟩, hsU (a := ⟨c, hc1⟩) (hr (valuationBox_anti (le_max_left r 1) hc)),
    hfx ⟨c, hc1⟩⟩

/-! ### Stability -/

variable [MeasurableSpace F] [BorelSpace F] (μ : Measure (ι → F)) [μ.IsAddHaarMeasure]

omit [DecidableEq ι] in
/-- The integral of `y ↦ ψ (y ⬝ᵥ x)` over the box `(P ^ r)^ι` is the volume of the box if `x` lies
in the dual box `(P ^ (-ν(ψ) - r))^ι`, and zero otherwise. -/
theorem setIntegral_valuationBox_addChar_dotProduct {ψ : AddChar F Circle} (hψ : Continuous ψ)
    (hψ1 : ψ ≠ 1) (r : ℤ) (x : ι → F) :
    ∫ y in (valuationBox F ι r : Set (ι → F)), (ψ (y ⬝ᵥ x) : ℂ) ∂μ =
      (valuationBox F ι (-ψ.conductorExponent - r) : Set (ι → F)).indicator
        (fun _ ↦ (μ.real (valuationBox F ι r) : ℂ)) x := by
  have hU : ((valuationBox F ι r).characterAnnihilator ψ (dotProductBilin F F) : Set (ι → F)) =
      valuationBox F ι (-ψ.conductorExponent - r) := by
    ext y
    simpa [AddSubgroup.mem_characterAnnihilator] using
      AddChar.forall_dotProduct_eq_one_iff_forall_valuation_le
        (AddChar.setOf_eq_one_mem_nhds_zero hψ) hψ1 r y
  -- the integral is the Fourier transform of the indicator of the box at `-x`
  have h := congrFun (VectorFourier.fourierIntegral_indicator_addSubgroup ψ μ (dotProductBilin F F)
    (isOpen_valuationBox r).measurableSet (1 : ℂ)) (-x)
  rw [hU, VectorFourier.fourierIntegral] at h
  rw [← integral_indicator (isOpen_valuationBox r).measurableSet]
  simpa [Set.indicator, Circle.smul_def] using h

/-- **Stability of oscillatory integrals.** Suppose that for all `c ∈ (P ^ r)^ι` the linear map
`x ↦ x + (c ⬝ᵥ x) eᵢ` is given by a matrix `g` with `|det g| = 1`, which preserves the compact
subgroup `L` and the values of `f` on `L`. Then the integral of `ψ (xᵢ) f x` over `L` is the
integral over the intersection of `L` with the box `(P ^ (-ν(ψ) - r))^ι`. -/
theorem setIntegral_addChar_mul_eq_setIntegral_inter {ψ : AddChar F Circle} (hψ : Continuous ψ)
    (hψ1 : ψ ≠ 1) (i : ι) (r : ℤ) {L : AddSubgroup (ι → F)} (hL : IsCompact (L : Set (ι → F)))
    {f : (ι → F) → ℂ} (hf : Continuous f)
    (h : ∀ c ∈ valuationBox F ι r, ∃ g : GL ι F, absDet g = 1 ∧
      (∀ x, g • x = x + Pi.single (M := fun _ ↦ F) i (c ⬝ᵥ x)) ∧ (∀ x, g • x ∈ L ↔ x ∈ L) ∧
        ∀ x ∈ L, f (g • x) = f x) :
    ∫ x in (L : Set (ι → F)), (ψ (x i) : ℂ) * f x ∂μ =
      ∫ x in (L ∩ valuationBox F ι (-ψ.conductorExponent - r) : Set (ι → F)),
        (ψ (x i) : ℂ) * f x ∂μ := by
  have hLm : MeasurableSet (L : Set (ι → F)) := hL.measurableSet
  have hBm (m : ℤ) : MeasurableSet (valuationBox F ι m : Set (ι → F)) :=
    (isOpen_valuationBox m).measurableSet
  have hb : μ.real (valuationBox F ι r) ≠ 0 := by
    refine (ENNReal.toReal_pos ?_ (isCompact_valuationBox r).measure_lt_top.ne).ne'
    exact ((isOpen_valuationBox r).measure_pos μ ⟨0, zero_mem _⟩).ne'
  -- the substitution `x ↦ g • x`
  have hc : ∀ c ∈ valuationBox F ι r, ∫ x in (L : Set (ι → F)), (ψ (x i) : ℂ) * f x ∂μ =
      ∫ x in (L : Set (ι → F)), (ψ (c ⬝ᵥ x) : ℂ) * ((ψ (x i) : ℂ) * f x) ∂μ := by
    intro c hc
    obtain ⟨g, hg, hgx, hgL, hgf⟩ := h c hc
    rw [← integral_indicator hLm, ← integral_indicator hLm]
    have := integral_comp_smul_addHaar g μ
      ((L : Set (ι → F)).indicator fun x ↦ (ψ (x i) : ℂ) * f x)
    rw [← absDet_apply, hg, inv_one, one_smul] at this
    rw [← this]
    congr 1 with x
    by_cases hx : x ∈ L
    · rw [Set.indicator_of_mem ((hgL x).2 hx), Set.indicator_of_mem hx, hgf x hx, hgx]
      simp [AddChar.map_add_eq_mul]
      ring
    · rw [Set.indicator_of_notMem (mt (hgL x).1 hx), Set.indicator_of_notMem hx]
  have hint : Integrable (Function.uncurry fun c x : ι → F ↦
      (ψ (c ⬝ᵥ x) : ℂ) * ((ψ (x i) : ℂ) * f x))
      ((μ.restrict (valuationBox F ι r)).prod (μ.restrict L)) := by
    rw [Measure.prod_restrict]
    refine ContinuousOn.integrableOn_compact ((isCompact_valuationBox r).prod hL)
      (Continuous.continuousOn ?_)
    unfold Function.uncurry
    fun_prop
  refine mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hb) ?_
  calc (μ.real (valuationBox F ι r) : ℂ) * ∫ x in (L : Set (ι → F)), (ψ (x i) : ℂ) * f x ∂μ
      = ∫ c in (valuationBox F ι r : Set (ι → F)),
          ∫ x in (L : Set (ι → F)), (ψ (c ⬝ᵥ x) : ℂ) * ((ψ (x i) : ℂ) * f x) ∂μ ∂μ := by
        rw [← setIntegral_congr_fun (hBm r) hc]
        simp
    _ = ∫ x in (L : Set (ι → F)), (valuationBox F ι (-ψ.conductorExponent - r) :
          Set (ι → F)).indicator (fun x ↦ (μ.real (valuationBox F ι r) : ℂ) *
            ((ψ (x i) : ℂ) * f x)) x ∂μ := by
        rw [integral_integral_swap hint]
        congr 1 with x
        rw [integral_mul_const, setIntegral_valuationBox_addChar_dotProduct μ hψ hψ1]
        by_cases hx : x ∈ valuationBox F ι (-ψ.conductorExponent - r) <;> simp [Set.indicator, hx]
    _ = _ := by
        rw [setIntegral_indicator (hBm _), integral_const_mul]

end TauCeti
