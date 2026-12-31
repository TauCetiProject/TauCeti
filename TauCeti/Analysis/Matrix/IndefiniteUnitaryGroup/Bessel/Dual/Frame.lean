/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.FreeEntries
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.FramePerp
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.GramSection.DualFrame
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Inclusion
public import TauCeti.MeasureTheory.Measure.HermitianMatrix.Lebesgue
public import TauCeti.MeasureTheory.Measure.Lebesgue.Matrix
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Dual.Columns
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Inclusion
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Haar.Polar
import TauCeti.LinearAlgebra.Matrix.Hermitian.Congruence
import TauCeti.MeasureTheory.Measure.Haar.Matrix.Complex
import TauCeti.MeasureTheory.Measure.HermitianMatrix.Corner
import TauCeti.MeasureTheory.Measure.HermitianMatrix.Jacobian
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.SecondCountable
import TauCeti.Topology.Instances.Matrix

/-!
# Lebesgue measure on the frames dual to the Bessel frame

Let `J = splitGram r (middleGram 1)` be the split form on the basis `e_a, x_i, z, e*_a`, with
`J(z, z) = -1`, and let `E = (e_0, …, e_{r-1}, z)` be the Bessel frame, as the matrix of its
columns. The `(r + 1)`-tuples `y` with `Eᴴ J y = 1`, the frames dual to `E`, are the `J E + F p`,
where the columns of `F` (`TauCeti.besselComplementMatrix`) are the `e_a` and the `x_i` and `p` is
an arbitrary matrix. This file computes Lebesgue measure `dp` in other coordinates on them.

Let `U⁰ = TauCeti.besselU0 r (middleGram 1)`, with the measure `TauCeti.besselU0Volume r κ 1`, and
let `U(κ)` act on the span of the `x_i`, through `TauCeti.splitInclusion`. Both groups fix `E`, so
they act on the dual frames, and this action does not change the Gram matrix `T = yᴴ J y`. Up to
this action `T` determines `y`: `y` is `u h y(T)`, for the frame
`y(T) = TauCeti.besselDualFrameOfGram k T √(1 + T_{rr})` and some `u ∈ U⁰` and `h ∈ U(κ)`. In these
coordinates `dp` is `2^(-r) π^m (1 + T_{rr})^(m-1) / (m-1)! dT du dh` on the set `1 + T_{rr} > 0`,
with `m = |κ|`.

The proof integrates over the last vector `-z + e w + x v` first. The element `u` translates `w`,
and polar coordinates in `v ∈ ℂ^κ` give the density, which is the mass of the sphere of squared
radius `1 + T_{rr}`, and the variable `h`. For the other `r` vectors the coordinates `u` and the
upper left block of `T` are those of `TauCeti.lintegral_besselDualCols`.

More generally, for an invertible `(r + 1) × (r + 1)` matrix `Z`, the tuples `y` with `Eᴴ J y = Z`
are the `J E Z + F p`. Writing `y = y' Z`, where `y'` is dual to `E` with Gram matrix
`T' = Z⁻¹ᴴ T Z⁻¹`, Lebesgue measure `dp` becomes
`|det Z|^(2(m-1)) 2^(-r) π^m (1 + T'_{rr})^(m-1) / (m-1)! dT du dh` on the set `1 + T'_{rr} > 0`,
with `y = u h y(T') Z`.

## Main results

* `TauCeti.lintegral_frame_add_mul_eq_lintegral_besselDualFrameOfGram`: Lebesgue measure on the
  frames dual to the Bessel frame, in the coordinates `(T, u, h)`.
* `TauCeti.lintegral_frame_mul_add_mul_eq_lintegral_besselDualFrameOfGram`: Lebesgue measure on the
  tuples with an invertible matrix `Z` of products with the Bessel frame, in the coordinates
  `(T, u, h)`.

## References

* The statement and the proof follow the community repository
  https://github.com/leanprover-community/riemann-hypothesis (Apache 2.0, descended from
  https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC) at revision `bc0e48a9c6`,
  file `src/New/Spanning/Bessel/MeanValue.lean`, declarations
  `New.RealPlace.lintegral_neg_single_add_freeCols_mulVec_eq` and
  `New.RealPlace.lintegral_eq_lintegral_sphereMass_mul_dualFrameOfGram`. There `U⁰` is parametrised
  by a complex and a real matrix and `T` by a real matrix; here `U⁰` carries the measure of its free
  entries and `T` the measure `TauCeti.hermitianLebesgue (r + 1)`. The version for an invertible
  matrix `Z` of products follows `New.RealPlace.lintegral_eq_dualFrameOfGram_mul` in the same
  file.
-/

public section

open Matrix MeasureTheory Set Fin
open scoped ENNReal Real Nat

namespace TauCeti

variable {r : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The vector `-z + e w + x v`, the last vector of a dual frame. -/
private def dualLast (w : Fin r → ℂ) (x : κ → ℂ) : BesselIndex r κ → ℂ :=
  Sum.elim w (Sum.elim (Sum.elim x fun _ ↦ -1) 0)

omit [Fintype κ] [DecidableEq κ] in
@[fun_prop] private theorem continuous_dualLast :
    Continuous fun p : (Fin r → ℂ) × (κ → ℂ) ↦ dualLast p.1 p.2 :=
  continuous_pi fun i ↦ by rcases i with i | ((i | i) | i) <;> simp only [dualLast,
    Sum.elim_inl, Sum.elim_inr, Pi.zero_apply] <;> fun_prop

/-- An element of `U⁰` translates the coefficients of the `e_a` in `-z + e w + x v`. -/
private theorem besselEichler_mulVec_dualLast (ω : Matrix κ (Fin r) ℂ)
    (m : Matrix (Fin r) (Fin r) ℂ) (w : Fin r → ℂ) (x : κ → ℂ) :
    besselEichler ω m *ᵥ dualLast w x = dualLast (w + ωᴴ *ᵥ x) x := by
  ext i
  rcases i with i | ((i | i) | i) <;>
    simp [besselEichler_def, dualLast, mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]

/-- `U(κ)` acts on the component `v` of `-z + e w + x v`. -/
private theorem splitInclusion_mulVec_dualLast (h : unitaryGroup κ ℂ) (w : Fin r → ℂ)
    (x : κ → ℂ) :
    ((splitInclusion r (1 : ℂ) h : GL (BesselIndex r κ) ℂ) :
      Matrix (BesselIndex r κ) (BesselIndex r κ) ℂ) *ᵥ dualLast w x =
        dualLast w ((h : Matrix κ κ ℂ) *ᵥ x) := by
  ext i
  rcases i with i | ((i | i) | i) <;>
    simp [coe_splitInclusion, dualLast, mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]

/-- `U(κ)` fixes the vectors `e*_b + Σ_a a_{ab} e_a`. -/
private theorem splitInclusion_mul_besselDualCols (h : unitaryGroup κ ℂ)
    (a : Matrix (Fin r) (Fin r) ℂ) :
    ((splitInclusion r (1 : ℂ) h : GL (BesselIndex r κ) ℂ) :
      Matrix (BesselIndex r κ) (BesselIndex r κ) ℂ) * besselDualCols a 0 = besselDualCols a 0 := by
  ext i j
  rcases i with i | ((i | i) | i) <;>
    simp [coe_splitInclusion, besselDualCols_def, Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.one_apply]

omit [Fintype κ] in
/-- The frame `TauCeti.besselDualFrameOfGram k T t` by its first `r` vectors and its last one. -/
private theorem snocCol_besselDualCols_dualLast (k : κ)
    (T : selfAdjoint.submodule ℝ (Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ)) (t : ℂ) :
    snocCol (besselDualCols
        ((2⁻¹ : ℝ) • ((hermitianCornerEquiv r T).1 : Matrix (Fin r) (Fin r) ℂ)) 0)
        (dualLast (hermitianCornerEquiv r T).2.1 (Pi.single k t)) =
      besselDualFrameOfGram k (T : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) t := by
  ext i j
  rcases i with i | ((i | i) | i) <;> induction j using Fin.lastCases <;>
    simp [besselDualCols_def, dualLast, castSucc_ne_last, Pi.single_apply, Matrix.one_apply,
      besselDualFrameOfGram_apply, eq_comm, div_eq_inv_mul]

local notation "J" => splitGram r (middleGram (κ := κ) (1 : ℂ))
local notation "F" => (besselComplementMatrix : Matrix (BesselIndex r κ) (Fin r ⊕ κ) ℂ)

/-- The dual frame `J E + F p` by its first `r` vectors and its last one. -/
private theorem frame_add_mul_snocCol (a : Matrix (Fin r) (Fin r) ℂ) (c : Matrix κ (Fin r) ℂ)
    (w : Fin r → ℂ) (x : κ → ℂ) :
    (J).submatrix id besselFrame + F * snocCol (fromRows a c) (Sum.elim w x) =
      snocCol (besselDualCols a c) (dualLast w x) := by
  ext i j
  rcases i with i | ((i | i) | i) <;> induction j using Fin.lastCases <;>
    simp [besselDualCols_def, dualLast, Matrix.mul_apply, mulVec, dotProduct, Matrix.one_apply,
      Fintype.sum_sum_type]

local notation "mat(" g ")" =>
  (Units.val (Subtype.val g) : Matrix (BesselIndex r κ) (BesselIndex r κ) ℂ)

/-- The mass `π^m t^(m-1) / (m-1)!` of the sphere of squared radius `t` in `ℂ^κ`, `m = |κ|`. -/
private noncomputable def sphereWeight (κ : Type*) [Fintype κ] (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (π ^ Fintype.card κ * t ^ (Fintype.card κ - 1) / (Fintype.card κ - 1)!)

omit [DecidableEq κ] in
@[fun_prop] private theorem measurable_sphereWeight : Measurable (sphereWeight κ) := by
  unfold sphereWeight
  fun_prop

/-- The integral over `h ∈ U(κ)` of `K (u h y)`, for the dual frame `y` with the first `r` vectors
`e* + e a` and the last vector `-z + e w + √(1 + t) x_k`, where `p = (w, t)`. -/
private noncomputable def orbitIntegral (k : κ) [MeasurableSpace (unitaryGroup κ ℂ)]
    (μ : Measure (unitaryGroup κ ℂ)) (K : Matrix (BesselIndex r κ) (Fin (r + 1)) ℂ → ℝ≥0∞)
    (a : Matrix (Fin r) (Fin r) ℂ) (p : (Fin r → ℂ) × ℝ)
    (u : besselU0 r (middleGram (κ := κ) (1 : ℂ))) : ℝ≥0∞ :=
  ∫⁻ h, K (mat(u.val * splitInclusion r 1 h) *
    snocCol (besselDualCols a 0) (dualLast p.1 (Pi.single k (√(1 + p.2) : ℂ)))) ∂μ

private theorem measurable_orbitIntegral (k : κ)
    [MeasurableSpace (besselU0 r (middleGram (κ := κ) (1 : ℂ)))]
    [BorelSpace (besselU0 r (middleGram (κ := κ) (1 : ℂ)))]
    [MeasurableSpace (unitaryGroup κ ℂ)] [OpensMeasurableSpace (unitaryGroup κ ℂ)]
    (μ : Measure (unitaryGroup κ ℂ)) [SFinite μ]
    {K : Matrix (BesselIndex r κ) (Fin (r + 1)) ℂ → ℝ≥0∞} (hK : Measurable K) :
    Measurable fun q : (Matrix (Fin r) (Fin r) ℂ × ((Fin r → ℂ) × ℝ)) ×
      besselU0 r (middleGram (κ := κ) (1 : ℂ)) ↦ orbitIntegral k μ K q.1.1 q.1.2 q.2 := by
  have hs : Continuous fun z : ℂ ↦ (Pi.single k z : κ → ℂ) :=
    continuous_single (A := fun _ : κ ↦ ℂ) k
  exact Measurable.lintegral_prod_right' (f := fun q : ((Matrix (Fin r) (Fin r) ℂ ×
    ((Fin r → ℂ) × ℝ)) × besselU0 r (middleGram (κ := κ) (1 : ℂ))) × unitaryGroup κ ℂ ↦
      K (mat(q.1.2.val * splitInclusion r 1 q.2) * snocCol (besselDualCols q.1.1.1 0)
        (dualLast q.1.1.2.1 (Pi.single k (√(1 + q.1.1.2.2) : ℂ)))))
    (hK.comp (Continuous.measurable (by fun_prop)))

/-- Lebesgue measure on the last vector `-z + e w + x v` of a dual frame, when the first `r` vectors
are `u (e* + e a)` for `u ∈ U⁰`: `u` translates `w`, and `v` is taken in polar coordinates. -/
private theorem lintegral_snocCol_dualLast (k : κ)
    [MeasurableSpace (besselU0 r (middleGram (κ := κ) (1 : ℂ)))]
    [BorelSpace (besselU0 r (middleGram (κ := κ) (1 : ℂ)))]
    [MeasurableSpace (unitaryGroup κ ℂ)] [OpensMeasurableSpace (unitaryGroup κ ℂ)]
    (μ : Measure (unitaryGroup κ ℂ)) [IsProbabilityMeasure μ] [μ.IsMulRightInvariant]
    {K : Matrix (BesselIndex r κ) (Fin (r + 1)) ℂ → ℝ≥0∞} (hK : Measurable K)
    (a : Matrix (Fin r) (Fin r) ℂ) (u : besselU0 r (middleGram (κ := κ) (1 : ℂ))) :
    ∫⁻ p : (Fin r → ℂ) × (κ → ℂ), K (snocCol (mat(u.val) * besselDualCols a 0)
        (dualLast p.1 p.2)) =
      ∫⁻ p : (Fin r → ℂ) × ℝ in {p | 0 < 1 + p.2},
        sphereWeight κ (1 + p.2) * orbitIntegral k μ K a p u := by
  have hu := besselEichler_besselOmega_besselMu isRegular_one.left u.property
  set ω := besselOmega mat(u.val)
  have hG : Measurable fun p : (Fin r → ℂ) × (κ → ℂ) ↦
      K (mat(u.val) * snocCol (besselDualCols a 0) (dualLast p.1 p.2)) :=
    hK.comp (Continuous.measurable (by fun_prop))
  have hS : MeasurableSet {p : (Fin r → ℂ) × ℝ | 0 < 1 + p.2} :=
    measurableSet_lt measurable_const (by fun_prop)
  have hR : Measurable fun p : (Fin r → ℂ) × ℝ ↦
      sphereWeight κ (1 + p.2) * orbitIntegral k μ K a p u :=
    Measurable.mul (by fun_prop) ((measurable_orbitIntegral k μ hK).comp
      (f := fun p : (Fin r → ℂ) × ℝ ↦ ((a, p), u)) (by fun_prop))
  have hL : Measurable fun p : (Fin r → ℂ) × (κ → ℂ) ↦
      K (snocCol (mat(u.val) * besselDualCols a 0) (dualLast p.1 p.2)) :=
    hK.comp (Continuous.measurable (by fun_prop))
  rw [Measure.volume_eq_prod, lintegral_prod_symm' _ hL, ← lintegral_indicator hS,
    Measure.volume_eq_prod, lintegral_prod _ (hR.indicator hS).aemeasurable]
  calc
    -- `u` translates the coefficients of the `e_a` in the last vector
    _ = ∫⁻ v : κ → ℂ, ∫⁻ w : Fin r → ℂ,
          K (mat(u.val) * snocCol (besselDualCols a 0) (dualLast w v)) := by
      refine lintegral_congr fun v ↦ ?_
      rw [← lintegral_add_right_eq_self _ (ωᴴ *ᵥ v)]
      refine lintegral_congr fun w ↦ ?_
      rw [mul_snocCol, ← besselEichler_mulVec_dualLast ω (besselMu mat(u.val)), hu]
    _ = ∫⁻ w : Fin r → ℂ, ∫⁻ v : κ → ℂ,
          K (mat(u.val) * snocCol (besselDualCols a 0) (dualLast w v)) :=
      lintegral_lintegral_swap (hG.comp measurable_swap).aemeasurable
    _ = _ := by
      refine lintegral_congr fun w ↦ ?_
      -- polar coordinates in `v`, with the squared radius shifted by one
      rw [UnitaryGroup.lintegral_eq_lintegral_Ioi_lintegral_mulVec_single μ k
        (g := fun v ↦ K (mat(u.val) * snocCol (besselDualCols a 0) (dualLast w v)))
        (hG.comp measurable_prodMk_left).aemeasurable, ← lintegral_indicator measurableSet_Ioi,
        ← lintegral_add_left_eq_self _ (1 : ℝ)]
      simp only [indicator_apply, mem_Ioi, mem_ofPred_eq, sphereWeight, orbitIntegral,
        Subgroup.coe_mul, Units.val_mul, Matrix.mul_assoc, mul_snocCol,
        splitInclusion_mulVec_dualLast, splitInclusion_mul_besselDualCols]

/-- Lebesgue measure on the dual frames, in the coordinates of `U⁰` on the first `r` vectors. -/
private theorem lintegral_add_mul_eq_lintegral_snocCol
    [MeasurableSpace (besselU0 r (middleGram (κ := κ) (1 : ℂ)))]
    [BorelSpace (besselU0 r (middleGram (κ := κ) (1 : ℂ)))]
    {K : Matrix (BesselIndex r κ) (Fin (r + 1)) ℂ → ℝ≥0∞} (hK : Measurable K) :
    ∫⁻ p : Matrix (Fin r ⊕ κ) (Fin (r + 1)) ℂ, K ((J).submatrix id besselFrame + F * p) =
      (2 ^ r)⁻¹ * ∫⁻ B, ∫⁻ u, (∫⁻ p : (Fin r → ℂ) × (κ → ℂ), K (snocCol (mat(u.val) *
        besselDualCols ((2⁻¹ : ℝ) • (B : Matrix (Fin r) (Fin r) ℂ)) 0) (dualLast p.1 p.2)))
          ∂besselU0Volume r κ 1 ∂hermitianLebesgue r := by
  have hJ : Measurable fun q : ((Fin r → ℂ) × (κ → ℂ)) × selfAdjoint.submodule ℝ
      (Matrix (Fin r) (Fin r) ℂ) × besselU0 r (middleGram (κ := κ) (1 : ℂ)) ↦
      K (snocCol (mat(q.2.2.val) *
        besselDualCols ((2⁻¹ : ℝ) • (q.2.1 : Matrix (Fin r) (Fin r) ℂ)) 0)
          (dualLast q.1.1 q.1.2)) :=
    hK.comp (Continuous.measurable (by fun_prop))
  have hA : Measurable fun q : (Matrix (Fin r) (Fin r) ℂ × Matrix κ (Fin r) ℂ) ×
      ((Fin r → ℂ) × (κ → ℂ)) ↦
        K (snocCol (besselDualCols q.1.1 q.1.2) (dualLast q.2.1 q.2.2)) :=
    hK.comp (Continuous.measurable (by fun_prop))
  have hΦ : MeasurePreserving fun q : (Matrix (Fin r) (Fin r) ℂ × Matrix κ (Fin r) ℂ) ×
      ((Fin r → ℂ) × (κ → ℂ)) ↦ snocCol (fromRows q.1.1 q.1.2) (Sum.elim q.2.1 q.2.2) :=
    volume_preserving_snocCol.comp (volume_preserving_fromRows.prod
      (volume_measurePreserving_sumPiEquivProdPi_symm fun _ : Fin r ⊕ κ ↦ ℂ))
  calc
    _ = ∫⁻ q : (Matrix (Fin r) (Fin r) ℂ × Matrix κ (Fin r) ℂ) × ((Fin r → ℂ) × (κ → ℂ)),
          K (snocCol (besselDualCols q.1.1 q.1.2) (dualLast q.2.1 q.2.2)) := by
      rw [← hΦ.lintegral_comp (f := fun p ↦ K ((J).submatrix id besselFrame + F * p))
        (hK.comp (by fun_prop))]
      simp only [frame_add_mul_snocCol]
    -- the coordinates of `U⁰` on the first `r` vectors
    _ = ∫⁻ p : (Fin r → ℂ) × (κ → ℂ), (2 ^ r)⁻¹ * ∫⁻ B, ∫⁻ u, K (snocCol (mat(u.val) *
          besselDualCols ((2⁻¹ : ℝ) • (B : Matrix (Fin r) (Fin r) ℂ)) 0) (dualLast p.1 p.2))
            ∂besselU0Volume r κ 1 ∂hermitianLebesgue r := by
      rw [Measure.volume_eq_prod, lintegral_prod_symm' _ hA]
      exact lintegral_congr fun p ↦ lintegral_besselDualCols one_ne_zero
        (K := fun Y ↦ K (snocCol Y (dualLast p.1 p.2)))
        (hK.comp (Continuous.measurable (by fun_prop)))
    _ = _ := by
      rw [lintegral_const_mul' _ _ (by finiteness)]
      simp_rw [← lintegral_prod (μ := hermitianLebesgue r) (ν := besselU0Volume r κ 1)
        (fun q ↦ K (snocCol (mat(q.2.val) *
          besselDualCols ((2⁻¹ : ℝ) • (q.1 : Matrix (Fin r) (Fin r) ℂ)) 0) (dualLast _ _)))
        (hJ.comp measurable_prodMk_left).aemeasurable]
      rw [lintegral_lintegral_swap hJ.aemeasurable,
        lintegral_prod _ hJ.lintegral_prod_left'.aemeasurable]

/-- The integrand in the parameters `p = (w, t)` of the last vector, for fixed `a`: the sphere
weight at `1 + t` times the integral of `orbitIntegral` over `u ∈ U⁰`, extended by `0` to
`1 + t ≤ 0`. -/
private noncomputable def lastIntegral (k : κ)
    [MeasurableSpace (besselU0 r (middleGram (κ := κ) (1 : ℂ)))]
    [MeasurableSpace (unitaryGroup κ ℂ)] (μ : Measure (unitaryGroup κ ℂ))
    (K : Matrix (BesselIndex r κ) (Fin (r + 1)) ℂ → ℝ≥0∞) (a : Matrix (Fin r) (Fin r) ℂ)
    (p : (Fin r → ℂ) × ℝ) : ℝ≥0∞ :=
  {p : (Fin r → ℂ) × ℝ | 0 < 1 + p.2}.indicator
    (fun p ↦ sphereWeight κ (1 + p.2) * ∫⁻ u, orbitIntegral k μ K a p u ∂besselU0Volume r κ 1) p

private theorem measurable_lastIntegral (k : κ)
    [MeasurableSpace (besselU0 r (middleGram (κ := κ) (1 : ℂ)))]
    [BorelSpace (besselU0 r (middleGram (κ := κ) (1 : ℂ)))]
    [MeasurableSpace (unitaryGroup κ ℂ)] [OpensMeasurableSpace (unitaryGroup κ ℂ)]
    (μ : Measure (unitaryGroup κ ℂ)) [SFinite μ]
    {K : Matrix (BesselIndex r κ) (Fin (r + 1)) ℂ → ℝ≥0∞} (hK : Measurable K) :
    Measurable fun q : Matrix (Fin r) (Fin r) ℂ × ((Fin r → ℂ) × ℝ) ↦
      lastIntegral k μ K q.1 q.2 := by
  have hS : MeasurableSet {q : Matrix (Fin r) (Fin r) ℂ × ((Fin r → ℂ) × ℝ) | 0 < 1 + q.2.2} :=
    measurableSet_lt measurable_const (by fun_prop)
  have hw : Measurable fun q : Matrix (Fin r) (Fin r) ℂ × ((Fin r → ℂ) × ℝ) ↦
      sphereWeight κ (1 + q.2.2) := by fun_prop
  exact (hw.mul (measurable_orbitIntegral k μ hK).lintegral_prod_right').indicator hS

/-- For fixed `a`, the integral over `u ∈ U⁰` and over the last vector of the dual frames with the
first `r` vectors `u (e* + e a)`. -/
private theorem lintegral_lintegral_snocCol_dualLast (k : κ)
    [MeasurableSpace (besselU0 r (middleGram (κ := κ) (1 : ℂ)))]
    [BorelSpace (besselU0 r (middleGram (κ := κ) (1 : ℂ)))]
    [MeasurableSpace (unitaryGroup κ ℂ)] [OpensMeasurableSpace (unitaryGroup κ ℂ)]
    (μ : Measure (unitaryGroup κ ℂ)) [IsProbabilityMeasure μ] [μ.IsMulRightInvariant]
    {K : Matrix (BesselIndex r κ) (Fin (r + 1)) ℂ → ℝ≥0∞} (hK : Measurable K)
    (a : Matrix (Fin r) (Fin r) ℂ) :
    ∫⁻ u, (∫⁻ p : (Fin r → ℂ) × (κ → ℂ), K (snocCol (mat(u.val) * besselDualCols a 0)
        (dualLast p.1 p.2))) ∂besselU0Volume r κ 1 = ∫⁻ p, lastIntegral k μ K a p := by
  have hS : MeasurableSet {p : (Fin r → ℂ) × ℝ | 0 < 1 + p.2} :=
    measurableSet_lt measurable_const (by fun_prop)
  have hI : Measurable fun q : besselU0 r (middleGram (κ := κ) (1 : ℂ)) × ((Fin r → ℂ) × ℝ) ↦
      orbitIntegral k μ K a q.2 q.1 :=
    (measurable_orbitIntegral k μ hK).comp
      (f := fun q : besselU0 r (middleGram (κ := κ) (1 : ℂ)) × ((Fin r → ℂ) × ℝ) ↦
        ((a, q.2), q.1)) (by fun_prop)
  have hw : Measurable fun q : besselU0 r (middleGram (κ := κ) (1 : ℂ)) × ((Fin r → ℂ) × ℝ) ↦
      sphereWeight κ (1 + q.2.2) := by fun_prop
  have hwI : Measurable fun q : besselU0 r (middleGram (κ := κ) (1 : ℂ)) × ((Fin r → ℂ) × ℝ) ↦
      sphereWeight κ (1 + q.2.2) * orbitIntegral k μ K a q.2 q.1 := hw.mul hI
  calc
    _ = ∫⁻ u, (∫⁻ p : (Fin r → ℂ) × ℝ in {p | 0 < 1 + p.2},
          sphereWeight κ (1 + p.2) * orbitIntegral k μ K a p u) ∂besselU0Volume r κ 1 :=
      lintegral_congr fun u ↦ lintegral_snocCol_dualLast k μ hK a u
    _ = ∫⁻ p : (Fin r → ℂ) × ℝ in {p | 0 < 1 + p.2}, ∫⁻ u,
          sphereWeight κ (1 + p.2) * orbitIntegral k μ K a p u ∂besselU0Volume r κ 1 :=
      lintegral_lintegral_swap (f := fun u p ↦ sphereWeight κ (1 + p.2) *
        orbitIntegral k μ K a p u) hwI.aemeasurable
    _ = ∫⁻ p : (Fin r → ℂ) × ℝ in {p | 0 < 1 + p.2},
          sphereWeight κ (1 + p.2) * ∫⁻ u, orbitIntegral k μ K a p u ∂besselU0Volume r κ 1 :=
      lintegral_congr fun p ↦ by
        have h : Measurable fun u ↦ orbitIntegral k μ K a p u :=
          hI.comp (f := fun u ↦ (u, p)) (by fun_prop)
        rw [lintegral_const_mul _ h]
    _ = _ := by
      rw [← lintegral_indicator hS]
      simp only [lastIntegral]

/-- **Lebesgue measure on the frames dual to the Bessel frame.** Let `J` be the split form of
`diag(1_κ, -1)`, `E = (e_0, …, e_{r-1}, z)` the Bessel frame and `F` the matrix with the columns
`e_a` and `x_i`, so that the `J E + F p` are the tuples `y` with `Eᴴ J y = 1`. Let `m = |κ|` and
`k ∈ κ`, and let `dh` be a right invariant probability measure on `U(κ)`. Then for measurable
`K ≥ 0`, the integral `∫ K(J E + F p) dp` is `2^(-r)` times the integral over the Hermitian matrices
`T` with `t = 1 + T_{rr} > 0` of `π^m t^(m-1) / (m-1)! ∫_{U⁰} ∫_{U(κ)} K(u h y(T)) dh du`, where
`y(T)` is the dual frame `TauCeti.besselDualFrameOfGram k T √t`, whose Gram matrix is `T`. -/
theorem lintegral_frame_add_mul_eq_lintegral_besselDualFrameOfGram (k : κ)
    [MeasurableSpace (besselU0 r (middleGram (κ := κ) (1 : ℂ)))]
    [BorelSpace (besselU0 r (middleGram (κ := κ) (1 : ℂ)))]
    [MeasurableSpace (unitaryGroup κ ℂ)] [OpensMeasurableSpace (unitaryGroup κ ℂ)]
    (μ : Measure (unitaryGroup κ ℂ)) [IsProbabilityMeasure μ] [μ.IsMulRightInvariant]
    {K : Matrix (BesselIndex r κ) (Fin (r + 1)) ℂ → ℝ≥0∞} (hK : Measurable K) :
    ∫⁻ p : Matrix (Fin r ⊕ κ) (Fin (r + 1)) ℂ, K ((J).submatrix id besselFrame + F * p) =
      (2 ^ r)⁻¹ * ∫⁻ T in {T | 0 < 1 + ((T : Matrix _ _ ℂ) (last r) (last r)).re},
        ENNReal.ofReal (π ^ Fintype.card κ *
          (1 + ((T : Matrix _ _ ℂ) (last r) (last r)).re) ^ (Fintype.card κ - 1) /
            (Fintype.card κ - 1)!) *
        ∫⁻ u, ∫⁻ h, K (mat(u.val * splitInclusion r 1 h) *
          besselDualFrameOfGram k (T : Matrix _ _ ℂ)
            (√(1 + ((T : Matrix _ _ ℂ) (last r) (last r)).re) : ℂ)) ∂μ
          ∂besselU0Volume r κ 1 ∂hermitianLebesgue (r + 1) := by
  have hH := (measurable_lastIntegral k μ hK).comp (f := fun q :
    selfAdjoint.submodule ℝ (Matrix (Fin r) (Fin r) ℂ) × ((Fin r → ℂ) × ℝ) ↦
      ((2⁻¹ : ℝ) • (q.1 : Matrix (Fin r) (Fin r) ℂ), q.2)) (Continuous.measurable (by fun_prop))
  have hS : MeasurableSet {T : selfAdjoint.submodule ℝ (Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) |
      0 < 1 + ((T : Matrix _ _ ℂ) (last r) (last r)).re} :=
    measurableSet_lt measurable_const (by fun_prop)
  rw [lintegral_add_mul_eq_lintegral_snocCol hK, ← lintegral_indicator hS]
  congr 1
  simp only [lintegral_lintegral_snocCol_dualLast k μ hK]
  refine (lintegral_prod _ hH.aemeasurable).symm.trans ?_
  rw [← (measurePreserving_hermitianCornerEquiv r).lintegral_comp hH]
  refine lintegral_congr fun T ↦ ?_
  simp only [Function.comp_apply, lastIntegral, indicator_apply, sphereWeight, orbitIntegral,
    mem_ofPred_eq, snocCol_besselDualCols_dualLast, hermitianCornerEquiv_snd_snd]

local notation "cong(" Z ", " T ")" =>
  (Matrix.conjTranspose Z⁻¹ * (T : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) * Z⁻¹)

/-- **Lebesgue measure on the tuples with an invertible matrix `Z` of products with the Bessel
frame.** For `det Z ≠ 0`, the integral of `K` over the tuples `J E Z + F p` against `dp` is
`|det Z|^(2(m-1)) 2^(-r)` times the integral, over the Hermitian `T` with `1 + T'_{rr} > 0`, where
`T' = Z⁻¹ᴴ T Z⁻¹`, of `π^m (1 + T'_{rr})^(m-1) / (m-1)!` times the integral of `K (u h y(T') Z)`
over `u ∈ U⁰` and `h ∈ U(κ)`, with `m = |κ|`. -/
theorem lintegral_frame_mul_add_mul_eq_lintegral_besselDualFrameOfGram (k : κ)
    [MeasurableSpace (besselU0 r (middleGram (κ := κ) (1 : ℂ)))]
    [BorelSpace (besselU0 r (middleGram (κ := κ) (1 : ℂ)))]
    [MeasurableSpace (unitaryGroup κ ℂ)] [OpensMeasurableSpace (unitaryGroup κ ℂ)]
    (μ : Measure (unitaryGroup κ ℂ)) [IsProbabilityMeasure μ] [μ.IsMulRightInvariant]
    {Z : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ} (hZ : Z.det ≠ 0)
    {K : Matrix (BesselIndex r κ) (Fin (r + 1)) ℂ → ℝ≥0∞} (hK : Measurable K) :
    ∫⁻ p : Matrix (Fin r ⊕ κ) (Fin (r + 1)) ℂ, K ((J).submatrix id besselFrame * Z + F * p) =
      ‖Z.det‖ₑ ^ (2 * (Fintype.card κ - 1)) * ((2 ^ r)⁻¹ *
        ∫⁻ T in {T | 0 < 1 + (cong(Z, T) (last r) (last r)).re},
        ENNReal.ofReal (π ^ Fintype.card κ *
          (1 + (cong(Z, T) (last r) (last r)).re) ^ (Fintype.card κ - 1) /
            (Fintype.card κ - 1)!) *
        ∫⁻ u, ∫⁻ h, K (mat(u.val * splitInclusion r 1 h) *
          besselDualFrameOfGram k cong(Z, T)
            (√(1 + (cong(Z, T) (last r) (last r)).re) : ℂ) * Z) ∂μ
          ∂besselU0Volume r κ 1 ∂hermitianLebesgue (r + 1)) := by
  have hZ' : Z⁻¹.det ≠ 0 := by simpa [det_nonsing_inv] using hZ
  have hdet : ‖Z.det‖ₑ * ‖Z⁻¹.det‖ₑ = 1 := by
    rw [← eNorm_mul, det_nonsing_inv, Ring.inverse_eq_inv, mul_inv_cancel₀ hZ, eNorm_one]
  have hm : 0 < Fintype.card κ := Fintype.card_pos_iff.2 ⟨k⟩
  have hexp : 2 * Fintype.card (Fin r ⊕ κ) =
      2 * (Fintype.card κ - 1) + 2 * (r + 1) := by
    rw [Fintype.card_sum, Fintype.card_fin]
    lia
  have hS (C : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) :
      MeasurableSet {T : selfAdjoint.submodule ℝ (Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) |
        0 < 1 + ((Cᴴ * (T : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) * C) (last r) (last r)).re} :=
    measurableSet_lt measurable_const (Continuous.measurable (by fun_prop))
  have hS₁ := hS 1
  simp only [conjTranspose_one, Matrix.one_mul, Matrix.mul_one] at hS₁
  rw [lintegral_eq_enorm_det_pow_mul_enorm_det_pow_mul_lintegral_comp_matrix_mul_mul
    (P := 1) (by simp) hZ, Complex.finrank_real_complex]
  simp only [Matrix.one_mul, det_one, eNorm_one, one_pow, one_mul, ← Matrix.mul_assoc,
    ← Matrix.add_mul]
  have hscal : ‖Z.det‖ₑ ^ (2 * Fintype.card (Fin r ⊕ κ)) * ‖Z⁻¹.det‖ₑ ^ (2 * (r + 1)) =
      ‖Z.det‖ₑ ^ (2 * (Fintype.card κ - 1)) := by
    rw [hexp, pow_add, mul_assoc, ← mul_pow, hdet, one_pow, mul_one]
  rw [lintegral_frame_add_mul_eq_lintegral_besselDualFrameOfGram k μ (K := fun y ↦ K (y * Z))
    (hK.comp (Continuous.measurable (by fun_prop))), ← lintegral_indicator hS₁,
    lintegral_eq_enorm_det_pow_mul_lintegral_comp_selfAdjointConjugate_conjTranspose _ hZ',
    ← lintegral_indicator (hS _), ← hscal]
  simp only [indicator_apply, mem_ofPred_eq, coe_selfAdjointConjugate_apply,
      conjTranspose_conjTranspose]
  ring

end TauCeti
