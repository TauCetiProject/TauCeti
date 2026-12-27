/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.PowerMap
public import TauCeti.Geometry.Manifold.Projectivization.HolomorphicSphere
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Generalized.MultipleCover.Index
import TauCeti.Analysis.Complex.RiemannSurface.Branch.GenusOne
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import TauCeti.Geometry.Symplectic.JHolomorphic.GeneralizedTangent.Naturality
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Examples: critical points and normal indices of branched covers

For a finite holomorphic map `φ` of degree `d` and ramification degree `R` onto the domain of a
nonconstant closed pseudoholomorphic curve `v`, the critical points of the multiple cover satisfy
`ord(d(v ∘ φ); z) = (e_z - 1) + e_z · ord(dv; φ z)`, with `e_z` the local multiplicity of `φ`, and
`Z(d(v ∘ φ)) = R + d · Z(dv)`, and the indices of the normal operators satisfy
`ind D_(v ∘ φ)^N = d · ind D_v^N - (m - 1) R`. This file checks these formulas on two covers.

* **The cuspidal cubic composed with `z ↦ z²`.** The cuspidal cubic `v z = [1 : z² : z³]` in `ℂℙ²`
  (`TauCeti.Examples.BranchedCover.cuspidalCubic`) has one critical point, the cusp `z = 0`, of
  order `1`, so `Z(dv) = 1`; it is immersed at `∞`. The squaring map of the sphere has `d = 2` and
  `R = 2`, with local multiplicity `2` at `0` and `∞`. The composite `z ↦ [1 : z⁴ : z⁶]` has order
  `3 = (2 - 1) + 2 · 1` at `0` and order `1 = (2 - 1) + 2 · 0` at `∞`, and
  `Z(d(v ∘ φ)) = 4 = R + d · Z(dv)`. Counting only `Z(dv)` with multiplicity `d` would give `2`.
* **Double covers of elliptic curves.** A holomorphic map `φ` of degree `2` between closed connected
  Riemann surfaces of Euler characteristic `0` is unramified, so for an immersed curve `v` on its
  target the double cover `v ∘ φ` is immersed, `Z(d(v ∘ φ)) = 0`, and
  `ind D_(v ∘ φ)^N = 2 · ind D_v^N`.

## References

* C. Wendl, *Transversality and super-rigidity for multiply covered holomorphic curves*, Ann. of
  Math. 198 (2023), §2 (the normal Cauchy–Riemann operator).
-/

public section

noncomputable section

open Bundle ContinuousLinearMap Filter Function MeasureTheory Module Polynomial
  Projectivization Set Topology
open scoped ContDiff ENNReal LinearAlgebra.Projectivization Manifold TauCeti.ComplexManifold

namespace TauCeti.Examples.BranchedCover

open RiemannSurface SmoothAlmostComplexStructure

/-! ### The cuspidal cubic -/

/-- The polynomials `1`, `X²` and `X³` of the parametrization of the cuspidal cubic. -/
def cuspidalCubicPoly : Fin 3 → ℂ[X] := ![1, X ^ 2, X ^ 3]

private theorem cuspidalCubicPoly_coeff_ne_zero : (fun j ↦ (cuspidalCubicPoly j).coeff 3) ≠ 0 :=
  fun h ↦ by simpa [cuspidalCubicPoly] using congr_fun h 2

private theorem cuspidalCubicPoly_eval_ne_zero (z : ℂ) :
    (fun j ↦ (cuspidalCubicPoly j).eval z) ≠ 0 :=
  fun h ↦ by simpa [cuspidalCubicPoly] using congr_fun h 0

/-- The **cuspidal cubic** `z ↦ [1 : z² : z³]`, `∞ ↦ [0 : 0 : 1]`, a holomorphic sphere in `ℂℙ²`
whose image is the cubic `y² = x³` in the affine chart, with a cusp at the origin. -/
def cuspidalCubic : OnePoint ℂ → ℙ ℂ (Fin 3 → ℂ) :=
  polynomialSphere cuspidalCubicPoly 3 cuspidalCubicPoly_coeff_ne_zero
    cuspidalCubicPoly_eval_ne_zero

/-- The cuspidal cubic is a holomorphic sphere. -/
theorem contMDiff_cuspidalCubic : ContMDiff 𝓘(ℂ) 𝓘(ℂ, Fin 2 → ℂ) ω cuspidalCubic :=
  contMDiff_polynomialSphere fun j ↦ by fin_cases j <;> simp [cuspidalCubicPoly]

/-- The projective plane is a smooth real manifold, with its holomorphic charts. -/
local instance isManifold_real_projectivePlane :
    IsManifold 𝓘(ℝ, Fin 2 → ℂ) ∞ (ℙ ℂ (Fin 3 → ℂ)) :=
  IsManifold.restrictScalars_of_ne_zero ∞ (m := ω) (by simp) inferInstance

/-- The cuspidal cubic is a smooth map of real manifolds. -/
theorem contMDiff_real_cuspidalCubic :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 2 → ℂ) ∞ cuspidalCubic :=
  (contMDiff_cuspidalCubic.mdifferentiable (by simp)).contMDiff_real

/-- The cuspidal cubic is a pseudoholomorphic curve. -/
theorem isPseudoholomorphic_cuspidalCubic :
    IsPseudoholomorphic (ofComplexManifold ℂ (OnePoint ℂ))
      (ofComplexManifold (Fin 2 → ℂ) (ℙ ℂ (Fin 3 → ℂ))) cuspidalCubic :=
  isPseudoholomorphic_ofComplexManifold_iff.2 (contMDiff_cuspidalCubic.mdifferentiable (by simp))

/-- In the affine chart `[1 : x : y] ↦ (x, y)`, the cuspidal cubic is `z ↦ (z², z³)`. -/
theorem affineChart_zero_cuspidalCubic_coe (z : ℂ) :
    affineChart 0 (cuspidalCubic z) = ![z ^ 2, z ^ 3] := by
  rw [cuspidalCubic, polynomialSphere_coe, affineChart_mk]
  ext j
  fin_cases j <;> simp [cuspidalCubicPoly]

/-- The image of the cusp `z = 0` is the coordinate point `[1 : 0 : 0]`. -/
theorem cuspidalCubic_zero :
    cuspidalCubic (0 : ℂ) = mk ℂ (Pi.single 0 1) (by simp) := by
  rw [cuspidalCubic, polynomialSphere_coe]
  congr 1
  ext j
  fin_cases j <;> simp [cuspidalCubicPoly]

/-- The image of `∞` is the coordinate point `[0 : 0 : 1]`. -/
theorem cuspidalCubic_infty :
    cuspidalCubic OnePoint.infty = mk ℂ (Pi.single 2 1) (by simp) := by
  rw [cuspidalCubic, polynomialSphere_infty]
  congr 1
  ext j
  fin_cases j <;> simp [cuspidalCubicPoly, coeff_one, coeff_X_pow]

/-- The cuspidal cubic is not constant. -/
theorem exists_cuspidalCubic_ne : ∃ x₁ x₂, cuspidalCubic x₁ ≠ cuspidalCubic x₂ := by
  refine ⟨((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), fun h ↦ ?_⟩
  have h' := congr_fun (congrArg (affineChart 0) h) 0
  simp [affineChart_zero_cuspidalCubic_coe] at h'

/-- The real derivative of `z ↦ (z ^ a, z ^ b)` is multiplication by `(a z ^ (a - 1), …)`. -/
private theorem hasFDerivAt_pow_pow (a b : ℕ) (z : ℂ) :
    HasFDerivAt (𝕜 := ℝ) (fun w : ℂ ↦ (![w ^ a, w ^ b] : Fin 2 → ℂ))
      ((toSpanSingleton ℂ (![a * z ^ (a - 1), b * z ^ (b - 1)] : Fin 2 → ℂ)).restrictScalars ℝ)
      z := by
  refine HasFDerivAt.restrictScalars ℝ (HasDerivAt.hasFDerivAt ?_)
  refine hasDerivAt_pi.2 fun j ↦ ?_
  fin_cases j
  · simpa using hasDerivAt_pow a z
  · simpa using hasDerivAt_pow b z

/-- Multiplication by a continuous family of vectors is a continuous family of real-linear maps. -/
private theorem continuous_restrictScalars_toSpanSingleton {f : ℂ → Fin 2 → ℂ}
    (hf : Continuous f) : Continuous fun z ↦ (toSpanSingleton ℂ (f z)).restrictScalars ℝ :=
  (restrictScalarsL ℂ ℂ (Fin 2 → ℂ) ℝ ℝ).continuous.comp (toSpanSingletonCLE.continuous.comp hf)

/-- **The cusp has order one.** In the affine chart the derivative of the cuspidal cubic is
`(2z, 3z²) = z · (2, 3z)`, whose leading factor `(2, 3z)` does not vanish at `0`. -/
theorem criticalPointOrder_cuspidalCubic_zero :
    criticalPointOrder 𝓘(ℝ, Fin 2 → ℂ) cuspidalCubic ((0 : ℂ) : OnePoint ℂ) = 1 := by
  have hw : writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 2 → ℂ) ((0 : ℂ) : OnePoint ℂ) cuspidalCubic =
      fun z ↦ ![z ^ 2, z ^ 3] := by
    funext z
    rw [← affineChart_zero_cuspidalCubic_coe]
    simp [writtenInExtChartAt, extChartAt, OnePoint.chartAt_coe, cuspidalCubic_zero,
      chartAt_mk_single]
  have ha : extChartAt 𝓘(ℝ, ℂ) ((0 : ℂ) : OnePoint ℂ) ((0 : ℂ) : OnePoint ℂ) = 0 := by
    simp [OnePoint.chartAt_coe]
  refine criticalPointOrder_eq_of_fderiv_eq
    (F := fun z ↦ (toSpanSingleton ℂ (![2, 3 * z] : Fin 2 → ℂ)).restrictScalars ℝ) ?_ ?_ ?_
  · exact (continuous_restrictScalars_toSpanSingleton (by fun_prop)).continuousAt
  · intro h
    simpa using congr_fun (DFunLike.congr_fun h (1 : ℂ)) 0
  · refine .of_forall fun z ↦ ?_
    rw [hw, ha, (hasFDerivAt_pow_pow 2 3 z).fderiv]
    ext c j
    fin_cases j <;> simp <;> ring

/-- The point at infinity of the cuspidal cubic has order `0`: in the affine chart
`[x : y : 1] ↦ (x, y)` and the coordinate `w = 1 / z` the curve is `w ↦ (w³, w)`. -/
theorem criticalPointOrder_cuspidalCubic_infty :
    criticalPointOrder 𝓘(ℝ, Fin 2 → ℂ) cuspidalCubic OnePoint.infty = 0 := by
  have hw : writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 2 → ℂ) OnePoint.infty cuspidalCubic =
      fun w ↦ ![w ^ 3, w ^ 1] := by
    funext w
    have hc : writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 2 → ℂ) OnePoint.infty cuspidalCubic w =
        affineChart 2 (cuspidalCubic (OnePoint.invChart.symm w)) := by
      simp [writtenInExtChartAt, extChartAt, OnePoint.chartAt_infty, cuspidalCubic_infty,
        chartAt_mk_single]
    rw [hc]
    rcases eq_or_ne w 0 with rfl | h
    · rw [OnePoint.invChart_symm_zero, cuspidalCubic_infty, affineChart_mk_single]
      ext j
      fin_cases j <;> simp
    · rw [OnePoint.invChart_symm_of_ne_zero h, cuspidalCubic, polynomialSphere_coe, affineChart_mk]
      have h₂ : (2 : Fin 3).succAbove 1 = 1 := rfl
      ext j
      fin_cases j
      · simp [cuspidalCubicPoly]
      · simp [cuspidalCubicPoly, h₂]
        field_simp
  refine criticalPointOrder_eq_of_fderiv_eq
    (F := fun w ↦ (toSpanSingleton ℂ (![3 * w ^ 2, 1] : Fin 2 → ℂ)).restrictScalars ℝ) ?_ ?_ ?_
  · exact (continuous_restrictScalars_toSpanSingleton (by fun_prop)).continuousAt
  · intro h
    simpa using congr_fun (DFunLike.congr_fun h (1 : ℂ)) 1
  · refine .of_forall fun w ↦ ?_
    rw [hw, (hasFDerivAt_pow_pow 3 1 w).fderiv]
    ext c j
    fin_cases j <;> simp

/-- The cuspidal cubic is immersed at the finite points other than the cusp. -/
theorem mfderiv_cuspidalCubic_ne_zero {z : ℂ} (hz : z ≠ 0) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 2 → ℂ) cuspidalCubic (z : OnePoint ℂ) ≠ 0 := by
  intro h
  have hmem : cuspidalCubic z ∈ affineOpen (K := ℂ) (0 : Fin 3) := by
    rw [cuspidalCubic, polynomialSphere_coe, mk_mem_affineOpen_iff]
    simp [cuspidalCubicPoly]
  have hchart : MDifferentiableAt 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 2 → ℂ) (affineChart (K := ℂ) 0)
      (cuspidalCubic z) := by
    have h₀ := ((contMDiffOn_affineChart (𝕜 := ℂ) (0 : Fin 3) 1).contMDiffAt
      ((isOpen_affineOpen 0).mem_nhds hmem)).mdifferentiableAt one_ne_zero
    simpa only [modelWithCornersSelf_restrictScalars] using h₀.restrictScalars ℝ
  have hcoe : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((↑) : ℂ → OnePoint ℂ) z :=
    MDifferentiable.mdifferentiableAt <|
      (((OnePoint.contMDiff_coe (𝕜 := ℂ)).mdifferentiable (by simp)).contMDiff_real
        (n := 1)).mdifferentiable one_ne_zero
  have hv : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 2 → ℂ) cuspidalCubic (z : OnePoint ℂ) :=
    contMDiff_real_cuspidalCubic.mdifferentiable (by simp) _
  -- The derivative of `z ↦ (z², z³)` would vanish at `z`.
  have hcomp := hchart.hasMFDerivAt.comp z (hv.hasMFDerivAt.comp z hcoe.hasMFDerivAt)
  have heq : affineChart (K := ℂ) 0 ∘ cuspidalCubic ∘ ((↑) : ℂ → OnePoint ℂ) =
      fun w ↦ ![w ^ 2, w ^ 3] := funext affineChart_zero_cuspidalCubic_coe
  rw [heq, h] at hcomp
  have h₀ : HasFDerivAt (𝕜 := ℝ) (fun w : ℂ ↦ (![w ^ 2, w ^ 3] : Fin 2 → ℂ)) 0 z :=
    hcomp.hasFDerivAt.congr_fderiv ((congrArg _ (zero_comp _)).trans (comp_zero _))
  have h₁ := congr_fun (DFunLike.congr_fun (h₀.unique (hasFDerivAt_pow_pow 2 3 z)) (1 : ℂ)) 0
  simp [hz] at h₁

/-- **The cuspidal cubic has total critical order `1`**: its only critical point is the cusp. -/
theorem totalCriticalPointOrder_cuspidalCubic :
    totalCriticalPointOrder 𝓘(ℝ, Fin 2 → ℂ) cuspidalCubic = 1 := by
  rw [totalCriticalPointOrder_def, finsum_eq_single _ ((0 : ℂ) : OnePoint ℂ),
    criticalPointOrder_cuspidalCubic_zero]
  intro x hx
  induction x using OnePoint.rec with
  | infty => exact criticalPointOrder_cuspidalCubic_infty
  | coe z =>
    exact criticalPointOrder_eq_zero_of_mfderiv_ne_zero
      (contMDiff_real_cuspidalCubic.contMDiffAt.of_le (by simp))
      (mfderiv_cuspidalCubic_ne_zero fun h ↦ hx (by rw [h]))

/-! ### The cuspidal cubic composed with `z ↦ z²` -/

/-- The composite of the cuspidal cubic with `z ↦ z²` has order `3 = (2 - 1) + 2 · 1` at `0`. -/
theorem criticalPointOrder_cuspidalCubic_comp_sq_zero :
    criticalPointOrder 𝓘(ℝ, Fin 2 → ℂ)
      (cuspidalCubic ∘ FiniteHolomorphicMap.spherePow two_ne_zero) ((0 : ℂ) : OnePoint ℂ) = 3 := by
  rw [criticalPointOrder_comp contMDiff_real_cuspidalCubic isPseudoholomorphic_cuspidalCubic
    exists_cuspidalCubic_ne (.of_forall fun y ↦ FiniteHolomorphicMap.holomorphic _ y),
    FiniteHolomorphicMap.coe_spherePow, localMultiplicity_onePointMap_pow_zero, OnePoint.map_some,
    zero_pow two_ne_zero, criticalPointOrder_cuspidalCubic_zero]

/-- The composite of the cuspidal cubic with `z ↦ z²` has order `1 = (2 - 1) + 2 · 0` at `∞`,
where the cuspidal cubic is immersed. -/
theorem criticalPointOrder_cuspidalCubic_comp_sq_infty :
    criticalPointOrder 𝓘(ℝ, Fin 2 → ℂ)
      (cuspidalCubic ∘ FiniteHolomorphicMap.spherePow two_ne_zero) OnePoint.infty = 1 := by
  rw [criticalPointOrder_comp contMDiff_real_cuspidalCubic isPseudoholomorphic_cuspidalCubic
    exists_cuspidalCubic_ne (.of_forall fun y ↦ FiniteHolomorphicMap.holomorphic _ y),
    FiniteHolomorphicMap.coe_spherePow, localMultiplicity_onePointMap_pow_infty, OnePoint.map_infty,
    criticalPointOrder_cuspidalCubic_infty]

/-- **The composite of the cuspidal cubic with `z ↦ z²` has total critical order
`4 = R + d · Z(dv)`**, with `R = 2`, `d = 2` and `Z(dv) = 1`. -/
theorem totalCriticalPointOrder_cuspidalCubic_comp_sq :
    totalCriticalPointOrder 𝓘(ℝ, Fin 2 → ℂ)
      (cuspidalCubic ∘ FiniteHolomorphicMap.spherePow two_ne_zero) = 4 := by
  rw [contMDiff_real_cuspidalCubic.totalCriticalPointOrder_comp_finiteHolomorphicMap
    isPseudoholomorphic_cuspidalCubic exists_cuspidalCubic_ne,
    FiniteHolomorphicMap.coe_spherePow, ramificationDegree_onePointMap_pow two_ne_zero,
    degree_onePointMap_pow, totalCriticalPointOrder_cuspidalCubic]

/-! ### Double covers of elliptic curves -/

section Elliptic

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
  [T2Space S] [CompactSpace S] [ConnectedSpace S]
  {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsManifold 𝓘(ℂ) ∞ T]
  [T2Space T] [CompactSpace T]
  {E H N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {J : SmoothAlmostComplexStructure I N} {v : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯}

/-- A finite holomorphic map between closed Riemann surfaces of Euler characteristic `0`, with
connected target, is unramified, being a covering map. -/
private theorem ramificationDegree_eq_zero_of_eulerChar_eq_zero (φ : FiniteHolomorphicMap T S)
    (hS : eulerChar S = 0) (hT : eulerChar T = 0) : ramificationDegree φ = 0 :=
  φ.isCoveringMap_iff_ramificationDegree_eq_zero.1
    ((φ.isCoveringMap_iff_eulerChar_eq_zero hS).2 hT)

/-- **A cover of an immersed elliptic curve by an elliptic curve is immersed**: its total critical
order is `0`. -/
theorem totalCriticalPointOrder_comp_eq_zero_of_eulerChar_eq_zero
    (hJv : IsPseudoholomorphic (ofComplexManifold ℂ S) J v) (hne : ∃ x₁ x₂, v x₁ ≠ v x₂)
    (himm : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) I v x)) (φ : FiniteHolomorphicMap T S)
    (hS : eulerChar S = 0) (hT : eulerChar T = 0) :
    totalCriticalPointOrder I (v ∘ φ) = 0 := by
  rw [v.contMDiff.totalCriticalPointOrder_comp_finiteHolomorphicMap hJv hne,
    ramificationDegree_eq_zero_of_eulerChar_eq_zero φ hS hT,
    (totalCriticalPointOrder_eq_zero_iff v.contMDiff hJv hne).2 himm, mul_zero, add_zero]

-- **The normal index of a double cover of an elliptic curve is twice that of the curve.**
example [ConnectedSpace T] [T2Space N] [SigmaCompactSpace N]
    (G : Type) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
    [Fact (finrank ℝ (Fin (finrank ℝ E - 2) → ℝ) = 2 * finrank ℂ G)]
    (hJv : IsPseudoholomorphic (ofComplexManifold ℂ S) J v) (hne : ∃ x₁ x₂, v x₁ ≠ v x₂)
    (φ : FiniteHolomorphicMap T S) (hS : eulerChar S = 0) (hT : eulerChar T = 0)
    (hφ : RiemannSurface.degree φ = 2)
    (A : letI := (generalizedNormalPrebundle hJv hne).totalSpaceTopology
      letI := (generalizedNormalPrebundle hJv hne).toFiberBundle
      letI := (generalizedNormalPrebundle hJv hne).toVectorBundle
      FiniteBundleAtlas ℂ S G (generalizedNormalComplexStructure hJv hne).Fiber)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤)
    (B : haveI hJφ := hJv.comp_realContMDiffMap φ φ.holomorphic
      haveI hφne := exists_comp_finiteHolomorphicMap_ne hne φ
      letI := (generalizedNormalPrebundle hJφ hφne).totalSpaceTopology
      letI := (generalizedNormalPrebundle hJφ hφne).toFiberBundle
      letI := (generalizedNormalPrebundle hJφ hφne).toVectorBundle
      FiniteBundleAtlas ℂ T G (generalizedNormalComplexStructure hJφ hφne).Fiber) :
    haveI hJφ := hJv.comp_realContMDiffMap φ φ.holomorphic
    haveI hφne := exists_comp_finiteHolomorphicMap_ne hne φ
    letI := (generalizedNormalPrebundle hJv hne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJv hne).toFiberBundle
    letI := (generalizedNormalPrebundle hJv hne).toVectorBundle
    letI := VectorBundle.restrictScalars ℝ ℂ G (generalizedNormalComplexStructure hJv hne).Fiber
    haveI := contMDiffVectorBundle_generalizedNormalComplexStructure hJv hne G
    letI : AddCommGroup (zeroOneSobolevSections A volume p 0) := Submodule.addCommGroup _
    letI := (generalizedNormalPrebundle hJφ hφne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJφ hφne).toFiberBundle
    letI := (generalizedNormalPrebundle hJφ hφne).toVectorBundle
    letI := VectorBundle.restrictScalars ℝ ℂ G (generalizedNormalComplexStructure hJφ hφne).Fiber
    haveI := contMDiffVectorBundle_generalizedNormalComplexStructure hJφ hφne G
    letI : AddCommGroup (zeroOneSobolevSections B volume p 0) := Submodule.addCommGroup _
    ((isRealCauchyRiemannOperator_generalizedNormalCauchyRiemannOperator hJφ hφne G).sobolevL B
        (contMDiffCovariantDerivativeOn_generalizedNormalCauchyRiemannOperator hJφ hφne G)
        volume p).index =
      2 * ((isRealCauchyRiemannOperator_generalizedNormalCauchyRiemannOperator hJv hne G).sobolevL A
          (contMDiffCovariantDerivativeOn_generalizedNormalCauchyRiemannOperator hJv hne G)
          volume p).index := by
  refine (index_sobolevL_generalizedNormalCauchyRiemannOperator_comp_of_unramified G hJv hne φ
    (ramificationDegree_eq_zero_of_eulerChar_eq_zero φ hS hT) A hp hp_top B hp hp_top).trans ?_
  rw [hφ, Nat.cast_ofNat]

end Elliptic

end TauCeti.Examples.BranchedCover
