/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.LevelSet.Manifold
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Section
import Mathlib.Topology.MetricSpace.UniformConvergence
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Geometry.Symplectic.Hamiltonian.Variation.CompactSupport

/-!
# The zero set of the conformal Floer section near a regular solution

Let `(V, ω)` be a finite-dimensional symplectic vector space, `U ⊆ ℝ × ℝ` open with a conformal
weight `ρ`, the conformal factor of the metric `ρ (ds² + dt²)`, and `w` a solution of the Floer
equation `F(w) = ∂s w - X_{K_s}(w) + J(w) (∂t w - X_{K_t}(w)) = 0` for Floer data
`(J, K_s, K_t)`. For the pair of pants `ℂ ∖ {0, 1}` with its cylindrical weight
(`TauCeti.Floer.hasBoundedGeometry_cylindricalWeight`) these are the pairs of pants of the
pair-of-pants product, and for the plane with the cylindrical weight of a PSS plane
(`TauCeti.Floer.PSSPlane.hasBoundedGeometry_cylindricalWeight`) the PSS planes. The solutions near
`w` are sought as `u = w + ξ` with an increment `x = (ξ, ρ^(-1/2) ∂s ξ, ρ^(-1/2) ∂t ξ)` in the
Sobolev space `W^{1,p}_0(U, V)` of the metric, `2 < p < ∞`, and they are the zeros of the conformal
Floer section `TauCeti.SymplecticForm.floerConformalSection` around `w`. This file describes that
zero set, as `TauCeti.Geometry.Symplectic.Floer.Sobolev.ZeroSet` does for the Floer section of the
cylinder.

**Zeros are weak solutions.** Since `F(w) = 0`, the conformal Floer section vanishes at
`x = (ξ, ξ_s, ξ_t)` exactly when `u = w + ξ` solves the Floer equation weakly,

`∂s w + √ρ ξ_s - X_{K_s}(u) + J(u) (∂t w + √ρ ξ_t - X_{K_t}(u)) = 0`

almost everywhere, with the weak derivatives `√ρ ξ_s`, `√ρ ξ_t` of `ξ` in place of its classical
ones (`TauCeti.SymplecticForm.floerConformalSection_eq_zero_iff`). This holds on any space of `Lᵖ`
jets with continuous representatives, for a weight positive almost everywhere: the section is the
Floer equation read in the orthonormal frame `ρ^(-1/2) ∂s, ρ^(-1/2) ∂t`, and multiplying it by
`√ρ` gives the equation above. For jointly smooth data that are bounded, with their derivatives in
the target point, uniformly in the domain point, and a weight of bounded geometry, both this
description of the zeros and the strict differentiability of the section on `W^{1,p}_0(U, V)` at `0`
hold
(`TauCeti.SymplecticForm.hasStrictFDerivAt_floerConformalSection_zero_and_eq_zero_iff_of_contDiff`).

**The local model at a regular solution.** For a weight of bounded geometry the derivative of the
section at `0` is the `W^{1,p}` realization `D_w : W^{1,p}_0(U, V) → Lᵖ(U, ρ ds dt; V)` of the
linearized Floer operator along `w`
(`TauCeti.SymplecticForm.hasStrictFDerivAt_floerConformalSection_zero`). If `D_w` is Fredholm and
onto, of index `n`, the implicit function theorem (`TauCeti.levelSetChartModel`) gives a chart of a
neighbourhood of `w` in the space of these solutions onto an open subset of `ℝⁿ`, sending `w` to `0`
(`TauCeti.SymplecticForm.exists_openPartialHomeomorph_setOf_ae_floerConformal`). If
instead `D_w` is injective with closed range, in particular if it is onto of index zero with
finite-dimensional kernel, `w` is isolated among these solutions
(`TauCeti.SymplecticForm.not_accPt_setOf_floerConformalSection_eq_zero_of_injective`,
`TauCeti.SymplecticForm.not_accPt_setOf_floerConformalSection_eq_zero_of_index_eq_zero`). Unlike
a Floer cylinder of translation-invariant data, a pair of pants or a PSS plane has no translation
acting on it, so a regular solution of index zero is rigid and isolated: these are the solutions
the pair-of-pants product and the PSS maps count.

**Regular zero sets.** The conformal Floer section is `C¹`
(`TauCeti.SymplecticForm.contDiff_floerConformalSection`), with derivative at `x` the linearization
`TauCeti.quasilinearLinearization` of its coefficients, which is the `W^{1,p}` realization of the
linearized Floer operator along `w + ξ` under the hypotheses of
`TauCeti.SymplecticForm.quasilinearLinearization_eq_floerConformalW1pOperator`. If this
linearization is Fredholm and onto of index `n` at every zero, the zero set is a `C¹` manifold of
dimension `n` (`TauCeti.SymplecticForm.isManifold_setOf_floerConformalSection_eq_zero`). If it is
injective with closed range at every zero in a set `S` on which the zero set is compact, only
finitely many zeros lie in `S`
(`TauCeti.SymplecticForm.finite_setOf_floerConformalSection_eq_zero_inter`): a compact family of
rigid regular solutions is finite, which is what a count of rigid pairs of pants needs once
compactness has placed them in such a set.

## Main results

* `TauCeti.SymplecticForm.floerConformalSection_eq_zero_iff`: the zeros of the conformal Floer
  section around a solution are the weak solutions of the Floer equation.
* `TauCeti.SymplecticForm.hasStrictFDerivAt_floerConformalSection_zero_and_eq_zero_iff_of_contDiff`:
  for uniformly bounded smooth data the section is strictly differentiable at `0`, with derivative
  `D_w`, and its zeros are the weak solutions.
* `TauCeti.SymplecticForm.exists_openPartialHomeomorph_setOf_floerConformalSection_eq_zero` and
  `TauCeti.SymplecticForm.exists_openPartialHomeomorph_setOf_ae_floerConformal`: near
  a regular solution they are parametrized by `ℝⁿ`, `n` the index.
* `TauCeti.SymplecticForm.not_accPt_setOf_floerConformalSection_eq_zero_of_injective` and
  `TauCeti.SymplecticForm.not_accPt_setOf_floerConformalSection_eq_zero_of_index_eq_zero`: a
  solution whose linearization is injective with closed range is isolated.
* `TauCeti.SymplecticForm.isManifold_setOf_floerConformalSection_eq_zero`: a regular zero set of
  constant index `n` is a `C¹` manifold of dimension `n`.
* `TauCeti.SymplecticForm.finite_setOf_floerConformalSection_eq_zero_inter`: a compact piece of the
  zero set along which the linearization is injective with closed range is finite.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Section 3.1,
  Appendix A.3 and Appendix B, on the moduli spaces near regular solutions as zero sets of Fredholm
  sections in `W^{1,p}` charts, and on Sobolev spaces on Riemann surfaces with cylindrical ends.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the moduli spaces of pairs of pants.
-/

public section

open MeasureTheory Filter Function TauCeti.ConformalSobolev
open scoped ENNReal NNReal Topology BoundedContinuousFunction Manifold

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-! ### Zeros of the conformal Floer section are weak solutions -/

section Zeros

omit [FiniteDimensional ℝ V] in
/-- At a point of positive weight `r`, the Floer equation in the orthonormal frame, with the
derivatives of `w` and the Hamiltonian vector fields scaled by `r^(-1/2)`, holds exactly when the
Floer equation does, with the frame components `a`, `b` of the increment scaled by `√r`. -/
theorem inv_sqrt_smul_floer_eq_zero_iff {r : ℝ} (hr : 0 < r) (A : V →L[ℝ] V)
    (ws wt a b xs xt : V) :
    (√r)⁻¹ • ws + a + A ((√r)⁻¹ • wt + b) + (√r)⁻¹ • (-xs - A xt) = 0 ↔
      ws + √r • a - xs + A (wt + √r • b - xt) = 0 := by
  have hs : √r ≠ 0 := (Real.sqrt_pos.2 hr).ne'
  have h : (√r)⁻¹ • ws + a + A ((√r)⁻¹ • wt + b) + (√r)⁻¹ • (-xs - A xt) =
      (√r)⁻¹ • (ws + √r • a - xs + A (wt + √r • b - xt)) := by
    simp only [map_add, map_sub, map_smul, smul_add, smul_sub, smul_neg, smul_smul,
      inv_mul_cancel₀ hs, one_smul]
    abel
  rw [h, smul_eq_zero, or_iff_right (inv_ne_zero hs)]

variable {μ : Measure (ℝ × ℝ)} {X : Submodule ℝ (Lp (V × V × V) p μ)} {U : Set (ℝ × ℝ)}
  {ω : SymplecticForm V} {ρ : ℝ × ℝ → ℝ} {e : X →L[ℝ] (ℝ × ℝ →ᵇ V)}
  {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ} {w : ℝ × ℝ → V}

/-- **The zeros of the conformal Floer section are the weak solutions.** Let `e` give continuous
representatives of the values of the elements of `X`, let `U` carry almost all of `μ`, let `ρ` be
almost everywhere measurable and positive, and `ρ^(-1/2) ∂t w` bounded. Let `J` and the
zeroth-order term `ρ^(-1/2) G` in the orthonormal frame be continuous in `(z, y)` on `U × V` and
Lipschitz in `y` uniformly in `z`, with `J` bounded. If `w` solves the Floer equation almost
everywhere, then the conformal Floer section around `w` vanishes at `x = (ξ, ξ_s, ξ_t)` exactly
when `u = w + ξ`, with `ξ` read through `e x`, solves the Floer equation weakly:
`∂s w + √ρ ξ_s - X_{K_s}(u) + J(u) (∂t w + √ρ ξ_t - X_{K_t}(u)) = 0` almost everywhere. -/
theorem floerConformalSection_eq_zero_iff
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    (hU : ∀ᵐ z ∂μ, z ∈ U)
    (hJc : ContinuousOn (uncurry J) (U ×ˢ Set.univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ Set.univ))
    (hρ : AEMeasurable ρ μ) (hρpos : ∀ᵐ z ∂μ, 0 < ρ z) (hw : AEStronglyMeasurable w μ)
    {B C : ℝ} {K L : ℝ≥0}
    (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJL : ∀ z, LipschitzWith K (J z))
    (hGL : ∀ z, LipschitzWith L (ω.floerConformalZerothOrder ρ J Ks Kt z))
    (hFw : ∀ᵐ z ∂μ, ω.floerOperator J Ks Kt w z = 0) (x : X) :
    ω.floerConformalSection ρ e J Ks Kt w x = 0 ↔ ∀ᵐ z ∂μ,
      fderiv ℝ w z (1, 0) + √(ρ z) • ((x : Lp (V × V × V) p μ) z).2.1 -
          ω.hamiltonianVectorField (Ks z) (w z + e x z) +
        J z (w z + e x z) (fderiv ℝ w z (0, 1) + √(ρ z) • ((x : Lp (V × V × V) p μ) z).2.2 -
          ω.hamiltonianVectorField (Kt z) (w z + e x z)) = 0 := by
  -- Since `F(w) = 0`, the zero class represents the defect `ρ^(-1/2) F(w)` of the reference map.
  have hc : (0 : Lp V p μ) =ᵐ[μ] fun z ↦ (√(ρ z))⁻¹ • ω.floerOperator J Ks Kt w z := by
    filter_upwards [Lp.coeFn_zero V p μ, hFw] with z h₁ h₂
    rw [h₁, h₂, smul_zero, Pi.zero_apply]
  rw [← zero_add (ω.floerConformalSection ρ e J Ks Kt w x),
    add_floerConformalSection_eq_zero_iff he hU hJc hGc hρ hw hwB hJC hJL hGL hc x]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> filter_upwards [h, hρpos] with z hz hz'
  · rw [floerConformalZerothOrder_def, floerZerothOrder_def] at hz
    exact (inv_sqrt_smul_floer_eq_zero_iff hz' _ _ _ _ _ _ _).1 hz
  · rw [floerConformalZerothOrder_def, floerZerothOrder_def]
    exact (inv_sqrt_smul_floer_eq_zero_iff hz' _ _ _ _ _ _ _).2 hz

end Zeros

/-! ### The local model at a regular solution -/

section LocalModel

variable {U : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ} {ω : SymplecticForm V} {J : ℝ × ℝ → V → V →L[ℝ] V}
  {Ks Kt : ℝ × ℝ → V → ℝ} {w : ℝ × ℝ → V} {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V}
  {G' : ℝ × ℝ → V → V →L[ℝ] V}

/-- **The conformal Floer section of uniformly bounded smooth data.** Let `2 < p < ∞`, let `ρ` have
bounded geometry on `U`, and let `J` be jointly `C¹` and `K_s`, `K_t` jointly `C²`. Suppose that
`J`, its derivative in `y` and that of the zeroth-order term `ρ^(-1/2) G` in the orthonormal frame
are bounded, with derivatives Lipschitz in `y`, uniformly in `z`. Around an almost everywhere
strongly measurable map `w` that solves the Floer equation on `U`, with `ρ^(-1/2) ∂t w` bounded, the
conformal Floer section on `W^{1,p}_0(U, V)` is strictly differentiable at `0` with derivative the
linearized operator `D_w`, and its zeros are the weak solutions `w + ξ` of the Floer equation. -/
theorem hasStrictFDerivAt_floerConformalSection_zero_and_eq_zero_iff_of_contDiff
    (ω : SymplecticForm V) (hρ : HasBoundedGeometry U ρ) (hp : 2 < p) (hpt : p ≠ ∞)
    (hJ : ContDiff ℝ 1 (uncurry J)) (hKs : ContDiff ℝ 2 (uncurry Ks))
    (hKt : ContDiff ℝ 2 (uncurry Kt)) {A : ℝ≥0} (hJA : ∀ z y, ‖J z y‖ ≤ A)
    (hJ'A : ∀ z y, ‖fderiv ℝ (J z) y‖ ≤ A) (hJ'L : ∀ z, LipschitzWith A (fderiv ℝ (J z)))
    (hGA : ∀ z y, ‖fderiv ℝ (ω.floerConformalZerothOrder ρ J Ks Kt z) y‖ ≤ A)
    (hGL : ∀ z, LipschitzWith A (fderiv ℝ (ω.floerConformalZerothOrder ρ J Ks Kt z)))
    (hw : AEStronglyMeasurable w (areaMeasure U ρ)) {C : ℝ}
    (hwC : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ C)
    (hF : ∀ z ∈ U, ω.floerOperator J Ks Kt w z = 0) :
    HasStrictFDerivAt (ω.floerConformalSection ρ (continuousValue p hρ) J Ks Kt w)
      (ω.floerConformalW1pOperator U ρ p J Ks Kt w) 0 ∧
    ∀ ξ : W1p V U ρ p, ω.floerConformalSection ρ (continuousValue p hρ) J Ks Kt w ξ = 0 ↔
      ∀ᵐ z ∂areaMeasure U ρ,
        fderiv ℝ w z (1, 0) + √(ρ z) • ((ξ : Lp (V × V × V) p (areaMeasure U ρ)) z).2.1 -
            ω.hamiltonianVectorField (Ks z) (w z + continuousValue p hρ ξ z) +
          J z (w z + continuousValue p hρ ξ z)
            (fderiv ℝ w z (0, 1) + √(ρ z) • ((ξ : Lp (V × V × V) p (areaMeasure U ρ)) z).2.2 -
              ω.hamiltonianVectorField (Kt z) (w z + continuousValue p hρ ξ z)) = 0 := by
  have hJd (z : ℝ × ℝ) (y : V) : HasFDerivAt (J z) (fderiv ℝ (J z) y) y :=
    ((hJ.comp (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero y).hasFDerivAt
  have hGd (z : ℝ × ℝ) (y : V) : HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z)
      (fderiv ℝ (ω.floerConformalZerothOrder ρ J Ks Kt z) y) y :=
    (ω.hasFDerivAt_floerConformalZerothOrder _ (((ω.contDiff_uncurry_floerZerothOrder (n := 1) hJ
      (by norm_num [hKs]) (by norm_num [hKt])).comp
        (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero
          y).hasFDerivAt).differentiableAt.hasFDerivAt
  obtain ⟨hGc, hJ'c, hG'c⟩ := ω.continuousOn_fderiv_structure_and_floerConformalZerothOrder
    hρ.isWeight.isOpen hρ.isWeight.continuousOn hρ.isWeight.pos hJ.contDiffOn hKs.contDiffOn
    hKt.contDiffOn (fun z _ ↦ hJd z) (fun z _ ↦ hGd z)
  have hU := ae_areaMeasure_mem (ρ := ρ) hρ.isWeight.isOpen.measurableSet
  constructor
  · exact hasStrictFDerivAt_floerConformalSection_zero hρ hp hpt hJ.continuous.continuousOn hGc hJ'c
      hG'c hw hwC hJA hJd hJ'A (LipschitzWith.uniformEquicontinuous _ A hJ'L) hGd hGA
      (LipschitzWith.uniformEquicontinuous _ A hGL)
      (fun z ↦ ω.differentiable_hamiltonianVectorField_of_contDiff_uncurry hKs z _)
      (fun z ↦ ω.differentiable_hamiltonianVectorField_of_contDiff_uncurry hKt z _)
  · exact floerConformalSection_eq_zero_iff (fst_ae_eq_continuousValue hρ hp hpt) hU
      hJ.continuous.continuousOn hGc hρ.isWeight.aemeasurable (hU.mono hρ.isWeight.pos) hw hwC hJA
      (fun z ↦ lipschitzWith_of_norm_hasFDerivAt_le (hJd z) (hJ'A z))
      (fun z ↦ lipschitzWith_of_norm_hasFDerivAt_le (hGd z) (hGA z)) (hU.mono hF)

/-- **Near a regular solution, the zeros of the conformal Floer section are parametrized by
`ℝⁿ`.** Let `2 < p < ∞`, let `ρ` have bounded geometry on `U`, and let the data satisfy the
hypotheses of `TauCeti.SymplecticForm.hasStrictFDerivAt_floerConformalSection_zero`:
`ρ^(-1/2) ∂t w` and `J` bounded, `J` and the zeroth-order term `ρ^(-1/2) G` in the orthonormal frame
continuous in `(z, y)` on `U × V` and differentiable in `y` with bounded, uniformly equicontinuous
derivatives `J'` and `G'` continuous on `U × V`, and the Hamiltonian vector fields differentiable
along `w`. If the linearized operator `D_w : W^{1,p}_0(U, V) → Lᵖ(U, ρ ds dt; V)` is Fredholm and
onto, of index `n`, then a neighbourhood of `0` in the zero set of the conformal Floer section
around `w` is homeomorphic to an open subset of `ℝⁿ`, by a chart sending `0` to `0`. -/
theorem exists_openPartialHomeomorph_setOf_floerConformalSection_eq_zero
    (hρ : HasBoundedGeometry U ρ) (hp : 2 < p) (hpt : p ≠ ∞)
    (hJc : ContinuousOn (uncurry J) (U ×ˢ Set.univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ Set.univ))
    (hJ'c : ContinuousOn (uncurry J') (U ×ˢ Set.univ))
    (hG'c : ContinuousOn (uncurry G') (U ×ˢ Set.univ))
    (hw : AEStronglyMeasurable w (areaMeasure U ρ)) {B C : ℝ} {K L : ℝ≥0}
    (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'u : UniformEquicontinuous J')
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'u : UniformEquicontinuous G')
    (hKs : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) (w z))
    (hKt : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) (w z))
    (hFred : (ω.floerConformalW1pOperator U ρ p J Ks Kt w).IsFredholm)
    (hsurj : Function.Surjective (ω.floerConformalW1pOperator U ρ p J Ks Kt w)) {n : ℕ}
    (hn : (ω.floerConformalW1pOperator U ρ p J Ks Kt w).index = n) :
    ∃ φ : OpenPartialHomeomorph
        {x : W1p V U ρ p | ω.floerConformalSection ρ (continuousValue p hρ) J Ks Kt w x = 0}
        (Fin n → ℝ),
      ⟨0, floerConformalSection_zero ..⟩ ∈ φ.source ∧ φ ⟨0, floerConformalSection_zero ..⟩ = 0 := by
  have hS := hasStrictFDerivAt_floerConformalSection_zero hρ hp hpt hJc hGc hJ'c hG'c hw hwB hJC
    hJ hJ'K hJ'u hG hG'K hG'u hKs hKt
  have hk := ((ω.floerConformalW1pOperator U ρ p J Ks Kt w).finrank_ker_eq_iff_index_eq hsurj).2 hn
  exact ⟨levelSetChartModel hS (LinearMap.range_eq_top.2 hsurj) hFred.closedComplemented_ker
      hFred.finite_ker hk (floerConformalSection_zero ..),
    mem_levelSetChartModel_source .., levelSetChartModel_apply_self ..⟩

/-- **Near a regular solution, the solutions of the Floer equation are parametrized by `ℝⁿ`.**
Under the hypotheses of
`TauCeti.SymplecticForm.exists_openPartialHomeomorph_setOf_floerConformalSection_eq_zero`, let `w`
solve the Floer equation almost everywhere, with linearized operator
`D_w : W^{1,p}_0(U, V) → Lᵖ(U, ρ ds dt; V)` Fredholm and onto, of index `n`. Then a neighbourhood
of `0` in the set of increments `x = (ξ, ξ_s, ξ_t) ∈ W^{1,p}_0(U, V)` for which `u = w + ξ` solves
the Floer equation weakly, `∂s w + √ρ ξ_s - X_{K_s}(u) + J(u) (∂t w + √ρ ξ_t - X_{K_t}(u)) = 0`
almost everywhere, is homeomorphic to an open subset of `ℝⁿ`, by a chart sending `0`, the solution
`w` itself, to `0`. -/
theorem exists_openPartialHomeomorph_setOf_ae_floerConformal
    (hρ : HasBoundedGeometry U ρ) (hp : 2 < p) (hpt : p ≠ ∞)
    (hJc : ContinuousOn (uncurry J) (U ×ˢ Set.univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ Set.univ))
    (hJ'c : ContinuousOn (uncurry J') (U ×ˢ Set.univ))
    (hG'c : ContinuousOn (uncurry G') (U ×ˢ Set.univ))
    (hw : AEStronglyMeasurable w (areaMeasure U ρ)) {B C : ℝ} {K L : ℝ≥0}
    (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'u : UniformEquicontinuous J')
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'u : UniformEquicontinuous G')
    (hKs : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) (w z))
    (hKt : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) (w z))
    (hFw : ∀ᵐ z ∂areaMeasure U ρ, ω.floerOperator J Ks Kt w z = 0)
    (hFred : (ω.floerConformalW1pOperator U ρ p J Ks Kt w).IsFredholm)
    (hsurj : Function.Surjective (ω.floerConformalW1pOperator U ρ p J Ks Kt w)) {n : ℕ}
    (hn : (ω.floerConformalW1pOperator U ρ p J Ks Kt w).index = n) :
    ∃ φ : OpenPartialHomeomorph {x : W1p V U ρ p | ∀ᵐ z ∂areaMeasure U ρ,
        fderiv ℝ w z (1, 0) + √(ρ z) • ((x : Lp (V × V × V) p (areaMeasure U ρ)) z).2.1 -
            ω.hamiltonianVectorField (Ks z) (w z + continuousValue p hρ x z) +
          J z (w z + continuousValue p hρ x z)
            (fderiv ℝ w z (0, 1) + √(ρ z) • ((x : Lp (V × V × V) p (areaMeasure U ρ)) z).2.2 -
              ω.hamiltonianVectorField (Kt z) (w z + continuousValue p hρ x z)) = 0}
        (Fin n → ℝ),
      ∃ h0, ⟨0, h0⟩ ∈ φ.source ∧ φ ⟨0, h0⟩ = 0 := by
  -- Bounded derivatives in `y` make `J` and `ρ^(-1/2) G` Lipschitz in `y`, as the pointwise
  -- formula of the conformal Floer section requires.
  have hJL : ∀ z, LipschitzWith K (J z) := fun z ↦ lipschitzWith_of_nnNorm_fderiv_le
    (fun y ↦ (hJ z y).differentiableAt) fun y ↦ by rw [(hJ z y).fderiv]; exact_mod_cast hJ'K z y
  have hGL : ∀ z, LipschitzWith L (ω.floerConformalZerothOrder ρ J Ks Kt z) := fun z ↦
    lipschitzWith_of_nnNorm_fderiv_le (fun y ↦ (hG z y).differentiableAt) fun y ↦ by
      rw [(hG z y).fderiv]; exact_mod_cast hG'K z y
  -- The area measure is carried by `U`, on which the weight is positive.
  have hU := ae_areaMeasure_mem (ρ := ρ) hρ.isWeight.isOpen.measurableSet
  have hρpos : ∀ᵐ z ∂areaMeasure U ρ, 0 < ρ z := by
    filter_upwards [hU] with z hz using hρ.isWeight.pos z hz
  have hiff := floerConformalSection_eq_zero_iff (fst_ae_eq_continuousValue hρ hp hpt) hU hJc hGc
    hρ.isWeight.aemeasurable hρpos hw hwB hJC hJL hGL hFw
  obtain ⟨φ, hφs, hφ0⟩ := exists_openPartialHomeomorph_setOf_floerConformalSection_eq_zero hρ hp
    hpt hJc hGc hJ'c hG'c hw hwB hJC hJ hJ'K hJ'u hG hG'K hG'u hKs hKt hFred hsurj hn
  -- Transport the chart along the equality of the zero set with the set of weak solutions.
  refine Eq.subst (motive := fun S : Set (W1p V U ρ p) ↦
    ∃ φ : OpenPartialHomeomorph S (Fin n → ℝ), ∃ h0, ⟨0, h0⟩ ∈ φ.source ∧ φ ⟨0, h0⟩ = 0)
    ?_ ⟨φ, floerConformalSection_zero .., hφs, hφ0⟩
  exact Set.ext hiff

/-- **A solution whose linearization is injective with closed range is isolated.** Under the
hypotheses of `TauCeti.SymplecticForm.hasStrictFDerivAt_floerConformalSection_zero`, if the
linearized operator `D_w : W^{1,p}_0(U, V) → Lᵖ(U, ρ ds dt; V)` along `w` is injective with closed
range, then `0` is not an accumulation point of the zero set of the conformal Floer section around
`w`: no other zero lies in some neighbourhood of `0` in `W^{1,p}_0(U, V)`. -/
theorem not_accPt_setOf_floerConformalSection_eq_zero_of_injective
    (hρ : HasBoundedGeometry U ρ) (hp : 2 < p) (hpt : p ≠ ∞)
    (hJc : ContinuousOn (uncurry J) (U ×ˢ Set.univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ Set.univ))
    (hJ'c : ContinuousOn (uncurry J') (U ×ˢ Set.univ))
    (hG'c : ContinuousOn (uncurry G') (U ×ˢ Set.univ))
    (hw : AEStronglyMeasurable w (areaMeasure U ρ)) {B C : ℝ} {K L : ℝ≥0}
    (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'u : UniformEquicontinuous J')
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'u : UniformEquicontinuous G')
    (hKs : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) (w z))
    (hKt : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) (w z))
    (hinj : Function.Injective (ω.floerConformalW1pOperator U ρ p J Ks Kt w))
    (hclosed : IsClosed (Set.range (ω.floerConformalW1pOperator U ρ p J Ks Kt w))) :
    ¬ AccPt (0 : W1p V U ρ p)
      (𝓟 {x | ω.floerConformalSection ρ (continuousValue p hρ) J Ks Kt w x = 0}) :=
  not_accPt_levelSet_of_injective_of_isClosed_range
    (hasStrictFDerivAt_floerConformalSection_zero hρ hp hpt hJc hGc hJ'c hG'c hw hwB hJC hJ hJ'K
      hJ'u hG hG'K hG'u hKs hKt).hasFDerivAt hinj hclosed

/-- **A rigid regular solution is isolated.** Under the hypotheses of
`TauCeti.SymplecticForm.hasStrictFDerivAt_floerConformalSection_zero`, if the linearized operator
`D_w : W^{1,p}_0(U, V) → Lᵖ(U, ρ ds dt; V)` along `w` is onto, of index `0`, with
finite-dimensional kernel, then `0` is not an accumulation point of the zero set of the conformal
Floer section around `w`. -/
theorem not_accPt_setOf_floerConformalSection_eq_zero_of_index_eq_zero
    (hρ : HasBoundedGeometry U ρ) (hp : 2 < p) (hpt : p ≠ ∞)
    (hJc : ContinuousOn (uncurry J) (U ×ˢ Set.univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ Set.univ))
    (hJ'c : ContinuousOn (uncurry J') (U ×ˢ Set.univ))
    (hG'c : ContinuousOn (uncurry G') (U ×ˢ Set.univ))
    (hw : AEStronglyMeasurable w (areaMeasure U ρ)) {B C : ℝ} {K L : ℝ≥0}
    (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'u : UniformEquicontinuous J')
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'u : UniformEquicontinuous G')
    (hKs : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) (w z))
    (hKt : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) (w z))
    (hsurj : Function.Surjective (ω.floerConformalW1pOperator U ρ p J Ks Kt w))
    (hfin : FiniteDimensional ℝ (ω.floerConformalW1pOperator U ρ p J Ks Kt w).ker)
    (hindex : (ω.floerConformalW1pOperator U ρ p J Ks Kt w).index = 0) :
    ¬ AccPt (0 : W1p V U ρ p)
      (𝓟 {x | ω.floerConformalSection ρ (continuousValue p hρ) J Ks Kt w x = 0}) :=
  not_accPt_levelSet_of_index_eq_zero
    (hasStrictFDerivAt_floerConformalSection_zero hρ hp hpt hJc hGc hJ'c hG'c hw hwB hJC hJ hJ'K
      hJ'u hG hG'K hG'u hKs hKt).hasFDerivAt (LinearMap.range_eq_top.2 hsurj) hfin hindex

end LocalModel

/-! ### Regular zero sets -/

section Regular

variable {μ : Measure (ℝ × ℝ)} {X : Submodule ℝ (Lp (V × V × V) p μ)} [CompleteSpace X]
  {U : Set (ℝ × ℝ)} {ω : SymplecticForm V} {ρ : ℝ × ℝ → ℝ} {e : X →L[ℝ] (ℝ × ℝ →ᵇ V)}
  {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ} {w : ℝ × ℝ → V}
  {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}

/-- **A regular zero set of the conformal Floer section is a `C¹` manifold of dimension the
index.** Let `e` give continuous representatives of the values of the elements of a complete space
`X` of `Lᵖ` jets, and let the data satisfy the hypotheses of
`TauCeti.SymplecticForm.hasStrictFDerivAt_floerConformalSection`. If at every zero `x` of the
conformal Floer section around `w` its derivative, the linearization
`TauCeti.quasilinearLinearization` of the Floer coefficients in the orthonormal frame at `x`, is
Fredholm and onto of index `n`, then the implicit-function charts of `TauCeti.levelSetChartedSpace`
make the zero set a `C¹` manifold modelled on `ℝⁿ`. On `W^{1,p}_0(U, V)` of a weight of bounded
geometry, `2 < p < ∞`, this linearization is the linearized Floer operator `D_{w + ξ}` under the
hypotheses of `TauCeti.SymplecticForm.quasilinearLinearization_eq_floerConformalW1pOperator`. -/
theorem isManifold_setOf_floerConformalSection_eq_zero
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    (hU : ∀ᵐ z ∂μ, z ∈ U)
    (hJc : ContinuousOn (uncurry J) (U ×ˢ Set.univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ Set.univ))
    (hJ'c : ContinuousOn (uncurry J') (U ×ˢ Set.univ))
    (hG'c : ContinuousOn (uncurry G') (U ×ˢ Set.univ))
    (hρ : AEMeasurable ρ μ) (hw : AEStronglyMeasurable w μ) {B C : ℝ} {K L : ℝ≥0}
    (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'u : UniformEquicontinuous J')
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'u : UniformEquicontinuous G') {n : ℕ}
    (hFred : ∀ x ∈ {x | ω.floerConformalSection ρ e J Ks Kt w x = 0},
      (quasilinearLinearization e J J' G' w
        (fun z ↦ (√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)) x).IsFredholm)
    (hsurj : ∀ x ∈ {x | ω.floerConformalSection ρ e J Ks Kt w x = 0},
      Function.Surjective (quasilinearLinearization e J J' G' w
        (fun z ↦ (√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)) x))
    (hindex : ∀ x ∈ {x | ω.floerConformalSection ρ e J Ks Kt w x = 0},
      (quasilinearLinearization e J J' G' w
        (fun z ↦ (√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)) x).index = n) :
    letI := levelSetChartedSpace (fun x _ ↦ hasStrictFDerivAt_floerConformalSection he hU hJc hGc
      hJ'c hG'c hρ hw hwB hJC hJ hJ'K hJ'u hG hG'K hG'u x) hFred hsurj hindex
    IsManifold 𝓘(ℝ, Fin n → ℝ) 1 {x | ω.floerConformalSection ρ e J Ks Kt w x = 0} :=
  isManifold_levelSet _ hFred hsurj hindex fun _ _ ↦
    (contDiff_floerConformalSection he hU hJc hGc hJ'c hG'c hρ hw hwB hJC hJ hJ'K hJ'u hG hG'K
      hG'u).contDiffAt

/-- **A compact family of rigid regular zeros is finite.** Under the hypotheses of
`TauCeti.SymplecticForm.hasStrictFDerivAt_floerConformalSection`, let `S` be a set on which the
zero set of the conformal Floer section around `w` is compact. If at every zero in `S` the
linearization `TauCeti.quasilinearLinearization` of the Floer coefficients in the orthonormal frame
is injective with closed range, then only finitely many zeros of the conformal Floer section lie in
`S`. -/
theorem finite_setOf_floerConformalSection_eq_zero_inter
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    (hU : ∀ᵐ z ∂μ, z ∈ U)
    (hJc : ContinuousOn (uncurry J) (U ×ˢ Set.univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ Set.univ))
    (hJ'c : ContinuousOn (uncurry J') (U ×ˢ Set.univ))
    (hG'c : ContinuousOn (uncurry G') (U ×ˢ Set.univ))
    (hρ : AEMeasurable ρ μ) (hw : AEStronglyMeasurable w μ) {B C : ℝ} {K L : ℝ≥0}
    (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'u : UniformEquicontinuous J')
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'u : UniformEquicontinuous G') {S : Set X}
    (hS : IsCompact ({x | ω.floerConformalSection ρ e J Ks Kt w x = 0} ∩ S))
    (hinj : ∀ x ∈ {x | ω.floerConformalSection ρ e J Ks Kt w x = 0} ∩ S,
      Function.Injective (quasilinearLinearization e J J' G' w
        (fun z ↦ (√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)) x))
    (hclosed : ∀ x ∈ {x | ω.floerConformalSection ρ e J Ks Kt w x = 0} ∩ S,
      IsClosed (Set.range (quasilinearLinearization e J J' G' w
        (fun z ↦ (√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)) x))) :
    ({x | ω.floerConformalSection ρ e J Ks Kt w x = 0} ∩ S).Finite :=
  finite_levelSet_inter_of_injective_of_isClosed_range hS
    (fun x _ ↦ (hasStrictFDerivAt_floerConformalSection he hU hJc hGc hJ'c hG'c hρ hw hwB hJC hJ
      hJ'K hJ'u hG hG'K hG'u x).hasFDerivAt) hinj hclosed

end Regular

end TauCeti.SymplecticForm
