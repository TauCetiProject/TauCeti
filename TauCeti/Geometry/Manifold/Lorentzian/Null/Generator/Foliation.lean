/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Interior
public import TauCeti.Geometry.Manifold.Foliation.LineField
public import TauCeti.Geometry.Manifold.Lorentzian.Null.Generator.Basic
public import TauCeti.Geometry.Manifold.Lorentzian.Null.Screen
import TauCeti.Geometry.Manifold.Flow.PartialDiffeomorph
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.IntegralCurve.Velocity
import TauCeti.Geometry.Manifold.VectorField.Immersion

/-!
# The foliation of a null hypersurface by its null generators

Let `g` be a `C^k` nondegenerate metric of any signature and `F : S → M` a null hypersurface of
class `C^(n+1)`, with `1 ≤ n ≤ k`. The radicals of the induced forms are the null lines, so they
form a `C^n` line field on `S`, which is the tangent distribution of a `C^n` foliation of rank one:
the *generator foliation*. It depends only on `g` and `F`, not on the choice of a null normal.

Let `L` be a null normal, of class `C^m` near an interior point `y` of `S`, `1 ≤ m ≤ n`. The field
`X` with `dF X = L` is tangent to the generator foliation, and a flow box for `X` is a `C^m`
foliation chart at `y`, onto a ball of `ℝ × Q`, whose horizontal lines are mapped by `F` to curves
with velocity `L`. These are null generators, defined for times on both sides of `0`.

If `S` has no boundary and `L` is a global `C¹` null normal, the leaf of the generator foliation
through `y` is the whole null generator through `y`: the trace of a curve whose image in `M` is a
geodesic of the Levi-Civita connection with initial velocity `L y`.

A null hypersurface with boundary or corners restricts to one on the interior of `S`, which has no
boundary, so the last statement describes the leaves of the generator foliation of the interior.
At a boundary point the null generator may leave `S` at once in one direction, as for the null
half-plane `{t = x, t ≥ 0}`, so there need not be one in `S` defined for times on both sides of `0`;
see `TauCeti.Geometry.Manifold.Lorentzian.Null.Generator.Corner`.

## Main definitions

In the namespace `TauCeti.Manifold.ContMDiffNondegenerateMetric`:

* `IsNullHypersurface.generatorFoliation`: the foliation of a null hypersurface by null generators.

## Main results

* `IsNormalOn.generatorFoliation_distribution_eq_span`: its tangent line is spanned by the tangent
  field of a null normal, which is tangent to the foliation
  (`IsNormalOn.mem_generatorFoliation_distribution`).
* `IsNormalOn.exists_isFoliationChart_generatorFoliation`: flow boxes of null generators at interior
  points.
* `IsNormalOn.exists_leaf_generatorFoliation_eq_image`: the leaves are null geodesics.
* `IsNormalOn.exists_leaf_generatorFoliation_interior_eq_image`: the leaves of the generator
  foliation of the interior are null geodesics.

## References

* G. J. Galloway, *Null geometry and the Einstein equations*, 2004, Proposition 3.1, p. 5.
* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013), Theorem 9.22
  and Chapter 19.
-/

public section

noncomputable section

open Bundle CovariantDerivative Function Module Set Topology
open scoped ContDiff Manifold

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H' S] {k n : ℕ∞ω}
  {g : ContMDiffNondegenerateMetric (I := I) (M := M) k}
  {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)} {F : S → M}

/-! ### The generator foliation -/

namespace IsNullHypersurface

variable [IsManifold J (n + 1) S]

/-- The model space of a null hypersurface which has a point is finite-dimensional. -/
private theorem finiteDimensional_model (hF : g.IsNullHypersurface J F) (y : S) :
    FiniteDimensional ℝ E' :=
  hF.isImmersion.finiteDimensional_tangentSpace y one_ne_zero

/-- The null lines of a null hypersurface of class `C^(n+1)` form a `C^n` line field. -/
theorem isContMDiffDistribution_ker_inducedForm (hF : g.IsNullHypersurface J F)
    (hF1 : ContMDiff J I (n + 1) F) (hnk : n ≤ k) :
    letI : IsManifold J 1 S := .of_le (n := n + 1) le_add_self
    IsContMDiffDistribution J n 1 fun y ↦ LinearMap.ker (g.inducedForm J F y) := by
  have : IsManifold J 1 S := .of_le (n := n + 1) le_add_self
  refine isContMDiffDistribution_iff.mpr fun y ↦ ?_
  have := hF.finiteDimensional_model y
  exact isContMDiffDistribution_iff.mp
    (g.isContMDiffDistribution_ker_inducedForm hF1 hnk hF.finrank_ker_inducedForm) y

/-- **The generator foliation.** The `C^n` foliation of rank one of a null hypersurface `F : S → M`
of class `C^(n+1)`, for a metric of class `C^k` with `1 ≤ n ≤ k`, whose tangent line at `y` is the
null line, the radical of the induced form. -/
def generatorFoliation (hF : g.IsNullHypersurface J F) (hF1 : ContMDiff J I (n + 1) F)
    (hn : 1 ≤ n) (hnk : n ≤ k) : Foliation J n S 1 where
  one_le := hn
  distribution y := LinearMap.ker (g.inducedForm J F y)
  isContMDiffDistribution := hF.isContMDiffDistribution_ker_inducedForm hF1 hnk
  isInvolutiveDistribution := by
    have : IsManifold J 1 S := .of_le (n := n + 1) le_add_self
    have : IsManifold J 2 S := .of_le (n := n + 1) (by rw [← one_add_one_eq_two]; gcongr)
    refine isInvolutiveDistribution_iff.mpr fun U hU V W hV hW hVD hWD y hy ↦ ?_
    have := hF.isImmersion.completeSpace y
    exact isInvolutiveDistribution_iff.mp
      (isInvolutiveDistribution_of_finrank_eq_one hF.finrank_ker_inducedForm) hU hV hW hVD hWD y hy

/-- The tangent line of the generator foliation is the radical of the induced form. -/
@[simp]
theorem generatorFoliation_distribution (hF : g.IsNullHypersurface J F)
    (hF1 : ContMDiff J I (n + 1) F) (hn : 1 ≤ n) (hnk : n ≤ k) (y : S) :
    (hF.generatorFoliation hF1 hn hnk).distribution y = LinearMap.ker (g.inducedForm J F y) :=
  (rfl)

end IsNullHypersurface

namespace IsNormalOn

variable {L : (y : S) → TangentSpace I (F y)} {U : Set S} {y : S}

/-- The tangent line of the generator foliation is spanned by the tangent vector `x` with
`dF x = L y`, for any null normal `L`. -/
theorem generatorFoliation_distribution_eq_span [IsManifold J (n + 1) S]
    (hL : g.IsNormalOn J F L U) (hF : g.IsNullHypersurface J F) (hF1 : ContMDiff J I (n + 1) F)
    (hn : 1 ≤ n) (hnk : n ≤ k) (hy : y ∈ U) {x : TangentSpace J y}
    (hx : mfderiv J I F y x = L y) :
    (hF.generatorFoliation hF1 hn hnk).distribution y = Submodule.span ℝ {x} :=
  (hF.generatorFoliation_distribution hF1 hn hnk y).trans (hL.ker_inducedForm_eq_span hF hy hx)

/-- A tangent vector `x` with `dF x = L y`, for a null normal `L`, is tangent to the generator
foliation. -/
theorem mem_generatorFoliation_distribution [IsManifold J (n + 1) S]
    (hL : g.IsNormalOn J F L U) (hF : g.IsNullHypersurface J F) (hF1 : ContMDiff J I (n + 1) F)
    (hn : 1 ≤ n) (hnk : n ≤ k) (hy : y ∈ U) {x : TangentSpace J y}
    (hx : mfderiv J I F y x = L y) :
    x ∈ (hF.generatorFoliation hF1 hn hnk).distribution y :=
  hL.generatorFoliation_distribution_eq_span hF hF1 hn hnk hy hx ▸
    Submodule.mem_span_singleton_self x

/-- **Flow boxes of null generators.** Let `F : S → M` be a null hypersurface of class `C^(n+1)` and
let `L` be a null normal on an open set `U`, of class `C^m`, with `1 ≤ m ≤ n ≤ k`. Every interior
point `y` of `S` in `U` lies in the domain, contained in `U`, of a `C^m` chart `φ` of the generator
foliation with `φ y = 0`, whose target is a ball of `ℝ × Q` centred at `0`. Its horizontal lines
`t ↦ F (φ⁻¹ (t, q))` are null generators: they have velocity `L` and are pregeodesics of the
Levi-Civita connection. Here `Q` is any space of dimension `dim S - 1`. -/
theorem exists_isFoliationChart_generatorFoliation [IsManifold J (n + 1) S] {Q : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] (hL : g.IsNormalOn J F L U)
    (hF : g.IsNullHypersurface J F) (hcov : g.IsLeviCivitaConnection cov)
    (hF1 : ContMDiff J I (n + 1) F) (hn : 1 ≤ n) (hnk : n ≤ k) {m : ℕ∞} (hm : 1 ≤ m)
    (hmn : (m : ℕ∞ω) ≤ n) (hQ : finrank ℝ Q + 1 = finrank ℝ E') (hU : IsOpen U)
    (hLm : ContMDiffOn J I.tangent m
      (fun y ↦ TotalSpace.mk' E (E := TangentSpace I) (F y) (L y)) U)
    (hy : y ∈ U) (hyJ : J.IsInteriorPoint y) :
    ∃ (φ : PartialDiffeomorph J 𝓘(ℝ, ℝ × Q) S (ℝ × Q) m) (r : ℝ),
      (hF.generatorFoliation hF1 hn hnk).IsFoliationChart φ ∧ y ∈ φ.source ∧ φ y = 0 ∧ 0 < r ∧
      φ.target = Metric.ball 0 r ∧ φ.source ⊆ U ∧ ∀ q : Q,
        cov.IsPregeodesicOn (fun t ↦ F (φ.symm (t, q))) {t | (t, q) ∈ φ.target} ∧
        ∀ t, (t, q) ∈ φ.target →
          curveVelocity I (fun t ↦ F (φ.symm (t, q))) t = L (φ.symm (t, q)) := by
  have h2 : (2 : ℕ∞ω) ≤ n + 1 := by rw [← one_add_one_eq_two]; gcongr
  have : IsManifold J 2 S := .of_le (n := n + 1) h2
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have := hF.finiteDimensional_model y
  have hm1 : (1 : ℕ∞ω) ≤ m := by exact_mod_cast hm
  obtain ⟨X, hX⟩ := hL.exists_mfderiv_eq hF
  have hXm := hF.isImmersion.contMDiffOn_vectorField_of_mfderiv_eq one_ne_zero hU hF1.contMDiffOn
    (by gcongr) hLm hX
  obtain ⟨φ, r, hφ, hyφ, hφy, hr, htarget, hφU, hφX⟩ :=
    (hF.generatorFoliation hF1 hn hnk).exists_isFoliationChart_mfderiv_eq hm hmn hQ
      (hU.mem_nhds hy) hXm
      (fun z hz ↦ hL.mem_generatorFoliation_distribution hF hF1 hn hnk hz (hX z hz)) hyJ
      (hL.ne_zero_of_mfderiv_eq hy (hX y hy))
  refine ⟨φ, r, hφ, hyφ, hφy, hr, htarget, hφU, fun q ↦ ?_⟩
  -- The horizontal lines are integral curves of `X`, on an open set of times.
  have hσ := φ.isMIntegralCurveOn_symm_prodMk (zero_lt_one.trans_le hm1).ne' hφX q
  have hopen : IsOpen {t : ℝ | (t, q) ∈ φ.target} :=
    φ.open_target.preimage (by fun_prop : Continuous fun t : ℝ ↦ (t, q))
  have hσU (t : ℝ) (ht : (t, q) ∈ φ.target) : φ.symm (t, q) ∈ U := hφU (φ.map_target ht)
  refine ⟨hL.isPregeodesicOn_comp hF hcov (hn.trans hnk) hU (hF1.of_le h2).contMDiffOn
    (hLm.of_le hm1) hX hσ hopen.uniqueDiffOn hσU, fun t ht ↦ ?_⟩
  rw [← hX _ (hσU t ht), ← curveVelocityWithin_of_mem_nhds (hopen.mem_nhds ht)]
  exact curveVelocityWithin_comp_of_isMIntegralCurveOn hσ (hopen.uniqueDiffOn t ht) ht
    (hF.isImmersion.contMDiff.mdifferentiable one_ne_zero _)

/-- **The leaves of the generator foliation are null geodesics.** Let `F : S → M` be a null
hypersurface without boundary, of class `C^(n+1)`, with a `C¹` null normal `L`. The leaf of the
generator foliation through `y` is the trace of a curve `τ` with `τ 0 = y`, defined on an open
interval around `0`, whose image `F ∘ τ` is a geodesic of the Levi-Civita connection with initial
velocity `L y`, and whose velocity is everywhere null, being a positive multiple of `L`. -/
theorem exists_leaf_generatorFoliation_eq_image [IsManifold J (n + 1) S] [T2Space S]
    [BoundarylessManifold J S] (hL : g.IsNormalOn J F L univ) (hF : g.IsNullHypersurface J F)
    (hcov : g.IsLeviCivitaConnection cov) (hF1 : ContMDiff J I (n + 1) F) (hn : 1 ≤ n)
    (hnk : n ≤ k)
    (hL1 : ContMDiff J I.tangent 1 fun y ↦ TotalSpace.mk' E (E := TangentSpace I) (F y) (L y))
    (y : S) :
    ∃ (τ : ℝ → S) (u : Set ℝ), IsOpen u ∧ u.OrdConnected ∧ 0 ∈ u ∧ τ 0 = y ∧ ContinuousOn τ u ∧
      (hF.generatorFoliation hF1 hn hnk).leaf y = τ '' u ∧ cov.IsGeodesicOn (F ∘ τ) u ∧
      curveVelocityLift I (F ∘ τ) 0 = TotalSpace.mk' E (F y) (L y) ∧
      ∀ t ∈ u, (g (F (τ t))).toBilinForm.IsNull (curveVelocity I (F ∘ τ) t) ∧
        ∃ c : ℝ, 0 < c ∧ curveVelocity I (F ∘ τ) t = c • L (τ t) := by
  have h2 : (2 : ℕ∞ω) ≤ n + 1 := by rw [← one_add_one_eq_two]; gcongr
  have : IsManifold J 2 S := .of_le (n := n + 1) h2
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have := hF.finiteDimensional_model y
  have : CompleteSpace E' := FiniteDimensional.completeSpace ℝ E'
  have hF2 := (hF1.of_le h2).contMDiffOn (s := univ)
  obtain ⟨X, hX⟩ := hL.exists_mfderiv_eq hF
  have hX1 : ContMDiff J J.tangent 1 (T% X) := contMDiffOn_univ.mp <|
    hF.isImmersion.contMDiffOn_vectorField_of_mfderiv_eq one_ne_zero isOpen_univ hF2
      one_add_one_eq_two.le hL1.contMDiffOn hX
  -- The leaf is the trajectory of `X` through `y`, which reparametrizes to a geodesic.
  have hleaf := Foliation.leaf_eq_image_flowOf (F := hF.generatorFoliation hF1 hn hnk) hX1
    (fun z ↦ hL.mem_generatorFoliation_distribution hF hF1 hn hnk (mem_univ z) (hX z (mem_univ z)))
    (fun z ↦ hL.ne_zero_of_mfderiv_eq (mem_univ z) (hX z (mem_univ z))) y
  have hs : {t | (t, y) ∈ flowDomain X} = maximalIntegralCurveInterval X y :=
    Set.ext fun t ↦ mem_flowDomain
  have hσ := isMIntegralCurveOn_flowOf hX1 y
  have h0 := mem_flowDomain_zero (hX1 y)
  obtain ⟨φ, u, hu, hu', h0u, hφ0, himage, hφ, hgeo, hvel, hnull⟩ :=
    hL.exists_isGeodesicOn_comp_of_isMIntegralCurveOn hF hcov (hn.trans hnk) isOpen_univ hF2
      hL1.contMDiffOn hX hσ (hs ▸ isOpen_maximalIntegralCurveInterval)
      (hs ▸ ordConnected_maximalIntegralCurveInterval) (mapsTo_univ _ _) h0
  rw [flowOf_zero] at hvel
  refine ⟨(fun t ↦ flowOf X t y) ∘ φ, u, hu, hu', h0u, ?_, ?_, ?_, hgeo, hvel, hnull⟩
  · rw [comp_apply, hφ0, flowOf_zero]
  · exact ContinuousOn.comp (fun t ht ↦ (hσ t ht).continuousWithinAt) hφ
      (himage ▸ mapsTo_image φ u)
  · rw [hleaf, image_comp, himage]

end IsNormalOn

/-! ### Hypersurfaces with boundary and corners -/

section Interior

variable [FiniteDimensional ℝ E']

/-- **The generator foliation of the interior.** Let `F : S → M` be a null hypersurface with
boundary or corners, of class `C^(n+1)`, with a null normal `L` that is `C¹` on the interior of `S`.
The leaf through `y` of the generator foliation of the interior is the trace of a curve `τ` in the
interior with `τ 0 = y`, defined on an open interval around `0`, whose image in `M` is a geodesic of
the Levi-Civita connection with initial velocity `L y`, and whose velocity is everywhere null, being
a positive multiple of `L`. -/
theorem IsNormalOn.exists_leaf_generatorFoliation_interior_eq_image [IsManifold J (n + 1) S]
    [T2Space S] {L : (y : S) → TangentSpace I (F y)}
    (hL : g.IsNormalOn J F L (J.interior S)) (hF : g.IsNullHypersurface J F)
    (hcov : g.IsLeviCivitaConnection cov) (hF1 : ContMDiff J I (n + 1) F) (hn : 1 ≤ n)
    (hnk : n ≤ k)
    (hL1 : ContMDiffOn J I.tangent 1
      (fun y ↦ TotalSpace.mk' E (E := TangentSpace I) (F y) (L y)) (J.interior S))
    (y : J.interior S) :
    letI : IsManifold J 1 S := .of_le (n := n + 1) le_add_self
    ∃ (τ : ℝ → J.interior S) (u : Set ℝ), IsOpen u ∧ u.OrdConnected ∧ 0 ∈ u ∧ τ 0 = y ∧
      ContinuousOn τ u ∧
      (hF.comp_subtypeVal_interior.generatorFoliation
        (hF1.comp J.contMDiff_subtypeVal_interior) hn hnk).leaf y = τ '' u ∧
      cov.IsGeodesicOn (fun t ↦ F (τ t)) u ∧
      curveVelocityLift I (fun t ↦ F (τ t)) 0 = TotalSpace.mk' E (F y) (L y) ∧
      ∀ t ∈ u, (g (F (τ t))).toBilinForm.IsNull (curveVelocity I (fun t ↦ F (τ t)) t) ∧
        ∃ c : ℝ, 0 < c ∧ curveVelocity I (fun t ↦ F (τ t)) t = c • L (τ t) :=
  letI : IsManifold J 1 S := .of_le (n := n + 1) le_add_self
  (hL.comp_subtypeVal_interior.mono fun z _ ↦ z.property).exists_leaf_generatorFoliation_eq_image
    hF.comp_subtypeVal_interior hcov (hF1.comp J.contMDiff_subtypeVal_interior) hn hnk
    (hL1.comp_contMDiff J.contMDiff_subtypeVal_interior fun z ↦ z.property) y

end Interior

end TauCeti.Manifold.ContMDiffNondegenerateMetric
