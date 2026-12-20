/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.Cerf.BirthDeath.Point
public import TauCeti.Geometry.Manifold.Morse.Cerf.Generic
public import TauCeti.Geometry.Manifold.Morse.CriticalPoints
-- Private: used only inside proofs.
import TauCeti.Geometry.Manifold.ContMDiff.Atlas
import TauCeti.Geometry.Manifold.MFDeriv.Chart.CoordChange
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred

/-!
# Birth–death points of functions on a manifold

A critical point `x` of a function `f : M → ℝ` on a manifold is a **birth–death point**
(`TauCeti.IsManifoldBirthDeathPoint I f x`) when, read in the preferred extended chart at `x`, it
is a birth–death point in the sense of `TauCeti.IsBirthDeathPoint`: `f` is `C³` there, its Hessian
has a kernel of dimension one, and the third derivative does not vanish on the nonzero vectors of
that kernel. A one-parameter family `f t` **passes transversally** through `x` at `t`
(`TauCeti.IsManifoldTransverseBirthDeath I f t x`) when, in the same chart, the parameter
derivative of the differential does not vanish on a nonzero vector of the kernel of the Hessian.
On a boundaryless manifold being a birth–death point may be read in any chart of the `C³` maximal
atlas (`TauCeti.isManifoldBirthDeathPoint_iff_of_mem_maximalAtlas`), so it is intrinsic. On a
boundaryless finite-dimensional manifold, transverse passage may also be read in any such chart at
a birth–death point of `f t`, provided the family is jointly `C³` at `(t, x)`
(`TauCeti.IsManifoldBirthDeathPoint.isManifoldTransverseBirthDeath_iff_of_mem_maximalAtlas`).

These are the degenerate critical points that survive in a generic one-parameter family: for a
jointly `C³` family and a critical point `x` of `f t`, the family has only birth–death degeneracies
at `(t, x)` (`TauCeti.HasManifoldBirthDeathCriticalPointsOn`) exactly when `x` is a nondegenerate
critical point of `f t` or a birth–death point of `f t` through which the family passes
transversally (`TauCeti.hasManifoldBirthDeathCriticalPointsOn_singleton_iff_of_mem_criticalPoints`).
With Cerf's genericity theorem `TauCeti.mem_residual_setOf_hasManifoldBirthDeathCriticalPointsOn`,
this says that for a residual set of `C^n` families, `n ≥ 4`, on a σ-compact boundaryless manifold,
every critical point of every `f t` is nondegenerate or a transversally crossed birth–death point
(`TauCeti.mem_residual_setOf_forall_isManifoldNondegenerateCriticalPoint_or`). These are the
events at which a pair of critical points of adjacent Morse indices is born or dies
(`TauCeti.HasManifoldBirthDeathCriticalPointsOn.exists_mem_nhds_criticalPoints_inter_eq_pair`).

## Main definitions

* `TauCeti.IsManifoldBirthDeathPoint I f x`: `x` is a birth–death point of `f`.
* `TauCeti.IsManifoldTransverseBirthDeath I f t x`: the family `f` passes transversally through
  `x` at `t`.

## Main results

* `TauCeti.isManifoldBirthDeathPoint_iff_of_mem_maximalAtlas` and
  `TauCeti.IsManifoldBirthDeathPoint.isManifoldTransverseBirthDeath_iff_of_mem_maximalAtlas`: both
  conditions may be read in any chart, the second at a birth–death point of a jointly `C³` family.
* `TauCeti.hasManifoldBirthDeathCriticalPointsOn_singleton_iff_of_mem_criticalPoints`: a family
  has only birth–death degeneracies at a critical point exactly when it is nondegenerate or a
  transversally crossed birth–death point.
* `TauCeti.mem_residual_setOf_forall_isManifoldNondegenerateCriticalPoint_or`: for a generic
  family every critical point is nondegenerate or a transversally crossed birth–death point.

## References

* J. Cerf, *La stratification naturelle des espaces de fonctions différentiables réelles et le
  théorème de la pseudo-isotopie*, Publ. Math. IHÉS **39** (1970), 5–173, Chapter III.
* F. Laudenbach, *A proof of Reidemeister–Singer's theorem by Cerf's methods*, Ann. Fac. Sci.
  Toulouse Math. (6) **23** (2014), 197–221, §§1–2.
-/

public section

open Function Set Filter
open scoped Manifold Topology ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}

/-! ### Birth–death points -/

section Point

variable {f g : M → ℝ} {x : M}

variable (I) in
/-- A **birth–death point** of a function `f : M → ℝ` on a manifold: a birth–death point
(`TauCeti.IsBirthDeathPoint`) of the coordinate expression of `f` in the preferred extended chart
at `x`. As with `TauCeti.IsManifoldNondegenerateCriticalPoint`, the definition carries no boundary
hypothesis; on a boundaryless manifold it does not depend on the chart
(`TauCeti.isManifoldBirthDeathPoint_iff_of_mem_maximalAtlas`). -/
def IsManifoldBirthDeathPoint (f : M → ℝ) (x : M) : Prop :=
  IsBirthDeathPoint (f ∘ (extChartAt I x).symm) (extChartAt I x x)

/-- The coordinate characterization of a birth–death point. -/
theorem isManifoldBirthDeathPoint_iff :
    IsManifoldBirthDeathPoint I f x ↔
      IsBirthDeathPoint (f ∘ (extChartAt I x).symm) (extChartAt I x x) :=
  Iff.rfl

/-- On a normed space, read with the identity chart, a birth–death point in the manifold sense is a
birth–death point in the sense of `TauCeti.IsBirthDeathPoint`. -/
@[simp]
theorem isManifoldBirthDeathPoint_modelSpace_iff {f : E → ℝ} {x : E} :
    IsManifoldBirthDeathPoint 𝓘(ℝ, E) f x ↔ IsBirthDeathPoint f x := by
  simp only [isManifoldBirthDeathPoint_iff, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, Function.comp_id, id_eq]

namespace IsManifoldBirthDeathPoint

/-- A function is `C³` at each of its birth–death points. -/
theorem contMDiffAt (h : IsManifoldBirthDeathPoint I f x) : ContMDiffAt I 𝓘(ℝ) 3 f x :=
  contMDiffAt_iff_source.2 <| contMDiffWithinAt_iff_contDiffWithinAt.2
    (isManifoldBirthDeathPoint_iff.mp h).contDiffAt.contDiffWithinAt

/-- On a boundaryless manifold, a birth–death point is a critical point. -/
theorem mem_criticalPoints [I.Boundaryless] (h : IsManifoldBirthDeathPoint I f x) :
    x ∈ criticalPoints I f :=
  mem_criticalPoints_iff_fderiv_comp_extChartAt_symm_eq_zero.2
    (isManifoldBirthDeathPoint_iff.mp h).fderiv_eq_zero

/-- A birth–death point is a degenerate critical point. -/
theorem not_isManifoldNondegenerateCriticalPoint (h : IsManifoldBirthDeathPoint I f x) :
    ¬ IsManifoldNondegenerateCriticalPoint I f x := fun hnd ↦
  (isManifoldBirthDeathPoint_iff.mp h).not_isNondegenerateCriticalPoint
    ((isManifoldNondegenerateCriticalPoint_iff I).mp hnd)

/-- **Locality.** Being a birth–death point depends only on the germ of the function. -/
theorem congr_of_eventuallyEq (h : IsManifoldBirthDeathPoint I f x) (hfg : f =ᶠ[𝓝 x] g) :
    IsManifoldBirthDeathPoint I g x := by
  rw [isManifoldBirthDeathPoint_iff] at h ⊢
  have ht := (continuousAt_extChartAt_symm (I := I) x).tendsto
  rw [extChartAt_to_inv] at ht
  exact h.congr_of_eventuallyEq (hfg.comp_tendsto ht)

end IsManifoldBirthDeathPoint

/-- Whether `x` is a birth–death point depends only on the germ of the function at `x`. -/
theorem _root_.Filter.EventuallyEq.isManifoldBirthDeathPoint_iff (hfg : f =ᶠ[𝓝 x] g) :
    IsManifoldBirthDeathPoint I f x ↔ IsManifoldBirthDeathPoint I g x :=
  ⟨fun h ↦ h.congr_of_eventuallyEq hfg, fun h ↦ h.congr_of_eventuallyEq hfg.symm⟩

/-- **A birth–death point may be read in any chart.** On a boundaryless manifold, let `e` be a
chart of the `C³` maximal atlas whose source contains `x`. Then `x` is a birth–death point of `f`
exactly when its image is a birth–death point of the coordinate expression `f ∘ e⁻¹` of `f` in the
extended chart `e`. -/
theorem isManifoldBirthDeathPoint_iff_of_mem_maximalAtlas [I.Boundaryless]
    {e : OpenPartialHomeomorph M H} (he : e ∈ IsManifold.maximalAtlas I 3 M) (hx : x ∈ e.source) :
    IsManifoldBirthDeathPoint I f x ↔
      IsBirthDeathPoint (f ∘ (e.extend I).symm) (e.extend I x) := by
  have hsmooth := contMDiffAt_iff_contDiffAt_comp_extend_symm (f := f) he hx
  by_cases hf : ContMDiffAt I 𝓘(ℝ) 3 f x
  · -- The transition `φ` from the preferred chart at `x` to `e` carries one coordinate expression
    -- to the other near the image of `x`.
    set φ : E → E := e.extend I ∘ (extChartAt I x).symm
    have hφx : φ (extChartAt I x x) = e.extend I x := by simp [φ]
    have hφ : ContDiffAt ℝ 3 φ (extChartAt I x x) := contDiffAt_extend_comp_extChartAt_symm he hx
    have hinv : (fderiv ℝ φ (extChartAt I x x)).IsInvertible :=
      isInvertible_fderiv_extend_comp_extChartAt_symm
        (IsManifold.maximalAtlas_subset_of_le (by norm_num) he) hx
    have hfg : f ∘ (extChartAt I x).symm =ᶠ[𝓝 (extChartAt I x x)] (f ∘ (e.extend I).symm) ∘ φ := by
      rw [comp_assoc]
      exact (extend_symm_comp_extend_comp_extChartAt_symm_eventuallyEq hx).fun_comp f |>.symm
    have hreg : ContDiffAt ℝ 3 (f ∘ (e.extend I).symm) (φ (extChartAt I x x)) :=
      hφx ▸ hsmooth.mp hf
    rw [isManifoldBirthDeathPoint_iff, hfg.isBirthDeathPoint_iff,
      isBirthDeathPoint_comp_iff hreg hφ hinv, hφx]
  · exact iff_of_false (fun h ↦ hf h.contMDiffAt) fun h ↦ hf (hsmooth.mpr h.contDiffAt)

end Point

/-! ### Transverse passage of a family -/

section Family

variable {f : ℝ → M → ℝ} {t : ℝ} {x : M}

variable (I) in
/-- A one-parameter family `f t : M → ℝ` **passes transversally** through `x` at `t` when its
expression in the preferred extended chart at `x` does (`TauCeti.IsTransverseBirthDeath`): the
parameter derivative of the differential does not vanish on some nonzero vector of the kernel of
the Hessian. On a boundaryless finite-dimensional manifold, at a birth–death point of `f t` of a
family jointly `C³` at `(t, x)`, this does not depend on the chart
(`TauCeti.IsManifoldBirthDeathPoint.isManifoldTransverseBirthDeath_iff_of_mem_maximalAtlas`). -/
def IsManifoldTransverseBirthDeath (f : ℝ → M → ℝ) (t : ℝ) (x : M) : Prop :=
  IsTransverseBirthDeath (fun s y ↦ f s ((extChartAt I x).symm y)) t (extChartAt I x x)

/-- The coordinate characterization of transverse passage. -/
theorem isManifoldTransverseBirthDeath_iff :
    IsManifoldTransverseBirthDeath I f t x ↔
      IsTransverseBirthDeath (fun s y ↦ f s ((extChartAt I x).symm y)) t (extChartAt I x x) :=
  Iff.rfl

/-- On a normed space, read with the identity chart, transverse passage in the manifold sense is
transverse passage in the sense of `TauCeti.IsTransverseBirthDeath`. -/
@[simp]
theorem isManifoldTransverseBirthDeath_modelSpace_iff {f : ℝ → E → ℝ} {x : E} :
    IsManifoldTransverseBirthDeath 𝓘(ℝ, E) f t x ↔ IsTransverseBirthDeath f t x := by
  simp only [isManifoldTransverseBirthDeath_iff, extChartAt_model_space_eq_id,
    PartialEquiv.refl_symm, PartialEquiv.refl_coe, id_eq]

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I 3 M]

/-- **Birth–death degeneracies at a critical point of a family on a manifold.** On a boundaryless
finite-dimensional manifold, let the family `f` be jointly `C³` at `(t, x)`, and `x` be a critical
point of `f t`. Then `f` has only birth–death degeneracies at `(t, x)` exactly when `x` is a
nondegenerate critical point of `f t`, or a birth–death point of `f t` through which the family
passes transversally. -/
theorem hasManifoldBirthDeathCriticalPointsOn_singleton_iff_of_mem_criticalPoints
    (hf : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) 3 (uncurry f) (t, x))
    (hc : x ∈ criticalPoints I (f t)) :
    HasManifoldBirthDeathCriticalPointsOn I f {(t, x)} ↔
      IsManifoldNondegenerateCriticalPoint I (f t) x ∨
        IsManifoldBirthDeathPoint I (f t) x ∧ IsManifoldTransverseBirthDeath I f t x := by
  have hc' : fderiv ℝ (fun y ↦ f t ((extChartAt I x).symm y)) (extChartAt I x x) = 0 := by
    simpa only [Function.comp_def] using
      mem_criticalPoints_iff_fderiv_comp_extChartAt_symm_eq_zero.1 hc
  rw [hasManifoldBirthDeathCriticalPointsOn_singleton_iff,
    hasBirthDeathCriticalPointsOn_singleton_iff_of_fderiv_eq_zero
      (hf.contDiffAt_comp_prodMap_extend_symm (IsManifold.chart_mem_maximalAtlas x)
        (mem_chart_source H x)) hc',
    isManifoldNondegenerateCriticalPoint_iff, isManifoldBirthDeathPoint_iff,
    isManifoldTransverseBirthDeath_iff, Function.comp_def]

/-- **At a birth–death point, having only birth–death degeneracies is transversality.** If `x` is
a birth–death point of `f t` and the family is jointly `C³` at `(t, x)`, then `f` has only
birth–death degeneracies at `(t, x)` exactly when it passes transversally through `x` at `t`. -/
theorem IsManifoldBirthDeathPoint.hasManifoldBirthDeathCriticalPointsOn_singleton_iff
    (h : IsManifoldBirthDeathPoint I (f t) x)
    (hf : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) 3 (uncurry f) (t, x)) :
    HasManifoldBirthDeathCriticalPointsOn I f {(t, x)} ↔
      IsManifoldTransverseBirthDeath I f t x := by
  rw [hasManifoldBirthDeathCriticalPointsOn_singleton_iff_of_mem_criticalPoints hf
    h.mem_criticalPoints]
  exact ⟨fun H ↦ (H.resolve_left h.not_isManifoldNondegenerateCriticalPoint).2,
    fun H ↦ Or.inr ⟨h, H⟩⟩

/-- **Transverse passage may be read in any chart.** On a boundaryless finite-dimensional
manifold, let `x` be a birth–death point of `f t`, with `f` jointly `C³` at `(t, x)`, and let `e`
be a chart of the `C³` maximal atlas whose source contains `x`. Then the family passes
transversally through `x` at `t` exactly when its coordinate expression in the extended chart `e`
passes transversally through the image of `x`. -/
theorem IsManifoldBirthDeathPoint.isManifoldTransverseBirthDeath_iff_of_mem_maximalAtlas
    (h : IsManifoldBirthDeathPoint I (f t) x)
    (hf : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) 3 (uncurry f) (t, x)) {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas I 3 M) (hx : x ∈ e.source) :
    IsManifoldTransverseBirthDeath I f t x ↔
      IsTransverseBirthDeath (fun s y ↦ f s ((e.extend I).symm y)) t (e.extend I x) := by
  have hbd : IsBirthDeathPoint (fun y ↦ f t ((e.extend I).symm y)) (e.extend I x) :=
    (isManifoldBirthDeathPoint_iff_of_mem_maximalAtlas he hx).1 h
  rw [← h.hasManifoldBirthDeathCriticalPointsOn_singleton_iff hf,
    hasManifoldBirthDeathCriticalPointsOn_singleton_iff_of_mem_maximalAtlas he hx hf,
    hbd.hasBirthDeathCriticalPointsOn_singleton_iff
      (hf.contDiffAt_comp_prodMap_extend_symm he hx)]

/-- **The degeneracies of a family with only birth–death degeneracies.** If `f` has only
birth–death degeneracies on `s` and is jointly `C³` at the points of `s`, then at each `(t, x) ∈ s`
with `x` a critical point of `f t`, the critical point is nondegenerate or a birth–death point of
`f t` through which the family passes transversally. -/
theorem HasManifoldBirthDeathCriticalPointsOn.isManifoldNondegenerateCriticalPoint_or
    {s : Set (ℝ × M)} (h : HasManifoldBirthDeathCriticalPointsOn I f s)
    (hf : ∀ z ∈ s, ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) 3 (uncurry f) z) {z : ℝ × M} (hz : z ∈ s)
    (hc : z.2 ∈ criticalPoints I (f z.1)) :
    IsManifoldNondegenerateCriticalPoint I (f z.1) z.2 ∨
      IsManifoldBirthDeathPoint I (f z.1) z.2 ∧ IsManifoldTransverseBirthDeath I f z.1 z.2 :=
  (hasManifoldBirthDeathCriticalPointsOn_singleton_iff_of_mem_criticalPoints (hf z hz) hc).1
    (h.mono (singleton_subset_iff.2 hz))

end Family

/-! ### Generic families -/

section Residual

open scoped TauCeti.ManifoldWeakWhitney

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M] {n : ℕ∞}

/-- **Cerf's theorem in pointwise form.** For `n ≥ 4` and a boundaryless finite-dimensional
Hausdorff manifold `M` that is σ-compact, the `C^n` families of functions on `M`, read as
`f t x = F (t, x)`, at every critical point of every member of which the critical point is
nondegenerate or a birth–death point crossed transversally by the family, form a residual set in
the weak Whitney topology. -/
theorem mem_residual_setOf_forall_isManifoldNondegenerateCriticalPoint_or [SigmaCompactSpace M]
    (hn : 4 ≤ n) :
    {F : C^n⟮𝓘(ℝ).prod I, ℝ × M; 𝓘(ℝ), ℝ⟯ | ∀ t, ∀ x ∈ criticalPoints I (fun y ↦ F (t, y)),
      IsManifoldNondegenerateCriticalPoint I (fun y ↦ F (t, y)) x ∨
        IsManifoldBirthDeathPoint I (fun y ↦ F (t, y)) x ∧
          IsManifoldTransverseBirthDeath I (fun s y ↦ F (s, y)) t x} ∈ residual _ := by
  have : IsManifold I 3 M := IsManifold.of_le (WithTop.coe_le_coe.2 le_top)
  have h3 : ((3 : ℕ∞) : ℕ∞ω) ≤ n := WithTop.coe_le_coe.2 (le_trans (by norm_num) hn)
  refine mem_of_superset (mem_residual_setOf_hasManifoldBirthDeathCriticalPointsOn hn)
    fun F hF t x hx ↦ ?_
  exact hF.isManifoldNondegenerateCriticalPoint_or (fun z _ ↦ (F.contMDiff.of_le h3) z)
    (mem_univ (t, x)) hx

end Residual

end TauCeti
