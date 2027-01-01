/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Basic
import TauCeti.LinearAlgebra.BilinearForm.Basic

/-!
# The form induced by a nondegenerate metric along a map

Let `g` be a nondegenerate metric of any signature on `M` and let `F : S → M` be a map from a
manifold `S`. The induced form `F^* g` on `T_y S` is `(v, w) ↦ g(dF v, dF w)`. It is symmetric. For
an indefinite metric it may be degenerate even where `dF` is injective, for instance along a null
hypersurface, so it is a bilinear form at each point and not a nondegenerate metric on `S`.

## Main definitions

* `TauCeti.Manifold.ContMDiffNondegenerateMetric.inducedForm`: the form `F^* g` on the tangent
  spaces of the source.

## Main results

* `TauCeti.Manifold.ContMDiffNondegenerateMetric.isSymm_inducedForm`: it is symmetric.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.mem_ker_inducedForm_iff`: its radical consists of
  the tangent vectors whose image is orthogonal to the tangent image.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.nondegenerate_inducedForm_of_posDef`: a positive
  definite induced form is nondegenerate.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.injective_mfderiv_of_nondegenerate_inducedForm`:
  where the induced form is nondegenerate, the differential is injective.
-/

public section

noncomputable section

open scoped ContDiff Manifold

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H' S] {k : ℕ∞ω}
  (g : ContMDiffNondegenerateMetric (I := I) (M := M) k) (F : S → M) (y : S)

variable (J) in
/-- The **induced form** `(v, w) ↦ g(dF v, dF w)` of a map `F : S → M` on the tangent space of `S`
at `y`. It may be degenerate. -/
def inducedForm : LinearMap.BilinForm ℝ (TangentSpace J y) :=
  (g (F y)).toBilinForm.comp (mfderiv J I F y).toLinearMap (mfderiv J I F y).toLinearMap

@[simp]
theorem inducedForm_apply (v w : TangentSpace J y) :
    g.inducedForm J F y v w = g (F y) (mfderiv J I F y v) (mfderiv J I F y w) := (rfl)

/-- The induced form is symmetric. -/
theorem isSymm_inducedForm : (g.inducedForm J F y).IsSymm :=
  ⟨fun v w ↦ by simp [g.apply_comm (F y) (mfderiv J I F y v)]⟩

variable {F y} in
/-- A tangent vector lies in the radical of the induced form exactly when its image is orthogonal
to the tangent image. -/
theorem mem_ker_inducedForm_iff {v : TangentSpace J y} :
    v ∈ LinearMap.ker (g.inducedForm J F y) ↔
      ∀ w : TangentSpace J y, g (F y) (mfderiv J I F y v) (mfderiv J I F y w) = 0 := by
  simp [LinearMap.ext_iff]

variable {g F y} in
/-- A positive definite induced form is nondegenerate. -/
theorem nondegenerate_inducedForm_of_posDef (h : (g.inducedForm J F y).toQuadraticMap.PosDef) :
    (g.inducedForm J F y).Nondegenerate :=
  LinearMap.BilinForm.nondegenerate_of_anisotropic _ h.anisotropic

variable {g F y} in
/-- Where the induced form is nondegenerate, the differential is injective. -/
theorem injective_mfderiv_of_nondegenerate_inducedForm (h : (g.inducedForm J F y).Nondegenerate) :
    Function.Injective (mfderiv J I F y) :=
  (injective_iff_map_eq_zero _).2 fun v hv ↦ h.1 v fun w ↦ by
    rw [inducedForm_apply, hv, map_zero, zero_apply]

end TauCeti.Manifold.ContMDiffNondegenerateMetric
