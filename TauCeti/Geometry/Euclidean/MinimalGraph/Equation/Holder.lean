/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Holder.OpenSet.Laplacian
public import TauCeti.Analysis.Holder.OpenSet.Zero
public import TauCeti.Geometry.Euclidean.MinimalGraph.Equation.Operator
public import TauCeti.Analysis.Holder.Product

/-!
# The minimal graph operator between Hölder spaces

Let `Ω` be a convex open set of a finite-dimensional real inner product space `E` and
`α ≤ 1`. The minimal graph operator in nondivergence form,

`M(u) = (1 + ‖∇u‖²) Δu - D²u(∇u, ∇u)`,

is a cubic polynomial in the first and second derivatives of `u`. On `C^{2,α}(Ω)` the fields
`Du`, `∇u`, `D²u` and `Δu` depend continuously and linearly on `u`, with values in `C^{0,α}(Ω)`
(for `Du` this uses the convexity of `Ω`), and pointwise products are continuous bilinear maps of
`C^{0,α}(Ω)` (`ContinuousLinearMap.compCkHolderOn₂`). Hence `M` is a smooth map
`C^{2,α}(Ω) → C^{0,α}(Ω)`. Its cubic part vanishes to second order at `0`, so its derivative at `0`
is the Laplacian. This is the smoothness and the linearization used by the implicit-function
argument for the small-data Dirichlet problem.

## Main declarations

* `TauCeti.MinimalGraph.holderNondivergenceOperator`: the operator
  `C^{2,α}(Ω) → C^{0,α}(Ω)`.
* `TauCeti.MinimalGraph.holderNondivergenceOperator_apply`: it agrees pointwise with
  `TauCeti.MinimalGraph.nondivergenceOperator` of the extension by zero.
* `TauCeti.MinimalGraph.holderNondivergenceOperator_eq_zero_iff`: it vanishes exactly at the
  solutions of the minimal graph equation.
* `TauCeti.MinimalGraph.contDiff_holderNondivergenceOperator`: it is smooth.
* `TauCeti.MinimalGraph.hasFDerivAt_holderNondivergenceOperator_zero`: its derivative at `0` is
  the Laplacian `TauCeti.MinimalGraph.holderLaplacianL`.
-/

public noncomputable section

open InnerProductSpace TopologicalSpace
open scoped NNReal Gradient Laplacian ContDiff

namespace TauCeti.MinimalGraph

variable {α : ℝ≥0} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {Ω : Opens E}

variable (E) in
/-- A second derivative `h : E [×2]→L[ℝ] ℝ` as the bilinear map `v ↦ w ↦ h ![v, w]`. -/
def secondDerivBilinearL : (E [×2]→L[ℝ] ℝ) →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ :=
  ContinuousLinearMap.compL ℝ E (E [×1]→L[ℝ] ℝ) (E →L[ℝ] ℝ)
      (continuousMultilinearCurryFin1 ℝ E ℝ).toContinuousLinearEquiv.toContinuousLinearMap ∘L
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 ↦ E)
      ℝ).toContinuousLinearEquiv.toContinuousLinearMap

/-- The identification of bounded Hölder functions on `Ω` with `C^{0,α}(Ω)`, as a continuous
linear map. -/
private def toC0L (G : Type*) [NormedAddCommGroup G] [NormedSpace ℝ G] :
    HolderSpace α Ω G →L[ℝ] CkHolderSpaceOn 0 α Ω G :=
  (CkHolderSpaceOn.zeroEquivHolderSpace (α := α) (Ω := Ω)
    (F := G)).symm.toLinearIsometry.toContinuousLinearMap

variable (hconv : Convex ℝ (Ω : Set E)) (hα : α ≤ 1)

/-- The first derivative field `Du` of `u ∈ C^{2,α}(Ω)`, in `C^{0,α}(Ω, E →L[ℝ] ℝ)`. -/
def holderFDerivL : CkHolderSpaceOn 2 α Ω ℝ →L[ℝ] CkHolderSpaceOn 0 α Ω (E →L[ℝ] ℝ) :=
  toC0L _ ∘L HolderSpace.compLeftL
      (continuousMultilinearCurryFin1 ℝ E ℝ).toContinuousLinearEquiv.toContinuousLinearMap ∘L
    CkHolderSpaceOn.iteratedFDerivHolderL ∘L CkHolderSpaceOn.inclusionSuccL (k := 1) hconv hα

/-- The gradient field `∇u` of `u ∈ C^{2,α}(Ω)`, in `C^{0,α}(Ω, E)`. -/
def holderGradientL : CkHolderSpaceOn 2 α Ω ℝ →L[ℝ] CkHolderSpaceOn 0 α Ω E :=
  toC0L _ ∘L HolderSpace.compLeftL
      ((toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
      (continuousMultilinearCurryFin1 ℝ E ℝ).toContinuousLinearEquiv.toContinuousLinearMap) ∘L
    CkHolderSpaceOn.iteratedFDerivHolderL ∘L CkHolderSpaceOn.inclusionSuccL (k := 1) hconv hα

/-- The second derivative field `D²u` of `u ∈ C^{2,α}(Ω)`, in `C^{0,α}(Ω)`. -/
def holderHessianL : CkHolderSpaceOn 2 α Ω ℝ →L[ℝ] CkHolderSpaceOn 0 α Ω (E [×2]→L[ℝ] ℝ) :=
  toC0L _ ∘L CkHolderSpaceOn.iteratedFDerivHolderL

/-- The Laplacian `Δu` of `u ∈ C^{2,α}(Ω)`, in `C^{0,α}(Ω)`. -/
def holderLaplacianL : CkHolderSpaceOn 2 α Ω ℝ →L[ℝ] CkHolderSpaceOn 0 α Ω ℝ :=
  toC0L _ ∘L CkHolderSpaceOn.laplacianL α Ω ℝ

omit [FiniteDimensional ℝ E] in
private theorem toC0L_apply {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : HolderSpace α Ω G) (x : Ω) : toC0L G f x = f x :=
  CkHolderSpaceOn.zeroEquivHolderSpace_symm_apply f x

/-- Read as a bounded Hölder function on `Ω`, the Laplacian `holderLaplacianL u` is
`CkHolderSpaceOn.laplacianL α Ω ℝ u`. -/
@[simp]
theorem zeroEquivHolderSpace_holderLaplacianL (u : CkHolderSpaceOn 2 α Ω ℝ) :
    CkHolderSpaceOn.zeroEquivHolderSpace (holderLaplacianL u) =
      CkHolderSpaceOn.laplacianL α Ω ℝ u :=
  (CkHolderSpaceOn.zeroEquivHolderSpace (α := α) (Ω := Ω) (F := ℝ)).apply_symm_apply _

/-- The Laplacian of `u ∈ C^{2,α}(Ω)` is the Laplacian of its extension by zero. -/
theorem holderLaplacianL_apply (u : CkHolderSpaceOn 2 α Ω ℝ) (x : Ω) :
    holderLaplacianL u x = Δ u.extend x := by
  rw [holderLaplacianL, ContinuousLinearMap.comp_apply, toC0L_apply,
    CkHolderSpaceOn.laplacianL_apply_eq_laplacian_extend]

omit [FiniteDimensional ℝ E] in
/-- The first derivative field of `u ∈ C^{2,α}(Ω)` is the derivative of its extension by
zero. -/
theorem holderFDerivL_apply (u : CkHolderSpaceOn 2 α Ω ℝ) (x : Ω) :
    holderFDerivL hconv hα u x = fderiv ℝ u.extend x := by
  have hg : ∀ y : Ω, u.extend y = CkHolderSpaceOn.inclusionSuccL (k := 1) hconv hα u y :=
    fun y ↦ by rw [CkHolderSpaceOn.inclusionSuccL_apply, CkHolderSpaceOn.extend_apply]
  have h := (CkHolderSpaceOn.inclusionSuccL (k := 1) hconv hα u).iteratedFDeriv_eq hg
    (Fin.last 1) x
  ext v
  simp only [holderFDerivL, ContinuousLinearMap.comp_apply, toC0L_apply,
    HolderSpace.compLeftL_apply, CkHolderSpaceOn.iteratedFDerivHolderL_apply,
    CkHolderSpaceOn.coe_iteratedFDerivHolder]
  rw [← h]
  simp [continuousMultilinearCurryFin1_apply, iteratedFDeriv_one_apply]

/-- The gradient field of `u ∈ C^{2,α}(Ω)` is the gradient of its extension by zero. -/
theorem holderGradientL_apply (u : CkHolderSpaceOn 2 α Ω ℝ) (x : Ω) :
    holderGradientL hconv hα u x = ∇ u.extend x := by
  have h := holderFDerivL_apply hconv hα u x
  simp only [holderFDerivL, holderGradientL, ContinuousLinearMap.comp_apply, toC0L_apply,
    HolderSpace.compLeftL_apply] at h ⊢
  rw [h, gradient]
  rfl

omit [FiniteDimensional ℝ E] in
/-- `secondDerivBilinearL E h v w` is `h ![v, w]`. -/
theorem secondDerivBilinearL_apply (h : E [×2]→L[ℝ] ℝ) (v w : E) :
    secondDerivBilinearL E h v w = h ![v, w] := by
  simp only [secondDerivBilinearL, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, continuousMultilinearCurryLeftEquiv_apply,
    continuousMultilinearCurryFin1_apply]
  congr 1
  ext i
  fin_cases i <;> rfl

omit [FiniteDimensional ℝ E] in
/-- The second derivative field of `u ∈ C^{2,α}(Ω)`, as a bilinear map, is the second derivative
of its extension by zero. -/
theorem secondDerivBilinearL_iteratedFDerivHolder (u : CkHolderSpaceOn 2 α Ω ℝ) (x : Ω)
    (v w : E) : secondDerivBilinearL E (u.iteratedFDerivHolder x) v w =
      fderiv ℝ (fderiv ℝ u.extend) x v w := by
  have h := u.iteratedFDeriv_extend (Fin.last 2) x
  rw [secondDerivBilinearL_apply]
  change ((u.iteratedFDerivHolder : Ω → E [×2]→L[ℝ] ℝ) x) ![v, w] = _
  rw [CkHolderSpaceOn.coe_iteratedFDerivHolder, ← h]
  exact iteratedFDeriv_two_apply u.extend x ![v, w]

/-- The minimal graph operator `M(u) = (1 + ‖∇u‖²) Δu - D²u(∇u, ∇u)` as a map from
`C^{2,α}(Ω)` to `C^{0,α}(Ω)`, for a convex open set `Ω` and `α ≤ 1`. -/
def holderNondivergenceOperator (u : CkHolderSpaceOn 2 α Ω ℝ) : CkHolderSpaceOn 0 α Ω ℝ :=
  holderLaplacianL u +
    (ContinuousLinearMap.mul ℝ ℝ).compCkHolderOn₂ hconv hα
      ((ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)).compCkHolderOn₂ hconv hα
        (holderFDerivL hconv hα u) (holderGradientL hconv hα u)) (holderLaplacianL u) -
    (ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)).compCkHolderOn₂ hconv hα
      ((secondDerivBilinearL E).compCkHolderOn₂ hconv hα (holderHessianL u)
        (holderGradientL hconv hα u)) (holderGradientL hconv hα u)

/-- The Hölder-space minimal graph operator agrees pointwise with the minimal graph operator of
the extension by zero. -/
theorem holderNondivergenceOperator_apply (u : CkHolderSpaceOn 2 α Ω ℝ) (x : Ω) :
    holderNondivergenceOperator hconv hα u x = nondivergenceOperator u.extend x := by
  rw [nondivergenceOperator_eq]
  simp only [holderNondivergenceOperator, CkHolderSpaceOn.coe_sub, CkHolderSpaceOn.coe_add,
    Pi.sub_apply, Pi.add_apply, ContinuousLinearMap.compCkHolderOn₂_apply,
    ContinuousLinearMap.mul_apply', ContinuousLinearMap.id_apply, holderFDerivL_apply,
    holderGradientL_apply, holderLaplacianL, holderHessianL, ContinuousLinearMap.comp_apply,
    toC0L_apply, CkHolderSpaceOn.laplacianL_apply_eq_laplacian_extend,
    CkHolderSpaceOn.iteratedFDerivHolderL_apply, secondDerivBilinearL_iteratedFDerivHolder]
  have hg : fderiv ℝ u.extend x (∇ u.extend x) = ‖∇ u.extend x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, gradient, toDual_symm_apply]
  rw [hg]
  ring

/-- The Hölder-space minimal graph operator vanishes at `u` exactly when the extension by zero of
`u` solves the minimal graph equation on `Ω`. -/
theorem holderNondivergenceOperator_eq_zero_iff {u : CkHolderSpaceOn 2 α Ω ℝ} :
    holderNondivergenceOperator hconv hα u = 0 ↔
      ∀ x : Ω, nondivergenceOperator u.extend x = 0 := by
  refine ⟨fun h x ↦ ?_, fun h ↦ CkHolderSpaceOn.ext fun x ↦ ?_⟩
  · rw [← holderNondivergenceOperator_apply hconv hα, h, CkHolderSpaceOn.coe_zero, Pi.zero_apply]
  · rw [holderNondivergenceOperator_apply, h, CkHolderSpaceOn.coe_zero, Pi.zero_apply]

/-- The Hölder-space minimal graph operator vanishes at `0`. -/
@[simp]
theorem holderNondivergenceOperator_zero :
    holderNondivergenceOperator (α := α) hconv hα (0 : CkHolderSpaceOn 2 α Ω ℝ) = 0 :=
  (holderNondivergenceOperator_eq_zero_iff hconv hα).2 fun x ↦ by
    rw [CkHolderSpaceOn.extend_zero]
    exact nondivergenceOperator_const 0 (x : E)

/-- The Hölder-space minimal graph operator is smooth. -/
theorem contDiff_holderNondivergenceOperator {n : WithTop ℕ∞} :
    ContDiff ℝ n (holderNondivergenceOperator (α := α) hconv hα) := by
  have hD := (holderFDerivL (α := α) hconv hα).contDiff (n := n)
  have hG := (holderGradientL (α := α) hconv hα).contDiff (n := n)
  have hL := (holderLaplacianL (α := α) (Ω := Ω)).contDiff (n := n)
  have hH := (holderHessianL (α := α) (Ω := Ω)).contDiff (n := n)
  have hsq := (((ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)).compCkHolderOn₂ hconv hα).contDiff.comp
    hD).clm_apply hG
  have hcub := (((ContinuousLinearMap.mul ℝ ℝ).compCkHolderOn₂ hconv hα).contDiff.comp
    hsq).clm_apply hL
  have hQ := (((secondDerivBilinearL E).compCkHolderOn₂ hconv hα).contDiff.comp hH).clm_apply hG
  have hT := (((ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)).compCkHolderOn₂ hconv hα).contDiff.comp
    hQ).clm_apply hG
  exact (hL.add hcub).sub hT

/-- The derivative at `0` of the Hölder-space minimal graph operator is the Laplacian. -/
theorem hasFDerivAt_holderNondivergenceOperator_zero :
    HasFDerivAt (holderNondivergenceOperator (α := α) hconv hα) holderLaplacianL 0 := by
  have hD := (holderFDerivL (α := α) hconv hα).hasFDerivAt (x := 0)
  have hG := (holderGradientL (α := α) hconv hα).hasFDerivAt (x := 0)
  have hL := (holderLaplacianL (α := α) (Ω := Ω)).hasFDerivAt (x := 0)
  have hH := (holderHessianL (α := α) (Ω := Ω)).hasFDerivAt (x := 0)
  have hsq := (((ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)).compCkHolderOn₂ hconv
    hα).hasFDerivAt.comp _ hD).clm_apply hG
  have hcub := (((ContinuousLinearMap.mul ℝ ℝ).compCkHolderOn₂ hconv hα).hasFDerivAt.comp _
    hsq).clm_apply hL
  have hQ := (((secondDerivBilinearL E).compCkHolderOn₂ hconv hα).hasFDerivAt.comp _
    hH).clm_apply hG
  have hT := (((ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)).compCkHolderOn₂ hconv hα).hasFDerivAt.comp _
    hQ).clm_apply hG
  convert (hL.add hcub).sub hT using 1 <;> ext1 v <;>
    simp [Function.comp_apply, holderNondivergenceOperator]

end TauCeti.MinimalGraph
