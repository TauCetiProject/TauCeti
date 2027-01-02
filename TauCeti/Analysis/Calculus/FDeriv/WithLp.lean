/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import TauCeti.Analysis.InnerProductSpace.NormDet.Basic
public import TauCeti.Analysis.Normed.Lp.GraphDomain
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.FDeriv.Comp

/-!
# Derivatives along coordinate slices of an `L^p` product

For a function `g` on the `L^p` product `WithLp p (F × E)`, freezing one coordinate gives a
function of the other coordinate alone. Its derivative is the derivative of `g` in the
corresponding coordinate direction: along the line `s ↦ (s, y)` in the first factor `𝕜` it is
`fderiv 𝕜 g (t, y) (1, 0)`, and on the slice `z ↦ (t, z)` it is `w ↦ fderiv 𝕜 g (t, y) (0, w)`.
These are the chain rules used to compute integrals over a half-space `{x | a < x.fst}` one
normal line or one tangential slice at a time, as in Fubini-type proofs of the divergence
theorem. A map `w ↦ (f w, g w)` into the product is differentiated componentwise, and a separated
product `x ↦ A x.fst * B x.snd` on `WithLp p (𝕜 × 𝕜)` coordinatewise. The file also
computes the derivative of the normal graph parametrization
`y ↦ (φ y, y)`: it is the graph `x ↦ (A x, x)` of the derivative `A` of `φ`, so its
geometric Jacobian is the classical surface factor `sqrt (1 + ‖A‖²)`. In every codimension, the
derivative of the graph parametrization `x ↦ (x, φ x)` of `φ : V → W` is the linear graph
`v ↦ (v, A v)` of its derivative `A`.

## Main declarations

* `TauCeti.hasDerivAt_comp_toLp_fst`: the derivative of `g` along a line in the first factor is
  its derivative in the direction `(1, 0)`.
* `TauCeti.fderiv_comp_toLp_snd`: the derivative of `g` on a slice of the second factor is its
  derivative in the direction `(0, w)`.
* `TauCeti.fderiv_toLp_prodMk_apply`: the derivative of `w ↦ (f w, g w)` is `v ↦ (df v, dg v)`.
* `TauCeti.norm_fderiv_le_norm_fderiv_toLp_prodMk_left`,
  `TauCeti.norm_fderiv_le_norm_fderiv_toLp_prodMk_right`,
  `TauCeti.norm_fderiv_toLp_prodMk_apply_sq`: the derivative of `w ↦ (f w, g w)` dominates
  those of `f` and `g`, and in the Euclidean product its value on `v` has squared length
  `‖df v‖² + ‖dg v‖²`.
* `TauCeti.fderiv_toLp_const_prodMk_apply`: with a constant first coordinate the derivative is
  `v ↦ (0, dg v)` at every point.
* `TauCeti.hasFDerivAt_mul_fst_snd`, `TauCeti.contDiff_mul_fst_snd`: a product
  `x ↦ A x.fst * B x.snd` of functions of the two coordinates of `WithLp p (𝕜 × 𝕜)` is
  differentiable, with partial derivatives `A' B` and `A B'`, and a product of `Cⁿ` scalar
  functions of the two coordinates of `WithLp p (E × F)` is `Cⁿ`.
* `TauCeti.gradient_eq_toLp`: on the Euclidean plane, a function differentiable at `x` with
  derivative `a • fst + b • snd` (partial derivatives `a` and `b`) has gradient `(a, b)`.
* `DifferentiableAt.fderiv_withLp_snd`: the derivative of the second component of a map into
  the product is the second component of its derivative.
* `WithLp.hasFDerivAt_inv_snd`: the derivative of the reciprocal `q ↦ q.snd⁻¹` of the last
  coordinate of `WithLp p (F × 𝕜)`, away from `q.snd = 0`.
* `HasFDerivWithinAt.normalGraphEmbedding`, `HasFDerivAt.normalGraphEmbedding`: the derivative
  of a graph parametrization is the graph of the derivative.
* `DifferentiableAt.fderiv_normalGraphEmbedding`: the Fréchet derivative of a graph
  parametrization at a differentiability point.
* `DifferentiableAt.injective_fderiv_normalGraphEmbedding`: that derivative is injective.
* `DifferentiableAt.range_fderiv_normalGraphEmbedding`: the range of that derivative is the
  linear tangent graph.
* `DifferentiableAt.normDet_fderiv_normalGraphEmbedding`: the geometric Jacobian of a graph
  parametrization is `sqrt (1 + ‖Dφ‖²)`.
* `HasFDerivWithinAt.graph`, `HasFDerivAt.graph`, `DifferentiableAt.fderiv_graph`: the
  derivative of the graph parametrization `x ↦ (x, φ x)` is the linear graph
  `ContinuousLinearMap.graphL` of the derivative.
* `DifferentiableAt.eq_zero_of_forall_inner_fderiv_graph_eq_zero_of_snd_eq_zero`: a normal vector
  to a graph with zero vertical component is zero.
* `ContDiffOn.graph`: the graph parametrization of a map that is `Cⁿ` on a set is `Cⁿ` on it.
-/

public section

namespace TauCeti

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {p : ENNReal} [Fact (1 ≤ p)]

/-- Along the line `s ↦ (s, y)` in the first factor of `WithLp p (𝕜 × E)`, the derivative of a
function differentiable at `(t, y)` is its derivative in the direction `(1, 0)`. -/
theorem hasDerivAt_comp_toLp_fst {g : WithLp p (𝕜 × E) → G} {t : 𝕜} {y : E}
    (hg : DifferentiableAt 𝕜 g (WithLp.toLp p (t, y))) :
    HasDerivAt (fun s : 𝕜 ↦ g (WithLp.toLp p (s, y)))
      (fderiv 𝕜 g (WithLp.toLp p (t, y)) (WithLp.toLp p (1, (0 : E)))) t := by
  have hl : HasDerivAt (fun s : 𝕜 ↦ WithLp.toLp p (s, y)) (WithLp.toLp p (1, (0 : E))) t :=
    ((WithLp.prodContinuousLinearEquiv p 𝕜 𝕜 E).symm.hasFDerivAt).comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))
  exact hg.hasFDerivAt.comp_hasDerivAt t hl

/-- On the slice `z ↦ (t, z)` of the second factor of `WithLp p (F × E)`, the derivative of a
function differentiable at `(t, y)`, applied to a direction `w` of `E`, is its derivative in the
direction `(0, w)`. -/
theorem fderiv_comp_toLp_snd {g : WithLp p (F × E) → G} {t : F} {y : E}
    (hg : DifferentiableAt 𝕜 g (WithLp.toLp p (t, y))) (w : E) :
    fderiv 𝕜 (fun z : E ↦ g (WithLp.toLp p (t, z))) y w =
      fderiv 𝕜 g (WithLp.toLp p (t, y)) (WithLp.toLp p (0, w)) := by
  have hl : HasFDerivAt (fun z : E ↦ WithLp.toLp p (t, z))
      ((WithLp.prodContinuousLinearEquiv p 𝕜 F E).symm.toContinuousLinearMap.comp
        ((0 : E →L[𝕜] F).prod (ContinuousLinearMap.id 𝕜 E))) y :=
    ((WithLp.prodContinuousLinearEquiv p 𝕜 F E).symm.hasFDerivAt).comp y
      ((hasFDerivAt_const t y).prodMk (hasFDerivAt_id y))
  have h : HasFDerivAt (fun z : E ↦ g (WithLp.toLp p (t, z))) _ y := hg.hasFDerivAt.comp y hl
  rw [h.fderiv]
  simp

/-- The derivative of a map `w ↦ (f w, g w)` into `WithLp p (F × E)`, applied to a direction `v`,
is `(df v, dg v)`. -/
theorem fderiv_toLp_prodMk_apply {f : G → F} {g : G → E} {y : G}
    (hf : DifferentiableAt 𝕜 f y) (hg : DifferentiableAt 𝕜 g y) (v : G) :
    fderiv 𝕜 (fun w ↦ WithLp.toLp p (f w, g w)) y v =
      WithLp.toLp p (fderiv 𝕜 f y v, fderiv 𝕜 g y v) := by
  have h : HasFDerivAt (fun w ↦ WithLp.toLp p (f w, g w))
      ((WithLp.prodContinuousLinearEquiv p 𝕜 F E).symm.toContinuousLinearMap.comp
        ((fderiv 𝕜 f y).prod (fderiv 𝕜 g y))) y :=
    (WithLp.prodContinuousLinearEquiv p 𝕜 F E).symm.hasFDerivAt.comp y
      (hf.hasFDerivAt.prodMk hg.hasFDerivAt)
  rw [h.fderiv]
  simp

/-- The derivative of a map `w ↦ (f w, g w)` into the `L^p` product dominates the derivative
of `f`. -/
theorem norm_fderiv_le_norm_fderiv_toLp_prodMk_left {f : G → F} {g : G → E} {y : G}
    (hg : DifferentiableAt 𝕜 g y) :
    ‖fderiv 𝕜 f y‖ ≤ ‖fderiv 𝕜 (fun w ↦ WithLp.toLp p (f w, g w)) y‖ := by
  by_cases hf : DifferentiableAt 𝕜 f y
  swap
  · rw [fderiv_zero_of_not_differentiableAt hf, norm_zero]
    exact norm_nonneg _
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  have h := (WithLp.norm_fst_le (x := fderiv 𝕜 (fun w ↦ WithLp.toLp p (f w, g w)) y v)).trans
    (ContinuousLinearMap.le_opNorm _ v)
  rwa [fderiv_toLp_prodMk_apply hf hg, WithLp.toLp_fst] at h

/-- The derivative of a map `w ↦ (f w, g w)` into the `L^p` product dominates the derivative
of `g`. -/
theorem norm_fderiv_le_norm_fderiv_toLp_prodMk_right {f : G → F} {g : G → E} {y : G}
    (hf : DifferentiableAt 𝕜 f y) :
    ‖fderiv 𝕜 g y‖ ≤ ‖fderiv 𝕜 (fun w ↦ WithLp.toLp p (f w, g w)) y‖ := by
  by_cases hg : DifferentiableAt 𝕜 g y
  swap
  · rw [fderiv_zero_of_not_differentiableAt hg, norm_zero]
    exact norm_nonneg _
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  have h := (WithLp.norm_snd_le (x := fderiv 𝕜 (fun w ↦ WithLp.toLp p (f w, g w)) y v)).trans
    (ContinuousLinearMap.le_opNorm _ v)
  rwa [fderiv_toLp_prodMk_apply hf hg, WithLp.toLp_snd] at h

/-- In the Euclidean product, the derivative of a map `w ↦ (f w, g w)` in the direction `v` has
squared length `‖df v‖² + ‖dg v‖²`. -/
theorem norm_fderiv_toLp_prodMk_apply_sq {f : G → F} {g : G → E} {y : G}
    (hf : DifferentiableAt 𝕜 f y) (hg : DifferentiableAt 𝕜 g y) (v : G) :
    ‖fderiv 𝕜 (fun w ↦ WithLp.toLp 2 (f w, g w)) y v‖ ^ 2 =
      ‖fderiv 𝕜 f y v‖ ^ 2 + ‖fderiv 𝕜 g y v‖ ^ 2 := by
  rw [fderiv_toLp_prodMk_apply hf hg, WithLp.prod_norm_sq_eq_of_L2]
  simp

/-- The derivative of a map `w ↦ (c, g w)` into `WithLp p (F × E)` with constant first coordinate,
applied to a direction `v`, is `(0, dg v)`. This holds at every point: where `g` is not
differentiable, neither is the map, and both derivatives vanish. -/
@[simp]
theorem fderiv_toLp_const_prodMk_apply (c : F) (g : G → E) (y v : G) :
    fderiv 𝕜 (fun w ↦ WithLp.toLp p (c, g w)) y v = WithLp.toLp p (0, fderiv 𝕜 g y v) := by
  by_cases hg : DifferentiableAt 𝕜 g y
  · rw [fderiv_toLp_prodMk_apply (differentiableAt_const c) hg]
    simp
  · have h : ¬DifferentiableAt 𝕜 (fun w ↦ WithLp.toLp p (c, g w)) y := fun h ↦
      hg (by simpa [Function.comp_def] using (WithLp.sndL p 𝕜 F E).differentiableAt.comp y h)
    rw [fderiv_zero_of_not_differentiableAt h, fderiv_zero_of_not_differentiableAt hg,
      zero_apply, zero_apply]
    exact (WithLp.toLp_zero (V := F × E) p).symm

/-- The derivative of the second component `w ↦ (g w).snd` of a map into `WithLp p (F × E)`,
differentiable at `y`, is the second component of the derivative of `g`. -/
theorem _root_.DifferentiableAt.fderiv_withLp_snd {g : G → WithLp p (F × E)} {y : G}
    (hg : DifferentiableAt 𝕜 g y) :
    fderiv 𝕜 (fun w ↦ (g w).snd) y = (WithLp.sndL p 𝕜 F E).comp (fderiv 𝕜 g y) :=
  ((WithLp.sndL p 𝕜 F E).hasFDerivAt.comp y hg.hasFDerivAt).fderiv

/-- The derivative of the reciprocal `q ↦ q.snd⁻¹` of the last coordinate of `WithLp p (F × 𝕜)`,
away from `q.snd = 0`. -/
theorem _root_.WithLp.hasFDerivAt_inv_snd {x : WithLp p (F × 𝕜)} (hx : x.snd ≠ 0) :
    HasFDerivAt (fun q : WithLp p (F × 𝕜) ↦ q.snd⁻¹) (-(x.snd ^ 2)⁻¹ • WithLp.sndL p 𝕜 F 𝕜) x := by
  simpa only [Function.comp_def, WithLp.sndL_apply] using
    (hasDerivAt_inv hx).comp_hasFDerivAt x (WithLp.sndL p 𝕜 F 𝕜).hasFDerivAt

section Separated

open scoped Gradient

/-- A product `x ↦ A x.fst * B x.snd` of differentiable functions of the two coordinates of
`WithLp p (𝕜 × 𝕜)` is differentiable, with partial derivatives `A' B` and `A B'`. -/
theorem hasFDerivAt_mul_fst_snd {A B : 𝕜 → 𝕜} {A' B' : 𝕜} {x : WithLp p (𝕜 × 𝕜)}
    (hA : HasDerivAt A A' x.fst) (hB : HasDerivAt B B' x.snd) :
    HasFDerivAt (fun y : WithLp p (𝕜 × 𝕜) ↦ A y.fst * B y.snd)
      ((A' * B x.snd) • WithLp.fstL p 𝕜 𝕜 𝕜 + (A x.fst * B') • WithLp.sndL p 𝕜 𝕜 𝕜) x := by
  have h1 := hA.comp_hasFDerivAt x (WithLp.fstL p 𝕜 𝕜 𝕜).hasFDerivAt
  have h2 := hB.comp_hasFDerivAt x (WithLp.sndL p 𝕜 𝕜 𝕜).hasFDerivAt
  refine (h1.mul h2).congr_fderiv ?_
  ext w
  simp only [Function.comp_apply, add_apply, smul_apply, WithLp.fstL_apply, WithLp.sndL_apply,
    smul_eq_mul]
  ring

/-- A product `x ↦ A x.fst * B x.snd` of `Cⁿ` scalar functions of the two coordinates of
`WithLp p (E × F)` is `Cⁿ`. -/
theorem contDiff_mul_fst_snd {n : WithTop ℕ∞} {A : E → 𝕜} {B : F → 𝕜} (hA : ContDiff 𝕜 n A)
    (hB : ContDiff 𝕜 n B) : ContDiff 𝕜 n (fun y : WithLp p (E × F) ↦ A y.fst * B y.snd) :=
  (hA.comp (WithLp.fstL p 𝕜 E F).contDiff).mul (hB.comp (WithLp.sndL p 𝕜 E F).contDiff)

/-- On the Euclidean plane `WithLp 2 (ℝ × ℝ)`, a function differentiable at `x` with derivative
`a • fst + b • snd` (partial derivatives `a` and `b`) has gradient `(a, b)` there. Partial
derivatives alone do not suffice: the hypothesis is full differentiability at `x`. -/
theorem gradient_eq_toLp {f : WithLp 2 (ℝ × ℝ) → ℝ} {a b : ℝ} {x : WithLp 2 (ℝ × ℝ)}
    (h : HasFDerivAt f (a • WithLp.fstL 2 ℝ ℝ ℝ + b • WithLp.sndL 2 ℝ ℝ ℝ) x) :
    ∇ f x = WithLp.toLp 2 (a, b) := by
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [inner_gradient_left, h.fderiv, WithLp.prod_inner_apply]
  simp [mul_comm]

end Separated

section Graph

/-- The graph parametrization `y ↦ (y, φ y)` into `WithLp p (E × F)` of a map that is `Cⁿ` on a
set is `Cⁿ` on this set. -/
theorem _root_.ContDiffOn.graph {n : WithTop ℕ∞} {φ : E → F} {s : Set E}
    (hφ : ContDiffOn 𝕜 n φ s) : ContDiffOn 𝕜 n (fun y ↦ WithLp.toLp p (y, φ y)) s :=
  WithLp.contDiff_toLp.comp_contDiffOn (contDiffOn_id.prodMk hφ)

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- Within a parameter set, the derivative of the graph parametrization `x ↦ (x, φ x)` into
`WithLp 2 (V × W)` is the linear graph of the within-derivative of `φ`. -/
theorem _root_.HasFDerivWithinAt.graph {φ : V → W} {φ' : V →L[ℝ] W} {s : Set V} {x : V}
    (hφ : HasFDerivWithinAt φ φ' s x) :
    HasFDerivWithinAt (fun y ↦ WithLp.toLp 2 (y, φ y)) φ'.graphL s x :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ V W).symm.hasFDerivAt.comp_hasFDerivWithinAt x
    ((hasFDerivWithinAt_id x s).prodMk hφ)).congr_fderiv (by ext v; simp)

/-- The derivative of the graph parametrization `x ↦ (x, φ x)` into `WithLp 2 (V × W)` is the
linear graph of the derivative of `φ`. -/
theorem _root_.HasFDerivAt.graph {φ : V → W} {φ' : V →L[ℝ] W} {x : V}
    (hφ : HasFDerivAt φ φ' x) :
    HasFDerivAt (fun y ↦ WithLp.toLp 2 (y, φ y)) φ'.graphL x :=
  hasFDerivWithinAt_univ.mp (hφ.hasFDerivWithinAt.graph (s := Set.univ))

/-- At a differentiability point, the Fréchet derivative of the graph parametrization
`x ↦ (x, φ x)` is the continuous linear graph of the derivative. -/
theorem _root_.DifferentiableAt.fderiv_graph {φ : V → W} {x : V} (hφ : DifferentiableAt ℝ φ x) :
    fderiv ℝ (fun y ↦ WithLp.toLp 2 (y, φ y)) x = (fderiv ℝ φ x).graphL :=
  hφ.hasFDerivAt.graph.fderiv

open scoped InnerProductSpace in
/-- A normal vector to the graph of a map between inner product spaces is determined by its
vertical component: it vanishes if this component does. -/
theorem _root_.DifferentiableAt.eq_zero_of_forall_inner_fderiv_graph_eq_zero_of_snd_eq_zero
    {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] {φ : V → W} {x : V} (hφ : DifferentiableAt ℝ φ x) (a : WithLp 2 (V × W))
    (ha : ∀ v : V, ⟪fderiv ℝ (fun y ↦ WithLp.toLp 2 (y, φ y)) x v, a⟫_ℝ = 0)
    (hz : a.snd = 0) : a = 0 := by
  have h := ha a.fst
  rw [hφ.fderiv_graph, ContinuousLinearMap.graphL_apply, WithLp.prod_inner_apply,
    WithLp.ofLp_snd a, hz, inner_zero_right, add_zero] at h
  have hf : a.fst = 0 := (inner_self_eq_zero (𝕜 := ℝ)).mp h
  apply WithLp.ofLp_injective 2
  exact Prod.ext hf hz

end Graph

section NormalGraph

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Within a parameter set, the derivative of a graph parametrization is the graph of the
within-derivative. -/
theorem _root_.HasFDerivWithinAt.normalGraphEmbedding {φ : V → ℝ} {φ' : V →L[ℝ] ℝ}
    {s : Set V} {x : V} (hφ : HasFDerivWithinAt φ φ' s x) :
    HasFDerivWithinAt (TauCeti.normalGraphEmbedding φ) φ'.normalGraphL s x := by
  -- Swapping the coordinates of the `L²` product turns `y ↦ (y, φ y)` into `y ↦ (φ y, y)`.
  have h := (LinearIsometryEquiv.withLpProdComm 2 ℝ V ℝ).toContinuousLinearEquiv.hasFDerivAt
    |>.comp_hasFDerivWithinAt x hφ.graph
  simp only [Function.comp_def, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    LinearIsometryEquiv.withLpProdComm_apply, WithLp.toLp_fst, WithLp.toLp_snd,
    ← normalGraphEmbedding_apply] at h
  refine h.congr_fderiv ?_
  ext v
  simp [normalGraphEmbedding_apply]

/-- The derivative of a graph parametrization is the graph of the derivative. -/
theorem _root_.HasFDerivAt.normalGraphEmbedding {φ : V → ℝ} {φ' : V →L[ℝ] ℝ} {x : V}
    (hφ : HasFDerivAt φ φ' x) :
    HasFDerivAt (TauCeti.normalGraphEmbedding φ) φ'.normalGraphL x :=
  hasFDerivWithinAt_univ.mp (hφ.hasFDerivWithinAt.normalGraphEmbedding (s := Set.univ))

/-- At a differentiability point, the Fréchet derivative of a graph parametrization is the
continuous linear graph of the derivative. -/
theorem _root_.DifferentiableAt.fderiv_normalGraphEmbedding {φ : V → ℝ} {x : V}
    (hφ : DifferentiableAt ℝ φ x) :
    fderiv ℝ (TauCeti.normalGraphEmbedding φ) x = (fderiv ℝ φ x).normalGraphL :=
  hφ.hasFDerivAt.normalGraphEmbedding.fderiv

/-- At a differentiability point, the Fréchet derivative of a graph parametrization is
injective. -/
theorem _root_.DifferentiableAt.injective_fderiv_normalGraphEmbedding {φ : V → ℝ} {x : V}
    (hφ : DifferentiableAt ℝ φ x) :
    Function.Injective (fderiv ℝ (TauCeti.normalGraphEmbedding φ) x) := by
  rw [hφ.fderiv_normalGraphEmbedding]
  exact (fderiv ℝ φ x).injective_normalGraphL

/-- At a differentiability point of `φ`, the range of the derivative of the normal graph
parametrization is the linear graph of `fderiv ℝ φ x`. This is the tangent plane to a `C¹`
normal graph at the corresponding point. -/
theorem _root_.DifferentiableAt.range_fderiv_normalGraphEmbedding {φ : V → ℝ} {x : V}
    (hφ : DifferentiableAt ℝ φ x) :
    (LinearMap.range (fderiv ℝ (TauCeti.normalGraphEmbedding φ) x).toLinearMap :
      Set (WithLp 2 (ℝ × V))) =
      {z | z.fst = fderiv ℝ φ x z.snd} := by
  rw [hφ.fderiv_normalGraphEmbedding]
  exact (fderiv ℝ φ x).range_normalGraphL

/-- At a differentiability point, the geometric Jacobian of a normal graph parametrization is
the classical surface factor `sqrt (1 + ‖Dφ‖²)`. -/
theorem _root_.DifferentiableAt.normDet_fderiv_normalGraphEmbedding {U : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U] {φ : U → ℝ} {x : U}
    (hφ : DifferentiableAt ℝ φ x) :
    (fderiv ℝ (TauCeti.normalGraphEmbedding φ) x).normDet =
      Real.sqrt (1 + ‖fderiv ℝ φ x‖ ^ 2) := by
  rw [hφ.fderiv_normalGraphEmbedding, ContinuousLinearMap.normDet_normalGraphL]

end NormalGraph

end TauCeti

end
