/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Adjoint.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.Hom
public import TauCeti.Analysis.Complex.OperatorNorm
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.ZeroOne.Basic
import TauCeti.Analysis.Normed.Operator.FiniteDimensional
import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Smooth
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import TauCeti.Geometry.Symplectic.Complex.InnerProductSpace

/-!
# The formal adjoint of a real Cauchy–Riemann operator in a chart

Let `M` be a complex curve without boundary and `V → M` a complex vector bundle with
finite-dimensional model fibre `F`, smooth as a real vector bundle. Fix a finite bundle atlas
`A`, a smooth conformal metric on `TM` and a real metric on `V`. Let `D` be a real Cauchy–Riemann
operator for a smooth almost complex structure `j` on `M`. Write `D*` for the operator built
from `D` and an auxiliary smooth connection
(`TauCeti.IsRealCauchyRiemannOperator.formalAdjoint`).

The type of a `(0,1)`-form `η` here refers to the complex structure of the atlas. When `D` is
smooth and uses that same complex structure, the fibre metric is smooth and Hermitian, and the
connection preserves it, `D*` is the formal adjoint of `D` on smooth `(0,1)`-forms. The chart
formula itself allows any `j` and needs no compatibility of the fibre metric with the
connection or complex structure.

In chart `i`, the reading of `η` is a complex antilinear map, so it is determined by the field
`r = ηᵢ(·)(1) : ℂ → F` of its values at `1`. The chart formula
(`TauCeti.FiniteBundleAtlas.coord_formalAdjoint_eq`) expresses `D*` as a first-order operator

`(D* η)ᵢ = Kᵢ r - λᵢ⁻¹ (∂ₛ r - i ∂ₜ r)`.

Here `λᵢ` is the squared length of the tangent vector read as `1`
(`TauCeti.FiniteBundleAtlas.chartConformalFactor`). The zeroth-order coefficient `Kᵢ`
(`TauCeti.FiniteBundleAtlas.chartZeroOneZeroOrder`) reads `D*` on the chart frame of
`(0,1)`-forms (`TauCeti.FiniteBundleAtlas.zeroOneFrame`). This is the chart form
McDuff–Salamon use to put `D*` in the form of a Cauchy–Riemann operator of `∂`-type.

The coefficients have the following regularity on real surfaces modeled on `ℂ`.

* For a `C^n` fibre metric, `Kᵢ` is `C^n` on the chart overlap above any open set where `D` is
  `C^m` with `n ≤ m ≤ ∞`. This uses a smooth surface, tangent metric and connection. The
  overlap consists of points in the chart target whose inverse images lie in the base set of
  the one-form trivialization. It contains a neighbourhood of the closure of the chart image.
* The factor `λᵢ` is positive on the chart target for any tangent metric on a `C¹` surface.
  For a `C^n` tangent metric on a `C^(n+1)` surface it is `C^n` there.
* The chart frame itself only needs a `C¹` surface and a real vector bundle with complex
  model fibre. Its interpretation as a frame of `(0,1)`-forms uses the complex structures of
  the atlas and bundle.

The proof writes `η` near the point as `∑ₖ rₖ eₖ` in the chart frame (`rₖ` the coordinates of `r`)
and applies the Leibniz rule `D* (f e) = f D* e - e (grad f)`
(`TauCeti.IsRealCauchyRiemannOperator.formalAdjoint_smul`). Pairing the gradient with the
coordinate directions `1` and `i` in the conformal metric gives its two components. Applying
the antilinear frame form `eₖ` then gives `λᵢ⁻¹ (∂ₛ rₖ - i ∂ₜ rₖ) bₖ`. This calculation only
needs orthogonality on the tangent space at the point, antilinearity of `η` nearby, and
differentiability of `r` at the chart point.

## Main definitions

* `TauCeti.FiniteBundleAtlas.zeroOneFrame`: the chart frame of `(0,1)`-forms.
* `TauCeti.FiniteBundleAtlas.chartZeroOneZeroOrder`: the zeroth-order term in chart `i` of an
  operator from one-forms to sections, read on the chart frame of `(0,1)`-forms.
* `TauCeti.FiniteBundleAtlas.chartConformalFactor`: the conformal factor of the metric in chart `i`.

## Main results

* `TauCeti.FiniteBundleAtlas.coord_formalAdjoint_eq`: the chart form of `D*`.
* `TauCeti.FiniteBundleAtlas.fderiv_coord_apply_one_sub_I_smul_eq_of_formalAdjoint_eq_zero`: the
  equation `∂ₛ r - i ∂ₜ r = λᵢ Kᵢ r` in a chart.
* `TauCeti.FiniteBundleAtlas.`
  `norm_complexLinearPartL_fderiv_coord_apply_one_le_of_formalAdjoint_eq_zero`: the equation as the
  inequality `‖∂r‖ ≤ (λᵢ ‖Kᵢ‖ / 2) ‖r‖`.
* `TauCeti.FiniteBundleAtlas.eq_sum_smul_zeroOneFrame`,
  `TauCeti.FiniteBundleAtlas.formalAdjoint_eq_sum_zeroOneFrame`: a `(0,1)`-form in the chart
  frame, and the Leibniz expansion of `D*` in it.
* `TauCeti.FiniteBundleAtlas.continuousLinearMapAt_zeroOneFrame_mgradient`: the gradient term
  in a chart.
* `TauCeti.FiniteBundleAtlas.zeroOneFrame_ne_zero`,
  `TauCeti.FiniteBundleAtlas.isSubbundleFrameOn_zeroOneFrame`: each frame form is nonzero on
  the base set of the one-form trivialization. For a line bundle it spans the `(0,1)`-forms
  there.
* `TauCeti.FiniteBundleAtlas.coord_tangentHom_eq_antilinearOfOneL`: a `(0,1)`-form reads as the
  antilinear map with its value at `1`, so it vanishes exactly where that value does
  (`TauCeti.FiniteBundleAtlas.coord_tangentHom_apply_one_eq_zero_iff`).
* `TauCeti.FiniteBundleAtlas.contDiffOn_chartZeroOneZeroOrder` and
  `TauCeti.FiniteBundleAtlas.contDiffOn_chartZeroOneZeroOrder_of_univ`: `Kᵢ` is `C^n` for a
  `C^n` fibre metric and a `C^m` operator with `n ≤ m ≤ ∞`, locally or on the full chart overlap.
* `TauCeti.FiniteBundleAtlas.contDiffOn_chartConformalFactor` and
  `TauCeti.FiniteBundleAtlas.chartConformalFactor_pos`: the conformal factor is positive
  and is `C^n` for a `C^n` tangent metric.
* `TauCeti.FiniteBundleAtlas.inner_eq_chartConformalFactor_mul`: when the complex structure
  of the atlas is orthogonal, the metric reads as `λᵢ |dz|²`.

## References

* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Appendix C.1, the formal adjoint after Lemma C.1.9.
-/

public section

noncomputable section

open Bundle Module Set Filter
open ContinuousLinearMap (antilinearOfOneL)
open scoped Manifold ContDiff Topology RealInnerProductSpace TauCeti.ComplexManifold

namespace TauCeti

namespace FiniteBundleAtlas

open SmoothAlmostComplexStructure

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]

/-! ### The tangent metric in complex coordinates -/

section ConformalFactor

variable {F : Type*} [TopologicalSpace F] {V : M → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V]
  (A : FiniteBundleAtlas ℂ M F V) (i : Fin A.n)

section RealSurface

variable [IsManifold 𝓘(ℝ, ℂ) 1 M]

/-- The points read from the chart target lie in the base set of the tangent trivialization at the
centre. -/
private theorem symm_mem_tangent_baseSet {z : ℂ} (hz : z ∈ (A.chart i).target) :
    (A.chart i).symm z ∈
      (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ) : M → Type _) (A.center i)).baseSet := by
  rw [TangentBundle.trivializationAt_baseSet]
  exact (A.chart i).map_target hz

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, ℂ) x)]

/-- **The conformal factor of the metric in chart `i`.** At `z`, the squared length of the tangent
vector at the point read at `z` that the tangent trivialization at the centre of chart `i` reads as
`1`. For a metric for which `i` is orthogonal, the metric reads in chart `i` as `λᵢ z |dz|²`. -/
def chartConformalFactor (z : ℂ) : ℝ :=
  ‖(trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) (A.center i)).symmL ℝ ((A.chart i).symm z) 1‖ ^ 2

theorem chartConformalFactor_def (z : ℂ) :
    A.chartConformalFactor i z =
      ‖(trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) (A.center i)).symmL ℝ ((A.chart i).symm z)
        1‖ ^ 2 := by
  rw [chartConformalFactor]

/-- The conformal factor is positive on the target of chart `i`. -/
theorem chartConformalFactor_pos {z : ℂ} (hz : z ∈ (A.chart i).target) :
    0 < A.chartConformalFactor i z := by
  have hb := A.symm_mem_tangent_baseSet i hz
  rw [chartConformalFactor_def, Trivialization.symmL_apply _ hb]
  exact pow_pos (norm_pos_iff.2 ((Trivialization.symm_apply_ne_zero_iff ℝ _ hb).2 one_ne_zero)) 2

end RealSurface

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, ℂ) x)]

/-- On a real `C^(n+1)` surface with a `C^n` tangent metric, the conformal factor is `C^n`
on the target of chart `i`. -/
theorem contDiffOn_chartConformalFactor {n : ℕ∞ω} [IsManifold 𝓘(ℝ, ℂ) (n + 1) M] :
    haveI : IsManifold 𝓘(ℝ, ℂ) 1 M := .of_le (n := n + 1) le_add_self
    ∀ [IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) n ℂ (fun x : M ↦ TangentSpace 𝓘(ℝ, ℂ) x)],
      ContDiffOn ℝ n (A.chartConformalFactor i) (A.chart i).target := by
  have : IsManifold 𝓘(ℝ, ℂ) 1 M := .of_le (n := n + 1) le_add_self
  intro hmetric
  have : IsManifold 𝓘(ℝ, ℂ) n M := .of_le (n := n + 1) le_self_add
  have : ContMDiffVectorBundle n ℂ (TangentSpace 𝓘(ℝ, ℂ) : M → Type _) 𝓘(ℝ, ℂ) :=
    TangentBundle.contMDiffVectorBundle
  set e := trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ) : M → Type _) (A.center i)
  have hs := e.contMDiffOn_section_symmL (IB := 𝓘(ℝ, ℂ)) (n := n) subset_rfl
    (contMDiffOn_const (c := (1 : ℂ)))
  rw [← contMDiffOn_iff_contDiffOn]
  refine ((hs.inner_bundle hs).comp contMDiffOn_chart_symm
    fun z hz ↦ A.symm_mem_tangent_baseSet i hz).congr fun z _ ↦ ?_
  rw [chartConformalFactor_def, Function.comp_apply, real_inner_self_eq_norm_sq]

variable [IsManifold 𝓘(ℂ) ∞ M]

/-- **The metric is conformal in a chart.** If the almost complex structure is orthogonal at the
point read at `z` in the chart target, the metric there is `λᵢ z` times the flat metric of the
readings in the tangent trivialization at the centre of chart `i`: it reads as `λᵢ z |dz|²`. -/
theorem inner_eq_chartConformalFactor_mul {z : ℂ} (hz : z ∈ (A.chart i).target)
    (hJ : ∀ u v : TangentSpace 𝓘(ℝ, ℂ) ((A.chart i).symm z),
      ⟪ofComplexManifold ℂ M _ u, ofComplexManifold ℂ M _ v⟫ = ⟪u, v⟫)
    (u w : TangentSpace 𝓘(ℝ, ℂ) ((A.chart i).symm z)) :
    ⟪u, w⟫ = A.chartConformalFactor i z *
      ⟪(trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ) : M → Type _) (A.center i)).continuousLinearMapAt
          ℝ ((A.chart i).symm z) u,
        (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ) : M → Type _) (A.center i)).continuousLinearMapAt
          ℝ ((A.chart i).symm z) w⟫ := by
  set e := trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ) : M → Type _) (A.center i)
  have hb : (A.chart i).symm z ∈ e.baseSet := A.symm_mem_tangent_baseSet i hz
  have hxs : (A.chart i).symm z ∈ (chartAt ℂ (A.center i)).source := (A.chart i).map_target hz
  set a : TangentSpace 𝓘(ℝ, ℂ) ((A.chart i).symm z) := e.symmL ℝ ((A.chart i).symm z) 1
  set ja : TangentSpace 𝓘(ℝ, ℂ) ((A.chart i).symm z) := ofComplexManifold ℂ M _ a
  -- The readings `1` and `i` come from `a` and `j a`, which are orthogonal of the same length.
  have hja : e.symmL ℝ ((A.chart i).symm z) Complex.I = ja := by
    rw [← e.symmL_continuousLinearMapAt (R := ℝ) hb ja,
      continuousLinearMapAt_trivializationAt_ofComplexManifold hxs,
      e.continuousLinearMapAt_symmL (R := ℝ) hb, smul_eq_mul, mul_one]
  have hsymm (c : ℂ) : e.symmL ℝ ((A.chart i).symm z) c = c.re • a + c.im • ja := by
    rw [ContinuousLinearMap.apply_eq_re_smul_one_add_im_smul_I, hja]
  have hjj : ⟪ja, ja⟫ = ⟪a, a⟫ := hJ a a
  have hperp : ⟪a, ja⟫ = 0 := by
    simpa only [almostComplexStructureAt_apply] using
      ((ofComplexManifold ℂ M).almostComplexStructureAt ((A.chart i).symm z)).inner_self_apply
        (fun u v ↦ by simpa only [almostComplexStructureAt_apply] using hJ u v) a
  conv_lhs => rw [← e.symmL_continuousLinearMapAt (R := ℝ) hb u,
    ← e.symmL_continuousLinearMapAt (R := ℝ) hb w, hsymm, hsymm]
  rw [chartConformalFactor_def, ← real_inner_self_eq_norm_sq, Complex.inner]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hjj,
    hperp, real_inner_comm a ja, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

end ConformalFactor

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [IsScalarTower ℝ ℂ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V]
  (A : FiniteBundleAtlas ℂ M F V) (i : Fin A.n)

/-! ### The chart frame on a real surface

The coordinate construction only uses complex scalars on the model fibre. The transition
functions of the bundle can be real linear. -/

section ChartFrame

variable [VectorBundle ℝ F V] [FiniteDimensional ℝ F]

section RealSurface

variable [IsManifold 𝓘(ℝ, ℂ) 1 M]

/-- **The chart frame from antilinear maps on the model plane.** The reading in the
trivialization of one-forms of chart `i` is the antilinear map `w ↦ conj w • bₖ`, where `bₖ` is
the `k`th vector of `Module.finBasis ℝ F`. The frame vanishes off the base set. -/
def zeroOneFrame (k : Fin (finrank ℝ F)) : Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x :=
  fun x ↦ (A.tangentHom.triv i).symmL ℝ x (antilinearOfOneL F (finBasis ℝ F k))

theorem zeroOneFrame_def (k : Fin (finrank ℝ F)) (x : M) :
    A.zeroOneFrame i k x =
      (A.tangentHom.triv i).symmL ℝ x (antilinearOfOneL F (finBasis ℝ F k)) := by
  rw [zeroOneFrame]

/-- The chart frame forms vanish off the base set of the trivialization of one-forms. -/
@[simp] theorem zeroOneFrame_of_notMem (k : Fin (finrank ℝ F)) {x : M}
    (hx : x ∈ (A.chart i).source → x ∉ (A.triv i).baseSet) : A.zeroOneFrame i k x = 0 := by
  have h : x ∉ (A.tangentHom.triv i).baseSet := by
    rwa [A.mem_tangentHom_triv_baseSet_iff, not_and]
  rw [zeroOneFrame_def, Trivialization.symmL_apply_of_notMem _ h]

/-- On the base set of the trivialization of one-forms, the chart frame reads as the
antilinear map with value `bₖ` at `1`. -/
@[simp] theorem coord_zeroOneFrame (k : Fin (finrank ℝ F)) {y : ℂ}
    (hy : (A.chart i).symm y ∈ (A.chart i).source ∧ (A.chart i).symm y ∈ (A.triv i).baseSet) :
    A.tangentHom.coord i (A.zeroOneFrame i k) y = antilinearOfOneL F (finBasis ℝ F k) :=
  A.tangentHom.coord_symmL (i := i) (A.mem_tangentHom_triv_baseSet_iff.2 hy) _

/-- The frame forms do not vanish on the base set of the trivialization of one-forms. -/
@[simp] theorem zeroOneFrame_ne_zero (k : Fin (finrank ℝ F)) {x : M}
    (hx : x ∈ (A.chart i).source ∧ x ∈ (A.triv i).baseSet) : A.zeroOneFrame i k x ≠ 0 := by
  have hb := A.mem_tangentHom_triv_baseSet_iff.2 hx
  rw [zeroOneFrame_def, Trivialization.symmL_apply _ hb,
    Trivialization.symm_apply_ne_zero_iff ℝ _ hb]
  exact (map_ne_zero_iff _ ContinuousLinearMap.antilinearOfOneL_injective).2
    ((finBasis ℝ F).ne_zero k)

/-- **The zeroth-order term of an operator on one-forms in chart `i`.** For an operator `P` from
`V`-valued one-forms to sections of `V`, the map sending `v = ∑ₖ vᵏ bₖ` to `∑ₖ vᵏ • (P eₖ)ᵢ z`,
where `eₖ` is the chart frame (`TauCeti.FiniteBundleAtlas.zeroOneFrame`) and
`(P eₖ)ᵢ` the reading of `P eₖ` in chart `i`. -/
def chartZeroOneZeroOrder (P : (Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x) → Π x : M, V x)
    (z : ℂ) : F →L[ℝ] F :=
  (finBasis ℝ F).constrL fun k ↦ A.coord i (P (A.zeroOneFrame i k)) z

theorem chartZeroOneZeroOrder_apply
    (P : (Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x) → Π x : M, V x) (z : ℂ) (v : F) :
    A.chartZeroOneZeroOrder i P z v =
      ∑ k, (finBasis ℝ F).coord k v • A.coord i (P (A.zeroOneFrame i k)) z := by
  simp only [chartZeroOneZeroOrder, Basis.constrL_apply, Basis.equivFun_apply, Basis.coord_apply]

end RealSurface

/-- For a `C^n` real bundle, over a real `C^(n+1)` surface, the chart frame is `C^n` on the
base set of the trivialization of one-forms. -/
theorem contMDiffOn_zeroOneFrame {n : ℕ∞ω} [IsManifold 𝓘(ℝ, ℂ) (n + 1) M]
    [ContMDiffVectorBundle n F V 𝓘(ℝ, ℂ)] (k : Fin (finrank ℝ F)) :
    haveI : IsManifold 𝓘(ℝ, ℂ) 1 M := .of_le (n := n + 1) le_add_self
    ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ →L[ℝ] F)) n
      (fun x ↦ TotalSpace.mk' (ℂ →L[ℝ] F) (E := fun y ↦ TangentSpace 𝓘(ℝ, ℂ) y →L[ℝ] V y) x
        (A.zeroOneFrame i k x)) (A.tangentHom.triv i).baseSet := by
  have : IsManifold 𝓘(ℝ, ℂ) 1 M := .of_le (n := n + 1) le_add_self
  have : IsManifold 𝓘(ℝ, ℂ) n M := .of_le (n := n + 1) le_self_add
  have : ContMDiffVectorBundle n ℂ (TangentSpace 𝓘(ℝ, ℂ) : M → Type _) 𝓘(ℝ, ℂ) :=
    TangentBundle.contMDiffVectorBundle
  simpa only [zeroOneFrame_def] using
    (A.tangentHom.triv i).contMDiffOn_section_symmL subset_rfl
      (contMDiffOn_const (c := antilinearOfOneL F (finBasis ℝ F k)))

/-! ### Reading a gradient in the frame -/

variable [IsManifold 𝓘(ℂ) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, ℂ) x)]

/-- **The gradient term in a chart.** If the complex structure is orthogonal at the point
read at `y`, then the frame form `eₖ` on the gradient of `g` pulled back through the chart
reads as `λᵢ⁻¹ (∂ₛ g • bₖ - ∂ₜ g • i • bₖ)`. Both sides vanish when `g` is not differentiable
at `y`. -/
theorem continuousLinearMapAt_zeroOneFrame_mgradient {y : ℂ}
    (hy : y ∈ (A.chart i).target ∩ (A.chart i).symm ⁻¹' (A.tangentHom.triv i).baseSet)
    (hJ : ∀ u v : TangentSpace 𝓘(ℝ, ℂ) ((A.chart i).symm y),
      ⟪ofComplexManifold ℂ M _ u, ofComplexManifold ℂ M _ v⟫ = ⟪u, v⟫)
    (g : ℂ → ℝ) (k : Fin (finrank ℝ F)) :
    (A.triv i).continuousLinearMapAt ℝ ((A.chart i).symm y)
        (A.zeroOneFrame i k ((A.chart i).symm y)
          (TauCeti.Manifold.mgradient 𝓘(ℝ, ℂ) (fun x' ↦ g (A.chart i x')) ((A.chart i).symm y))) =
      (A.chartConformalFactor i y)⁻¹ •
        (fderiv ℝ g y 1 • finBasis ℝ F k -
          fderiv ℝ g y Complex.I • Complex.I • finBasis ℝ F k) := by
  set x := (A.chart i).symm y
  set Tt := trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ) : M → Type _) (A.center i)
  have hx := (A.chart i).map_target hy.1
  have hxT : x ∈ Tt.baseSet := A.symm_mem_tangent_baseSet i hy.1
  set w := TauCeti.Manifold.mgradient 𝓘(ℝ, ℂ) (fun x' ↦ g (A.chart i x')) x
  set t := Tt.continuousLinearMapAt ℝ x w
  -- The inverse chart cancels near y, even for a function with no derivative there.
  have hder (v : TangentSpace 𝓘(ℝ, ℂ) x) :
      mvfderiv 𝓘(ℝ, ℂ) (fun x' ↦ g (A.chart i x')) x v =
        fderiv ℝ g y (Tt.continuousLinearMapAt ℝ x v) := by
    have heq : (fun x' ↦ g (A.chart i x')) ∘ (A.chart i).symm =ᶠ[𝓝 y] g :=
      ((A.chart i).eventually_right_inverse hy.1).mono fun _ hz ↦ congrArg g hz
    rw [mvfderiv_apply_eq_fderiv_comp_symm (IsManifold.chart_mem_maximalAtlas (A.center i)) hx,
      (A.chart i).right_inv hy.1, heq.fderiv_eq]
    -- The chart derivative takes values in the tangent space of the plane, identified
    -- with ℂ by the model chart. Its value on v is exactly the tangent reading of v.
    have hT := TangentBundle.continuousLinearMapAt_trivializationAt (I := 𝓘(ℝ, ℂ)) hx
    rw [extChartAt_coe, modelWithCornersSelf_coe, Function.id_comp] at hT
    exact congrArg (fderiv ℝ g y) (DFunLike.congr_fun hT.symm v)
  -- Pair the gradient against each coordinate direction using the conformal metric.
  have hd (u : ℂ) : A.chartConformalFactor i y * ⟪t, u⟫ = fderiv ℝ g y u := by
    have h := A.inner_eq_chartConformalFactor_mul i hy.1 hJ w (Tt.symmL ℝ x u)
    rw [Tt.continuousLinearMapAt_symmL hxT] at h
    rw [← h, TauCeti.Manifold.inner_mgradient, hder, Tt.continuousLinearMapAt_symmL hxT]
  have ht : A.chartConformalFactor i y • t =
      fderiv ℝ g y 1 • (1 : ℂ) + fderiv ℝ g y Complex.I • Complex.I := by
    apply Complex.ext
    · simpa [Complex.inner, Complex.real_smul] using hd 1
    · simpa [Complex.inner, Complex.real_smul] using hd Complex.I
  have hxV := (A.mem_tangentHom_triv_baseSet_iff.1 hy.2).2
  simp only [zeroOneFrame_def, triv, hom_trivializationAt,
    Trivialization.continuousLinearMap_symmL, ContinuousLinearMap.comp_apply]
  rw [center_tangentHom, (A.triv i).continuousLinearMapAt_symmL hxV]
  rw [eq_inv_smul_iff₀ (A.chartConformalFactor_pos i hy.1).ne']
  rw [← map_smul, ht, map_add, map_smul, map_smul,
    ContinuousLinearMap.antilinearOfOneL_apply_apply_one]
  simp [ContinuousLinearMap.antilinearOfOneL_apply_apply, sub_eq_add_neg]

end ChartFrame

variable [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [VectorBundle ℂ F V]

local instance instVectorBundleRealZeroOneAdjoint : VectorBundle ℝ F V :=
  VectorBundle.restrictScalars ℝ ℂ F V

/-! ### The zeroth-order coefficient on a real surface -/

section Coefficient

variable [IsManifold 𝓘(ℝ, ℂ) ∞ M] [FiniteDimensional ℝ F]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, ℂ) x)] [RiemannianBundle V]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) ∞ ℂ (fun x : M ↦ TangentSpace 𝓘(ℝ, ℂ) x)]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, ℂ)] [∀ x, ContinuousSMul ℂ (V x)]
  {D : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
  {j : SmoothAlmostComplexStructure 𝓘(ℝ, ℂ) M} (hD : IsRealCauchyRiemannOperator F j D)
  (cov : _root_.CovariantDerivative 𝓘(ℝ, ℂ) F V)
  {m n : ℕ∞ω} [ENat.LEInfty m] [IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) n F V]
  [_root_.CovariantDerivative.ContMDiffCovariantDerivative cov ∞]

/-- **Regularity of the zeroth-order term of `D*`.** For a smooth connection and tangent metric
and a `C^n` fibre metric, the coefficient is `C^n` on the part of the chart overlap lying over any
open set `u` where the operator is `C^m` with `n ≤ m ≤ ∞`. -/
theorem contDiffOn_chartZeroOneZeroOrder {u : Set M} (hu : IsOpen u)
    (hDs : ContMDiffCovariantDerivativeOn F m D u) (hn : n ≤ m) :
    ContDiffOn ℝ n (A.chartZeroOneZeroOrder i (hD.formalAdjoint cov))
      ((A.chart i).target ∩ (A.chart i).symm ⁻¹' ((A.tangentHom.triv i).baseSet ∩ u)) := by
  have := A.t2Space
  have : ENat.LEInfty n := ⟨hn.trans ENat.LEInfty.out⟩
  have hU := (A.tangentHom.triv i).open_baseSet.inter hu
  have hDU := hD.contMDiffCovariantDerivativeOn_mono_of_isOpen hDs hU inter_subset_right
  refine contDiffOn_clm_apply.2 fun v ↦ ?_
  simp only [chartZeroOneZeroOrder_apply]
  refine ContDiffOn.sum fun k _ ↦ contDiffOn_const.smul ?_
  have ha := hD.contMDiffOn_formalAdjoint_of_complex_vectorBundle cov hU hDU hn
    (((A.contMDiffOn_zeroOneFrame (n := ∞) i k).mono inter_subset_left).of_le ENat.LEInfty.out)
  have hc := ((A.triv i).contMDiffOn_section_iff hU fun x hx ↦
    (A.mem_tangentHom_triv_baseSet_iff.1 hx.1).2).1 ha
  exact (hc.contDiffOn_comp_symm_of_mem_maximalAtlas
    (IsManifold.chart_mem_maximalAtlas (A.center i))).congr fun z _ ↦ A.coord_def i _ z

/-- For a globally `C^m` operator and a `C^n` fibre metric with `n ≤ m ≤ ∞`, the zeroth-order
coefficient of `D*` is `C^n` on the full chart overlap. -/
theorem contDiffOn_chartZeroOneZeroOrder_of_univ (hDs : ContMDiffCovariantDerivativeOn F m D univ)
    (hn : n ≤ m) :
    ContDiffOn ℝ n (A.chartZeroOneZeroOrder i (hD.formalAdjoint cov))
      ((A.chart i).target ∩ (A.chart i).symm ⁻¹' (A.tangentHom.triv i).baseSet) := by
  simpa only [inter_univ] using A.contDiffOn_chartZeroOneZeroOrder i hD cov isOpen_univ hDs hn

end Coefficient

/-! ### Intrinsic antilinearity on a complex curve -/

variable [IsManifold 𝓘(ℂ) ∞ M]

/-- At the points read from the base set of the trivialization of one-forms, a `(0,1)`-form reads
as the antilinear map with its value at `1`. -/
theorem coord_tangentHom_eq_antilinearOfOneL {θ : Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
    {y : ℂ} (hy : (A.chart i).symm y ∈ (A.tangentHom.triv i).baseSet)
    (hθ : (ofComplexManifold ℂ M).IsZeroOneForm (θ ((A.chart i).symm y))) :
    A.tangentHom.coord i θ y = antilinearOfOneL F (A.tangentHom.coord i θ y 1) := by
  have hy' := A.mem_tangentHom_triv_baseSet_iff.1 hy
  have hc := A.coord_tangentHom i θ y
  refine (ContinuousLinearMap.antilinearOfOneL_apply_eq_of_antilinear _ fun v ↦ ?_).symm
  rw [hc]
  exact (isZeroOneForm_iff_inCoordinates (x₀ := A.center i) (y₀ := A.center i)
    (inTangentCoordinates_ofComplexManifold hy'.1) hy'.2).1 hθ v

/-- Over the base set of the trivialization of one-forms, a `(0,1)`-form vanishes at `x` exactly
when its reading at `1` vanishes at the chart point. -/
theorem coord_tangentHom_apply_one_eq_zero_iff
    {θ : Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x} {x : M}
    (hθ : (ofComplexManifold ℂ M).IsZeroOneForm (θ x)) (hx : x ∈ (A.tangentHom.triv i).baseSet) :
    A.tangentHom.coord i θ (A.chart i x) 1 = 0 ↔ θ x = 0 := by
  have hs := (A.mem_tangentHom_triv_baseSet_iff.1 hx).1
  have hxx := (A.chart i).left_inv hs
  have hc := A.coord_tangentHom_eq_antilinearOfOneL i (hxx.symm ▸ hx) (hxx.symm ▸ hθ)
  rw [← map_eq_zero_iff (antilinearOfOneL F) ContinuousLinearMap.antilinearOfOneL_injective,
    ← hc, A.tangentHom.coord_def i θ, chart_tangentHom, hxx]
  exact Trivialization.snd_apply_eq_zero_iff ℝ _ hx

variable [FiniteDimensional ℝ F]

/-- The chart frame of `(0,1)`-forms consists of `(0,1)`-forms. -/
@[simp] theorem isZeroOneForm_zeroOneFrame (k : Fin (finrank ℝ F)) (x : M) :
    (ofComplexManifold ℂ M).IsZeroOneForm (A.zeroOneFrame i k x) := by
  by_cases hx : x ∈ (A.chart i).source ∧ x ∈ (A.triv i).baseSet
  case neg =>
    rw [A.zeroOneFrame_of_notMem i k (not_and.1 hx)]
    exact isZeroOneForm_iff.2 fun v ↦ by simp
  have hxy : (A.chart i).symm (A.chart i x) = x := (A.chart i).left_inv hx.1
  have hc := A.coord_tangentHom i (A.zeroOneFrame i k) (A.chart i x)
  rw [hxy, coord_zeroOneFrame A i k (hxy.symm ▸ hx)] at hc
  refine (isZeroOneForm_iff_inCoordinates (x₀ := A.center i) (y₀ := A.center i)
    (inTangentCoordinates_ofComplexManifold hx.1) hx.2).2 fun v ↦ ?_
  rw [← hc]
  exact ContinuousLinearMap.antilinearOfOneL_apply_I_smul _ v

/-- **A chart frame form spans the `(0,1)`-forms of a line bundle.** If `V` has complex rank one,
any single chart frame form `zeroOneFrame A i k` is a local frame, on the base set of the
trivialization of one-forms, of the bundle of `(0,1)`-forms with values in `V`. -/
theorem isSubbundleFrameOn_zeroOneFrame [∀ x, ContinuousSMul ℂ (V x)]
    (hF : finrank ℂ F = 1) {ι : Type*} [Unique ι]
    (k : Fin (finrank ℝ F)) :
    IsSubbundleFrameOn (ℂ →L[ℝ] F) ((ofComplexManifold ℂ M).zeroOneFormSubmodule (V := V))
      (fun _ : ι ↦ A.zeroOneFrame i k) (A.tangentHom.triv i).baseSet where
  continuousOn _ :=
    (A.tangentHom.triv i).continuousOn_mk_symmL (𝕜 := ℝ)
      (antilinearOfOneL F (finBasis ℝ F k))
  linearIndependent hx :=
    linearIndependent_unique_iff.2 (A.zeroOneFrame_ne_zero i k
      (A.mem_tangentHom_triv_baseSet_iff.1 hx))
  span_eq {x} hx := by
    have : FiniteDimensional ℂ F := Module.finite_of_finrank_eq_succ (n := 0) hF
    have hmem : A.zeroOneFrame i k x ∈ (ofComplexManifold ℂ M).zeroOneFormSubmodule (V := V) x :=
      ((ofComplexManifold ℂ M).mem_zeroOneFormSubmodule_iff x _).2
        (A.isZeroOneForm_zeroOneFrame i k x)
    have hdim : finrank ℂ ((ofComplexManifold ℂ M).zeroOneFormSubmodule (V := V) x) = 1 := by
      rw [(ofComplexManifold ℂ M).finrank_zeroOneFormSubmodule (F := F), hF]
      simp [Complex.finrank_real_complex]
    rw [range_const]
    exact (eq_span_singleton_of_mem_of_finrank_eq_one hdim hmem
      (A.zeroOneFrame_ne_zero i k (A.mem_tangentHom_triv_baseSet_iff.1 hx))).symm

/-- **A `(0,1)`-form in the chart frame.** At a point of the base set of the trivialization of
one-forms where `θ` is a `(0,1)`-form, `θ` is `∑ₖ rₖ eₖ`, where `eₖ` is the chart frame of
`(0,1)`-forms and `rₖ` are the coordinates, in the basis `Module.finBasis ℝ F`, of the value at `1`
of the reading of `θ` at the chart point. -/
theorem eq_sum_smul_zeroOneFrame {θ : Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x} {x : M}
    (hθ : (ofComplexManifold ℂ M).IsZeroOneForm (θ x)) (hx : x ∈ (A.tangentHom.triv i).baseSet) :
    θ x = (∑ k, (fun x' ↦ (finBasis ℝ F).coord k (A.tangentHom.coord i θ (A.chart i x') 1)) •
      A.zeroOneFrame i k) x := by
  have hx' := A.mem_tangentHom_triv_baseSet_iff.1 hx
  have hxy : (A.chart i).symm (A.chart i x) = x := (A.chart i).left_inv hx'.1
  calc θ x = (A.tangentHom.triv i).symmL ℝ x (A.tangentHom.coord i θ (A.chart i x)) :=
        (A.tangentHom.symmL_coord_chart (i := i) hx'.1 hx θ).symm
    _ = (A.tangentHom.triv i).symmL ℝ x
          (antilinearOfOneL F (A.tangentHom.coord i θ (A.chart i x) 1)) :=
        congrArg _ (coord_tangentHom_eq_antilinearOfOneL A i (hxy.symm ▸ hx) (hxy.symm ▸ hθ))
    _ = _ := by
        rw [Finset.sum_apply]
        simp only [Pi.smul_apply', zeroOneFrame_def, ← map_smul, ← map_sum, Basis.coord_apply]
        exact congrArg _ (congrArg _ ((finBasis ℝ F).sum_repr _).symm)

/-! ### The formal adjoint in a chart -/

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, ℂ) x)] [RiemannianBundle V]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) ∞ ℂ (fun x : M ↦ TangentSpace 𝓘(ℝ, ℂ) x)]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, ℂ)] [∀ x, ContinuousSMul ℂ (V x)]
  {D : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
  {j : SmoothAlmostComplexStructure 𝓘(ℝ, ℂ) M} (hD : IsRealCauchyRiemannOperator F j D)
  (cov : _root_.CovariantDerivative 𝓘(ℝ, ℂ) F V)

/-- **Leibniz expansion of `D*` in the chart frame.** Over the base set of the trivialization of
one-forms, suppose that `η` is locally a `(0,1)`-form and its reading at `1` is differentiable at
the chart point. Writing `rₖ` for its coordinates in the chart frame `eₖ`, we have
`D* η = ∑ₖ (rₖ D* eₖ - eₖ (grad rₖ))`. -/
theorem formalAdjoint_eq_sum_zeroOneFrame {η : Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
    {x : M} (hx : x ∈ (A.tangentHom.triv i).baseSet)
    (hη01 : ∀ᶠ x' in 𝓝 x, (ofComplexManifold ℂ M).IsZeroOneForm (η x'))
    (hr : DifferentiableAt ℝ (fun z ↦ A.tangentHom.coord i η z 1) (A.chart i x)) :
    hD.formalAdjoint cov η x = ∑ k,
      ((finBasis ℝ F).coord k (A.tangentHom.coord i η (A.chart i x) 1) •
          hD.formalAdjoint cov (A.zeroOneFrame i k) x -
        A.zeroOneFrame i k x (TauCeti.Manifold.mgradient 𝓘(ℝ, ℂ)
          (fun x' ↦ (finBasis ℝ F).coord k (A.tangentHom.coord i η (A.chart i x') 1)) x)) := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ M := IsManifold.restrictScalars ℝ ‹_›
  set R : Fin (finrank ℝ F) → M → ℝ :=
    fun k x' ↦ (finBasis ℝ F).coord k (A.tangentHom.coord i η (A.chart i x') 1)
  have hx' := A.mem_tangentHom_triv_baseSet_iff.1 hx
  -- The coordinates are differentiable at `x`, read through the chart.
  have hR (k : Fin (finrank ℝ F)) : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ) (R k) x := by
    have hc : DifferentiableAt ℝ (fun z ↦ (finBasis ℝ F).coord k (A.tangentHom.coord i η z 1))
        (A.chart i x) :=
      (LinearMap.toContinuousLinearMap ((finBasis ℝ F).coord k)).differentiableAt.comp _ hr
    exact hc.mdifferentiableAt.comp x
      (mdifferentiableAt_atlas (chart_mem_atlas ℂ (A.center i)) hx'.1)
  have hE (k : Fin (finrank ℝ F)) := ((A.contMDiffOn_zeroOneFrame (n := ∞) i k).contMDiffAt
    ((A.tangentHom.triv i).open_baseSet.mem_nhds hx)).mdifferentiableAt (by simp)
  have hRE (k : Fin (finrank ℝ F)) := (hR k).smul_section (hE k)
  have hev : ∀ᶠ x' in 𝓝 x, η x' = (∑ k, R k • A.zeroOneFrame i k) x' := by
    filter_upwards [hη01, (A.tangentHom.triv i).open_baseSet.mem_nhds hx] with x' h hx'
    exact A.eq_sum_smul_zeroOneFrame i h hx'
  rw [hD.formalAdjoint_congr_of_eventuallyEq cov hev,
    hD.formalAdjoint_sum cov _ fun k _ ↦ hRE k]
  exact Finset.sum_congr rfl fun k _ ↦ hD.formalAdjoint_smul cov (hR k) (hE k)

/-- **The formal adjoint in a chart** (McDuff–Salamon, Appendix C.1, `D*` as an operator of
`∂`-type). Suppose the complex structure of the atlas is orthogonal at the point read at `y`,
`η` is antilinear for that structure nearby and `r z = ηᵢ(z)(1)` is differentiable at `y`. Then

`(D* η)ᵢ(y) = Kᵢ(y) (r y) - λᵢ(y)⁻¹ (∂ₛ r(y) - i ∂ₜ r(y))`,

where `Kᵢ` is the zeroth-order term of `D*` in chart `i`
(`TauCeti.FiniteBundleAtlas.chartZeroOneZeroOrder`) and `λᵢ` the conformal factor of the metric
(`TauCeti.FiniteBundleAtlas.chartConformalFactor`). -/
theorem coord_formalAdjoint_eq
    {η : Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x} {y : ℂ}
    (hy : y ∈ (A.chart i).target ∩ (A.chart i).symm ⁻¹' (A.tangentHom.triv i).baseSet)
    (hJ : ∀ u v : TangentSpace 𝓘(ℝ, ℂ) ((A.chart i).symm y),
      ⟪ofComplexManifold ℂ M _ u, ofComplexManifold ℂ M _ v⟫ = ⟪u, v⟫)
    (hη01 : ∀ᶠ x in 𝓝 ((A.chart i).symm y), (ofComplexManifold ℂ M).IsZeroOneForm (η x))
    (hrd : DifferentiableAt ℝ (fun z ↦ A.tangentHom.coord i η z 1) y) :
    A.coord i (hD.formalAdjoint cov η) y =
      A.chartZeroOneZeroOrder i (hD.formalAdjoint cov) y (A.tangentHom.coord i η y 1) -
        (A.chartConformalFactor i y)⁻¹ •
          (fderiv ℝ (fun z ↦ A.tangentHom.coord i η z 1) y 1 -
            Complex.I • fderiv ℝ (fun z ↦ A.tangentHom.coord i η z 1) y Complex.I) := by
  set x := (A.chart i).symm y
  set r : ℂ → F := fun z ↦ A.tangentHom.coord i η z 1
  set b := finBasis ℝ F
  have hxV := (A.mem_tangentHom_triv_baseSet_iff.1 hy.2).2
  have hyx : A.chart i x = y := (A.chart i).right_inv hy.1
  -- Each term of the Leibniz expansion, read in chart `i`.
  have hterm (k : Fin (finrank ℝ F)) :
      (A.triv i).continuousLinearMapAt ℝ x
          (b.coord k (A.tangentHom.coord i η (A.chart i x) 1) •
              hD.formalAdjoint cov (A.zeroOneFrame i k) x -
            A.zeroOneFrame i k x (TauCeti.Manifold.mgradient 𝓘(ℝ, ℂ)
              (fun x' ↦ b.coord k (A.tangentHom.coord i η (A.chart i x') 1)) x)) =
        b.coord k (r y) • A.coord i (hD.formalAdjoint cov (A.zeroOneFrame i k)) y -
          (A.chartConformalFactor i y)⁻¹ •
            (b.coord k (fderiv ℝ r y 1) • b k -
              b.coord k (fderiv ℝ r y Complex.I) • Complex.I • b k) := by
    set c := LinearMap.toContinuousLinearMap (b.coord k)
    have hfd : fderiv ℝ (fun z ↦ c (r z)) y = c.comp (fderiv ℝ r y) :=
      (c.hasFDerivAt.comp y hrd.hasFDerivAt).fderiv
    have hgrad := A.continuousLinearMapAt_zeroOneFrame_mgradient i hy hJ (fun z ↦ c (r z)) k
    rw [hfd] at hgrad
    simp only [ContinuousLinearMap.comp_apply, c, LinearMap.coe_toContinuousLinearMap'] at hgrad
    have hK : (A.triv i).continuousLinearMapAt ℝ x (hD.formalAdjoint cov (A.zeroOneFrame i k) x) =
        A.coord i (hD.formalAdjoint cov (A.zeroOneFrame i k)) y :=
      (A.coord_eq_continuousLinearMapAt (i := i) hxV _).symm
    have hc : A.tangentHom.coord i η (A.chart i x) 1 = r y :=
      congrArg (fun t ↦ A.tangentHom.coord i η t 1) hyx
    rw [map_sub, map_smul, hK, hc, hgrad]
  rw [A.coord_eq_continuousLinearMapAt (i := i) hxV _,
    A.formalAdjoint_eq_sum_zeroOneFrame i hD cov hy.2 hη01 (by rwa [hyx]), map_sum,
    Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_sub_distrib, chartZeroOneZeroOrder_apply,
    ← Finset.smul_sum, Finset.sum_sub_distrib]
  simp only [b, r, Basis.coord_apply, smul_comm (_ : ℝ) Complex.I, ← Finset.smul_sum,
    (finBasis ℝ F).sum_repr]

/-! ### The adjoint equation in a chart -/

variable {η : Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}

/-- **The adjoint equation in a chart.** Suppose the complex structure of the atlas is
orthogonal at the point read at `y`, the form `η` is antilinear for that structure nearby and
`D* η = 0` at the point. If the reading `r z = ηᵢ(z)(1)` is differentiable at `y`, then

`∂ₛ r(y) - i ∂ₜ r(y) = λᵢ(y) Kᵢ(y) (r y)`,

where `λᵢ` is the conformal factor of the metric (`TauCeti.FiniteBundleAtlas.chartConformalFactor`)
and `Kᵢ` the zeroth-order term of `D*` in chart `i`
(`TauCeti.FiniteBundleAtlas.chartZeroOneZeroOrder`). -/
theorem fderiv_coord_apply_one_sub_I_smul_eq_of_formalAdjoint_eq_zero
    (i : Fin A.n) {y : ℂ}
    (hy : y ∈ (A.chart i).target ∩ (A.chart i).symm ⁻¹' (A.tangentHom.triv i).baseSet)
    (hJ : ∀ u v : TangentSpace 𝓘(ℝ, ℂ) ((A.chart i).symm y),
      ⟪ofComplexManifold ℂ M _ u, ofComplexManifold ℂ M _ v⟫ = ⟪u, v⟫)
    (hη01 : ∀ᶠ x in 𝓝 ((A.chart i).symm y), (ofComplexManifold ℂ M).IsZeroOneForm (η x))
    (hη0 : hD.formalAdjoint cov η ((A.chart i).symm y) = 0)
    (hr : DifferentiableAt ℝ (fun z ↦ A.tangentHom.coord i η z 1) y) :
    fderiv ℝ (fun z ↦ A.tangentHom.coord i η z 1) y 1 -
        Complex.I • fderiv ℝ (fun z ↦ A.tangentHom.coord i η z 1) y Complex.I =
      A.chartConformalFactor i y •
        A.chartZeroOneZeroOrder i (hD.formalAdjoint cov) y (A.tangentHom.coord i η y 1) := by
  have h := A.coord_formalAdjoint_eq i hD cov hy hJ hη01 hr
  have hx := (A.mem_tangentHom_triv_baseSet_iff.1 hy.2).2
  rw [A.coord_eq_continuousLinearMapAt (i := i) hx, hη0, map_zero, eq_comm, sub_eq_zero] at h
  rw [h, smul_inv_smul₀ (A.chartConformalFactor_pos i hy.1).ne']

/-- **The adjoint equation as a Cauchy–Riemann inequality for `∂`.** Suppose the complex
structure of the atlas is orthogonal at the point read at `y`, the form `η` is antilinear for
that structure nearby and `D* η = 0` at the point. The reading `r z = ηᵢ(z)(1)` satisfies

`‖∂r(y)‖ ≤ (λᵢ(y) ‖Kᵢ(y)‖ / 2) ‖r y‖`,

where `∂r(y)` is the complex-linear part of the real derivative of `r`, `λᵢ` the conformal factor
and `Kᵢ` the zeroth-order term of `D*` in chart `i`. This holds even when `r` is not differentiable
at `y`, since the derivative then defaults to zero. -/
theorem norm_complexLinearPartL_fderiv_coord_apply_one_le_of_formalAdjoint_eq_zero
    (i : Fin A.n) {y : ℂ}
    (hy : y ∈ (A.chart i).target ∩ (A.chart i).symm ⁻¹' (A.tangentHom.triv i).baseSet)
    (hJ : ∀ u v : TangentSpace 𝓘(ℝ, ℂ) ((A.chart i).symm y),
      ⟪ofComplexManifold ℂ M _ u, ofComplexManifold ℂ M _ v⟫ = ⟪u, v⟫)
    (hη01 : ∀ᶠ x in 𝓝 ((A.chart i).symm y), (ofComplexManifold ℂ M).IsZeroOneForm (η x))
    (hη0 : hD.formalAdjoint cov η ((A.chart i).symm y) = 0) :
    ‖ContinuousLinearMap.complexLinearPartL (fderiv ℝ (fun z ↦ A.tangentHom.coord i η z 1) y)‖ ≤
      A.chartConformalFactor i y * ‖A.chartZeroOneZeroOrder i (hD.formalAdjoint cov) y‖ / 2 *
        ‖A.tangentHom.coord i η y 1‖ := by
  have hlam : 0 < A.chartConformalFactor i y :=
    A.chartConformalFactor_pos i hy.1
  by_cases hr : DifferentiableAt ℝ (fun z ↦ A.tangentHom.coord i η z 1) y
  case neg =>
    rw [fderiv_zero_of_not_differentiableAt hr, map_zero, norm_zero]
    positivity
  set L := ContinuousLinearMap.complexLinearPartL
    (fderiv ℝ (fun z ↦ A.tangentHom.coord i η z 1) y)
  have h1 : L 1 = (2⁻¹ : ℝ) • A.chartConformalFactor i y •
      A.chartZeroOneZeroOrder i (hD.formalAdjoint cov) y (A.tangentHom.coord i η y 1) := by
    simp only [L, ContinuousLinearMap.complexLinearPartL_apply,
      ContinuousLinearMap.complexLinearPart_apply, smul_eq_mul, mul_one]
    rw [A.fderiv_coord_apply_one_sub_I_smul_eq_of_formalAdjoint_eq_zero hD cov i hy hJ hη01 hη0 hr]
  rw [L.opNorm_eq_norm_apply_of_finrank_eq_one (finrank_self ℂ) (norm_one (α := ℂ)), h1,
    norm_smul, norm_smul, Real.norm_of_nonneg hlam.le, norm_inv, Real.norm_two]
  calc 2⁻¹ * (A.chartConformalFactor i y *
          ‖A.chartZeroOneZeroOrder i (hD.formalAdjoint cov) y (A.tangentHom.coord i η y 1)‖)
      ≤ 2⁻¹ * (A.chartConformalFactor i y *
          (‖A.chartZeroOneZeroOrder i (hD.formalAdjoint cov) y‖ *
            ‖A.tangentHom.coord i η y 1‖)) := by
        gcongr
        exact ContinuousLinearMap.le_opNorm _ _
    _ = _ := by ring

end FiniteBundleAtlas

end TauCeti
