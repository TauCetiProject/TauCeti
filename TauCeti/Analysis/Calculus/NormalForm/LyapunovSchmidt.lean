/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Implicit
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.GeneralizedInverse.Core
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.Calculus.InverseFunctionTheorem

/-!
# The Lyapunov–Schmidt chart

Let `f : E → F` have strict derivative `T` at `a`, where `T` has a generalized inverse, and let `C`
and `Q` be topological complements of the kernel and of the range of `T`. The
*Lyapunov–Schmidt map*

`x ↦ pr_ker (x - a) + T̂⁻¹ (pr_range (f x - f a))`

adds the projection of `x - a` onto the kernel of `T` along `C` to the inverse of the core
isomorphism `T̂ : C ≃L range T` (`ContinuousLinearMap.HasGeneralizedInverse.coreEquiv`), applied to
the component of `f x - f a` in the range of `T` along `Q`. The second term is the generalized
inverse of `T` attached to `C` and `Q`
(`ContinuousLinearMap.HasGeneralizedInverse.generalizedInverse`) applied to `f x - f a`.

The strict derivative of the Lyapunov–Schmidt map at `a` is the identity, so when `E` is complete
the inverse function theorem makes it a chart `φ` of `E` with `φ a = 0`, the
*Lyapunov–Schmidt chart*. In these coordinates only the cokernel component of `f` is nonlinear:
the component of `f (φ.symm y) - f a` in the range of `T` is `T y`, and the kernel component of
`φ.symm y - a` is that of `y`. This is the one-sided normal form of [DR, (3.6)]. The inverse chart
is `C^n` wherever `f` is, over any nontrivially normed field and for every `n`, including the
analytic case.

Two cases are degenerate. If `T` is surjective, `f` is affine in the chart,
`f (φ.symm y) = f a + T y`. If moreover the kernel is closed complemented, Mathlib's implicit
function chart `HasStrictFDerivAt.implicitToOpenPartialHomeomorphOfComplemented` is
`x ↦ (f x, P (x - a))` for a projection `P` onto the kernel that it chooses, and for the
complement `C = ker P` the chart followed by `y ↦ (f a + T y, P y)` is that chart. If `T = 0`,
the chart is `x ↦ x - a`.

## Main definitions

* `ContinuousLinearMap.HasGeneralizedInverse.lyapunovSchmidtMap`: the Lyapunov–Schmidt map.
* `HasStrictFDerivAt.lyapunovSchmidtChart`: the Lyapunov–Schmidt chart.

## Main results

* `ContinuousLinearMap.HasGeneralizedInverse.hasStrictFDerivAt_lyapunovSchmidtMap`: the strict
  derivative of the Lyapunov–Schmidt map at `a` is the identity.
* `HasStrictFDerivAt.mem_lyapunovSchmidtChart_source`,
  `HasStrictFDerivAt.lyapunovSchmidtChart_self`: the chart is defined at `a` and sends it to `0`.
* `HasStrictFDerivAt.projectionL_range_apply_lyapunovSchmidtChart_symm`: the one-sided normal
  form, `pr_range (f (φ.symm y) - f a) = T y`.
* `HasStrictFDerivAt.projectionL_ker_lyapunovSchmidtChart_symm`:
  `pr_ker (φ.symm y - a) = pr_ker y`.
* `HasStrictFDerivAt.generalizedInverse_apply_lyapunovSchmidtChart_symm`: the generalized inverse
  attached to `C` and `Q` sends `f (φ.symm y) - f a` to the component of `y` in `C`.
* `HasStrictFDerivAt.lyapunovSchmidtChart_sub_sub_mem`,
  `HasStrictFDerivAt.lyapunovSchmidtChart_mem_ker_iff`: the chart moves `x - a` along `C`, and if
  `f x - f a` lies in the range of `T`, it sends `x` into the kernel of `T` exactly when
  `f x = f a`.
* `HasStrictFDerivAt.hasStrictFDerivAt_lyapunovSchmidtChart`,
  `HasStrictFDerivAt.hasStrictFDerivAt_lyapunovSchmidtChart_symm`,
  `HasStrictFDerivAt.hasStrictFDerivAt_comp_lyapunovSchmidtChart_symm`: the chart and its inverse
  have strict derivative the identity at `a` and at `0`, and `f ∘ φ.symm` has strict derivative
  `T` at `0`.
* `HasStrictFDerivAt.contDiffAt_lyapunovSchmidtChart_symm`,
  `HasStrictFDerivAt.contDiffOn_lyapunovSchmidtChart_symm`: the inverse chart is `C^n` wherever
  `f` is.
* `HasStrictFDerivAt.apply_lyapunovSchmidtChart_symm_of_surjective`,
  `HasStrictFDerivAt.implicitToOpenPartialHomeomorphOfComplemented_eq_comp_lyapunovSchmidtChart`:
  for surjective `T`, `f` is affine in the chart; for the complement `C = ker P`, where `P` is
  the projection that Mathlib's implicit function chart chooses, the chart is that chart up to an
  affine isomorphism.
* `HasStrictFDerivAt.coe_lyapunovSchmidtChart_of_eq_zero`: for `T = 0` the chart is `x ↦ x - a`.

## References

* T. Diez and G. Rudolph, *Normal form of equivariant maps in infinite dimensions*, Ann. Global
  Anal. Geom. (2021), doi:10.1007/s10455-021-09777-2, (3.6) and the comparison with
  Lyapunov–Schmidt reduction after Theorem 3.5.
* K.-C. Chang, *Methods in Nonlinear Analysis*, Springer Monographs in Mathematics (2005), §1.3.
-/

public section

noncomputable section

open scoped ContDiff

namespace ContinuousLinearMap.HasGeneralizedInverse

section Algebra

variable {R E F : Type*} [Ring R] [AddCommGroup E] [Module R E] [TopologicalSpace E]
  [ContinuousSub E] [AddCommGroup F] [Module R F] [TopologicalSpace F] [ContinuousSub F]
  {T : E →L[R] F} {C : Submodule R E} {Q : Submodule R F}

/-- The *Lyapunov–Schmidt map* `x ↦ pr_ker (x - a) + T̂⁻¹ (pr_range (f x - f a))` of `f` at `a`,
for the projection `pr_ker` onto the kernel of `T` along `C`, the projection `pr_range` onto the
range of `T` along `Q`, and the core isomorphism `T̂ : C ≃L range T`. The second term is the
generalized inverse of `T` attached to `C` and `Q` applied to `f x - f a`
(`ContinuousLinearMap.HasGeneralizedInverse.generalizedInverse_apply`). -/
def lyapunovSchmidtMap (f : E → F) (a : E) (hT : T.HasGeneralizedInverse)
    (hC : T.ker.IsTopCompl C) (hQ : Q.IsTopCompl T.range) (x : E) : E :=
  T.ker.projectionL C hC (x - a) + hT.generalizedInverse hC hQ (f x - f a)

/-- The Lyapunov–Schmidt map is the kernel component of `x - a` plus the generalized inverse of
`T` attached to `C` and `Q` applied to `f x - f a`. -/
theorem lyapunovSchmidtMap_apply (f : E → F) (a : E) (hT : T.HasGeneralizedInverse)
    (hC : T.ker.IsTopCompl C) (hQ : Q.IsTopCompl T.range) (x : E) :
    lyapunovSchmidtMap f a hT hC hQ x =
      T.ker.projectionL C hC (x - a) + hT.generalizedInverse hC hQ (f x - f a) := by
  rw [lyapunovSchmidtMap]

/-- `T` sends the Lyapunov–Schmidt map to the range component of `f`:
`T (lyapunovSchmidtMap f a hT hC hQ x) = pr_range (f x - f a)`. -/
@[simp]
theorem apply_lyapunovSchmidtMap (f : E → F) (a : E) (hT : T.HasGeneralizedInverse)
    (hC : T.ker.IsTopCompl C) (hQ : Q.IsTopCompl T.range) (x : E) :
    T (lyapunovSchmidtMap f a hT hC hQ x) = T.range.projectionL Q hQ.symm (f x - f a) := by
  have hker : T (T.ker.projectionL C hC (x - a)) = 0 :=
    LinearMap.mem_ker.1 (Submodule.projectionL_apply_mem hC _)
  rw [lyapunovSchmidtMap_apply, map_add, hker, zero_add, apply_generalizedInverse_apply]

/-- If `T` is surjective, `T` sends the Lyapunov–Schmidt map to `f x - f a`. -/
theorem apply_lyapunovSchmidtMap_of_surjective (f : E → F) (a : E) (hT : T.HasGeneralizedInverse)
    (hC : T.ker.IsTopCompl C) (hQ : Q.IsTopCompl T.range) (hsurj : Function.Surjective T)
    (x : E) : T (lyapunovSchmidtMap f a hT hC hQ x) = f x - f a := by
  rw [apply_lyapunovSchmidtMap, (Submodule.projectionL_eq_self_iff hQ.symm _).2
    (LinearMap.range_eq_top.2 hsurj ▸ Submodule.mem_top)]

/-- A continuous linear map that vanishes on `C` takes the same value at the Lyapunov–Schmidt map
as at `x - a`. -/
theorem apply_lyapunovSchmidtMap_of_le_ker {G : Type*} [AddCommGroup G] [Module R G]
    [TopologicalSpace G] (f : E → F) (a : E) (hT : T.HasGeneralizedInverse)
    (hC : T.ker.IsTopCompl C) (hQ : Q.IsTopCompl T.range) {L : E →L[R] G} (hL : C ≤ L.ker) (x : E) :
    L (lyapunovSchmidtMap f a hT hC hQ x) = L (x - a) := by
  have h₁ : L (hT.generalizedInverse hC hQ (f x - f a)) = 0 :=
    hL (generalizedInverse_apply_mem hT hC hQ _)
  have h₂ : L (C.projectionL T.ker hC.symm (x - a)) = 0 :=
    hL (Submodule.projectionL_apply_mem hC.symm _)
  conv_rhs => rw [← Submodule.projectionL_add_projectionL_eq_self hC (x - a)]
  rw [lyapunovSchmidtMap_apply, map_add, map_add, h₁, h₂]

/-- The kernel component of the Lyapunov–Schmidt map is that of `x - a`. -/
@[simp]
theorem projectionL_ker_lyapunovSchmidtMap (f : E → F) (a : E) (hT : T.HasGeneralizedInverse)
    (hC : T.ker.IsTopCompl C) (hQ : Q.IsTopCompl T.range) (x : E) :
    T.ker.projectionL C hC (lyapunovSchmidtMap f a hT hC hQ x) =
      T.ker.projectionL C hC (x - a) :=
  apply_lyapunovSchmidtMap_of_le_ker f a hT hC hQ (Submodule.ker_projectionL hC).ge x

/-- The Lyapunov–Schmidt map moves `x - a` along the complement `C` of the kernel of `T`. -/
theorem lyapunovSchmidtMap_sub_sub_mem (f : E → F) (a : E) (hT : T.HasGeneralizedInverse)
    (hC : T.ker.IsTopCompl C) (hQ : Q.IsTopCompl T.range) (x : E) :
    lyapunovSchmidtMap f a hT hC hQ x - (x - a) ∈ C := by
  rw [← Submodule.projectionL_apply_eq_zero_iff hC, map_sub,
    projectionL_ker_lyapunovSchmidtMap, sub_self]

/-- If `f x - f a` lies in the range of `T`, then the Lyapunov–Schmidt map sends `x` into the
kernel of `T` exactly when `f x = f a`. -/
theorem lyapunovSchmidtMap_mem_ker_iff (f : E → F) (a : E) (hT : T.HasGeneralizedInverse)
    (hC : T.ker.IsTopCompl C) (hQ : Q.IsTopCompl T.range) {x : E} (hx : f x - f a ∈ T.range) :
    lyapunovSchmidtMap f a hT hC hQ x ∈ T.ker ↔ f x = f a := by
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, apply_lyapunovSchmidtMap,
    (Submodule.projectionL_eq_self_iff hQ.symm _).2 hx, sub_eq_zero]

/-- The Lyapunov–Schmidt map sends `a` to `0`. -/
@[simp]
theorem lyapunovSchmidtMap_self (f : E → F) (a : E) (hT : T.HasGeneralizedInverse)
    (hC : T.ker.IsTopCompl C) (hQ : Q.IsTopCompl T.range) :
    lyapunovSchmidtMap f a hT hC hQ a = 0 := by
  rw [lyapunovSchmidtMap_apply, sub_self, sub_self, map_zero, map_zero, add_zero]

/-- For `T = 0`, the Lyapunov–Schmidt map is the translation `x ↦ x - a`. -/
theorem lyapunovSchmidtMap_of_eq_zero (f : E → F) (a : E) (hT : T.HasGeneralizedInverse)
    (hC : T.ker.IsTopCompl C) (hQ : Q.IsTopCompl T.range) (h₀ : T = 0) (x : E) :
    lyapunovSchmidtMap f a hT hC hQ x = x - a := by
  rw [lyapunovSchmidtMap_apply, (generalizedInverse_eq_zero_iff hT hC hQ).2 h₀, zero_apply,
    add_zero, Submodule.projectionL_eq_self_iff]
  simp [h₀]

end Algebra

section Normed

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {T : E →L[𝕜] F} {C : Submodule 𝕜 E} {Q : Submodule 𝕜 F}

/-- The strict derivative of the Lyapunov–Schmidt map at `a` is the identity. -/
theorem hasStrictFDerivAt_lyapunovSchmidtMap {f : E → F} {a : E} (hf : HasStrictFDerivAt f T a)
    (hT : T.HasGeneralizedInverse) (hC : T.ker.IsTopCompl C) (hQ : Q.IsTopCompl T.range) :
    HasStrictFDerivAt (lyapunovSchmidtMap f a hT hC hQ) (.id 𝕜 E) a := by
  have h₁ := (T.ker.projectionL C hC).hasStrictFDerivAt.comp a
    ((hasStrictFDerivAt_id a).sub_const a)
  have h₂ := (hT.generalizedInverse hC hQ).hasStrictFDerivAt.comp a (hf.sub_const (f a))
  refine ((h₁.add h₂).congr_fderiv ?_).congr_of_eventuallyEq
    (.of_forall fun x ↦ (lyapunovSchmidtMap_apply f a hT hC hQ x).symm)
  rw [comp_id, generalizedInverse_comp, Submodule.projectionL_add_projectionL_eq_id]

/-- The Lyapunov–Schmidt map is `C^n` at every point where `f` is. -/
theorem contDiffAt_lyapunovSchmidtMap {f : E → F} {a x : E} {n : ℕ∞ω}
    (hT : T.HasGeneralizedInverse) (hC : T.ker.IsTopCompl C) (hQ : Q.IsTopCompl T.range)
    (hf : ContDiffAt 𝕜 n f x) : ContDiffAt 𝕜 n (lyapunovSchmidtMap f a hT hC hQ) x := by
  have h₁ : ContDiffAt 𝕜 n (fun y ↦ T.ker.projectionL C hC (y - a)) x :=
    (T.ker.projectionL C hC).contDiff.contDiffAt.comp x (contDiffAt_id.sub contDiffAt_const)
  have h₂ : ContDiffAt 𝕜 n (fun y ↦ hT.generalizedInverse hC hQ (f y - f a)) x :=
    (hT.generalizedInverse hC hQ).contDiff.contDiffAt.comp x (hf.sub contDiffAt_const)
  exact (h₁.add h₂).congr_of_eventuallyEq
    (.of_forall fun y ↦ lyapunovSchmidtMap_apply f a hT hC hQ y)

/-- The Lyapunov–Schmidt map is `C^n` on every set on which `f` is. -/
theorem contDiffOn_lyapunovSchmidtMap {f : E → F} {a : E} {s : Set E} {n : ℕ∞ω}
    (hT : T.HasGeneralizedInverse) (hC : T.ker.IsTopCompl C) (hQ : Q.IsTopCompl T.range)
    (hf : ContDiffOn 𝕜 n f s) : ContDiffOn 𝕜 n (lyapunovSchmidtMap f a hT hC hQ) s := by
  have h₁ : ContDiffOn 𝕜 n (fun y ↦ T.ker.projectionL C hC (y - a)) s :=
    (T.ker.projectionL C hC).contDiff.comp_contDiffOn (contDiffOn_id.sub contDiffOn_const)
  have h₂ : ContDiffOn 𝕜 n (fun y ↦ hT.generalizedInverse hC hQ (f y - f a)) s :=
    (hT.generalizedInverse hC hQ).contDiff.comp_contDiffOn (hf.sub contDiffOn_const)
  exact (h₁.add h₂).congr fun y _ ↦ lyapunovSchmidtMap_apply f a hT hC hQ y

end Normed

end ContinuousLinearMap.HasGeneralizedInverse

namespace HasStrictFDerivAt

open ContinuousLinearMap ContinuousLinearMap.HasGeneralizedInverse

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {T : E →L[𝕜] F} {C : Submodule 𝕜 E} {Q : Submodule 𝕜 F} [CompleteSpace E] {f : E → F} {a : E}

/-- The *Lyapunov–Schmidt chart* of `f` at `a`: the local homeomorphism of `E` given by the
inverse function theorem for the Lyapunov–Schmidt map, whose strict derivative at `a` is the
identity. -/
def lyapunovSchmidtChart (hf : HasStrictFDerivAt f T a) (hT : T.HasGeneralizedInverse)
    (hC : T.ker.IsTopCompl C) (hQ : Q.IsTopCompl T.range) : OpenPartialHomeomorph E E :=
  HasStrictFDerivAt.toOpenPartialHomeomorph (lyapunovSchmidtMap f a hT hC hQ)
    (f' := ContinuousLinearEquiv.refl 𝕜 E) (a := a)
    (by simpa using hasStrictFDerivAt_lyapunovSchmidtMap hf hT hC hQ)

variable (hf : HasStrictFDerivAt f T a) (hT : T.HasGeneralizedInverse)
  (hC : T.ker.IsTopCompl C) (hQ : Q.IsTopCompl T.range)

/-- The Lyapunov–Schmidt chart is the local homeomorphism of the inverse function theorem for the
Lyapunov–Schmidt map. -/
theorem lyapunovSchmidtChart_def :
    hf.lyapunovSchmidtChart hT hC hQ =
      HasStrictFDerivAt.toOpenPartialHomeomorph (lyapunovSchmidtMap f a hT hC hQ)
        (f' := ContinuousLinearEquiv.refl 𝕜 E) (a := a)
        (by simpa using hasStrictFDerivAt_lyapunovSchmidtMap hf hT hC hQ) := by
  rw [lyapunovSchmidtChart]

/-- The forward map of the Lyapunov–Schmidt chart is the Lyapunov–Schmidt map. -/
@[simp]
theorem coe_lyapunovSchmidtChart :
    ⇑(hf.lyapunovSchmidtChart hT hC hQ) = lyapunovSchmidtMap f a hT hC hQ := by
  rw [lyapunovSchmidtChart_def, toOpenPartialHomeomorph_coe]

/-- The Lyapunov–Schmidt chart is defined at `a`. -/
theorem mem_lyapunovSchmidtChart_source : a ∈ (hf.lyapunovSchmidtChart hT hC hQ).source := by
  rw [lyapunovSchmidtChart_def]
  exact HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source _

/-- The Lyapunov–Schmidt chart sends `a` to `0`. -/
theorem lyapunovSchmidtChart_self : hf.lyapunovSchmidtChart hT hC hQ a = 0 := by
  rw [coe_lyapunovSchmidtChart, lyapunovSchmidtMap_self]

/-- The Lyapunov–Schmidt chart moves `x - a` along the complement `C` of the kernel of `T`. -/
theorem lyapunovSchmidtChart_sub_sub_mem (x : E) :
    hf.lyapunovSchmidtChart hT hC hQ x - (x - a) ∈ C := by
  rw [coe_lyapunovSchmidtChart]
  exact lyapunovSchmidtMap_sub_sub_mem f a hT hC hQ x

/-- **The chart straightens the fibre.** If `f x - f a` lies in the range of `T`, then the
Lyapunov–Schmidt chart sends `x` into the kernel of `T` exactly when `f x = f a`. So, when `f` takes
its values in `f a + range T`, the chart carries the fibre `f⁻¹ (f a)` into the kernel of `T`. -/
theorem lyapunovSchmidtChart_mem_ker_iff {x : E} (hx : f x - f a ∈ T.range) :
    hf.lyapunovSchmidtChart hT hC hQ x ∈ T.ker ↔ f x = f a := by
  rw [coe_lyapunovSchmidtChart]
  exact lyapunovSchmidtMap_mem_ker_iff f a hT hC hQ hx

/-- `0` lies in the target of the Lyapunov–Schmidt chart. -/
theorem zero_mem_lyapunovSchmidtChart_target :
    0 ∈ (hf.lyapunovSchmidtChart hT hC hQ).target := by
  rw [← lyapunovSchmidtChart_self hf hT hC hQ]
  exact (hf.lyapunovSchmidtChart hT hC hQ).map_source (mem_lyapunovSchmidtChart_source hf hT hC hQ)

/-- The inverse of the Lyapunov–Schmidt chart sends `0` to `a`. -/
@[simp]
theorem lyapunovSchmidtChart_symm_zero : (hf.lyapunovSchmidtChart hT hC hQ).symm 0 = a := by
  rw [← lyapunovSchmidtChart_self hf hT hC hQ]
  exact (hf.lyapunovSchmidtChart hT hC hQ).left_inv (mem_lyapunovSchmidtChart_source hf hT hC hQ)

/-- **One-sided normal form.** In the Lyapunov–Schmidt chart, the component of `f` in the range of
`T` along `Q` is linear: `pr_range (f (φ.symm y) - f a) = T y` for every `y` in the target of the
chart `φ`. -/
theorem projectionL_range_apply_lyapunovSchmidtChart_symm {y : E}
    (hy : y ∈ (hf.lyapunovSchmidtChart hT hC hQ).target) :
    T.range.projectionL Q hQ.symm (f ((hf.lyapunovSchmidtChart hT hC hQ).symm y) - f a) = T y := by
  conv_rhs => rw [← (hf.lyapunovSchmidtChart hT hC hQ).right_inv hy]
  rw [coe_lyapunovSchmidtChart, apply_lyapunovSchmidtMap]

/-- In the Lyapunov–Schmidt chart, the kernel component of `φ.symm y - a` is that of `y`. -/
theorem projectionL_ker_lyapunovSchmidtChart_symm {y : E}
    (hy : y ∈ (hf.lyapunovSchmidtChart hT hC hQ).target) :
    T.ker.projectionL C hC ((hf.lyapunovSchmidtChart hT hC hQ).symm y - a) =
      T.ker.projectionL C hC y := by
  conv_rhs => rw [← (hf.lyapunovSchmidtChart hT hC hQ).right_inv hy]
  rw [coe_lyapunovSchmidtChart, projectionL_ker_lyapunovSchmidtMap]

/-- In the Lyapunov–Schmidt chart, the generalized inverse attached to `C` and `Q` sends
`f (φ.symm y) - f a` to the component of `y` in `C` along the kernel of `T`, for every `y` in the
target of the chart `φ`. -/
theorem generalizedInverse_apply_lyapunovSchmidtChart_symm {y : E}
    (hy : y ∈ (hf.lyapunovSchmidtChart hT hC hQ).target) :
    hT.generalizedInverse hC hQ (f ((hf.lyapunovSchmidtChart hT hC hQ).symm y) - f a) =
      C.projectionL T.ker hC.symm y := by
  conv_rhs => rw [← (hf.lyapunovSchmidtChart hT hC hQ).right_inv hy]
  rw [coe_lyapunovSchmidtChart, lyapunovSchmidtMap_apply, map_add,
    Submodule.projectionL_apply_eq_zero_of_mem_right hC.symm
      (Submodule.projectionL_apply_mem hC _),
    zero_add, (Submodule.projectionL_eq_self_iff hC.symm _).2
      (generalizedInverse_apply_mem hT hC hQ _)]

/-- The strict derivative of the Lyapunov–Schmidt chart at `a` is the identity. -/
theorem hasStrictFDerivAt_lyapunovSchmidtChart :
    HasStrictFDerivAt (hf.lyapunovSchmidtChart hT hC hQ) (.id 𝕜 E) a := by
  rw [coe_lyapunovSchmidtChart]
  exact hasStrictFDerivAt_lyapunovSchmidtMap hf hT hC hQ

/-- The strict derivative of the inverse of the Lyapunov–Schmidt chart at `0` is the identity. -/
theorem hasStrictFDerivAt_lyapunovSchmidtChart_symm :
    HasStrictFDerivAt (hf.lyapunovSchmidtChart hT hC hQ).symm (.id 𝕜 E) 0 := by
  have h := HasStrictFDerivAt.to_localInverse (f' := ContinuousLinearEquiv.refl 𝕜 E)
    (by simpa using hasStrictFDerivAt_lyapunovSchmidtMap hf hT hC hQ)
  rwa [localInverse_def, ← lyapunovSchmidtChart_def, lyapunovSchmidtMap_self,
    ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.coe_refl] at h

/-- In the Lyapunov–Schmidt chart, `f` has strict derivative `T` at `0`. -/
theorem hasStrictFDerivAt_comp_lyapunovSchmidtChart_symm :
    HasStrictFDerivAt (f ∘ (hf.lyapunovSchmidtChart hT hC hQ).symm) T 0 := by
  have h : HasStrictFDerivAt f T ((hf.lyapunovSchmidtChart hT hC hQ).symm 0) := by
    rw [lyapunovSchmidtChart_symm_zero]
    exact hf
  have h' := h.comp 0 (hasStrictFDerivAt_lyapunovSchmidtChart_symm hf hT hC hQ)
  rwa [ContinuousLinearMap.comp_id] at h'

/-- The inverse of the Lyapunov–Schmidt chart is `C^n` at every point `y` of its target such that
`f` is `C^n` at the preimage of `y`. -/
theorem contDiffAt_lyapunovSchmidtChart_symm {n : ℕ∞ω} {y : E}
    (hy : y ∈ (hf.lyapunovSchmidtChart hT hC hQ).target)
    (hcont : ContDiffAt 𝕜 n f ((hf.lyapunovSchmidtChart hT hC hQ).symm y)) :
    ContDiffAt 𝕜 n (hf.lyapunovSchmidtChart hT hC hQ).symm y := by
  rw [lyapunovSchmidtChart_def] at hy hcont ⊢
  exact HasStrictFDerivAt.contDiffAt_toOpenPartialHomeomorph_symm _ hy
    (contDiffAt_lyapunovSchmidtMap hT hC hQ hcont)

/-- The inverse of the Lyapunov–Schmidt chart is `C^n` on its target if `f` is `C^n` on the source
of the chart. -/
theorem contDiffOn_lyapunovSchmidtChart_symm {n : ℕ∞ω}
    (hcont : ContDiffOn 𝕜 n f (hf.lyapunovSchmidtChart hT hC hQ).source) :
    ContDiffOn 𝕜 n (hf.lyapunovSchmidtChart hT hC hQ).symm
      (hf.lyapunovSchmidtChart hT hC hQ).target := by
  rw [lyapunovSchmidtChart_def] at hcont ⊢
  exact HasStrictFDerivAt.contDiffOn_toOpenPartialHomeomorph_symm _
    (contDiffOn_lyapunovSchmidtMap hT hC hQ hcont)

/-- If `T` is surjective, `f` is affine in the Lyapunov–Schmidt chart:
`f (φ.symm y) = f a + T y` for every `y` in the target of the chart `φ`. -/
theorem apply_lyapunovSchmidtChart_symm_of_surjective (hsurj : Function.Surjective T) {y : E}
    (hy : y ∈ (hf.lyapunovSchmidtChart hT hC hQ).target) :
    f ((hf.lyapunovSchmidtChart hT hC hQ).symm y) = f a + T y := by
  conv_rhs => rw [← (hf.lyapunovSchmidtChart hT hC hQ).right_inv hy]
  rw [coe_lyapunovSchmidtChart, apply_lyapunovSchmidtMap_of_surjective f a hT hC hQ hsurj,
    add_sub_cancel]

/-- If `T` is surjective and its kernel has a closed complement, Mathlib's implicit function chart
`x ↦ (f x, P (x - a))`, for the projection `P` onto the kernel that it chooses, is the
Lyapunov–Schmidt chart for the complement `C = ker P`, followed by `y ↦ (f a + T y, P y)`. -/
theorem implicitToOpenPartialHomeomorphOfComplemented_eq_comp_lyapunovSchmidtChart
    [CompleteSpace F] (hrange : T.range = ⊤) (hker : T.ker.ClosedComplemented) :
    ⇑(hf.implicitToOpenPartialHomeomorphOfComplemented f T hrange hker) =
      (fun y ↦ (f a + T y, Classical.choose hker y)) ∘
        hf.lyapunovSchmidtChart hT (isTopCompl_of_proj (Classical.choose_spec hker)) hQ := by
  ext x : 1
  rw [implicitToOpenPartialHomeomorphOfComplemented_apply, Function.comp_apply,
    coe_lyapunovSchmidtChart,
    apply_lyapunovSchmidtMap_of_surjective _ _ _ _ _ (LinearMap.range_eq_top.1 hrange),
    add_sub_cancel, apply_lyapunovSchmidtMap_of_le_ker _ _ _ _ _ le_rfl]

/-- If `T = 0`, the Lyapunov–Schmidt chart is the translation `x ↦ x - a`. -/
theorem coe_lyapunovSchmidtChart_of_eq_zero (h₀ : T = 0) :
    ⇑(hf.lyapunovSchmidtChart hT hC hQ) = fun x ↦ x - a := by
  ext x
  rw [coe_lyapunovSchmidtChart, lyapunovSchmidtMap_of_eq_zero f a hT hC hQ h₀]

end HasStrictFDerivAt
