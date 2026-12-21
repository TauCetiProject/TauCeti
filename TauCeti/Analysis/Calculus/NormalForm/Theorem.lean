/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.Analysis.Calculus.NormalForm.Abstract
public import TauCeti.Analysis.Calculus.NormalForm.LyapunovSchmidt
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Topology.Algebra.Module.Complement

/-!
# The normal form theorem on Banach spaces

Let `f : E → F` be `C^n` on an open set `U ∋ a`, where `E` is complete, and let its derivative
`T` at `a` have a generalized inverse. For topological complements `C` of the kernel and `Q` of
the range of `T`, the normal form theorem of Diez and Rudolph says that in suitable `C^n` charts
centred at `a` and `f a`, with derivative the identity there, `f` is an abstract normal form
(`TauCeti.AbstractNormalForm`) with linear part `T`, coimage `C` and cokernel `Q`: it reads
`y ↦ T y + s y`, where the singular part `s` takes values in `Q`, vanishes on `C` and has
derivative `0` at `0`.

The source chart is the Lyapunov–Schmidt chart `φ` (`HasStrictFDerivAt.lyapunovSchmidtChart`), in
which the component of `f` in the range of `T` along `Q` is already linear. The target chart
straightens the cokernel component. Write `S` for the generalized inverse of `T` attached to `C`
and `Q`, `pr_Q` for the projection onto `Q` along the range of `T`, and
`g y = f (φ.symm y) - f a`. The target chart is

`ρ z = w - pr_Q (g (S w))`, where `w = z - f a`.

It is a *shear along `Q`* (`ContinuousLinearMap.HasGeneralizedInverse.shear`): since `S` vanishes
on `Q`, `S w` does not change under the shear, so its inverse is the explicit map
`w ↦ f a + w + pr_Q (g (S w))`, and no inverse function theorem is needed for it. Since
`S (g y) = pr_C y`, the projection of `y` onto `C` along the kernel, the map `f` reads
`ρ (f (φ.symm y)) = T y + s y` in these charts, with singular part
`s y = pr_Q (f (φ.symm y) - f (φ.symm (pr_C y)))`.

The construction works over any nontrivially normed field, for a map with strict derivative `T`
at `a` (`HasStrictFDerivAt.exists_normalForm`), and for every smoothness degree `n`, including the
analytic case. Over `ℝ` or `ℂ`, a `C^n` map with `1 ≤ n` has a strict derivative, which gives the
theorem for `T` the derivative of `f` at `a` (`ContDiffOn.exists_normalForm`).

The target chart cannot be the identity in general: for `x ↦ (x, x²)` on `ℝ`, the cokernel
component of `f ∘ φ.symm` does not vanish on the coimage `ℝ`. This is the difference with the
versions of Abraham–Marsden–Ratiu and Margalef-Roig–Outerelo Domínguez, which keep the target
chart fixed and do not give a singular part vanishing on the coimage [DR, Remarks 3.6 (1)].

## Main definitions

* `ContinuousLinearMap.HasGeneralizedInverse.shear`: the shear `w ↦ w - pr_Q (g (S w))` along `Q`
  of a map `g`, a bijection of `F` with inverse `w ↦ w + pr_Q (g (S w))`.
* `HasStrictFDerivAt.normalFormTargetChart`: the target chart `ρ` of the normal form.
* `HasStrictFDerivAt.normalFormSingular`: the singular part
  `y ↦ pr_Q (f (φ.symm y) - f (φ.symm (pr_C y)))`.
* `HasStrictFDerivAt.abstractNormalForm`: the abstract normal form `y ↦ T y + s y` of `f` in these
  charts.

## Main results

* `HasStrictFDerivAt.normalFormTargetChart_symm_apply`: the explicit inverse of the target chart.
* `HasStrictFDerivAt.hasStrictFDerivAt_normalFormTargetChart`,
  `HasStrictFDerivAt.hasStrictFDerivAt_normalFormTargetChart_symm`: the strict derivatives of the
  target chart at `f a` and of its inverse at `0` are the identity.
* `HasStrictFDerivAt.normalFormTargetChart_apply_lyapunovSchmidtChart_symm`: in the two charts,
  `f` reads `y ↦ T y + s y`.
* `HasStrictFDerivAt.exists_normalForm`: the normal form theorem for a map with a strict
  derivative, over any nontrivially normed field.
* `ContDiffOn.exists_normalForm`: the normal form theorem for a `C^n` map, `1 ≤ n`, over `ℝ` or
  `ℂ`.

## References

* T. Diez and G. Rudolph, *Normal form of equivariant maps in infinite dimensions*, Ann. Global
  Anal. Geom. (2021), doi:10.1007/s10455-021-09777-2, Theorem 3.5 and its proof, Remarks 3.6.
* J. E. Marsden, T. Ratiu and R. Abraham, *Manifolds, Tensor Analysis, and Applications*, 3rd ed.,
  Applied Mathematical Sciences, Springer (2002), Theorem 2.5.14.
* J. Margalef-Roig and E. Outerelo Domínguez, *Differential Topology*, North-Holland Mathematics
  Studies (1992), Theorem 5.1.8.
-/

public section

noncomputable section

open Function Set Filter Topology
open scoped Manifold

namespace ContinuousLinearMap.HasGeneralizedInverse

section Algebra

variable {R E F : Type*} [Ring R] [AddCommGroup E] [Module R E] [TopologicalSpace E]
  [ContinuousSub E] [AddCommGroup F] [Module R F] [TopologicalSpace F] [ContinuousSub F]
  {T : E →L[R] F} {C : Submodule R E} {Q : Submodule R F}
  (hT : T.HasGeneralizedInverse) (hC : T.ker.IsTopCompl C) (hQ : Q.IsTopCompl T.range)

/-- The *shear along `Q`* of a map `g : E → F`: the bijection `w ↦ w - pr_Q (g (S w))` of `F`,
where `S` is the generalized inverse of `T` attached to `C` and `Q` and `pr_Q` is the projection
onto `Q` along the range of `T`. Its inverse is `w ↦ w + pr_Q (g (S w))`
(`ContinuousLinearMap.HasGeneralizedInverse.shear_symm_apply`), because `S` vanishes on `Q` and so
takes the same value at `w` and at its image
(`ContinuousLinearMap.HasGeneralizedInverse.generalizedInverse_shear`). -/
def shear (g : E → F) : F ≃ F where
  toFun w := w - Q.projectionL T.range hQ (g (hT.generalizedInverse hC hQ w))
  invFun w := w + Q.projectionL T.range hQ (g (hT.generalizedInverse hC hQ w))
  left_inv w := by
    dsimp only
    rw [map_sub, generalizedInverse_apply_eq_zero_of_mem hT hC hQ
      (Submodule.projectionL_apply_mem hQ _), sub_zero, sub_add_cancel]
  right_inv w := by
    dsimp only
    rw [map_add, generalizedInverse_apply_eq_zero_of_mem hT hC hQ
      (Submodule.projectionL_apply_mem hQ _), add_zero, add_sub_cancel_right]

theorem shear_apply (g : E → F) (w : F) :
    hT.shear hC hQ g w = w - Q.projectionL T.range hQ (g (hT.generalizedInverse hC hQ w)) :=
  (rfl)

theorem shear_symm_apply (g : E → F) (w : F) :
    (hT.shear hC hQ g).symm w = w + Q.projectionL T.range hQ (g (hT.generalizedInverse hC hQ w)) :=
  (rfl)

/-- The generalized inverse attached to `C` and `Q` is invariant under the shear along `Q`. -/
@[simp]
theorem generalizedInverse_shear (g : E → F) (w : F) :
    hT.generalizedInverse hC hQ (hT.shear hC hQ g w) = hT.generalizedInverse hC hQ w := by
  rw [shear_apply, map_sub, generalizedInverse_apply_eq_zero_of_mem hT hC hQ
    (Submodule.projectionL_apply_mem hQ _), sub_zero]

/-- The generalized inverse attached to `C` and `Q` is invariant under the inverse of the shear
along `Q`. -/
@[simp]
theorem generalizedInverse_shear_symm (g : E → F) (w : F) :
    hT.generalizedInverse hC hQ ((hT.shear hC hQ g).symm w) = hT.generalizedInverse hC hQ w := by
  rw [shear_symm_apply, map_add, generalizedInverse_apply_eq_zero_of_mem hT hC hQ
    (Submodule.projectionL_apply_mem hQ _), add_zero]

/-- The shear along `Q` of a map `g` that is continuous on `V` is continuous on the preimage of
`V` under the generalized inverse. -/
theorem continuousOn_shear {g : E → F} {V : Set E} (hg : ContinuousOn g V) :
    ContinuousOn (hT.shear hC hQ g) (hT.generalizedInverse hC hQ ⁻¹' V) := by
  refine (continuousOn_id.sub ((Q.projectionL T.range hQ).continuous.comp_continuousOn
    (hg.comp (hT.generalizedInverse hC hQ).continuous.continuousOn (mapsTo_preimage _ _)))).congr
    fun w _ ↦ ?_
  simp only [shear_apply, Pi.sub_apply, id_eq, Function.comp_apply]

/-- The inverse of the shear along `Q` of a map `g` that is continuous on `V` is continuous on the
preimage of `V` under the generalized inverse. -/
theorem continuousOn_shear_symm {g : E → F} {V : Set E} (hg : ContinuousOn g V) :
    ContinuousOn (hT.shear hC hQ g).symm (hT.generalizedInverse hC hQ ⁻¹' V) := by
  -- `w + p` is written as `w - (0 - p)`, so that `ContinuousSub F` suffices without
  -- `ContinuousAdd F`.
  refine (continuousOn_id.sub (continuousOn_const (c := (0 : F)).sub
    ((Q.projectionL T.range hQ).continuous.comp_continuousOn (hg.comp
      (hT.generalizedInverse hC hQ).continuous.continuousOn (mapsTo_preimage _ _))))).congr
    fun w _ ↦ ?_
  simp only [shear_symm_apply, Pi.sub_apply, id_eq, Function.comp_apply, zero_sub,
    sub_neg_eq_add]

end Algebra

section Normed

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {T : E →L[𝕜] F} {C : Submodule 𝕜 E} {Q : Submodule 𝕜 F}
  (hT : T.HasGeneralizedInverse) (hC : T.ker.IsTopCompl C) (hQ : Q.IsTopCompl T.range)
  {g : E → F}

/-- The shear along `Q` of a map `g` is `C^n` at every point `w` such that `g` is `C^n` at the
image of `w` under the generalized inverse. -/
theorem contDiffAt_shear {n : WithTop ℕ∞} {w : F}
    (hg : ContDiffAt 𝕜 n g (hT.generalizedInverse hC hQ w)) :
    ContDiffAt 𝕜 n (hT.shear hC hQ g) w := by
  refine (contDiffAt_id.sub ((Q.projectionL T.range hQ).contDiff.contDiffAt.comp w
    (hg.comp w (hT.generalizedInverse hC hQ).contDiff.contDiffAt))).congr_of_eventuallyEq
    (.of_forall fun w ↦ ?_)
  simp only [shear_apply, id_eq, Function.comp_apply]

/-- The inverse of the shear along `Q` of a map `g` is `C^n` at every point `w` such that `g` is
`C^n` at the image of `w` under the generalized inverse. -/
theorem contDiffAt_shear_symm {n : WithTop ℕ∞} {w : F}
    (hg : ContDiffAt 𝕜 n g (hT.generalizedInverse hC hQ w)) :
    ContDiffAt 𝕜 n (hT.shear hC hQ g).symm w := by
  refine (contDiffAt_id.add ((Q.projectionL T.range hQ).contDiff.contDiffAt.comp w
    (hg.comp w (hT.generalizedInverse hC hQ).contDiff.contDiffAt))).congr_of_eventuallyEq
    (.of_forall fun w ↦ ?_)
  simp only [shear_symm_apply, id_eq, Function.comp_apply]

/-- If `g` has strict derivative `G` at the image of `w` under the generalized inverse `S`, the
shear along `Q` of `g` has strict derivative `1 - pr_Q ∘ G ∘ S` at `w`. -/
theorem hasStrictFDerivAt_shear {G : E →L[𝕜] F} {w : F}
    (hg : HasStrictFDerivAt g G (hT.generalizedInverse hC hQ w)) :
    HasStrictFDerivAt (hT.shear hC hQ g)
      (.id 𝕜 F - Q.projectionL T.range hQ ∘L G ∘L hT.generalizedInverse hC hQ) w := by
  refine ((hasStrictFDerivAt_id w).sub ((Q.projectionL T.range hQ).hasStrictFDerivAt.comp w
    (hg.comp w (hT.generalizedInverse hC hQ).hasStrictFDerivAt))).congr_of_eventuallyEq
    (.of_forall fun w ↦ ?_)
  simp only [shear_apply, Pi.sub_apply, id_eq]

/-- If `g` has strict derivative `G` at the image of `w` under the generalized inverse `S`, the
inverse of the shear along `Q` of `g` has strict derivative `1 + pr_Q ∘ G ∘ S` at `w`. -/
theorem hasStrictFDerivAt_shear_symm {G : E →L[𝕜] F} {w : F}
    (hg : HasStrictFDerivAt g G (hT.generalizedInverse hC hQ w)) :
    HasStrictFDerivAt (hT.shear hC hQ g).symm
      (.id 𝕜 F + Q.projectionL T.range hQ ∘L G ∘L hT.generalizedInverse hC hQ) w := by
  refine ((hasStrictFDerivAt_id w).add ((Q.projectionL T.range hQ).hasStrictFDerivAt.comp w
    (hg.comp w (hT.generalizedInverse hC hQ).hasStrictFDerivAt))).congr_of_eventuallyEq
    (.of_forall fun w ↦ ?_)
  simp only [shear_symm_apply, Pi.add_apply, id_eq]

end Normed

end ContinuousLinearMap.HasGeneralizedInverse

namespace HasStrictFDerivAt

open ContinuousLinearMap ContinuousLinearMap.HasGeneralizedInverse

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {T : E →L[𝕜] F} {C : Submodule 𝕜 E} {Q : Submodule 𝕜 F} [CompleteSpace E] {f : E → F} {a : E}
  (hf : HasStrictFDerivAt f T a) (hT : T.HasGeneralizedInverse)
  (hC : T.ker.IsTopCompl C) (hQ : Q.IsTopCompl T.range) {U : Set E}

/-! ### The target chart -/

section TargetChart

/-- `y ↦ f (φ.symm y) - f a` is continuous on the points of the target of the Lyapunov–Schmidt
chart `φ` that `φ.symm` sends into a set on which `f` is continuous. -/
private theorem continuousOn_sub_lyapunovSchmidtChart_symm (hfU : ContinuousOn f U) :
    ContinuousOn (fun y ↦ f ((hf.lyapunovSchmidtChart hT hC hQ).symm y) - f a)
      ((hf.lyapunovSchmidtChart hT hC hQ).target ∩
        (hf.lyapunovSchmidtChart hT hC hQ).symm ⁻¹' U) :=
  (hfU.comp ((hf.lyapunovSchmidtChart hT hC hQ).continuousOn_symm.mono inter_subset_left)
    fun _ hy ↦ hy.2).sub continuousOn_const

/-- `y ↦ f (φ.symm y) - f a` has strict derivative `T` at `0`, where `φ` is the Lyapunov–Schmidt
chart. -/
private theorem hasStrictFDerivAt_sub_lyapunovSchmidtChart_symm :
    HasStrictFDerivAt (fun y ↦ f ((hf.lyapunovSchmidtChart hT hC hQ).symm y) - f a) T 0 :=
  (hasStrictFDerivAt_comp_lyapunovSchmidtChart_symm hf hT hC hQ).sub_const (f a)

variable (hU : IsOpen U) (hfU : ContinuousOn f U)

/-- The *target chart* of the normal form of `f` at `a`, for `f` continuous on the open set `U`:
the shear along `Q` of `g y = f (φ.symm y) - f a`, after the translation `z ↦ z - f a`, that is
`z ↦ w - pr_Q (g (S w))` with `w = z - f a`
(`HasStrictFDerivAt.normalFormTargetChart_apply`). Here `φ` is the Lyapunov–Schmidt chart, `S` the
generalized inverse of `T` attached to `C` and `Q`, and `pr_Q` the projection onto `Q` along the
range of `T`. Its target consists of the points `w` such that `S w` lies in the target of `φ` and
is sent into `U` by `φ.symm`, and its source is the translate of the target by `f a`. -/
def normalFormTargetChart : OpenPartialHomeomorph F F where
  toFun z :=
    hT.shear hC hQ (fun y ↦ f ((hf.lyapunovSchmidtChart hT hC hQ).symm y) - f a) (z - f a)
  invFun w :=
    f a + (hT.shear hC hQ (fun y ↦ f ((hf.lyapunovSchmidtChart hT hC hQ).symm y) - f a)).symm w
  source := (· - f a) ⁻¹' (hT.generalizedInverse hC hQ ⁻¹'
    ((hf.lyapunovSchmidtChart hT hC hQ).target ∩ (hf.lyapunovSchmidtChart hT hC hQ).symm ⁻¹' U))
  target := hT.generalizedInverse hC hQ ⁻¹'
    ((hf.lyapunovSchmidtChart hT hC hQ).target ∩ (hf.lyapunovSchmidtChart hT hC hQ).symm ⁻¹' U)
  map_source' z hz := by
    rwa [mem_preimage, generalizedInverse_shear]
  map_target' w hw := by
    rwa [mem_preimage, mem_preimage, add_sub_cancel_left, generalizedInverse_shear_symm]
  left_inv' z _ := by
    rw [Equiv.symm_apply_apply, add_sub_cancel]
  right_inv' w _ := by
    rw [add_sub_cancel_left, Equiv.apply_symm_apply]
  open_source :=
    (((hf.lyapunovSchmidtChart hT hC hQ).isOpen_inter_preimage_symm hU).preimage
      (hT.generalizedInverse hC hQ).continuous).preimage (continuous_sub_right (f a))
  open_target :=
    ((hf.lyapunovSchmidtChart hT hC hQ).isOpen_inter_preimage_symm hU).preimage
      (hT.generalizedInverse hC hQ).continuous
  continuousOn_toFun :=
    (continuousOn_shear hT hC hQ (continuousOn_sub_lyapunovSchmidtChart_symm hf hT hC hQ hfU)).comp
      (continuous_sub_right (f a)).continuousOn (mapsTo_preimage _ _)
  continuousOn_invFun := continuousOn_const.add
    (continuousOn_shear_symm hT hC hQ (continuousOn_sub_lyapunovSchmidtChart_symm hf hT hC hQ hfU))

/-- The target chart of the normal form is the shear along `Q` of
`y ↦ f (φ.symm y) - f a`, after the translation `z ↦ z - f a`. -/
theorem coe_normalFormTargetChart :
    ⇑(hf.normalFormTargetChart hT hC hQ hU hfU) = fun z ↦
      hT.shear hC hQ (fun y ↦ f ((hf.lyapunovSchmidtChart hT hC hQ).symm y) - f a) (z - f a) :=
  (rfl)

/-- The target chart of the normal form is `z ↦ w - pr_Q (f (φ.symm (S w)) - f a)` with
`w = z - f a`. -/
theorem normalFormTargetChart_apply (z : F) :
    hf.normalFormTargetChart hT hC hQ hU hfU z = z - f a - Q.projectionL T.range hQ
      (f ((hf.lyapunovSchmidtChart hT hC hQ).symm (hT.generalizedInverse hC hQ (z - f a))) - f a) :=
  by simp only [coe_normalFormTargetChart, shear_apply]

/-- The inverse of the target chart of the normal form is the translation `w ↦ f a + w` after the
inverse of the shear along `Q` of `y ↦ f (φ.symm y) - f a`. -/
theorem coe_normalFormTargetChart_symm :
    ⇑(hf.normalFormTargetChart hT hC hQ hU hfU).symm = fun w ↦
      f a + (hT.shear hC hQ (fun y ↦ f ((hf.lyapunovSchmidtChart hT hC hQ).symm y) - f a)).symm w :=
  (rfl)

/-- The inverse of the target chart of the normal form is the explicit map
`w ↦ f a + w + pr_Q (f (φ.symm (S w)) - f a)`. -/
theorem normalFormTargetChart_symm_apply (w : F) :
    (hf.normalFormTargetChart hT hC hQ hU hfU).symm w = f a + w + Q.projectionL T.range hQ
      (f ((hf.lyapunovSchmidtChart hT hC hQ).symm (hT.generalizedInverse hC hQ w)) - f a) := by
  simp only [coe_normalFormTargetChart_symm, shear_symm_apply, add_assoc]

/-- The source of the target chart of the normal form consists of the points `z` such that
`S (z - f a)` lies in the target of the Lyapunov–Schmidt chart `φ` and is sent into `U` by
`φ.symm`. -/
theorem normalFormTargetChart_source :
    (hf.normalFormTargetChart hT hC hQ hU hfU).source =
      (fun z ↦ hT.generalizedInverse hC hQ (z - f a)) ⁻¹'
        ((hf.lyapunovSchmidtChart hT hC hQ).target ∩
          (hf.lyapunovSchmidtChart hT hC hQ).symm ⁻¹' U) :=
  (rfl)

/-- The target of the target chart of the normal form consists of the points `w` such that `S w`
lies in the target of the Lyapunov–Schmidt chart `φ` and is sent into `U` by `φ.symm`. -/
theorem normalFormTargetChart_target :
    (hf.normalFormTargetChart hT hC hQ hU hfU).target =
      hT.generalizedInverse hC hQ ⁻¹' ((hf.lyapunovSchmidtChart hT hC hQ).target ∩
        (hf.lyapunovSchmidtChart hT hC hQ).symm ⁻¹' U) :=
  (rfl)

/-- The target chart of the normal form is defined at `f a` when `a ∈ U`. -/
theorem mem_normalFormTargetChart_source (ha : a ∈ U) :
    f a ∈ (hf.normalFormTargetChart hT hC hQ hU hfU).source := by
  rw [normalFormTargetChart_source, mem_preimage, sub_self, map_zero]
  refine ⟨zero_mem_lyapunovSchmidtChart_target hf hT hC hQ, ?_⟩
  rwa [mem_preimage, lyapunovSchmidtChart_symm_zero]

/-- The target chart of the normal form sends `f a` to `0`. -/
@[simp]
theorem normalFormTargetChart_self : hf.normalFormTargetChart hT hC hQ hU hfU (f a) = 0 := by
  rw [normalFormTargetChart_apply, sub_self, map_zero, lyapunovSchmidtChart_symm_zero, sub_self,
    map_zero, sub_zero]

/-- The strict derivative of the target chart of the normal form at `f a` is the identity. -/
theorem hasStrictFDerivAt_normalFormTargetChart :
    HasStrictFDerivAt (hf.normalFormTargetChart hT hC hQ hU hfU) (.id 𝕜 F) (f a) := by
  have hg : HasStrictFDerivAt (fun y ↦ f ((hf.lyapunovSchmidtChart hT hC hQ).symm y) - f a) T
      (hT.generalizedInverse hC hQ (f a - f a)) := by
    rw [sub_self, map_zero]
    exact hasStrictFDerivAt_sub_lyapunovSchmidtChart_symm hf hT hC hQ
  have hsub : HasStrictFDerivAt (fun z : F ↦ z - f a) (.id 𝕜 F) (f a) :=
    (hasStrictFDerivAt_id _).sub_const _
  have h := HasStrictFDerivAt.comp (f := fun z : F ↦ z - f a) (f a)
    (hasStrictFDerivAt_shear hT hC hQ hg) hsub
  rwa [← ContinuousLinearMap.comp_assoc, T.projectionL_range_comp hQ,
    ContinuousLinearMap.zero_comp, sub_zero, ContinuousLinearMap.comp_id] at h

/-- The target of the target chart of the normal form contains `0` when `a ∈ U`. -/
theorem zero_mem_normalFormTargetChart_target (ha : a ∈ U) :
    0 ∈ (hf.normalFormTargetChart hT hC hQ hU hfU).target := by
  rw [normalFormTargetChart_target, mem_preimage, map_zero]
  refine ⟨zero_mem_lyapunovSchmidtChart_target hf hT hC hQ, ?_⟩
  rwa [mem_preimage, lyapunovSchmidtChart_symm_zero]

/-- The inverse of the target chart of the normal form sends `0` to `f a`. -/
@[simp]
theorem normalFormTargetChart_symm_zero :
    (hf.normalFormTargetChart hT hC hQ hU hfU).symm 0 = f a := by
  rw [normalFormTargetChart_symm_apply, map_zero, lyapunovSchmidtChart_symm_zero, sub_self,
    map_zero, add_zero, add_zero]

/-- The strict derivative of the inverse of the target chart of the normal form at `0` is the
identity. -/
theorem hasStrictFDerivAt_normalFormTargetChart_symm :
    HasStrictFDerivAt (hf.normalFormTargetChart hT hC hQ hU hfU).symm (.id 𝕜 F) 0 := by
  have hg : HasStrictFDerivAt (fun y ↦ f ((hf.lyapunovSchmidtChart hT hC hQ).symm y) - f a) T
      (hT.generalizedInverse hC hQ 0) := by
    rw [map_zero]
    exact hasStrictFDerivAt_sub_lyapunovSchmidtChart_symm hf hT hC hQ
  have h := (hasStrictFDerivAt_shear_symm hT hC hQ hg).const_add (f a)
  rw [← ContinuousLinearMap.comp_assoc, T.projectionL_range_comp hQ,
    ContinuousLinearMap.zero_comp, add_zero] at h
  rw [coe_normalFormTargetChart_symm]
  exact h

/-- The target chart of the normal form is `C^n` on its source if `f` is `C^n` on `U`. -/
theorem contDiffOn_normalFormTargetChart {n : WithTop ℕ∞} (hcont : ContDiffOn 𝕜 n f U) :
    ContDiffOn 𝕜 n (hf.normalFormTargetChart hT hC hQ hU hcont.continuousOn)
      (hf.normalFormTargetChart hT hC hQ hU hcont.continuousOn).source := by
  intro z hz
  rw [normalFormTargetChart_source] at hz
  have hfz := hcont.contDiffAt (hU.mem_nhds hz.2)
  have hg := (hfz.comp _ (contDiffAt_lyapunovSchmidtChart_symm hf hT hC hQ hz.1 hfz)).sub
    (contDiffAt_const (c := f a))
  have hsub : ContDiffAt 𝕜 n (fun z : F ↦ z - f a) z := contDiffAt_id.sub contDiffAt_const
  rw [coe_normalFormTargetChart]
  exact (ContDiffAt.comp (f := fun z : F ↦ z - f a) z (contDiffAt_shear hT hC hQ hg)
    hsub).contDiffWithinAt

/-- The inverse of the target chart of the normal form is `C^n` on its target if `f` is `C^n` on
`U`. -/
theorem contDiffOn_normalFormTargetChart_symm {n : WithTop ℕ∞} (hcont : ContDiffOn 𝕜 n f U) :
    ContDiffOn 𝕜 n (hf.normalFormTargetChart hT hC hQ hU hcont.continuousOn).symm
      (hf.normalFormTargetChart hT hC hQ hU hcont.continuousOn).target := by
  intro w hw
  rw [normalFormTargetChart_target] at hw
  have hfw := hcont.contDiffAt (hU.mem_nhds hw.2)
  have hg := (hfw.comp _ (contDiffAt_lyapunovSchmidtChart_symm hf hT hC hQ hw.1 hfw)).sub
    (contDiffAt_const (c := f a))
  rw [coe_normalFormTargetChart_symm]
  exact (contDiffAt_const.add (contDiffAt_shear_symm hT hC hQ hg)).contDiffWithinAt

end TargetChart

/-! ### The singular part -/

/-- The *singular part* of the normal form of `f` at `a`:
`y ↦ pr_Q (f (φ.symm y) - f (φ.symm (pr_C y)))`, where `φ` is the Lyapunov–Schmidt chart, `pr_Q`
the projection onto `Q` along the range of `T` and `pr_C` the projection onto `C` along the kernel
of `T`. It is `pr_Q (g y - g (pr_C y))` for `g y = f (φ.symm y) - f a`. -/
def normalFormSingular (y : E) : F :=
  Q.projectionL T.range hQ (f ((hf.lyapunovSchmidtChart hT hC hQ).symm y) -
    f ((hf.lyapunovSchmidtChart hT hC hQ).symm (C.projectionL T.ker hC.symm y)))

theorem normalFormSingular_apply (y : E) :
    hf.normalFormSingular hT hC hQ y = Q.projectionL T.range hQ
      (f ((hf.lyapunovSchmidtChart hT hC hQ).symm y) -
        f ((hf.lyapunovSchmidtChart hT hC hQ).symm (C.projectionL T.ker hC.symm y))) :=
  (rfl)

/-- The singular part of the normal form takes values in `Q`. -/
theorem normalFormSingular_mem (y : E) : hf.normalFormSingular hT hC hQ y ∈ Q :=
  Submodule.projectionL_apply_mem hQ _

/-- The singular part of the normal form vanishes on `C`. -/
theorem normalFormSingular_eq_zero_of_mem {y : E} (hy : y ∈ C) :
    hf.normalFormSingular hT hC hQ y = 0 := by
  rw [normalFormSingular_apply, (Submodule.projectionL_eq_self_iff hC.symm y).2 hy, sub_self,
    map_zero]

/-- The singular part of the normal form has strict derivative `0` at `0`. -/
theorem hasStrictFDerivAt_normalFormSingular :
    HasStrictFDerivAt (hf.normalFormSingular hT hC hQ) (0 : E →L[𝕜] F) 0 := by
  have hg := hasStrictFDerivAt_comp_lyapunovSchmidtChart_symm hf hT hC hQ
  have hgC : HasStrictFDerivAt (f ∘ (hf.lyapunovSchmidtChart hT hC hQ).symm)
      T (C.projectionL T.ker hC.symm 0) := by
    rwa [map_zero]
  have h := (Q.projectionL T.range hQ).hasStrictFDerivAt.comp 0
    (hg.sub (hgC.comp 0 (C.projectionL T.ker hC.symm).hasStrictFDerivAt))
  rw [ContinuousLinearMap.comp_sub, ← ContinuousLinearMap.comp_assoc, T.projectionL_range_comp hQ,
    ContinuousLinearMap.zero_comp, sub_zero] at h
  refine h.congr_of_eventuallyEq (.of_forall fun y ↦ ?_)
  simp only [normalFormSingular_apply, Pi.sub_apply, Function.comp_apply]

/-- The singular part of the normal form is `C^n` at every point `y` such that `y` and its
projection `pr_C y` onto `C` lie in the target of the Lyapunov–Schmidt chart `φ` and `f` is `C^n`
at their images under `φ.symm`. -/
theorem contDiffAt_normalFormSingular {n : WithTop ℕ∞} {y : E}
    (hy : y ∈ (hf.lyapunovSchmidtChart hT hC hQ).target)
    (hyC : C.projectionL T.ker hC.symm y ∈ (hf.lyapunovSchmidtChart hT hC hQ).target)
    (hfy : ContDiffAt 𝕜 n f ((hf.lyapunovSchmidtChart hT hC hQ).symm y))
    (hfyC : ContDiffAt 𝕜 n f
      ((hf.lyapunovSchmidtChart hT hC hQ).symm (C.projectionL T.ker hC.symm y))) :
    ContDiffAt 𝕜 n (hf.normalFormSingular hT hC hQ) y := by
  have h₁ := hfy.comp y (contDiffAt_lyapunovSchmidtChart_symm hf hT hC hQ hy hfy)
  have h₂ := (hfyC.comp _ (contDiffAt_lyapunovSchmidtChart_symm hf hT hC hQ hyC hfyC)).comp y
    (C.projectionL T.ker hC.symm).contDiff.contDiffAt
  refine ((Q.projectionL T.range hQ).contDiff.contDiffAt.comp y (h₁.sub h₂)).congr_of_eventuallyEq
    (.of_forall fun y ↦ ?_)
  simp only [normalFormSingular_apply, Function.comp_apply]

/-- **The normal form in the two charts.** For every `y` in the target of the Lyapunov–Schmidt chart
`φ`, the target chart `ρ` sends `f (φ.symm y)` to `T y + s y`, where `s` is the singular part. -/
theorem normalFormTargetChart_apply_lyapunovSchmidtChart_symm (hU : IsOpen U)
    (hfU : ContinuousOn f U) {y : E} (hy : y ∈ (hf.lyapunovSchmidtChart hT hC hQ).target) :
    hf.normalFormTargetChart hT hC hQ hU hfU (f ((hf.lyapunovSchmidtChart hT hC hQ).symm y)) =
      T y + hf.normalFormSingular hT hC hQ y := by
  have h := Submodule.projectionL_add_projectionL_eq_self hQ.symm
    (f ((hf.lyapunovSchmidtChart hT hC hQ).symm y) - f a)
  rw [projectionL_range_apply_lyapunovSchmidtChart_symm hf hT hC hQ hy] at h
  rw [normalFormTargetChart_apply,
    generalizedInverse_apply_lyapunovSchmidtChart_symm hf hT hC hQ hy, normalFormSingular_apply,
    ← h, add_sub_assoc, ← map_sub, sub_sub_sub_cancel_right]

/-! ### The abstract normal form -/

section AbstractNormalForm

variable {n : WithTop ℕ∞} (hU : IsOpen U) (ha : a ∈ U) (hcont : ContDiffOn 𝕜 n f U)

/-- The source of `HasStrictFDerivAt.abstractNormalForm` is open. -/
private theorem isOpen_abstractNormalForm_source (hU : IsOpen U) :
    IsOpen (((hf.lyapunovSchmidtChart hT hC hQ).target ∩
        (hf.lyapunovSchmidtChart hT hC hQ).symm ⁻¹' U) ∩
      C.projectionL T.ker hC.symm ⁻¹' ((hf.lyapunovSchmidtChart hT hC hQ).target ∩
        (hf.lyapunovSchmidtChart hT hC hQ).symm ⁻¹' U)) :=
  ((hf.lyapunovSchmidtChart hT hC hQ).isOpen_inter_preimage_symm hU).inter
    (((hf.lyapunovSchmidtChart hT hC hQ).isOpen_inter_preimage_symm hU).preimage
      (C.projectionL T.ker hC.symm).continuous)

/-- The source of `HasStrictFDerivAt.abstractNormalForm` contains `0`. -/
private theorem zero_mem_abstractNormalForm_source (ha : a ∈ U) :
    (0 : E) ∈ ((hf.lyapunovSchmidtChart hT hC hQ).target ∩
        (hf.lyapunovSchmidtChart hT hC hQ).symm ⁻¹' U) ∩
      C.projectionL T.ker hC.symm ⁻¹' ((hf.lyapunovSchmidtChart hT hC hQ).target ∩
        (hf.lyapunovSchmidtChart hT hC hQ).symm ⁻¹' U) := by
  have h₀ : (0 : E) ∈ (hf.lyapunovSchmidtChart hT hC hQ).target ∩
      (hf.lyapunovSchmidtChart hT hC hQ).symm ⁻¹' U :=
    ⟨zero_mem_lyapunovSchmidtChart_target hf hT hC hQ,
      by rwa [mem_preimage, lyapunovSchmidtChart_symm_zero]⟩
  exact ⟨h₀, by rwa [mem_preimage, map_zero]⟩

/-- The *abstract normal form* of `f` at `a`, for `f` that is `C^n` on the open set `U ∋ a`:
the map `y ↦ T y + s y` with coimage `C`, cokernel `Q` and singular part `s`
(`HasStrictFDerivAt.normalFormSingular`). Its source consists of the points `y` such that `y` and
its projection `pr_C y` onto `C` lie in the target of the Lyapunov–Schmidt chart `φ` and are sent
into `U` by `φ.symm`. On its source it is `f` read in the Lyapunov–Schmidt chart and the target
chart (`HasStrictFDerivAt.eqOn_normalFormTargetChart_comp_comp_lyapunovSchmidtChart_symm`). -/
def abstractNormalForm : TauCeti.AbstractNormalForm 𝕜 E F n where
  linear := T
  coimage := C
  cokernel := Q
  isTopCompl_ker_coimage := hC
  isTopCompl_cokernel_range := hQ
  source := ((hf.lyapunovSchmidtChart hT hC hQ).target ∩
      (hf.lyapunovSchmidtChart hT hC hQ).symm ⁻¹' U) ∩
    C.projectionL T.ker hC.symm ⁻¹' ((hf.lyapunovSchmidtChart hT hC hQ).target ∩
      (hf.lyapunovSchmidtChart hT hC hQ).symm ⁻¹' U)
  isOpen_source := isOpen_abstractNormalForm_source hf hT hC hQ hU
  zero_mem_source := zero_mem_abstractNormalForm_source hf hT hC hQ ha
  singular := (((hf.lyapunovSchmidtChart hT hC hQ).target ∩
      (hf.lyapunovSchmidtChart hT hC hQ).symm ⁻¹' U) ∩
    C.projectionL T.ker hC.symm ⁻¹' ((hf.lyapunovSchmidtChart hT hC hQ).target ∩
      (hf.lyapunovSchmidtChart hT hC hQ).symm ⁻¹' U)).indicator (hf.normalFormSingular hT hC hQ)
  singular_mem_cokernel_of_mem_source y hy := by
    rw [indicator_of_mem hy]
    exact normalFormSingular_mem hf hT hC hQ y
  singular_eq_zero_of_mem_source_of_mem_coimage y hy hyC := by
    rw [indicator_of_mem hy]
    exact normalFormSingular_eq_zero_of_mem hf hT hC hQ hyC
  singular_eq_zero_of_notMem_source y hy := indicator_of_notMem hy _
  contDiffOn_singular := by
    refine ContDiffOn.congr (fun y hy ↦ ?_) fun y hy ↦ indicator_of_mem hy _
    exact (contDiffAt_normalFormSingular hf hT hC hQ hy.1.1 hy.2.1
      (hcont.contDiffAt (hU.mem_nhds hy.1.2))
      (hcont.contDiffAt (hU.mem_nhds hy.2.2))).contDiffWithinAt
  hasFDerivAt_singular_zero :=
    (hasStrictFDerivAt_normalFormSingular hf hT hC hQ).hasFDerivAt.congr_of_eventuallyEq
      (eventuallyEq_of_mem ((isOpen_abstractNormalForm_source hf hT hC hQ hU).mem_nhds
        (zero_mem_abstractNormalForm_source hf hT hC hQ ha)) fun _ hy ↦ indicator_of_mem hy _)

@[simp]
theorem abstractNormalForm_linear : (hf.abstractNormalForm hT hC hQ hU ha hcont).linear = T :=
  (rfl)

@[simp]
theorem abstractNormalForm_coimage : (hf.abstractNormalForm hT hC hQ hU ha hcont).coimage = C :=
  (rfl)

@[simp]
theorem abstractNormalForm_cokernel : (hf.abstractNormalForm hT hC hQ hU ha hcont).cokernel = Q :=
  (rfl)

/-- The source of the abstract normal form of `f` at `a` consists of the points `y` such that `y`
and `pr_C y` lie in the target of the Lyapunov–Schmidt chart `φ` and are sent into `U` by
`φ.symm`. -/
theorem abstractNormalForm_source :
    (hf.abstractNormalForm hT hC hQ hU ha hcont).source =
      ((hf.lyapunovSchmidtChart hT hC hQ).target ∩
          (hf.lyapunovSchmidtChart hT hC hQ).symm ⁻¹' U) ∩
        C.projectionL T.ker hC.symm ⁻¹' ((hf.lyapunovSchmidtChart hT hC hQ).target ∩
          (hf.lyapunovSchmidtChart hT hC hQ).symm ⁻¹' U) :=
  (rfl)

/-- The singular part of the abstract normal form of `f` at `a` is
`HasStrictFDerivAt.normalFormSingular` on the source, and `0` outside. -/
theorem abstractNormalForm_singular :
    (hf.abstractNormalForm hT hC hQ hU ha hcont).singular =
      (hf.abstractNormalForm hT hC hQ hU ha hcont).source.indicator
        (hf.normalFormSingular hT hC hQ) :=
  (rfl)

/-- On its source, the abstract normal form of `f` at `a` is `y ↦ T y + s y`, where `s` is
`HasStrictFDerivAt.normalFormSingular`. -/
theorem abstractNormalForm_apply_of_mem {y : E}
    (hy : y ∈ (hf.abstractNormalForm hT hC hQ hU ha hcont).source) :
    hf.abstractNormalForm hT hC hQ hU ha hcont y = T y + hf.normalFormSingular hT hC hQ y := by
  rw [TauCeti.AbstractNormalForm.apply_def, abstractNormalForm_linear, abstractNormalForm_singular,
    indicator_of_mem hy]

/-- **The normal form theorem in the explicit charts.** On the source of the abstract normal form,
`f` read in the Lyapunov–Schmidt chart `φ` and the target chart `ρ` is the abstract normal form:
`ρ (f (φ.symm y)) = T y + s y`. -/
theorem eqOn_normalFormTargetChart_comp_comp_lyapunovSchmidtChart_symm :
    EqOn (hf.normalFormTargetChart hT hC hQ hU hcont.continuousOn ∘ f ∘
        (hf.lyapunovSchmidtChart hT hC hQ).symm)
      (hf.abstractNormalForm hT hC hQ hU ha hcont)
      (hf.abstractNormalForm hT hC hQ hU ha hcont).source := fun y hy ↦ by
  rw [comp_apply, comp_apply, normalFormTargetChart_apply_lyapunovSchmidtChart_symm hf hT hC hQ hU
    hcont.continuousOn hy.1.1, abstractNormalForm_apply_of_mem hf hT hC hQ hU ha hcont hy]

end AbstractNormalForm

/-! ### The normal form theorem -/

/-- The Lyapunov–Schmidt chart `φ`, with its target cut down to the source of the abstract normal
form of `f` at `a`, is `C^n` in both directions and has its source in `U`. -/
private theorem exists_restr_lyapunovSchmidtChart {n : WithTop ℕ∞} (hU : IsOpen U) (ha : a ∈ U)
    (hcont : ContDiffOn 𝕜 n f U) :
    ∃ κ : OpenPartialHomeomorph E E, ⇑κ = hf.lyapunovSchmidtChart hT hC hQ ∧
      ⇑κ.symm = (hf.lyapunovSchmidtChart hT hC hQ).symm ∧
      κ.source = (hf.lyapunovSchmidtChart hT hC hQ).source ∩
        hf.lyapunovSchmidtChart hT hC hQ ⁻¹' (hf.abstractNormalForm hT hC hQ hU ha hcont).source ∧
      κ.target ⊆ (hf.abstractNormalForm hT hC hQ hU ha hcont).source ∧ κ.source ⊆ U ∧
      ContDiffOn 𝕜 n κ κ.source ∧ ContDiffOn 𝕜 n κ.symm κ.target := by
  set φ := hf.lyapunovSchmidtChart hT hC hQ with hφ
  set A := hf.abstractNormalForm hT hC hQ hU ha hcont with hA
  set κ := (φ.symm.restrOpen A.source A.isOpen_source).symm
  have hκsource : κ.source = φ.source ∩ φ ⁻¹' A.source := by
    simp only [κ, mfld_simps]
  have hκtarget : κ.target = φ.target ∩ A.source := by
    rw [OpenPartialHomeomorph.symm_target, OpenPartialHomeomorph.restrOpen_source,
      OpenPartialHomeomorph.symm_source]
  have hκcoe : ⇑κ = φ := by
    simp only [OpenPartialHomeomorph.coe_restrOpen_symm, OpenPartialHomeomorph.symm_symm, κ]
  have hκsymm : ⇑κ.symm = φ.symm := by
    simp only [OpenPartialHomeomorph.symm_symm, OpenPartialHomeomorph.coe_restrOpen, κ]
  have hAsource : A.source ⊆ φ.target ∩ φ.symm ⁻¹' U := fun y hy ↦ by
    rw [hA, abstractNormalForm_source] at hy
    exact hy.1
  have hκU : κ.source ⊆ U := fun x hx ↦ by
    rw [hκsource] at hx
    have hxU := (hAsource hx.2).2
    rwa [mem_preimage, φ.left_inv hx.1] at hxU
  refine ⟨κ, hκcoe, hκsymm, hκsource, hκtarget ▸ inter_subset_right, hκU, ?_, fun y hy ↦ ?_⟩
  · rw [hκcoe, hφ, coe_lyapunovSchmidtChart]
    exact (contDiffOn_lyapunovSchmidtMap hT hC hQ hcont).mono hκU
  · rw [hκtarget] at hy
    rw [hκsymm]
    exact (contDiffAt_lyapunovSchmidtChart_symm hf hT hC hQ hy.1
      (hcont.contDiffAt (hU.mem_nhds (hAsource hy.2).2))).contDiffWithinAt

include hf hT hC hQ in
/-- **The normal form theorem** for a map with a strict derivative, over any nontrivially normed
field. Let `E` be complete, `f` be `C^n` on an open set `U ∋ a` with strict derivative `T` at `a`,
where `T` has a generalized inverse, and let `C`, `Q` be topological complements of the kernel and
of the range of `T`. Then there are partial diffeomorphisms `κ` of `E` and `ρ` of `F`, of class
`C^n`, centred at `a` and at `f a` with strict derivative the identity there, with the source of
`κ` in `U` and `f` mapping it into the source of `ρ`, and an abstract normal form `A` with linear
part `T`, coimage `C` and cokernel `Q`, such that `ρ ∘ f ∘ κ.symm = A` on the target of `κ`. -/
theorem exists_normalForm {n : WithTop ℕ∞} (hU : IsOpen U) (ha : a ∈ U)
    (hcont : ContDiffOn 𝕜 n f U) :
    ∃ (κ : PartialDiffeomorph 𝓘(𝕜, E) 𝓘(𝕜, E) E E n)
      (ρ : PartialDiffeomorph 𝓘(𝕜, F) 𝓘(𝕜, F) F F n) (A : TauCeti.AbstractNormalForm 𝕜 E F n),
      a ∈ κ.source ∧ κ.source ⊆ U ∧ κ a = 0 ∧ HasStrictFDerivAt κ (.id 𝕜 E) a ∧
      f a ∈ ρ.source ∧ ρ (f a) = 0 ∧ HasStrictFDerivAt ρ (.id 𝕜 F) (f a) ∧
      A.linear = T ∧ A.coimage = C ∧ A.cokernel = Q ∧
      MapsTo f κ.source ρ.source ∧ κ.target ⊆ A.source ∧ EqOn (ρ ∘ f ∘ κ.symm) A κ.target := by
  obtain ⟨κ, hκcoe, hκsymm, hκsource, hκtarget, hκU, hκcont, hκsymmcont⟩ :=
    exists_restr_lyapunovSchmidtChart hf hT hC hQ hU ha hcont
  set φ := hf.lyapunovSchmidtChart hT hC hQ
  set A := hf.abstractNormalForm hT hC hQ hU ha hcont with hA
  set ρ := hf.normalFormTargetChart hT hC hQ hU hcont.continuousOn
  refine ⟨TauCeti.PartialDiffeomorph.ofOpenPartialHomeomorph κ hκcont hκsymmcont,
    TauCeti.PartialDiffeomorph.ofOpenPartialHomeomorph ρ
      (contDiffOn_normalFormTargetChart hf hT hC hQ hU hcont)
      (contDiffOn_normalFormTargetChart_symm hf hT hC hQ hU hcont), A, ?_⟩
  simp only [TauCeti.PartialDiffeomorph.ofOpenPartialHomeomorph_toPartialEquiv,
    PartialDiffeomorph.symm_toPartialEquiv, OpenPartialHomeomorph.coe_toPartialEquiv,
    OpenPartialHomeomorph.coe_toPartialEquiv_symm, hκcoe, hκsymm]
  refine ⟨?_, hκU, lyapunovSchmidtChart_self hf hT hC hQ,
    hasStrictFDerivAt_lyapunovSchmidtChart hf hT hC hQ,
    mem_normalFormTargetChart_source hf hT hC hQ hU _ ha,
    normalFormTargetChart_self hf hT hC hQ hU _,
    hasStrictFDerivAt_normalFormTargetChart hf hT hC hQ hU _,
    abstractNormalForm_linear hf hT hC hQ hU ha hcont,
    abstractNormalForm_coimage hf hT hC hQ hU ha hcont,
    abstractNormalForm_cokernel hf hT hC hQ hU ha hcont, fun x hx ↦ ?_, hκtarget,
    (eqOn_normalFormTargetChart_comp_comp_lyapunovSchmidtChart_symm hf hT hC hQ hU ha
      hcont).mono hκtarget⟩
  · rw [hκsource]
    refine ⟨mem_lyapunovSchmidtChart_source hf hT hC hQ, ?_⟩
    rw [mem_preimage, lyapunovSchmidtChart_self]
    exact A.zero_mem_source
  · -- `S (f x - f a)` is the component in `C` of `φ x`, which lies in the target of `φ` and is
    -- sent into `U` by `φ.symm`, because `φ x` lies in the source of `A`.
    rw [hκsource] at hx
    have h := generalizedInverse_apply_lyapunovSchmidtChart_symm hf hT hC hQ (φ.map_source hx.1)
    rw [φ.left_inv hx.1] at h
    have hxA := hx.2
    rw [mem_preimage, hA, abstractNormalForm_source] at hxA
    rw [normalFormTargetChart_source, mem_preimage, h]
    exact hxA.2

end HasStrictFDerivAt

/-- **The normal form theorem on Banach spaces** [DR, Theorem 3.5]. Let `E` be a Banach space and
`F` a normed space over `ℝ` or `ℂ`, let `f : E → F` be `C^n` with `1 ≤ n` on an open set `U ∋ a`,
let `T` be its derivative at `a` and assume that `T` has a generalized inverse, and let `C`, `Q` be
topological complements of the kernel and of the range of `T`. Then there are partial
diffeomorphisms `κ` of `E` and `ρ` of `F`, of class `C^n`, centred at `a` and at `f a` with strict
derivative the identity there, with the source of `κ` in `U` and `f` mapping it into the source of
`ρ`, and an abstract normal form `A` with linear part `T`, coimage `C` and cokernel `Q`, such that
`ρ ∘ f ∘ κ.symm = A` on the target of `κ`. -/
theorem ContDiffOn.exists_normalForm {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F}
    {U : Set E} {a : E} {n : WithTop ℕ∞} (hf : ContDiffOn 𝕜 n f U) (hU : IsOpen U) (ha : a ∈ U)
    (hn : 1 ≤ n) (hT : (fderiv 𝕜 f a).HasGeneralizedInverse) {C : Submodule 𝕜 E}
    {Q : Submodule 𝕜 F} (hC : (fderiv 𝕜 f a).ker.IsTopCompl C)
    (hQ : Q.IsTopCompl (fderiv 𝕜 f a).range) :
    ∃ (κ : PartialDiffeomorph 𝓘(𝕜, E) 𝓘(𝕜, E) E E n)
      (ρ : PartialDiffeomorph 𝓘(𝕜, F) 𝓘(𝕜, F) F F n) (A : TauCeti.AbstractNormalForm 𝕜 E F n),
      a ∈ κ.source ∧ κ.source ⊆ U ∧ κ a = 0 ∧ HasStrictFDerivAt κ (.id 𝕜 E) a ∧
      f a ∈ ρ.source ∧ ρ (f a) = 0 ∧ HasStrictFDerivAt ρ (.id 𝕜 F) (f a) ∧
      A.linear = fderiv 𝕜 f a ∧ A.coimage = C ∧ A.cokernel = Q ∧
      MapsTo f κ.source ρ.source ∧ κ.target ⊆ A.source ∧ EqOn (ρ ∘ f ∘ κ.symm) A κ.target :=
  ((hf.contDiffAt (hU.mem_nhds ha)).hasStrictFDerivAt_fderiv
    (ENat.one_le_iff_ne_zero_withTop.1 hn)).exists_normalForm hT hC hQ hU ha hf
