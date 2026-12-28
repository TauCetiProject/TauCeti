/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import TauCeti.Analysis.Normed.Operator.LinearIsometryEquiv.Prod
import TauCeti.Geometry.Manifold.Algebra.SMul.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Constancy

/-!
# Translation invariance from a vanishing directional derivative

A differentiable map `u` from a real normed space `E` to a manifold is invariant under every
translation along a vector `v`, `u (z + t • v) = u z`, exactly when its derivative in the direction
`v` vanishes everywhere (`MDifferentiable.forall_periodic_smul_iff`). The derivative of
`t ↦ u (z + t • v)` is the derivative of `u` in the direction `v`, and a map from `ℝ` with zero
derivative is constant.

## Main results

* `Diffeomorph.addRightProd` translates the first factor of a product of a normed space and
  a manifold. Its derivative is the identity (`Diffeomorph.mfderiv_addRightProd`).

* `TauCeti.mfderiv_comp_add_right`, `HasMFDerivAt.comp_add_right`: the derivative of a translate
  of `u` is the translate of the derivative of `u`.
* `HasMFDerivWithinAt.comp_const_add_subtypeL`: the derivative of `v ↦ u (c + v)`, for `v` in a
  subspace, is the restriction to the subspace of the derivative of `u`.
* `MDifferentiableOn.comp_add_right`: a translate of a map differentiable on a set is
  differentiable on the translated set.
* `HasMFDerivAt.comp_const_sub`: the derivative of the reflection `w ↦ u (c - w)` at `z` is minus
  the derivative of `u` at `c - z`.
* `ContinuousLinearEquiv.comp_right_mfderiv`: the derivative of `u ∘ L` for a continuous linear
  equivalence `L` is the derivative of `u` precomposed with `L`.
* `TauCeti.mfderiv_comp_neg`: the derivative of the reflection `w ↦ u (-w)` at `z` is minus the
  derivative of `u` at `-z`.
* `TauCeti.mfderiv_comp_prodMap_neg_id_apply`: the derivative of the reflection
  `w ↦ u (-w.1, w.2)` of the first coordinate at `z` is the derivative of `u` at `(-z.1, z.2)`
  precomposed with the same reflection; on the two factors
  (`TauCeti.mfderiv_comp_prodMap_neg_id_apply_mk_zero`,
  `TauCeti.mfderiv_comp_prodMap_neg_id_apply_zero_mk`) it negates the derivative along the first
  and keeps the derivative along the second.
* `MDifferentiableAt.hasMFDerivAt_comp_add_smul`,
  `MDifferentiableAt.mfderiv_comp_add_smul_apply_one`: the derivative of `u` along the line
  `t ↦ z + t • v` is the derivative of `u` in the direction `v`.
* `MDifferentiable.forall_periodic_smul_iff`: `u` is invariant under the translations along `v`
  exactly when its derivative in the direction `v` vanishes.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §3.
-/

public section

open Filter Function Topology
open scoped Manifold

namespace Diffeomorph

open scoped ContDiff

variable {𝕜 E F H : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace H]
  (I : ModelWithCorners 𝕜 F H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
  (n : ℕ∞ω)

/-- Translation by `c` on the normed space factor of `E × M`. -/
noncomputable def addRightProd (c : E) : (E × M) ≃ₘ^n⟮𝓘(𝕜, E).prod I, 𝓘(𝕜, E).prod I⟯ (E × M) :=
  (Diffeomorph.constVAdd 𝓘(𝕜, E) n (AddOpposite.op c)).prodCongr (Diffeomorph.refl I M n)

variable (c : E)

@[simp] theorem addRightProd_apply (p : E × M) :
    addRightProd I M n c p = (p.1 + c, p.2) := by
  simp [Prod.map_def, addRightProd]

@[simp] theorem addRightProd_symm_apply (p : E × M) :
    (addRightProd I M n c).symm p = (p.1 - c, p.2) := by
  simp [Prod.map_def, addRightProd, sub_eq_add_neg]

/-- Translating the first factor does not change tangent vectors. -/
@[simp] theorem mfderiv_addRightProd (p : E × M) :
    mfderiv (𝓘(𝕜, E).prod I) (𝓘(𝕜, E).prod I) (addRightProd I M n c) p =
      ContinuousLinearMap.id 𝕜 (E × F) := by
  have he : ⇑(addRightProd I M n c) = Prod.map (fun u : E ↦ u + c) (id : M → M) :=
    funext (addRightProd_apply I M n c)
  rw [he, mfderiv_prodMap mdifferentiableAt_add_right mdifferentiableAt_id, mfderiv_id,
    mfderiv_eq_fderiv, fderiv_add_const, fderiv_fun_id]
  rfl

end Diffeomorph

namespace ContinuousLinearEquiv

variable {𝕜 E E' F H M : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] [TopologicalSpace H] {I : ModelWithCorners 𝕜 F H} [TopologicalSpace M]
  [ChartedSpace H M]

/-- The derivative of `u ∘ L` for a continuous linear equivalence `L` is the derivative of `u` at
`L z` precomposed with `L`, as in `ContinuousLinearEquiv.comp_right_fderiv`. -/
theorem comp_right_mfderiv (L : E ≃L[𝕜] E') (u : E' → M) (z : E) :
    mfderiv 𝓘(𝕜, E) I (u ∘ L) z = (mfderiv 𝓘(𝕜, E') I u (L z)).comp (L : E →L[𝕜] E') := by
  by_cases hu : MDifferentiableAt 𝓘(𝕜, E') I u (L z)
  · exact (hu.hasMFDerivAt.comp z L.hasFDerivAt.hasMFDerivAt).mfderiv
  -- Otherwise neither side is differentiable, since `u` is `(u ∘ L) ∘ L.symm`, and both
  -- derivatives vanish.
  have hu' : ¬MDifferentiableAt 𝓘(𝕜, E) I (u ∘ L) z := fun h ↦ hu <| by
    rw [← L.symm_apply_apply z] at h
    have h' := h.comp (L z) L.symm.differentiableAt.mdifferentiableAt
    rwa [Function.comp_assoc, L.self_comp_symm, Function.comp_id] at h'
  rw [mfderiv_zero_of_not_mdifferentiableAt hu, mfderiv_zero_of_not_mdifferentiableAt hu']
  exact (ContinuousLinearMap.zero_comp (L : E →L[𝕜] E')).symm

end ContinuousLinearEquiv

namespace TauCeti

variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  [TopologicalSpace M] [ChartedSpace H M]

/-- The derivative of a translate `w ↦ u (w + c)` at `z` is the derivative of `u` at `z + c`. -/
theorem mfderiv_comp_add_right (u : E → M) (z c : E) :
    mfderiv 𝓘(ℝ, E) I (fun w ↦ u (w + c)) z = mfderiv 𝓘(ℝ, E) I u (z + c) := by
  by_cases hu : MDifferentiableAt 𝓘(ℝ, E) I u (z + c)
  · exact (hu.hasMFDerivAt.comp z ((hasFDerivAt_id z).add_const c).hasMFDerivAt).mfderiv
  -- Otherwise neither side is differentiable, since `u` is the translate of `w ↦ u (w + c)`
  -- by `-c`, and both derivatives vanish.
  have hu' : ¬MDifferentiableAt 𝓘(ℝ, E) I (fun w ↦ u (w + c)) z := fun h ↦ hu <| by
    rw [← add_sub_cancel_right z c] at h
    simpa [Function.comp_def] using
      h.comp (z + c) (differentiableAt_id.sub_const c).mdifferentiableAt
  rw [mfderiv_zero_of_not_mdifferentiableAt hu, mfderiv_zero_of_not_mdifferentiableAt hu']
  rfl

/-- The derivative of the reflection `w ↦ u (-w)` at `z` is minus the derivative of `u` at
`-z`. -/
theorem mfderiv_comp_neg (u : E → M) (z : E) :
    mfderiv 𝓘(ℝ, E) I (fun w ↦ u (-w)) z = -mfderiv 𝓘(ℝ, E) I u (-z) := by
  refine ((ContinuousLinearEquiv.neg ℝ).comp_right_mfderiv u z).trans ?_
  ext v
  exact map_neg (mfderiv 𝓘(ℝ, E) I u (-z)) v

/-- The derivative of the reflection `w ↦ u (-w.1, w.2)` of the first coordinate, at `z` and on a
vector `v`, is the derivative of `u` at `(-z.1, z.2)` on the reflected vector `(-v.1, v.2)`. -/
theorem mfderiv_comp_prodMap_neg_id_apply {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (u : E × E' → M) (z v : E × E') :
    mfderiv 𝓘(ℝ, E × E') I (fun w ↦ u (-w.1, w.2)) z v =
      mfderiv 𝓘(ℝ, E × E') I u (-z.1, z.2) (-v.1, v.2) := by
  let L := (LinearIsometryEquiv.negFst ℝ E E').toContinuousLinearEquiv
  have h : (fun w ↦ u (-w.1, w.2)) = u ∘ L := by
    rw [LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.coe_negFst]
    -- `u ∘ Prod.map Neg.neg id` unfolds to `fun w ↦ u (-w.1, w.2)`.
    rfl
  -- The reflection sends `z` to `(-z.1, z.2)` and `v` to `(-v.1, v.2)`; generalize these points,
  -- on which the tangent spaces depend, before computing with `L`.
  have key (p q : E × E') (hp : L z = p) (hq : L v = q) :
      mfderiv 𝓘(ℝ, E × E') I (fun w ↦ u (-w.1, w.2)) z v = mfderiv 𝓘(ℝ, E × E') I u p q := by
    subst hp hq
    exact DFunLike.congr_fun (h ▸ L.comp_right_mfderiv (I := I) u z) v
  exact key _ _ (LinearIsometryEquiv.negFst_apply ℝ E E' z)
    (LinearIsometryEquiv.negFst_apply ℝ E E' v)

/-- The reflection `w ↦ u (-w.1, w.2)` of the first coordinate negates the derivative along the
first factor. -/
theorem mfderiv_comp_prodMap_neg_id_apply_mk_zero {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] (u : E × E' → M) (z : E × E') (x : E) :
    mfderiv 𝓘(ℝ, E × E') I (fun w ↦ u (-w.1, w.2)) z (x, 0) =
      -mfderiv 𝓘(ℝ, E × E') I u (-z.1, z.2) (x, 0) := by
  rw [mfderiv_comp_prodMap_neg_id_apply]
  -- The reflected vector `(-x, 0)` is `-(x, 0)`, in the tangent space at `(-z.1, z.2)`.
  have h : ((-(x, (0 : E')).1, (x, (0 : E')).2) : TangentSpace 𝓘(ℝ, E × E') (-z.1, z.2)) =
      -(x, 0) :=
    Prod.ext rfl neg_zero.symm
  exact (congrArg (mfderiv 𝓘(ℝ, E × E') I u (-z.1, z.2)) h).trans (map_neg _ _)

/-- The reflection `w ↦ u (-w.1, w.2)` of the first coordinate keeps the derivative along the
second factor. -/
theorem mfderiv_comp_prodMap_neg_id_apply_zero_mk {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] (u : E × E' → M) (z : E × E') (y : E') :
    mfderiv 𝓘(ℝ, E × E') I (fun w ↦ u (-w.1, w.2)) z (0, y) =
      mfderiv 𝓘(ℝ, E × E') I u (-z.1, z.2) (0, y) := by
  rw [mfderiv_comp_prodMap_neg_id_apply]
  exact congrArg _ (Prod.ext neg_zero rfl)

end TauCeti

namespace HasMFDerivAt

variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  [TopologicalSpace M] [ChartedSpace H M]

/-- A translate `w ↦ u (w + c)` has at `z` the derivative that `u` has at `z + c`. -/
theorem comp_add_right {u : E → M} {z c : E} {f' : E →L[ℝ] F}
    (h : HasMFDerivAt 𝓘(ℝ, E) I u (z + c) f') :
    HasMFDerivAt 𝓘(ℝ, E) I (fun w ↦ u (w + c)) z f' :=
  -- The translation has derivative `id`, and `f'` composed with `id` is `f'`.
  (h.comp z ((hasFDerivAt_id z).add_const c).hasMFDerivAt).congr_mfderiv (f'.comp_id)

/-- A reflection `w ↦ u (c - w)` has at `z` minus the derivative that `u` has at `c - z`. -/
theorem comp_const_sub {u : E → M} {z c : E} {f' : E →L[ℝ] F}
    (h : HasMFDerivAt 𝓘(ℝ, E) I u (c - z) f') :
    HasMFDerivAt 𝓘(ℝ, E) I (fun w ↦ u (c - w)) z (-f') :=
  -- The reflection has derivative `-id`, and `f'` composed with `-id` is `-f'`.
  (h.comp z ((hasFDerivAt_id (𝕜 := ℝ) z).const_sub c).hasMFDerivAt).congr_mfderiv
    (f'.comp_neg _)

end HasMFDerivAt

/-- If `u` has the derivative `f'` within `s` at `c + v`, where `v` lies in a subspace `V`, then
`u` read on the affine subspace through `c` with direction `V`, `v ↦ u (c + v)`, has at `v` the
restriction of `f'` to `V` as derivative within every set mapped into `s`. -/
theorem HasMFDerivWithinAt.comp_const_add_subtypeL {𝕜 E F H M : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] [TopologicalSpace H] {I : ModelWithCorners 𝕜 F H} [TopologicalSpace M]
    [ChartedSpace H M] {V : Submodule 𝕜 E} {u : E → M} {s : Set E} {t : Set V} {c : E} {v : V}
    {f' : E →L[𝕜] TangentSpace I (u (c + v))}
    (h : HasMFDerivWithinAt 𝓘(𝕜, E) I u s (c + v) f')
    (ht : Set.MapsTo (fun v : V ↦ c + (v : E)) t s) :
    HasMFDerivWithinAt 𝓘(𝕜, V) I (fun v : V ↦ u (c + (v : E))) t v (f'.comp V.subtypeL) :=
  HasMFDerivWithinAt.comp (f := fun v : V ↦ c + (v : E)) v h
    (V.subtypeL.hasFDerivAt.const_add c).hasMFDerivAt.hasMFDerivWithinAt ht.subset_preimage

namespace MDifferentiableOn

variable {𝕜 E F H M : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace H] {I : ModelWithCorners 𝕜 F H}
  [TopologicalSpace M] [ChartedSpace H M]

/-- A translate `w ↦ u (w + c)` of a map differentiable on `U` is differentiable on the translate
`(· + c) ⁻¹' U` of `U`. -/
theorem comp_add_right {u : E → M} {U : Set E} (hu : MDifferentiableOn 𝓘(𝕜, E) I u U) (c : E) :
    MDifferentiableOn 𝓘(𝕜, E) I (fun w ↦ u (w + c)) ((· + c) ⁻¹' U) :=
  hu.comp (differentiable_id.add_const c).mdifferentiable.mdifferentiableOn fun _ hz ↦ hz

end MDifferentiableOn

namespace MDifferentiableAt

variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  [TopologicalSpace M] [ChartedSpace H M]

/-- The derivative of `u` along the line `s ↦ z + s • v` is the derivative of `u` in the direction
`v`. -/
theorem hasMFDerivAt_comp_add_smul {u : E → M} {z v : E} {t : ℝ}
    (hu : MDifferentiableAt 𝓘(ℝ, E) I u (z + t • v)) :
    HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s : ℝ ↦ u (z + s • v)) t
      ((mfderiv 𝓘(ℝ, E) I u (z + t • v)).comp (ContinuousLinearMap.toSpanSingleton ℝ v)) := by
  have hℓ : HasFDerivAt (fun s : ℝ ↦ z + s • v) (ContinuousLinearMap.toSpanSingleton ℝ v) t := by
    simpa using (((hasDerivAt_id t).smul_const v).const_add z).hasFDerivAt
  exact hu.hasMFDerivAt.comp t hℓ.hasMFDerivAt

/-- The derivative of `s ↦ u (z + s • v)` at `t`, evaluated on `1`, is the derivative of `u` at
`z + t • v` in the direction `v`. -/
theorem mfderiv_comp_add_smul_apply_one {u : E → M} {z v : E} {t : ℝ}
    (hu : MDifferentiableAt 𝓘(ℝ, E) I u (z + t • v)) :
    mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ ↦ u (z + s • v)) t (1 : ℝ) =
      mfderiv 𝓘(ℝ, E) I u (z + t • v) v := by
  rw [hu.hasMFDerivAt_comp_add_smul.mfderiv]
  exact congrArg (mfderiv 𝓘(ℝ, E) I u (z + t • v)) (one_smul ℝ v)

end MDifferentiableAt

namespace MDifferentiable

variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- **Translation invariance from a vanishing directional derivative.** A differentiable map `u`
from a real normed space to a manifold satisfies `u (z + t • v) = u z` for all `t` and `z` exactly
when its derivative in the direction `v` vanishes everywhere. -/
theorem forall_periodic_smul_iff {u : E → M} (hu : MDifferentiable 𝓘(ℝ, E) I u) {v : E} :
    (∀ t : ℝ, Periodic u (t • v)) ↔ ∀ z, mfderiv 𝓘(ℝ, E) I u z v = 0 := by
  constructor
  · intro h z
    have h1 := (hu (z + (0 : ℝ) • v)).mfderiv_comp_add_smul_apply_one
    rw [show (fun s : ℝ ↦ u (z + s • v)) = fun _ ↦ u z from funext fun s ↦ h s z,
      mfderiv_const, zero_smul, add_zero] at h1
    exact h1.symm.trans (zero_apply _)
  · intro h t z
    -- The map `s ↦ u (z + s • v)` has zero derivative, hence is constant on `ℝ`.
    have hzero (s : ℝ) : mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ ↦ u (z + s • v)) s = 0 := by
      apply ContinuousLinearMap.ext_ring
      exact ((hu (z + s • v)).mfderiv_comp_add_smul_apply_one.trans (h _)).trans
        (zero_apply (F := TangentSpace 𝓘(ℝ, ℝ) s →L[ℝ] TangentSpace I (u (z + s • v))) _).symm
    simpa using MDifferentiable.apply_eq_of_mfderiv_eq_zero
      (fun s ↦ (hu (z + s • v)).hasMFDerivAt_comp_add_smul.mdifferentiableAt) hzero t 0

end MDifferentiable
