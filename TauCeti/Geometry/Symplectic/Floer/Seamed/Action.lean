/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.MappingTorus.PeriodCharacter
public import TauCeti.Geometry.Symplectic.Floer.Seamed.TorusClassCover
public import TauCeti.Geometry.Symplectic.Hamiltonian.Action.Basic
import TauCeti.Geometry.Manifold.ContMDiff.Fract
import TauCeti.Geometry.Manifold.Instances.Icc.CollaredSmoothTransition
import TauCeti.Topology.PathSpace.CollaredTrans

/-!
# The action of reference cylinders on the covers of seamed paths

Let `ψ` be a homeomorphism of a manifold `M` and `γ₀` a `ψ`-seamed path, `γ₀ 1 = ψ (γ₀ 0)`
(`TauCeti.SeamedPath`). In the Floer theory of a symplectomorphism the generators are lifted to the
covers of the path component `C` of `γ₀` built from homotopy classes of paths from `γ₀`: the
torus-class cover (`TauCeti.Floer.TorusClassCover`) and the reference-cylinder cover of a pair of
transgressions (`TauCeti.Floer.ReferenceCylinderCover`). The action of a seamed path `γ` is measured
against a cylinder from `γ` to `γ₀`. This file shows that the action is a function on these covers
with the expected recapping law.

A **smooth reference cylinder** from `γ` to `γ₀` (`TauCeti.Floer.IsSmoothReferenceCylinder`) is a
smooth map `u : ℝ × ℝ → M` running along `γ` at `s = 0` and along `γ₀` at `s = 1`, with
`u (s, t + 1) = ψ (u (s, t))` for all `s` and `t`. The seam relation on all of `ℝ × ℝ`, not only at
`t = 1`, is what makes the torus swept out by two such cylinders smooth in the mapping torus. The
paths `u (s, ·)` form a path of seamed paths from `γ` to `γ₀`
(`TauCeti.Floer.IsSmoothReferenceCylinder.seamedPath`). Run backwards, it is a path in `C` from
`γ₀` to `γ`, whose class is a point of each cover over `γ`
(`TauCeti.Floer.IsSmoothReferenceCylinder.toTorusClassCover`,
`TauCeti.Floer.IsSmoothReferenceCylinder.toReferenceCylinderCover`).

Reference cylinders glue: a reference cylinder `u` from `γ` to `γ'` followed by a reference
cylinder `w` from `γ'` to `γ₀` is a reference cylinder from `γ` to `γ₀`
(`TauCeti.Floer.IsSmoothReferenceCylinder.rectangleTrans`), whose point is that of `w` continued
backwards along the path of seamed paths of `u`
(`TauCeti.Floer.IsSmoothReferenceCylinder.toUniversalCover_rectangleTrans`). The restriction of a
smooth seamed strip to `[s₀, s₁] × ℝ`, rescaled, is a reference cylinder between its edges
(`TauCeti.Floer.isSmoothReferenceCylinder_comp_prodMap_affine`); this is how a Floer cylinder
transports points of the covers from its output end to its input end.

Two reference cylinders `u` and `u'` from `γ` to `γ₀` give points related by the loop of seamed
paths that runs backwards through `u` and forwards through `u'`
(`TauCeti.Floer.IsSmoothReferenceCylinder.toUniversalCover_eq_smul`), so the difference of their
points in the fibre is the class of the torus this loop sweeps out
(`TauCeti.Floer.IsSmoothReferenceCylinder.toTorusClassCover_vsub_toTorusClassCover`). Glued with
a smooth reparametrization that rests at the seams (`TauCeti.rectangleTrans`), this loop is traced
by a smooth map, periodic in `s`, with the seam relation in `t`. Its area transgression, the period
of the vertical two-form induced by a closed `φ`-invariant two-form `σ`, for `ψ = φ⁻¹`, is
therefore the area it sweeps out
(`TauCeti.SmoothMappingTorus.areaTransgression_torusClassHom`):

`I_ω([u'] -ᵥ [u]) = ∫_u σ - ∫_{u'} σ`

(`IsSmoothReferenceCylinder.areaTransgression_toTorusClassCover_vsub_toTorusClassCover`). The two
cylinders start along the same path, so the Hamiltonian terms of their actions
`A_H(γ, u) = -∫_u σ - ∫₀¹ H(t, γ(t)) dt` (`TauCeti.cylinderAction`) agree, and

`A_H(γ, u') - A_H(γ, u) = I_ω([u'] -ᵥ [u])`

(`IsSmoothReferenceCylinder.cylinderAction_sub_cylinderAction_eq_areaTransgression`). On the
reference-cylinder cover of the area transgression `I_ω` and any `I_c`, the difference of the two
points is a class `g` of the period group `Γ ⊆ ℝ × ℤ`, and the actions differ by `g.1`
(`TauCeti.Floer.IsSmoothReferenceCylinder.cylinderAction_sub_cylinderAction_eq_fst`).

Consequently, once `γ` has one smooth reference cylinder `u₀`, the action descends to a function on
the fibre over `γ` of each cover (`TauCeti.Floer.IsSmoothReferenceCylinder.torusClassCoverAction`,
`TauCeti.Floer.IsSmoothReferenceCylinder.referenceCylinderCoverAction`): it is `A_H(γ, u)` at the
point of every smooth reference cylinder `u`, it does not depend on `u₀`, and it obeys the
recapping law

`A(g +ᵥ e) = A(e) + I_ω(g)`,

that is, it is an equivariant potential for the area transgression `I_ω` on the period group.
That every point of a fibre is the point of a smooth reference cylinder is shown in
`TauCeti/Geometry/Symplectic/Floer/Seamed/Smoothing.lean`
(`TauCeti.Floer.IsSmoothReferenceCylinder.exists_toTorusClassCover_eq`,
`TauCeti.Floer.IsSmoothReferenceCylinder.exists_toReferenceCylinderCover_eq`).

For a symplectic vector field `X_t` that need not be Hamiltonian, the Hamiltonian term gives way to
a flux term. Let `θ_t` be a family of closed one-forms, jointly `C¹` in the time and the point, such
as the forms `θ_(X,t) = ι_(X_t) σ`. The action of `γ` measured against `u` is then

`A_X(γ, u) = -∫_u σ - ∫₀¹ ∫₀¹ θ_t(∂_s u(s, t)) ds dt`

(`TauCeti.cylinderFluxAction`), minus the integral along the path of seamed paths `u (s, ·)` of
the closed action one-form `γ ↦ -∫₀¹ σ(∂_t γ, ·) dt + ∫₀¹ θ_t(·) dt`. At each time `t`, the glued
torus runs backwards along `s ↦ u (s, t)` and then forwards along `s ↦ u' (s, t)`, so the line
integral of `θ_t` along it is the one along `s ↦ u' (s, t)` minus the one along `s ↦ u (s, t)`
(`TauCeti.pathIntegral_rectangleTrans_comp_prodMap_one_sub`).
So the period character of the torus for the time average `θ_X = ∫₀¹ θ_t dt`, the swept integral of
the action one-form (`TauCeti.SmoothMappingTorus.periodCharacter_parametricIntegral_torusClassHom`),
is the difference of the actions:

`P_X([u'] -ᵥ [u]) = A_X(γ, u) - A_X(γ, u')`

(`IsSmoothReferenceCylinder.cylinderFluxAction_sub_cylinderFluxAction_eq_neg_periodCharacter`). The
action with a flux term therefore descends to a function on the fibre over `γ` of the torus-class
cover (`TauCeti.Floer.IsSmoothReferenceCylinder.torusClassCoverFluxAction`), which is `A_X(γ, u)`
at the point of every smooth reference cylinder `u`, does not depend on the cylinder used to define
it, and obeys the deck law

`A_X(g +ᵥ e) = A_X(e) - P_X(g)`

(`TauCeti.Floer.IsSmoothReferenceCylinder.torusClassCoverFluxAction_vadd`). For `θ_t = 0` the action
with a flux term is the action `A_0(γ, u) = -∫_u σ` and the period character is `-I_ω`
(`TauCeti.SmoothMappingTorus.periodCharacter_zero`), so the deck law is the recapping law above.

## Main definitions

* `TauCeti.Floer.IsSmoothReferenceCylinder`: smooth reference cylinders from `γ` to `γ₀`.
* `TauCeti.Floer.IsSmoothReferenceCylinder.seamedPath`: the path of seamed paths of a reference
  cylinder.
* `TauCeti.Floer.IsSmoothReferenceCylinder.toTorusClassCover`,
  `TauCeti.Floer.IsSmoothReferenceCylinder.toReferenceCylinderCover`: the points of the covers of
  a reference cylinder.
* `TauCeti.Floer.IsSmoothReferenceCylinder.torusClassCoverAction`,
  `TauCeti.Floer.IsSmoothReferenceCylinder.referenceCylinderCoverAction`: the action on a fibre of
  each cover.
* `TauCeti.Floer.IsSmoothReferenceCylinder.torusClassCoverFluxAction`: the action with a flux
  term on a fibre of the torus-class cover.

## Main results

* `TauCeti.Floer.isSmoothReferenceCylinder_comp_prodMap_affine`,
  `TauCeti.Floer.IsSmoothReferenceCylinder.rectangleTrans`: rescaled seamed strips and glued
  reference cylinders are reference cylinders.
* `TauCeti.Floer.IsSmoothReferenceCylinder.toUniversalCover_rectangleTrans`: the point of two glued
  reference cylinders is the point of the second continued along the first.
* `TauCeti.Floer.IsSmoothReferenceCylinder.toTorusClassCover_vsub_toTorusClassCover`: the points
  of two reference cylinders differ by the torus class of the loop they bound.
* `IsSmoothReferenceCylinder.areaTransgression_toTorusClassCover_vsub_toTorusClassCover`: the area
  transgression of that difference is the difference of the areas of the two cylinders.
* `IsSmoothReferenceCylinder.cylinderAction_sub_cylinderAction_eq_areaTransgression`,
  `TauCeti.Floer.IsSmoothReferenceCylinder.cylinderAction_sub_cylinderAction_eq_fst`: the
  recapping law of the action of reference cylinders on both covers.
* `TauCeti.Floer.IsSmoothReferenceCylinder.torusClassCoverAction_vadd`,
  `TauCeti.Floer.IsSmoothReferenceCylinder.referenceCylinderCoverAction_vadd`: the recapping law of
  the action on a fibre.
* `TauCeti.Floer.IsSmoothReferenceCylinder.periodCharacter_seamedTorusClassHom`,
  `IsSmoothReferenceCylinder.cylinderFluxAction_sub_cylinderFluxAction_eq_neg_periodCharacter`:
  the period character of the loop bounded by two reference cylinders is the difference of their
  actions with a flux term.
* `TauCeti.Floer.IsSmoothReferenceCylinder.torusClassCoverFluxAction_vadd`: the deck law of the
  action with a flux term on a fibre.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. 120 (1989),
  575–611, on the action of a symplectomorphism on the space of seamed paths.
* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic tori,
  I*, J. Symplectic Geom. 3 (2005), 221–311, §3.1, on the action on the covering space of the space
  of sections of the mapping torus and its deck law.
-/

public section

noncomputable section

open Set Function CategoryTheory AlgebraicTopology TauCeti.UniversalCover
open scoped Manifold ContDiff Topology.Homotopy

namespace TauCeti.Floer

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

variable (I) in
/-- A **smooth reference cylinder** from the `ψ`-seamed path `γ` to the `ψ`-seamed path `γ₀`: a
smooth map `u : ℝ × ℝ → M` running along `γ` at `s = 0` and along `γ₀` at `s = 1`, both over
`t ∈ [0, 1]`, with `u (s, t + 1) = ψ (u (s, t))` for all `s` and `t`. Every `u (s, ·)` is then a
`ψ`-seamed path. The seam relation is asked on all of `ℝ × ℝ`, so that the torus swept out by two
such cylinders is smooth across the seam; at `t = 1` and for `s ∈ [0, 1]` it is the seam condition
of the smooth seamed cylinders `TauCeti.IsSmoothSeamedCylinder`. -/
structure IsSmoothReferenceCylinder (ψ : M ≃ₜ M) (γ γ₀ : SeamedPath ψ) (u : ℝ × ℝ → M) :
    Prop where
  contMDiff : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ u
  apply_add_one (s t : ℝ) : u (s, t + 1) = ψ (u (s, t))
  apply_zero (t : unitInterval) : u (0, t) = γ.val t
  apply_one (t : unitInterval) : u (1, t) = γ₀.val t

/-- **A seamed strip is a reference cylinder between its edges.** If a smooth map `u` satisfies the
seam relation `u (s, t + 1) = ψ (u (s, t))` for all `s` and `t`, its restriction to
`[s₀, s₁] × ℝ`, rescaled to `[0, 1] × ℝ`, is a smooth reference cylinder from the seamed path
`u (s₀, ·)` to the seamed path `u (s₁, ·)`. -/
theorem isSmoothReferenceCylinder_comp_prodMap_affine {ψ : M ≃ₜ M} {γ γ' : SeamedPath ψ}
    {u : ℝ × ℝ → M} (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ u)
    (hseam : ∀ s t, u (s, t + 1) = ψ (u (s, t))) {s₀ s₁ : ℝ}
    (h₀ : ∀ t : unitInterval, u (s₀, t) = γ.val t) (h₁ : ∀ t : unitInterval, u (s₁, t) = γ'.val t) :
    IsSmoothReferenceCylinder I ψ γ γ' (u ∘ Prod.map (fun s ↦ s₀ + (s₁ - s₀) * s) id) where
  contMDiff := hu.comp (contMDiff_prodMap_affine s₀ s₁)
  apply_add_one s t := hseam _ t
  apply_zero t := by simpa using h₀ t
  apply_one t := by simpa using h₁ t

namespace IsSmoothReferenceCylinder

variable {ψ : M ≃ₜ M} {γ γ₀ : SeamedPath ψ} {u u' : ℝ × ℝ → M}

/-- Two reference cylinders from `γ` agree along `s = 0` for all times `t`. -/
theorem apply_zero_eq_apply_zero (hu : IsSmoothReferenceCylinder I ψ γ γ₀ u)
    (hu' : IsSmoothReferenceCylinder I ψ γ γ₀ u') (t : ℝ) : u (0, t) = u' (0, t) :=
  ψ.injective.eq_of_apply_add_one (g₁ := fun t ↦ u (0, t)) (g₂ := fun t ↦ u' (0, t))
    (fun t ↦ hu.apply_add_one 0 t) (fun t ↦ hu'.apply_add_one 0 t)
    (fun t ↦ (hu.apply_zero t).trans (hu'.apply_zero t).symm) t

/-- Two reference cylinders to `γ₀` agree along `s = 1` for all times `t`. -/
theorem apply_one_eq_apply_one (hu : IsSmoothReferenceCylinder I ψ γ γ₀ u)
    (hu' : IsSmoothReferenceCylinder I ψ γ γ₀ u') (t : ℝ) : u (1, t) = u' (1, t) :=
  ψ.injective.eq_of_apply_add_one (g₁ := fun t ↦ u (1, t)) (g₂ := fun t ↦ u' (1, t))
    (fun t ↦ hu.apply_add_one 1 t) (fun t ↦ hu'.apply_add_one 1 t)
    (fun t ↦ (hu.apply_one t).trans (hu'.apply_one t).symm) t

/-- Every curve `u (s, ·)` of a reference cylinder is `ψ`-seamed. -/
theorem seam (hu : IsSmoothReferenceCylinder I ψ γ γ₀ u) (s : ℝ) :
    u (s, 1) = ψ (u (s, 0)) := by
  simpa using hu.apply_add_one s 0

/-- A smooth reference cylinder is a smooth `ψ`-seamed cylinder from its initial curve to its final
curve. -/
theorem isSmoothSeamedCylinder (hu : IsSmoothReferenceCylinder I ψ γ γ₀ u) :
    IsSmoothSeamedCylinder I ψ (fun t ↦ u (0, t)) (fun t ↦ u (1, t)) u :=
  ⟨hu.contMDiff, fun _ ↦ rfl, fun _ _ ↦ rfl, fun s _ ↦ hu.seam s⟩

/-- A reference cylinder is continuous on the unit square. -/
private theorem continuous_uncurry (hu : IsSmoothReferenceCylinder I ψ γ γ₀ u) :
    Continuous fun p : unitInterval × unitInterval ↦ u (p.1, p.2) :=
  hu.contMDiff.continuous.comp (by fun_prop)

/-- **The path of seamed paths of a reference cylinder**: the seamed paths `u (s, ·)`, for
`s ∈ [0, 1]`, form a path from `γ` to `γ₀` in the space of `ψ`-seamed paths. -/
def seamedPath (hu : IsSmoothReferenceCylinder I ψ γ γ₀ u) : Path γ γ₀ :=
  SeamedPath.ofContinuousFamily (fun p ↦ u (p.1, p.2)) hu.continuous_uncurry (fun s ↦ hu.seam s)
    hu.apply_zero hu.apply_one

/-- At time `s`, the path of seamed paths of a reference cylinder is `u (s, ·)`. -/
@[simp]
theorem seamedPath_apply (hu : IsSmoothReferenceCylinder I ψ γ γ₀ u) (s t : unitInterval) :
    (hu.seamedPath s).val t = u (s, t) :=
  SeamedPath.ofContinuousFamily_apply _ _ _ _ _ s t

/-- The initial path of a reference cylinder lies in the path component of the final one. -/
theorem mem_pathComponent (hu : IsSmoothReferenceCylinder I ψ γ γ₀ u) : γ ∈ pathComponent γ₀ :=
  ⟨hu.seamedPath.symm⟩

section OfMem

variable {γ' : SeamedPath ψ}

/-- The initial path of a reference cylinder to a path of the component of `γ₀` lies in that
component. -/
theorem mem_pathComponent_of_mem_pathComponent (hu : IsSmoothReferenceCylinder I ψ γ γ' u)
    (hγ' : γ' ∈ pathComponent γ₀) : γ ∈ pathComponent γ₀ :=
  (pathComponent_congr hγ').subset hu.mem_pathComponent

/-- The path of seamed paths of a reference cylinder from `γ` to `γ'`, run backwards from `γ'` to
`γ` inside the path component of `γ₀` containing `γ'`. -/
def componentPathOfMem (hu : IsSmoothReferenceCylinder I ψ γ γ' u)
    (hγ' : γ' ∈ pathComponent γ₀) :
    Path (⟨γ', hγ'⟩ : pathComponent γ₀) ⟨γ, hu.mem_pathComponent_of_mem_pathComponent hγ'⟩ :=
  (Path.subtypeHomeomorphOfPathComponentSubset (pathComponent_congr hγ').subset).symm
    hu.seamedPath.symm

/-- At time `s`, the backwards path of a reference cylinder inside the component of `γ₀` is
`u (1 - s, ·)`. -/
@[simp]
theorem componentPathOfMem_apply (hu : IsSmoothReferenceCylinder I ψ γ γ' u)
    (hγ' : γ' ∈ pathComponent γ₀) (s t : unitInterval) :
    ((hu.componentPathOfMem hγ' s : SeamedPath ψ)).val t = u (1 - s, t) := by
  rw [componentPathOfMem, Path.coe_subtypeHomeomorphOfPathComponentSubset_symm_apply,
    Path.symm_apply, Function.comp_apply, seamedPath_apply, unitInterval.coe_symm_eq]

/-- In the space of seamed paths, the backwards path of a reference cylinder inside the component
of `γ₀` is its path of seamed paths, run backwards. -/
@[simp]
theorem map_componentPathOfMem (hu : IsSmoothReferenceCylinder I ψ γ γ' u)
    (hγ' : γ' ∈ pathComponent γ₀) :
    (hu.componentPathOfMem hγ').map continuous_subtypeVal = hu.seamedPath.symm :=
  Path.map_subtypeVal_subtypeHomeomorphOfPathComponentSubset_symm _ _

end OfMem

/-- The path of seamed paths of a reference cylinder, run backwards from `γ₀` to `γ` inside the
path component of `γ₀`. -/
def componentPath (hu : IsSmoothReferenceCylinder I ψ γ γ₀ u) :
    Path (pathComponentSelf γ₀) (⟨γ, hu.mem_pathComponent⟩ : pathComponent γ₀) :=
  hu.componentPathOfMem (mem_pathComponent_self γ₀)

/-- For a reference cylinder to `γ₀` itself, the backwards path inside the component of `γ₀` is
`TauCeti.Floer.IsSmoothReferenceCylinder.componentPath`. -/
@[simp]
theorem componentPathOfMem_self (hu : IsSmoothReferenceCylinder I ψ γ γ₀ u) :
    hu.componentPathOfMem (mem_pathComponent_self γ₀) = hu.componentPath :=
  (rfl)

/-- At time `s`, the backwards path of a reference cylinder is `u (1 - s, ·)`. -/
@[simp]
theorem componentPath_apply (hu : IsSmoothReferenceCylinder I ψ γ γ₀ u) (s t : unitInterval) :
    ((hu.componentPath s : SeamedPath ψ)).val t = u (1 - s, t) :=
  hu.componentPathOfMem_apply _ s t

/-- In the space of seamed paths, the backwards path of a reference cylinder is its path of seamed
paths, run backwards. -/
@[simp]
theorem map_componentPath (hu : IsSmoothReferenceCylinder I ψ γ γ₀ u) :
    hu.componentPath.map continuous_subtypeVal = hu.seamedPath.symm :=
  hu.map_componentPathOfMem _

/-- **The point of the universal cover of a reference cylinder**: the class of its path of seamed
paths, run backwards from `γ₀` to `γ` in the path component of `γ₀`. -/
def toUniversalCover (hu : IsSmoothReferenceCylinder I ψ γ γ₀ u) :
    UniversalCover (pathComponentSelf γ₀) :=
  UniversalCover.mk ⟨γ, hu.mem_pathComponent⟩ (Path.Homotopic.Quotient.mk hu.componentPath)

/-- The point of the universal cover of a reference cylinder is the class of its backwards path of
seamed paths. -/
theorem toUniversalCover_def (hu : IsSmoothReferenceCylinder I ψ γ γ₀ u) :
    hu.toUniversalCover =
      UniversalCover.mk ⟨γ, hu.mem_pathComponent⟩ (Path.Homotopic.Quotient.mk hu.componentPath) :=
  (rfl)

/-- The point of the universal cover of a reference cylinder from `γ` lies over `γ`. -/
@[simp]
theorem proj_toUniversalCover (hu : IsSmoothReferenceCylinder I ψ γ γ₀ u) :
    hu.toUniversalCover.proj = ⟨γ, hu.mem_pathComponent⟩ :=
  (rfl)

/-- **Two reference cylinders differ by the loop they bound.** The point of `u'` is obtained from
the point of `u` by the action of the loop of seamed paths that runs from `γ₀` backwards through `u`
to `γ`, and then forwards through `u'` back to `γ₀`. -/
theorem toUniversalCover_eq_smul (hu : IsSmoothReferenceCylinder I ψ γ γ₀ u)
    (hu' : IsSmoothReferenceCylinder I ψ γ γ₀ u') :
    hu'.toUniversalCover = FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (hu.componentPath.trans hu'.componentPath.symm)) •
        hu.toUniversalCover := by
  rw [toUniversalCover_def, toUniversalCover_def, smul_mk, FundamentalGroup.inv_def]
  congr 1
  rw [← Path.Homotopic.Quotient.mk_symm, Path.trans_symm, Path.symm_symm,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl]

/-! ### Gluing reference cylinders -/

section Glue

variable {γ' : SeamedPath ψ} {w : ℝ × ℝ → M}

/-- A reference cylinder to `γ'` and a reference cylinder from `γ'` agree along their common edge
for all times `t`. -/
theorem apply_one_eq_apply_zero (hu : IsSmoothReferenceCylinder I ψ γ γ' u)
    (hw : IsSmoothReferenceCylinder I ψ γ' γ₀ w) (t : ℝ) : u (1, t) = w (0, t) :=
  ψ.injective.eq_of_apply_add_one (g₁ := fun t ↦ u (1, t)) (g₂ := fun t ↦ w (0, t))
    (fun t ↦ hu.apply_add_one 1 t) (fun t ↦ hw.apply_add_one 0 t)
    (fun t ↦ (hu.apply_one t).trans (hw.apply_zero t).symm) t

/-- **Gluing reference cylinders.** The concatenation `TauCeti.rectangleTrans u w` of a smooth
reference cylinder `u` from `γ` to `γ'` and a smooth reference cylinder `w` from `γ'` to `γ₀` is a
smooth reference cylinder from `γ` to `γ₀`. -/
protected theorem rectangleTrans (hu : IsSmoothReferenceCylinder I ψ γ γ' u)
    (hw : IsSmoothReferenceCylinder I ψ γ' γ₀ w) :
    IsSmoothReferenceCylinder I ψ γ γ₀ (rectangleTrans u w) where
  contMDiff := contMDiff_rectangleTrans hu.contMDiff hw.contMDiff (apply_one_eq_apply_zero hu hw)
  apply_add_one s t := by
    rcases lt_or_ge s (2 / 3) with h | h
    · rw [rectangleTrans_eq_left (apply_one_eq_apply_zero hu hw) h,
        rectangleTrans_eq_left (apply_one_eq_apply_zero hu hw) h]
      simp only [Function.comp_apply, Prod.map_apply, id_eq, hu.apply_add_one]
    · rw [rectangleTrans_eq_right (apply_one_eq_apply_zero hu hw) (by simp only; linarith),
        rectangleTrans_eq_right (apply_one_eq_apply_zero hu hw) (by simp only; linarith)]
      simp only [Function.comp_apply, Prod.map_apply, id_eq, hw.apply_add_one]
  apply_zero t := by rw [rectangleTrans_apply_zero, hu.apply_zero]
  apply_one t := by rw [rectangleTrans_apply_one, hw.apply_one]

/-- The path of seamed paths of two glued reference cylinders is the concatenation of their paths
of seamed paths, reparametrized by `Path.transReparam id id`, at the speeds of
`TauCeti.rectangleTrans`. -/
private theorem seamedPath_rectangleTrans (hu : IsSmoothReferenceCylinder I ψ γ γ' u)
    (hw : IsSmoothReferenceCylinder I ψ γ' γ₀ w) :
    (hu.rectangleTrans hw).seamedPath = (hu.seamedPath.trans hw.seamedPath).reparam
      (Path.transReparam id id) Path.continuous_transReparam_id_id
      (Path.transReparam_zero le_rfl) (Path.transReparam_one le_rfl) := by
  refine Path.ext <| funext fun s ↦ Subtype.ext <| ContinuousMap.ext fun t ↦ ?_
  rw [seamedPath_apply, rectangleTrans_apply_eq_ite (apply_one_eq_apply_zero hu hw),
    Path.coe_reparam, Function.comp_apply, Path.trans_apply]
  split_ifs <;> rw [seamedPath_apply]

/-- **The backwards path of two glued reference cylinders.** Inside the path component of `γ₀`,
the backwards path of the concatenation of a reference cylinder `u` from `γ` to `γ'` and a
reference cylinder `w` from `γ'` to `γ''` is homotopic to the backwards path of `w`, followed by
the backwards path of `u`. -/
theorem mk_componentPathOfMem_rectangleTrans {γ'' : SeamedPath ψ}
    (hu : IsSmoothReferenceCylinder I ψ γ γ' u) (hw : IsSmoothReferenceCylinder I ψ γ' γ'' w)
    (hγ'' : γ'' ∈ pathComponent γ₀) :
    Path.Homotopic.Quotient.mk ((hu.rectangleTrans hw).componentPathOfMem hγ'') =
      Path.Homotopic.Quotient.mk ((hw.componentPathOfMem hγ'').trans
        (hu.componentPathOfMem (hw.mem_pathComponent_of_mem_pathComponent hγ''))) := by
  refine Path.Homotopic.Quotient.eq.2 (homotopic_pathComponent_of_map_subtypeVal_homotopic γ₀ ?_)
  -- In the space of seamed paths both paths are the concatenation of the two paths of seamed
  -- paths, run backwards, the first one reparametrized.
  rw [Path.map_trans, map_componentPathOfMem, map_componentPathOfMem, map_componentPathOfMem,
    ← Path.trans_symm, seamedPath_rectangleTrans hu hw]
  exact ⟨(Path.Homotopy.reparam _ _ _ _ _).symm₂.symm⟩

/-- **The point of two glued reference cylinders is a transport.** The point of the universal cover
of the concatenation of a reference cylinder `u` from `γ` to `γ'` and a reference cylinder `w` from
`γ'` to `γ₀` is the class of the path that runs from `γ₀` backwards through `w` to `γ'`, and then
backwards through `u` to `γ`: it is obtained from the point of `w` by continuing along the path of
seamed paths of `u`, run backwards. -/
theorem toUniversalCover_rectangleTrans (hu : IsSmoothReferenceCylinder I ψ γ γ' u)
    (hw : IsSmoothReferenceCylinder I ψ γ' γ₀ w) :
    (hu.rectangleTrans hw).toUniversalCover =
      UniversalCover.mk ⟨γ, (hu.rectangleTrans hw).mem_pathComponent⟩
        (Path.Homotopic.Quotient.mk
          (hw.componentPath.trans (hu.componentPathOfMem hw.mem_pathComponent))) :=
  congrArg _ (mk_componentPathOfMem_rectangleTrans hu hw (mem_pathComponent_self γ₀))

end Glue

/-! ### The points of the covers -/

/-- **The point of the torus-class cover of a reference cylinder**, in the fibre over `γ`: the
class of its path of seamed paths, run backwards from `γ₀` to `γ`. -/
def toTorusClassCover (hu : IsSmoothReferenceCylinder I ψ γ γ₀ u) :
    torusClassCoverProj γ₀ ⁻¹' {⟨γ, hu.mem_pathComponent⟩} :=
  ⟨Quotient.mk'' hu.toUniversalCover, subgroupQuotientProj_mk _ _ _⟩

/-- The point of the torus-class cover of a reference cylinder is the image of its point of the
universal cover. -/
theorem coe_toTorusClassCover (hu : IsSmoothReferenceCylinder I ψ γ γ₀ u) :
    (hu.toTorusClassCover : TorusClassCover γ₀) = Quotient.mk'' hu.toUniversalCover :=
  (rfl)

variable (Iω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of (MappingTorus ψ)) →+ ℝ)
  (Ic : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of (MappingTorus ψ)) →+ ℤ)

/-- **The point of the reference-cylinder cover of a reference cylinder**, in the fibre over `γ`:
the class of its path of seamed paths, run backwards from `γ₀` to `γ`. -/
def toReferenceCylinderCover (hu : IsSmoothReferenceCylinder I ψ γ γ₀ u) :
    referenceCylinderCoverProj γ₀ Iω Ic ⁻¹' {⟨γ, hu.mem_pathComponent⟩} :=
  ⟨Quotient.mk'' hu.toUniversalCover, subgroupQuotientProj_mk _ _ _⟩

/-- The point of the reference-cylinder cover of a reference cylinder is the image of its point of
the universal cover. -/
theorem coe_toReferenceCylinderCover (hu : IsSmoothReferenceCylinder I ψ γ γ₀ u) :
    (hu.toReferenceCylinderCover Iω Ic : ReferenceCylinderCover γ₀ Iω Ic) =
      Quotient.mk'' hu.toUniversalCover :=
  (rfl)

/-- The point of the reference-cylinder cover of a reference cylinder is the image of the point of
the fibre of the universal cover of that cylinder. -/
theorem toReferenceCylinderCover_eq_fiberMk (hu : IsSmoothReferenceCylinder I ψ γ γ₀ u) :
    hu.toReferenceCylinderCover Iω Ic =
      ReferenceCylinderCover.fiberMk γ₀ Iω Ic ⟨hu.toUniversalCover, hu.proj_toUniversalCover⟩ :=
  Subtype.ext <| by rw [coe_toReferenceCylinderCover, ReferenceCylinderCover.coe_fiberMk]

section Fiber

variable [LocallyPathConnectedSpace (pathComponent γ₀)]
  [SemilocallySimplyConnectedSpace (pathComponent γ₀)]

/-- **The points of two reference cylinders differ by the torus class of the loop they bound**:
the loop of seamed paths that runs from `γ₀` backwards through `u` to `γ`, and forwards through
`u'` back to `γ₀`. -/
theorem toTorusClassCover_vsub_toTorusClassCover (hu : IsSmoothReferenceCylinder I ψ γ γ₀ u)
    (hu' : IsSmoothReferenceCylinder I ψ γ γ₀ u') :
    hu'.toTorusClassCover -ᵥ hu.toTorusClassCover =
      seamedTorusClass γ₀ (Additive.ofMul (HomotopyGroup.pi1MulEquivFundamentalGroup.symm
        (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk (hu.componentPath.trans hu'.componentPath.symm))))) :=
  TorusClassCover.vsub_mk_of_eq_smul γ₀ _
    (by rw [MulEquiv.apply_symm_apply]; exact toUniversalCover_eq_smul hu hu') _ _

/-- **The points of two reference cylinders differ by the period class of the loop they bound**:
the loop of seamed paths that runs from `γ₀` backwards through `u` to `γ`, and forwards through
`u'` back to `γ₀`. -/
theorem toReferenceCylinderCover_vsub_toReferenceCylinderCover
    (hu : IsSmoothReferenceCylinder I ψ γ γ₀ u) (hu' : IsSmoothReferenceCylinder I ψ γ γ₀ u') :
    hu'.toReferenceCylinderCover Iω Ic -ᵥ hu.toReferenceCylinderCover Iω Ic =
      seamedPeriodClass γ₀ Iω Ic (Additive.ofMul (HomotopyGroup.pi1MulEquivFundamentalGroup.symm
        (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk (hu.componentPath.trans hu'.componentPath.symm))))) :=
  ReferenceCylinderCover.vsub_mk_of_eq_smul γ₀ _
    (by rw [MulEquiv.apply_symm_apply]; exact toUniversalCover_eq_smul hu hu') _ _

end Fiber

end IsSmoothReferenceCylinder

/-! ### The torus swept out by two reference cylinders -/

section Glue

/-- The loop glued from two maps `u` and `u'` starting along the same curve: for `s ∈ [0, 1]` it
runs backwards through `u` and then forwards through `u'`, reparametrized by the collared smooth
transition `TauCeti.collaredSmoothTransition` so that it rests at the seams, and it is continued
`1`-periodically in `s`. -/
private def glueTorus (u u' : ℝ × ℝ → M) (z : ℝ × ℝ) : M :=
  rectangleTrans (u ∘ Prod.map (fun s ↦ 1 - s) id) u'
    (collaredSmoothTransition (Int.fract z.1), z.2)

/-- The parameter of the concatenated path `(u backwards) * u'` at which the glued loop is at time
`s`: the reparametrization `Path.transReparam id id`, under which a concatenation runs at the speeds
of `TauCeti.rectangleTrans`, after the collared smooth transition. -/
private def loopParamI (s : unitInterval) : unitInterval :=
  Path.transReparam id id (collaredSmoothTransitionUnit s)

private theorem continuous_loopParamI : Continuous loopParamI :=
  Path.continuous_transReparam_id_id.comp
    (continuous_collaredSmoothTransitionUnit.comp continuous_subtypeVal)

private theorem loopParamI_zero : loopParamI 0 = 0 := by
  rw [loopParamI, Set.Icc.coe_zero, collaredSmoothTransitionUnit_eq_zero_of_le (by norm_num),
    Path.transReparam_zero le_rfl]

private theorem loopParamI_one : loopParamI 1 = 1 := by
  rw [loopParamI, Set.Icc.coe_one, collaredSmoothTransitionUnit_eq_one_of_ge (by norm_num),
    Path.transReparam_one le_rfl]

end Glue

namespace IsSmoothReferenceCylinder

section GlueCylinders

variable {ψ : M ≃ₜ M} {γ γ₀ : SeamedPath ψ} {u u' : ℝ × ℝ → M}

/-- The two cylinders glued into a torus share their initial curve. -/
private theorem glue_edge (hu : IsSmoothReferenceCylinder I ψ γ γ₀ u)
    (hu' : IsSmoothReferenceCylinder I ψ γ γ₀ u') (t : ℝ) :
    (u ∘ Prod.map (fun s ↦ 1 - s) id) (1, t) = u' (0, t) := by
  simpa using apply_zero_eq_apply_zero hu hu' t

/-- The concatenation of the first reference cylinder, run backwards, with the second is smooth. -/
private theorem contMDiff_rectangleTrans_glue (hu : IsSmoothReferenceCylinder I ψ γ γ₀ u)
    (hu' : IsSmoothReferenceCylinder I ψ γ γ₀ u') :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (rectangleTrans (u ∘ Prod.map (fun s ↦ 1 - s) id) u') :=
  contMDiff_rectangleTrans
    (hu.contMDiff.comp ((contDiff_const.sub contDiff_id).prodMap contDiff_id).contMDiff)
    hu'.contMDiff (glue_edge hu hu')

/-- The map glued from two reference cylinders is smooth. -/
private theorem contMDiff_glueTorus (hu : IsSmoothReferenceCylinder I ψ γ γ₀ u)
    (hu' : IsSmoothReferenceCylinder I ψ γ γ₀ u') :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (glueTorus u u') := by
  -- The map `(t, s) ↦ R (τ s, t)` is smooth, and periodic near `s = 0`, where it rests at the
  -- common final curve of the two cylinders.
  have hG : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞ fun w : ℝ × ℝ ↦
      rectangleTrans (u ∘ Prod.map (fun s ↦ 1 - s) id) u' (collaredSmoothTransition w.2, w.1) :=
    contMDiff_prod_modelWithCornersSelf_iff.2 <| (contMDiff_rectangleTrans_glue hu hu').comp
      (((contDiff_collaredSmoothTransition le_rfl).comp contDiff_snd).prodMk contDiff_fst).contMDiff
  have hper := hG.comp_fract_snd (ε := 1 / 4) (by norm_num) fun t s hs₀ hs₁ ↦ by
    rw [collaredSmoothTransition_eq_one_of_ge (by linarith),
      collaredSmoothTransition_eq_zero_of_le (by linarith), rectangleTrans_apply_one,
      rectangleTrans_apply_zero]
    simpa using (apply_one_eq_apply_one hu hu' t).symm
  exact (contMDiff_prod_modelWithCornersSelf_iff.1 hper).comp
    (contDiff_snd.prodMk contDiff_fst).contMDiff

/-- The map glued from two reference cylinders satisfies the seam relation. -/
private theorem glueTorus_apply_add_one (hu : IsSmoothReferenceCylinder I ψ γ γ₀ u)
    (hu' : IsSmoothReferenceCylinder I ψ γ γ₀ u') (s t : ℝ) :
    glueTorus u u' (s, t + 1) = ψ (glueTorus u u' (s, t)) := by
  rw [glueTorus, glueTorus]
  rcases lt_or_ge (collaredSmoothTransition (Int.fract s)) (2 / 3) with h | h
  · rw [rectangleTrans_eq_left (glue_edge hu hu') h, rectangleTrans_eq_left (glue_edge hu hu') h]
    simp only [Function.comp_apply, Prod.map_apply, id_eq, hu.apply_add_one]
  · rw [rectangleTrans_eq_right (glue_edge hu hu') (by linarith),
      rectangleTrans_eq_right (glue_edge hu hu') (by linarith)]
    simp only [Function.comp_apply, Prod.map_apply, id_eq, hu'.apply_add_one]

/-- On the unit square, the map glued from two reference cylinders is their concatenation
reparametrized to rest at the seams. -/
private theorem glueTorus_eq (hu : IsSmoothReferenceCylinder I ψ γ γ₀ u)
    (hu' : IsSmoothReferenceCylinder I ψ γ γ₀ u') {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    glueTorus u u' (s, t) =
      rectangleTrans (u ∘ Prod.map (fun s ↦ 1 - s) id) u' (collaredSmoothTransition s, t) := by
  rcases hs.2.lt_or_eq with h | rfl
  · rw [glueTorus, Int.fract_eq_self.2 ⟨hs.1, h⟩]
  · rw [glueTorus, Int.fract_one, collaredSmoothTransition_eq_zero_of_le (by norm_num),
      collaredSmoothTransition_eq_one_of_ge (by norm_num), rectangleTrans_apply_zero,
      rectangleTrans_apply_one]
    simpa using apply_one_eq_apply_one hu hu' t

/-- The concatenation of the backwards path of `u` with the path of `u'` runs through `u` on
`[0, 1/2]` and through `u'` on `[1/2, 1]`. -/
private theorem trans_componentPath_apply (hu : IsSmoothReferenceCylinder I ψ γ γ₀ u)
    (hu' : IsSmoothReferenceCylinder I ψ γ γ₀ u') (x t : unitInterval) :
    (((hu.componentPath.trans hu'.componentPath.symm) x : SeamedPath ψ)).val t =
      if (x : ℝ) ≤ 1 / 2 then u (1 - 2 * x, t) else u' (2 * x - 1, t) := by
  rw [Path.trans_apply]
  split_ifs with h
  · rw [componentPath_apply]
  · rw [Path.symm_apply, Function.comp_apply, componentPath_apply, unitInterval.coe_symm_eq,
      sub_sub_cancel]

/-- At the parameter `Path.transReparam id id c`, the concatenation of the backwards path of `u`
with the path of `u'` is the curve of `rectangleTrans (u ∘ (1 - ·)) u'` at `c`. -/
theorem trans_componentPath_transReparam_apply (hu : IsSmoothReferenceCylinder I ψ γ γ₀ u)
    (hu' : IsSmoothReferenceCylinder I ψ γ γ₀ u') (c t : unitInterval) :
    (((hu.componentPath.trans hu'.componentPath.symm) (Path.transReparam id id c) :
      SeamedPath ψ)).val t = rectangleTrans (u ∘ Prod.map (fun s ↦ 1 - s) id) u' (c, t) := by
  rw [trans_componentPath_apply, rectangleTrans_apply_eq_ite (glue_edge hu hu')]
  simp only [Function.comp_apply, Prod.map_apply, id_eq]

/-- The concatenation at the parameter `loopParamI s` is the glued map at time `s`. -/
private theorem trans_componentPath_loopParamI (hu : IsSmoothReferenceCylinder I ψ γ γ₀ u)
    (hu' : IsSmoothReferenceCylinder I ψ γ γ₀ u') (s t : unitInterval) :
    (((hu.componentPath.trans hu'.componentPath.symm) (loopParamI s) : SeamedPath ψ)).val t =
      glueTorus u u' (s, t) := by
  rw [loopParamI, trans_componentPath_transReparam_apply, glueTorus_eq hu hu' s.property,
    coe_collaredSmoothTransitionUnit_eq]

/-- The loop of seamed paths bounded by two reference cylinders, which runs from `γ₀` backwards
through `u` to `γ` and forwards through `u'` back to `γ₀`, reparametrized by `f`. -/
def transLoop (hu : IsSmoothReferenceCylinder I ψ γ γ₀ u)
    (hu' : IsSmoothReferenceCylinder I ψ γ γ₀ u') (f : unitInterval → unitInterval)
    (hf : Continuous f) (hf₀ : f 0 = 0) (hf₁ : f 1 = 1) : Ω^ (Fin 1) (SeamedPath ψ) γ₀ :=
  GenLoop.map ⟨Subtype.val, continuous_subtypeVal⟩ rfl ((genLoopEquivOfUnique (Fin 1)).symm
    ((hu.componentPath.trans hu'.componentPath.symm).reparam f hf hf₀ hf₁))

/-- At time `s`, the loop bounded by two reference cylinders, reparametrized by `f`, is the
concatenation of their paths at `f s`. -/
theorem transLoop_apply (hu : IsSmoothReferenceCylinder I ψ γ γ₀ u)
    (hu' : IsSmoothReferenceCylinder I ψ γ γ₀ u') {f : unitInterval → unitInterval}
    (hf : Continuous f) (hf₀ : f 0 = 0) (hf₁ : f 1 = 1) (s : unitInterval) :
    (transLoop hu hu' f hf hf₀ hf₁ fun _ ↦ s : SeamedPath ψ) =
      ((hu.componentPath.trans hu'.componentPath.symm) (f s) : SeamedPath ψ) := by
  rw [transLoop, GenLoop.map_apply, ContinuousMap.coe_mk, GenLoop.genLoopEquivOfUnique_symm_apply,
    Path.coe_reparam, Function.comp_apply]

/-- The class of the loop of seamed paths bounded by two reference cylinders, under any
reparametrization, is the image of the class of the loop `(u backwards) * u'` in the path component
of `γ₀`. -/
theorem mk_transLoop (hu : IsSmoothReferenceCylinder I ψ γ γ₀ u)
    (hu' : IsSmoothReferenceCylinder I ψ γ γ₀ u') {f : unitInterval → unitInterval}
    (hf : Continuous f) (hf₀ : f 0 = 0) (hf₁ : f 1 = 1) :
    (⟦transLoop hu hu' f hf hf₀ hf₁⟧ : HomotopyGroup (Fin 1) (SeamedPath ψ) γ₀) =
      HomotopyGroup.map (⟨Subtype.val, continuous_subtypeVal⟩ :
        C(pathComponent γ₀, SeamedPath ψ)) rfl
          (HomotopyGroup.pi1MulEquivFundamentalGroup.symm (FundamentalGroup.fromPath
            (Path.Homotopic.Quotient.mk (hu.componentPath.trans hu'.componentPath.symm)))) := by
  set L := hu.componentPath.trans hu'.componentPath.symm
  have hL : Path.Homotopic.Quotient.mk L = Path.Homotopic.Quotient.mk (L.reparam f hf hf₀ hf₁) :=
    Path.Homotopic.Quotient.eq.2 ⟨Path.Homotopy.reparam _ _ _ _ _⟩
  rw [hL, HomotopyGroup.pi1MulEquivFundamentalGroup_symm_fromPath_mk, HomotopyGroup.map_mk,
    transLoop]
  -- Both sides are now the same class, the right one presented through the quotient of
  -- `GenLoop.Homotopic.setoid` and the left one through `HomotopyGroup`.
  rfl

/-- The loop of seamed paths bounded by two reference cylinders, reparametrized by `loopParamI` so
that it is traced by the glued map. -/
private def glueLoop (hu : IsSmoothReferenceCylinder I ψ γ γ₀ u)
    (hu' : IsSmoothReferenceCylinder I ψ γ γ₀ u') : Ω^ (Fin 1) (SeamedPath ψ) γ₀ :=
  transLoop hu hu' loopParamI continuous_loopParamI loopParamI_zero loopParamI_one

/-- At time `s`, the loop bounded by two reference cylinders is the glued map at time `s`. -/
private theorem glueLoop_apply (hu : IsSmoothReferenceCylinder I ψ γ γ₀ u)
    (hu' : IsSmoothReferenceCylinder I ψ γ γ₀ u') (s t : unitInterval) :
    ((glueLoop hu hu' fun _ ↦ s : SeamedPath ψ)).val t = glueTorus u u' (s, t) := by
  rw [glueLoop, transLoop_apply]
  exact trans_componentPath_loopParamI hu hu' s t

/-- The torus class of the loop bounded by two reference cylinders is the torus class of its
reparametrization traced by the glued map. -/
private theorem seamedTorusClassHom_eq_torusClassHom_glueLoop
    (hu : IsSmoothReferenceCylinder I ψ γ γ₀ u) (hu' : IsSmoothReferenceCylinder I ψ γ γ₀ u') :
    seamedTorusClassHom γ₀ (Additive.ofMul (HomotopyGroup.pi1MulEquivFundamentalGroup.symm
      (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (hu.componentPath.trans hu'.componentPath.symm))))) =
      SeamedPath.torusClassHom ψ γ₀ (Additive.ofMul ⟦glueLoop hu hu'⟧) := by
  rw [seamedTorusClassHom_apply, toMul_ofMul, glueLoop, mk_transLoop]

/-- Two reference cylinders from `γ` give the same Hamiltonian term of the action, so their actions
differ by the area of the first minus the area of the second. -/
private theorem cylinderAction_sub_cylinderAction_eq_rectangleIntegral_sub
    (hu : IsSmoothReferenceCylinder I ψ γ γ₀ u)
    (hu' : IsSmoothReferenceCylinder I ψ γ γ₀ u') (σ : RoughForm I M ℝ 2) (Ham : ℝ → M → ℝ) :
    cylinderAction σ Ham u' - cylinderAction σ Ham u =
      rectangleIntegral σ u (0, 0) (1, 1) - rectangleIntegral σ u' (0, 0) (1, 1) := by
  simp only [cylinderAction_def, apply_zero_eq_apply_zero hu hu']
  ring

end GlueCylinders

section Area

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M]
  [SigmaCompactSpace M] {φ : M ≃ₘ⟮I, I⟯ M} {σ : SmoothTwoForm I M}
  {γ γ₀ : SeamedPath φ.toHomeomorph.symm} {u u' : ℝ × ℝ → M}

omit [FiniteDimensional ℝ E] [T2Space M] [LocallyCompactSpace M] [SigmaCompactSpace M] in
/-- The area of the map glued from two reference cylinders is the area of the second minus the area
of the first. -/
private theorem rectangleIntegral_glueTorus
    (hu : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u)
    (hu' : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u') :
    rectangleIntegral σ.val (glueTorus u u') (0, 0) (1, 1) =
      rectangleIntegral σ.val u' (0, 0) (1, 1) - rectangleIntegral σ.val u (0, 0) (1, 1) := by
  have hσ : IsSmoothForm I 0 σ.val := σ.isSmoothForm.of_le (by simp)
  have hu₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u := hu.contMDiff.of_le (by simp)
  have hu'₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u' := hu'.contMDiff.of_le (by simp)
  have hR : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 (rectangleTrans (u ∘ Prod.map (fun s ↦ 1 - s) id) u') :=
    (contMDiff_rectangleTrans_glue hu hu').of_le (by simp)
  -- On the unit square, the glued map is the concatenation reparametrized in `s`.
  rw [rectangleIntegral_congr (v := rectangleTrans (u ∘ Prod.map (fun s ↦ 1 - s) id) u' ∘
      Prod.map collaredSmoothTransition id) fun z hz ↦ by
        simp only [uIcc_of_le (zero_le_one' ℝ), Set.mem_prod] at hz
        exact glueTorus_eq hu hu' hz.1 z.2,
    rectangleIntegral_comp_prodMap_of_contDiff hσ hR (contDiff_collaredSmoothTransition (by simp)),
    collaredSmoothTransition_eq_zero_of_le (by norm_num),
    collaredSmoothTransition_eq_one_of_ge (by norm_num),
    rectangleIntegral_rectangleTrans_comp_prodMap_one_sub hσ hu₁ hu'₁
      (apply_zero_eq_apply_zero hu hu')]

variable (hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ) (hσc : σ.IsClosed)

/-- **The area transgression of the loop bounded by two reference cylinders is the difference of
their areas.** For a closed two-form `σ` preserved by `φ`, the loop of `φ⁻¹`-seamed paths that runs
from `γ₀` backwards through `u` to `γ` and forwards through `u'` back to `γ₀` sweeps out a torus in
the mapping torus whose area transgression is `∫_u σ - ∫_{u'} σ`. -/
theorem areaTransgression_seamedTorusClassHom
    (hu : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u)
    (hu' : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u') :
    SmoothMappingTorus.areaTransgression hσ hσc (seamedTorusClassHom γ₀ (Additive.ofMul
      (HomotopyGroup.pi1MulEquivFundamentalGroup.symm (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (hu.componentPath.trans hu'.componentPath.symm)))))) =
      rectangleIntegral σ.val u (0, 0) (1, 1) - rectangleIntegral σ.val u' (0, 0) (1, 1) := by
  rw [seamedTorusClassHom_eq_torusClassHom_glueLoop,
    SmoothMappingTorus.areaTransgression_torusClassHom hσ hσc (contMDiff_glueTorus hu hu')
      (fun s t ↦ by rw [glueTorus_apply_add_one hu hu', Diffeomorph.coe_toHomeomorph_symm])
      (fun s t ↦ by simp only [glueTorus, Int.fract_add_one]) _ (glueLoop_apply hu hu'),
    rectangleIntegral_glueTorus hu hu', neg_sub]

section Fiber

variable [LocallyPathConnectedSpace (pathComponent γ₀)]
  [SemilocallySimplyConnectedSpace (pathComponent γ₀)]

/-- **The area transgression of the difference of the points of two reference cylinders** on the
torus-class cover is the area of the first minus the area of the second. -/
theorem areaTransgression_toTorusClassCover_vsub_toTorusClassCover
    (hu : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u)
    (hu' : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u') :
    SmoothMappingTorus.areaTransgression hσ hσc
        (hu'.toTorusClassCover -ᵥ hu.toTorusClassCover : seamedTorusClassGroup γ₀) =
      rectangleIntegral σ.val u (0, 0) (1, 1) - rectangleIntegral σ.val u' (0, 0) (1, 1) := by
  rw [toTorusClassCover_vsub_toTorusClassCover, coe_seamedTorusClass,
    areaTransgression_seamedTorusClassHom]

/-- **The recapping law of the action on the torus-class cover.** The actions
`A_H(γ, u) = -∫_u σ - ∫₀¹ H(t, γ(t)) dt` of two reference cylinders from `γ` to `γ₀` differ by the
area transgression of the difference of their points on the torus-class cover. -/
theorem cylinderAction_sub_cylinderAction_eq_areaTransgression
    (hu : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u)
    (hu' : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u') (Ham : ℝ → M → ℝ) :
    cylinderAction σ.val Ham u' - cylinderAction σ.val Ham u =
      SmoothMappingTorus.areaTransgression hσ hσc
        (hu'.toTorusClassCover -ᵥ hu.toTorusClassCover : seamedTorusClassGroup γ₀) := by
  rw [cylinderAction_sub_cylinderAction_eq_rectangleIntegral_sub hu hu' σ.val,
    areaTransgression_toTorusClassCover_vsub_toTorusClassCover]

/-- **The recapping law of the action on the reference-cylinder cover.** On the reference-cylinder
cover of the area transgression and any `Ic`, the actions `A_H(γ, u) = -∫_u σ - ∫₀¹ H(t, γ(t)) dt`
of two reference cylinders from `γ` to `γ₀` differ by the area of the class of the period group by
which their points differ. -/
theorem cylinderAction_sub_cylinderAction_eq_fst
    (Ic : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of (MappingTorus φ.toHomeomorph.symm)) →+ ℤ)
    (hu : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u)
    (hu' : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u') (Ham : ℝ → M → ℝ) :
    cylinderAction σ.val Ham u' - cylinderAction σ.val Ham u =
      ((hu'.toReferenceCylinderCover (SmoothMappingTorus.areaTransgression hσ hσc) Ic -ᵥ
        hu.toReferenceCylinderCover (SmoothMappingTorus.areaTransgression hσ hσc) Ic :
          seamedPeriodGroup γ₀ _ Ic) : ℝ × ℤ).1 := by
  rw [cylinderAction_sub_cylinderAction_eq_rectangleIntegral_sub hu hu' σ.val,
    toReferenceCylinderCover_vsub_toReferenceCylinderCover,
    coe_seamedPeriodClass, fst_seamedPeriodHom, ← seamedTorusClassHom_apply,
    areaTransgression_seamedTorusClassHom]

/-! #### The action on a fibre of the torus-class cover -/

/-- **The action on a fibre of the torus-class cover.** Given one smooth reference cylinder `u`
from `γ` to `γ₀`, the action of a point `e` of the fibre over `γ` is `A_H(γ, u)` plus the area
transgression of the class by which `e` differs from the point of `u`. It is `A_H(γ, u')` at the
point of every smooth reference cylinder `u'`
(`TauCeti.Floer.IsSmoothReferenceCylinder.torusClassCoverAction_toTorusClassCover`), and it does
not depend on `u`
(`TauCeti.Floer.IsSmoothReferenceCylinder.torusClassCoverAction_eq_torusClassCoverAction`). -/
def torusClassCoverAction (hu : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u)
    (Ham : ℝ → M → ℝ) (e : torusClassCoverProj γ₀ ⁻¹' {⟨γ, hu.mem_pathComponent⟩}) : ℝ :=
  cylinderAction σ.val Ham u +
    SmoothMappingTorus.areaTransgression hσ hσc
      (e -ᵥ hu.toTorusClassCover : seamedTorusClassGroup γ₀)

/-- The defining formula of the action on a fibre of the torus-class cover. -/
theorem torusClassCoverAction_def (hu : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u)
    (Ham : ℝ → M → ℝ) (e : torusClassCoverProj γ₀ ⁻¹' {⟨γ, hu.mem_pathComponent⟩}) :
    hu.torusClassCoverAction hσ hσc Ham e = cylinderAction σ.val Ham u +
      SmoothMappingTorus.areaTransgression hσ hσc
        (e -ᵥ hu.toTorusClassCover : seamedTorusClassGroup γ₀) :=
  (rfl)

/-- The action on a fibre of the torus-class cover is the action of the reference cylinder at its
point. -/
@[simp]
theorem torusClassCoverAction_toTorusClassCover
    (hu : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u)
    (hu' : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u') (Ham : ℝ → M → ℝ) :
    hu.torusClassCoverAction hσ hσc Ham hu'.toTorusClassCover = cylinderAction σ.val Ham u' := by
  have h := cylinderAction_sub_cylinderAction_eq_areaTransgression hσ hσc hu hu' Ham
  rw [torusClassCoverAction_def]
  linarith

/-- **The recapping law of the action on a fibre of the torus-class cover**: translating a point by
a class `g` of the deck group raises its action by the area transgression of `g`. -/
theorem torusClassCoverAction_vadd (hu : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u)
    (Ham : ℝ → M → ℝ) (g : seamedTorusClassGroup γ₀)
    (e : torusClassCoverProj γ₀ ⁻¹' {⟨γ, hu.mem_pathComponent⟩}) :
    hu.torusClassCoverAction hσ hσc Ham (g +ᵥ e) =
      hu.torusClassCoverAction hσ hσc Ham e + SmoothMappingTorus.areaTransgression hσ hσc g := by
  rw [torusClassCoverAction_def, torusClassCoverAction_def, vadd_vsub_assoc, AddSubgroup.coe_add,
    map_add]
  ring

/-- The action on a fibre of the torus-class cover does not depend on the reference cylinder used
to define it. -/
theorem torusClassCoverAction_eq_torusClassCoverAction
    (hu : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u)
    (hu' : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u') (Ham : ℝ → M → ℝ) :
    hu.torusClassCoverAction hσ hσc Ham = hu'.torusClassCoverAction hσ hσc Ham := by
  funext e
  have h := cylinderAction_sub_cylinderAction_eq_areaTransgression hσ hσc hu hu' Ham
  rw [torusClassCoverAction_def, torusClassCoverAction_def,
    ← vsub_add_vsub_cancel e hu'.toTorusClassCover hu.toTorusClassCover, AddSubgroup.coe_add,
    map_add]
  linarith

/-! #### The action on a fibre of the reference-cylinder cover -/

variable (Ic : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
  (TopCat.of (MappingTorus φ.toHomeomorph.symm)) →+ ℤ)

/-- **The action on a fibre of the reference-cylinder cover** of the area transgression and a
homomorphism `Ic`. Given one smooth reference cylinder `u` from `γ` to `γ₀`, the action of a point
`e` of the fibre over `γ` is `A_H(γ, u)` plus the area of the class of the period group by which
`e` differs from the point of `u`. It is `A_H(γ, u')` at the point of every smooth reference
cylinder `u'`
(`TauCeti.Floer.IsSmoothReferenceCylinder.referenceCylinderCoverAction_toReferenceCylinderCover`),
and it does not depend on `u`
(`IsSmoothReferenceCylinder.referenceCylinderCoverAction_eq_referenceCylinderCoverAction`). -/
def referenceCylinderCoverAction (hu : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u)
    (Ham : ℝ → M → ℝ)
    (e : referenceCylinderCoverProj γ₀ (SmoothMappingTorus.areaTransgression hσ hσc) Ic ⁻¹'
      {⟨γ, hu.mem_pathComponent⟩}) : ℝ :=
  cylinderAction σ.val Ham u +
    ((e -ᵥ hu.toReferenceCylinderCover _ Ic : seamedPeriodGroup γ₀ _ Ic) : ℝ × ℤ).1

/-- The defining formula of the action on a fibre of the reference-cylinder cover. -/
theorem referenceCylinderCoverAction_def
    (hu : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u) (Ham : ℝ → M → ℝ)
    (e : referenceCylinderCoverProj γ₀ (SmoothMappingTorus.areaTransgression hσ hσc) Ic ⁻¹'
      {⟨γ, hu.mem_pathComponent⟩}) :
    hu.referenceCylinderCoverAction hσ hσc Ic Ham e = cylinderAction σ.val Ham u +
      ((e -ᵥ hu.toReferenceCylinderCover _ Ic : seamedPeriodGroup γ₀ _ Ic) : ℝ × ℤ).1 :=
  (rfl)

/-- The action on a fibre of the reference-cylinder cover is the action of the reference cylinder
at its point. -/
@[simp]
theorem referenceCylinderCoverAction_toReferenceCylinderCover
    (hu : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u)
    (hu' : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u') (Ham : ℝ → M → ℝ) :
    hu.referenceCylinderCoverAction hσ hσc Ic Ham (hu'.toReferenceCylinderCover _ Ic) =
      cylinderAction σ.val Ham u' := by
  have h := cylinderAction_sub_cylinderAction_eq_fst hσ hσc Ic hu hu' Ham
  rw [referenceCylinderCoverAction_def]
  linarith

/-- **The recapping law of the action on a fibre of the reference-cylinder cover**: translating a
point by a class `g` of the period group raises its action by the area `g.1` of `g`. -/
theorem referenceCylinderCoverAction_vadd
    (hu : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u) (Ham : ℝ → M → ℝ)
    (g : seamedPeriodGroup γ₀ (SmoothMappingTorus.areaTransgression hσ hσc) Ic)
    (e : referenceCylinderCoverProj γ₀ (SmoothMappingTorus.areaTransgression hσ hσc) Ic ⁻¹'
      {⟨γ, hu.mem_pathComponent⟩}) :
    hu.referenceCylinderCoverAction hσ hσc Ic Ham (g +ᵥ e) =
      hu.referenceCylinderCoverAction hσ hσc Ic Ham e + (g : ℝ × ℤ).1 := by
  rw [referenceCylinderCoverAction_def, referenceCylinderCoverAction_def, vadd_vsub_assoc,
    AddSubgroup.coe_add, Prod.fst_add]
  ring

/-- The action on a fibre of the reference-cylinder cover does not depend on the reference cylinder
used to define it. -/
theorem referenceCylinderCoverAction_eq_referenceCylinderCoverAction
    (hu : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u)
    (hu' : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u') (Ham : ℝ → M → ℝ) :
    hu.referenceCylinderCoverAction hσ hσc Ic Ham =
      hu'.referenceCylinderCoverAction hσ hσc Ic Ham := by
  funext e
  have h := cylinderAction_sub_cylinderAction_eq_fst hσ hσc Ic hu hu' Ham
  rw [referenceCylinderCoverAction_def, referenceCylinderCoverAction_def,
    ← vsub_add_vsub_cancel e (hu'.toReferenceCylinderCover _ Ic) (hu.toReferenceCylinderCover _ Ic),
    AddSubgroup.coe_add, Prod.fst_add]
  linarith

end Fiber

/-! ### The action with a flux term -/

section Flux

variable {θ : ℝ → RoughForm I M ℝ 1}

omit [FiniteDimensional ℝ E] [T2Space M] [LocallyCompactSpace M] [SigmaCompactSpace M] in
/-- The line integral of a continuous one-form across the map glued from two reference cylinders,
along the curve `s ↦ glueTorus u u' (s, t)`, is the line integral along `s ↦ u' (s, t)` minus the
line integral along `s ↦ u (s, t)`. -/
private theorem pathIntegral_glueTorus
    (hu : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u)
    (hu' : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u') {α : RoughForm I M ℝ 1}
    (hα : IsSmoothForm I 0 α) (t : ℝ) :
    pathIntegral α (fun s ↦ glueTorus u u' (s, t)) 0 1 =
      pathIntegral α (fun s ↦ u' (s, t)) 0 1 - pathIntegral α (fun s ↦ u (s, t)) 0 1 := by
  have hR : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 (rectangleTrans (u ∘ Prod.map (fun s ↦ 1 - s) id) u') :=
    (contMDiff_rectangleTrans_glue hu hu').of_le (by simp)
  -- On `(0, 1)` the glued map is the concatenation reparametrized by the collared smooth
  -- transition, which runs from `0` to `1`.
  rw [pathIntegral_congr_of_eqOn_uIoo (γ' := (fun s ↦ rectangleTrans
      (u ∘ Prod.map (fun s ↦ 1 - s) id) u' (s, t)) ∘ collaredSmoothTransition) fun s hs ↦ by
        rw [uIoo_of_le zero_le_one] at hs
        exact glueTorus_eq hu hu' (Ioo_subset_Icc_self hs) t,
    pathIntegral_comp_of_contDiff
      (γ := fun s ↦ rectangleTrans (u ∘ Prod.map (fun s ↦ 1 - s) id) u' (s, t)) hα
      (hR.comp (contDiff_id.prodMk contDiff_const).contMDiff)
      (contDiff_collaredSmoothTransition (by simp)) 0 1,
    collaredSmoothTransition_eq_zero_of_le (by norm_num),
    collaredSmoothTransition_eq_one_of_ge (by norm_num)]
  exact pathIntegral_rectangleTrans_comp_prodMap_one_sub hα (hu.contMDiff.of_le (by simp))
    (hu'.contMDiff.of_le (by simp)) (apply_zero_eq_apply_zero hu hu') t

/-- **The period character of the loop bounded by two reference cylinders is the difference of
their actions with a flux term.** Let `θ_t` be a family of closed one-forms, jointly `C¹` in the
time `t ∈ [0, 1]` and the point, such as the forms `θ_(X,t) = ι_(X_t) σ` of a smooth time-dependent
symplectic vector field, and `θ_X = ∫₀¹ θ_t dt` its time average. For a closed two-form `σ`
preserved by `φ`, the loop of `φ⁻¹`-seamed paths that runs from `γ₀` backwards through `u` to `γ`
and forwards through `u'` back to `γ₀` sweeps out a torus in the mapping torus whose period
character for `θ_X` is `A_X(γ, u) - A_X(γ, u')`, for the actions
`A_X(γ, u) = -∫_u σ - ∫₀¹ ∫₀¹ θ_t(∂_s u(s, t)) ds dt` (`TauCeti.cylinderFluxAction`). -/
theorem periodCharacter_seamedTorusClassHom [I.Boundaryless]
    (hθ : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) 1
        (fun q : ℝ × M ↦ Bundle.TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ)
          (E := fun y : M ↦ TangentSpace I y [⋀^Fin 1]→L[ℝ] Bundle.Trivial M ℝ y) q.2
          (θ q.1 q.2)) (t, x))
    (hθc : ∀ t ∈ Icc (0 : ℝ) 1, mextDeriv (θ t) = 0)
    (hu : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u)
    (hu' : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u') :
    SmoothMappingTorus.periodCharacter hσ hσc
        (RoughForm.parametricIntegral (MeasureTheory.volume.restrict (Icc 0 1)) θ)
        (seamedTorusClassHom γ₀ (Additive.ofMul (HomotopyGroup.pi1MulEquivFundamentalGroup.symm
          (FundamentalGroup.fromPath
            (Path.Homotopic.Quotient.mk (hu.componentPath.trans hu'.componentPath.symm)))))) =
      cylinderFluxAction σ.val θ u - cylinderFluxAction σ.val θ u' := by
  have hθ₀ (x : M) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) := (hθ x t ht).of_le zero_le_one
  have hθ₀' (x : M) (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) :=
    hθ₀ x t (by rwa [uIcc_of_le zero_le_one] at ht)
  have hu₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u := hu.contMDiff.of_le (by simp)
  have hu'₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u' := hu'.contMDiff.of_le (by simp)
  rw [seamedTorusClassHom_eq_torusClassHom_glueLoop,
    SmoothMappingTorus.periodCharacter_parametricIntegral_torusClassHom hσ hσc
      (contMDiff_glueTorus hu hu')
      (fun s t ↦ by rw [glueTorus_apply_add_one hu hu', Diffeomorph.coe_toHomeomorph_symm])
      (fun s t ↦ by simp only [glueTorus, Int.fract_add_one]) _ (glueLoop_apply hu hu') hθ hθc,
    rectangleIntegral_glueTorus hu hu']
  simp only [← pathIntegral_def]
  -- Along each curve `s ↦ glueTorus u u' (s, t)` the flux term is that of `u'` minus that of `u`.
  rw [intervalIntegral.integral_congr (g := fun t ↦ pathIntegral (θ t) (fun s ↦ u' (s, t)) 0 1 -
      pathIntegral (θ t) (fun s ↦ u (s, t)) 0 1) fun t ht ↦ by
        rw [uIcc_of_le zero_le_one] at ht
        exact pathIntegral_glueTorus hu hu' (isSmoothForm_of_contMDiffAt_family fun x ↦
          hθ₀ x t ht) t,
    intervalIntegral.integral_sub (intervalIntegrable_pathIntegral_family hθ₀' hu'₁ 0 1)
      (intervalIntegrable_pathIntegral_family hθ₀' hu₁ 0 1), cylinderFluxAction_def,
    cylinderFluxAction_def]
  ring

section Fiber

variable [LocallyPathConnectedSpace (pathComponent γ₀)]
  [SemilocallySimplyConnectedSpace (pathComponent γ₀)]

/-- **The recapping law of the action with a flux term on the torus-class cover.** The actions
`A_X(γ, u) = -∫_u σ - ∫₀¹ ∫₀¹ θ_t(∂_s u(s, t)) ds dt` of two reference cylinders from `γ` to `γ₀`
differ by minus the period character, for the time average `θ_X = ∫₀¹ θ_t dt`, of the difference
of their points on the torus-class cover. -/
theorem cylinderFluxAction_sub_cylinderFluxAction_eq_neg_periodCharacter [I.Boundaryless]
    (hθ : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) 1
        (fun q : ℝ × M ↦ Bundle.TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ)
          (E := fun y : M ↦ TangentSpace I y [⋀^Fin 1]→L[ℝ] Bundle.Trivial M ℝ y) q.2
          (θ q.1 q.2)) (t, x))
    (hθc : ∀ t ∈ Icc (0 : ℝ) 1, mextDeriv (θ t) = 0)
    (hu : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u)
    (hu' : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u') :
    cylinderFluxAction σ.val θ u' - cylinderFluxAction σ.val θ u =
      -SmoothMappingTorus.periodCharacter hσ hσc
        (RoughForm.parametricIntegral (MeasureTheory.volume.restrict (Icc 0 1)) θ)
        (hu'.toTorusClassCover -ᵥ hu.toTorusClassCover : seamedTorusClassGroup γ₀) := by
  rw [toTorusClassCover_vsub_toTorusClassCover, coe_seamedTorusClass,
    periodCharacter_seamedTorusClassHom hσ hσc hθ hθc, neg_sub]

/-- **The action with a flux term on a fibre of the torus-class cover.** Given one smooth reference
cylinder `u` from `γ` to `γ₀`, the action of a point `e` of the fibre over `γ` is
`A_X(γ, u) = -∫_u σ - ∫₀¹ ∫₀¹ θ_t(∂_s u(s, t)) ds dt` minus the period character, for the time
average `θ_X = ∫₀¹ θ_t dt`, of the class by which `e` differs from the point of `u`. For a family of
closed one-forms jointly `C¹` in the time and the point, it is `A_X(γ, u')` at the point of every
smooth reference cylinder `u'`
(`TauCeti.Floer.IsSmoothReferenceCylinder.torusClassCoverFluxAction_toTorusClassCover`), and it
does not depend on `u`
(`IsSmoothReferenceCylinder.torusClassCoverFluxAction_eq_torusClassCoverFluxAction`). -/
def torusClassCoverFluxAction (hu : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u)
    (θ : ℝ → RoughForm I M ℝ 1) (e : torusClassCoverProj γ₀ ⁻¹' {⟨γ, hu.mem_pathComponent⟩}) :
    ℝ :=
  cylinderFluxAction σ.val θ u - SmoothMappingTorus.periodCharacter hσ hσc
    (RoughForm.parametricIntegral (MeasureTheory.volume.restrict (Icc 0 1)) θ)
    (e -ᵥ hu.toTorusClassCover : seamedTorusClassGroup γ₀)

/-- The defining formula of the action with a flux term on a fibre of the torus-class cover. -/
theorem torusClassCoverFluxAction_def
    (hu : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u) (θ : ℝ → RoughForm I M ℝ 1)
    (e : torusClassCoverProj γ₀ ⁻¹' {⟨γ, hu.mem_pathComponent⟩}) :
    hu.torusClassCoverFluxAction hσ hσc θ e = cylinderFluxAction σ.val θ u -
      SmoothMappingTorus.periodCharacter hσ hσc
        (RoughForm.parametricIntegral (MeasureTheory.volume.restrict (Icc 0 1)) θ)
        (e -ᵥ hu.toTorusClassCover : seamedTorusClassGroup γ₀) :=
  (rfl)

/-- The action with a flux term on a fibre of the torus-class cover is the action of the reference
cylinder at its point. -/
@[simp]
theorem torusClassCoverFluxAction_toTorusClassCover [I.Boundaryless]
    (hθ : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) 1
        (fun q : ℝ × M ↦ Bundle.TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ)
          (E := fun y : M ↦ TangentSpace I y [⋀^Fin 1]→L[ℝ] Bundle.Trivial M ℝ y) q.2
          (θ q.1 q.2)) (t, x))
    (hθc : ∀ t ∈ Icc (0 : ℝ) 1, mextDeriv (θ t) = 0)
    (hu : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u)
    (hu' : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u') :
    hu.torusClassCoverFluxAction hσ hσc θ hu'.toTorusClassCover =
      cylinderFluxAction σ.val θ u' := by
  have h := cylinderFluxAction_sub_cylinderFluxAction_eq_neg_periodCharacter hσ hσc hθ hθc hu hu'
  rw [torusClassCoverFluxAction_def]
  linarith

/-- **The deck law of the action with a flux term on a fibre of the torus-class cover**: translating
a point by a class `g` of the deck group lowers its action by the period character of `g` for the
time average `θ_X = ∫₀¹ θ_t dt`. -/
theorem torusClassCoverFluxAction_vadd
    (hu : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u) (θ : ℝ → RoughForm I M ℝ 1)
    (g : seamedTorusClassGroup γ₀) (e : torusClassCoverProj γ₀ ⁻¹' {⟨γ, hu.mem_pathComponent⟩}) :
    hu.torusClassCoverFluxAction hσ hσc θ (g +ᵥ e) =
      hu.torusClassCoverFluxAction hσ hσc θ e - SmoothMappingTorus.periodCharacter hσ hσc
        (RoughForm.parametricIntegral (MeasureTheory.volume.restrict (Icc 0 1)) θ) g := by
  rw [torusClassCoverFluxAction_def, torusClassCoverFluxAction_def, vadd_vsub_assoc,
    AddSubgroup.coe_add, map_add]
  ring

/-- The action with a flux term on a fibre of the torus-class cover does not depend on the
reference cylinder used to define it. -/
theorem torusClassCoverFluxAction_eq_torusClassCoverFluxAction [I.Boundaryless]
    (hθ : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) 1
        (fun q : ℝ × M ↦ Bundle.TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ)
          (E := fun y : M ↦ TangentSpace I y [⋀^Fin 1]→L[ℝ] Bundle.Trivial M ℝ y) q.2
          (θ q.1 q.2)) (t, x))
    (hθc : ∀ t ∈ Icc (0 : ℝ) 1, mextDeriv (θ t) = 0)
    (hu : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u)
    (hu' : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u') :
    hu.torusClassCoverFluxAction hσ hσc θ = hu'.torusClassCoverFluxAction hσ hσc θ := by
  funext e
  have h := cylinderFluxAction_sub_cylinderFluxAction_eq_neg_periodCharacter hσ hσc hθ hθc hu hu'
  rw [torusClassCoverFluxAction_def, torusClassCoverFluxAction_def,
    ← vsub_add_vsub_cancel e hu'.toTorusClassCover hu.toTorusClassCover, AddSubgroup.coe_add,
    map_add]
  linarith

end Fiber

end Flux

end Area

end IsSmoothReferenceCylinder

end TauCeti.Floer
