/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.MappingTorus.FiberPeriod
public import TauCeti.Geometry.Symplectic.Floer.Seamed.TorusClassCover
public import TauCeti.Geometry.Symplectic.Hamiltonian.Action.Basic
import TauCeti.Geometry.Manifold.ContMDiff.Fract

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

(`TauCeti.Floer.IsSmoothReferenceCylinder.areaTransgression_vsub`). The two cylinders start along
the same path, so the Hamiltonian terms of their actions `A_H(γ, u) = ∫_u σ - ∫₀¹ H(t, γ(t)) dt`
(`TauCeti.cylinderAction`) agree, and

`A_H(γ, u') - A_H(γ, u) = -I_ω([u'] -ᵥ [u])`

(`TauCeti.Floer.IsSmoothReferenceCylinder.cylinderAction_sub_cylinderAction`). On the
reference-cylinder cover of the area transgression `I_ω` and any `I_c`, the difference of the two
points is a class `g` of the period group `Γ ⊆ ℝ × ℤ`, and the actions differ by `-g.1`
(`TauCeti.Floer.IsSmoothReferenceCylinder.cylinderAction_sub_cylinderAction_eq_neg_fst`).

Consequently, once `γ` has one smooth reference cylinder `u₀`, the action descends to a function on
the fibre over `γ` of each cover (`TauCeti.Floer.IsSmoothReferenceCylinder.torusClassCoverAction`,
`TauCeti.Floer.IsSmoothReferenceCylinder.referenceCylinderCoverAction`): it is `A_H(γ, u)` at the
point of every smooth reference cylinder `u`, it does not depend on `u₀`, and it obeys the
recapping law

`A(g +ᵥ e) = A(e) - I_ω(g)`,

that is, it is an equivariant potential for the Novikov valuation `ν = -I_ω` of the period group.
That every point of a fibre is the point of a smooth reference cylinder is not treated here.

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

## Main results

* `TauCeti.Floer.IsSmoothReferenceCylinder.toTorusClassCover_vsub_toTorusClassCover`: the points
  of two reference cylinders differ by the torus class of the loop they bound.
* `TauCeti.Floer.IsSmoothReferenceCylinder.areaTransgression_vsub`: the area transgression of that
  difference is the difference of the areas of the two cylinders.
* `TauCeti.Floer.IsSmoothReferenceCylinder.cylinderAction_sub_cylinderAction`,
  `TauCeti.Floer.IsSmoothReferenceCylinder.cylinderAction_sub_cylinderAction_eq_neg_fst`: the
  recapping law of the action of reference cylinders on both covers.
* `TauCeti.Floer.IsSmoothReferenceCylinder.torusClassCoverAction_vadd`,
  `TauCeti.Floer.IsSmoothReferenceCylinder.referenceCylinderCoverAction_vadd`: the recapping law of
  the action on a fibre.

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

namespace IsSmoothReferenceCylinder

variable {ψ : M ≃ₜ M} {γ γ₀ : SeamedPath ψ} {u u' : ℝ × ℝ → M}

/-- Two curves satisfying the seam relation `g (t + 1) = ψ (g t)` agree as soon as they agree on
`[0, 1]`. -/
private theorem eq_of_apply_add_one {g₁ g₂ : ℝ → M} (h₁ : ∀ t, g₁ (t + 1) = ψ (g₁ t))
    (h₂ : ∀ t, g₂ (t + 1) = ψ (g₂ t)) (h : ∀ t : unitInterval, g₁ t = g₂ t) (t : ℝ) :
    g₁ t = g₂ t := by
  -- Shift the fractional part of `t` by its integer part, one step at a time.
  have key (n : ℤ) : g₁ (Int.fract t + n) = g₂ (Int.fract t + n) := by
    induction n using Int.induction_on with
    | zero =>
      simpa using h ⟨Int.fract t, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    | succ n ih =>
      rw [Int.cast_add, Int.cast_one, ← add_assoc, h₁, h₂, ih]
    | pred n ih =>
      have hy : Int.fract t + ((-n - 1 : ℤ) : ℝ) + 1 = Int.fract t + ((-n : ℤ) : ℝ) := by
        push_cast
        ring
      apply ψ.injective
      rw [← h₁, ← h₂, hy, ih]
  simpa [Int.fract_add_floor] using key ⌊t⌋

/-- Two reference cylinders from `γ` agree along `s = 0` for all times `t`. -/
private theorem apply_zero_eq_apply_zero (hu : IsSmoothReferenceCylinder I ψ γ γ₀ u)
    (hu' : IsSmoothReferenceCylinder I ψ γ γ₀ u') (t : ℝ) : u (0, t) = u' (0, t) :=
  eq_of_apply_add_one (g₁ := fun t ↦ u (0, t)) (g₂ := fun t ↦ u' (0, t))
    (fun t ↦ hu.apply_add_one 0 t) (fun t ↦ hu'.apply_add_one 0 t)
    (fun t ↦ (hu.apply_zero t).trans (hu'.apply_zero t).symm) t

/-- Two reference cylinders to `γ₀` agree along `s = 1` for all times `t`. -/
private theorem apply_one_eq_apply_one (hu : IsSmoothReferenceCylinder I ψ γ γ₀ u)
    (hu' : IsSmoothReferenceCylinder I ψ γ γ₀ u') (t : ℝ) : u (1, t) = u' (1, t) :=
  eq_of_apply_add_one (g₁ := fun t ↦ u (1, t)) (g₂ := fun t ↦ u' (1, t))
    (fun t ↦ hu.apply_add_one 1 t) (fun t ↦ hu'.apply_add_one 1 t)
    (fun t ↦ (hu.apply_one t).trans (hu'.apply_one t).symm) t

/-- A smooth reference cylinder is a smooth `ψ`-seamed cylinder from its initial curve to its final
curve. -/
theorem isSmoothSeamedCylinder (hu : IsSmoothReferenceCylinder I ψ γ γ₀ u) :
    IsSmoothSeamedCylinder I ψ (fun t ↦ u (0, t)) (fun t ↦ u (1, t)) u :=
  ⟨hu.contMDiff, fun _ ↦ rfl, fun _ _ ↦ rfl, fun s _ ↦ by simpa using hu.apply_add_one s 0⟩

/-- Every curve `u (s, ·)` of a reference cylinder is `ψ`-seamed. -/
theorem seam (hu : IsSmoothReferenceCylinder I ψ γ γ₀ u) (s : ℝ) :
    u (s, 1) = ψ (u (s, 0)) := by
  simpa using hu.apply_add_one s 0

/-- A reference cylinder is continuous on the unit square. -/
private theorem continuous_uncurry (hu : IsSmoothReferenceCylinder I ψ γ γ₀ u) :
    Continuous fun p : unitInterval × unitInterval ↦ u (p.1, p.2) :=
  hu.contMDiff.continuous.comp (by fun_prop)

/-- The seamed path `u (s, ·)` of a reference cylinder. -/
private def slice (hu : IsSmoothReferenceCylinder I ψ γ γ₀ u) (s : unitInterval) : SeamedPath ψ :=
  ⟨⟨fun t ↦ u (s, t), hu.continuous_uncurry.comp (continuous_const.prodMk continuous_id)⟩,
    hu.seam s⟩

/-- **The path of seamed paths of a reference cylinder**: the seamed paths `u (s, ·)`, for
`s ∈ [0, 1]`, form a path from `γ` to `γ₀` in the space of `ψ`-seamed paths. -/
def seamedPath (hu : IsSmoothReferenceCylinder I ψ γ γ₀ u) : Path γ γ₀ where
  toFun := hu.slice
  continuous_toFun :=
    (ContinuousMap.continuous_of_continuous_uncurry _ hu.continuous_uncurry).subtype_mk _
  source' := Subtype.ext <| ContinuousMap.ext fun t ↦ hu.apply_zero t
  target' := Subtype.ext <| ContinuousMap.ext fun t ↦ hu.apply_one t

/-- At time `s`, the path of seamed paths of a reference cylinder is `u (s, ·)`. -/
@[simp]
theorem seamedPath_apply (hu : IsSmoothReferenceCylinder I ψ γ γ₀ u) (s t : unitInterval) :
    (hu.seamedPath s).val t = u (s, t) :=
  (rfl)

/-- The initial path of a reference cylinder lies in the path component of the final one. -/
theorem mem_pathComponent (hu : IsSmoothReferenceCylinder I ψ γ γ₀ u) : γ ∈ pathComponent γ₀ :=
  ⟨hu.seamedPath.symm⟩

/-- The path of seamed paths of a reference cylinder, run backwards from `γ₀` to `γ` inside the
path component of `γ₀`. -/
def componentPath (hu : IsSmoothReferenceCylinder I ψ γ γ₀ u) :
    Path (pathComponentSelf γ₀) (⟨γ, hu.mem_pathComponent⟩ : pathComponent γ₀) :=
  (Path.subtypeHomeomorphOfPathComponentSubset subset_rfl).symm hu.seamedPath.symm

/-- At time `s`, the backwards path of a reference cylinder is `u (1 - s, ·)`. -/
@[simp]
theorem componentPath_apply (hu : IsSmoothReferenceCylinder I ψ γ γ₀ u) (s t : unitInterval) :
    ((hu.componentPath s : SeamedPath ψ)).val t = u (1 - s, t) := by
  rw [componentPath, Path.coe_subtypeHomeomorphOfPathComponentSubset_symm_apply, Path.symm_apply,
    Function.comp_apply, seamedPath_apply, unitInterval.coe_symm_eq]

/-- **The point of the universal cover of a reference cylinder**: the class of its path of seamed
paths, run backwards from `γ₀` to `γ` in the path component of `γ₀`. -/
def toUniversalCover (hu : IsSmoothReferenceCylinder I ψ γ γ₀ u) :
    UniversalCover (pathComponentSelf γ₀) :=
  UniversalCover.mk ⟨γ, hu.mem_pathComponent⟩ (Path.Homotopic.Quotient.mk hu.componentPath)

/-- **Two reference cylinders differ by the loop they bound.** The point of `u'` is obtained from
the point of `u` by the action of the loop of seamed paths that runs from `γ₀` backwards through `u`
to `γ`, and then forwards through `u'` back to `γ₀`. -/
theorem toUniversalCover_eq_smul (hu : IsSmoothReferenceCylinder I ψ γ γ₀ u)
    (hu' : IsSmoothReferenceCylinder I ψ γ γ₀ u') :
    hu'.toUniversalCover = FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (hu.componentPath.trans hu'.componentPath.symm)) •
        hu.toUniversalCover := by
  rw [toUniversalCover, toUniversalCover, smul_mk]
  congr 1
  -- In the fundamental group, the inverse of the class of a loop is the class of the reversed loop.
  have hinv (q : Path.Homotopic.Quotient (pathComponentSelf γ₀) (pathComponentSelf γ₀)) :
      (FundamentalGroup.fromPath q)⁻¹.toPath = q.symm :=
    (rfl)
  rw [hinv, ← Path.Homotopic.Quotient.mk_symm, Path.trans_symm, Path.symm_symm,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl]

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
          (Path.Homotopic.Quotient.mk (hu.componentPath.trans hu'.componentPath.symm))))) := by
  have h₁ : (Quotient.mk'' (HomotopyGroup.pi1MulEquivFundamentalGroup
      (HomotopyGroup.pi1MulEquivFundamentalGroup.symm (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (hu.componentPath.trans hu'.componentPath.symm)))) •
          hu.toUniversalCover) : TorusClassCover γ₀) ∈
        torusClassCoverProj γ₀ ⁻¹' {⟨γ, hu.mem_pathComponent⟩} := by
    rw [MulEquiv.apply_symm_apply, ← toUniversalCover_eq_smul hu hu']
    exact hu'.toTorusClassCover.property
  rw [← TorusClassCover.vsub_mk γ₀ _ hu.toUniversalCover h₁ hu.toTorusClassCover.property]
  congr 1
  exact Subtype.ext (by simp only [coe_toTorusClassCover, MulEquiv.apply_symm_apply,
    toUniversalCover_eq_smul hu hu'])

/-- **The points of two reference cylinders differ by the period class of the loop they bound**:
the loop of seamed paths that runs from `γ₀` backwards through `u` to `γ`, and forwards through
`u'` back to `γ₀`. -/
theorem toReferenceCylinderCover_vsub_toReferenceCylinderCover
    (hu : IsSmoothReferenceCylinder I ψ γ γ₀ u) (hu' : IsSmoothReferenceCylinder I ψ γ γ₀ u') :
    hu'.toReferenceCylinderCover Iω Ic -ᵥ hu.toReferenceCylinderCover Iω Ic =
      seamedPeriodClass γ₀ Iω Ic (Additive.ofMul (HomotopyGroup.pi1MulEquivFundamentalGroup.symm
        (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk (hu.componentPath.trans hu'.componentPath.symm))))) := by
  have h₁ : (Quotient.mk'' (HomotopyGroup.pi1MulEquivFundamentalGroup
      (HomotopyGroup.pi1MulEquivFundamentalGroup.symm (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (hu.componentPath.trans hu'.componentPath.symm)))) •
          hu.toUniversalCover) : ReferenceCylinderCover γ₀ Iω Ic) ∈
        referenceCylinderCoverProj γ₀ Iω Ic ⁻¹' {⟨γ, hu.mem_pathComponent⟩} := by
    rw [MulEquiv.apply_symm_apply, ← toUniversalCover_eq_smul hu hu']
    exact (hu'.toReferenceCylinderCover Iω Ic).property
  rw [← ReferenceCylinderCover.vsub_mk γ₀ _ hu.toUniversalCover h₁
    (hu.toReferenceCylinderCover Iω Ic).property]
  congr 1
  exact Subtype.ext (by simp only [coe_toReferenceCylinderCover, MulEquiv.apply_symm_apply,
    toUniversalCover_eq_smul hu hu'])

end Fiber

end IsSmoothReferenceCylinder

/-! ### The torus swept out by two reference cylinders -/

section Glue

/-- The reparametrization `s ↦ β (3 s - 1)` by the smooth transition function `β`, resting at `0`
for `s ≤ 1/3` and at `1` for `s ≥ 2/3`. -/
private def restParam (s : ℝ) : ℝ :=
  Real.smoothTransition (3 * s - 1)

private theorem contDiff_restParam {n : ℕ∞} : ContDiff ℝ n restParam :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

private theorem restParam_zero : restParam 0 = 0 :=
  Real.smoothTransition.zero_of_nonpos (by norm_num)

private theorem restParam_one : restParam 1 = 1 :=
  Real.smoothTransition.one_of_one_le (by norm_num)

/-- The loop glued from two maps `u` and `u'` starting along the same curve: for `s ∈ [0, 1]` it
runs backwards through `u` and then forwards through `u'`, resting at the seams, and it is
continued `1`-periodically in `s`. -/
private def glueTorus (u u' : ℝ × ℝ → M) (z : ℝ × ℝ) : M :=
  rectangleTrans (u ∘ Prod.map (fun s ↦ 1 - s) id) u' (restParam (Int.fract z.1), z.2)


/-- The parameter of the concatenated path `(u backwards) * u'` at which the glued loop is at time
`s`: the concatenation runs through `u` on `[0, 1/2]` and through `u'` on `[1/2, 1]`, while the
glued loop runs through them on `[0, 1/2]` and `[1/2, 1]` at the reparametrized speeds of
`TauCeti.rectangleTrans`. -/
private def loopParam (s : ℝ) : ℝ :=
  (Real.smoothTransition (3 * restParam s) + Real.smoothTransition (3 * restParam s - 2)) / 2

private theorem loopParam_mem_Icc (s : ℝ) : loopParam s ∈ Icc (0 : ℝ) 1 := by
  have := Real.smoothTransition.nonneg (3 * restParam s)
  have := Real.smoothTransition.le_one (3 * restParam s)
  have := Real.smoothTransition.nonneg (3 * restParam s - 2)
  have := Real.smoothTransition.le_one (3 * restParam s - 2)
  constructor <;> rw [loopParam] <;> linarith

/-- `loopParam` as a self-map of the unit interval. -/
private def loopParamI (s : unitInterval) : unitInterval :=
  ⟨loopParam s, loopParam_mem_Icc s⟩

private theorem continuous_loopParamI : Continuous loopParamI := by
  have := Real.smoothTransition.continuous
  exact Continuous.subtype_mk (by unfold loopParam restParam; fun_prop) _

private theorem loopParamI_zero : loopParamI 0 = 0 := by
  ext
  simp [loopParamI, loopParam, restParam_zero, Real.smoothTransition.zero_of_nonpos]

private theorem loopParamI_one : loopParamI 1 = 1 := by
  ext
  norm_num [loopParamI, loopParam, restParam_one, Real.smoothTransition.one_of_one_le]

end Glue

namespace IsSmoothReferenceCylinder

section GlueCylinders

variable {ψ : M ≃ₜ M} {γ γ₀ : SeamedPath ψ} {u u' : ℝ × ℝ → M}

/-- The map glued from two reference cylinders is smooth. -/
private theorem contMDiff_glueTorus (hu : IsSmoothReferenceCylinder I ψ γ γ₀ u)
    (hu' : IsSmoothReferenceCylinder I ψ γ γ₀ u') :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (glueTorus u u') := by
  have hR : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (rectangleTrans (u ∘ Prod.map (fun s ↦ 1 - s) id) u') :=
    contMDiff_rectangleTrans
      (hu.contMDiff.comp ((contDiff_const.sub contDiff_id).prodMap contDiff_id).contMDiff)
      hu'.contMDiff fun t ↦ by
        simpa using apply_zero_eq_apply_zero hu hu' t
  -- The map `(t, s) ↦ R (β (3 s - 1), t)` is smooth, and periodic near `s = 0`, where it rests at
  -- the common final curve of the two cylinders.
  have hG : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞
      fun w : ℝ × ℝ ↦ rectangleTrans (u ∘ Prod.map (fun s ↦ 1 - s) id) u' (restParam w.2, w.1) :=
    contMDiff_prod_modelWithCornersSelf_iff.2 <|
      hR.comp ((contDiff_restParam.comp contDiff_snd).prodMk contDiff_fst).contMDiff
  have hper := hG.comp_fract_snd (ε := 1 / 3) (by norm_num) fun t s hs₀ hs₁ ↦ by
    rw [restParam, restParam, Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith), rectangleTrans_apply_one,
      rectangleTrans_apply_zero]
    simpa using (apply_one_eq_apply_one hu hu' t).symm
  exact (contMDiff_prod_modelWithCornersSelf_iff.1 hper).comp
    (contDiff_snd.prodMk contDiff_fst).contMDiff

/-- The two cylinders glued into a torus share their initial curve. -/
private theorem glue_edge (hu : IsSmoothReferenceCylinder I ψ γ γ₀ u)
    (hu' : IsSmoothReferenceCylinder I ψ γ γ₀ u') (t : ℝ) :
    (u ∘ Prod.map (fun s ↦ 1 - s) id) (1, t) = u' (0, t) := by
  simpa using apply_zero_eq_apply_zero hu hu' t

/-- The map glued from two reference cylinders satisfies the seam relation. -/
private theorem glueTorus_apply_add_one (hu : IsSmoothReferenceCylinder I ψ γ γ₀ u)
    (hu' : IsSmoothReferenceCylinder I ψ γ γ₀ u') (s t : ℝ) :
    glueTorus u u' (s, t + 1) = ψ (glueTorus u u' (s, t)) := by
  rw [glueTorus, glueTorus]
  rcases lt_or_ge (restParam (Int.fract s)) (2 / 3) with h | h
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
      rectangleTrans (u ∘ Prod.map (fun s ↦ 1 - s) id) u' (restParam s, t) := by
  rcases hs.2.lt_or_eq with h | rfl
  · rw [glueTorus, Int.fract_eq_self.2 ⟨hs.1, h⟩]
  · rw [glueTorus, Int.fract_one, restParam_zero, restParam_one, rectangleTrans_apply_zero,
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

/-- The concatenation at the parameter `loopParam s` is the glued map at time `s`. -/
private theorem trans_componentPath_loopParamI (hu : IsSmoothReferenceCylinder I ψ γ γ₀ u)
    (hu' : IsSmoothReferenceCylinder I ψ γ γ₀ u') (s t : unitInterval) :
    (((hu.componentPath.trans hu'.componentPath.symm) (loopParamI s) : SeamedPath ψ)).val t =
      glueTorus u u' (s, t) := by
  rw [trans_componentPath_apply, glueTorus_eq hu hu' s.property]
  have hx : (loopParamI s : ℝ) = (Real.smoothTransition (3 * restParam s) +
      Real.smoothTransition (3 * restParam s - 2)) / 2 :=
    (rfl)
  have h₀ := Real.smoothTransition.nonneg (3 * restParam s - 2)
  have h₁ := Real.smoothTransition.le_one (3 * restParam s)
  rcases le_or_gt (restParam s) 2⁻¹ with h | h
  · -- Before the middle, the concatenation runs backwards through `u`.
    have hz : Real.smoothTransition (3 * restParam s - 2) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    rw [rectangleTrans_eq_left (glue_edge hu hu') (by dsimp only; linarith), hx, hz]
    split_ifs with h'
    · simp only [Function.comp_apply, Prod.map_apply, id_eq]
      ring_nf
    · linarith
  · -- After the middle, it runs forwards through `u'`, resting at `γ` at the middle.
    have ho : Real.smoothTransition (3 * restParam s) = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith)
    rw [rectangleTrans_eq_right (glue_edge hu hu') (by dsimp only; linarith), hx, ho]
    simp only [Function.comp_apply, Prod.map_apply, id_eq]
    split_ifs with h'
    · have hz : Real.smoothTransition (3 * restParam s - 2) = 0 := by linarith
      rw [hz]
      norm_num
      exact (hu.apply_zero t).trans (hu'.apply_zero t).symm
    · ring_nf

/-- Two reference cylinders from `γ` give the same Hamiltonian term of the action. -/
private theorem cylinderAction_sub_cylinderAction_eq
    (hu : IsSmoothReferenceCylinder I ψ γ γ₀ u)
    (hu' : IsSmoothReferenceCylinder I ψ γ γ₀ u') (σ : RoughForm I M ℝ 2) (Ham : ℝ → M → ℝ) :
    cylinderAction σ Ham u' - cylinderAction σ Ham u =
      rectangleIntegral σ u' (0, 0) (1, 1) - rectangleIntegral σ u (0, 0) (1, 1) := by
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
    contMDiff_rectangleTrans
      (hu₁.comp ((contDiff_const.sub contDiff_id).prodMap contDiff_id).contMDiff) hu'₁
      (glue_edge hu hu')
  -- On the unit square, the glued map is the concatenation reparametrized in `s`.
  rw [rectangleIntegral_congr (v := rectangleTrans (u ∘ Prod.map (fun s ↦ 1 - s) id) u' ∘
      Prod.map restParam id) fun z hz ↦ by
        simp only [uIcc_of_le (zero_le_one' ℝ), Set.mem_prod] at hz
        exact glueTorus_eq hu hu' hz.1 z.2,
    rectangleIntegral_comp_prodMap_of_contDiff hσ hR contDiff_restParam, restParam_zero,
    restParam_one, rectangleIntegral_rectangleTrans_comp_prodMap_one_sub hσ hu₁ hu'₁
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
  -- Reparametrize the loop so that it is traced by the smooth glued map.
  set L := hu.componentPath.trans hu'.componentPath.symm
  have hL : Path.Homotopic.Quotient.mk L = Path.Homotopic.Quotient.mk
      (L.reparam loopParamI continuous_loopParamI loopParamI_zero loopParamI_one) :=
    Path.Homotopic.Quotient.eq.2 ⟨Path.Homotopy.reparam _ _ _ _ _⟩
  have hmap : HomotopyGroup.map (⟨Subtype.val, continuous_subtypeVal⟩ :
      C(pathComponent γ₀, SeamedPath φ.toHomeomorph.symm)) rfl
        (HomotopyGroup.pi1MulEquivFundamentalGroup.symm (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk
            (L.reparam loopParamI continuous_loopParamI loopParamI_zero loopParamI_one)))) =
      (⟦GenLoop.map ⟨Subtype.val, continuous_subtypeVal⟩ rfl ((genLoopEquivOfUnique (Fin 1)).symm
        (L.reparam loopParamI continuous_loopParamI loopParamI_zero loopParamI_one))⟧ :
          HomotopyGroup (Fin 1) (SeamedPath φ.toHomeomorph.symm) γ₀) := by
    -- After the rewrites both sides are the same class, the left one presented through the
    -- quotient of `GenLoop.Homotopic.setoid` and the right one through `HomotopyGroup`.
    rw [HomotopyGroup.pi1MulEquivFundamentalGroup_symm_fromPath_mk, HomotopyGroup.map_mk]
    rfl
  rw [hL, seamedTorusClassHom_apply, toMul_ofMul, hmap,
    SmoothMappingTorus.areaTransgression_torusClassHom hσ hσc (contMDiff_glueTorus hu hu')
      (fun s t ↦ by rw [glueTorus_apply_add_one hu hu', Diffeomorph.coe_toHomeomorph_symm])
      (fun s t ↦ by simp only [glueTorus, Int.fract_add_one]) _ fun s t ↦ ?_,
    rectangleIntegral_glueTorus hu hu', neg_sub]
  rw [GenLoop.map_apply, ContinuousMap.coe_mk, GenLoop.genLoopEquivOfUnique_symm_apply,
    Path.coe_reparam, Function.comp_apply]
  exact trans_componentPath_loopParamI hu hu' s t

section Fiber

variable [LocallyPathConnectedSpace (pathComponent γ₀)]
  [SemilocallySimplyConnectedSpace (pathComponent γ₀)]

/-- **The area transgression of the difference of the points of two reference cylinders** on the
torus-class cover is the area of the first minus the area of the second. -/
theorem areaTransgression_vsub (hu : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u)
    (hu' : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u') :
    SmoothMappingTorus.areaTransgression hσ hσc
        (hu'.toTorusClassCover -ᵥ hu.toTorusClassCover : seamedTorusClassGroup γ₀) =
      rectangleIntegral σ.val u (0, 0) (1, 1) - rectangleIntegral σ.val u' (0, 0) (1, 1) := by
  rw [toTorusClassCover_vsub_toTorusClassCover, coe_seamedTorusClass,
    areaTransgression_seamedTorusClassHom]

/-- **The recapping law of the action on the torus-class cover.** The actions
`A_H(γ, u) = ∫_u σ - ∫₀¹ H(t, γ(t)) dt` of two reference cylinders from `γ` to `γ₀` differ by minus
the area transgression of the difference of their points on the torus-class cover. -/
theorem cylinderAction_sub_cylinderAction
    (hu : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u)
    (hu' : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u') (Ham : ℝ → M → ℝ) :
    cylinderAction σ.val Ham u' - cylinderAction σ.val Ham u =
      -SmoothMappingTorus.areaTransgression hσ hσc
        (hu'.toTorusClassCover -ᵥ hu.toTorusClassCover : seamedTorusClassGroup γ₀) := by
  rw [cylinderAction_sub_cylinderAction_eq hu hu' σ.val, areaTransgression_vsub, neg_sub]

/-- **The recapping law of the action on the reference-cylinder cover.** On the reference-cylinder
cover of the area transgression and any `Ic`, the actions `A_H(γ, u) = ∫_u σ - ∫₀¹ H(t, γ(t)) dt`
of two reference cylinders from `γ` to `γ₀` differ by minus the area of the class of the period
group by which their points differ. -/
theorem cylinderAction_sub_cylinderAction_eq_neg_fst
    (Ic : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of (MappingTorus φ.toHomeomorph.symm)) →+ ℤ)
    (hu : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u)
    (hu' : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u') (Ham : ℝ → M → ℝ) :
    cylinderAction σ.val Ham u' - cylinderAction σ.val Ham u =
      -((hu'.toReferenceCylinderCover (SmoothMappingTorus.areaTransgression hσ hσc) Ic -ᵥ
        hu.toReferenceCylinderCover (SmoothMappingTorus.areaTransgression hσ hσc) Ic :
          seamedPeriodGroup γ₀ _ Ic) : ℝ × ℤ).1 := by
  rw [cylinderAction_sub_cylinderAction_eq hu hu' σ.val,
    toReferenceCylinderCover_vsub_toReferenceCylinderCover,
    coe_seamedPeriodClass, fst_seamedPeriodHom, ← seamedTorusClassHom_apply,
    areaTransgression_seamedTorusClassHom, neg_sub]

/-! #### The action on a fibre of the torus-class cover -/

/-- **The action on a fibre of the torus-class cover.** Given one smooth reference cylinder `u`
from `γ` to `γ₀`, the action of a point `e` of the fibre over `γ` is `A_H(γ, u)` minus the area
transgression of the class by which `e` differs from the point of `u`. It is `A_H(γ, u')` at the
point of every smooth reference cylinder `u'`
(`TauCeti.Floer.IsSmoothReferenceCylinder.torusClassCoverAction_toTorusClassCover`), and it does
not depend on `u` (`TauCeti.Floer.IsSmoothReferenceCylinder.torusClassCoverAction_eq`). -/
def torusClassCoverAction (hu : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u)
    (Ham : ℝ → M → ℝ) (e : torusClassCoverProj γ₀ ⁻¹' {⟨γ, hu.mem_pathComponent⟩}) : ℝ :=
  cylinderAction σ.val Ham u -
    SmoothMappingTorus.areaTransgression hσ hσc
      (e -ᵥ hu.toTorusClassCover : seamedTorusClassGroup γ₀)

/-- The action on a fibre of the torus-class cover is the action of the reference cylinder at its
point. -/
@[simp]
theorem torusClassCoverAction_toTorusClassCover
    (hu : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u)
    (hu' : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u') (Ham : ℝ → M → ℝ) :
    hu.torusClassCoverAction hσ hσc Ham hu'.toTorusClassCover = cylinderAction σ.val Ham u' := by
  have h := cylinderAction_sub_cylinderAction hσ hσc hu hu' Ham
  rw [torusClassCoverAction]
  linarith

/-- **The recapping law of the action on a fibre of the torus-class cover**: translating a point by
a class `g` of the deck group lowers its action by the area transgression of `g`. -/
theorem torusClassCoverAction_vadd (hu : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u)
    (Ham : ℝ → M → ℝ) (g : seamedTorusClassGroup γ₀)
    (e : torusClassCoverProj γ₀ ⁻¹' {⟨γ, hu.mem_pathComponent⟩}) :
    hu.torusClassCoverAction hσ hσc Ham (g +ᵥ e) =
      hu.torusClassCoverAction hσ hσc Ham e - SmoothMappingTorus.areaTransgression hσ hσc g := by
  rw [torusClassCoverAction, torusClassCoverAction, vadd_vsub_assoc, AddSubgroup.coe_add, map_add]
  ring

/-- The action on a fibre of the torus-class cover does not depend on the reference cylinder used
to define it. -/
theorem torusClassCoverAction_eq (hu : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u)
    (hu' : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u') (Ham : ℝ → M → ℝ) :
    hu.torusClassCoverAction hσ hσc Ham = hu'.torusClassCoverAction hσ hσc Ham := by
  funext e
  have h := cylinderAction_sub_cylinderAction hσ hσc hu hu' Ham
  rw [torusClassCoverAction, torusClassCoverAction,
    ← vsub_add_vsub_cancel e hu'.toTorusClassCover hu.toTorusClassCover, AddSubgroup.coe_add,
    map_add]
  linarith

/-! #### The action on a fibre of the reference-cylinder cover -/

variable (Ic : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
  (TopCat.of (MappingTorus φ.toHomeomorph.symm)) →+ ℤ)

/-- **The action on a fibre of the reference-cylinder cover** of the area transgression and a
homomorphism `Ic`. Given one smooth reference cylinder `u` from `γ` to `γ₀`, the action of a point
`e` of the fibre over `γ` is `A_H(γ, u)` minus the area of the class of the period group by which
`e` differs from the point of `u`. It is `A_H(γ, u')` at the point of every smooth reference
cylinder `u'`
(`TauCeti.Floer.IsSmoothReferenceCylinder.referenceCylinderCoverAction_toReferenceCylinderCover`),
and it does not depend on `u`
(`TauCeti.Floer.IsSmoothReferenceCylinder.referenceCylinderCoverAction_eq`). -/
def referenceCylinderCoverAction (hu : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u)
    (Ham : ℝ → M → ℝ)
    (e : referenceCylinderCoverProj γ₀ (SmoothMappingTorus.areaTransgression hσ hσc) Ic ⁻¹'
      {⟨γ, hu.mem_pathComponent⟩}) : ℝ :=
  cylinderAction σ.val Ham u -
    ((e -ᵥ hu.toReferenceCylinderCover _ Ic : seamedPeriodGroup γ₀ _ Ic) : ℝ × ℤ).1

/-- The action on a fibre of the reference-cylinder cover is the action of the reference cylinder
at its point. -/
@[simp]
theorem referenceCylinderCoverAction_toReferenceCylinderCover
    (hu : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u)
    (hu' : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u') (Ham : ℝ → M → ℝ) :
    hu.referenceCylinderCoverAction hσ hσc Ic Ham (hu'.toReferenceCylinderCover _ Ic) =
      cylinderAction σ.val Ham u' := by
  have h := cylinderAction_sub_cylinderAction_eq_neg_fst hσ hσc Ic hu hu' Ham
  rw [referenceCylinderCoverAction]
  linarith

/-- **The recapping law of the action on a fibre of the reference-cylinder cover**: translating a
point by a class `g` of the period group lowers its action by the area `g.1` of `g`. -/
theorem referenceCylinderCoverAction_vadd
    (hu : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u) (Ham : ℝ → M → ℝ)
    (g : seamedPeriodGroup γ₀ (SmoothMappingTorus.areaTransgression hσ hσc) Ic)
    (e : referenceCylinderCoverProj γ₀ (SmoothMappingTorus.areaTransgression hσ hσc) Ic ⁻¹'
      {⟨γ, hu.mem_pathComponent⟩}) :
    hu.referenceCylinderCoverAction hσ hσc Ic Ham (g +ᵥ e) =
      hu.referenceCylinderCoverAction hσ hσc Ic Ham e - (g : ℝ × ℤ).1 := by
  rw [referenceCylinderCoverAction, referenceCylinderCoverAction, vadd_vsub_assoc,
    AddSubgroup.coe_add, Prod.fst_add]
  ring

/-- The action on a fibre of the reference-cylinder cover does not depend on the reference cylinder
used to define it. -/
theorem referenceCylinderCoverAction_eq
    (hu : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u)
    (hu' : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u') (Ham : ℝ → M → ℝ) :
    hu.referenceCylinderCoverAction hσ hσc Ic Ham =
      hu'.referenceCylinderCoverAction hσ hσc Ic Ham := by
  funext e
  have h := cylinderAction_sub_cylinderAction_eq_neg_fst hσ hσc Ic hu hu' Ham
  rw [referenceCylinderCoverAction, referenceCylinderCoverAction,
    ← vsub_add_vsub_cancel e (hu'.toReferenceCylinderCover _ Ic) (hu.toReferenceCylinderCover _ Ic),
    AddSubgroup.coe_add, Prod.fst_add]
  linarith

end Fiber

end Area

end IsSmoothReferenceCylinder

end TauCeti.Floer
