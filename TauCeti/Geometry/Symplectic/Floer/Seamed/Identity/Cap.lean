/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.Action
public import TauCeti.Geometry.Symplectic.Floer.Seamed.Action
public import TauCeti.Geometry.Symplectic.Floer.Seamed.Identity

/-!
# Smooth caps are reference cylinders of the identity, with the opposite action

For the identity of a manifold `M`, the seamed paths are the free loops of `M`, and the
reference-cylinder cover of the sector of the constant path at `x` is the cap cover of capped
Hamiltonian Floer theory (`TauCeti.Floer.referenceCylinderCoverCapCoverHomeomorph`). This file
compares the two theories on their geometric representatives: the smooth reference cylinders
(`TauCeti.Floer.IsSmoothReferenceCylinder`) on the seamed side, and the smooth based caps
(`TauCeti.Floer.IsSmoothBasedCap`) on the capped side.

A smooth based cap `u` of a loop `γ` at `x` is a smooth map `ℝ × ℝ → M`, `1`-periodic in `t`, from
`γ` at `s = 0` to the constant loop at `s = 1`, whose seam `t = 0` stays at `x`. Forgetting the
seam condition, it is a smooth reference cylinder of the identity from `γ`, read as a seamed path,
to the constant path at `x` (`TauCeti.Floer.IsSmoothBasedCap.isSmoothReferenceCylinder`).

* **The two points agree.** The point of the reference-cylinder cover of `u`, carried to the cap
  cover by `TauCeti.Floer.referenceCylinderCoverCapCoverHomeomorph`, is the point of the cap cover
  of the raw cap of `u`
  (`IsSmoothBasedCap.referenceCylinderCoverCapCoverHomeomorph_toReferenceCylinderCover`):
  both are the class of the path of loops `s ↦ u (1 - s, ·)` from the constant loop to `γ`.
* **The two actions are opposite.** The action of the seamed theory measured against `u`,
  `A_H(γ, u) = ∫_u σ - ∫₀¹ H(t, γ(t)) dt` (`TauCeti.cylinderAction`), is minus the capped action
  `-∫_[u] σ + ∫₀¹ H(t, γ(t)) dt` of the raw cap of `u` (`TauCeti.Floer.RawCap.action`)
  (`TauCeti.Floer.IsSmoothBasedCap.cylinderAction_eq_neg_rawCapAction`), and so minus the capped
  action of its cap class
  (`TauCeti.Floer.IsSmoothBasedCap.cylinderAction_eq_neg_sphericalCapClassAction`). Both area
  terms integrate `σ` over `u` run from `γ` to the centre, which the capped action counts with the
  opposite sign, and the two Hamiltonian terms have opposite signs.

So on the geometric representatives shared by the two theories, the based caps, the seamed action
of the Floer theory of the identity is the negative of the capped action, with no constant: the
constant cap of the constant loop has action `-∫₀¹ H(t, x) dt` on the seamed side
(`TauCeti.cylinderAction_const`) and `∫₀¹ H(t, x) dt` on the capped side.

## Main results

In the namespace `TauCeti.Floer.IsSmoothBasedCap`:

* `isSmoothReferenceCylinder`: a smooth based cap is a smooth reference cylinder of the identity
  to the constant path.
* `referenceCylinderCoverCapCoverHomeomorph_toReferenceCylinderCover`: its point of the
  reference-cylinder cover goes to the point of the cap cover of its raw cap.
* `cylinderAction_eq_neg_rawCapAction`, `cylinderAction_eq_neg_sphericalCapClassAction`: its
  seamed action is minus the capped action of its raw cap and of its cap class.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. 120 (1989),
  575–611.
* H. Hofer and D. A. Salamon, *Floer homology and Novikov rings*, in *The Floer memorial
  volume*, Progr. Math. 133 (1995), 483–524, on the action of capped loops.
-/

public section

noncomputable section

open Set CategoryTheory AlgebraicTopology HomotopyGroup
open scoped Manifold Interval Topology Topology.Homotopy

namespace TauCeti.Floer

namespace IsSmoothBasedCap

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {x : M} {γ : Ω M x}
  {u : ℝ × ℝ → M}
  {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}

/-- **A smooth based cap is a reference cylinder of the identity.** A smooth based cap `u` of a
loop `γ` at `x` is a smooth reference cylinder of the identity of `M` from `γ`, read as a seamed
path, to the constant path at `x`: the seam relation `u (s, t + 1) = u (s, t)` of the identity is
its periodicity. -/
theorem isSmoothReferenceCylinder (hu : IsSmoothBasedCap I γ u) :
    IsSmoothReferenceCylinder I (Homeomorph.refl M)
      (SeamedPath.ofPath (φ := ⇑(Homeomorph.refl M)) γ)
      (SeamedPath.const (φ := ⇑(Homeomorph.refl M)) x rfl) u where
  contMDiff := hu.contMDiff
  apply_add_one s t := hu.apply_add_one (s, t)
  apply_zero t :=
    (hu.apply_zero t).trans (SeamedPath.ofPath_apply (φ := ⇑(Homeomorph.refl M)) γ t).symm
  apply_one t :=
    (hu.apply_one t).trans (SeamedPath.const_apply (φ := ⇑(Homeomorph.refl M)) x rfl t).symm

/-! ### The point of the cap cover -/

section Cover

variable [PathConnectedSpace M]

/-- At time `s`, the path of contractible free loops from the constant loop to `γ` traced by the
seamed paths of a smooth based cap `u` is the loop `u (1 - s, ·)`. -/
private theorem coe_constReflPathComponentHomeomorph_componentPath_apply
    (hu : IsSmoothBasedCap I γ u) (s : unitInterval) (z : Circle) :
    (SeamedPath.constReflPathComponentHomeomorph x (hu.isSmoothReferenceCylinder.componentPath s) :
        C(Circle, M)) z = (hu.toPath (unitInterval.symm s)).toCircle z := by
  obtain ⟨t, rfl⟩ := unitToCircle_surjective z
  rw [SeamedPath.coe_constReflPathComponentHomeomorph_apply,
    SeamedPath.reflFreeLoopHomeomorph_unitToCircle, IsSmoothReferenceCylinder.componentPath_apply,
    Path.toCircle_unitToCircle, IsSmoothBasedHomotopy.toPath_apply, unitInterval.coe_symm_eq]

variable (ω c) in
/-- **The point of a smooth based cap in the cap cover.** The homeomorphism between the
reference-cylinder cover of the constant-loop sector of the identity and the cap cover sends the
point of a smooth based cap `u`, read as a reference cylinder, to the point of the cap cover of the
raw cap of `u`: both are the class of the path of loops `s ↦ u (1 - s, ·)` from the constant loop
at `x` to `γ`. -/
theorem referenceCylinderCoverCapCoverHomeomorph_toReferenceCylinderCover
    (hu : IsSmoothBasedCap I γ u) :
    referenceCylinderCoverCapCoverHomeomorph x ω c
        (hu.isSmoothReferenceCylinder.toReferenceCylinderCover
          (ω.comp (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
            (TopCat.ofHom MappingTorus.reflFiberProj)).hom.toAddMonoidHom)
          (c.comp (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
            (TopCat.ofHom MappingTorus.reflFiberProj)).hom.toAddMonoidHom)) =
      RawCap.toCapCover ω c hu.homotopyClass := by
  rw [IsSmoothReferenceCylinder.coe_toReferenceCylinderCover,
    referenceCylinderCoverCapCoverHomeomorph_mk, IsSmoothReferenceCylinder.toUniversalCover_def]
  -- `erw`: the constant path at `x` carries the proof `rfl` of `Function.IsFixedPt (refl M) x`,
  -- which is not type-correct at reducible transparency, so `rw` cannot abstract the motive.
  erw [UniversalCover.map_mk]
  rw [IsSmoothBasedHomotopy.homotopyClass_def, RawCap.toCapCover_mk,
    ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
  -- Both paths of contractible free loops pass through the loop `u (1 - s, ·)` at time `s`.
  have h (s : unitInterval) : ((hu.isSmoothReferenceCylinder.componentPath.map
      (SeamedPath.constReflPathComponentHomeomorph x).continuous).cast
        (SeamedPath.constReflPathComponentHomeomorph_pathComponentSelf x).symm rfl) s =
      capCoverPath (RawCap.toCircle_mem_contractibleLoops (Path.Homotopic.Quotient.mk hu.toPath))
        hu.toPath s :=
    Subtype.ext <| ContinuousMap.ext fun z ↦ by
      rw [coe_capCoverPath_apply, ← coe_constReflPathComponentHomeomorph_componentPath_apply hu,
        Path.cast_coe, Path.map_coe, Function.comp_apply]
  exact congrArg Quotient.mk'' (UniversalCover.ext (by simpa using h 1)
    (Path.Homotopic.hpath_hext h))

end Cover

/-! ### The two actions -/

section Action

-- `ω` names the area homomorphism here, so the `ContDiff` scope, whose notation includes `ω`, is
-- not opened, and smoothness `∞` is written out.
variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [CompactSpace M] [T2Space M] {σ : RoughForm I M ℝ 2}

/-- **The seamed action of a smooth based cap is minus its capped action.** For a closed `C¹`
two-form `σ` and a time-dependent Hamiltonian `Ham`, the action
`A_H(γ, u) = ∫_u σ - ∫₀¹ Ham(t, γ(t)) dt` of a loop `γ` measured against a smooth based cap `u`,
read as a reference cylinder of the identity, is minus the capped action
`-∫_[u] σ + ∫₀¹ Ham(t, γ(t)) dt` of the raw cap of `u`. -/
theorem cylinderAction_eq_neg_rawCapAction (hσ : IsSmoothForm I 1 σ) (hdσ : mextDeriv σ = 0)
    (Ham : ℝ → M → ℝ) (hu : IsSmoothBasedCap I γ u) :
    cylinderAction σ Ham u = -RawCap.action σ Ham ⟨u, hu⟩ hu.homotopyClass := by
  rw [cylinderAction_def, RawCap.action_def, RawCap.area_homotopyClass hσ hdσ hu, neg_add,
    neg_neg, sub_eq_add_neg]
  congr 2
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le zero_le_one] at ht
  simp only [γ.extend_apply ht, hu.apply_zero ⟨t, ht⟩]

/-- **The seamed action of a smooth based cap is minus the capped action of its cap class.** For
a closed `C¹` two-form `σ` whose integral over spheres is read by `ω` (`hω`) and a time-dependent
Hamiltonian `Ham`, the action `A_H(γ, u) = ∫_u σ - ∫₀¹ Ham(t, γ(t)) dt` of a smooth based cap `u`
is minus the capped action of the cap class of `u`, whose point of the cap cover is the point of
the reference-cylinder cover of `u`
(`IsSmoothBasedCap.referenceCylinderCoverCapCoverHomeomorph_toReferenceCylinderCover`). -/
theorem cylinderAction_eq_neg_sphericalCapClassAction (hσ : IsSmoothForm I 1 σ)
    (hdσ : mextDeriv σ = 0)
    (hω : ∀ a, ω (hurewiczIntHom M x 1 a) = sphereIntegralHom x hσ hdσ a) (Ham : ℝ → M → ℝ)
    (hu : IsSmoothBasedCap I γ u) :
    cylinderAction σ Ham u =
      -SphericalCapClass.action hσ hdσ hω Ham ⟨u, hu⟩
        (SphericalCapClass.mk ω c hu.homotopyClass) := by
  rw [SphericalCapClass.action_mk, cylinderAction_eq_neg_rawCapAction hσ hdσ Ham hu]

end Action

end IsSmoothBasedCap

end TauCeti.Floer
