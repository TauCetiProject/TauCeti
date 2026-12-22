/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Seamed.Action
import TauCeti.Geometry.Manifold.SmoothApprox.SeamedPath

/-!
# Every point of the covers of seamed paths comes from a smooth reference cylinder

Let `ψ` be a diffeomorphism of a Hausdorff boundaryless manifold `M` modelled on a
finite-dimensional space, given as a homeomorphism which is smooth with a smooth inverse, and let
`γ`, `γ₀` be `ψ`-seamed paths with smooth seamed extensions `g g₀ : ℝ → M`,
`g (t + 1) = ψ (g t)`, as the generators of the Floer complex of a symplectomorphism are. The action
of `γ` on the covers of the path component `C` of `γ₀` is defined through smooth reference
cylinders from `γ` to `γ₀` (`TauCeti.Floer.IsSmoothReferenceCylinder`). The fibre over `γ` of
the universal cover consists of homotopy classes of paths of seamed paths from `γ₀` to `γ`; the
fibres of the torus-class and reference-cylinder covers consist of such classes taken modulo the
loops at `γ₀` in the cover's subgroup of `π₁(C, γ₀)`.

This file shows that every such class is the class of a smooth reference cylinder. Every path of
seamed paths from `γ` to `γ₀` is homotopic to the path of seamed paths of a smooth reference
cylinder (`TauCeti.Floer.IsSmoothReferenceCylinder.exists_seamedPath_homotopic`), by the smoothing
of paths of seamed paths `TauCeti.exists_contMDiff_seamed_homotopic`. Hence a smooth reference
cylinder exists as soon as `γ` lies in `C`
(`TauCeti.Floer.IsSmoothReferenceCylinder.exists_of_mem_pathComponent`), and every point over `γ`
of the universal cover of `C`, of the torus-class cover and of the reference-cylinder cover is the
point of a smooth reference cylinder
(`TauCeti.Floer.IsSmoothReferenceCylinder.exists_toUniversalCover_eq`,
`TauCeti.Floer.IsSmoothReferenceCylinder.exists_toTorusClassCover_eq`,
`TauCeti.Floer.IsSmoothReferenceCylinder.exists_toReferenceCylinderCover_eq`). So the actions on
the fibres (`TauCeti.Floer.IsSmoothReferenceCylinder.torusClassCoverAction`,
`TauCeti.Floer.IsSmoothReferenceCylinder.torusClassCoverFluxAction`), which are defined from one
reference cylinder, exist over every smooth seamed path of `C`, and at every point of a fibre they
are the action of a smooth reference cylinder. This is the seamed counterpart of
`TauCeti.Floer.RawCap.exists_isSmoothBasedCap_homotopyClass_eq` for caps.

## Main results

* `TauCeti.Floer.IsSmoothReferenceCylinder.exists_seamedPath_homotopic`: every path of seamed
  paths from `γ` to `γ₀` is homotopic to that of a smooth reference cylinder.
* `TauCeti.Floer.IsSmoothReferenceCylinder.exists_of_mem_pathComponent`: a smooth seamed path in
  the path component of `γ₀` has a smooth reference cylinder to `γ₀`.
* `TauCeti.Floer.IsSmoothReferenceCylinder.exists_toUniversalCover_eq`,
  `TauCeti.Floer.IsSmoothReferenceCylinder.exists_toTorusClassCover_eq`,
  `TauCeti.Floer.IsSmoothReferenceCylinder.exists_toReferenceCylinderCover_eq`: every point of a
  fibre of these covers over a smooth seamed path is the point of a smooth reference cylinder.

## References

* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic tori,
  I*, J. Symplectic Geom. 3 (2005), 221–311, §3.1, on the covering space of the space of sections
  of the mapping torus and the action on it.
-/

public section

open Set Function CategoryTheory AlgebraicTopology TauCeti.UniversalCover
open scoped Manifold ContDiff

namespace TauCeti.Floer

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [FiniteDimensional ℝ E]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M] {ψ : M ≃ₜ M} {γ γ₀ : SeamedPath ψ}
  {g g₀ : ℝ → M}

namespace IsSmoothReferenceCylinder

variable (hψ : ContMDiff I I ∞ ψ) (hψ' : ContMDiff I I ∞ ψ.symm) (hg : ContMDiff 𝓘(ℝ, ℝ) I ∞ g)
  (hgψ : ∀ t, g (t + 1) = ψ (g t)) (hγ : ∀ t : unitInterval, γ.val t = g t)
  (hg₀ : ContMDiff 𝓘(ℝ, ℝ) I ∞ g₀) (hg₀ψ : ∀ t, g₀ (t + 1) = ψ (g₀ t))
  (hγ₀ : ∀ t : unitInterval, γ₀.val t = g₀ t)
include hψ hψ' hg hgψ hγ hg₀ hg₀ψ hγ₀

/-- **Smooth reference cylinders represent every path of seamed paths.** If `ψ` is smooth with a
smooth inverse and `γ`, `γ₀` have smooth seamed extensions, every path of seamed paths from `γ` to
`γ₀` is homotopic, relative to its endpoints, to the path of seamed paths of a smooth reference
cylinder from `γ` to `γ₀`. -/
theorem exists_seamedPath_homotopic (P : Path γ γ₀) :
    ∃ u, ∃ hu : IsSmoothReferenceCylinder I ψ γ γ₀ u, hu.seamedPath.Homotopic P := by
  obtain ⟨u, hu, hu₁, hu₀, hu₁', P', hP', hP⟩ :=
    exists_contMDiff_seamed_homotopic (n := ⊤) hψ hψ' hg hgψ hγ hg₀ hg₀ψ hγ₀ P
  let hcyl : IsSmoothReferenceCylinder I ψ γ γ₀ u :=
    ⟨hu, fun s t ↦ hu₁ (s, t), fun t ↦ (hu₀ t).trans (hγ t).symm,
      fun t ↦ (hu₁' t).trans (hγ₀ t).symm⟩
  have h : hcyl.seamedPath = P' :=
    Path.ext (funext fun s ↦ SeamedPath.ext fun t ↦
      (seamedPath_apply hcyl s t).trans (hP' s t).symm)
  exact ⟨u, hcyl, h ▸ hP⟩

/-- **Existence of smooth reference cylinders.** If `ψ` is smooth with a smooth inverse, a seamed
path `γ` with a smooth seamed extension in the path component of `γ₀`, which also has one, has a
smooth reference cylinder to `γ₀`. -/
theorem exists_of_mem_pathComponent (h : γ ∈ pathComponent γ₀) :
    ∃ u, IsSmoothReferenceCylinder I ψ γ γ₀ u :=
  let ⟨u, hu, _⟩ := exists_seamedPath_homotopic hψ hψ' hg hgψ hγ hg₀ hg₀ψ hγ₀ h.symm.somePath
  ⟨u, hu⟩

/-- **Every point of the universal cover over a smooth seamed path is the point of a smooth
reference cylinder.** -/
theorem exists_toUniversalCover_eq (e : UniversalCover (pathComponentSelf γ₀))
    (he : (e.proj : SeamedPath ψ) = γ) :
    ∃ u, ∃ hu : IsSmoothReferenceCylinder I ψ γ γ₀ u, hu.toUniversalCover = e := by
  obtain ⟨⟨δ, hδ⟩, q⟩ := e
  dsimp only at he
  subst he
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
  obtain ⟨u, hu, hP⟩ := exists_seamedPath_homotopic hψ hψ' hg hgψ hγ hg₀ hg₀ψ hγ₀
    (p.map continuous_subtypeVal).symm
  refine ⟨u, hu, ?_⟩
  rw [toUniversalCover_def]
  congr 1
  refine Path.Homotopic.Quotient.eq.2 (homotopic_pathComponent_of_map_subtypeVal_homotopic γ₀ ?_)
  have h : hu.componentPath.map continuous_subtypeVal = hu.seamedPath.symm :=
    Path.ext (funext fun s ↦ SeamedPath.ext fun t ↦ by simp)
  rw [h]
  simpa using hP.symm₂

/-- **Every point of the torus-class cover over a smooth seamed path is the point of a smooth
reference cylinder.** -/
theorem exists_toTorusClassCover_eq (e : TorusClassCover γ₀)
    (he : (torusClassCoverProj γ₀ e : SeamedPath ψ) = γ) :
    ∃ u, ∃ hu : IsSmoothReferenceCylinder I ψ γ γ₀ u,
      (hu.toTorusClassCover : TorusClassCover γ₀) = e := by
  obtain ⟨x, rfl⟩ := Quotient.mk''_surjective e
  obtain ⟨u, hu, hux⟩ := exists_toUniversalCover_eq hψ hψ' hg hgψ hγ hg₀ hg₀ψ hγ₀ x
    ((congrArg Subtype.val (subgroupQuotientProj_mk _ _ x)).symm.trans he)
  exact ⟨u, hu, by rw [coe_toTorusClassCover, hux]⟩

variable (Iω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of (MappingTorus ψ)) →+ ℝ)
  (Ic : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of (MappingTorus ψ)) →+ ℤ)

/-- **Every point of the reference-cylinder cover over a smooth seamed path is the point of a
smooth reference cylinder.** -/
theorem exists_toReferenceCylinderCover_eq (e : ReferenceCylinderCover γ₀ Iω Ic)
    (he : (referenceCylinderCoverProj γ₀ Iω Ic e : SeamedPath ψ) = γ) :
    ∃ u, ∃ hu : IsSmoothReferenceCylinder I ψ γ γ₀ u,
      (hu.toReferenceCylinderCover Iω Ic : ReferenceCylinderCover γ₀ Iω Ic) = e := by
  obtain ⟨x, rfl⟩ := Quotient.mk''_surjective e
  obtain ⟨u, hu, hux⟩ := exists_toUniversalCover_eq hψ hψ' hg hgψ hγ hg₀ hg₀ψ hγ₀ x
    ((congrArg Subtype.val (subgroupQuotientProj_mk _ _ x)).symm.trans he)
  exact ⟨u, hu, by rw [coe_toReferenceCylinderCover, hux]⟩

end IsSmoothReferenceCylinder

end TauCeti.Floer
