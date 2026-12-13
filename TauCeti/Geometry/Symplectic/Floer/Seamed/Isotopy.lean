/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.MappingTorus.Seamed.Isotopy
public import TauCeti.Geometry.Symplectic.Floer.Seamed.Cover

/-!
# Reference-cylinder covers along an ambient isotopy

The Floer theory of a symplectomorphism `φ` of `F` is built on the space of `φ`-seamed paths, on
the period group `Γ` of a path component `C` of it, the values of two transgressions `Iω` and `Ic`
on the tori that loops in `C` sweep out in the mapping torus `Y_φ`
(`TauCeti.Floer.seamedPeriodGroup`), and on the reference-cylinder cover of `C` with deck group `Γ`
(`TauCeti.Floer.ReferenceCylinderCover`). This file transports all of them along a deformation of
`φ` by an ambient isotopy, such as the deformation of `φ` by a Hamiltonian isotopy.

Let `Φ` be an ambient isotopy of `F` (`TauCeti.AmbientIsotopy`) and `ψ = Φ_1 ∘ φ`. Transport
along the isotopy, `γ ↦ (t ↦ Φ_t (γ t))`, is a homeomorphism from the `φ`-seamed paths to the
`ψ`-seamed paths (`TauCeti.SeamedPath.isotopyHomeomorph`). It maps the path component `C` of a
reference seamed path `γ₀` homeomorphically onto the path component `C'` of its transport `γ₀'`
(`TauCeti.Floer.seamedPathComponentCongr`). A transported loop sweeps out the image of the torus
swept out by the loop under `Y_φ ≃ₜ Y_ψ`, `[x, t] ↦ [Φ_t x, t]`
(`TauCeti.MappingTorus.isotopyHomeomorph`), with the same orientation
(`TauCeti.Floer.seamedTorusClassHom_ofMul_map_seamedPathComponentCongr_isotopyHomeomorph`).

So for transgressions `Iω'`, `Ic'` on `H₂(Y_ψ; ℤ)` that read through this homeomorphism as `Iω`,
`Ic`, the period class of a transported loop is the period class of the loop
(`TauCeti.Floer.seamedPeriodHom_ofMul_map_seamedPathComponentCongr_isotopyHomeomorph`): transport
along the isotopy has the sign `1` in the general transport of reference-cylinder covers along a
homeomorphism of seamed paths (`TauCeti.Floer.referenceCylinderCoverCongr`). Hence the period
groups of `C` and `C'` agree (`TauCeti.Floer.seamedPeriodGroup_isotopyHomeomorph`), and transport
lifts to a homeomorphism of the reference-cylinder covers
(`TauCeti.Floer.referenceCylinderCoverIsotopy`): a reference cylinder from `γ₀` to `γ`, a path of
seamed paths, is transported pointwise to a reference cylinder from `γ₀'` to the transport of `γ`.
It lies over transport (`TauCeti.Floer.referenceCylinderCoverProj_referenceCylinderCoverIsotopy`),
keeps the reference point (`TauCeti.Floer.referenceCylinderCoverIsotopy_basepoint`), and commutes
with the deck actions of the common period group `Γ`
(`TauCeti.Floer.referenceCylinderCoverIsotopy_vadd`). This is unlike reversal of seamed paths,
which has the sign `-1` and intertwines the deck actions by negation
(`TauCeti.Floer.referenceCylinderCoverSymm_vadd`).

## Main definitions

* `TauCeti.Floer.referenceCylinderCoverIsotopy`: transport of reference cylinders, a homeomorphism
  from the reference-cylinder cover of `γ₀` to that of its transport.

## Main results

* `TauCeti.Floer.seamedPeriodHom_ofMul_map_seamedPathComponentCongr_isotopyHomeomorph`: for
  transgressions on `H₂(Y_ψ)` that read through `TauCeti.MappingTorus.isotopyHomeomorph` as `Iω`,
  `Ic`, transport keeps the period class of a loop.
* `TauCeti.Floer.seamedPeriodGroup_isotopyHomeomorph`: under the same hypothesis, the period group
  does not change.
* `TauCeti.Floer.referenceCylinderCoverProj_referenceCylinderCoverIsotopy`,
  `TauCeti.Floer.referenceCylinderCoverIsotopy_basepoint`: transport of reference cylinders lies
  over transport of seamed paths and keeps the reference point.
* `TauCeti.Floer.referenceCylinderCoverIsotopy_vadd`: transport of reference cylinders commutes
  with the actions of the period group.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. 120 (1989),
  575–611.
* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic tori,
  I*, J. Symplectic Geom. 3 (2005), 221–311, §3.1.
-/

public section

noncomputable section

open CategoryTheory AlgebraicTopology TauCeti.UniversalCover

namespace TauCeti.Floer

variable {F : Type} [TopologicalSpace F] (Φ : AmbientIsotopy F) {φ ψ : F ≃ₜ F}
  (h : ∀ x, Φ.final (φ x) = ψ x) (γ₀ : SeamedPath φ)
  {Iω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of (MappingTorus φ)) →+ ℝ}
  {Ic : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of (MappingTorus φ)) →+ ℤ}

/-! ### Torus classes and periods -/

/-- **The torus class of a transported loop of seamed paths**, in the path component of `γ₀`: the
torus class of the transport of a loop of `φ`-seamed paths at `γ₀` along the isotopy is the image
of its torus class under `Y_φ ≃ₜ Y_ψ` (`TauCeti.MappingTorus.isotopyHomeomorph`). -/
theorem seamedTorusClassHom_ofMul_map_seamedPathComponentCongr_isotopyHomeomorph
    (a : Additive (HomotopyGroup (Fin 1) (pathComponent γ₀) (pathComponentSelf γ₀))) :
    seamedTorusClassHom (SeamedPath.isotopyHomeomorph Φ h γ₀) (Additive.ofMul (HomotopyGroup.map
        (seamedPathComponentCongr γ₀ (SeamedPath.isotopyHomeomorph Φ h)).toContinuousMap
        (seamedPathComponentCongr_toContinuousMap_self γ₀ _) a.toMul)) =
      ContinuousMap.singularHomologyMap ℤ 2
        (MappingTorus.isotopyHomeomorph Φ h).toContinuousMap
        (seamedTorusClassHom γ₀ a) := by
  rw [seamedTorusClassHom_ofMul_map_seamedPathComponentCongr, seamedTorusClassHom_apply]
  exact SeamedPath.torusClassHom_ofMul_map_isotopyHomeomorph Φ h γ₀ _

variable {Iω' : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of (MappingTorus ψ)) →+ ℝ}
  {Ic' : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of (MappingTorus ψ)) →+ ℤ}
  (hω : ∀ A, Iω' (ContinuousMap.singularHomologyMap ℤ 2
      (MappingTorus.isotopyHomeomorph Φ h).toContinuousMap A) = Iω A)
  (hc : ∀ A, Ic' (ContinuousMap.singularHomologyMap ℤ 2
      (MappingTorus.isotopyHomeomorph Φ h).toContinuousMap A) = Ic A)

include hω hc in
/-- **Period transport along an isotopy.** Let `Iω'` and `Ic'` be transgressions on
`H₂(Y_ψ; ℤ)` that read, through `Y_φ ≃ₜ Y_ψ` (`TauCeti.MappingTorus.isotopyHomeomorph`), as the
transgressions `Iω` and `Ic` on `H₂(Y_φ; ℤ)`. Then the period class of the transport of a loop of
`φ`-seamed paths at `γ₀` is the period class of the loop. -/
theorem seamedPeriodHom_ofMul_map_seamedPathComponentCongr_isotopyHomeomorph
    (a : Additive (HomotopyGroup (Fin 1) (pathComponent γ₀) (pathComponentSelf γ₀))) :
    seamedPeriodHom (SeamedPath.isotopyHomeomorph Φ h γ₀) Iω' Ic' (Additive.ofMul
        (HomotopyGroup.map
          (seamedPathComponentCongr γ₀ (SeamedPath.isotopyHomeomorph Φ h)).toContinuousMap
          (seamedPathComponentCongr_toContinuousMap_self γ₀ _) a.toMul)) =
      seamedPeriodHom γ₀ Iω Ic a := by
  rw [seamedPeriodHom_eq_comp, AddMonoidHom.comp_apply,
    seamedTorusClassHom_ofMul_map_seamedPathComponentCongr_isotopyHomeomorph,
    seamedPeriodHom_eq_comp, AddMonoidHom.comp_apply]
  exact Prod.ext (hω _) (hc _)

include hω hc in
/-- **Transport along an isotopy preserves the period group.** Let `Iω'` and `Ic'` be
transgressions on `H₂(Y_ψ; ℤ)` that read, through `Y_φ ≃ₜ Y_ψ`
(`TauCeti.MappingTorus.isotopyHomeomorph`), as `Iω` and `Ic`. Then the period group of the path
component of the transport of `γ₀` with `Iω'` and `Ic'` is the period group of the path component
of `γ₀` with `Iω` and `Ic`, so the reference-cylinder covers of `γ₀` and of its transport have the
same deck group `Γ`. -/
theorem seamedPeriodGroup_isotopyHomeomorph :
    seamedPeriodGroup (SeamedPath.isotopyHomeomorph Φ h γ₀) Iω' Ic' =
      seamedPeriodGroup γ₀ Iω Ic :=
  seamedPeriodGroup_homeomorph γ₀ _ (ε := 1) fun a ↦
    (seamedPeriodHom_ofMul_map_seamedPathComponentCongr_isotopyHomeomorph Φ h γ₀ hω hc a).trans
      (one_smul _ _).symm

/-! ### Transport of reference cylinders -/

/-- **Transport of reference cylinders along an isotopy.** Let `Iω'` and `Ic'` be transgressions on
`H₂(Y_ψ; ℤ)` that read, through `Y_φ ≃ₜ Y_ψ` (`TauCeti.MappingTorus.isotopyHomeomorph`), as `Iω`
and `Ic`. Transport along the isotopy is a homeomorphism from the reference-cylinder cover of the
path component of `γ₀` to that of its transport: the class of a path of `φ`-seamed paths from `γ₀`
to `γ` goes to the class of the transported path of `ψ`-seamed paths. It is transport of reference
cylinders (`TauCeti.Floer.referenceCylinderCoverCongr`) along the isotopy, which keeps period
classes. -/
def referenceCylinderCoverIsotopy :
    ReferenceCylinderCover γ₀ Iω Ic ≃ₜ
      ReferenceCylinderCover (SeamedPath.isotopyHomeomorph Φ h γ₀) Iω' Ic' :=
  referenceCylinderCoverCongr γ₀ _ (ε := 1) fun a ↦
    (seamedPeriodHom_ofMul_map_seamedPathComponentCongr_isotopyHomeomorph Φ h γ₀ hω hc a).trans
      (one_smul _ _).symm

/-- Transport of reference cylinders sends the class of a point of the universal cover of the path
component of `γ₀` to the class of its image under transport. -/
@[simp]
theorem referenceCylinderCoverIsotopy_mk (u : UniversalCover (pathComponentSelf γ₀)) :
    referenceCylinderCoverIsotopy Φ h γ₀ hω hc (Quotient.mk'' u) =
      Quotient.mk'' (UniversalCover.map
        (seamedPathComponentCongr γ₀ (SeamedPath.isotopyHomeomorph Φ h)).toContinuousMap
        (seamedPathComponentCongr_self γ₀ _) u) :=
  referenceCylinderCoverCongr_mk γ₀ _ _ u

/-- The inverse of transport of reference cylinders is induced by the inverse transport of seamed
paths: it sends the class of a point of the universal cover of the path component of the transport
of `γ₀` to the class of its image under the inverse of transport on path components. -/
@[simp]
theorem referenceCylinderCoverIsotopy_symm_mk
    (u : UniversalCover (pathComponentSelf (SeamedPath.isotopyHomeomorph Φ h γ₀))) :
    (referenceCylinderCoverIsotopy Φ h γ₀ hω hc).symm (Quotient.mk'' u) =
      Quotient.mk'' (UniversalCover.map
        (seamedPathComponentCongr γ₀ (SeamedPath.isotopyHomeomorph Φ h)).symm.toContinuousMap
        ((seamedPathComponentCongr γ₀ _).symm_apply_eq.mpr
          (seamedPathComponentCongr_self γ₀ _).symm) u) :=
  referenceCylinderCoverCongr_symm_mk γ₀ _ _ u

/-- **Transport of reference cylinders lies over transport of seamed paths.** -/
@[simp]
theorem referenceCylinderCoverProj_referenceCylinderCoverIsotopy
    (x : ReferenceCylinderCover γ₀ Iω Ic) :
    referenceCylinderCoverProj (SeamedPath.isotopyHomeomorph Φ h γ₀) Iω' Ic'
        (referenceCylinderCoverIsotopy Φ h γ₀ hω hc x) =
      seamedPathComponentCongr γ₀ (SeamedPath.isotopyHomeomorph Φ h)
        (referenceCylinderCoverProj γ₀ Iω Ic x) :=
  referenceCylinderCoverProj_referenceCylinderCoverCongr γ₀ _ _ x

/-- Transport of reference cylinders sends the constant cylinder at `γ₀` to the constant cylinder
at the transport of `γ₀`. -/
theorem referenceCylinderCoverIsotopy_basepoint :
    referenceCylinderCoverIsotopy Φ h γ₀ hω hc (SubgroupQuotient.basepoint _ _) =
      SubgroupQuotient.basepoint _ _ :=
  referenceCylinderCoverCongr_basepoint γ₀ _ _

/-- **Transport of reference cylinders commutes with the deck actions.** The period groups of `γ₀`
and of its transport are the same subgroup `Γ` of `ℝ × ℤ`
(`TauCeti.Floer.seamedPeriodGroup_isotopyHomeomorph`), and transporting a reference cylinder moved
by `g ∈ Γ` gives the transported cylinder moved by `g`: for `g'` in the period group of the
transport of `γ₀` with the same value as `g`, `T (g +ᵥ x) = g' +ᵥ T x`. -/
theorem referenceCylinderCoverIsotopy_vadd [LocallyPathConnectedSpace (pathComponent γ₀)]
    [SemilocallySimplyConnectedSpace (pathComponent γ₀)]
    [LocallyPathConnectedSpace (pathComponent (SeamedPath.isotopyHomeomorph Φ h γ₀))]
    [SemilocallySimplyConnectedSpace (pathComponent (SeamedPath.isotopyHomeomorph Φ h γ₀))]
    (g : seamedPeriodGroup γ₀ Iω Ic)
    (g' : seamedPeriodGroup (SeamedPath.isotopyHomeomorph Φ h γ₀) Iω' Ic')
    (hg : (g' : ℝ × ℤ) = g) (x : ReferenceCylinderCover γ₀ Iω Ic) :
    referenceCylinderCoverIsotopy Φ h γ₀ hω hc (g +ᵥ x) =
      g' +ᵥ referenceCylinderCoverIsotopy Φ h γ₀ hω hc x :=
  referenceCylinderCoverCongr_vadd γ₀ _ _ g g' (hg.trans (one_smul _ _).symm) x

end TauCeti.Floer
