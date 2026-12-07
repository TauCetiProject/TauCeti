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
(`TauCeti.Floer.seamedPathComponentIsotopy`), bijectively on fundamental groups
(`TauCeti.Floer.map_seamedPathComponentIsotopy_bijective`). A transported loop sweeps out the
image of the torus swept out by the loop under `Y_φ ≃ₜ Y_ψ`, `[x, t] ↦ [Φ_t x, t]`
(`TauCeti.MappingTorus.isotopyHomeomorph`), with the same orientation
(`TauCeti.Floer.seamedTorusClassHom_ofMul_map_seamedPathComponentIsotopy`).

So for transgressions `Iω'`, `Ic'` on `H₂(Y_ψ; ℤ)` that read through this homeomorphism as `Iω`,
`Ic`, the period class of a transported loop is the period class of the loop
(`TauCeti.Floer.seamedPeriodHom_ofMul_map_seamedPathComponentIsotopy`), and the period groups of
`C` and `C'` agree (`TauCeti.Floer.seamedPeriodGroup_isotopyHomeomorph`). Transport therefore
carries the subgroup of the reference-cylinder cover of `γ₀` onto that of `γ₀'`
(`TauCeti.Floer.mapOfEq_seamedPathComponentIsotopy_mem_referenceCylinderCoverSubgroup_iff`), and
lifts to a homeomorphism of the reference-cylinder covers
(`TauCeti.Floer.referenceCylinderCoverIsotopy`): a reference cylinder from `γ₀` to `γ`, a path of
seamed paths, is transported pointwise to a reference cylinder from `γ₀'` to the transport of `γ`.
It lies over transport (`TauCeti.Floer.referenceCylinderCoverProj_referenceCylinderCoverIsotopy`),
keeps the reference point (`TauCeti.Floer.referenceCylinderCoverIsotopy_basepoint`), and commutes
with the deck actions of the common period group `Γ`
(`TauCeti.Floer.referenceCylinderCoverIsotopy_vadd`). This is unlike reversal of seamed paths,
which intertwines the deck actions by negation (`TauCeti.Floer.referenceCylinderCoverSymm_vadd`).

## Main definitions

* `TauCeti.Floer.seamedPathComponentIsotopy Φ h γ₀`: transport along the isotopy, a homeomorphism
  from the path component of `γ₀` to that of its transport.
* `TauCeti.Floer.referenceCylinderCoverIsotopy`: transport of reference cylinders, a homeomorphism
  from the reference-cylinder cover of `γ₀` to that of its transport.

## Main results

* `TauCeti.Floer.map_seamedPathComponentIsotopy_bijective`: transport is bijective on fundamental
  groups of the path components.
* `TauCeti.Floer.seamedPeriodHom_ofMul_map_seamedPathComponentIsotopy`: for transgressions on
  `H₂(Y_ψ)` that read through `TauCeti.MappingTorus.isotopyHomeomorph` as `Iω`, `Ic`, transport
  keeps the period class of a loop.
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

/-! ### Transport on the path component -/

/-- **Transport along an isotopy on the path component of `γ₀`**: moving each point of a seamed
path by the isotopy at its own time (`TauCeti.SeamedPath.isotopyHomeomorph`) maps the path
component of a `φ`-seamed path `γ₀` homeomorphically onto the path component of its transport, a
`ψ`-seamed path. -/
def seamedPathComponentIsotopy :
    pathComponent γ₀ ≃ₜ pathComponent (SeamedPath.isotopyHomeomorph Φ h γ₀) :=
  (SeamedPath.isotopyHomeomorph Φ h).pathComponent rfl

/-- Transport on the path component of `γ₀` transports each seamed path. -/
@[simp]
theorem coe_seamedPathComponentIsotopy_apply (γ : pathComponent γ₀) :
    (seamedPathComponentIsotopy Φ h γ₀ γ : SeamedPath ψ) = SeamedPath.isotopyHomeomorph Φ h γ :=
  Homeomorph.coe_pathComponent_apply _ _ γ

/-- Transport on the path component of `γ₀` sends `γ₀` to its transport. -/
@[simp]
theorem seamedPathComponentIsotopy_self :
    seamedPathComponentIsotopy Φ h γ₀ (pathComponentSelf γ₀) =
      pathComponentSelf (SeamedPath.isotopyHomeomorph Φ h γ₀) :=
  Homeomorph.pathComponent_apply_self _ _

/-- The inverse of transport on the path component of `γ₀` transports each `ψ`-seamed path back
along the inverse isotopy. -/
@[simp]
theorem coe_seamedPathComponentIsotopy_symm_apply
    (γ : pathComponent (SeamedPath.isotopyHomeomorph Φ h γ₀)) :
    ((seamedPathComponentIsotopy Φ h γ₀).symm γ : SeamedPath φ) =
      (SeamedPath.isotopyHomeomorph Φ h).symm γ :=
  Homeomorph.coe_pathComponent_symm_apply _ _ γ

/-- The inverse of transport on the path component of `γ₀` sends the transport of `γ₀` back to
`γ₀`. -/
@[simp]
theorem seamedPathComponentIsotopy_symm_self :
    (seamedPathComponentIsotopy Φ h γ₀).symm
        (pathComponentSelf (SeamedPath.isotopyHomeomorph Φ h γ₀)) =
      pathComponentSelf γ₀ :=
  Homeomorph.pathComponent_symm_apply_self _ _

/-- **Transport is bijective on fundamental groups of path components**: loops of `ψ`-seamed
paths at the transport of `γ₀` correspond, up to homotopy, to loops of `φ`-seamed paths at
`γ₀`. -/
theorem map_seamedPathComponentIsotopy_bijective :
    Function.Bijective (HomotopyGroup.map (N := Fin 1)
      (seamedPathComponentIsotopy Φ h γ₀).toContinuousMap
      (show (seamedPathComponentIsotopy Φ h γ₀).toContinuousMap _ = _ from
        seamedPathComponentIsotopy_self Φ h γ₀)) :=
  (HomotopyGroup.homeomorphEquivOfEq _ (seamedPathComponentIsotopy_self Φ h γ₀)).bijective

/-! ### Torus classes and periods -/

/-- **The torus class of a transported loop of seamed paths**, in the path component of `γ₀`: the
torus class of the transport of a loop of `φ`-seamed paths at `γ₀` is the image of its torus class
under `Y_φ ≃ₜ Y_ψ` (`TauCeti.MappingTorus.isotopyHomeomorph`). -/
theorem seamedTorusClassHom_ofMul_map_seamedPathComponentIsotopy
    (a : Additive (HomotopyGroup (Fin 1) (pathComponent γ₀) (pathComponentSelf γ₀))) :
    seamedTorusClassHom (SeamedPath.isotopyHomeomorph Φ h γ₀) (Additive.ofMul
        (HomotopyGroup.map (seamedPathComponentIsotopy Φ h γ₀).toContinuousMap
          (show (seamedPathComponentIsotopy Φ h γ₀).toContinuousMap _ = _ from
            seamedPathComponentIsotopy_self Φ h γ₀) a.toMul)) =
      ContinuousMap.singularHomologyMap ℤ 2
        (MappingTorus.isotopyHomeomorph Φ h).toContinuousMap
        (seamedTorusClassHom γ₀ a) := by
  -- Transport on the path component, followed by the inclusion, is the inclusion followed by
  -- transport, also on homotopy classes.
  have hmap : HomotopyGroup.map (⟨Subtype.val, continuous_subtypeVal⟩ :
        C(pathComponent (SeamedPath.isotopyHomeomorph Φ h γ₀), SeamedPath ψ)) rfl
      (HomotopyGroup.map (seamedPathComponentIsotopy Φ h γ₀).toContinuousMap
        (show (seamedPathComponentIsotopy Φ h γ₀).toContinuousMap _ = _ from
          seamedPathComponentIsotopy_self Φ h γ₀) a.toMul) =
      HomotopyGroup.map (SeamedPath.isotopyHomeomorph Φ h).toContinuousMap rfl
        (HomotopyGroup.map (⟨Subtype.val, continuous_subtypeVal⟩ :
          C(pathComponent γ₀, SeamedPath φ)) rfl a.toMul) := by
    rw [HomotopyGroup.map_comp_apply, HomotopyGroup.map_comp_apply]
    exact HomotopyGroup.map_congr
      (ContinuousMap.ext (coe_seamedPathComponentIsotopy_apply Φ h γ₀)) _ _ _
  rw [seamedTorusClassHom_apply, seamedTorusClassHom_apply, toMul_ofMul, hmap]
  exact SeamedPath.torusClassHom_ofMul_map_isotopyHomeomorph Φ h γ₀ _

variable {Iω' : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of (MappingTorus ψ)) →+ ℝ}
  {Ic' : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of (MappingTorus ψ)) →+ ℤ}

/-- **Period transport along an isotopy.** Let `Iω'` and `Ic'` be transgressions on
`H₂(Y_ψ; ℤ)` that read, through `Y_φ ≃ₜ Y_ψ` (`TauCeti.MappingTorus.isotopyHomeomorph`), as the
transgressions `Iω` and `Ic` on `H₂(Y_φ; ℤ)`. Then the period class of the transport of a loop of
`φ`-seamed paths at `γ₀` is the period class of the loop. -/
theorem seamedPeriodHom_ofMul_map_seamedPathComponentIsotopy
    (hω : ∀ A, Iω' (ContinuousMap.singularHomologyMap ℤ 2
      (MappingTorus.isotopyHomeomorph Φ h).toContinuousMap A) = Iω A)
    (hc : ∀ A, Ic' (ContinuousMap.singularHomologyMap ℤ 2
      (MappingTorus.isotopyHomeomorph Φ h).toContinuousMap A) = Ic A)
    (a : Additive (HomotopyGroup (Fin 1) (pathComponent γ₀) (pathComponentSelf γ₀))) :
    seamedPeriodHom (SeamedPath.isotopyHomeomorph Φ h γ₀) Iω' Ic' (Additive.ofMul
        (HomotopyGroup.map (seamedPathComponentIsotopy Φ h γ₀).toContinuousMap
          (show (seamedPathComponentIsotopy Φ h γ₀).toContinuousMap _ = _ from
            seamedPathComponentIsotopy_self Φ h γ₀) a.toMul)) =
      seamedPeriodHom γ₀ Iω Ic a := by
  rw [seamedPeriodHom_eq_comp, AddMonoidHom.comp_apply,
    seamedTorusClassHom_ofMul_map_seamedPathComponentIsotopy, seamedPeriodHom_eq_comp,
    AddMonoidHom.comp_apply]
  exact Prod.ext (hω _) (hc _)

/-- **Transport along an isotopy preserves the period group.** Let `Iω'` and `Ic'` be
transgressions on `H₂(Y_ψ; ℤ)` that read, through `Y_φ ≃ₜ Y_ψ`
(`TauCeti.MappingTorus.isotopyHomeomorph`), as `Iω` and `Ic`. Then the period group of the path
component of the transport of `γ₀` with `Iω'` and `Ic'` is the period group of the path component
of `γ₀` with `Iω` and `Ic`, so the reference-cylinder covers of `γ₀` and of its transport have the
same deck group `Γ`. -/
theorem seamedPeriodGroup_isotopyHomeomorph
    (hω : ∀ A, Iω' (ContinuousMap.singularHomologyMap ℤ 2
      (MappingTorus.isotopyHomeomorph Φ h).toContinuousMap A) = Iω A)
    (hc : ∀ A, Ic' (ContinuousMap.singularHomologyMap ℤ 2
      (MappingTorus.isotopyHomeomorph Φ h).toContinuousMap A) = Ic A) :
    seamedPeriodGroup (SeamedPath.isotopyHomeomorph Φ h γ₀) Iω' Ic' =
      seamedPeriodGroup γ₀ Iω Ic := by
  ext p
  simp only [mem_seamedPeriodGroup_iff]
  constructor
  · rintro ⟨b, rfl⟩
    induction b using Additive.rec with | ofMul b =>
    obtain ⟨a, rfl⟩ := (map_seamedPathComponentIsotopy_bijective Φ h γ₀).2 b
    exact ⟨Additive.ofMul a,
      (seamedPeriodHom_ofMul_map_seamedPathComponentIsotopy Φ h γ₀ hω hc _).symm⟩
  · rintro ⟨a, rfl⟩
    exact ⟨_, seamedPeriodHom_ofMul_map_seamedPathComponentIsotopy Φ h γ₀ hω hc a⟩

/-! ### Transport of reference cylinders -/

/-- **Transport matches the subgroups of the reference-cylinder covers.** Let `Iω'` and `Ic'` be
transgressions on `H₂(Y_ψ; ℤ)` that read, through `Y_φ ≃ₜ Y_ψ`
(`TauCeti.MappingTorus.isotopyHomeomorph`), as `Iω` and `Ic`. A loop of `φ`-seamed paths at `γ₀`
lies in the subgroup of the reference-cylinder cover of `γ₀` exactly when its transport lies in
the subgroup of the reference-cylinder cover of the transport of `γ₀`: transport keeps the period
class. -/
theorem mapOfEq_seamedPathComponentIsotopy_mem_referenceCylinderCoverSubgroup_iff
    (hω : ∀ A, Iω' (ContinuousMap.singularHomologyMap ℤ 2
      (MappingTorus.isotopyHomeomorph Φ h).toContinuousMap A) = Iω A)
    (hc : ∀ A, Ic' (ContinuousMap.singularHomologyMap ℤ 2
      (MappingTorus.isotopyHomeomorph Φ h).toContinuousMap A) = Ic A)
    (g : FundamentalGroup (pathComponent γ₀) (pathComponentSelf γ₀)) :
    FundamentalGroup.mapOfEq (seamedPathComponentIsotopy Φ h γ₀).toContinuousMap
        (seamedPathComponentIsotopy_self Φ h γ₀) g ∈
      referenceCylinderCoverSubgroup (SeamedPath.isotopyHomeomorph Φ h γ₀) Iω' Ic' ↔
      g ∈ referenceCylinderCoverSubgroup γ₀ Iω Ic := by
  obtain ⟨a, rfl⟩ := HomotopyGroup.pi1MulEquivFundamentalGroup.surjective g
  have hper := seamedPeriodHom_ofMul_map_seamedPathComponentIsotopy Φ h γ₀ hω hc (Additive.ofMul a)
  rw [toMul_ofMul] at hper
  -- The basepoint proof of `mapOfEq` differs from the lemma's only up to proof irrelevance.
  erw [← HomotopyGroup.pi1MulEquivFundamentalGroup_map]
  rw [mem_referenceCylinderCoverSubgroup_iff, mem_referenceCylinderCoverSubgroup_iff,
    MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply, hper]

variable (hω : ∀ A, Iω' (ContinuousMap.singularHomologyMap ℤ 2
      (MappingTorus.isotopyHomeomorph Φ h).toContinuousMap A) = Iω A)
  (hc : ∀ A, Ic' (ContinuousMap.singularHomologyMap ℤ 2
      (MappingTorus.isotopyHomeomorph Φ h).toContinuousMap A) = Ic A)

/-- **Transport of reference cylinders along an isotopy.** Let `Iω'` and `Ic'` be transgressions on
`H₂(Y_ψ; ℤ)` that read, through `Y_φ ≃ₜ Y_ψ` (`TauCeti.MappingTorus.isotopyHomeomorph`), as `Iω`
and `Ic`. Transport along the isotopy is a homeomorphism from the reference-cylinder cover of the
path component of `γ₀` to that of its transport: the class of a path of `φ`-seamed paths from `γ₀`
to `γ` goes to the class of the transported path of `ψ`-seamed paths. It is induced by transport on
the path components (`TauCeti.Floer.seamedPathComponentIsotopy`), which carries the subgroup of the
first cover onto that of the second. -/
def referenceCylinderCoverIsotopy :
    ReferenceCylinderCover γ₀ Iω Ic ≃ₜ
      ReferenceCylinderCover (SeamedPath.isotopyHomeomorph Φ h γ₀) Iω' Ic' :=
  SubgroupQuotient.congr (seamedPathComponentIsotopy Φ h γ₀)
    (seamedPathComponentIsotopy_self Φ h γ₀)
    (mapOfEq_seamedPathComponentIsotopy_mem_referenceCylinderCoverSubgroup_iff Φ h γ₀ hω hc)

/-- Transport of reference cylinders sends the class of a point of the universal cover of the path
component of `γ₀` to the class of its image under transport. -/
@[simp]
theorem referenceCylinderCoverIsotopy_mk (u : UniversalCover (pathComponentSelf γ₀)) :
    referenceCylinderCoverIsotopy Φ h γ₀ hω hc (Quotient.mk'' u) =
      Quotient.mk'' (UniversalCover.map (seamedPathComponentIsotopy Φ h γ₀).toContinuousMap
        (seamedPathComponentIsotopy_self Φ h γ₀) u) :=
  SubgroupQuotient.congr_mk _ _ _ u

/-- The inverse of transport of reference cylinders is induced by the inverse transport of seamed
paths: it sends the class of a point of the universal cover of the path component of the transport
of `γ₀` to the class of its image under `(seamedPathComponentIsotopy Φ h γ₀).symm`. -/
@[simp]
theorem referenceCylinderCoverIsotopy_symm_mk
    (u : UniversalCover (pathComponentSelf (SeamedPath.isotopyHomeomorph Φ h γ₀))) :
    (referenceCylinderCoverIsotopy Φ h γ₀ hω hc).symm (Quotient.mk'' u) =
      Quotient.mk'' (UniversalCover.map (seamedPathComponentIsotopy Φ h γ₀).symm.toContinuousMap
        ((seamedPathComponentIsotopy Φ h γ₀).symm_apply_eq.mpr
          (seamedPathComponentIsotopy_self Φ h γ₀).symm) u) :=
  SubgroupQuotient.congr_symm_mk _ _ _ u

/-- **Transport of reference cylinders lies over transport of seamed paths.** -/
@[simp]
theorem referenceCylinderCoverProj_referenceCylinderCoverIsotopy
    (e : ReferenceCylinderCover γ₀ Iω Ic) :
    referenceCylinderCoverProj (SeamedPath.isotopyHomeomorph Φ h γ₀) Iω' Ic'
        (referenceCylinderCoverIsotopy Φ h γ₀ hω hc e) =
      seamedPathComponentIsotopy Φ h γ₀ (referenceCylinderCoverProj γ₀ Iω Ic e) :=
  subgroupQuotientProj_congr _ _ _ e

/-- Transport of reference cylinders sends the constant cylinder at `γ₀` to the constant cylinder
at the transport of `γ₀`. -/
theorem referenceCylinderCoverIsotopy_basepoint :
    referenceCylinderCoverIsotopy Φ h γ₀ hω hc (SubgroupQuotient.basepoint _ _) =
      SubgroupQuotient.basepoint _ _ :=
  SubgroupQuotient.congr_basepoint _ _ _

/-- **Transport of reference cylinders commutes with the deck actions.** The period groups of `γ₀`
and of its transport are the same subgroup `Γ` of `ℝ × ℤ`
(`TauCeti.Floer.seamedPeriodGroup_isotopyHomeomorph`), and transporting a reference cylinder moved
by `g ∈ Γ` gives the transported cylinder moved by `g`: for `g'` in the period group of the
transport of `γ₀` with the same value as `g`, `T (g +ᵥ e) = g' +ᵥ T e`. -/
theorem referenceCylinderCoverIsotopy_vadd [LocallyPathConnectedSpace (pathComponent γ₀)]
    [SemilocallySimplyConnectedSpace (pathComponent γ₀)]
    [LocallyPathConnectedSpace (pathComponent (SeamedPath.isotopyHomeomorph Φ h γ₀))]
    [SemilocallySimplyConnectedSpace (pathComponent (SeamedPath.isotopyHomeomorph Φ h γ₀))]
    (g : seamedPeriodGroup γ₀ Iω Ic)
    (g' : seamedPeriodGroup (SeamedPath.isotopyHomeomorph Φ h γ₀) Iω' Ic')
    (hg : (g' : ℝ × ℤ) = g) (e : ReferenceCylinderCover γ₀ Iω Ic) :
    referenceCylinderCoverIsotopy Φ h γ₀ hω hc (g +ᵥ e) =
      g' +ᵥ referenceCylinderCoverIsotopy Φ h γ₀ hω hc e := by
  obtain ⟨a, rfl⟩ := seamedPeriodClass_surjective γ₀ g
  induction a using Additive.rec with | ofMul a =>
  induction e using Quotient.ind with | _ u =>
  -- `g'` is the period class of the transport of a loop of period class `g`.
  obtain rfl : g' = seamedPeriodClass (SeamedPath.isotopyHomeomorph Φ h γ₀) Iω' Ic'
      (Additive.ofMul (HomotopyGroup.map (seamedPathComponentIsotopy Φ h γ₀).toContinuousMap
        (seamedPathComponentIsotopy_self Φ h γ₀) a)) := by
    refine Subtype.ext ?_
    rw [hg, coe_seamedPeriodClass, coe_seamedPeriodClass,
      ← seamedPeriodHom_ofMul_map_seamedPathComponentIsotopy Φ h γ₀ hω hc (Additive.ofMul a),
      toMul_ofMul]
  rw [← Quotient.mk''_eq_mk, seamedPeriodClass_vadd_mk, referenceCylinderCoverIsotopy_mk,
    referenceCylinderCoverIsotopy_mk, seamedPeriodClass_vadd_mk]
  -- The basepoint proofs differ from the lemmas' only up to proof irrelevance.
  erw [UniversalCover.map_smul, HomotopyGroup.pi1MulEquivFundamentalGroup_map]

end TauCeti.Floer
