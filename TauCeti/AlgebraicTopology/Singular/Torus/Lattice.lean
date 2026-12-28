/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Naturality
public import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.Basic
public import TauCeti.AlgebraicTopology.UniversalCover.Torus.Lattice
public import TauCeti.GroupTheory.GroupAction.Quotient.Basic
import TauCeti.Topology.Algebra.Group.Quotient.RightRel
import TauCeti.Topology.Homotopy.Homotopic.Translation

/-!
# The first homology of a lattice quotient

Let `L` be a discrete additive subgroup of a simply connected topological additive commutative
group `E`, for instance a lattice in a finite-dimensional real or complex vector space, and let
`E / L` be the standard orbit space `AddAction.orbitRel.Quotient L E`. The first singular homology
group of `E / L` with integer coefficients is `L`
(`AddSubgroup.orbitRelQuotientFirstHomologyEquiv`). The isomorphism is the composite of the
Hurewicz isomorphism `H₁(E / L; ℤ) ≅ π₁(E / L)ᵃᵇ` (`TauCeti.HurewiczOne.hurewiczHomologyAddEquiv`)
with the identification `π₁(E / L) ≅ L` of `AddSubgroup.orbitRelQuotientFundamentalGroupEquiv`,
the fundamental group being already commutative.

It sends the class of a loop at any point of `E / L` to its period displacement `Γ 1 - Γ 0`, for
any lift `Γ : I → E` of the loop (`AddSubgroup.orbitRelQuotientFirstHomologyEquiv_loopClass`). It is
natural: a continuous additive map `f : E → E'` carrying `L` into `L'` acts on first homology,
through any continuous map of quotients induced by `f`, as the restriction of `f` to the lattices
(`AddSubgroup.orbitRelQuotientFirstHomologyEquiv_singularHomologyMap`).
The same formula holds for a continuous map with affine lift `v ↦ f v + b`, since the target
translation is homotopic to the identity
(`AddSubgroup.orbitRelQuotientFirstHomologyEquiv_singularHomologyMap_of_affine`).

A space `X` given with a homotopy equivalence `e : E / L ≃ₕ X` inherits the identification
`H₁(X; ℤ) ≃ₗ[ℤ] L`, transported along `e` (`AddSubgroup.firstHomologyEquivOfHomotopyEquiv`), in
particular if `e` is a homeomorphism (`AddSubgroup.firstHomologyEquivOfHomeomorph`). The latter
computes the first homology of a connected commutative Lie group and of a regular Liouville torus.

For a full lattice in a finite-dimensional complex vector space, this identifies the first integral
homology of a complex torus with its period lattice, naturally in the homomorphisms of tori induced
by lattice-preserving linear maps. A discrete submodule `L` of a topological module enters through
`L.toAddSubgroup`, whose orbit space is definitionally that of `L`.

Singular chains with integer coefficients are defined on spaces in the lowest universe, so `E` is a
type in `Type`.

## Main declarations

* `AddSubgroup.orbitRelQuotientFirstHomologyEquiv`: the isomorphism `H₁(E / L; ℤ) ≃ₗ[ℤ] L`.
* `AddSubgroup.orbitRelQuotientFirstHomologyEquiv_hurewiczHomologyAddEquiv`: the Hurewicz class of a
  loop class at any base point corresponds to its image in `L` under the fundamental-group
  identification.
* `AddSubgroup.orbitRelQuotientFirstHomologyEquiv_loopClass`: the period displacement of a lift.
* `AddSubgroup.orbitRelQuotientFirstHomologyEquiv_singularHomologyMap`: naturality in
  lattice-preserving maps.
* `AddSubgroup.orbitRelQuotientFirstHomologyEquiv_singularHomologyMap_of_affine`: the action of a
  map with an affine lift on first homology.
* `AddSubgroup.orbitRelQuotientFirstHomologyEquiv_symm_singularHomologyMap`: the same naturality,
  for the inverse isomorphism.
* `AddSubgroup.firstHomologyEquivOfHomotopyEquiv`: the isomorphism `H₁(X; ℤ) ≃ₗ[ℤ] L` for a space
  `X` homotopy equivalent to `E / L`.
* `AddSubgroup.firstHomologyEquivOfHomotopyEquiv_loopClass`: the period displacement of a loop in
  `X` read through the homotopy inverse.
* `AddSubgroup.firstHomologyEquivOfHomeomorph`: the isomorphism `H₁(X; ℤ) ≃ₗ[ℤ] L` for a space `X`
  homeomorphic to `E / L`.
* `AddSubgroup.firstHomologyEquivOfHomeomorph_loopClass`: the period displacement of a loop in `X`
  written through the homeomorphism.
* `AddSubgroup.firstHomologyEquivOfHomeomorph_singularHomologyMap_of_mk`: naturality in continuous
  maps induced by lattice-preserving maps.

## References

* Christina Birkenhake and Herbert Lange, *Complex Abelian Varieties*, second edition,
  Grundlehren der mathematischen Wissenschaften 302, Springer, 2004, Chapter 1, Section 1.1.
* A. Hatcher, *Algebraic Topology*, Theorem 2A.1 for the Hurewicz isomorphism in degree one.
-/

public section

noncomputable section

open unitInterval TauCeti TauCeti.HurewiczOne
open scoped ContinuousMap

namespace AddSubgroup

variable {E : Type} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [SimplyConnectedSpace E] (L : AddSubgroup E) [DiscreteTopology L]

/-- **The first homology of a lattice quotient is the lattice.** For a discrete additive subgroup
`L` of a simply connected topological additive commutative group `E`, the first singular homology
group with integer coefficients of `E / L` is `L`: the inverse of the Hurewicz isomorphism at the
class of `0`, followed by the abelianization of `L.orbitRelQuotientFundamentalGroupEquiv`. The
choice of base point does not matter
(`AddSubgroup.orbitRelQuotientFirstHomologyEquiv_hurewiczHomologyAddEquiv`). -/
def orbitRelQuotientFirstHomologyEquiv :
    ((singularChains ℤ).obj (TopCat.of (AddAction.orbitRel.Quotient L E))).homology 1 ≃ₗ[ℤ] L :=
  ((hurewiczHomologyAddEquiv (X := TopCat.of (AddAction.orbitRel.Quotient L E))
      (_root_.Quotient.mk _ 0) (.refl ℤ)).symm.trans
    (MulEquiv.toAdditiveLeft ((L.orbitRelQuotientFundamentalGroupEquiv _).abelianizationCongr.trans
      Group.Abelianization.equivOfComm.symm))).toIntLinearEquiv

/-- The Hurewicz class of a loop class `γ` at any point `x` of `E / L` corresponds to the element
of `L` attached to `γ` by `L.orbitRelQuotientFundamentalGroupEquiv`. -/
@[simp]
theorem orbitRelQuotientFirstHomologyEquiv_hurewiczHomologyAddEquiv
    (x : AddAction.orbitRel.Quotient L E)
    (γ : FundamentalGroup (AddAction.orbitRel.Quotient L E) x) :
    L.orbitRelQuotientFirstHomologyEquiv
        (hurewiczHomologyAddEquiv (X := TopCat.of (AddAction.orbitRel.Quotient L E)) x (.refl ℤ)
          (Additive.ofMul (Group.Abelianization.of γ))) =
      (L.orbitRelQuotientFundamentalGroupEquiv x γ).toAdd := by
  -- Move the loop class to the base point of the definition, which changes neither its Hurewicz
  -- class nor its image in `L`.
  let p := PathConnectedSpace.somePath x (_root_.Quotient.mk (AddAction.orbitRel L E) 0)
  rw [← hurewiczHomologyAddEquiv_fundamentalGroupMulEquivOfPath
      (X := TopCat.of (AddAction.orbitRel.Quotient L E)) p (.refl ℤ) γ,
    ← L.orbitRelQuotientFundamentalGroupEquiv_fundamentalGroupMulEquivOfPath p γ,
    orbitRelQuotientFirstHomologyEquiv, AddEquiv.coe_toIntLinearEquiv, AddEquiv.trans_apply,
    AddEquiv.symm_apply_apply]
  simp

/-- The inverse of `AddSubgroup.orbitRelQuotientFirstHomologyEquiv` sends `l` to the Hurewicz class
of the loop class at any point `x` of `E / L` that corresponds to `l`. -/
theorem orbitRelQuotientFirstHomologyEquiv_symm_apply (x : AddAction.orbitRel.Quotient L E)
    (l : L) :
    L.orbitRelQuotientFirstHomologyEquiv.symm l =
      hurewiczHomologyAddEquiv (X := TopCat.of (AddAction.orbitRel.Quotient L E)) x (.refl ℤ)
        (Additive.ofMul (Group.Abelianization.of
          ((L.orbitRelQuotientFundamentalGroupEquiv x).symm (Multiplicative.ofAdd l)))) := by
  rw [LinearEquiv.symm_apply_eq, orbitRelQuotientFirstHomologyEquiv_hurewiczHomologyAddEquiv,
    MulEquiv.apply_symm_apply, toAdd_ofAdd]

/-- **Period displacement.** The homology class of a loop `γ` in `E / L` corresponds to
`Γ 1 - Γ 0`, for any continuous lift `Γ : I → E` of `γ`. -/
theorem orbitRelQuotientFirstHomologyEquiv_loopClass {x : AddAction.orbitRel.Quotient L E}
    (γ : Path x x) (Γ : C(I, E)) (hΓ : _root_.Quotient.mk (AddAction.orbitRel L E) ∘ Γ = γ) :
    (L.orbitRelQuotientFirstHomologyEquiv
        (H₁AddEquivHomology ℤ _
          (loopClass ℤ (X := TopCat.of (AddAction.orbitRel.Quotient L E)) γ)) :
          E) = Γ 1 - Γ 0 := by
  rw [← hurewiczHomologyAddEquiv_ofMul_of_mk,
    orbitRelQuotientFirstHomologyEquiv_hurewiczHomologyAddEquiv,
    L.orbitRelQuotientFundamentalGroupEquiv_fromPath γ Γ hΓ]

/-- **Naturality.** Let `f : E → E'` be a continuous additive map and `φ : E / L → E' / L'` a
continuous map induced by `f`, so that `f` carries `L` into `L'`. On first homology, `φ` acts as
the restriction of `f` to the lattices. -/
theorem orbitRelQuotientFirstHomologyEquiv_singularHomologyMap {E' : Type} [AddCommGroup E']
    [TopologicalSpace E'] [IsTopologicalAddGroup E'] [SimplyConnectedSpace E']
    (L' : AddSubgroup E') [DiscreteTopology L'] (f : E →+ E') (hf : Continuous f)
    (φ : C(AddAction.orbitRel.Quotient L E, AddAction.orbitRel.Quotient L' E'))
    (hφ : ∀ v, φ (_root_.Quotient.mk _ v) = _root_.Quotient.mk (AddAction.orbitRel L' E') (f v))
    (c : ((singularChains ℤ).obj (TopCat.of (AddAction.orbitRel.Quotient L E))).homology 1) :
    (L'.orbitRelQuotientFirstHomologyEquiv (ContinuousMap.singularHomologyMap ℤ 1 φ c) : E') =
      f (L.orbitRelQuotientFirstHomologyEquiv c) := by
  let x := _root_.Quotient.mk (AddAction.orbitRel L E) 0
  obtain ⟨a, rfl⟩ := (hurewiczHomologyAddEquiv (X := TopCat.of (AddAction.orbitRel.Quotient L E))
    x (.refl ℤ)).surjective c
  obtain ⟨a, rfl⟩ := Additive.ofMul.surjective a
  -- `Group.Abelianization G` is the quotient of `G` by its commutator subgroup and
  -- `Group.Abelianization.of`
  -- is `QuotientGroup.mk'`; Mathlib states no surjectivity lemma for `Group.Abelianization.of`
  -- itself.
  obtain ⟨γ, rfl⟩ : ∃ γ, Group.Abelianization.of γ = a := QuotientGroup.mk'_surjective _ a
  rw [ContinuousMap.singularHomologyMap, homologyMap_hurewiczHomologyAddEquiv, toMul_ofMul,
    Group.Abelianization.map_of, orbitRelQuotientFirstHomologyEquiv_hurewiczHomologyAddEquiv,
    orbitRelQuotientFirstHomologyEquiv_hurewiczHomologyAddEquiv]
  exact L.orbitRelQuotientFundamentalGroupEquiv_map L' f hf φ hφ x γ

/-- A continuous map `φ : E / L → E' / L'` with affine lift `v ↦ f v + b` acts on first homology
as the restriction of the continuous additive map `f` to the lattices. -/
theorem orbitRelQuotientFirstHomologyEquiv_singularHomologyMap_of_affine
    {E' : Type} [AddCommGroup E'] [TopologicalSpace E'] [IsTopologicalAddGroup E']
    [SimplyConnectedSpace E'] (L' : AddSubgroup E') [DiscreteTopology L'] (f : E →+ E')
    (hf : Continuous f) (φ : C(AddAction.orbitRel.Quotient L E, AddAction.orbitRel.Quotient L' E'))
    (b : E') (hφ : ∀ v, φ (_root_.Quotient.mk _ v) =
      _root_.Quotient.mk (AddAction.orbitRel L' E') (f v + b))
    (c : ((singularChains ℤ).obj (TopCat.of (AddAction.orbitRel.Quotient L E))).homology 1) :
    (L'.orbitRelQuotientFirstHomologyEquiv (ContinuousMap.singularHomologyMap ℤ 1 φ c) : E') =
      f (L.orbitRelQuotientFirstHomologyEquiv c) := by
  -- The homeomorphism negates representatives, so translation by `[b]` cancels the shift.
  let e : AddAction.orbitRel.Quotient L' E' ≃ₜ E' ⧸ L' :=
    QuotientAddGroup.quotientRightRelHomeomorphQuotientLeftRel L'
  have he (v : E') : e (_root_.Quotient.mk (AddAction.orbitRel L' E') v) =
      QuotientAddGroup.mk (-v) :=
    QuotientAddGroup.quotientRightRelHomeomorphQuotientLeftRel_mk L' v
  let g := (ContinuousMap.addRight (QuotientAddGroup.mk b)).comp (e.toContinuousMap.comp φ)
  let ψ := e.symm.toContinuousMap.comp g
  have hψ (v : E) : ψ (_root_.Quotient.mk _ v) =
      _root_.Quotient.mk (AddAction.orbitRel L' E') (f v) := e.injective <| by
    simp only [ψ, g, ContinuousMap.comp_apply, Homeomorph.coe_toContinuousMap,
      e.apply_symm_apply, ContinuousMap.coe_addRight, hφ, he, ← QuotientAddGroup.mk_add,
      neg_add_rev, add_right_comm (-b), neg_add_cancel, zero_add]
  have hb : Joined (0 : E' ⧸ L') (QuotientAddGroup.mk b) := by
    simpa only [QuotientAddGroup.mk_zero] using
      (PathConnectedSpace.joined 0 b).map (QuotientAddGroup.continuous_mk (N := L'))
  have hg : (e.toContinuousMap.comp φ).Homotopic g := by
    simpa only [ContinuousMap.id_comp] using
      hb.homotopic_id_addRight.comp (.refl (e.toContinuousMap.comp φ))
  have h : φ.Homotopic ψ := by
    simpa only [ψ, ← ContinuousMap.comp_assoc, Homeomorph.symm_comp_toContinuousMap,
      ContinuousMap.id_comp] using (ContinuousMap.Homotopic.refl e.symm.toContinuousMap).comp hg
  rw [ContinuousMap.singularHomologyMap_eq_of_homotopic ℤ 1 h]
  exact L.orbitRelQuotientFirstHomologyEquiv_singularHomologyMap L' f hf ψ hψ c

/-- **Naturality of the inverse.** Let `f : E → E'` be a continuous additive map and
`φ : E / L → E' / L'` a continuous map induced by `f`. Then `φ` sends the homology class
corresponding to `l ∈ L` to the class corresponding to `f l ∈ L'`. -/
theorem orbitRelQuotientFirstHomologyEquiv_symm_singularHomologyMap {E' : Type} [AddCommGroup E']
    [TopologicalSpace E'] [IsTopologicalAddGroup E'] [SimplyConnectedSpace E']
    (L' : AddSubgroup E') [DiscreteTopology L'] (f : E →+ E') (hf : Continuous f)
    (φ : C(AddAction.orbitRel.Quotient L E, AddAction.orbitRel.Quotient L' E'))
    (hφ : ∀ v, φ (_root_.Quotient.mk _ v) = _root_.Quotient.mk (AddAction.orbitRel L' E') (f v))
    (l : L) :
    ContinuousMap.singularHomologyMap ℤ 1 φ (L.orbitRelQuotientFirstHomologyEquiv.symm l) =
      L'.orbitRelQuotientFirstHomologyEquiv.symm
        ⟨f l, f.apply_mem_of_orbitRelQuotient_mk φ hφ l.property⟩ := by
  rw [LinearEquiv.eq_symm_apply]
  exact Subtype.ext ((L.orbitRelQuotientFirstHomologyEquiv_singularHomologyMap L' f hf φ hφ _).trans
    (congrArg (fun l : L ↦ f l) (L.orbitRelQuotientFirstHomologyEquiv.apply_symm_apply l)))

/-! ### Spaces homotopy equivalent to a lattice quotient -/

section HomotopyEquiv

variable {X : Type} [TopologicalSpace X]

/-- **The first homology of a space homotopy equivalent to a lattice quotient is the lattice.**
First singular homology with integer coefficients of `X` is transported along the inverse of a
homotopy equivalence `e : E / L ≃ₕ X` to the orbit space, where
`AddSubgroup.orbitRelQuotientFirstHomologyEquiv` identifies it with `L`. -/
def firstHomologyEquivOfHomotopyEquiv (e : AddAction.orbitRel.Quotient L E ≃ₕ X) :
    ((singularChains ℤ).obj (TopCat.of X)).homology 1 ≃ₗ[ℤ] L :=
  -- The homology groups are written as `(singularChains ℤ).obj X).homology 1` rather than through
  -- `singularHomologyFunctor`, as in `AddSubgroup.orbitRelQuotientFirstHomologyEquiv`, so that
  -- `LinearEquiv.trans_apply` unfolds the composite.
  LinearEquiv.trans
    (M₁ := ((singularChains ℤ).obj (TopCat.of X)).homology 1)
    (M₂ := ((singularChains ℤ).obj (TopCat.of (AddAction.orbitRel.Quotient L E))).homology 1)
    (e.singularHomologyIso (ModuleCat.of ℤ ℤ) 1).symm.toLinearEquiv
    L.orbitRelQuotientFirstHomologyEquiv

/-- `AddSubgroup.firstHomologyEquivOfHomotopyEquiv` moves a class to the orbit space along the
homotopy inverse and applies `AddSubgroup.orbitRelQuotientFirstHomologyEquiv` there. -/
theorem firstHomologyEquivOfHomotopyEquiv_apply (e : AddAction.orbitRel.Quotient L E ≃ₕ X)
    (c : ((singularChains ℤ).obj (TopCat.of X)).homology 1) :
    L.firstHomologyEquivOfHomotopyEquiv e c =
      L.orbitRelQuotientFirstHomologyEquiv (ContinuousMap.singularHomologyMap ℤ 1 e.invFun c) := by
  rw [firstHomologyEquivOfHomotopyEquiv]
  -- The composite is typed at `((singularChains ℤ).obj X).homology 1` while `singularHomologyIso`
  -- is typed at `singularHomologyFunctor`, so `rw` cannot match the lemmas about the composite and
  -- the iso; they are chained by `Eq.trans` instead.
  refine (LinearEquiv.trans_apply c).trans
    (congrArg _ ((CategoryTheory.Iso.toLinearEquiv_apply _ c).trans ?_))
  rw [CategoryTheory.Iso.symm_hom, ContinuousMap.HomotopyEquiv.singularHomologyIso_inv]
  exact LinearMap.congr_fun
    (ContinuousMap.singularHomologyMap_eq_singularHomologyFunctor_map ℤ 1 _).symm c

/-- The inverse of `AddSubgroup.firstHomologyEquivOfHomotopyEquiv` sends `l` to the class that
`AddSubgroup.orbitRelQuotientFirstHomologyEquiv` attaches to `l` on the orbit space, carried to `X`
by the homotopy equivalence. -/
theorem firstHomologyEquivOfHomotopyEquiv_symm_apply (e : AddAction.orbitRel.Quotient L E ≃ₕ X)
    (l : L) :
    (L.firstHomologyEquivOfHomotopyEquiv e).symm l =
      ContinuousMap.singularHomologyMap ℤ 1 e.toFun
        (L.orbitRelQuotientFirstHomologyEquiv.symm l) := by
  rw [firstHomologyEquivOfHomotopyEquiv]
  -- As in `AddSubgroup.firstHomologyEquivOfHomotopyEquiv_apply`, the lemmas are chained by
  -- `Eq.trans`; the inverse of `i.symm.toLinearEquiv` is `i.toLinearEquiv`
  -- (`CategoryTheory.Iso.toLinearEquiv_symm`).
  refine (LinearEquiv.symm_trans_apply l).trans
    ((CategoryTheory.Iso.toLinearEquiv_apply _ _).trans ?_)
  rw [ContinuousMap.HomotopyEquiv.singularHomologyIso_hom]
  exact LinearMap.congr_fun
    (ContinuousMap.singularHomologyMap_eq_singularHomologyFunctor_map ℤ 1 _).symm _

/-- On a class carried from the orbit space by the homotopy equivalence,
`AddSubgroup.firstHomologyEquivOfHomotopyEquiv` is
`AddSubgroup.orbitRelQuotientFirstHomologyEquiv`. -/
@[simp]
theorem firstHomologyEquivOfHomotopyEquiv_singularHomologyMap
    (e : AddAction.orbitRel.Quotient L E ≃ₕ X)
    (c : ((singularChains ℤ).obj (TopCat.of (AddAction.orbitRel.Quotient L E))).homology 1) :
    L.firstHomologyEquivOfHomotopyEquiv e (ContinuousMap.singularHomologyMap ℤ 1 e.toFun c) =
      L.orbitRelQuotientFirstHomologyEquiv c := by
  rw [← LinearEquiv.eq_symm_apply, firstHomologyEquivOfHomotopyEquiv_symm_apply,
    LinearEquiv.symm_apply_apply]

/-- **Period displacement.** The homology class of a loop `γ` in `X` corresponds to `Γ 1 - Γ 0`,
for any continuous `Γ : I → E` lifting the image of `γ` under the homotopy inverse of `e`. -/
theorem firstHomologyEquivOfHomotopyEquiv_loopClass (e : AddAction.orbitRel.Quotient L E ≃ₕ X)
    {x : X} (γ : Path x x) (Γ : C(I, E))
    (hΓ : ∀ t, e.invFun (γ t) = _root_.Quotient.mk (AddAction.orbitRel L E) (Γ t)) :
    (L.firstHomologyEquivOfHomotopyEquiv e
        (H₁AddEquivHomology ℤ (TopCat.of X) (loopClass ℤ (X := TopCat.of X) γ)) : E) =
      Γ 1 - Γ 0 := by
  rw [firstHomologyEquivOfHomotopyEquiv_apply, ContinuousMap.singularHomologyMap_loopClass]
  refine L.orbitRelQuotientFirstHomologyEquiv_loopClass _ Γ (funext fun t ↦ ?_)
  rw [Path.map_coe, Function.comp_apply, Function.comp_apply, hΓ t]

end HomotopyEquiv

/-! ### Spaces homeomorphic to a lattice quotient -/

section Homeomorph

variable {X : Type} [TopologicalSpace X]

/-- **The first homology of a space homeomorphic to a lattice quotient is the lattice.** This is
`AddSubgroup.firstHomologyEquivOfHomotopyEquiv` for the homotopy equivalence underlying a
homeomorphism `e : E / L ≃ₜ X`. -/
def firstHomologyEquivOfHomeomorph (e : AddAction.orbitRel.Quotient L E ≃ₜ X) :
    ((singularChains ℤ).obj (TopCat.of X)).homology 1 ≃ₗ[ℤ] L :=
  L.firstHomologyEquivOfHomotopyEquiv e.toHomotopyEquiv

/-- `AddSubgroup.firstHomologyEquivOfHomeomorph` moves a class to the orbit space along the
inverse of the homeomorphism and applies `AddSubgroup.orbitRelQuotientFirstHomologyEquiv` there. -/
theorem firstHomologyEquivOfHomeomorph_apply (e : AddAction.orbitRel.Quotient L E ≃ₜ X)
    (c : ((singularChains ℤ).obj (TopCat.of X)).homology 1) :
    L.firstHomologyEquivOfHomeomorph e c =
      L.orbitRelQuotientFirstHomologyEquiv
        (ContinuousMap.singularHomologyMap ℤ 1 e.symm.toContinuousMap c) :=
  -- The homotopy inverse `invFun` of `e.toHomotopyEquiv` is the continuous map `e.symm`.
  L.firstHomologyEquivOfHomotopyEquiv_apply e.toHomotopyEquiv c

/-- The inverse of `AddSubgroup.firstHomologyEquivOfHomeomorph` sends `l` to the class that
`AddSubgroup.orbitRelQuotientFirstHomologyEquiv` attaches to `l` on the orbit space, carried to `X`
by the homeomorphism. -/
theorem firstHomologyEquivOfHomeomorph_symm_apply (e : AddAction.orbitRel.Quotient L E ≃ₜ X)
    (l : L) :
    (L.firstHomologyEquivOfHomeomorph e).symm l =
      ContinuousMap.singularHomologyMap ℤ 1 e.toContinuousMap
        (L.orbitRelQuotientFirstHomologyEquiv.symm l) :=
  -- The forward map `toFun` of `e.toHomotopyEquiv` is the continuous map `e`.
  L.firstHomologyEquivOfHomotopyEquiv_symm_apply e.toHomotopyEquiv l

/-- On a class carried from the orbit space by the homeomorphism,
`AddSubgroup.firstHomologyEquivOfHomeomorph` is `AddSubgroup.orbitRelQuotientFirstHomologyEquiv`. -/
@[simp]
theorem firstHomologyEquivOfHomeomorph_singularHomologyMap
    (e : AddAction.orbitRel.Quotient L E ≃ₜ X)
    (c : ((singularChains ℤ).obj (TopCat.of (AddAction.orbitRel.Quotient L E))).homology 1) :
    L.firstHomologyEquivOfHomeomorph e (ContinuousMap.singularHomologyMap ℤ 1 e.toContinuousMap c) =
      L.orbitRelQuotientFirstHomologyEquiv c :=
  -- The forward map `toFun` of `e.toHomotopyEquiv` is the continuous map `e`.
  L.firstHomologyEquivOfHomotopyEquiv_singularHomologyMap e.toHomotopyEquiv c

/-- **Period displacement.** The homology class of a loop `γ` in `X` corresponds to `Γ 1 - Γ 0`,
for any continuous `Γ : I → E` with `γ t = e [Γ t]`. -/
theorem firstHomologyEquivOfHomeomorph_loopClass (e : AddAction.orbitRel.Quotient L E ≃ₜ X)
    {x : X} (γ : Path x x) (Γ : C(I, E))
    (hΓ : ∀ t, e (_root_.Quotient.mk (AddAction.orbitRel L E) (Γ t)) = γ t) :
    (L.firstHomologyEquivOfHomeomorph e
        (H₁AddEquivHomology ℤ (TopCat.of X) (loopClass ℤ (X := TopCat.of X) γ)) : E) =
      Γ 1 - Γ 0 :=
  L.firstHomologyEquivOfHomotopyEquiv_loopClass e.toHomotopyEquiv γ Γ fun t ↦
    (e.eq_symm_apply.2 (hΓ t)).symm

/-- **Naturality.** Let `e : E / L ≃ₜ X` and `e' : E' / L' ≃ₜ X'` be homeomorphisms, and let
`ψ : X → X'` be a continuous map and `f : E → E'` a continuous additive map with
`ψ (e [v]) = e' [f v]`. On first homology, `ψ` acts as the restriction of `f` to the lattices. -/
theorem firstHomologyEquivOfHomeomorph_singularHomologyMap_of_mk
    (e : AddAction.orbitRel.Quotient L E ≃ₜ X) {E' : Type} [AddCommGroup E'] [TopologicalSpace E']
    [IsTopologicalAddGroup E'] [SimplyConnectedSpace E'] (L' : AddSubgroup E') [DiscreteTopology L']
    {X' : Type} [TopologicalSpace X'] (e' : AddAction.orbitRel.Quotient L' E' ≃ₜ X')
    (f : E →+ E') (hf : Continuous f) (ψ : C(X, X'))
    (hψ : ∀ v, ψ (e (_root_.Quotient.mk _ v)) =
      e' (_root_.Quotient.mk (AddAction.orbitRel L' E') (f v)))
    (c : ((singularChains ℤ).obj (TopCat.of X)).homology 1) :
    (L'.firstHomologyEquivOfHomeomorph e' (ContinuousMap.singularHomologyMap ℤ 1 ψ c) : E') =
      f (L.firstHomologyEquivOfHomeomorph e c) := by
  -- Read `ψ` on the orbit spaces, where it is induced by `f`.
  let φ : C(AddAction.orbitRel.Quotient L E, AddAction.orbitRel.Quotient L' E') :=
    e'.symm.toContinuousMap.comp (ψ.comp e.toContinuousMap)
  have hφ (v : E) : φ (_root_.Quotient.mk _ v) =
      _root_.Quotient.mk (AddAction.orbitRel L' E') (f v) := by
    simp [φ, hψ]
  have hcomp : e'.symm.toContinuousMap.comp ψ = φ.comp e.symm.toContinuousMap := by
    ext x
    simp [φ]
  rw [firstHomologyEquivOfHomeomorph_apply, firstHomologyEquivOfHomeomorph_apply,
    ← ContinuousMap.singularHomologyMap_comp, hcomp, ContinuousMap.singularHomologyMap_comp]
  exact L.orbitRelQuotientFirstHomologyEquiv_singularHomologyMap L' f hf φ hφ _

end Homeomorph

end AddSubgroup
