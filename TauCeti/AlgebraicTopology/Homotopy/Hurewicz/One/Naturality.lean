/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Basic
public import TauCeti.AlgebraicTopology.FundamentalGroup.BasepointChange

import TauCeti.AlgebraicTopology.FundamentalGroup.Basic

/-!
# Naturality of the Hurewicz map in degree one

The Hurewicz map `π₁(X, x) → H₁(X; R)` of `TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Basic`
is natural in continuous maps, with respect to the map induced on the first homology group of the
singular chain complex, and it does not depend on the base point: changing the base point along a
path, which conjugates loops by the path, does not change their homology classes. The spaces live
in an arbitrary universe `u` and the coefficients in any ring `R : Type u`.

## Main results

* `ContinuousMap.singularHomologyMap_loopClass`: the map induced on first singular homology by a
  continuous map sends the class of a loop to the class of its image.
* `TauCeti.HurewiczOne.homologyMap_H₁AddEquivHomology_hurewiczAb`: naturality of the Hurewicz
  map on the abelianized fundamental group.
* `TauCeti.HurewiczOne.homologyMap_hurewiczHomologyAddEquiv`: the same for the Hurewicz
  isomorphism of path-connected spaces.
* `TauCeti.HurewiczOne.homologyMap_hurewiczHomologyAddEquiv_mapOfEq`: the same for a map carrying
  the base point to a prescribed base point of the target.
* `TauCeti.HurewiczOne.hurewicz₁_fundamentalGroupMulEquivOfPath`: the Hurewicz map is invariant
  under the change of base point along a path.
* `ContinuousMap.singularHomologyMap_one_surjective` and
  `ContinuousMap.ker_singularHomologyMap_one_toAddSubgroup`: a continuous map of path-connected
  spaces that is surjective on fundamental groups is surjective on first integral homology, and
  its kernel there is spanned by the Hurewicz classes of the loops it kills.
* `ContinuousMap.surjective_fundamentalGroupMap_of_singularHomologyMap_one_surjective`: conversely,
  a map surjective on first integral homology is surjective on fundamental groups if the
  fundamental group of the target is commutative.

## References

* A. Hatcher, *Algebraic Topology*, Theorem 2A.1.
-/

public section

noncomputable section

open CategoryTheory Convexity Simplicial unitInterval TauCeti.TopCat

universe u

namespace TauCeti.HurewiczOne

variable {R : Type u} [Ring R] {X Y : TopCat.{u}} (f : X ⟶ Y)

lemma map_mem_cycles₁ {c : ((singularChains R).obj X).X 1} (hc : c ∈ cycles₁ R X) :
    ((singularChains R).map f).f 1 c ∈ cycles₁ R Y := by
  have hc' : ((singularChains R).obj X).d 1 0 c = 0 := mem_cycles₁_iff.1 hc
  exact mem_cycles₁ (by rw [HomologicalComplex.Hom.comm_apply, hc', map_zero])

/-- The map induced on the first homology group of the singular chain complex sends the class of
a `1`-cycle to the class of its image. -/
lemma homologyMap_H₁AddEquivHomology_mk (c : cycles₁ R X) :
    (HomologicalComplex.homologyMap ((singularChains R).map f) 1).hom
        (H₁AddEquivHomology R X (H₁.mk c)) =
      H₁AddEquivHomology R Y
        (H₁.mk ⟨((singularChains R).map f).f 1 c, map_mem_cycles₁ f c.property⟩) := by
  let z := ((singularChains R).obj X).moduleCatCyclesMk (c : ((singularChains R).obj X).X 1) 0
    (by simp) c.property
  have hz : (((singularChains R).obj X).iCycles 1).hom z = c :=
    ((singularChains R).obj X).iCycles_moduleCatCyclesMk 1 _ 0 (by simp) c.property
  have h₁ := congr($(HomologicalComplex.homologyπ_naturality ((singularChains R).map f) 1).hom z)
  have h₂ := congr($(HomologicalComplex.cyclesMap_i ((singularChains R).map f) 1).hom z)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h₁ h₂
  rw [H₁AddEquivHomology_mk c z hz, h₁]
  refine (H₁AddEquivHomology_mk _ _ ?_).symm
  rw [h₂, hz]

-- Not a simp lemma: `TauCeti.singularChainComplexFunctor_obj_map` rewrites the chain map inside
-- the left-hand side first, so the `simpNF` linter rejects it.
lemma homologyMap_H₁AddEquivHomology_loopClass {x : X} (γ : Path x x) :
    (HomologicalComplex.homologyMap ((singularChains R).map f) 1).hom
        (H₁AddEquivHomology R X (loopClass R γ)) =
      H₁AddEquivHomology R Y (loopClass R (γ.map (f.hom).continuous)) := by
  rw [loopClass_def, homologyMap_H₁AddEquivHomology_mk, loopClass_def]
  congr 2
  refine Subtype.ext ((singularChains_map_f_pathChain f _).trans
    (congrArg (pathChain R) (ContinuousMap.ext fun t ↦ ?_)))
  simp

/-- **Naturality of the Hurewicz map**: for a continuous map `f`, the map induced on the first
homology group of the singular chain complex corresponds to the map induced on fundamental
groups. -/
theorem homologyMap_H₁AddEquivHomology_hurewiczAb {x : X}
    (a : Additive (Group.Abelianization (FundamentalGroup X x))) :
    (HomologicalComplex.homologyMap ((singularChains R).map f) 1).hom
        (H₁AddEquivHomology R X (hurewiczAb R x a)) =
      H₁AddEquivHomology R Y (hurewiczAb R (f x) (Additive.ofMul (Group.Abelianization.map
        (FundamentalGroup.map f.hom x) a.toMul))) := by
  induction a using Additive.rec with | ofMul a =>
  induction a using Quot.ind with | mk p =>
  obtain ⟨p⟩ := p
  induction p using Path.Homotopic.Quotient.ind with | mk γ =>
  rw [Group.Abelianization.mk_eq_of, toMul_ofMul, Group.Abelianization.map_of,
    FundamentalGroup.map_fromPath f.hom x γ, hurewiczAb_ofMul_of_mk,
    hurewiczAb_ofMul_of_mk, homologyMap_H₁AddEquivHomology_loopClass]

/-- **Naturality of the Hurewicz isomorphism** of path-connected spaces. -/
theorem homologyMap_hurewiczHomologyAddEquiv [PathConnectedSpace X] [PathConnectedSpace Y]
    {x : X} (e : R ≃+* ℤ) (a : Additive (Group.Abelianization (FundamentalGroup X x))) :
    (HomologicalComplex.homologyMap ((singularChains R).map f) 1).hom
        (hurewiczHomologyAddEquiv x e a) =
      hurewiczHomologyAddEquiv (f x) e (Additive.ofMul (Group.Abelianization.map
        (FundamentalGroup.map f.hom x) a.toMul)) := by
  rw [hurewiczHomologyAddEquiv_apply, hurewiczHomologyAddEquiv_apply,
    homologyMap_H₁AddEquivHomology_hurewiczAb]

/-- **Naturality of the Hurewicz isomorphism** of path-connected spaces, for a continuous map
carrying the base point `x` to a prescribed base point `y` of the target. -/
theorem homologyMap_hurewiczHomologyAddEquiv_mapOfEq [PathConnectedSpace X]
    [PathConnectedSpace Y] {x : X} {y : Y} (h : f x = y) (e : R ≃+* ℤ)
    (a : Additive (Group.Abelianization (FundamentalGroup X x))) :
    (HomologicalComplex.homologyMap ((singularChains R).map f) 1).hom
        (hurewiczHomologyAddEquiv x e a) =
      hurewiczHomologyAddEquiv y e (Additive.ofMul (Group.Abelianization.map
        (FundamentalGroup.mapOfEq f.hom h) a.toMul)) := by
  subst h
  rw [FundamentalGroup.mapOfEq_rfl, homologyMap_hurewiczHomologyAddEquiv]

/-- A pointed continuous map between path-connected spaces whose image on fundamental groups lies
in the commutator subgroup induces the zero map on first integral homology. -/
theorem homologyMap_eq_zero_of_range_mapOfEq_le_commutator {X₀ Y₀ : TopCat.{0}}
    [PathConnectedSpace X₀] [PathConnectedSpace Y₀]
    (f₀ : X₀ ⟶ Y₀) {x : X₀} {y : Y₀} (h : f₀ x = y)
    (hRange : (FundamentalGroup.mapOfEq f₀.hom h).range ≤ commutator (FundamentalGroup Y₀ y)) :
    (HomologicalComplex.homologyMap ((singularChains ℤ).map f₀) 1).hom = 0 := by
  ext c
  obtain ⟨d, rfl⟩ := (hurewiczHomologyAddEquiv x (.refl ℤ)).surjective c
  obtain ⟨k, rfl⟩ := Group.Abelianization.exists_eq_ofMul_of d
  rw [homologyMap_hurewiczHomologyAddEquiv_mapOfEq f₀ h]
  have hk : FundamentalGroup.mapOfEq f₀.hom h k ∈ commutator (FundamentalGroup Y₀ y) :=
    hRange ⟨k, rfl⟩
  have h1 : Group.Abelianization.of (FundamentalGroup.mapOfEq f₀.hom h k) = 1 :=
    MonoidHom.mem_ker.1 (by rwa [Group.Abelianization.ker_of])
  simp [h1]

/-- **Independence of the base point**: the Hurewicz map is invariant under the change of base
point along a path. -/
-- Not a simp lemma: `FundamentalGroup.fundamentalGroupMulEquivOfPath_apply` is a simp lemma and
-- rewrites the left-hand side first, so the `simpNF` linter rejects it.
theorem hurewicz₁_fundamentalGroupMulEquivOfPath {x x' : X} (p : Path x x')
    (a : FundamentalGroup X x) :
    hurewicz₁ R X x' (FundamentalGroup.fundamentalGroupMulEquivOfPath p a) =
      hurewicz₁ R X x a := by
  obtain ⟨a⟩ := a
  induction a using Path.Homotopic.Quotient.ind with | mk γ =>
  rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_apply]
  dsimp only
  rw [← Path.Homotopic.Quotient.mk_symm,
    ← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans, hurewicz₁_mk,
    hurewicz₁_mk]
  have h := loopClass_trans_trans_symm (R := R) p.symm γ
  rw [Path.symm_symm] at h
  rw [h]

/-- Changing the base point along a path does not change the singular homology class supplied
by the degree-one Hurewicz isomorphism. -/
theorem hurewiczHomologyAddEquiv_fundamentalGroupMulEquivOfPath [PathConnectedSpace X]
    {x x' : X} (p : Path x x') (e : R ≃+* ℤ) (a : FundamentalGroup X x) :
    hurewiczHomologyAddEquiv x' e (Additive.ofMul (Group.Abelianization.of
      (FundamentalGroup.fundamentalGroupMulEquivOfPath p a))) =
      hurewiczHomologyAddEquiv x e (Additive.ofMul (Group.Abelianization.of a)) := by
  simp only [hurewiczHomologyAddEquiv_apply, hurewiczAb_ofMul_of]
  exact congrArg (fun z ↦ H₁AddEquivHomology R X (Multiplicative.toAdd z))
    (hurewicz₁_fundamentalGroupMulEquivOfPath p a)

end TauCeti.HurewiczOne

namespace ContinuousMap

open TauCeti.HurewiczOne

/-- The map induced on first singular homology by a continuous map sends the class of a loop to
the class of its image. -/
theorem singularHomologyMap_loopClass {R : Type u} [Ring R] {Y Z : Type u} [TopologicalSpace Y]
    [TopologicalSpace Z] (g : C(Y, Z)) {y : Y} (γ : Path y y) :
    singularHomologyMap R 1 g (H₁AddEquivHomology R (TopCat.of Y) (loopClass R γ)) =
      H₁AddEquivHomology R (TopCat.of Z) (loopClass R (γ.map g.continuous)) :=
  homologyMap_H₁AddEquivHomology_loopClass (TopCat.ofHom g) γ

section Surjective

variable {R : Type u} [Ring R] {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z]
  [PathConnectedSpace Y] [PathConnectedSpace Z] (e : R ≃+* ℤ) (g : C(Y, Z)) {y : Y}

include e

/-- **A map surjective on `π₁` is surjective on `H₁`.** A continuous map of path-connected spaces
that is surjective on fundamental groups at some base point is surjective on first singular
homology with integer coefficients, read through a ring `R ≃+* ℤ`. -/
theorem singularHomologyMap_one_surjective
    (hg : Function.Surjective (FundamentalGroup.map g y)) :
    Function.Surjective (singularHomologyMap R 1 g) := by
  intro c
  obtain ⟨b, rfl⟩ := (hurewiczHomologyAddEquiv (X := TopCat.of Z) (g y) e).surjective c
  obtain ⟨a, rfl⟩ := Group.Abelianization.exists_eq_ofMul_of b
  obtain ⟨k, rfl⟩ := hg a
  refine ⟨hurewiczHomologyAddEquiv (X := TopCat.of Y) y e (.ofMul (.of k)), ?_⟩
  rw [singularHomologyMap, homologyMap_hurewiczHomologyAddEquiv (TopCat.ofHom g) e, toMul_ofMul,
    Group.Abelianization.map_of]
  simp only [TopCat.hom_ofHom]

/-- **A map surjective on `H₁` is surjective on `π₁` if the target group is commutative.** A
continuous map of path-connected spaces that is surjective on first singular homology with integer
coefficients, read through a ring `R ≃+* ℤ`, is surjective on fundamental groups at every base point
where the fundamental group of the target is commutative. -/
theorem surjective_fundamentalGroupMap_of_singularHomologyMap_one_surjective
    [IsMulCommutative (FundamentalGroup Z (g y))]
    (hg : Function.Surjective (singularHomologyMap R 1 g)) :
    Function.Surjective (FundamentalGroup.map g y) := by
  intro b
  obtain ⟨c, hc⟩ := hg (hurewiczHomologyAddEquiv (X := TopCat.of Z) (g y) e (.ofMul (.of b)))
  obtain ⟨a, rfl⟩ := (hurewiczHomologyAddEquiv (X := TopCat.of Y) y e).surjective c
  obtain ⟨a, rfl⟩ := Group.Abelianization.exists_eq_ofMul_of a
  rw [singularHomologyMap, homologyMap_hurewiczHomologyAddEquiv (TopCat.ofHom g) e, toMul_ofMul,
    Group.Abelianization.map_of] at hc
  exact ⟨a, Group.Abelianization.of_injective <| Additive.ofMul.injective <|
    (hurewiczHomologyAddEquiv (X := TopCat.of Z) (g y) e).injective hc⟩

/-- **The kernel on `H₁` of a map surjective on `π₁`.** For a continuous map `g` of path-connected
spaces that is surjective on fundamental groups at `y`, the kernel of the induced map on first
singular homology with integer coefficients, read through a ring `R ≃+* ℤ`, is the image under the
Hurewicz isomorphism of the kernel of `g` on `π₁(Y, y)`: a class dies in `H₁` exactly when it is
the Hurewicz class of a loop that `g` makes null-homotopic. -/
theorem ker_singularHomologyMap_one_toAddSubgroup
    (hg : Function.Surjective (FundamentalGroup.map g y)) :
    (LinearMap.ker (singularHomologyMap R 1 g)).toAddSubgroup =
      (Subgroup.toAddSubgroup ((FundamentalGroup.map g y).ker.map Group.Abelianization.of)).map
        (hurewiczHomologyAddEquiv (X := TopCat.of Y) y e).toAddMonoidHom := by
  ext c
  obtain ⟨b, rfl⟩ := (hurewiczHomologyAddEquiv (X := TopCat.of Y) y e).surjective c
  rw [Submodule.mem_toAddSubgroup, LinearMap.mem_ker, singularHomologyMap,
    homologyMap_hurewiczHomologyAddEquiv (TopCat.ofHom g) e]
  simp [Group.Abelianization.map_ker_eq_ker_map _ hg]

end Surjective

end ContinuousMap
