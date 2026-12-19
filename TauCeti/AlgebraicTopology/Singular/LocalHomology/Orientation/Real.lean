/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.IntervalGenerator
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Chart

import Mathlib.Analysis.Convex.Contractible
import TauCeti.AlgebraicTopology.Singular.Contractible

/-!
# The local orientations of the real line

The orientation of `ℝ` in which `1` is positive selects at each point `x` a local orientation of
`ℝ`, a generator of `H₁(ℝ, ℝ ∖ {x}; ℤ)` (`TauCeti.realLocalOrientation`, the
`OpenPartialHomeomorph.localOrientationOfOrientedChart` of the identity chart). This file
identifies it with an explicit relative cycle: it is **minus** the class of any path `γ` with
`γ 0 < x < γ 1`, that is, the class of a path through `x` running in the decreasing direction
(`TauCeti.coe_realLocalOrientation_eq_neg_pathPairHom`).

The sign comes from the convention for the generator of the reduced homology of the zero-sphere:
an orthonormal basis `b` of a one-dimensional space selects the class `[-b 0] - [b 0]`
(`TauCeti.reducedSingularHomologySphereIso_inv_ι`). The local homology isomorphism of the identity
chart is the connecting morphism of the pair `(ℝ, ℝ ∖ {x})` followed by radial projection about
`x` and that generator (`TauCeti.singularHomologyComplSingletonIsoOfOrientation_refl_hom`). The
connecting morphism sends the class of `γ` to `[γ 1] - [γ 0]`
(`TauCeti.cubeRelClass_singularHomologyMap_pathPairHom_singularHomologyδ`), and radial projection
sends this to `[1] - [-1]`, minus the selected generator for the basis `b 0 = 1`.

Since `H₁(ℝ) = 0`, the connecting morphism `H₁(ℝ, ℝ ∖ {x}) ⟶ H₀(ℝ ∖ {x})` is injective, so the
class of a path is determined by its endpoints. A path crossing `x` from right to left therefore
has minus the class of one crossing from left to right, and its class is the local orientation
(`TauCeti.coe_realLocalOrientation_eq_pathPairHom`).

## Main definitions

* `TauCeti.realLocalOrientation`: the local orientation of `ℝ` at `x` of the orientation in which
  `1` is positive.

## Main results

* `TauCeti.cubeRelClass_pathPairHom_singularHomologyComplSingletonIsoOfOrientation_hom`: with any
  coefficients, the oriented local homology isomorphism of `ℝ` at `x` sends the class of a path
  crossing `x` from left to right to `-1`.
* `TauCeti.coe_realLocalOrientation_eq_neg_pathPairHom`: the local orientation of the positive
  orientation of `ℝ` at `x` is minus the class of a path crossing `x` from left to right.
* `TauCeti.coe_realLocalOrientation_eq_pathPairHom`: it is the class of a path crossing `x` from
  right to left.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.3 (local orientations).
-/

public section

noncomputable section

open CategoryTheory Limits Set unitInterval

namespace TauCeti

variable {C : Type*} [Category C] [HasCoproducts.{0} C] [Abelian C] (R : C)

/-- **The positive local orientations of `ℝ`, with any coefficients.** For the orientation of
`ℝ` in which `1` is positive, the oriented local homology isomorphism
`H₁(ℝ, ℝ ∖ {x}; R) ≅ R` of the identity chart sends the class of a path `γ` with `γ 0 < x < γ 1`
to `-1`. -/
theorem cubeRelClass_pathPairHom_singularHomologyComplSingletonIsoOfOrientation_hom (γ : C(I, ℝ))
    {x : ℝ}
    (h₀ : γ 0 < x) (h₁ : x < γ 1) :
    cubeRelClass R ≫ TopPair.singularHomologyMap
        (pathPairHom (X := TopCat.of ℝ) (B := {x}ᶜ) γ (mem_compl_singleton_iff.2 h₀.ne)
          (mem_compl_singleton_iff.2 h₁.ne')) R 1 ≫
      (singularHomologyComplSingletonIsoOfOrientation R (OpenPartialHomeomorph.refl ℝ)
        (OpenPartialHomeomorph.mem_refl_source x) (Module.Basis.singleton (Fin 1) ℝ).orientation
          (by simp)).hom = -𝟙 R := by
  have hor : (OrthonormalBasis.singleton (Fin 1) ℝ).toBasis.orientation =
      (Module.Basis.singleton (Fin 1) ℝ).orientation :=
    congrArg Module.Basis.orientation OrthonormalBasis.toBasis_singleton
  rw [singularHomologyComplSingletonIsoOfOrientation_refl_hom,
    reducedSingularHomologySphereIsoOfOrientation_eq R _ _ (OrthonormalBasis.singleton (Fin 1) ℝ)
      hor]
  -- Before the sphere generator, the class of `γ` is minus the generator `[-1] - [1]`.
  have key : cubeRelClass R ≫ TopPair.singularHomologyMap
        (pathPairHom (X := TopCat.of ℝ) (B := {x}ᶜ) γ (mem_compl_singleton_iff.2 h₀.ne)
          (mem_compl_singleton_iff.2 h₁.ne')) R 1 ≫
        (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of ℝ))).reducedSingularHomologyδ R 0 ≫
        (reducedSingularHomologyFunctor R 0).map
          (TopCat.ofHom (complSingletonHomotopyEquivSphere x).toFun) =
      -(reducedSingularHomologySphereIso R (OrthonormalBasis.singleton (Fin 1) ℝ)).inv := by
    have hb : (OrthonormalBasis.singleton (Fin 1) ℝ) 0 = 1 :=
      OrthonormalBasis.singleton_apply _
    rw [← cancel_mono ((reducedSingularHomologyι R 0).app _)]
    simp only [Category.assoc]
    -- `erw` below: the homology of the subspace `ℝ ∖ {x}` appears both as the homology of the
    -- left simplicial set of the pair and as singular homology of `TopCat.of {x}ᶜ`, which agree
    -- only after unfolding `TopPair.ofSubset`.
    erw [(reducedSingularHomologyι R 0).naturality]
    rw [TopPair.reducedSingularHomologyδ_comp_ι_assoc]
    erw [cubeRelClass_singularHomologyMap_pathPairHom_singularHomologyδ_assoc]
    rw [Preadditive.neg_comp]
    erw [reducedSingularHomologySphereIso_inv_ι]
    rw [neg_sub]
    -- Radial projection about `x` sends `γ 1` to `1` and `γ 0` to `-1`.
    refine (Preadditive.sub_comp _ _ _).trans (congr_arg₂ (· - ·)
      ((singularHomology₀Section_naturality R _ _).trans (congrArg _ (Subtype.ext ?_)))
      ((singularHomology₀Section_naturality R _ _).trans (congrArg _ (Subtype.ext ?_))))
    · refine Eq.trans ?_ hb.symm
      simp [Real.norm_eq_abs, abs_of_pos (sub_pos.2 h₁), (sub_pos.2 h₁).ne']
    · rw [coe_neg_sphere]
      refine Eq.trans ?_ (congrArg Neg.neg hb.symm)
      simp only [ConcreteCategory.hom_ofHom, coe_complSingletonHomotopyEquivSphere_apply,
        Real.norm_eq_abs, abs_of_neg (sub_neg.2 h₀), neg_sub, smul_eq_mul]
      field_simp
      ring
  have h := key =≫ (reducedSingularHomologySphereIso R (OrthonormalBasis.singleton (Fin 1) ℝ)).hom
  simp only [Category.assoc, Preadditive.neg_comp, Iso.inv_hom_id] at h
  exact h

/-- **The positive local orientation of `ℝ`** at `x`: the local orientation selected by the
identity chart and the orientation of `ℝ` in which `1` is positive. It is the class of a path
crossing `x` from right to left (`TauCeti.coe_realLocalOrientation_eq_pathPairHom`). -/
def realLocalOrientation (x : ℝ) : LocalOrientation ℝ x 1 :=
  (OpenPartialHomeomorph.refl ℝ).localOrientationOfOrientedChart
    (OpenPartialHomeomorph.mem_refl_source x) (Module.Basis.singleton (Fin 1) ℝ).orientation
    (by simp)

/-- The positive local orientation of `ℝ` at `x` is the local orientation of the identity chart
for the orientation in which `1` is positive. -/
theorem realLocalOrientation_eq_localOrientationOfOrientedChart (x : ℝ) :
    realLocalOrientation x = (OpenPartialHomeomorph.refl ℝ).localOrientationOfOrientedChart
      (OpenPartialHomeomorph.mem_refl_source x) (Module.Basis.singleton (Fin 1) ℝ).orientation
      (by simp) :=
  (rfl)

/-- **The positive local orientations of `ℝ`.** For the orientation of `ℝ` in which `1` is
positive, the local orientation at `x` selected by the identity chart is minus the class in
`H₁(ℝ, ℝ ∖ {x}; ℤ)` of any path `γ` with `γ 0 < x < γ 1`: it is the class of a path crossing `x`
from right to left. -/
theorem coe_realLocalOrientation_eq_neg_pathPairHom (γ : C(I, ℝ)) {x : ℝ}
    (h₀ : γ 0 < x) (h₁ : x < γ 1) :
    (realLocalOrientation x).val =
      -(cubeRelClass (ModuleCat.of ℤ (ULift.{0} ℤ)) ≫ TopPair.singularHomologyMap
        (pathPairHom (X := TopCat.of ℝ) (B := {x}ᶜ) γ (mem_compl_singleton_iff.2 h₀.ne)
          (mem_compl_singleton_iff.2 h₁.ne')) _ 1).hom (ULift.up 1) := by
  set e := singularHomologyComplSingletonIsoOfOrientation (ModuleCat.of ℤ (ULift.{0} ℤ))
    (OpenPartialHomeomorph.refl ℝ) (OpenPartialHomeomorph.mem_refl_source x)
    (Module.Basis.singleton (Fin 1) ℝ).orientation (by simp)
  set g := cubeRelClass (ModuleCat.of ℤ (ULift.{0} ℤ)) ≫ TopPair.singularHomologyMap
    (pathPairHom (X := TopCat.of ℝ) (B := {x}ᶜ) γ (mem_compl_singleton_iff.2 h₀.ne)
      (mem_compl_singleton_iff.2 h₁.ne')) _ 1
  -- `-g` is a right inverse of `e.hom`, hence its inverse.
  have hinv : e.inv = -g := by
    have hcomp : (-g) ≫ e.hom = 𝟙 _ := by
      rw [Preadditive.neg_comp, Category.assoc,
        cubeRelClass_pathPairHom_singularHomologyComplSingletonIsoOfOrientation_hom _ γ h₀ h₁,
        neg_neg]
    rw [← Category.id_comp e.inv, ← hcomp, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [realLocalOrientation_eq_localOrientationOfOrientedChart,
    OpenPartialHomeomorph.coe_localOrientationOfOrientedChart]
  rw [hinv]
  simp only [ModuleCat.hom_neg, LinearMap.neg_apply]
  -- `(1 : ULift ℤ)` is `ULift.up 1`.
  exact congrArg (fun u ↦ -g.hom u) (ULift.ext ULift.one_down)

/-- **The positive local orientations of `ℝ`, along a decreasing crossing.** For the orientation
of `ℝ` in which `1` is positive, the local orientation at `x` selected by the identity chart is the
class in `H₁(ℝ, ℝ ∖ {x}; ℤ)` of any path `γ` with `γ 1 < x < γ 0`, crossing `x` from right to
left. -/
theorem coe_realLocalOrientation_eq_pathPairHom (γ : C(I, ℝ)) {x : ℝ}
    (h₀ : x < γ 0) (h₁ : γ 1 < x) :
    (realLocalOrientation x).val =
      (cubeRelClass (ModuleCat.of ℤ (ULift.{0} ℤ)) ≫ TopPair.singularHomologyMap
        (pathPairHom (X := TopCat.of ℝ) (B := {x}ᶜ) γ (mem_compl_singleton_iff.2 h₀.ne')
          (mem_compl_singleton_iff.2 h₁.ne)) _ 1).hom (ULift.up 1) := by
  set R := ModuleCat.of ℤ (ULift.{0} ℤ)
  -- The straight path from `γ 1` to `γ 0` crosses `x` from left to right.
  set γ' : C(I, ℝ) := ⟨fun t ↦ γ 1 + t * (γ 0 - γ 1), by fun_prop⟩
  have h₀' : γ' 0 < x := by simpa [γ'] using h₁
  have h₁' : x < γ' 1 := by simpa [γ'] using h₀
  rw [coe_realLocalOrientation_eq_neg_pathPairHom γ' h₀' h₁']
  -- Since `H₁(ℝ) = 0`, the connecting morphism is injective, and the classes of `γ` and `γ'`
  -- have opposite boundaries `[γ 1] - [γ 0]` and `[γ 0] - [γ 1]`.
  have hmono : Mono ((TopPair.ofSubset ({x}ᶜ : Set (TopCat.of ℝ))).singularHomologyδ R 1 0 rfl) :=
    ((TopPair.ofSubset ({x}ᶜ : Set (TopCat.of ℝ))).singularHomology_exact_relative R 1 0).mono_g
      ((isZero_singularHomologyFunctor_of_contractibleSpace R (TopCat.of ℝ) one_ne_zero).eq_of_src
        _ _)
  have hsum : cubeRelClass R ≫ TopPair.singularHomologyMap
        (pathPairHom (X := TopCat.of ℝ) (B := {x}ᶜ) γ (mem_compl_singleton_iff.2 h₀.ne')
          (mem_compl_singleton_iff.2 h₁.ne)) R 1 =
      -(cubeRelClass R ≫ TopPair.singularHomologyMap
        (pathPairHom (X := TopCat.of ℝ) (B := {x}ᶜ) γ' (mem_compl_singleton_iff.2 h₀'.ne)
          (mem_compl_singleton_iff.2 h₁'.ne')) R 1) := by
    refine (cancel_mono
      ((TopPair.ofSubset ({x}ᶜ : Set (TopCat.of ℝ))).singularHomologyδ R 1 0 rfl)).1 ?_
    rw [Preadditive.neg_comp, Category.assoc, Category.assoc,
      cubeRelClass_singularHomologyMap_pathPairHom_singularHomologyδ,
      cubeRelClass_singularHomologyMap_pathPairHom_singularHomologyδ]
    have e₀ : (⟨γ' 0, mem_compl_singleton_iff.2 h₀'.ne⟩ : ({x}ᶜ : Set ℝ)) =
        ⟨γ 1, mem_compl_singleton_iff.2 h₁.ne⟩ := Subtype.ext (by simp [γ'])
    have e₁ : (⟨γ' 1, mem_compl_singleton_iff.2 h₁'.ne'⟩ : ({x}ᶜ : Set ℝ)) =
        ⟨γ 0, mem_compl_singleton_iff.2 h₀.ne'⟩ := Subtype.ext (by simp [γ'])
    refine Eq.trans ?_ (neg_sub _ _).symm
    exact congr_arg₂ (· - ·) (congrArg _ e₀.symm) (congrArg _ e₁.symm)
  rw [hsum]
  simp only [ModuleCat.hom_neg, LinearMap.neg_apply, R]

end TauCeti
