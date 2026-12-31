/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Cubical.Representative
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Real
import TauCeti.AlgebraicTopology.Singular.Coefficients.Disk
import TauCeti.AlgebraicTopology.Singular.Cubical.Triangulation.CoordinateClass

/-!
# The local class of a path is represented by the path

Let `γ` be a path of `X` whose endpoints lie outside `S`. Its class in `H₁(X, X ∖ S; ℤ)`, the image
of the class of the standard simplex of `I¹` (`TauCeti.cubeRelClass`) under the map of pairs of `γ`
(`TauCeti.pathPairHom`), is represented by the singular `1`-cube `γ`
(`TauCeti.isLocalCubicalRepresentative_ofCube_pathPairHom`).

In particular minus the positive local orientation of `ℝ` at `x` is represented by every path
crossing `x` from right to left
(`TauCeti.isLocalCubicalRepresentative_ofCube_neg_realLocalOrientation`), so that
cross products with it can be computed on cubical chains.
-/

public section

noncomputable section

open CategoryTheory Set TopPair unitInterval

namespace TauCeti

/-- **The class of a path is represented by the path.** For a path `γ` with end points outside `S`,
the class of `γ` in `H₁(X, X ∖ S; ℤ)` is represented by the singular `1`-cube `γ`. -/
theorem isLocalCubicalRepresentative_ofCube_pathPairHom {X : Type} [TopologicalSpace X]
    {S : Set X} (γ : C(I, X)) (h₀ : γ 0 ∈ Sᶜ) (h₁ : γ 1 ∈ Sᶜ) :
    IsLocalCubicalRepresentative S
      (NormalizedCubicalChain.ofCube X ℤ (γ.comp ⟨fun z : Fin 1 → I ↦ z 0, by fun_prop⟩))
      ((cubeRelClass (ModuleCat.of ℤ (ULift.{0} ℤ)) ≫ TopPair.singularHomologyMap
        (pathPairHom (X := TopCat.of X) (B := Sᶜ) γ h₀ h₁) _ 1).hom (ULift.up 1)) := by
  -- Read with coefficients `ℤ`, the class is the image of the coordinate class of `I¹`.
  have hu : (uliftIntSingularHomologyIso (ofSubset (Sᶜ : Set (TopCat.of X))) 1).hom
      ((cubeRelClass (ModuleCat.of ℤ (ULift.{0} ℤ)) ≫ TopPair.singularHomologyMap
        (pathPairHom (X := TopCat.of X) (B := Sᶜ) γ h₀ h₁) _ 1).hom (ULift.up 1)) =
      TopPair.singularHomologyMap (pathPairHom (X := TopCat.of X) (B := Sᶜ) γ h₀ h₁)
        (ModuleCat.of ℤ ℤ) 1 (coordinateCubeClass ℤ 0) := by
    have h : (cubeRelClass (ModuleCat.of ℤ (ULift.{0} ℤ)) ≫ TopPair.singularHomologyMap
        (pathPairHom (X := TopCat.of X) (B := Sᶜ) γ h₀ h₁) _ 1) ≫
          (uliftIntSingularHomologyIso _ 1).hom =
        uliftIntIso.hom ≫ cubeRelClass (ModuleCat.of ℤ ℤ) ≫ TopPair.singularHomologyMap
          (pathPairHom (X := TopCat.of X) (B := Sᶜ) γ h₀ h₁) _ 1 := by
      rw [Category.assoc, uliftIntSingularHomologyIso_hom,
        singularHomologyMap_singularHomologyCoefficientMap,
        cubeRelClass_coefficient_naturality_assoc]
    refine (ConcreteCategory.congr_hom h (ULift.up 1)).trans ?_
    rw [coordinateCubeClass_zero, ConcreteCategory.comp_apply, uliftIntIso_hom_apply,
      ConcreteCategory.comp_apply]
  have hc := IsCubicalRepresentative.map (pathPairHom (X := TopCat.of X) (B := Sᶜ) γ h₀ h₁)
    (isCubicalRepresentative_ofCube_upCube ℤ 0)
  have hn := ConcreteCategory.congr_hom (TopPair.singularCubicalHomologyIso_inv_naturality ℤ
    (pathPairHom (X := TopCat.of X) (B := Sᶜ) γ h₀ h₁) 1)
    (((cubeBoundaryPair.{0} 1).cubicalChainComplex ℤ).homologyπ 1 (cubeBoundaryPairCycle ℤ 0))
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    ← coordinateCubeClass_eq_singularCubicalHomologyIso_inv] at hn
  rw [isLocalCubicalRepresentative_iff, hu, ← hn, Iso.inv_hom_id_apply]
  rw [NormalizedCubicalChain.map_ofCube] at hc
  have he : (Hom.fst (pathPairHom (X := TopCat.of X) (B := Sᶜ) γ h₀ h₁)).hom.comp (upCube 1) =
      γ.comp ⟨fun z : Fin 1 → I ↦ z 0, by fun_prop⟩ := by
    ext z
    have hz : (upCube 1 z : cubeModel 1) = cubePoint (z 0) :=
      ULift.ext (funext fun i ↦ (congrArg z (Subsingleton.elim i 0)).trans
        (congrFun (cubePoint_down (z 0)) i).symm)
    rw [ContinuousMap.comp_apply, hz]
    exact pathPairHom_fst_apply (X := TopCat.of X) (B := Sᶜ) γ h₀ h₁ (z 0)
  rwa [he] at hc

/-- Minus the positive local orientation of `ℝ` at `x` is represented by every path crossing `x`
from right to left, as a singular `1`-cube. -/
theorem isLocalCubicalRepresentative_ofCube_neg_realLocalOrientation (γ : C(I, ℝ)) {x : ℝ}
    (h₀ : x < γ 0) (h₁ : γ 1 < x) :
    IsLocalCubicalRepresentative {x}
      (NormalizedCubicalChain.ofCube ℝ ℤ (γ.comp ⟨fun z : Fin 1 → I ↦ z 0, by fun_prop⟩))
      (-(realLocalOrientation x)).val := by
  rw [LocalOrientation.coe_neg, coe_realLocalOrientation_eq_neg_pathPairHom γ h₀ h₁, neg_neg]
  exact isLocalCubicalRepresentative_ofCube_pathPairHom γ _ _

end TauCeti
