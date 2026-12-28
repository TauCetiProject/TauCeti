/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Cubical.Representative
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Real
import TauCeti.AlgebraicTopology.Singular.Cubical.Triangulation.CoordinateClass

/-!
# The local class of a path is represented by the path

Let `γ` be a path of `X` whose endpoints lie outside `S`. Its class in `H₁(X, X ∖ S; ℤ)`, the image
of the class of the standard simplex of `I¹` (`TauCeti.cubeRelClass`) under the map of pairs of `γ`
(`TauCeti.pathPairHom`), is represented by the singular `1`-cube `γ`
(`TauCeti.isLocalCubicalRepresentative_ofCube_pathPairHom`).

In particular the positive local orientation of `ℝ` at `x` is represented by every path crossing
`x` from right to left (`TauCeti.isLocalCubicalRepresentative_ofCube_realLocalOrientation`), so that
cross products with it can be computed on cubical chains.
-/

public section

noncomputable section

open CategoryTheory Set TopPair unitInterval Simplicial

namespace TauCeti

/-- The relative class of a `1`-simplex is natural in the coefficients. -/
private lemma relClass₁_coefficient_naturality {R R' : ModuleCat.{0} ℤ} (φ : R ⟶ R')
    (Q : SSetPair.{0}) (s : Q.right _⦋1⦌) (v₀ v₁ : Q.left _⦋0⦌)
    (h₀ : Q.right.δ 1 s = Q.hom.app _ v₀) (h₁ : Q.right.δ 0 s = Q.hom.app _ v₁) :
    SSetPair.relClass₁ R Q s v₀ v₁ h₀ h₁ ≫
        HomologicalComplex.homologyMap (((SSetPair.chainComplexFunctor _).map φ).app Q) 1 =
      φ ≫ SSetPair.relClass₁ R' Q s v₀ v₁ h₀ h₁ := by
  have hπ := congrArg (fun f ↦ f.f 1)
    (congrArg (fun η ↦ η.app Q) ((SSetPair.chainComplexFunctorπ (ModuleCat.{0} ℤ)).naturality φ))
  simp only [NatTrans.comp_app, HomologicalComplex.comp_f] at hπ
  rw [SSetPair.relClass₁_eq, SSetPair.relClass₁_eq, Category.assoc,
    HomologicalComplex.homologyπ_naturality, HomologicalComplex.liftCycles_comp_cyclesMap_assoc,
    ← Category.assoc φ, HomologicalComplex.comp_liftCycles]
  congr 2
  rw [Category.assoc, ← SSet.ιChainComplex_chainComplexFunctor_map_app_f_assoc]
  exact congrArg (_ ≫ ·) hπ.symm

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
    rw [coordinateCubeClass_zero, cubeRelClass_singularHomologyMap,
      uliftIntSingularHomologyIso_hom, singularHomologyCoefficientMap_def]
    refine (ConcreteCategory.congr_hom (relClass₁_coefficient_naturality uliftIntIso.hom
      (toSSetPair.obj (ofSubset (Sᶜ : Set (TopCat.of X)))) _ _ _ _ _) (ULift.up 1)).trans ?_
    rw [ConcreteCategory.comp_apply, uliftIntIso_hom_apply]
    exact (ConcreteCategory.congr_hom (cubeRelClass_singularHomologyMap (ModuleCat.of ℤ ℤ)
      (pathPairHom (X := TopCat.of X) (B := Sᶜ) γ h₀ h₁)) (1 : ℤ)).symm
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

/-- The positive local orientation of `ℝ` at `x` is represented by every path crossing `x` from
right to left, as a singular `1`-cube. -/
theorem isLocalCubicalRepresentative_ofCube_realLocalOrientation (γ : C(I, ℝ)) {x : ℝ}
    (h₀ : x < γ 0) (h₁ : γ 1 < x) :
    IsLocalCubicalRepresentative {x}
      (NormalizedCubicalChain.ofCube ℝ ℤ (γ.comp ⟨fun z : Fin 1 → I ↦ z 0, by fun_prop⟩))
      (realLocalOrientation x).val := by
  rw [coe_realLocalOrientation_eq_pathPairHom γ h₀ h₁]
  exact isLocalCubicalRepresentative_ofCube_pathPairHom γ _ _

end TauCeti
