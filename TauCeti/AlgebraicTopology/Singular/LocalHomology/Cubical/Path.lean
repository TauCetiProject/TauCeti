/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Cubical.Representative
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Model
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Real
import TauCeti.AlgebraicTopology.Singular.Coefficients.Disk
import TauCeti.AlgebraicTopology.Singular.Cubical.Triangulation.CoordinateClass

/-!
# The local class of a path is represented by the path

Let `γ` be a path of `X` whose endpoints lie outside `S`. Its class in `H₁(X, X ∖ S; ℤ)`, the image
of the class of the standard simplex of `I¹` (`TauCeti.cubeRelClass`) under the map of pairs of `γ`
(`TauCeti.pathPairHom`), is represented by the singular `1`-cube `γ`
(`TauCeti.isLocalCubicalRepresentative_ofCube_pathPairHom`).

In particular the positive local orientation of `ℝ` at `x` is represented by every path crossing
`x` from right to left (`TauCeti.isLocalCubicalRepresentative_ofCube_realLocalOrientation`), so that
cross products with it can be computed on cubical chains. It follows that a strictly increasing map
of `ℝ` preserves the positive local orientations
(`TauCeti.localHomologyMap_realLocalOrientation_of_strictMono`), that a strictly decreasing one
reverses them (`TauCeti.localHomologyMap_realLocalOrientation_of_strictAnti`), and that together
they are a homological orientation of `ℝ` (`TauCeti.realHomologicalOrientation`).
-/

public section

noncomputable section

open CategoryTheory Metric Set TopPair Topology unitInterval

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

/-- The positive local orientation of `ℝ` at `x` is represented by every path crossing `x` from
right to left, as a singular `1`-cube. -/
theorem isLocalCubicalRepresentative_ofCube_realLocalOrientation (γ : C(I, ℝ)) {x : ℝ}
    (h₀ : x < γ 0) (h₁ : γ 1 < x) :
    IsLocalCubicalRepresentative {x}
      (NormalizedCubicalChain.ofCube ℝ ℤ (γ.comp ⟨fun z : Fin 1 → I ↦ z 0, by fun_prop⟩))
      (realLocalOrientation x).val := by
  rw [coe_realLocalOrientation_eq_pathPairHom γ h₀ h₁]
  exact isLocalCubicalRepresentative_ofCube_pathPairHom γ _ _

section Monotone

variable {g : C(ℝ, ℝ)} {x y : ℝ}

/-- **Increasing maps preserve the positive local orientation of `ℝ`.** -/
theorem localHomologyMap_realLocalOrientation_of_strictMono (hg : StrictMono g) (hxy : g x = y)
    (h : g ⁻¹' {y} ⊆ {x}) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) g h 1 (realLocalOrientation x).val =
      (realLocalOrientation y).val := by
  subst hxy
  -- The image of a path crossing `x` from right to left crosses `g x` from right to left.
  let γ : C(I, ℝ) := ⟨fun t ↦ x + 1 - 2 * t, by fun_prop⟩
  have h₀ : x < γ 0 := by simp [γ]
  have h₁ : γ 1 < x := by simp only [γ, ContinuousMap.coe_mk, Icc.coe_one]; linarith
  have hrep := (isLocalCubicalRepresentative_ofCube_realLocalOrientation γ h₀ h₁).map g h
  rw [NormalizedCubicalChain.map_ofCube] at hrep
  exact hrep.unique (isLocalCubicalRepresentative_ofCube_realLocalOrientation (g.comp γ)
    (hg h₀) (hg h₁))

/-- **Decreasing maps reverse the positive local orientation of `ℝ`.** -/
theorem localHomologyMap_realLocalOrientation_of_strictAnti (hg : StrictAnti g) (hxy : g x = y)
    (h : g ⁻¹' {y} ⊆ {x}) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) g h 1 (realLocalOrientation x).val =
      -(realLocalOrientation y).val := by
  subst hxy
  -- The image of a path crossing `x` from left to right crosses `g x` from right to left.
  let γ : C(I, ℝ) := ⟨fun t ↦ x - 1 + 2 * t, by fun_prop⟩
  have h₀ : γ 0 < x := by simp [γ]
  have h₁ : x < γ 1 := by simp only [γ, ContinuousMap.coe_mk, Icc.coe_one]; linarith
  have hrep := (isLocalCubicalRepresentative_ofCube_pathPairHom (S := {x}) γ h₀.ne h₁.ne').map g h
  rw [NormalizedCubicalChain.map_ofCube] at hrep
  rw [coe_realLocalOrientation_eq_neg_pathPairHom γ h₀ h₁, map_neg]
  exact congrArg Neg.neg (hrep.unique (isLocalCubicalRepresentative_ofCube_realLocalOrientation
    (g.comp γ) (hg h₀) (hg h₁)))

end Monotone

/-- Near every point the positive local orientations of `ℝ` are the restrictions of one class. -/
private lemma exists_mem_nhds_localHomologyRestriction_eq_realLocalOrientation (x : ℝ) :
    ∃ K ∈ 𝓝 x, ∃ β : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) K 1,
      ∀ y (hy : y ∈ K), localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ))
        (singleton_subset_iff.2 hy) 1 β = (realLocalOrientation y).val := by
  -- Near `x`, the class of a path crossing `[x - 1, x + 1]` from right to left.
  let γ : C(I, ℝ) := ⟨fun t ↦ x + 2 - 4 * t, by fun_prop⟩
  have hγ₀ : γ 0 = x + 2 := by simp [γ]
  have hγ₁ : γ 1 = x - 2 := by simp only [γ, ContinuousMap.coe_mk, Icc.coe_one]; ring
  have h₀ : γ 0 ∈ (closedBall x 1)ᶜ := by simp [hγ₀]
  have h₁ : γ 1 ∈ (closedBall x 1)ᶜ := by simp [hγ₁]
  refine ⟨closedBall x 1, closedBall_mem_nhds x one_pos, _, fun y hy ↦
    ((isLocalCubicalRepresentative_ofCube_pathPairHom γ h₀ h₁).restriction _).unique
      (isLocalCubicalRepresentative_ofCube_realLocalOrientation γ ?_ ?_)⟩
  all_goals rw [Real.closedBall_eq_Icc, mem_Icc] at hy
  · rw [hγ₀]; linarith
  · rw [hγ₁]; linarith

/-- **The positive orientation of `ℝ`**, whose local orientation at `x` is
`TauCeti.realLocalOrientation x`. -/
def realHomologicalOrientation : HomologicalOrientation ℝ ℝ 1 :=
  .ofLocalClass realLocalOrientation
    exists_mem_nhds_localHomologyRestriction_eq_realLocalOrientation

/-- The local orientations of the positive orientation of `ℝ`. -/
@[simp]
theorem realHomologicalOrientation_apply (x : ℝ) :
    realHomologicalOrientation x = realLocalOrientation x :=
  HomologicalOrientation.ofLocalClass_apply _ _ x

end TauCeti
