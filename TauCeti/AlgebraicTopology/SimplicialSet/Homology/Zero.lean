/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomologyZero
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Basic

/-!
# Vertex classes and the augmentation in degree zero

Vertex classes generate zeroth simplicial homology and commute with induced maps. In particular,
the augmentation is natural, and it is induced by the constant cochain with value `𝟙 R`
(`SSet.homologyπ_homology₀ε`). These facts let the augmentation kernels form a functor and let a
chosen vertex split the augmentation. Vertex classes and the augmentation are also natural in the
coefficient object (`SSet.ιHomology₀_coefficient_naturality`,
`SSet.homology₀ε_coefficient_naturality`).

The construction uses Mathlib's `SSet.homology₀ε` and `SSet.homology₀Iso`.
The mathematical convention is that of Hatcher, *Algebraic Topology*, Section 2.1.
-/

public section

noncomputable section

open CategoryTheory Limits Simplicial

universe w v u

namespace SSet

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Preadditive C]
  [CategoryWithHomology C] {X Y : SSet.{w}} (R : C)

/-- The class in zeroth homology of a vertex, with coefficients in `R`. -/
def ιHomology₀ (x : X _⦋0⦌) : R ⟶ X.homology R 0 :=
  (X.chainComplex R).liftCycles (X.ιChainComplex x) 0 (by simp) (by simp) ≫
    (X.chainComplex R).homologyπ 0

/-- A vertex class is the homology class of the cycle given by the vertex. -/
lemma ιHomology₀_def (x : X _⦋0⦌) :
    ιHomology₀ R x = (X.chainComplex R).liftCycles (X.ιChainComplex x) 0 (by simp) (by simp) ≫
      (X.chainComplex R).homologyπ 0 := by
  rw [ιHomology₀]

/-- A vertex, viewed as a degree-zero chain, has as homology class the vertex class. -/
@[reassoc]
lemma ιChainComplex_cycles₀Iso_inv_homologyπ (x : X _⦋0⦌) :
    X.ιChainComplex x ≫ (X.chainComplex R).cycles₀Iso.inv ≫ (X.chainComplex R).homologyπ 0 =
      ιHomology₀ R x := by
  rw [ιHomology₀, ← Category.assoc]
  congr 1
  apply (cancel_mono ((X.chainComplex R).iCycles 0)).1
  simp

/-- A vertex class corresponds to the coproduct inclusion indexed by its connected component. -/
@[reassoc (attr := simp)]
lemma ιHomology₀_homology₀Iso_hom (x : X _⦋0⦌) :
    ιHomology₀ R x ≫ (X.homology₀Iso R).hom =
      Sigma.ι (fun _ : π₀ X ↦ R) (π₀.mk x) := by
  simp [ιHomology₀]

/-- Vertex classes generate zeroth homology. -/
@[ext]
lemma homology₀_hom_ext {T : C} {f g : X.homology R 0 ⟶ T}
    (h : ∀ x, ιHomology₀ R x ≫ f = ιHomology₀ R x ≫ g) : f = g := by
  apply (cancel_epi ((X.chainComplex R).homologyπ 0)).1
  apply (cancel_epi ((X.chainComplex R).cycles₀Iso.inv)).1
  apply chainComplex_hom_ext
  intro x
  simpa only [Category.assoc, ιChainComplex_cycles₀Iso_inv_homologyπ_assoc] using h x

/-- The homology map of a simplicial map sends a vertex class to the class of its image. -/
@[reassoc (attr := simp)]
lemma ιHomology₀_homologyMap (f : X ⟶ Y) (x : X _⦋0⦌) :
    ιHomology₀ R x ≫ SSet.homologyMap f R 0 = ιHomology₀ R (f.app _ x) := by
  simp [ιHomology₀]

/-- The augmentation sends each vertex class to the identity of the coefficient object. -/
@[reassoc (attr := simp)]
lemma ιHomology₀_homology₀ε (x : X _⦋0⦌) :
    ιHomology₀ R x ≫ X.homology₀ε R = 𝟙 R := by
  simp [ιHomology₀]

/-- The augmentation on chains induces the augmentation of zeroth homology. -/
@[reassoc (attr := simp)]
lemma homologyπ_homology₀ε (X : SSet.{w}) (R : C) :
    (X.chainComplex R).homologyπ 0 ≫ X.homology₀ε R =
      (X.chainComplex R).iCycles 0 ≫ X.constCochain (𝟙 R) := by
  rw [← cancel_epi (X.chainComplex R).cycles₀Iso.inv]
  ext x
  rw [ιChainComplex_cycles₀Iso_inv_homologyπ_assoc, ιHomology₀_homology₀ε,
    HomologicalComplex.iCyclesIso_inv_hom_id_assoc, ιChainComplex_constCochain]

/-- The augmentation of zeroth homology commutes with maps of simplicial sets. -/
@[reassoc (attr := simp)]
lemma homologyMap_homology₀ε (f : X ⟶ Y) :
    SSet.homologyMap f R 0 ≫ Y.homology₀ε R = X.homology₀ε R := by
  ext
  simp

end SSet

namespace SSet

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Preadditive C]
  [CategoryWithHomology C] {R R' : C} (φ : R ⟶ R')

/-- The class of a vertex in zeroth homology is natural in the coefficients. -/
@[reassoc (attr := simp)]
lemma ιHomology₀_coefficient_naturality (X : SSet.{w}) (x : X _⦋0⦌) :
    ιHomology₀ R x ≫ HomologicalComplex.homologyMap (((chainComplexFunctor C).map φ).app X) 0 =
      φ ≫ ιHomology₀ R' x := by
  simp only [ιHomology₀_def, Category.assoc, HomologicalComplex.homologyπ_naturality,
    HomologicalComplex.liftCycles_comp_cyclesMap_assoc, ιChainComplex_chainComplexFunctor_map_app_f]
  rw [← Category.assoc, HomologicalComplex.comp_liftCycles]

/-- The augmentation of zeroth homology is natural in the coefficients. -/
@[reassoc]
lemma homology₀ε_coefficient_naturality (X : SSet.{w}) :
    HomologicalComplex.homologyMap (((chainComplexFunctor C).map φ).app X) 0 ≫
        X.homology₀ε R' =
      X.homology₀ε R ≫ φ := by
  ext x
  simp

section ConstCochain

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Preadditive C] {R M : C}

/-- Every closed zero-cochain of a preconnected simplicial set is constant. -/
theorem exists_constCochain_eq_of_isPreconnected (S : SSet.{w}) [SSet.IsPreconnected S]
    (φ : (S.chainComplex R).X 0 ⟶ M) (hφ : (S.chainComplex R).d 1 0 ≫ φ = 0) :
    ∃ e : R ⟶ M, S.constCochain e = φ := by
  by_cases h : Nonempty (S _⦋0⦌)
  · let s := CokernelCofork.ofπ φ hφ
    let g := (S.isColimitCokernelCoforkChainComplexDOneZero R).desc s
    have hfac : π₀.fromChainComplexXZero S R ≫ g = φ :=
      (S.isColimitCokernelCoforkChainComplexDOneZero R).fac s WalkingParallelPair.one
    let x₀ : S _⦋0⦌ := Classical.choice h
    refine ⟨S.ιChainComplex x₀ ≫ φ, ?_⟩
    apply SSet.chainComplex_hom_ext
    intro x
    rw [ιChainComplex_constCochain, ← hfac, ← Category.assoc,
      π₀.comp_fromChainComplexXZero, ← Category.assoc,
      π₀.comp_fromChainComplexXZero]
    exact congrArg (fun z ↦ Sigma.ι (fun _ : π₀ S ↦ R) z ≫ g) (Subsingleton.elim _ _)
  · refine ⟨0, ?_⟩
    apply SSet.chainComplex_hom_ext
    intro x
    exact (h ⟨x⟩).elim

end ConstCochain

end SSet
