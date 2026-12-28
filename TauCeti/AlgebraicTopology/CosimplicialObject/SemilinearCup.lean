/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Semilinear
public import TauCeti.AlgebraicTopology.CosimplicialObject.Cup

/-!
# Semilinear naturality of the Alexander–Whitney cup product

Cosimplicial maps over a change of rings act semilinearly on the cohomology
of alternating coface complexes. A compatible pairing in each cosimplicial
degree yields compatible cup products, even for nonflat coefficient maps.
-/

public noncomputable section

open CategoryTheory AlgebraicTopology HomologicalComplex
open scoped Simplicial TensorProduct

namespace CategoryTheory.CosimplicialObject

universe u

section Additive

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  (F : D ⥤ C) [F.Additive] {X : CosimplicialObject C} {Y : CosimplicialObject D}

/-- A morphism after applying an additive functor gives a cochain map into
the functor applied to the target complex. -/
@[expose] def mapCochainsAlong (g : X ⟶ Y ⋙ F) :
    (alternatingCofaceMapComplex _).obj X ⟶
      (F.mapHomologicalComplex _).obj ((alternatingCofaceMapComplex _).obj Y) where
  f i := g.app ⦋i⦌
  comm' i j h := by
    obtain rfl : i + 1 = j := h
    change g.app ⦋i⦌ ≫ F.map (((alternatingCofaceMapComplex _).obj Y).d i (i + 1)) =
      ((alternatingCofaceMapComplex _).obj X).d i (i + 1) ≫ g.app ⦋i + 1⦌
    erw [AlternatingCofaceMapComplex.obj_d_eq, AlternatingCofaceMapComplex.obj_d_eq,
      F.map_sum, Preadditive.comp_sum, Preadditive.sum_comp]
    apply Finset.sum_congr rfl
    intro k _
    erw [F.map_zsmul, Preadditive.comp_zsmul, Preadditive.zsmul_comp]
    exact congrArg (((-1 : ℤ) ^ (k : ℕ)) • ·) (g.naturality (SimplexCategory.δ k)).symm

end Additive

open TauCeti.CochainComplex

variable {R : Type u} {S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
  {X Y Z : CosimplicialObject (ModuleCat.{u} R)}
  {X' Y' Z' : CosimplicialObject (ModuleCat.{u} S)}
  (a : X ⟶ X' ⋙ ModuleCat.restrictScalars φ)
  (b : Y ⟶ Y' ⋙ ModuleCat.restrictScalars φ)
  (d : Z ⟶ Z' ⋙ ModuleCat.restrictScalars φ)

local notation "U" => ModuleCat.restrictScalars φ
local notation "K" A:max => Functor.obj (alternatingCofaceMapComplex _) A

/-- Cohomology map with its semilinearity over the coefficient map. -/
@[expose] def semilinearCohomologyMap (n : ℕ) : (K X).homology n →ₛₗ[φ] (K X').homology n :=
  semilinearHomologyMap φ (mapCochainsAlong U a) n

private theorem naturality_apply {i j : SimplexCategory} (f : i ⟶ j) (x : X.obj i) :
    (a.app j).hom ((X.map f).hom x) = (X'.map f).hom ((a.app i).hom x) :=
  ConcreteCategory.congr_hom (a.naturality f) x

variable (P : CupPairing X Y Z) (Q : CupPairing X' Y' Z')
  (h : ∀ (i : SimplexCategory) (x : X.obj i) (y : Y.obj i),
    (d.app i).hom ((P.μ i).hom (x ⊗ₜ[R] y)) =
      (Q.μ i).hom ((a.app i).hom x ⊗ₜ[S] (b.app i).hom y))

include h in
/-- Degreewise compatibility implies compatibility with front and back faces. -/
theorem semilinear_cupBilin (i j n : ℕ) (hn : i + j = n)
    (x : X.obj ⦋i⦌) (y : Y.obj ⦋j⦌) :
    (d.app ⦋n⦌).hom (P.cupBilin i j n hn x y) =
      Q.cupBilin i j n hn ((a.app ⦋i⦌).hom x) ((b.app ⦋j⦌).hom y) := by
  erw [CupPairing.cupBilin_apply, CupPairing.cupBilin_apply, h,
    naturality_apply φ a, naturality_apply φ b]

include h in
/-- The induced maps on cohomology intertwine the cup products. -/
theorem semilinearCohomologyMap_cup (i j n : ℕ) (hn : i + j = n)
    (x : (K X).homology i) (y : (K Y).homology j) :
    semilinearCohomologyMap φ d n
        (moduleCatHomologyMap₂ P.cupBilin P.d_cupBilin i j n hn x y) =
      moduleCatHomologyMap₂ Q.cupBilin Q.d_cupBilin i j n hn
        (semilinearCohomologyMap φ a i x) (semilinearCohomologyMap φ b j y) :=
  semilinearHomologyMap_moduleCatHomologyMap₂ φ P.cupBilin P.d_cupBilin
    Q.cupBilin Q.d_cupBilin (mapCochainsAlong U a) (mapCochainsAlong U b)
    (mapCochainsAlong U d) hn (semilinear_cupBilin φ a b d P Q h i j n hn) x y

end CategoryTheory.CosimplicialObject
