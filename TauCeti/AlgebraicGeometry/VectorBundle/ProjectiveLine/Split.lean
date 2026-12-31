/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank

/-!
# Split rank-two bundles on the projective line

The sum of two twisting sheaves is a rank-two vector bundle over any commutative base ring.
-/

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.projectiveLine

universe u

variable (R : Type u) [CommRing R]

local notation "𝒪(" n ")" =>
  Proj.twistingSheaf (SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) n
local notation "ℒ" => fun n : ℤ ↦
  (ObjectProperty.FullSubcategory.mk (𝒪(n)) inferInstance :
    InvertibleSheaf (projectiveLine R))

/-- The rank-two vector bundle formed by the sum of twists `a` and `b`. -/
def split (a b : ℤ) : FiniteLocallyFreeSheaf.FixedRank (projectiveLine R) 2 :=
  ((InvertibleSheaf.toFixedRankOne _).obj (ℒ a)).biprod
    ((InvertibleSheaf.toFixedRankOne _).obj (ℒ b))

/-- The split bundle is the biproduct of the two rank-one twists. -/
theorem split_def (a b : ℤ) :
    split R a b = ((InvertibleSheaf.toFixedRankOne _).obj (ℒ a)).biprod
      ((InvertibleSheaf.toFixedRankOne _).obj (ℒ b)) := by
  unfold split
  rfl

/-- The underlying sheaf of the split bundle is the biproduct of the two twisting sheaves. -/
def splitObjIso (a b : ℤ) : (split R a b).obj.obj ≅ 𝒪(a) ⊞ 𝒪(b) :=
  FiniteLocallyFreeSheaf.FixedRank.biprodObjIso _ _ ≪≫
    biprod.mapIso (eqToIso (by simp)) (eqToIso (by simp))

local notation "𝓔(" n ")" => ObjectProperty.FullSubcategory.obj
  (Functor.obj (InvertibleSheaf.toFixedRankOne _) (ℒ n))

/-- The first coordinate of the split comparison is the transported first projection. -/
@[reassoc (attr := simp)]
theorem splitObjIso_hom_fst (a b : ℤ) :
    (splitObjIso R a b).hom ≫ biprod.fst =
      eqToHom (by simp [split_def, FiniteLocallyFreeSheaf.FixedRank.biprod_obj]) ≫
        (biprod.fst : 𝓔(a) ⊞ 𝓔(b) ⟶ 𝓔(a)).hom ≫ eqToHom (by simp) := by
  simp [splitObjIso, split]

/-- The second coordinate of the split comparison is the transported second projection. -/
@[reassoc (attr := simp)]
theorem splitObjIso_hom_snd (a b : ℤ) :
    (splitObjIso R a b).hom ≫ biprod.snd =
      eqToHom (by simp [split_def, FiniteLocallyFreeSheaf.FixedRank.biprod_obj]) ≫
        (biprod.snd : 𝓔(a) ⊞ 𝓔(b) ⟶ 𝓔(b)).hom ≫ eqToHom (by simp) := by
  simp [splitObjIso, split]

end TauCeti.AlgebraicGeometry.projectiveLine
