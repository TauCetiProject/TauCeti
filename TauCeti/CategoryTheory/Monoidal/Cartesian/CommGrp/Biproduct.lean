/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mon
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import TauCeti.CategoryTheory.Monoidal.Cartesian.CommGrp

/-!
# Binary products of commutative group objects

Let `C` be a braided cartesian monoidal category. The product `G × H` of two commutative group
objects of `C`, with the componentwise group law and its two projections, is their product in
`CommGrp C`. Since `CommGrp C` is preadditive, it is also their direct sum.

## Main definitions

* `CategoryTheory.CommGrp.prodFanIsLimit`: `G × H` is the product in `CommGrp C`.
* `CategoryTheory.CommGrp.prodBicone` and `CategoryTheory.CommGrp.prodBiconeIsBilimit`: `G × H` is
  the direct sum in `CommGrp C`.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj

universe v u

namespace CategoryTheory.CommGrp

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  (G H : CommGrp C)

/-- **The product `G × H` is a product in the category of commutative group objects.** -/
noncomputable def prodFanIsLimit :
    IsLimit (BinaryFan.mk (homMk (A := .mk (G.X ⊗ H.X)) (B := G) (fst G.X H.X))
      (homMk (A := .mk (G.X ⊗ H.X)) (B := H) (snd G.X H.X))) :=
  BinaryFan.IsLimit.mk _
    (fun f g ↦ homMk (B := .mk (G.X ⊗ H.X)) (lift f.hom.hom.hom g.hom.hom.hom))
    (fun f g ↦ hom_ext _ _ <| by simp) (fun f g ↦ hom_ext _ _ <| by simp)
    fun f g m hf hg ↦ hom_ext _ _ <| CartesianMonoidalCategory.hom_ext _ _
      (by simp [← hf]) (by simp [← hg])

/-- The product `G × H` as a direct sum of commutative group objects. -/
-- Exposed so that the point of the bicone is definitionally `G × H`.
@[expose] noncomputable def prodBicone : BinaryBicone G H :=
  .ofLimitCone (prodFanIsLimit G H)

@[simp]
theorem prodBicone_pt : (prodBicone G H).pt = .mk (G.X ⊗ H.X) :=
  (rfl)

@[simp]
theorem prodBicone_fst : (prodBicone G H).fst =
    homMk (A := .mk (G.X ⊗ H.X)) (B := G) (fst G.X H.X) :=
  (rfl)

@[simp]
theorem prodBicone_snd : (prodBicone G H).snd =
    homMk (A := .mk (G.X ⊗ H.X)) (B := H) (snd G.X H.X) :=
  (rfl)

/-- The product `G × H` is a direct sum of `G` and `H` in the category of commutative group
objects. -/
noncomputable def prodBiconeIsBilimit : (prodBicone G H).IsBilimit :=
  binaryBiconeIsBilimitOfLimitConeOfIsLimit (prodFanIsLimit G H)

end CategoryTheory.CommGrp
