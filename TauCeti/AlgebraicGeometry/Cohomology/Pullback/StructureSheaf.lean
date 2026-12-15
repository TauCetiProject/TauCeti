/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Pullback.Comp

/-!
# Pullback of structure sheaf cohomology

For a scheme morphism `g : Y ⟶ X`, pullback on cohomology followed by
the canonical identification `g^* 𝒪_X ≅ 𝒪_Y` gives a functorial map
from `Hⁿ(X, 𝒪_X)` to `Hⁿ(Y, 𝒪_Y)`.
-/

public section

open CategoryTheory MonoidalCategory
open TauCeti.AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y Z : Scheme.{u}}

/-- Pullback on structure sheaf cohomology using the canonical coefficient identification. -/
noncomputable def cohomologyPullbackUnit (g : Y ⟶ X) (n : ℕ) :
    Cohomology (𝟙_ X.Modules) n →+ Cohomology (𝟙_ Y.Modules) n :=
  (cohomologyMap (pullbackObjUnitIso g).hom n).comp (g.cohomologyPullback (𝟙_ X.Modules) n)

/-- Pullback on structure sheaf cohomology computes by pulling back the class and
identifying the coefficient sheaf. -/
theorem cohomologyPullbackUnit_apply (g : Y ⟶ X) (n : ℕ) (x : Cohomology (𝟙_ X.Modules) n) :
    g.cohomologyPullbackUnit n x =
      cohomologyMap (pullbackObjUnitIso g).hom n (g.cohomologyPullback (𝟙_ X.Modules) n x) := (rfl)

/-- Normalizing the coefficient sheaf preserves vanishing of a pullback class. -/
theorem cohomologyPullbackUnit_eq_zero_iff (g : Y ⟶ X) (n : ℕ)
    (x : Cohomology (𝟙_ X.Modules) n) :
    g.cohomologyPullbackUnit n x = 0 ↔ g.cohomologyPullback (𝟙_ X.Modules) n x = 0 := by
  rw [cohomologyPullbackUnit_apply]
  exact (cohomologyMap_injective_of_isSplitMono (pullbackObjUnitIso g).hom n).eq_iff' (map_zero _)

private theorem cohomologyPullbackUnit_comp_apply (a : Z ⟶ Y) (b : Y ⟶ X) (n : ℕ)
    (x : Cohomology (𝟙_ X.Modules) n) :
    (a ≫ b).cohomologyPullbackUnit n x =
      a.cohomologyPullbackUnit n (b.cohomologyPullbackUnit n x) := by
  let z := a.cohomologyPullback ((pullback b).obj (𝟙_ X.Modules)) n
    (b.cohomologyPullback (𝟙_ X.Modules) n x)
  let c := (pullbackComp a b).hom.app (𝟙_ X.Modules)
  let d := (pullbackObjUnitIso (a ≫ b)).hom
  let e := (pullbackObjUnitIso b).hom
  let f := (pullbackObjUnitIso a).hom
  rw [cohomologyPullbackUnit_apply (a ≫ b), cohomologyPullback_comp_apply,
    cohomologyPullbackUnit_apply a, cohomologyPullbackUnit_apply b]
  have h := a.cohomologyPullback_cohomologyMap e n (b.cohomologyPullback (𝟙_ X.Modules) n x)
  calc
    _ = cohomologyMap (c ≫ d) n z := (cohomologyMap_comp_apply n c d z).symm
    _ = cohomologyMap ((pullback a).map e ≫ f) n z := by
      apply congrArg (fun m ↦ cohomologyMap m n z)
      simpa only [c, d, e, f, pullbackCongr_refl, Iso.refl_hom, NatTrans.id_app,
        Category.id_comp] using
        pullbackComp_pullbackCongr_unit_comp_pullbackObjUnitIso_self a b (a ≫ b) rfl
    _ = cohomologyMap f n (cohomologyMap ((pullback a).map e) n z) :=
      cohomologyMap_comp_apply n ((pullback a).map e) f z
    _ = _ := congrArg (cohomologyMap f n) h.symm

/-- Pullback on structure sheaf cohomology takes composition to successive pullback. -/
theorem cohomologyPullbackUnit_comp (a : Z ⟶ Y) (b : Y ⟶ X) (n : ℕ) :
    (a ≫ b).cohomologyPullbackUnit n =
      (a.cohomologyPullbackUnit n).comp (b.cohomologyPullbackUnit n) :=
  AddMonoidHom.ext (cohomologyPullbackUnit_comp_apply a b n)

/-- Pullback along the identity acts as the identity on structure sheaf cohomology. -/
@[simp]
theorem cohomologyPullbackUnit_id (n : ℕ) :
    (𝟙 X : X ⟶ X).cohomologyPullbackUnit n = AddMonoidHom.id _ := by
  let g : X ⟶ X := 𝟙 X
  have hinj : Function.Injective (g.cohomologyPullbackUnit n) :=
    (cohomologyMap_injective_of_isSplitMono (pullbackObjUnitIso g).hom n).comp
      (cohomologyPullback_injective_of_comp_eq_id (s := g) (g := g)
        (Category.id_comp g) (𝟙_ X.Modules) n)
  have h := g.cohomologyPullbackUnit_comp g n
  simp only [g, Category.id_comp] at h
  ext x
  apply hinj
  exact (DFunLike.congr_fun h x).symm

end AlgebraicGeometry.Scheme.Hom
