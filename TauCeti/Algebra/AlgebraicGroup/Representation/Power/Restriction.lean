/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Diagonal
public import TauCeti.Algebra.AlgebraicGroup.Representation.Power.Diagonal
public import TauCeti.Algebra.AlgebraicGroup.Representation.Power.Inflation
import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.Exact
import TauCeti.Algebra.Coalgebra.Comodule.Finite.SumOfUnits

/-!
# Restriction of representations of the powers of an affine group to a subgroup

Let `N → G` be a homomorphism of affine groups over `R`, for example the inclusion of a normal
subgroup, given by the map `n : H ⟶ N` of coordinate Hopf algebras. This file defines the
restriction to `N` of the representations of `G^I` on finite projective modules, for the diagonal
`N → G^I`. It is the restriction to the diagonal copy of `G`, followed by the restriction of the
representations of the first power of `G`.

## Main definitions

* `CommHopfAlgCat.repRestrictProjective`: the restriction from the first power of `G` to `N`.
* `CommHopfAlgCat.repDiagonalRestrictProjective`: the restriction from `G^I` to `N`.
-/

public section

open CategoryTheory MonoidalCategory TauCeti TauCeti.FGComoduleCat
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped TensorProduct

universe u

namespace CommHopfAlgCat

variable {R : Type u} [CommRing R] {H N : CommHopfAlgCat.{u} R} (n : H ⟶ N)

/-- The restriction of the representations of the first power of `G` to a subgroup `N`, given by the
map `n : H ⟶ N` of coordinate Hopf algebras. -/
-- Exposed: the statements on `repRestrictProjective` use that it does not change the modules.
@[expose]
noncomputable def repRestrictProjective :
    PowerRep R H Unit ⥤ (isProjective.{u, u, u} R N).FullSubcategory :=
  CoalgHom.corestrictProjective (diagonalHom n Unit).hom.toCoalgHom

/-- The restriction to a subgroup is a monoidal functor. -/
noncomputable instance : (repRestrictProjective n).Monoidal :=
  inferInstanceAs
    (CoalgHom.corestrictProjective.{u, u, u, u} (diagonalHom n Unit).hom.toCoalgHom).Monoidal

/-- The restriction to a subgroup is additive. -/
instance : (repRestrictProjective n).Additive :=
  inferInstanceAs
    (CoalgHom.corestrictProjective.{u, u, u, u} (diagonalHom n Unit).hom.toCoalgHom).Additive

/-- The restriction to a subgroup is linear. -/
instance : (repRestrictProjective n).Linear R :=
  inferInstanceAs
    ((CoalgHom.corestrictProjective.{u, u, u, u} (diagonalHom n Unit).hom.toCoalgHom).Linear R)

/-- The restriction to a subgroup on objects is the corestriction of the comodule. -/
@[simp]
theorem repRestrictProjective_obj_obj (V : PowerRep R H Unit) :
    ((repRestrictProjective n).obj V).obj =
      (corestrict (diagonalHom n Unit).hom.toCoalgHom).obj V.obj :=
  (rfl)

/-- The restriction to a subgroup does not change the linear map under a morphism. -/
@[simp]
theorem repRestrictProjective_map_toLinearMap {V U : PowerRep R H Unit} (f : V ⟶ U) :
    ((repRestrictProjective n).map f).hom.hom.toLinearMap = f.hom.hom.toLinearMap :=
  (rfl)

/-- The unit map of the restriction to a subgroup is the identity on `R`. -/
-- Not `simp`, like the next three lemmas: `simp` first rewrites the application of `toLinearMap`.
theorem repRestrictProjective_ε_apply (r : R) :
    (ε (repRestrictProjective n)).hom.hom.toLinearMap r = r :=
  BialgHom.corestrictProjective_ε_apply (diagonalHom n Unit).hom r

/-- The inverse unit map of the restriction to a subgroup is the identity on `R`. -/
theorem repRestrictProjective_η_apply (r : R) :
    (η (repRestrictProjective n)).hom.hom.toLinearMap r = r :=
  BialgHom.corestrictProjective_η_apply (diagonalHom n Unit).hom r

variable (V W : PowerRep R H Unit) (x : V.obj ⊗[R] W.obj)

/-- The tensor map of the restriction to a subgroup is the identity on the tensor product. -/
theorem repRestrictProjective_μ_apply :
    (μ (repRestrictProjective n) V W).hom.hom.toLinearMap x = x :=
  BialgHom.corestrictProjective_μ_apply (diagonalHom n Unit).hom V W x

/-- The inverse tensor map of the restriction to a subgroup is the identity. -/
theorem repRestrictProjective_δ_apply :
    (δ (repRestrictProjective n) V W).hom.hom.toLinearMap x = x :=
  BialgHom.corestrictProjective_δ_apply (diagonalHom n Unit).hom V W x

/-- The restriction of the representations of `G^I` to the subgroup `N` of the diagonal. -/
-- Reducible, because instance search must find the monoidal structure of the composite.
noncomputable abbrev repDiagonalRestrictProjective (I : Type*) [Finite I] :
    PowerRep R H I ⥤ (isProjective.{u, u, u} R N).FullSubcategory :=
  PowerRep.diagonal R H I ⋙ repRestrictProjective n

/-! ### Representations on which the subgroup acts trivially -/

variable {n} {K : CommHopfAlgCat.{u} R} {p : K ⟶ H} {I : Type*} [Finite I]
  (hn : ∀ x, n.hom (p.hom x) = algebraMap R N (Coalgebra.counit (R := R) x))
include hn

private theorem map_diagonalHom_eq : iteratedTensorProductMap R (fun _ : I ↦ p) ≫
    iteratedTensorProductReindex R (fun _ : Unit ↦ H) (fun _ : I ↦ ()) ≫ diagonalHom n Unit =
      ofHom ((Bialgebra.unitBialgHom R N).comp (Bialgebra.counitBialgHom R _)) := by
  rw [iteratedTensorProductReindex_diagonalHom]
  refine iteratedTensorProduct_hom_ext R _ fun i ↦ ?_
  rw [← Category.assoc, includeFactor_iteratedTensorProductMap, Category.assoc,
    includeFactor_diagonalHom]
  refine hom_ext (BialgHom.ext fun x ↦ (hn x).trans (congrArg (algebraMap R N) ?_))
  exact (CoalgHomClass.counit_comp_apply (includeFactor R (fun _ : I ↦ K) i).hom x).symm

/-- If the composite `N → G → Q` is trivial, `N` acts trivially on the inflation of a representation
of `Q^I`: each element is the image of `1` under a morphism from the unit. -/
theorem exists_apply_one_eq (M : PowerRep R K I) (m : M.obj) :
    ∃ α : 𝟙_ _ ⟶ (repDiagonalRestrictProjective n I).obj ((repInflateProjective R p I).obj M),
      α.hom.hom.toLinearMap (1 : R) = m := by
  let V := (repDiagonalRestrictProjective n I).obj ((repInflateProjective R p I).obj M)
  have hm : (Comodule.coact (R := R) (C := N) (m : V.obj) : V.obj ⊗[R] N) = m ⊗ₜ[R] 1 := by
    have h1 : (iteratedTensorProductMap R (fun _ : I ↦ p) ≫ iteratedTensorProductReindex R
        (fun _ : Unit ↦ H) (fun _ : I ↦ ()) ≫ diagonalHom n Unit).hom.toCoalgHom.toLinearMap.lTensor
          M.obj (Comodule.coact (R := R) (C := tensorPower R K I) m) = m ⊗ₜ[R] 1 := by
      have h2 := congrArg ((Algebra.linearMap R N).lTensor M.obj)
        (Comodule.lTensor_counit_coact (R := R) (C := tensorPower R K I) m)
      rw [← LinearMap.lTensor_comp_apply, LinearMap.lTensor_tmul, Algebra.linearMap_apply,
        map_one] at h2
      rw [map_diagonalHom_eq hn]
      exact h2
    -- By definition an iterated corestriction has the iterated image of the coaction.
    change (diagonalHom n Unit).hom.toCoalgHom.toLinearMap.lTensor M.obj
      ((iteratedTensorProductReindex R (fun _ : Unit ↦ H)
        (fun _ : I ↦ ())).hom.toCoalgHom.toLinearMap.lTensor M.obj
          ((iteratedTensorProductMap R fun _ : I ↦ p).hom.toCoalgHom.toLinearMap.lTensor M.obj
            (Comodule.coact (R := R) (C := tensorPower R K I) m))) = m ⊗ₜ[R] 1
    rw [← LinearMap.lTensor_comp_apply, ← LinearMap.lTensor_comp_apply]
    exact h1
  refine ⟨ObjectProperty.homMk (FGComoduleCat.ofFixed (Y := V.obj)
    fixedSubcomodule_tensorUnit_eq_top (LinearMap.toSpanSingleton R V.obj m) fun r ↦
      SMulMemClass.smul_mem (s := Comodule.fixedSubcomodule R N V.obj) r
        (Comodule.mem_fixedSubcomodule.mpr hm)), ?_⟩
  exact (LinearMap.congr_fun (FGComoduleCat.ofFixed_hom_toLinearMap _ _ _) _).trans
    (LinearMap.toSpanSingleton_apply_one R V.obj m)

end CommHopfAlgCat
