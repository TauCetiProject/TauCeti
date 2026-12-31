/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Diagonal
public import TauCeti.Algebra.AlgebraicGroup.Representation.Power.Diagonal
public import TauCeti.Algebra.AlgebraicGroup.Representation.Power.Inflation
public import TauCeti.Algebra.Coalgebra.Comodule.SemiInvariant.Functional
import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.Exact
import TauCeti.Algebra.Coalgebra.Comodule.Finite.Projective.Trivial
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
* `CommHopfAlgCat.diagonalVectorEquiv` and `CommHopfAlgCat.diagonalFunctionalEquiv` identify maps
  from and to the unit after diagonal restriction with invariant vectors and functionals.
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
  exact ⟨ofInvariant (V := V) m hm, ofInvariant_apply_one (V := V) m hm⟩

end CommHopfAlgCat

namespace CommHopfAlgCat

variable {R : Type u} [CommRing R] {H N : CommHopfAlgCat.{u} R}
  {I : Type*} [Finite I] (n : H ⟶ N) (V : PowerRep R H I)

/-- Coaction after the two successive restrictions to the diagonal subgroup. -/
-- The formula expands the coaction through a tensor product, so it is an explicit rewrite.
theorem repDiagonalRestrictProjective_obj_coact_apply (m : V.obj) :
    Comodule.coact (C := N) (R := R) (M := ((repDiagonalRestrictProjective n I).obj V).obj) m =
      (diagonalHom n I).hom.toAlgHom.toLinearMap.lTensor V.obj
        (Comodule.coact (R := R) (C := tensorPower R H I) m) := by
  rw [← iteratedTensorProductReindex_diagonalHom n (fun _ : I ↦ ())]
  -- Restriction along the diagonal is the successive corestriction along the two maps.
  exact (LinearMap.lTensor_comp_apply V.obj (diagonalHom n Unit).hom.toCoalgHom.toLinearMap
    (iteratedTensorProductReindex R (fun _ : Unit ↦ H)
      (fun _ : I ↦ ())).hom.toCoalgHom.toLinearMap
    (Comodule.coact (R := R) (C := tensorPower R H I) m)).symm

/-- Restriction to the diagonal subgroup does not change the underlying linear map. -/
theorem repDiagonalRestrictProjective_map_toLinearMap {W : PowerRep R H I} (g : V ⟶ W) :
    ((repDiagonalRestrictProjective n I).map g).hom.hom.toLinearMap = g.hom.hom.toLinearMap := by
  simp only [repDiagonalRestrictProjective, Functor.comp_map,
    repRestrictProjective_map_toLinearMap, PowerRep.diagonal, repPullbackProjective_map_hom,
    repPullback_map_toLinearMap]
  -- Corestriction keeps the carrier, so both sides are the same linear map by definition.
  rfl

/-- Evaluation at one identifies maps from the unit with invariant vectors. -/
noncomputable def diagonalVectorEquiv :
    (𝟙_ _ ⟶ (repDiagonalRestrictProjective n I).obj V) ≃ₗ[R]
      ((diagonalHom n I).hom.toAlgHom.toLinearMap.semiInvariants 1 V.obj) where
  toFun α := ⟨α.hom.hom.toLinearMap (1 : R), by
    apply LinearMap.mem_semiInvariants.mpr
    refine (repDiagonalRestrictProjective_obj_coact_apply n V _).symm.trans ?_
    have h1 : (1 : R) ∈ Comodule.fixedSubcomodule R N (𝟙_ (FGComoduleCat.{u, u, u} R N)) := by
      rw [fixedSubcomodule_tensorUnit_eq_top]
      exact Subcomodule.mem_top (R := R) (C := N) (M := 𝟙_ (FGComoduleCat.{u, u, u} R N)) _
    exact Comodule.mem_fixedSubcomodule.mp (α.hom.hom.mem_fixedSubcomodule h1)⟩
  invFun m := ofInvariant (V := (repDiagonalRestrictProjective n I).obj V) m.val
    ((repDiagonalRestrictProjective_obj_coact_apply n V m.val).trans
      (LinearMap.mem_semiInvariants.mp m.property))
  left_inv _ := isProjective_hom_ext (LinearMap.ext_ring (ofInvariant_apply_one _ _))
  right_inv _ := Subtype.ext (ofInvariant_apply_one _ _)
  map_add' _ _ := Subtype.ext (by rfl)
  map_smul' _ _ := Subtype.ext (by rfl)

/-- The invariant vector is the image of one. -/
@[simp↓]
theorem diagonalVectorEquiv_apply (α : 𝟙_ _ ⟶ (repDiagonalRestrictProjective n I).obj V) :
    (diagonalVectorEquiv n V α).val = α.hom.hom.toLinearMap (1 : R) :=
  (rfl)

/-- The map from the unit sends one to the given invariant vector. -/
@[simp↓]
theorem diagonalVectorEquiv_symm_apply_one
    (m : ((diagonalHom n I).hom.toAlgHom.toLinearMap.semiInvariants 1 V.obj)) :
    ((diagonalVectorEquiv n V).symm m).hom.hom.toLinearMap (1 : R) = m.val :=
  (diagonalVectorEquiv_apply n V _).symm.trans (congrArg Subtype.val
    ((diagonalVectorEquiv n V).apply_symm_apply m))

/-- The invariant vector of a composite with a morphism of representations is its image. -/
theorem diagonalVectorEquiv_comp_map {W : PowerRep R H I} (g : V ⟶ W)
    (α : 𝟙_ _ ⟶ (repDiagonalRestrictProjective n I).obj V) :
    (diagonalVectorEquiv n W (α ≫ (repDiagonalRestrictProjective n I).map g)).val =
      g.hom.hom.toLinearMap (diagonalVectorEquiv n V α).val := by
  rw [diagonalVectorEquiv_apply, diagonalVectorEquiv_apply, ObjectProperty.FullSubcategory.comp_hom,
    FGComoduleCat.toLinearMap_comp, repDiagonalRestrictProjective_map_toLinearMap]
  -- Corestriction keeps the carrier, so both sides are the same linear map by definition.
  rfl

-- Transporting the restricted comodule instance uses the noncomputable restriction functor.
noncomputable section

/-- The diagonal invariance condition on a functional is the morphism condition to the unit. -/
private theorem diagonalFunctional_iff (φ : Module.Dual R V.obj) :
    φ ∈ (diagonalHom n I).hom.toAlgHom.toLinearMap.semiInvariantFunctionals 1 V.obj ↔
      TensorProduct.map φ (LinearMap.id (R := R) (M := N)) ∘ₗ
          (Comodule.coact (R := R) (C := N)
            (M := ((repDiagonalRestrictProjective n I).obj V).obj) :
              V.obj →ₗ[R] V.obj ⊗[R] N) =
        (Comodule.coact (R := R) (C := N) (M := ↑(𝟙_ (FGComoduleCat.{u, u, u} R N))) :
          R →ₗ[R] R ⊗[R] N) ∘ₗ φ := by
  rw [LinearMap.mem_semiInvariantFunctionals]
  refine Iff.trans ?_ LinearMap.ext_iff.symm
  refine forall_congr' fun m ↦ ?_
  let σ : Comodule R N V.obj :=
    inferInstanceAs (Comodule R N ((repDiagonalRestrictProjective n I).obj V).obj)
  have hco := (diagonalHom n I).hom.toCoalgHom.matrixCoefficient_eq_of_coact_eq (σ := σ)
    (LinearMap.ext (repDiagonalRestrictProjective_obj_coact_apply n V)) φ m
  have hunit := FGComoduleCat.tensorUnit_coact_apply (R := R) (C := N) (φ m)
  have hr := (congrArg (TensorProduct.lid R N) hunit).trans
    (TensorProduct.lid_tmul (1 : N) (φ m))
  have hres := hco.symm
  rw [Comodule.matrixCoefficient_def (C := N)] at hres
  -- `σ` is the restricted coaction by definition, and the two coercions of
  -- `diagonalHom n I` to a linear map agree by definition.
  exact (congrArg₂ Eq hres hr.symm).to_iff.trans
    (TensorProduct.lid R N).injective.eq_iff

end

/-- Maps to the unit correspond to invariant functionals. -/
noncomputable def diagonalFunctionalEquiv :
    ((repDiagonalRestrictProjective n I).obj V ⟶ 𝟙_ _) ≃ₗ[R]
      ((diagonalHom n I).hom.toAlgHom.toLinearMap.semiInvariantFunctionals 1 V.obj) where
  toFun β := ⟨β.hom.hom.toLinearMap, (diagonalFunctional_iff n V _).mpr β.hom.hom.map_coact⟩
  invFun φ := by
    let W := (repDiagonalRestrictProjective n I).obj V
    let U : FGComoduleCat.{u, u, u} R N := 𝟙_ _
    let f : Comodule.Hom R N W.obj U :=
      ⟨φ.val, (diagonalFunctional_iff n V _).mp φ.property⟩
    let g := FGComoduleCat.ofHom (R := R) (C := N) (M := W.obj) (N := U) f
    exact ObjectProperty.homMk g
  left_inv _ := isProjective_hom_ext (by rfl)
  right_inv _ := Subtype.ext (by rfl)
  map_add' _ _ := Subtype.ext (by rfl)
  map_smul' _ _ := Subtype.ext (by rfl)

/-- The invariant functional is the underlying linear map. -/
@[simp↓]
theorem diagonalFunctionalEquiv_apply (β : (repDiagonalRestrictProjective n I).obj V ⟶ 𝟙_ _) :
    (diagonalFunctionalEquiv n V β).val = β.hom.hom.toLinearMap :=
  (rfl)

/-- The map to the unit has the given invariant functional as its linear map. -/
@[simp↓]
theorem diagonalFunctionalEquiv_symm_apply
    (φ : ((diagonalHom n I).hom.toAlgHom.toLinearMap.semiInvariantFunctionals 1 V.obj)) :
    ((diagonalFunctionalEquiv n V).symm φ).hom.hom.toLinearMap = φ.val :=
  (diagonalFunctionalEquiv_apply n V _).symm.trans (congrArg Subtype.val
    ((diagonalFunctionalEquiv n V).apply_symm_apply φ))

/-- The invariant functional of a composite with a morphism of representations is its pullback. -/
theorem diagonalFunctionalEquiv_map_comp {W : PowerRep R H I} (g : V ⟶ W)
    (β : (repDiagonalRestrictProjective n I).obj W ⟶ 𝟙_ _) :
    (diagonalFunctionalEquiv n V ((repDiagonalRestrictProjective n I).map g ≫ β)).val =
      (diagonalFunctionalEquiv n W β).val ∘ₗ g.hom.hom.toLinearMap := by
  rw [diagonalFunctionalEquiv_apply, diagonalFunctionalEquiv_apply,
    ObjectProperty.FullSubcategory.comp_hom, FGComoduleCat.toLinearMap_comp,
    repDiagonalRestrictProjective_map_toLinearMap]
  -- Corestriction keeps the carrier, so both sides are the same linear map by definition.
  rfl

end CommHopfAlgCat
