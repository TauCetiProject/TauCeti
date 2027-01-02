/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.Power.Coefficient
public import TauCeti.Algebra.AlgebraicGroup.Representation.Power.Diagonal
public import TauCeti.Algebra.AlgebraicGroup.Representation.Power.Inflation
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
* `TauCeti.PowerRep.exists_coefficient_hom_eq_of_mem_diagonalBiInvariants`: over a Prüfer domain,
  for projective `H` and flat `N`, bi-invariant functions are coefficient functions of maps from and
  to the unit.
* `TauCeti.PowerRep.coefficient_δ_tensorHom_μ`: these coefficient functions multiply under the
  tensor product. `TauCeti.PowerRep.coefficient_η_ε` is the value `1` at the unit.
* `TauCeti.PowerRep.coefficient_diagonalComp`: they are pulled back along `G^J → G^I` when the pair
  of maps is transported along `f : I → J`.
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

/-- The unit map of the restriction to the diagonal subgroup is the identity on `R`. -/
-- `simp↓`, like the next three lemmas: `simp` otherwise first rewrites the application of
-- `toLinearMap`.
@[simp↓]
theorem repDiagonalRestrictProjective_ε_apply (x : R) :
    (ε (repDiagonalRestrictProjective n I)).hom.hom.toLinearMap x = x := by
  have h : (ε (PowerRep.diagonal R H I)).hom.hom.toLinearMap x = x := by
    rw [repPullbackProjective_ε_hom, repPullback_ε_toLinearMap]
    exact LinearMap.id_apply x
  rw [comp_ε, ObjectProperty.FullSubcategory.comp_hom, FGComoduleCat.toLinearMap_comp,
    repRestrictProjective_map_toLinearMap]
  exact (congrArg (ε (PowerRep.diagonal R H I)).hom.hom.toLinearMap
    (repRestrictProjective_ε_apply n x)).trans h

/-- The inverse unit map of the restriction to the diagonal subgroup is the identity on `R`. -/
@[simp↓]
theorem repDiagonalRestrictProjective_η_apply (x : R) :
    (η (repDiagonalRestrictProjective n I)).hom.hom.toLinearMap x = x := by
  have h : (η (PowerRep.diagonal R H I)).hom.hom.toLinearMap x = x := by
    rw [repPullbackProjective_η_hom, repPullback_η_toLinearMap]
    exact LinearMap.id_apply x
  rw [comp_η, ObjectProperty.FullSubcategory.comp_hom, FGComoduleCat.toLinearMap_comp,
    repRestrictProjective_map_toLinearMap]
  exact (congrArg (η (repRestrictProjective n)).hom.hom.toLinearMap h).trans
    (repRestrictProjective_η_apply n x)

/-- The tensor map of the restriction to the diagonal subgroup is the identity. -/
@[simp↓]
theorem repDiagonalRestrictProjective_μ_apply (W : PowerRep R H I) (x : V.obj ⊗[R] W.obj) :
    (μ (repDiagonalRestrictProjective n I) V W).hom.hom.toLinearMap x = x := by
  have h : (μ (PowerRep.diagonal R H I) V W).hom.hom.toLinearMap x = x := by
    rw [repPullbackProjective_μ_hom, repPullback_μ_toLinearMap]
    exact LinearMap.id_apply x
  rw [comp_μ, ObjectProperty.FullSubcategory.comp_hom, FGComoduleCat.toLinearMap_comp,
    repRestrictProjective_map_toLinearMap]
  exact (congrArg (μ (PowerRep.diagonal R H I) V W).hom.hom.toLinearMap
    (repRestrictProjective_μ_apply n ((PowerRep.diagonal R H I).obj V)
      ((PowerRep.diagonal R H I).obj W) x)).trans h

/-- The inverse tensor map of the restriction to the diagonal subgroup is the identity. -/
@[simp↓]
theorem repDiagonalRestrictProjective_δ_apply (W : PowerRep R H I) (x : V.obj ⊗[R] W.obj) :
    (δ (repDiagonalRestrictProjective n I) V W).hom.hom.toLinearMap x = x := by
  have h : (δ (PowerRep.diagonal R H I) V W).hom.hom.toLinearMap x = x := by
    rw [repPullbackProjective_δ_hom, repPullback_δ_toLinearMap]
    exact LinearMap.id_apply x
  rw [comp_δ, ObjectProperty.FullSubcategory.comp_hom, FGComoduleCat.toLinearMap_comp,
    repRestrictProjective_map_toLinearMap]
  exact (congrArg (δ (repRestrictProjective n) ((PowerRep.diagonal R H I).obj V)
    ((PowerRep.diagonal R H I).obj W)).hom.hom.toLinearMap h).trans
    (repRestrictProjective_δ_apply n ((PowerRep.diagonal R H I).obj V)
      ((PowerRep.diagonal R H I).obj W) x)

/-- Evaluation at one identifies maps from the unit with invariant vectors. -/
noncomputable def diagonalVectorEquiv :
    (𝟙_ _ ⟶ (repDiagonalRestrictProjective n I).obj V) ≃ₗ[R]
      (V.diagonalInvariants n) where
  toFun α := ⟨α.hom.hom.toLinearMap (1 : R), by
    apply (PowerRep.mem_diagonalInvariants n).mpr
    refine (repDiagonalRestrictProjective_obj_coact_apply n V _).symm.trans ?_
    have h1 : (1 : R) ∈ Comodule.fixedSubcomodule R N (𝟙_ (FGComoduleCat.{u, u, u} R N)) := by
      rw [fixedSubcomodule_tensorUnit_eq_top]
      exact Subcomodule.mem_top (R := R) (C := N) (M := 𝟙_ (FGComoduleCat.{u, u, u} R N)) _
    exact Comodule.mem_fixedSubcomodule.mp (α.hom.hom.mem_fixedSubcomodule h1)⟩
  invFun m := ofInvariant (V := (repDiagonalRestrictProjective n I).obj V) m.val
    ((repDiagonalRestrictProjective_obj_coact_apply n V m.val).trans
      ((PowerRep.mem_diagonalInvariants n).mp m.property))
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
    (m : V.diagonalInvariants n) :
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
    φ ∈ V.diagonalInvariantFunctionals n ↔
      TensorProduct.map φ (LinearMap.id (R := R) (M := N)) ∘ₗ
          (Comodule.coact (R := R) (C := N)
            (M := ((repDiagonalRestrictProjective n I).obj V).obj) :
              V.obj →ₗ[R] V.obj ⊗[R] N) =
        (Comodule.coact (R := R) (C := N) (M := ↑(𝟙_ (FGComoduleCat.{u, u, u} R N))) :
          R →ₗ[R] R ⊗[R] N) ∘ₗ φ := by
  rw [V.diagonalInvariantFunctionals_eq_semiInvariantFunctionals n,
    LinearMap.mem_semiInvariantFunctionals]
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
      (V.diagonalInvariantFunctionals n) where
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
    (φ : V.diagonalInvariantFunctionals n) :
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

namespace TauCeti.PowerRep

open _root_.CommHopfAlgCat

variable {R : Type u} [CommRing R] {H N : CommHopfAlgCat.{u} R} (n : H ⟶ N) {I : Type*} [Finite I]

/-- Over a Prüfer domain, for projective `H` and flat `N`, each bi-invariant function is the
coefficient function of maps from and to the unit after diagonal restriction. -/
theorem exists_coefficient_hom_eq_of_mem_diagonalBiInvariants [IsDomain R]
    [IsPruferDomain R] [Module.Projective R H] [Module.Flat R N] {c : tensorPower R H I}
    (hc : c ∈ diagonalBiInvariants n I) :
    ∃ (V : PowerRep R H I) (α : 𝟙_ _ ⟶ (repDiagonalRestrictProjective n I).obj V)
      (β : (repDiagonalRestrictProjective n I).obj V ⟶ 𝟙_ _),
      V.coefficient β.hom.hom.toLinearMap (α.hom.hom.toLinearMap (1 : R)) = c := by
  obtain ⟨V, φ, hφ, m, hm, h⟩ := (mem_diagonalBiInvariants_iff_exists_coefficient_eq n).mp hc
  refine ⟨V, (diagonalVectorEquiv n V).symm ⟨m, hm⟩, (diagonalFunctionalEquiv n V).symm ⟨φ, hφ⟩, ?_⟩
  rw [diagonalVectorEquiv_symm_apply_one, diagonalFunctionalEquiv_symm_apply, h]

/-- The coefficient function of the tensor product of two pairs of maps from and to the unit is the
product of their coefficient functions. -/
-- `simp↓`, because `simp` otherwise first rewrites the composites inside `toLinearMap`.
@[simp↓]
theorem coefficient_δ_tensorHom_μ (V W : PowerRep R H I)
    (a : 𝟙_ _ ⟶ (repDiagonalRestrictProjective n I).obj V)
    (b : (repDiagonalRestrictProjective n I).obj V ⟶ 𝟙_ _)
    (c : 𝟙_ _ ⟶ (repDiagonalRestrictProjective n I).obj W)
    (d : (repDiagonalRestrictProjective n I).obj W ⟶ 𝟙_ _) :
    (V ⊗ W).coefficient
      (δ (repDiagonalRestrictProjective n I) V W ≫ (b ⊗ₘ d) ≫ (λ_ _).hom).hom.hom.toLinearMap
      (((λ_ _).inv ≫ (a ⊗ₘ c) ≫
        μ (repDiagonalRestrictProjective n I) V W).hom.hom.toLinearMap (1 : R)) =
      V.coefficient b.hom.hom.toLinearMap (a.hom.hom.toLinearMap (1 : R)) *
        W.coefficient d.hom.hom.toLinearMap (c.hom.hom.toLinearMap (1 : R)) := by
  refine Eq.trans ?_ (coefficient_tensor V W b.hom.hom.toLinearMap
    d.hom.hom.toLinearMap (a.hom.hom.toLinearMap (1 : R)) (c.hom.hom.toLinearMap (1 : R)))
  refine congrArg₂ (fun φ m ↦ (V ⊗ W).coefficient φ m) ?_ ?_
  · refine TensorProduct.ext' fun x y ↦ ?_
    simp only [ObjectProperty.FullSubcategory.comp_hom]
    refine (congrArg _ (congrArg _ (repDiagonalRestrictProjective_δ_apply n V W _))).trans ?_
    refine (congrArg _ ((LinearMap.congr_fun (FGComoduleCat.tensorHom_toLinearMap b.hom d.hom)
      (x ⊗ₜ[R] y)).trans (TensorProduct.map_tmul _ _ x y))).trans ?_
    refine (LinearMap.congr_fun (FGComoduleCat.leftUnitor_hom_toLinearMap
      (M := 𝟙_ (FGComoduleCat.{u, u, u} R N))) _).trans ?_
    exact ((TensorProduct.lid_tmul _ _).trans (smul_eq_mul _ _)).trans
      (TensorProduct.dualDistrib_apply _ _ x y).symm
  · simp only [ObjectProperty.FullSubcategory.comp_hom]
    refine (repDiagonalRestrictProjective_μ_apply n V W _).trans ?_
    refine (congrArg _ ((LinearMap.congr_fun (FGComoduleCat.leftUnitor_inv_toLinearMap
      (M := 𝟙_ (FGComoduleCat.{u, u, u} R N))) (1 : R)).trans
      (TensorProduct.lid_symm_apply (1 : R)))).trans ?_
    exact (LinearMap.congr_fun (FGComoduleCat.tensorHom_toLinearMap a.hom c.hom)
      ((1 : R) ⊗ₜ[R] (1 : R))).trans (TensorProduct.map_tmul _ _ _ _)

/-- The coefficient function of the unit representation with the unit map and the inverse unit map
of the restriction is the constant function `1`. -/
@[simp↓]
theorem coefficient_η_ε :
    (𝟙_ (PowerRep R H I)).coefficient
      (η (repDiagonalRestrictProjective n I)).hom.hom.toLinearMap
      ((ε (repDiagonalRestrictProjective n I)).hom.hom.toLinearMap (1 : R)) = 1 := by
  refine (coefficient_tensorUnit _ _).trans ?_
  exact (congrArg (· • (1 : tensorPower R H I))
    ((repDiagonalRestrictProjective_η_apply (I := I) n _).trans
      (repDiagonalRestrictProjective_ε_apply n 1))).trans (one_smul R _)

/-- **Reindexing of a pair of maps.** Let `f : I → J`, and let `a` and `b` be maps from and to the
unit for the representation `V` of `G^I`. Transport them to the pullback of `V` along `f` with the
comparison `diagonalComp`. The coefficient function of the two transported maps is the pullback of
the coefficient function of `a` and `b` along `G^J → G^I`. -/
@[simp↓]
theorem coefficient_diagonalComp {J : Type*} [Finite J] (f : I → J) (V : PowerRep R H I)
    (a : 𝟙_ _ ⟶ (repDiagonalRestrictProjective n I).obj V)
    (b : (repDiagonalRestrictProjective n I).obj V ⟶ 𝟙_ _) :
    PowerRep.coefficient (H := H) (I := J) ((repPullbackProjective R H f).obj V)
      ((repRestrictProjective n).map ((diagonalComp R H f).hom.app V) ≫ b).hom.hom.toLinearMap
      ((a ≫ (repRestrictProjective n).map
        ((diagonalComp R H f).inv.app V)).hom.hom.toLinearMap (1 : R)) =
      (iteratedTensorProductReindex R (fun _ : J ↦ H) f).hom
        (V.coefficient b.hom.hom.toLinearMap (a.hom.hom.toLinearMap (1 : R))) := by
  refine Eq.trans ?_ (coefficient_repPullbackProjective f V b.hom.hom.toLinearMap
    (a.hom.hom.toLinearMap (1 : R)))
  refine congrArg₂ (fun φ m ↦ PowerRep.coefficient (H := H) (I := J)
    ((repPullbackProjective R H f).obj V) φ m) (LinearMap.ext fun x ↦ ?_) ?_
  -- The restrictions keep the modules, so the two comparison maps are identities.
  · let g := (repRestrictProjective n).map ((diagonalComp R H f).hom.app V)
    have hg : g.hom.hom.toLinearMap x = x :=
      (LinearMap.congr_fun (repRestrictProjective_map_toLinearMap n
        ((diagonalComp R H f).hom.app V)) x).trans
          (LinearMap.congr_fun (diagonalComp_hom_app_toLinearMap R H f V) x)
    exact (LinearMap.congr_fun (FGComoduleCat.toLinearMap_comp g.hom b.hom) x).trans
      (congrArg b.hom.hom.toLinearMap hg)
  · let g := (repRestrictProjective n).map ((diagonalComp R H f).inv.app V)
    exact (LinearMap.congr_fun (FGComoduleCat.toLinearMap_comp a.hom g.hom) (1 : R)).trans
      ((LinearMap.congr_fun (repRestrictProjective_map_toLinearMap n
        ((diagonalComp R H f).inv.app V)) _).trans
          (LinearMap.congr_fun (diagonalComp_inv_app_toLinearMap R H f V) _))

end TauCeti.PowerRep
