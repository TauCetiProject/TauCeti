/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.Power.Coefficient
public import TauCeti.Algebra.AlgebraicGroup.Representation.Power.Excursion
public import TauCeti.Algebra.Coalgebra.Comodule.SemiInvariant.Pairing
import TauCeti.Algebra.Coalgebra.Comodule.Finite.SumOfUnits
import TauCeti.Algebra.Coalgebra.Comodule.Finite.Projective.Trivial
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Excursion operators depend only on coefficient functions

Consider a coherent action of the representations of the powers of a split extension of a
finite constant group by `N` on an `R`-linear monoidal category. Assume the action is linear
over the representations of the powers of the quotient and the section is compatible with
the quotient map. Fix a finite family of legs and a tuple.

* For any finite index type, `diagonalVectorEquiv` and `diagonalFunctionalEquiv` identify maps
  from and to the unit after diagonal restriction with invariant vectors and functionals.
* `excursionPairing` pairs invariant vectors and functionals naturally on finite projective
  representations. Its values are excursion operators (`excursionPairing_apply`).
* `excursion_eq_of_coefficient_eq` identifies the operators of any two presentations of the
  same coefficient over a Dedekind domain when the coordinate ring of the power is flat.
  `excursion_eq_of_counit_comp` treats a presentation mapping to the regular comodule
  with the coefficient itself as vector and evaluation at the identity as functional.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  proof of Theorem VIII.4.1, pp. 291–292, https://arxiv.org/abs/2102.13459.
* `LinearMap.SemiInvariantPairing.pairing_eq_of_matrixCoefficient_eq`.
-/

public section

open CategoryTheory MonoidalCategory CommHopfAlgCat WithConv TauCeti
open TauCeti.FGComoduleCat TauCeti.ConstantGroup
open scoped TensorProduct

universe u v w x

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

-- Transporting the restricted comodule instance uses the noncomputable restriction functor.
noncomputable section

/-- The diagonal invariance condition on a functional is the morphism condition to the unit. -/
private theorem diagonalFunctional_iff (φ : Module.Dual R V.obj) :
    φ ∈ (diagonalHom n I).hom.toAlgHom.toLinearMap.semiInvariantFunctionals 1 V.obj ↔
      TensorProduct.map φ (LinearMap.id (R := R) (M := N)) ∘ₗ
          (Comodule.coact (R := R) (C := N)
            (M := ((repDiagonalRestrictProjective n I).obj V).obj) :
              V.obj →ₗ[R] V.obj ⊗[R] N) =
        (TensorProduct.mk R R N).flip (1 : N) ∘ₗ φ := by
  rw [LinearMap.mem_semiInvariantFunctionals]
  refine Iff.trans ?_ LinearMap.ext_iff.symm
  refine forall_congr' fun m ↦ ?_
  have hco := (diagonalHom n I).hom.toCoalgHom.matrixCoefficient_eq_of_coact_eq
    (σ := inferInstanceAs (Comodule R N ((repDiagonalRestrictProjective n I).obj V).obj))
    (LinearMap.ext (repDiagonalRestrictProjective_obj_coact_apply n V)) φ m
  exact (congrArg₂ Eq hco.symm (TensorProduct.lid_tmul (1 : N) (φ m)).symm).to_iff.trans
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

end CommHopfAlgCat

namespace TauCeti.PowerRepAction.RepLinear

variable {R : Type u} [CommRing R] {H N : CommHopfAlgCat.{u} R}
  {I : Type} [Finite I] {n : H ⟶ N} {V : PowerRep R H I}
  {Γ : Type v} [Monoid Γ] {E : Type w} [Category.{x} E] [MonoidalCategory E]
  [Preadditive E] [Linear R E] {T : PowerRepAction R H Γ E} {Q : Type u} [Group Q] [Finite Q]
  {p : .of R (coordinateRing R Q) ⟶ H} {s : Q →* WithConv (H →ₐ[R] R)}
  {q : Γ →* WithConv (coordinateRing R Q →ₐ[R] R)} (L : T.RepLinear p q)
  {ρ : Representation R Q N} (h : IsSplitExtension n.hom s ρ)
  (hp : ∀ y x, n.hom.restrictMulRight (s y) (p.hom x) = algebraMap R N (eval R Q y x))

/-- The natural pairing of diagonal invariant vectors and functionals at a fixed tuple. -/
noncomputable def excursionPairing (γ : I → Γ) :
    (diagonalHom n I).hom.toAlgHom.toLinearMap.SemiInvariantPairing 1 1 (End (𝟙_ E))
      (isProjective.{u, u, u} R (tensorPower R H I)) where
  pairing V hV := (L.excursion h hp ⟨V, hV⟩ γ).compl₁₂
    (diagonalVectorEquiv n ⟨V, hV⟩).symm.toLinearMap
    (diagonalFunctionalEquiv n ⟨V, hV⟩).symm.toLinearMap
  naturality {V W} hV hW i m φ := by
    let g : (⟨V, hV⟩ : PowerRep R H I) ⟶ ⟨W, hW⟩ := ObjectProperty.homMk (FGComoduleCat.ofHom i)
    have hg : ((repDiagonalRestrictProjective n I).map g).hom.hom.toLinearMap =
        i.toLinearMap := by
      simp only [repDiagonalRestrictProjective, Functor.comp_map,
        repRestrictProjective_map_toLinearMap, PowerRep.diagonal, repPullbackProjective_map_hom,
        repPullback_map_toLinearMap]
      exact LinearMap.ext (FGComoduleCat.ofHom_apply i)
    simp only [LinearMap.compl₁₂_apply, LinearEquiv.coe_toLinearMap]
    refine Eq.trans ?_ ((L.excursion_comp_map h hp g γ ((diagonalVectorEquiv n ⟨V, hV⟩).symm m)
      ((diagonalFunctionalEquiv n ⟨W, hW⟩).symm φ)).trans ?_)
    · refine congrArg (fun a ↦ L.excursion h hp ⟨W, hW⟩ γ a _) ?_
      apply (diagonalVectorEquiv n ⟨W, hW⟩).injective
      rw [LinearEquiv.apply_symm_apply]
      apply Subtype.ext
      rw [diagonalVectorEquiv_apply, ObjectProperty.FullSubcategory.comp_hom,
        FGComoduleCat.toLinearMap_comp, hg]
      exact congrArg i (diagonalVectorEquiv_symm_apply_one n ⟨V, hV⟩ m).symm
    · apply congrArg
      apply isProjective_hom_ext
      rw [ObjectProperty.FullSubcategory.comp_hom, FGComoduleCat.toLinearMap_comp, hg]
      exact (congrArg (fun ψ : Module.Dual R W ↦ ψ ∘ₗ i.toLinearMap)
        (diagonalFunctionalEquiv_symm_apply n ⟨W, hW⟩ φ)).trans
        (diagonalFunctionalEquiv_symm_apply n ⟨V, hV⟩
          ⟨φ.val ∘ₗ i.toLinearMap, i.comp_mem_semiInvariantFunctionals φ.property⟩).symm

/-- At the vector and functional of a datum the pairing gives its excursion operator. -/
@[simp↓]
theorem excursionPairing_apply (γ : I → Γ)
    (α : 𝟙_ _ ⟶ (repDiagonalRestrictProjective n I).obj V)
    (β : (repDiagonalRestrictProjective n I).obj V ⟶ 𝟙_ _) :
    (L.excursionPairing h hp γ).pairing V.obj V.property
      (diagonalVectorEquiv n V α) (diagonalFunctionalEquiv n V β) = L.excursion h hp V γ α β := by
  simp only [excursionPairing, LinearMap.compl₁₂_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply]

/-- Over a Dedekind domain with flat coordinate ring of the power, equal coefficient functions
give equal excursion operators at each fixed tuple. -/
theorem excursion_eq_of_coefficient_eq [IsDedekindDomain R] [Module.Flat R (tensorPower R H I)]
    {W : PowerRep R H I} (γ : I → Γ)
    (α : 𝟙_ _ ⟶ (repDiagonalRestrictProjective n I).obj V)
    (β : (repDiagonalRestrictProjective n I).obj V ⟶ 𝟙_ _)
    (α' : 𝟙_ _ ⟶ (repDiagonalRestrictProjective n I).obj W)
    (β' : (repDiagonalRestrictProjective n I).obj W ⟶ 𝟙_ _)
    (hc : V.coefficient β.hom.hom.toLinearMap (α.hom.hom.toLinearMap (1 : R)) =
      W.coefficient β'.hom.hom.toLinearMap (α'.hom.hom.toLinearMap (1 : R))) :
    L.excursion h hp V γ α β = L.excursion h hp W γ α' β' := by
  refine (L.excursionPairing_apply h hp γ α β).symm.trans (Eq.trans ?_
    (L.excursionPairing_apply h hp γ α' β'))
  have he := (PowerRep.coefficient_def V _ _).symm.trans
    (hc.trans (PowerRep.coefficient_def W _ _))
  refine (L.excursionPairing h hp γ).pairing_eq_of_matrixCoefficient_eq ?_
    V.property W.property _ _ _ _ he
  intro U i hi
  have : Module.IsTorsionFree R U := Function.Injective.moduleIsTorsionFree i hi (map_smul i)
  have : Module.FinitePresentation R U := Module.finitePresentation_of_finite R U
  exact (isProjective_iff U).mpr Module.Flat.projective_of_finitePresentation

/-- Over a Dedekind domain with flat coordinate ring of the power, a presentation mapping to the
regular comodule with vector the given coefficient and functional the counit gives the same
operator. This applies in particular to the inclusion of a finite projective subcomodule. -/
theorem excursion_eq_of_counit_comp [IsDedekindDomain R] [Module.Flat R (tensorPower R H I)]
    {W : PowerRep R H I} (γ : I → Γ)
    (α : 𝟙_ _ ⟶ (repDiagonalRestrictProjective n I).obj V)
    (β : (repDiagonalRestrictProjective n I).obj V ⟶ 𝟙_ _)
    (α' : 𝟙_ _ ⟶ (repDiagonalRestrictProjective n I).obj W)
    (β' : (repDiagonalRestrictProjective n I).obj W ⟶ 𝟙_ _)
    (j : Comodule.Hom R (tensorPower R H I) W.obj (tensorPower R H I))
    (hα : V.coefficient β.hom.hom.toLinearMap (α.hom.hom.toLinearMap (1 : R)) =
      j (α'.hom.hom.toLinearMap (1 : R)))
    (hβ : β'.hom.hom.toLinearMap = Coalgebra.counit (R := R) ∘ₗ j.toLinearMap) :
    L.excursion h hp V γ α β = L.excursion h hp W γ α' β' := by
  refine L.excursion_eq_of_coefficient_eq h hp γ α β α' β' (hα.trans (Eq.symm ?_))
  refine (PowerRep.coefficient_def W _ _).trans ?_
  exact (congrArg (fun φ : Module.Dual R W.obj ↦
    Comodule.matrixCoefficient (C := tensorPower R H I) φ (α'.hom.hom.toLinearMap (1 : R)))
      hβ).trans (Comodule.matrixCoefficient_counit_comp j _)

end TauCeti.PowerRepAction.RepLinear
