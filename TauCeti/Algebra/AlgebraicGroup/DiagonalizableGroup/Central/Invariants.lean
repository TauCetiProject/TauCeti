/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Central.WeightFunctor
public import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight
public import TauCeti.Algebra.AlgebraicGroup.BaseChange.CentralPoint
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.Exact
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.BaseChange
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.GroupLike
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.Points
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.Regular
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.Subcomodule
import TauCeti.Algebra.AlgebraicGroup.Hopf.CentralPoint.Contraction
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Coinvariants
import TauCeti.Algebra.Bialgebra.Hom.CodRestrictOfInjective
import TauCeti.Algebra.Coalgebra.Comodule.Finite.MatrixCoefficient
import TauCeti.Algebra.Coalgebra.Hom
import TauCeti.CategoryTheory.Linear.LinearFunctor
import TauCeti.LinearAlgebra.TensorProduct.Retraction

/-!
# Quotients by central diagonalizable subgroups and their representations

Let `G = Spec C` be an affine group, or monoid, over a commutative ring `R`, and let `D(X) → G` be
a homomorphism from a diagonalizable group, or monoid, to the center of `G`, with coordinate map
`π : C → R[X]`. An injective homomorphism of bialgebras `i : B → C` presents `Spec B` as the
quotient of `G` by the image of `D(X)` when the image of `i` consists of the functions on `G` of
weight `1`, that is, of the functions invariant under `D(X)`. We call this
`TauCeti.DiagonalizableGroup.IsCentralQuotient`.

Restriction along `G → Spec B`, which is `FGComoduleCat.corestrict i`, then identifies the
representations of `Spec B` with the representations of `G` on which `D(X)` acts trivially. The
functor `V ↦ V^{D(X)}` of invariants takes values in these, so it gives a functor from
representations of `G` to representations of `Spec B`, which is left inverse to restriction. All of
this holds over every commutative ring, for finitely generated comodules, and `C` need not be flat.
The property of being such a quotient is stable under extension of scalars.

## Main definitions

* `TauCeti.DiagonalizableGroup.IsCentralQuotient`: `i` presents the quotient by the image of a
  homomorphism from `D(X)` to the center.
* `TauCeti.DiagonalizableGroup.IsCentralQuotient.invariantsFunctor`: the functor `V ↦ V^{D(X)}`.
* `TauCeti.DiagonalizableGroup.IsCentralQuotient.invariantsAdjunction`: it is right adjoint to
  restriction.

## Main results

* `TauCeti.DiagonalizableGroup.IsCentralQuotient.of_isEffective`: a criterion on points.
* `TauCeti.DiagonalizableGroup.IsCentralQuotient.mem_weightSpace_one_iff`: the functions on the
  quotient are the functions on `G` of weight `1`.
* `TauCeti.DiagonalizableGroup.IsCentralQuotient.baseChange`: stability under extension of scalars.
* `TauCeti.DiagonalizableGroup.IsCentralQuotient.existsUnique_comp_iff`: the universal property.
* `TauCeti.DiagonalizableGroup.IsCentralQuotient.exists_corestrict_iso`: a representation of `G` of
  weight `1` comes from the quotient.
* `TauCeti.DiagonalizableGroup.IsCentralQuotient.invariantsFunctorCompCorestrictIso`,
  `TauCeti.DiagonalizableGroup.IsCentralQuotient.corestrictCompInvariantsFunctorIso`: invariants and
  restriction.
* `TauCeti.DiagonalizableGroup.IsCentralQuotient.exact_invariantsFunctor_map`,
  `TauCeti.DiagonalizableGroup.IsCentralQuotient.isLinearlySplitExact_invariantsFunctor_map`:
  the functor of invariants is exact.

## References

* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé VIII, §5.
-/

public section

open CategoryTheory WithConv
open scoped TensorProduct

namespace TauCeti.DiagonalizableGroup

open FGComoduleCat

universe u v w x y

variable {R : Type u} [CommRing R] {B : Type y} [CommRing B] [Bialgebra R B]
  {C : Type v} [CommRing C] [Bialgebra R C] {X : Type x} [CommMonoid X]

/-- **Quotients by central diagonalizable subgroups.** Let `π : C → R[X]` and `i : B → C` be the
coordinate maps of homomorphisms `D(X) → G → Q` of affine groups, or monoids. Then `Q` is the
quotient of `G` by the image of `D(X)`, and this image is central, when `D(X) → G` is a central
point, `i` is injective, and the image of `i` consists of the functions on `G` of weight `1`. The
homomorphism `D(X) → G` need not be a closed immersion. -/
structure IsCentralQuotient (π : C →ₐc[R] MonoidAlgebra R X) (i : B →ₐc[R] C) : Prop where
  /-- The homomorphism `D(X) → G` is central. -/
  isCentralPoint : HopfAlgebra.IsCentralPoint (toConv π.toAlgHom)
  /-- Functions on the quotient are functions on the group. -/
  injective : Function.Injective i
  /-- The functions on the quotient are the functions of weight `1`. -/
  range_eq : LinearMap.range i.toCoalgHom.toLinearMap = weightSpace C π.toCoalgHom 1

namespace IsCentralQuotient

/-- **A criterion on points.** Let `D(X) → G → Q` be homomorphisms with trivial composite, where `G`
and `Q` are affine groups and `D(X)` is a diagonalizable group, or monoid. Suppose that `D(X) → G`
is central, the coordinate map `i` of `G → Q` is injective, and descent along `i` is effective, for
instance because `i` is faithfully flat. If every point of the kernel of `G → Q` comes from `D(X)`,
then `Q` is the quotient of `G` by the image of `D(X)`. -/
theorem of_isEffective {B C : Type v} [CommRing B] [HopfAlgebra R B] [CommRing C] [HopfAlgebra R C]
    {π : C →ₐc[R] MonoidAlgebra R X} {i : B →ₐc[R] C}
    (hπ : HopfAlgebra.IsCentralPoint (toConv π.toAlgHom)) (hi : Function.Injective i)
    (heff : letI := i.toAlgHom.toAlgebra; Algebra.IsEffective B C)
    (hker : ∀ (A : Type v) [CommRing A] [Algebra R A] (g : WithConv (C →ₐ[R] A)),
      BialgHom.mapDomain i g = 1 → ∃ t, BialgHom.mapDomain π t = g)
    (htriv : π.comp i = (Bialgebra.unitBialgHom R (MonoidAlgebra R X)).comp
      (Bialgebra.counitBialgHom R B)) : IsCentralQuotient π i where
  isCentralPoint := hπ
  injective := hi
  range_eq := by
    ext c
    simp only [LinearMap.mem_range, CoalgHom.coe_toLinearMap, BialgHom.coe_toCoalgHom]
    refine ⟨?_, fun hc ↦ ?_⟩
    · rintro ⟨b, rfl⟩
      exact comp_eq_unitBialgHom_comp_counitBialgHom_iff.mp htriv b
    · let f := _root_.CommHopfAlgCat.ofHom i
      have hc' : c ∈ (CommHopfAlgCat.kernelHopfIdeal f).coinvariants := by
        refine HopfIdeal.mem_coinvariants_iff_forall_mul.mpr fun A g n hn ↦ ?_
        obtain ⟨t, rfl⟩ := hker A n ((BialgHom.mapDomain_apply i n).trans
          ((CommHopfAlgCat.mapPointsFunctor_app_eq_one_iff f A n).mpr hn))
        exact ofConv_mul_mapDomain_apply_of_mem_weightSpace_one hc g t
      rw [CommHopfAlgCat.coinvariants_kernelHopfIdeal_eq_range_of_isEffective f heff] at hc'
      simpa [f] using hc'

variable {π : C →ₐc[R] MonoidAlgebra R X} {i : B →ₐc[R] C} (h : IsCentralQuotient π i)
include h

/-- The functions on `G` of weight `1` are the functions on the quotient. -/
theorem mem_weightSpace_one_iff {c : C} : c ∈ weightSpace C π.toCoalgHom 1 ↔ ∃ b, i b = c := by
  simp [← h.range_eq]

/-- The two corestrictions along `π` of the comultiplication agree, because `D(X)` is central. This
is the hypothesis of `weightFunctor`. -/
theorem map_comul_eq_comm_map_comul (c : C) :
    TensorProduct.map LinearMap.id π.toCoalgHom.toLinearMap (Coalgebra.comul c) =
      TensorProduct.comm R (MonoidAlgebra R X) C
        (TensorProduct.map π.toCoalgHom.toLinearMap LinearMap.id (Coalgebra.comul c)) := by
  rw [π.toCoalgHom_toLinearMap_eq_toAlgHom_toLinearMap]
  exact h.isCentralPoint.map_comul_eq_comm_map_comul c

/-- The coordinate ring of the quotient is a direct summand, as a module, of that of the group. -/
theorem exists_leftInverse : ∃ r : C →ₗ[R] B, Function.LeftInverse r i.toCoalgHom := by
  have hc := isCompl_weightSpace C π.toCoalgHom 1
  rw [← h.range_eq] at hc
  exact ⟨i.toCoalgHom.toLinearMap.linearProjOfIsCompl _ h.injective hc,
    LinearMap.linearProjOfIsCompl_apply_left _ _ h.injective hc⟩

/-- On a vector of weight `1` the coaction takes values in the coordinate ring of the quotient. -/
theorem coact_mem_range {V : Type*} [AddCommMonoid V] [Module R V] [Comodule R C V] {v : V}
    (hv : v ∈ weightSpace V π.toCoalgHom 1) :
    Comodule.coact (R := R) (C := C) v ∈ LinearMap.range (i.toCoalgHom.toLinearMap.lTensor V) := by
  rw [← Comodule.convolutionAction_eq_self_iff.mp
    (convolutionAction_convPrecomp_monoidCoeff_of_mem hv)]
  refine TensorProduct.range_map_mono le_rfl ?_ ⟨_, rfl⟩
  rw [h.range_eq, range_convolutionAction_convPrecomp_monoidCoeff]

/-- **Quotients by central diagonalizable subgroups are compatible with extension of scalars.** -/
theorem baseChange (A : Type*) [CommRing A] [Algebra R A] :
    IsCentralQuotient (π.monoidAlgebraBaseChange A)
      (Bialgebra.TensorProduct.map (.id A A) i) where
  isCentralPoint := h.isCentralPoint.monoidAlgebraBaseChange A
  injective := by
    obtain ⟨r, hr⟩ := h.exists_leftInverse
    rw [← BialgHom.coe_toCoalgHom, Bialgebra.TensorProduct.map_toCoalgHom]
    exact (Coalgebra.TensorProduct.leftInverse_map
      (i := .id A A) (r := .id) (fun _ ↦ rfl) hr).injective
  range_eq := by
    have hC := weightSpace_monoidAlgebraBaseChange (S := A) C π 1
    rw [Comodule.baseChange_self] at hC
    have hi : (Bialgebra.TensorProduct.map (.id A A) i).toCoalgHom.toLinearMap =
        i.toCoalgHom.toLinearMap.baseChange A :=
      TensorProduct.AlgebraTensorModule.ext fun a b ↦ by
        simp
    rw [hC, ← h.range_eq, hi, LinearMap.range_baseChange]

/-- The composite `D(X) → G → Q` is trivial. -/
theorem comp_eq_unitBialgHom_comp_counitBialgHom : π.comp i =
    (Bialgebra.unitBialgHom R (MonoidAlgebra R X)).comp (Bialgebra.counitBialgHom R B) := by
  exact comp_eq_unitBialgHom_comp_counitBialgHom_iff.mpr fun b ↦
    h.mem_weightSpace_one_iff.mpr ⟨b, rfl⟩

/-- **The universal property of the quotient.** A homomorphism `G → H` factors through `G → Q`, and
then uniquely, exactly when its restriction to `D(X)` is trivial. -/
theorem existsUnique_comp_iff {D : Type*} [Semiring D] [Bialgebra R D] {f : D →ₐc[R] C} :
    (∃! g : D →ₐc[R] B, i.comp g = f) ↔
      π.comp f =
        (Bialgebra.unitBialgHom R (MonoidAlgebra R X)).comp (Bialgebra.counitBialgHom R D) := by
  rw [comp_eq_unitBialgHom_comp_counitBialgHom_iff]
  refine ⟨?_, fun hf ↦ ?_⟩
  · rintro ⟨g, rfl, -⟩ d
    exact comp_eq_unitBialgHom_comp_counitBialgHom_iff.mp
      h.comp_eq_unitBialgHom_comp_counitBialgHom (g d)
  · obtain ⟨r, hr⟩ := h.exists_leftInverse
    have hr' : Function.LeftInverse r (i : B →ₐ[R] C).toLinearMap := by
      rwa [← i.toCoalgHom_toLinearMap_eq_toAlgHom_toLinearMap, CoalgHom.coe_toLinearMap]
    have hinj : Function.Injective (Algebra.TensorProduct.map (i : B →ₐ[R] C) (i : B →ₐ[R] C)) := by
      rw [← AlgHom.coe_toLinearMap, Algebra.TensorProduct.toLinearMap_map]
      exact (TensorProduct.AlgebraTensorModule.leftInverse_map hr' hr').injective
    have hfi (d : D) : f d ∈ (i : B →ₐ[R] C).range := by
      simpa using h.mem_weightSpace_one_iff.mp (hf d)
    exact ⟨f.codRestrictOfInjectiveTensor i hinj hfi,
      f.codRestrictOfInjectiveTensor_comp i hinj hfi,
      fun g hg ↦ BialgHom.eq_codRestrictOfInjectiveTensor hinj hfi hg⟩

/-- On a representation of the quotient, `D(X)` acts trivially. -/
theorem weightSpace_corestrict_eq_top (E : FGComoduleCat.{u, y, w} R B) :
    weightSpace ((corestrict i.toCoalgHom).obj E) π.toCoalgHom 1 = ⊤ := by
  classical
  have hE := weightSpace_corestrict (V := E) i.toCoalgHom π.toCoalgHom 1
  have hπ : π.toCoalgHom.comp i.toCoalgHom = ((Bialgebra.unitBialgHom R (MonoidAlgebra R X)).comp
      (Bialgebra.counitBialgHom R B)).toCoalgHom :=
    congrArg BialgHom.toCoalgHom h.comp_eq_unitBialgHom_comp_counitBialgHom
  rw [hπ, weightSpace_unitBialgHom_comp_counitBialgHom, ite_eq_left rfl] at hE
  -- By definition, `(corestrict _).obj E` is the module `E` with the corestricted coaction.
  exact hE

/-- **A representation on which `D(X)` acts trivially comes from the quotient.** -/
theorem exists_corestrict_iso (V : FGComoduleCat.{u, v, w} R C)
    (hV : weightSpace V π.toCoalgHom 1 = ⊤) :
    ∃ E : FGComoduleCat.{u, y, w} R B, Nonempty ((corestrict i.toCoalgHom).obj E ≅ V) := by
  obtain ⟨r, hr⟩ := h.exists_leftInverse
  exact i.toCoalgHom.exists_corestrict_iso_of_leftInverse hr V fun v ↦
    h.coact_mem_range (hV ▸ Submodule.mem_top)

/-- Representations of the quotient form a full subcategory of the representations of the group. -/
theorem full_corestrict : (corestrict.{u, y, v, w} i.toCoalgHom).Full :=
  h.exists_leftInverse.elim fun _ hr ↦ i.toCoalgHom.full_corestrict_of_leftInverse hr

/-- **The functor of invariants**, which sends a representation `V` of `G` to the representation
`V^{D(X)}` of the quotient. It is the weight functor for the trivial weight, lifted along the fully
faithful restriction functor: see `invariantsFunctorCompCorestrictIso`. -/
noncomputable def invariantsFunctor : FGComoduleCat.{u, v, w} R C ⥤ FGComoduleCat.{u, y, w} R B :=
  haveI := h.full_corestrict
  Functor.essImage.liftFunctor (weightFunctor π.toCoalgHom h.map_comul_eq_comm_map_comul 1)
    (corestrict i.toCoalgHom) fun V ↦
      h.exists_corestrict_iso _ (weightSpace_weightFunctor_obj_eq_top V)

/-- As a representation of `G`, the representation `V^{D(X)}` is the direct summand of `V` that
consists of the vectors of trivial weight. -/
noncomputable def invariantsFunctorCompCorestrictIso :
    h.invariantsFunctor ⋙ corestrict.{u, y, v, w} i.toCoalgHom ≅
      weightFunctor π.toCoalgHom h.map_comul_eq_comm_map_comul 1 :=
  haveI := h.full_corestrict
  Functor.essImage.liftFunctorCompIso _ _ _

/-- The weight functor for the trivial weight is the identity on representations of the
quotient. -/
noncomputable def corestrictCompWeightFunctorIso :
    corestrict.{u, y, v, w} i.toCoalgHom ⋙
      weightFunctor π.toCoalgHom h.map_comul_eq_comm_map_comul 1 ≅ corestrict i.toCoalgHom :=
  haveI (E : FGComoduleCat.{u, y, w} R B) : IsIso ((Functor.whiskerLeft (corestrict i.toCoalgHom)
      (weightFunctorι π.toCoalgHom h.map_comul_eq_comm_map_comul 1)).app E) :=
    isIso_weightFunctorι_app (h.weightSpace_corestrict_eq_top E)
  haveI := NatIso.isIso_of_isIso_app (Functor.whiskerLeft (corestrict.{u, y, v, w} i.toCoalgHom)
      (weightFunctorι π.toCoalgHom h.map_comul_eq_comm_map_comul 1))
  asIso (Functor.whiskerLeft (corestrict i.toCoalgHom)
    (weightFunctorι π.toCoalgHom h.map_comul_eq_comm_map_comul 1)) ≪≫ Functor.rightUnitor _

/-- The comparison `corestrictCompWeightFunctorIso` is the inclusion `V_1 → V`, for the
restriction `V` of `E`. -/
@[simp]
theorem corestrictCompWeightFunctorIso_hom_app (E : FGComoduleCat.{u, y, w} R B) :
    h.corestrictCompWeightFunctorIso.hom.app E =
      (weightFunctorι π.toCoalgHom h.map_comul_eq_comm_map_comul 1).app
        ((corestrict i.toCoalgHom).obj E) := by
  simp [corestrictCompWeightFunctorIso]

/-- The inverse of `corestrictCompWeightFunctorIso` is the projection `V → V_1`, for the restriction
`V` of `E`. -/
@[simp]
theorem corestrictCompWeightFunctorIso_inv_app (E : FGComoduleCat.{u, y, w} R B) :
    h.corestrictCompWeightFunctorIso.inv.app E =
      (weightFunctorπ π.toCoalgHom h.map_comul_eq_comm_map_comul 1).app
        ((corestrict i.toCoalgHom).obj E) := by
  rw [← cancel_epi (h.corestrictCompWeightFunctorIso.hom.app E), Iso.hom_inv_id_app,
    corestrictCompWeightFunctorIso_hom_app]
  exact (weightFunctorι_app_weightFunctorπ_app _).symm

/-- The functor of invariants is left inverse to restriction along `G → Q`. -/
noncomputable def corestrictCompInvariantsFunctorIso :
    corestrict.{u, y, v, w} i.toCoalgHom ⋙ h.invariantsFunctor ≅ 𝟭 _ :=
  haveI := h.full_corestrict
  Functor.fullyFaithfulCancelRight (corestrict i.toCoalgHom) <|
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ h.invariantsFunctorCompCorestrictIso ≪≫
      h.corestrictCompWeightFunctorIso ≪≫ (Functor.leftUnitor _).symm

/-- After restriction to `G`, the comparison `corestrictCompInvariantsFunctorIso` is the
identification of the invariants with the vectors of trivial weight, followed by their inclusion. -/
@[reassoc, simp]
theorem corestrict_map_corestrictCompInvariantsFunctorIso_hom_app
    (E : FGComoduleCat.{u, y, w} R B) :
    (corestrict i.toCoalgHom).map (h.corestrictCompInvariantsFunctorIso.hom.app E) =
      h.invariantsFunctorCompCorestrictIso.hom.app ((corestrict i.toCoalgHom).obj E) ≫
        (weightFunctorι π.toCoalgHom h.map_comul_eq_comm_map_comul 1).app
          ((corestrict i.toCoalgHom).obj E) := by
  simp [corestrictCompInvariantsFunctorIso]

/-- After restriction to `G`, the inverse of `corestrictCompInvariantsFunctorIso` is the projection
to the vectors of trivial weight, followed by their identification with the invariants. -/
@[reassoc, simp]
theorem corestrict_map_corestrictCompInvariantsFunctorIso_inv_app
    (E : FGComoduleCat.{u, y, w} R B) :
    (corestrict i.toCoalgHom).map (h.corestrictCompInvariantsFunctorIso.inv.app E) =
      (weightFunctorπ π.toCoalgHom h.map_comul_eq_comm_map_comul 1).app
          ((corestrict i.toCoalgHom).obj E) ≫
        h.invariantsFunctorCompCorestrictIso.inv.app ((corestrict i.toCoalgHom).obj E) := by
  simp [corestrictCompInvariantsFunctorIso]

/-- **The universal property of invariants.** The functor of invariants is right adjoint to
restriction along `G → Q`: a morphism to `V` from a representation of `Q`, regarded as a
representation of `G`, takes values in the invariants of `V`. -/
noncomputable def invariantsAdjunction :
    corestrict.{u, y, v, w} i.toCoalgHom ⊣ h.invariantsFunctor where
  unit := h.corestrictCompInvariantsFunctorIso.inv
  counit := h.invariantsFunctorCompCorestrictIso.hom ≫
    weightFunctorι π.toCoalgHom h.map_comul_eq_comm_map_comul 1
  left_triangle_components E := by
    rw [NatTrans.comp_app]
    exact (congrArg _ (h.corestrict_map_corestrictCompInvariantsFunctorIso_hom_app E).symm).trans
      (by rw [← Functor.map_comp, Iso.inv_hom_id_app]; exact (corestrict _).map_id E)
  right_triangle_components V := by
    let ε := h.invariantsFunctorCompCorestrictIso.hom ≫
      weightFunctorι.{u, v, w} π.toCoalgHom h.map_comul_eq_comm_map_comul 1
    have : IsSplitMono ((weightFunctorι π.toCoalgHom h.map_comul_eq_comm_map_comul 1).app V) :=
      .mk' ⟨_, weightFunctorι_app_weightFunctorπ_app V⟩
    have : Mono (ε.app V) := by
      rw [NatTrans.comp_app]
      infer_instance
    -- The counit `ε` is a monomorphism, so its two values on `V^{D(X)}` agree by naturality.
    have hε : (corestrict i.toCoalgHom).map (h.invariantsFunctor.map (ε.app V)) =
        ε.app ((corestrict i.toCoalgHom).obj (h.invariantsFunctor.obj V)) :=
      (cancel_mono (ε.app V)).mp (ε.naturality (ε.app V))
    have hV : h.invariantsFunctor.map (ε.app V) =
        h.corestrictCompInvariantsFunctorIso.hom.app (h.invariantsFunctor.obj V) :=
      (corestrict i.toCoalgHom).map_injective <| hε.trans <| (NatTrans.comp_app _ _ _).trans
        (h.corestrict_map_corestrictCompInvariantsFunctorIso_hom_app _).symm
    exact (congrArg _ hV).trans (Iso.inv_hom_id_app _ _)

/-- The unit of `invariantsAdjunction` is the identification of a representation of `Q` with the
invariants of its restriction to `G`. -/
@[simp]
theorem invariantsAdjunction_unit :
    h.invariantsAdjunction.{u, v, w, x, y}.unit = h.corestrictCompInvariantsFunctorIso.inv :=
  (rfl)

/-- The counit of `invariantsAdjunction` is the inclusion of the invariants. -/
@[simp]
theorem invariantsAdjunction_counit :
    h.invariantsAdjunction.{u, v, w, x, y}.counit = h.invariantsFunctorCompCorestrictIso.hom ≫
      weightFunctorι π.toCoalgHom h.map_comul_eq_comm_map_comul 1 :=
  (rfl)

-- As for `range_weightFunctorι_app`, the left-hand side of the next lemma is not in `simp` normal
-- form.
/-- The image of `V^{D(X)}` in `V` consists of the vectors of weight `1`. -/
theorem range_invariantsAdjunction_counit_app (V : FGComoduleCat.{u, v, w} R C) :
    Set.range (h.invariantsAdjunction.counit.app V) = (weightSpace V π.toCoalgHom 1 : Set V) := by
  have he : Function.Surjective (h.invariantsFunctorCompCorestrictIso.hom.app V) := fun v ↦
    ⟨_, ConcreteCategory.congr_hom (h.invariantsFunctorCompCorestrictIso.inv_hom_id_app V) v⟩
  rw [invariantsAdjunction_counit, NatTrans.comp_app, ConcreteCategory.coe_comp, he.range_comp,
    range_weightFunctorι_app]

/-- The map `V^{D(X)} → V` is injective. -/
theorem invariantsAdjunction_counit_app_injective (V : FGComoduleCat.{u, v, w} R C) :
    Function.Injective (h.invariantsAdjunction.counit.app V) := by
  have he : Function.Injective (h.invariantsFunctorCompCorestrictIso.hom.app V) :=
    Function.LeftInverse.injective (g := h.invariantsFunctorCompCorestrictIso.inv.app V) fun v ↦
      ConcreteCategory.congr_hom (h.invariantsFunctorCompCorestrictIso.hom_inv_id_app V) v
  rw [invariantsAdjunction_counit, NatTrans.comp_app, ConcreteCategory.coe_comp]
  exact weightFunctorι_app_injective.comp he

/-- The representation `V^{D(X)}` is projective if `V` is. -/
theorem isProjective_invariantsFunctor_obj {V : FGComoduleCat.{u, v, w} R C}
    (hV : isProjective R C V) : isProjective R B (h.invariantsFunctor.obj V) :=
  (i.toCoalgHom.isProjective_corestrict_obj_iff _).mp <| (isProjective R C).prop_of_iso
    (h.invariantsFunctorCompCorestrictIso.app V).symm (isProjective_weightFunctor_obj hV)

/-- **The functor of invariants preserves exact sequences.** -/
theorem exact_invariantsFunctor_map {U V W : FGComoduleCat.{u, v, w} R C} {f : U ⟶ V} {g : V ⟶ W}
    (hfg : Function.Exact f g) :
    Function.Exact (h.invariantsFunctor.map f) (h.invariantsFunctor.map g) :=
  -- Restriction to the group changes neither the underlying modules nor the underlying maps.
  exact_map_of_retract (G := h.invariantsFunctor ⋙ corestrict i.toCoalgHom)
    (.ofIso h.invariantsFunctorCompCorestrictIso) (exact_weightFunctor_map hfg)

/-- The functor of invariants is additive. -/
instance : h.invariantsFunctor.{u, v, w, x, y}.Additive :=
  have := Functor.additive_of_iso h.invariantsFunctorCompCorestrictIso.symm
  Functor.additive_of_comp_faithful h.invariantsFunctor (corestrict i.toCoalgHom)

/-- The functor of invariants is linear. -/
instance : h.invariantsFunctor.{u, v, w, x, y}.Linear R :=
  have := Functor.linear_of_iso R h.invariantsFunctorCompCorestrictIso.symm
  Functor.linear_of_comp_faithful R h.invariantsFunctor (corestrict i.toCoalgHom)

/-- The functor of invariants preserves linearly split exact sequences. -/
theorem isLinearlySplitExact_invariantsFunctor_map {U V W : FGComoduleCat.{u, v, w} R C} {f : U ⟶ V}
    {g : V ⟶ W} (hfg : IsLinearlySplitExact f g) :
    IsLinearlySplitExact (h.invariantsFunctor.map f) (h.invariantsFunctor.map g) :=
  i.toCoalgHom.isLinearlySplitExact_corestrict_iff.mp
    (hfg.weightFunctor.map_of_retract (.ofIso h.invariantsFunctorCompCorestrictIso))

/-- A representation with only one weight, which is not trivial, has no invariants. -/
theorem isZero_invariantsFunctor_obj {V : FGComoduleCat.{u, v, w} R C} {x : X}
    (hV : weightSpace V π.toCoalgHom x = ⊤) (hx : x ≠ 1) :
    Limits.IsZero (h.invariantsFunctor.obj V) := by
  -- By definition, corestriction does not change the underlying module.
  have : Subsingleton (h.invariantsFunctor.obj V) := subsingleton_of_forall_eq 0 fun v ↦
    h.invariantsAdjunction_counit_app_injective V <| ((Submodule.mem_bot R).mp <|
      weightSpace_eq_bot_of_eq_top hV hx.symm ▸
        (h.range_invariantsAdjunction_counit_app V).le ⟨v, rfl⟩).trans (map_zero _).symm
  exact isZero_of_subsingleton _

/-- The matrix coefficients of `V^{D(X)}`, as functions on the group, are matrix coefficients of
`V`. -/
theorem map_matrixCoefficientSubmodule_invariantsFunctor_obj_le (V : FGComoduleCat.{u, v, w} R C) :
    (Comodule.matrixCoefficientSubmodule (R := R) (C := B) (M := h.invariantsFunctor.obj V)).map
      i.toCoalgHom.toLinearMap ≤
        Comodule.matrixCoefficientSubmodule (R := R) (C := C) (M := V) := by
  rw [← i.toCoalgHom.matrixCoefficientSubmodule_corestrict]
  -- By definition, `(corestrict _).obj V` is the module `V` with the corestricted coaction.
  exact (matrixCoefficientSubmodule_eq_of_iso (h.invariantsFunctorCompCorestrictIso.app V)).trans_le
    (matrixCoefficientSubmodule_weightFunctor_obj_le V)

end IsCentralQuotient

end TauCeti.DiagonalizableGroup
