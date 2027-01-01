/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Central.WeightFunctor
public import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight
public import TauCeti.Algebra.AlgebraicGroup.BaseChange.CentralPoint
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.EssImage
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.BaseChange
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Coinvariants
import TauCeti.Algebra.Coalgebra.Hom
import TauCeti.Algebra.Coalgebra.Comodule.Finite.Iso
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.GroupLike
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.Regular
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.Subcomodule

/-!
# Quotients by central diagonalizable subgroups and their representations

Let `G = Spec C` be an affine group over a commutative ring `R`, and let `D(X) → G` be a
homomorphism from a diagonalizable group to the center of `G`, with coordinate map `π : C → R[X]`.
An injective homomorphism of Hopf algebras `i : B → C` presents `Spec B` as the quotient of `G` by
the image of `D(X)` when the image of `i` consists of the functions on `G` of weight `1`, that is,
of the functions invariant under `D(X)`. We call this
`TauCeti.DiagonalizableGroup.IsCentralQuotient`.

Restriction along `G → Spec B`, which is `FGComoduleCat.corestrict i`, then identifies the
representations of `Spec B` with the representations of `G` on which `D(X)` acts trivially. If `C`
is flat over `R`, the functor `V ↦ V^{D(X)}` of invariants takes values in these, so it gives a
functor from representations of `G` to representations of `Spec B`, which is left inverse to
restriction. All of this holds over every commutative ring, for finitely generated comodules, and it
is compatible with extension of scalars.

## Main definitions

* `TauCeti.DiagonalizableGroup.IsCentralQuotient`: `i` presents the quotient by the image of a
  homomorphism from `D(X)` to the center.
* `TauCeti.DiagonalizableGroup.IsCentralQuotient.invariants`: the functor `V ↦ V^{D(X)}`.

## Main results

* `TauCeti.DiagonalizableGroup.IsCentralQuotient.of_isEffective`: a criterion on points.
* `TauCeti.DiagonalizableGroup.IsCentralQuotient.baseChange`: stability under extension of scalars.
* `TauCeti.DiagonalizableGroup.IsCentralQuotient.exists_corestrict_iso`: a representation of `G` of
  weight `1` comes from the quotient.
* `TauCeti.DiagonalizableGroup.IsCentralQuotient.invariantsCompCorestrictIso`,
  `TauCeti.DiagonalizableGroup.IsCentralQuotient.corestrictCompInvariantsIso`: invariants and
  restriction.

## References

* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé VIII, §5.
-/

public section

open CategoryTheory WithConv
open scoped TensorProduct

namespace TauCeti.DiagonalizableGroup

open FGComoduleCat

universe u v w x y

variable {R : Type u} [CommRing R] {B : Type y} [CommRing B] [HopfAlgebra R B]
  {C : Type v} [CommRing C] [HopfAlgebra R C] {X : Type x} [CommGroup X]

/-- **Quotients by central diagonalizable subgroups.** Let `π : C → R[X]` and `i : B → C` be the
coordinate maps of homomorphisms `D(X) → G → Q` of affine groups. Then `Q` is the quotient of `G` by
the image of `D(X)`, and this image is central, when `D(X) → G` is a central point, `i` is
injective, and the image of `i` consists of the functions on `G` of weight `1`. The homomorphism
`D(X) → G` need not be a closed immersion. -/
structure IsCentralQuotient (π : C →ₐc[R] MonoidAlgebra R X) (i : B →ₐc[R] C) : Prop where
  /-- The homomorphism `D(X) → G` is central. -/
  isCentralPoint : HopfAlgebra.IsCentralPoint (toConv π.toAlgHom)
  /-- Functions on the quotient are functions on the group. -/
  injective : Function.Injective i
  /-- The functions on the quotient are the functions of weight `1`. -/
  range_eq : LinearMap.range i.toCoalgHom.toLinearMap = weightSpace C π.toCoalgHom 1

namespace IsCentralQuotient

/-- **A criterion on points.** Let `D(X) → G → Q` be homomorphisms of affine groups with trivial
composite such that `D(X) → G` is central, the coordinate map `i` of `G → Q` is injective, and
descent along `i` is effective, for instance because `i` is faithfully flat. If every point of the
kernel of `G → Q` comes from `D(X)`, then `Q` is the quotient of `G` by the image of `D(X)`. -/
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
    refine le_antisymm ?_ fun c hc ↦ ?_
    · rintro _ ⟨b, rfl⟩
      exact coalgHom_apply_mem_weightSpace i.toCoalgHom (congrArg BialgHom.toCoalgHom htriv)
        ((weightSpace_self_one_eq_top_iff (π := (Bialgebra.unitBialgHom R (MonoidAlgebra R X)).comp
          (Bialgebra.counitBialgHom R B))).mpr rfl ▸ Submodule.mem_top)
    · let f := _root_.CommHopfAlgCat.ofHom i
      have hc' : c ∈ (CommHopfAlgCat.kernelHopfIdeal f).coinvariants := by
        refine HopfIdeal.mem_coinvariants_iff_forall_mul.mpr fun A g n hn ↦ ?_
        obtain ⟨t, rfl⟩ := hker A n ((BialgHom.mapDomain_apply i n).trans
          ((CommHopfAlgCat.mapPointsFunctor_app_eq_one_iff f A n).mpr hn))
        exact ofConv_mul_mapDomain_apply_of_mem_weightSpace_one hc g t
      rw [CommHopfAlgCat.coinvariants_kernelHopfIdeal_eq_range_of_isEffective f heff] at hc'
      exact hc'

variable {π : C →ₐc[R] MonoidAlgebra R X} {i : B →ₐc[R] C} (h : IsCentralQuotient π i)
include h

/-- The two corestrictions along `π` of the comultiplication agree, because `D(X)` is central. This
is the hypothesis of `weightSubcomodule` and `weightFunctor`. -/
theorem map_comul (c : C) :
    TensorProduct.map LinearMap.id π.toCoalgHom.toLinearMap (Coalgebra.comul c) =
      TensorProduct.comm R (MonoidAlgebra R X) C
        (TensorProduct.map π.toCoalgHom.toLinearMap LinearMap.id (Coalgebra.comul c)) :=
  π.map_comul_eq_comm_map_comul_of_centralizerHopfIdeal_eq_bot
    (π.centralizerHopfIdeal_eq_bot_iff_isCentralPoint.mpr h.isCentralPoint) c

/-- The coordinate ring of the quotient is a direct summand, as a module, of that of the group. -/
theorem exists_leftInverse : ∃ r : C →ₗ[R] B, Function.LeftInverse r i.toCoalgHom := by
  have hinj : Function.Injective i.toCoalgHom.toLinearMap := h.injective
  let e := LinearEquiv.ofInjective i.toCoalgHom.toLinearMap hinj
  let p : C →ₗ[R] C := Comodule.convolutionAction
    (π.toCoalgHom.convPrecomp (.toConv (Comodule.monoidCoeff R X 1)))
  have hp (c : C) : p c ∈ LinearMap.range i.toCoalgHom.toLinearMap := by
    rw [h.range_eq]
    exact convolutionAction_convPrecomp_monoidCoeff_mem_weightSpace _ _ _
  refine ⟨e.symm.toLinearMap ∘ₗ p.codRestrict _ hp, fun b ↦ ?_⟩
  refine (LinearEquiv.symm_apply_eq e).mpr (Subtype.ext ?_)
  refine convolutionAction_convPrecomp_monoidCoeff_of_mem ?_
  rw [← h.range_eq]
  exact ⟨b, rfl⟩

/-- On a vector of weight `1` the coaction takes values in the coordinate ring of the quotient. -/
theorem coact_mem_range {V : Type*} [AddCommGroup V] [Module R V] [Comodule R C V] {v : V}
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
    exact (Coalgebra.TensorProduct.leftInverse_map
      (i := .id A A) (r := .id) (fun _ ↦ rfl) hr).injective
  range_eq := by
    have hC := weightSpace_monoidAlgebraBaseChange (S := A) C π 1
    rw [Comodule.baseChange_self] at hC
    have hi : (Bialgebra.TensorProduct.map (.id A A) i).toCoalgHom.toLinearMap =
        i.toCoalgHom.toLinearMap.baseChange A :=
      TensorProduct.AlgebraTensorModule.ext fun a b ↦ rfl
    rw [hC, ← h.range_eq, hi, LinearMap.range_baseChange]

/-- The composite `D(X) → G → Q` is trivial. -/
theorem comp_eq : π.comp i =
    (Bialgebra.unitBialgHom R (MonoidAlgebra R X)).comp (Bialgebra.counitBialgHom R B) := by
  refine DFunLike.ext _ _ fun b ↦ ?_
  have hb : i b ∈ weightSpace C π.toCoalgHom 1 := h.range_eq ▸ ⟨b, rfl⟩
  refine (map_eq_counit_smul_single_of_mem_weightSpace π.toCoalgHom hb).trans ?_
  simp [MonoidAlgebra.one_def, Algebra.algebraMap_eq_smul_one]

/-- On a representation of the quotient, `D(X)` acts trivially. -/
theorem weightSpace_corestrict_eq_top (E : FGComoduleCat.{u, y, w} R B) :
    weightSpace ((corestrict i.toCoalgHom).obj E) π.toCoalgHom 1 = ⊤ := by
  classical
  have hE := weightSpace_corestrict (V := E) i.toCoalgHom π.toCoalgHom 1
  have hπ : π.toCoalgHom.comp i.toCoalgHom = ((Bialgebra.unitBialgHom R (MonoidAlgebra R X)).comp
      (Bialgebra.counitBialgHom R B)).toCoalgHom := congrArg BialgHom.toCoalgHom h.comp_eq
  rw [hπ, weightSpace_unitBialgHom_comp_counitBialgHom, ite_eq_left rfl] at hE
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

variable [Module.Flat R C]

/-- **The functor of invariants**, which sends a representation `V` of `G` to the representation
`V^{D(X)}` of the quotient. It is the weight functor for the trivial weight, lifted along the fully
faithful restriction functor: see `invariantsCompCorestrictIso`. -/
noncomputable def invariants : FGComoduleCat.{u, v, w} R C ⥤ FGComoduleCat.{u, y, w} R B :=
  haveI := h.full_corestrict
  Functor.essImage.liftFunctor (weightFunctor π.toCoalgHom h.map_comul 1)
    (corestrict i.toCoalgHom) fun V ↦ h.exists_corestrict_iso _ (weightSpace_weightFunctor_obj V)

/-- As a representation of `G`, the representation `V^{D(X)}` is the weight subcomodule of `V` for
the trivial weight. -/
noncomputable def invariantsCompCorestrictIso :
    h.invariants ⋙ corestrict.{u, y, v, w} i.toCoalgHom ≅
      weightFunctor π.toCoalgHom h.map_comul 1 :=
  haveI := h.full_corestrict
  Functor.essImage.liftFunctorCompIso _ _ _

/-- The weight functor for the trivial weight is the identity on representations of the
quotient. -/
noncomputable def corestrictCompWeightFunctorIso :
    corestrict.{u, y, v, w} i.toCoalgHom ⋙ weightFunctor π.toCoalgHom h.map_comul 1 ≅
      corestrict i.toCoalgHom :=
  haveI (E : FGComoduleCat.{u, y, w} R B) : IsIso ((Functor.whiskerLeft (corestrict i.toCoalgHom)
      (weightFunctorι π.toCoalgHom h.map_comul 1)).app E) := by
    let f := (weightFunctorι π.toCoalgHom h.map_comul 1).app ((corestrict i.toCoalgHom).obj E)
    have hf : Function.Bijective f := ⟨weightFunctorι_app_injective, fun v ↦
      mem_range_weightFunctorι_app.mpr (h.weightSpace_corestrict_eq_top E ▸ Submodule.mem_top)⟩
    have := (isoOfBijective f.hom hf).isIso_hom
    rwa [isoOfBijective_hom] at this
  haveI := NatIso.isIso_of_isIso_app (Functor.whiskerLeft (corestrict.{u, y, v, w} i.toCoalgHom)
      (weightFunctorι π.toCoalgHom h.map_comul 1))
  asIso (Functor.whiskerLeft (corestrict i.toCoalgHom) (weightFunctorι π.toCoalgHom h.map_comul 1))
    ≪≫ Functor.rightUnitor _

/-- The comparison `corestrictCompWeightFunctorIso` is the inclusion of the weight subcomodule. -/
@[simp]
theorem corestrictCompWeightFunctorIso_hom_app (E : FGComoduleCat.{u, y, w} R B) :
    h.corestrictCompWeightFunctorIso.hom.app E =
      (weightFunctorι π.toCoalgHom h.map_comul 1).app ((corestrict i.toCoalgHom).obj E) :=
  Category.comp_id _

/-- The functor of invariants is left inverse to restriction along `G → Q`. -/
noncomputable def corestrictCompInvariantsIso :
    corestrict.{u, y, v, w} i.toCoalgHom ⋙ h.invariants ≅ 𝟭 _ :=
  haveI := h.full_corestrict
  Functor.fullyFaithfulCancelRight (corestrict i.toCoalgHom) <|
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ h.invariantsCompCorestrictIso ≪≫
      h.corestrictCompWeightFunctorIso ≪≫ (Functor.leftUnitor _).symm

end IsCentralQuotient

end TauCeti.DiagonalizableGroup
