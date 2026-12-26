/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.SplitExtension.NormalLift
public import TauCeti.Algebra.AlgebraicGroup.Representation.Power.Inflation
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Symmetric
public import TauCeti.CategoryTheory.Monoidal.Functor.RepresentingPoint
import TauCeti.Algebra.Coalgebra.Comodule.Finite.SumOfUnits

/-!
# The regular representation of a finite quotient

Let `G` be an affine group over `R` with a normal subgroup `N` and a homomorphism to the constant
group of a finite group `Q`; on coordinate rings these are maps `n` and `p`. Then `G` acts on the
group algebra `R[Q]`. This file studies the element `1` of `R[Q]` as a morphism `𝟙 ⟶ R[Q]` of
representations of `N`. It exists if `N` has the image `1` in `Q`.

If `G` is a split extension of `Q` by `N` and `p` is the coordinate map of `n * y ↦ y`, this
morphism represents the `N`-equivariant maps between representations of `G`. The file
`TauCeti/Algebra/AlgebraicGroup/Representation/Power/Excursion.lean` uses this for the excursion
operators. The representations of `G` are here those of its first power.

## Main definitions

* `CommHopfAlgCat.repRestrictProjective`: the restriction of the representations of `G` to `N`.
* `TauCeti.ConstantGroup.regularRep`: the left regular representation of the finite group `Q`.
* `TauCeti.ConstantGroup.regularRepPoint`: the element `1` of `R[Q]`, as a morphism.

## Main results

* `TauCeti.ConstantGroup.IsSplitExtension.isRepresentingPoint_regularRepPoint`: each `N`-equivariant
  map `V ⟶ U` comes from exactly one `G`-equivariant map `V ⊗ R[Q] ⟶ U`.
* `TauCeti.ConstantGroup.isCentralPoint_regularRepPoint`: the element `1` is compatible with the
  counit and the comultiplication of `R[Q]` and with the symmetry.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Section VIII.4](https://arxiv.org/abs/2102.13459), for the application; the lemmas are not there
-/

public section

open CategoryTheory MonoidalCategory CommHopfAlgCat WithConv TauCeti
open TauCeti.FGComoduleCat TauCeti.ConstantGroup Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped TensorProduct MonoidAlgebra

universe u

/-! ### The restriction to a normal subgroup -/

namespace CommHopfAlgCat

variable {R : Type u} [CommRing R] {H N : CommHopfAlgCat.{u} R} (n : H ⟶ N)

/-- The restriction of the representations of the first power of `G` to a subgroup `N`, given by the
map `n : H ⟶ N` of coordinate Hopf algebras. -/
-- Exposed: the statements on `repRestrictProjective` use that it does not change the modules.
@[expose]
noncomputable def repRestrictProjective :
    PowerRep R H Unit ⥤ (isProjective.{u, u, u} R N).FullSubcategory :=
  CoalgHom.corestrictProjective (iteratedTensorProductDesc R _ fun _ : Unit ↦ n).hom.toCoalgHom

/-- The restriction to a subgroup is a monoidal functor. -/
noncomputable instance : (repRestrictProjective n).Monoidal :=
  inferInstanceAs (CoalgHom.corestrictProjective.{u, u, u, u}
    (iteratedTensorProductDesc R _ fun _ : Unit ↦ n).hom.toCoalgHom).Monoidal

/-- The restriction to a subgroup is additive. -/
instance : (repRestrictProjective n).Additive where
  map_add := isProjective_hom_ext rfl

/-- The restriction to a subgroup is linear. -/
instance : (repRestrictProjective n).Linear R where
  map_smul _ _ := isProjective_hom_ext rfl

/-- The restriction to a subgroup does not change the linear map under a morphism. -/
@[simp]
theorem repRestrictProjective_map_toLinearMap {V U : PowerRep R H Unit} (f : V ⟶ U) :
    ((repRestrictProjective n).map f).hom.hom.toLinearMap = f.hom.hom.toLinearMap :=
  (rfl)

/-- The unit map of the restriction to a subgroup is the identity on `R`. -/
-- Not `simp`, like the next three lemmas: `simp` first rewrites the application of `toLinearMap`.
theorem repRestrictProjective_ε_apply (r : R) :
    (ε (repRestrictProjective n)).hom.hom.toLinearMap r = r :=
  BialgHom.corestrictProjective_ε_apply (iteratedTensorProductDesc R _ fun _ : Unit ↦ n).hom r

/-- The inverse unit map of the restriction to a subgroup is the identity on `R`. -/
theorem repRestrictProjective_η_apply (r : R) :
    (η (repRestrictProjective n)).hom.hom.toLinearMap r = r :=
  BialgHom.corestrictProjective_η_apply (iteratedTensorProductDesc R _ fun _ : Unit ↦ n).hom r

variable (V W : PowerRep R H Unit) (x : V.obj ⊗[R] W.obj)

/-- The tensor map of the restriction to a subgroup is the identity on the tensor product. -/
theorem repRestrictProjective_μ_apply :
    (μ (repRestrictProjective n) V W).hom.hom.toLinearMap x = x :=
  BialgHom.corestrictProjective_μ_apply (iteratedTensorProductDesc R _ fun _ : Unit ↦ n).hom V W x

/-- The inverse tensor map of the restriction to a subgroup is the identity. -/
theorem repRestrictProjective_δ_apply :
    (δ (repRestrictProjective n) V W).hom.hom.toLinearMap x = x :=
  BialgHom.corestrictProjective_δ_apply (iteratedTensorProductDesc R _ fun _ : Unit ↦ n).hom V W x

/-- The restriction of the representations of `G^I` to the subgroup `N` of the diagonal. -/
-- Reducible, because instance search must find the monoidal structure of the composite.
noncomputable abbrev repDiagonalRestrictProjective (I : Type) [Finite I] :
    PowerRep R H I ⥤ (isProjective.{u, u, u} R N).FullSubcategory :=
  repPullbackProjective R H (fun _ : I ↦ ()) ⋙ repRestrictProjective n

end CommHopfAlgCat

namespace TauCeti

/-! ### The regular representation of the finite group -/

namespace ConstantGroup

variable (R : Type u) [CommRing R] (Q : Type u) [Group Q] [Finite Q]

/-- The coaction of the first power of the constant group on the group algebra of `Q`, for the left
regular representation. -/
-- Exposed: the statements on `regularRep` use the module `R[Q]` of this representation.
@[expose, instance_reducible]
noncomputable def regularComodule :
    Comodule R (tensorPower R (.of R (coordinateRing R Q)) Unit) R[Q] :=
  letI := Fintype.ofFinite Q
  letI := representationComodule R (Representation.leftRegular R Q)
  Comodule.Corestrict (R := R) (M := R[Q])
    (includeFactor R (fun _ : Unit ↦ .of R (coordinateRing R Q)) ()).hom.toCoalgHom

/-- The left regular representation of a finite group `Q`, on the group algebra, as a
representation of the first power of the constant group of `Q`. -/
-- Exposed: the statements on `regularRep` use the module `R[Q]` of this representation.
@[expose]
noncomputable def regularRep : PowerRep R (.of R (coordinateRing R Q)) Unit :=
  letI := regularComodule R Q
  ⟨FGComoduleCat.of (R := R) (C := tensorPower R (.of R (coordinateRing R Q)) Unit) R[Q],
    (isProjective_iff _).mpr inferInstance⟩

/-- The coaction on the regular representation comes from the left regular representation of `Q`. -/
theorem isRegularCoaction_regularComodule :
    letI := regularComodule R Q
    IsRegularCoaction (includeFactor R (fun _ : Unit ↦ .of R (coordinateRing R Q)) ()).hom := by
  let := Fintype.ofFinite Q
  let := representationComodule R (Representation.leftRegular R Q)
  exact (isRegularCoaction_leftRegular R Q).corestrict
    (includeFactor R (fun _ : Unit ↦ .of R (coordinateRing R Q)) ()).hom

/-- The element `x` of the group `Q`, as an element of the regular representation. -/
-- Exposed: other files use that this and `inflatedRegularRepSingle` are the same element of `R[Q]`.
@[expose]
noncomputable def regularRepSingle (x : Q) : (regularRep R Q).obj :=
  (MonoidAlgebra.single x (1 : R) : R[Q])

variable {R Q} in
/-- The morphism from the regular representation that a linear map `a` on the group algebra gives,
if `a` respects the coaction on the elements of the group. -/
private noncomputable def regularRepDesc (M : PowerRep R (.of R (coordinateRing R Q)) Unit)
    (a : R[Q] →ₗ[R] M.obj) (ha : letI := regularComodule R Q
      ∀ x : Q, a.rTensor _ (Comodule.coact (R := R)
          (C := tensorPower R (.of R (coordinateRing R Q)) Unit) (MonoidAlgebra.single x (1 : R))) =
        Comodule.coact (R := R) (C := tensorPower R (.of R (coordinateRing R Q)) Unit)
          (a (MonoidAlgebra.single x (1 : R)))) : regularRep R Q ⟶ M :=
  letI := regularComodule R Q
  ObjectProperty.homMk (FGComoduleCat.ofHom
    ⟨a, MonoidAlgebra.lhom_ext' fun x ↦ LinearMap.ext_ring (ha x)⟩)

/-- The counit of the group algebra, as a morphism from the regular representation. -/
noncomputable def regularRepCounit : regularRep R Q ⟶ 𝟙_ _ :=
  regularRepDesc (𝟙_ _) (Coalgebra.counit (R := R) (A := R[Q])) fun x ↦ by
    let := regularComodule R Q
    let : Comodule R (tensorPower R (.of R (coordinateRing R Q)) Unit) R := Comodule.trivial
    refine ((isRegularCoaction_regularComodule R Q).rTensor_counit_coact_single x).trans ?_
    exact (Comodule.trivial_coact_apply (1 : R)).symm.trans
      (congrArg (fun r : R ↦ Comodule.coact (R := R) r)
        (MonoidAlgebra.isGroupLikeElem_single_one x).counit_eq_one).symm

/-- The comultiplication of the group algebra, as a morphism from the regular representation. -/
noncomputable def regularRepComul : regularRep R Q ⟶ regularRep R Q ⊗ regularRep R Q :=
  regularRepDesc (_ ⊗ _) (Coalgebra.comul (R := R) (A := R[Q])) fun x ↦ by
    let := regularComodule R Q
    let := Comodule.tensor R (tensorPower R (.of R (coordinateRing R Q)) Unit) R[Q] R[Q]
    refine ((isRegularCoaction_regularComodule R Q).rTensor_comul_coact_single x).trans ?_
    refine Eq.trans ?_ (congrArg (fun y : R[Q] ⊗[R] R[Q] ↦ Comodule.coact (R := R)
      (C := tensorPower R (.of R (coordinateRing R Q)) Unit) y)
        (MonoidAlgebra.isGroupLikeElem_single_one x).comul_eq_tmul_self).symm
    rw [Comodule.tensor_coact, Comodule.tensorCoact_tmul]

/-- The counit sends each element of the group to `1`. -/
-- The map unfolds to the counit of `R[Q]`. Not `simp`: `simp` first rewrites `toLinearMap`.
theorem regularRepCounit_apply (x : Q) :
    (regularRepCounit R Q).hom.hom.toLinearMap (regularRepSingle R Q x) = (1 : R) :=
  (MonoidAlgebra.isGroupLikeElem_single_one (R := R) (A := R) x).counit_eq_one

/-- The comultiplication sends an element `x` of the group to `x ⊗ x`. -/
-- The map unfolds to the comultiplication of `R[Q]`. Not `simp` for the same reason.
theorem regularRepComul_apply (x : Q) :
    (regularRepComul R Q).hom.hom.toLinearMap (regularRepSingle R Q x) =
      regularRepSingle R Q x ⊗ₜ[R] regularRepSingle R Q x :=
  (MonoidAlgebra.isGroupLikeElem_single_one (R := R) (A := R) x).comul_eq_tmul_self

variable {R Q}

/-- The coaction of a representation of the first power of the constant group is the sum over the
elements of `Q`, for an action of `Q` on the module. -/
private theorem exists_coact_eq_sum [Fintype Q]
    (M : PowerRep R (.of R (coordinateRing R Q)) Unit) :
    ∃ P : Q →* Module.End R M.obj, ∀ v : M.obj,
      Comodule.coact (R := R) (C := tensorPower R (.of R (coordinateRing R Q)) Unit) v =
        ∑ g, P g v ⊗ₜ[R] (includeFactor R (fun _ : Unit ↦ .of R (coordinateRing R Q)) ()).hom
          (delta R Q g) := by
  let i := (includeFactor R (fun _ : Unit ↦ .of R (coordinateRing R Q)) ()).hom
  let d := (iteratedTensorProductDesc R (fun _ : Unit ↦ .of R (coordinateRing R Q))
    fun _ : Unit ↦ 𝟙 (_root_.CommHopfAlgCat.of R (coordinateRing R Q))).hom
  have hid : i.comp d = BialgHom.id R _ :=
    congrArg CommHopfAlgCat.Hom.hom (iteratedTensorProductDesc_id_comp_includeFactor R _)
  let : Comodule R (coordinateRing R Q) M.obj := Comodule.Corestrict (R := R) d.toCoalgHom
  let P := (Comodule.basePointsRepresentation (H := coordinateRing R Q) M.obj).comp (toPoints R Q)
  refine ⟨P, fun v ↦ ?_⟩
  have h1 : Comodule.coact (R := R) (C := coordinateRing R Q) v = ∑ g, P g v ⊗ₜ[R] delta R Q g :=
    (congrArg (fun c : Comodule R (coordinateRing R Q) M.obj ↦ c.coact v)
      (representationComodule_basePointsRepresentation R Q M.obj)).symm.trans
        (representationComodule_coact_apply R P v)
  have h2 : i.toCoalgHom.toLinearMap.lTensor M.obj (d.toCoalgHom.toLinearMap.lTensor M.obj
      (Comodule.coact (R := R) (C := tensorPower R (.of R (coordinateRing R Q)) Unit) v)) =
        Comodule.coact v := by
    rw [← LinearMap.lTensor_comp_apply]
    have h3 : i.toCoalgHom.toLinearMap ∘ₗ d.toCoalgHom.toLinearMap = LinearMap.id :=
      LinearMap.ext fun x ↦ DFunLike.congr_fun hid x
    rw [h3, LinearMap.lTensor_id, LinearMap.id_apply]
  refine h2.symm.trans ((congrArg _ h1).trans ?_)
  rw [map_sum]
  exact Finset.sum_congr rfl fun g _ ↦ LinearMap.lTensor_tmul _ _ _ _

/-- For each element `m` of a representation of `Q` there is a morphism from the regular
representation that sends the element `1` of the group to `m`. -/
theorem exists_regularRep_hom (M : PowerRep R (.of R (coordinateRing R Q)) Unit) (m : M.obj) :
    ∃ f : regularRep R Q ⟶ M, f.hom.hom.toLinearMap (regularRepSingle R Q 1) = m := by
  let := Fintype.ofFinite Q
  let := regularComodule R Q
  obtain ⟨P, hP⟩ := exists_coact_eq_sum M
  let a : R[Q] →ₗ[R] M.obj := ((Representation.leftRegularMapEquiv P).symm m).toLinearMap
  have ha (x : Q) : a (MonoidAlgebra.single x 1) = P x m :=
    Representation.leftRegularMapEquiv_symm_single P x m
  refine ⟨regularRepDesc M a fun x ↦ ?_, (ha 1).trans (by rw [map_one, one_apply_eq_self])⟩
  rw [ha, hP, (isRegularCoaction_regularComodule R Q).coact_single, map_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [LinearMap.rTensor_tmul, ha, map_mul, mul_apply_eq_comp]

/-! ### The regular representation as a representation of the extension -/

variable {H N : CommHopfAlgCat.{u} R}

/-- The left regular representation of `Q`, as a representation of `G`. -/
-- An abbreviation, because the lemmas on `repInflateProjective` must apply to it.
noncomputable abbrev inflatedRegularRep (p : .of R (coordinateRing R Q) ⟶ H) : PowerRep R H Unit :=
  (repInflateProjective R p Unit).obj (regularRep R Q)

/-- The element `x` of the group `Q`, as an element of the regular representation of `Q` on which
`G` acts. -/
-- Exposed for the same reason as `regularRepSingle`.
@[expose]
noncomputable def inflatedRegularRepSingle (p : .of R (coordinateRing R Q) ⟶ H) (x : Q) :
    (inflatedRegularRep p).obj :=
  (MonoidAlgebra.single x (1 : R) : R[Q])

/-- The counit of the regular representation, as a morphism of representations of `G`. -/
-- Exposed, like the next definition: the excursion operators use that it is this composite.
@[expose]
noncomputable def inflatedRegularRepCounit (p : .of R (coordinateRing R Q) ⟶ H) :
    inflatedRegularRep p ⟶ 𝟙_ _ :=
  (repInflateProjective R p Unit).map (regularRepCounit R Q) ≫ η (repInflateProjective R p Unit)

/-- The comultiplication of the regular representation, as a morphism of representations of `G`. -/
-- Exposed for the same reason as the counit.
@[expose]
noncomputable def inflatedRegularRepComul (p : .of R (coordinateRing R Q) ⟶ H) :
    inflatedRegularRep p ⟶ inflatedRegularRep p ⊗ inflatedRegularRep p :=
  (repInflateProjective R p Unit).map (regularRepComul R Q) ≫ δ (repInflateProjective R p Unit) _ _

/-- The counit of the inflated regular representation is the counit of the group algebra. -/
theorem inflatedRegularRepCounit_toLinearMap (p : .of R (coordinateRing R Q) ⟶ H) :
    (inflatedRegularRepCounit p).hom.hom.toLinearMap =
      (Coalgebra.counit (R := R) (A := R[Q]) : R[Q] →ₗ[R] R) := by
  rw [inflatedRegularRepCounit]
  refine (FGComoduleCat.toLinearMap_comp _ _).trans ?_
  rw [repInflateProjective_η_hom, corestrict_η_toLinearMap]
  rfl -- the linear map of `regularRepCounit R Q` is the counit by definition

/-- The comultiplication of the inflated regular representation is that of the group algebra. -/
theorem inflatedRegularRepComul_toLinearMap (p : .of R (coordinateRing R Q) ⟶ H) :
    (inflatedRegularRepComul p).hom.hom.toLinearMap =
      (Coalgebra.comul (R := R) (A := R[Q]) : R[Q] →ₗ[R] R[Q] ⊗[R] R[Q]) := by
  rw [inflatedRegularRepComul]
  refine (FGComoduleCat.toLinearMap_comp _ _).trans ?_
  rw [repInflateProjective_δ_hom, corestrict_δ_toLinearMap]
  rfl -- the linear map of `regularRepComul R Q` is the comultiplication by definition

/-- The coaction of `G` on the group algebra of `Q`, for the inflation of the left regular
representation along the homomorphism from `G` to the constant group of `Q`. -/
@[instance_reducible]
private noncomputable def inflatedRegularComodule (p : .of R (coordinateRing R Q) ⟶ H) :
    Comodule R (tensorPower R H Unit) R[Q] :=
  letI := regularComodule R Q
  Comodule.Corestrict (R := R) (M := R[Q])
    (iteratedTensorProductMap R fun _ : Unit ↦ p).hom.toCoalgHom

/-- The coaction `inflatedRegularComodule` comes from the left regular representation of `Q`. -/
private theorem isRegularCoaction_inflatedRegularComodule (p : .of R (coordinateRing R Q) ⟶ H) :
    letI := inflatedRegularComodule p
    IsRegularCoaction (p ≫ includeFactor R (fun _ : Unit ↦ H) ()).hom := by
  let := regularComodule R Q
  rw [← includeFactor_iteratedTensorProductMap R (fun _ : Unit ↦ p) ()]
  exact (isRegularCoaction_regularComodule R Q).corestrict
    (iteratedTensorProductMap R fun _ : Unit ↦ p).hom

variable {n : H ⟶ N} {p : .of R (coordinateRing R Q) ⟶ H} {s : Q →* WithConv (H →ₐ[R] R)}
  {ρ : Representation R Q N} (h : IsSplitExtension n.hom s ρ)
  (hp : ∀ y x, n.hom.restrictMulRight (s y) (p.hom x) = algebraMap R N (eval R Q y x))
  (hn : ∀ x, n.hom (p.hom x) = algebraMap R N (eval R Q 1 x))

private theorem desc_includeFactor_apply {K : CommHopfAlgCat.{u} R} (m : H ⟶ K) (x : H) :
    (iteratedTensorProductDesc R _ fun _ : Unit ↦ m).hom
      ((includeFactor R (fun _ : Unit ↦ H) ()).hom x) = m.hom x :=
  DFunLike.congr_fun (congrArg CommHopfAlgCat.Hom.hom
    (includeFactor_iteratedTensorProductDesc R (fun _ : Unit ↦ H) (fun _ ↦ m) ())) x

private theorem iteratedTensorProductDesc_unit : (iteratedTensorProductDesc R _ fun _ : Unit ↦ n) =
    (iteratedTensorProductDesc R _ fun _ : Unit ↦ 𝟙 H) ≫ n :=
  iteratedTensorProduct_hom_ext R _ fun _ ↦ by
    rw [includeFactor_iteratedTensorProductDesc, includeFactor_iteratedTensorProductDesc_assoc,
      Category.id_comp]

omit [Finite Q] in
include h in
/-- The first power of a split extension is a split extension. -/
theorem IsSplitExtension.tensorPower_unit :
    IsSplitExtension (iteratedTensorProductDesc R _ fun _ : Unit ↦ n).hom
      ((BialgHom.mapDomain (iteratedTensorProductDesc R _ fun _ : Unit ↦ 𝟙 H).hom).comp s) ρ := by
  have h2 := congrArg CommHopfAlgCat.Hom.hom (iteratedTensorProductDesc_id_comp_includeFactor R H)
  rw [iteratedTensorProductDesc_unit (n := n)]
  exact h.comp_of_bijective (Function.bijective_iff_has_inverse.mpr
    ⟨(includeFactor R (fun _ : Unit ↦ H) ()).hom, DFunLike.congr_fun h2,
      desc_includeFactor_apply (𝟙 H)⟩)

/-- The element `1` of the group algebra of `Q`, as a morphism from the unit to the restriction of
the regular representation of `Q` to `N`. The hypothesis `hn` says that `N` has the image `1` in
`Q`. -/
noncomputable def regularRepPoint : 𝟙_ _ ⟶ (repRestrictProjective n).obj (inflatedRegularRep p) :=
  ObjectProperty.homMk <| FGComoduleCat.ofFixed FGComoduleCat.fixedSubcomodule_tensorUnit_eq_top
    (LinearMap.toSpanSingleton R R[Q] (MonoidAlgebra.single 1 1)) fun r ↦ by
      refine SMulMemClass.smul_mem (s := Comodule.fixedSubcomodule R N
        ((repRestrictProjective n).obj (inflatedRegularRep p)).obj) r ?_
      let := inflatedRegularComodule p
      have h1 := (isRegularCoaction_inflatedRegularComodule p).lTensor_coact_single
        (g := ((iteratedTensorProductDesc R _ fun _ : Unit ↦ n).hom : _ →ₐ[R] N)) (y := 1)
          (fun x ↦ (desc_includeFactor_apply n (p.hom x)).trans (hn x)) 1
      rw [one_mul] at h1
      exact Comodule.mem_fixedSubcomodule.mpr h1

/-- The morphism `regularRepPoint` sends `1` to the element `1` of the group. -/
-- Not `simp`: `simp` first rewrites the application of `toLinearMap`.
theorem regularRepPoint_one :
    (regularRepPoint hn).hom.hom.toLinearMap (1 : R) = inflatedRegularRepSingle p 1 :=
  (LinearMap.congr_fun (FGComoduleCat.ofFixed_hom_toLinearMap _ _ _) _).trans
    (LinearMap.toSpanSingleton_apply_one R R[Q] _)

/-- The insertion of `regularRepPoint` sends `v` to `v ⊗ 1`. -/
theorem tensorPoint_regularRepPoint_apply (V : PowerRep R H Unit) (v : V.obj) :
    ((repRestrictProjective n).tensorPoint V (regularRepPoint hn)).hom.hom.toLinearMap v =
      v ⊗ₜ[R] inflatedRegularRepSingle p 1 := by
  rw [Functor.tensorPoint_def]
  exact (repRestrictProjective_μ_apply n V _ _).trans <| (congrArg
    ((repRestrictProjective n).obj V ◁ regularRepPoint hn).hom.hom.toLinearMap
      (rightUnitor_inv_apply (M := ((repRestrictProjective n).obj V).obj) v)).trans
        (congrArg (v ⊗ₜ[R] ·) (regularRepPoint_one hn))

include h in
/-- Each `N`-equivariant map `V ⟶ U` comes from exactly one `G`-equivariant map from the tensor
product of `V` and the regular representation of `Q`. -/
theorem IsSplitExtension.isRepresentingPoint_regularRepPoint :
    (repRestrictProjective n).IsRepresentingPoint
      (regularRepPoint (apply_eq_eval_one hp)) := by
  refine ⟨fun {V U} a ↦ ?_⟩
  let := inflatedRegularComodule p
  have hC := isRegularCoaction_inflatedRegularComodule p
  have hn := apply_eq_eval_one hp
  have hs (y : Q) (x : coordinateRing R Q) :
      ((BialgHom.mapDomain (iteratedTensorProductDesc R _ fun _ : Unit ↦ 𝟙 H).hom).comp s y).ofConv
        ((p ≫ includeFactor R (fun _ : Unit ↦ H) ()).hom x) = eval R Q y x :=
    (BialgHom.mapDomain_apply_apply _ (s y) _).trans <| (congrArg (s y).ofConv
      (desc_includeFactor_apply (𝟙 H) (p.hom x))).trans (ofConv_apply_eq_eval hp y x)
  let a₀ : V.obj →ₗ[R] U.obj := a.hom.hom.toLinearMap
  have hb (b : V ⊗ inflatedRegularRep p ⟶ U) (v : V.obj) :
      ((repRestrictProjective n).tensorPoint V (regularRepPoint hn) ≫
        (repRestrictProjective n).map b).hom.hom.toLinearMap v =
          b.hom.hom.toLinearMap (v ⊗ₜ[R] inflatedRegularRepSingle p 1) :=
    congrArg b.hom.hom.toLinearMap (tensorPoint_regularRepPoint_apply hn V v)
  let := Comodule.tensor R (tensorPower R H Unit) V.obj (inflatedRegularRep p).obj
  refine ⟨ObjectProperty.homMk (FGComoduleCat.ofHom ⟨normalLift _ a₀,
    h.tensorPower_unit.normalLift_map_coact hs hC
      (fun x ↦ (desc_includeFactor_apply n (p.hom x)).trans (hn x)) a.hom.hom.map_coact⟩), ?_,
        fun b h' ↦ ?_⟩
  · refine isProjective_hom_ext (LinearMap.ext fun v ↦ (hb _ v).trans ?_)
    refine (normalLift_tmul_single a₀ v (1 : Q)).trans ?_
    simp only [inv_one, map_one]
    rfl -- `1` in the ring of endomorphisms is the identity map
  · refine isProjective_hom_ext ((eq_normalLift hs hC b.hom.hom).trans ?_)
    refine congrArg (normalLift _) (LinearMap.ext fun v ↦ (hb b v).symm.trans ?_)
    exact LinearMap.congr_fun (congrArg (fun g ↦ g.hom.hom.toLinearMap) h') v

/-- The element `1` of the group algebra is compatible with the counit, the comultiplication and
the symmetry. -/
theorem isCentralPoint_regularRepPoint : (repRestrictProjective n).IsCentralPoint
    (inflatedRegularRepCounit p) (inflatedRegularRepComul p) (regularRepPoint hn) where
  comp_counit := by
    have h1 := MonoidAlgebra.isGroupLikeElem_single_one (R := R) (A := R) (1 : Q)
    refine isProjective_hom_ext (LinearMap.ext_ring ?_)
    refine Eq.trans ?_ (repRestrictProjective_ε_apply n 1).symm
    exact (congrArg (inflatedRegularRepCounit p).hom.hom.toLinearMap (regularRepPoint_one hn)).trans
      ((LinearMap.congr_fun (inflatedRegularRepCounit_toLinearMap p) _).trans h1.counit_eq_one)
  comp_comul := by
    have h1 := MonoidAlgebra.isGroupLikeElem_single_one (R := R) (A := R) (1 : Q)
    refine isProjective_hom_ext (LinearMap.ext_ring ?_)
    refine (congrArg (inflatedRegularRepComul p).hom.hom.toLinearMap
      (regularRepPoint_one hn)).trans ?_
    refine ((LinearMap.congr_fun (inflatedRegularRepComul_toLinearMap p) _).trans
      h1.comul_eq_tmul_self).trans ?_
    refine Eq.trans ?_ (repRestrictProjective_μ_apply n _ _ _).symm
    refine Eq.trans ?_ (congrArg (regularRepPoint hn ⊗ₘ regularRepPoint hn).hom.hom.toLinearMap
      (FGComoduleCat.leftUnitor_inv_apply
        (M := (𝟙_ (FGComoduleCat.isProjective.{u, u, u} R N).FullSubcategory).obj) 1)).symm
    exact congrArg₂ (· ⊗ₜ[R] ·) (regularRepPoint_one hn).symm (regularRepPoint_one hn).symm
  comp_braiding Z := by
    refine isProjective_hom_ext (LinearMap.ext fun z ↦ ?_)
    refine Eq.trans ?_ (tensorPoint_regularRepPoint_apply hn Z z).symm
    refine Eq.trans (congrArg (β_ (inflatedRegularRep p) Z).hom.hom.hom.toLinearMap
      ((repRestrictProjective_μ_apply n _ _ _).trans
        (?_ : _ = inflatedRegularRepSingle p 1 ⊗ₜ[R] z))) ?_
    · exact (congrArg (regularRepPoint hn ▷ (repRestrictProjective n).obj Z).hom.hom.toLinearMap
        (leftUnitor_inv_apply (M := ((repRestrictProjective n).obj Z).obj) z)).trans
          (congrArg (· ⊗ₜ[R] z) (regularRepPoint_one hn))
    · exact FGComoduleCat.braiding_hom_apply _ _

/-! ### Representations of the finite quotient -/

variable {I : Type} [Finite I]

/-- A morphism `f` from the regular representation of `Q` to `M` gives an `N`-equivariant map from
the unit to `M`. It sends `1` to the value of `f` at the element `1` of the group. -/
theorem regularRepPoint_comp_apply_one (M : PowerRep R (.of R (coordinateRing R Q)) I)
    (f : regularRep R Q ⟶ (repPullbackProjective R _ (fun _ : I ↦ ())).obj M) :
    (regularRepPoint hn ≫ (repRestrictProjective n).map ((repInflateProjective R p Unit).map f ≫
      (repInflateProjectivePullbackIso R p (fun _ : I ↦ ())).hom.app M)).hom.hom.toLinearMap
        (1 : R) = f.hom.hom.toLinearMap (regularRepSingle R Q 1) := by
  refine (congrArg ((repInflateProjective R p Unit).map f ≫ (repInflateProjectivePullbackIso R p
    (fun _ : I ↦ ())).hom.app M).hom.hom.toLinearMap (regularRepPoint_one hn)).trans ?_
  have h1 : ((repInflateProjective R p Unit).map f ≫ (repInflateProjectivePullbackIso R p
      (fun _ : I ↦ ())).hom.app M).hom.hom.toLinearMap = f.hom.hom.toLinearMap := by
    refine (FGComoduleCat.toLinearMap_comp _ _).trans ?_
    rw [repInflateProjectivePullbackIso_hom_app_toLinearMap]
    rfl -- the inflation and the pullback do not change the linear map of `f`
  exact LinearMap.congr_fun h1 _

include hn in
/-- The group `N` acts trivially on a representation of `Q^I`: each element is the image of `1`
under a morphism from the unit. -/
theorem exists_apply_one_eq (M : PowerRep R (.of R (coordinateRing R Q)) I) (m : M.obj) :
    ∃ α : 𝟙_ _ ⟶ (repDiagonalRestrictProjective n I).obj ((repInflateProjective R p I).obj M),
      α.hom.hom.toLinearMap (1 : R) = m := by
  obtain ⟨f, hf⟩ :=
    exists_regularRep_hom ((repPullbackProjective R _ (fun _ : I ↦ ())).obj M) m
  exact ⟨_, (regularRepPoint_comp_apply_one hn M f).trans hf⟩

end ConstantGroup

end TauCeti
