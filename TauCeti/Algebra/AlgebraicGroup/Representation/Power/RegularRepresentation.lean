/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.SplitExtension.NormalLift
public import TauCeti.Algebra.AlgebraicGroup.Representation.Power.Inflation
public import TauCeti.Algebra.AlgebraicGroup.Representation.Power.Restriction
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

* `TauCeti.ConstantGroup.regularRep`: the left regular representation of the finite group `Q`.
* `TauCeti.ConstantGroup.regularRepHomEquiv`: its universal property, the evaluation at `1`.
* `TauCeti.ConstantGroup.regularRepPoint`: the element `1` of `R[Q]`, as a morphism.

## Main results

* `TauCeti.ConstantGroup.IsSplitExtension.isRepresentingPoint_regularRepPoint`: each `N`-equivariant
  map `V ⟶ U` comes from exactly one `G`-equivariant map `V ⊗ R[Q] ⟶ U`.
* `TauCeti.ConstantGroup.isCentralPoint_regularRepPoint`: the element `1` is compatible with the
  counit and the comultiplication of `R[Q]` and with the symmetry.
-/

public section

open CategoryTheory MonoidalCategory CommHopfAlgCat WithConv TauCeti
open TauCeti.FGComoduleCat TauCeti.ConstantGroup Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped TensorProduct MonoidAlgebra

universe u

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
noncomputable def regularRepSingle (x : Q) : (regularRep R Q).obj :=
  (MonoidAlgebra.single x (1 : R) : R[Q])

/-- The element `regularRepSingle R Q x` is the basis element `x` of the group algebra. -/
theorem regularRepSingle_def (x : Q) :
    regularRepSingle R Q x = (MonoidAlgebra.single x (1 : R) : R[Q]) :=
  (rfl)

variable {R Q} in
/-- A point of the first power of the constant group whose component is the element `x` of `Q` moves
the element `y` of the regular representation to `x * y`. -/
theorem basePointsRepresentation_regularRepSingle {x : Q}
    {g : WithConv (tensorPower R (.of R (coordinateRing R Q)) Unit →ₐ[R] R)}
    (hg : BialgHom.mapDomain
      (includeFactor R (fun _ : Unit ↦ .of R (coordinateRing R Q)) ()).hom g = toPoints R Q x)
    (y : Q) :
    Comodule.basePointsRepresentation (H := tensorPower R (.of R (coordinateRing R Q)) Unit)
      (regularRep R Q).obj g (regularRepSingle R Q y) = regularRepSingle R Q (x * y) := by
  let := Fintype.ofFinite Q
  let := representationComodule R (Representation.leftRegular R Q)
  refine (LinearMap.congr_fun (Comodule.basePointsRepresentation_corestrict (M := R[Q])
    (includeFactor R (fun _ : Unit ↦ .of R (coordinateRing R Q)) ()).hom g) _).trans ?_
  rw [hg]
  refine (basePointsRepresentation_toPoints R (Representation.leftRegular R Q) x _).trans ?_
  exact Representation.ofMulAction_single x y (1 : R)

variable {R Q}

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

private theorem exists_regularRep_hom (M : PowerRep R (.of R (coordinateRing R Q)) Unit)
    (m : M.obj) : ∃ f : regularRep R Q ⟶ M, f.hom.hom.toLinearMap (regularRepSingle R Q 1) = m := by
  let := Fintype.ofFinite Q
  let := regularComodule R Q
  obtain ⟨P, hP⟩ := exists_coact_eq_sum M
  let a : R[Q] →ₗ[R] M.obj := ((Representation.leftRegularMapEquiv P).symm m).toLinearMap
  have ha (x : Q) : a (MonoidAlgebra.single x 1) = P x m :=
    Representation.leftRegularMapEquiv_symm_single P x m
  have hx (x : Q) : a.rTensor _ (Comodule.coact (R := R)
      (C := tensorPower R (.of R (coordinateRing R Q)) Unit) (MonoidAlgebra.single x (1 : R))) =
        Comodule.coact (R := R) (C := tensorPower R (.of R (coordinateRing R Q)) Unit)
          (a (MonoidAlgebra.single x (1 : R))) := by
    rw [ha, hP, (isRegularCoaction_regularComodule R Q).coact_single, map_sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [LinearMap.rTensor_tmul, ha, map_mul, mul_apply_eq_comp]
  exact ⟨ObjectProperty.homMk (FGComoduleCat.ofHom
    ⟨a, MonoidAlgebra.lhom_ext' fun x ↦ LinearMap.ext_ring (hx x)⟩),
      (ha 1).trans (by rw [map_one, one_apply_eq_self])⟩

/-- Two morphisms from the regular representation are equal if they agree at the element `1` of the
group. -/
theorem regularRep_hom_ext {M : PowerRep R (.of R (coordinateRing R Q)) Unit}
    {f f' : regularRep R Q ⟶ M} (h : f.hom.hom.toLinearMap (regularRepSingle R Q 1) =
      f'.hom.hom.toLinearMap (regularRepSingle R Q 1)) : f = f' := by
  refine isProjective_hom_ext (MonoidAlgebra.lhom_ext' fun x ↦ LinearMap.ext_ring ?_)
  let g := (iteratedTensorProductPointsMulEquiv R (CommAlgCat.of R R)
    fun _ : Unit ↦ .of R (coordinateRing R Q)).symm fun _ ↦ toPoints R Q x
  have hx := basePointsRepresentation_regularRepSingle (R := R) (x := x) (g := g)
    (mapDomain_iteratedTensorProductPointsMulEquiv_symm R (CommAlgCat.of R R) _ _ ()) 1
  rw [mul_one] at hx
  have h1 (a : regularRep R Q ⟶ M) := (congrArg a.hom.hom.toLinearMap hx).symm.trans
    (a.hom.hom.map_basePointsRepresentation g (regularRepSingle R Q 1))
  exact (h1 f).trans ((congrArg (Comodule.basePointsRepresentation
    (H := tensorPower R (.of R (coordinateRing R Q)) Unit) M.obj g) h).trans (h1 f').symm)

/-- **The universal property of the regular representation**: the morphisms from it to `M` are the
elements of `M`, by the value at the element `1` of the group. -/
noncomputable def regularRepHomEquiv (M : PowerRep R (.of R (coordinateRing R Q)) Unit) :
    (regularRep R Q ⟶ M) ≃ M.obj :=
  .ofBijective (fun f ↦ f.hom.hom.toLinearMap (regularRepSingle R Q 1))
    ⟨fun _ _ h ↦ regularRep_hom_ext h, exists_regularRep_hom M⟩

variable {M : PowerRep R (.of R (coordinateRing R Q)) Unit}

/-- The equivalence `regularRepHomEquiv` is the evaluation at the element `1` of the group. -/
theorem regularRepHomEquiv_apply (f : regularRep R Q ⟶ M) :
    regularRepHomEquiv M f = f.hom.hom.toLinearMap (regularRepSingle R Q 1) :=
  (rfl)

/-- The morphism of the element `m` sends the element `1` of the group to `m`. -/
theorem regularRepHomEquiv_symm_apply_one (m : M.obj) :
    ((regularRepHomEquiv M).symm m).hom.hom.toLinearMap (regularRepSingle R Q 1) = m :=
  (regularRepHomEquiv M).apply_symm_apply m

variable (R Q) in
/-- The counit of the group algebra, as a morphism from the regular representation: it sends the
element `1` of the group to `1`. -/
noncomputable def regularRepCounit : regularRep R Q ⟶ 𝟙_ _ :=
  (regularRepHomEquiv (𝟙_ _)).symm (1 : R)

/-- The counit sends the element `1` of the group to `1`. -/
theorem regularRepCounit_apply_one :
    (regularRepCounit R Q).hom.hom.toLinearMap (regularRepSingle R Q 1) = (1 : R) :=
  regularRepHomEquiv_symm_apply_one (M := 𝟙_ _) (1 : R)

variable (R Q) in
/-- The comultiplication of the group algebra, as a morphism from the regular representation: it
sends the element `1` of the group to `1 ⊗ 1`. -/
noncomputable def regularRepComul : regularRep R Q ⟶ regularRep R Q ⊗ regularRep R Q :=
  (regularRepHomEquiv (regularRep R Q ⊗ regularRep R Q)).symm
    (regularRepSingle R Q 1 ⊗ₜ[R] regularRepSingle R Q 1)

/-- The comultiplication sends the element `1` of the group to `1 ⊗ 1`. -/
theorem regularRepComul_apply_one :
    (regularRepComul R Q).hom.hom.toLinearMap (regularRepSingle R Q 1) =
      regularRepSingle R Q 1 ⊗ₜ[R] regularRepSingle R Q 1 :=
  regularRepHomEquiv_symm_apply_one (M := regularRep R Q ⊗ regularRep R Q) _

/-! ### The regular representation as a representation of the extension -/

variable {H N : CommHopfAlgCat.{u} R}

/-- The left regular representation of `Q`, as a representation of `G`. -/
-- An abbreviation, because the lemmas on `repInflateProjective` must apply to it.
noncomputable abbrev inflatedRegularRep (p : .of R (coordinateRing R Q) ⟶ H) : PowerRep R H Unit :=
  (repInflateProjective R p Unit).obj (regularRep R Q)

/-- The element `x` of the group `Q`, as an element of the regular representation of `Q` on which
`G` acts. -/
noncomputable def inflatedRegularRepSingle (p : .of R (coordinateRing R Q) ⟶ H) (x : Q) :
    (inflatedRegularRep p).obj :=
  regularRepSingle R Q x

/-- The element `inflatedRegularRepSingle p x` is the basis element `x` of the group algebra. -/
theorem inflatedRegularRepSingle_def (p : .of R (coordinateRing R Q) ⟶ H) (x : Q) :
    inflatedRegularRepSingle p x = (MonoidAlgebra.single x (1 : R) : R[Q]) :=
  (rfl)

/-- The counit of the regular representation, as a morphism of representations of `G`. -/
noncomputable def inflatedRegularRepCounit (p : .of R (coordinateRing R Q) ⟶ H) :
    inflatedRegularRep p ⟶ 𝟙_ _ :=
  (repInflateProjective R p Unit).map (regularRepCounit R Q) ≫ η (repInflateProjective R p Unit)

/-- The counit is the inflation of `regularRepCounit`, with the unit map of the inflation. -/
theorem inflatedRegularRepCounit_def (p : .of R (coordinateRing R Q) ⟶ H) :
    inflatedRegularRepCounit p = (repInflateProjective R p Unit).map (regularRepCounit R Q) ≫
      η (repInflateProjective R p Unit) :=
  (rfl)

/-- The comultiplication of the regular representation, as a morphism of representations of `G`. -/
noncomputable def inflatedRegularRepComul (p : .of R (coordinateRing R Q) ⟶ H) :
    inflatedRegularRep p ⟶ inflatedRegularRep p ⊗ inflatedRegularRep p :=
  (repInflateProjective R p Unit).map (regularRepComul R Q) ≫ δ (repInflateProjective R p Unit) _ _

/-- The comultiplication is the inflation of `regularRepComul`, with the tensor map of the
inflation. -/
theorem inflatedRegularRepComul_def (p : .of R (coordinateRing R Q) ⟶ H) :
    inflatedRegularRepComul p = (repInflateProjective R p Unit).map (regularRepComul R Q) ≫
      δ (repInflateProjective R p Unit) _ _ :=
  (rfl)

@[instance_reducible]
private noncomputable def inflatedRegularComodule (p : .of R (coordinateRing R Q) ⟶ H) :
    Comodule R (tensorPower R H Unit) R[Q] :=
  letI := regularComodule R Q
  Comodule.Corestrict (R := R) (M := R[Q])
    (iteratedTensorProductMap R fun _ : Unit ↦ p).hom.toCoalgHom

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

omit [Finite Q] in
include h in
/-- The first power of a split extension is a split extension. -/
theorem IsSplitExtension.tensorPower_unit :
    IsSplitExtension (diagonalHom n Unit).hom
      ((BialgHom.mapDomain (diagonalHom (𝟙 H) Unit).hom).comp s) ρ := by
  have h1 : diagonalHom n Unit = diagonalHom (𝟙 H) Unit ≫ n := by
    simp only [diagonalHom_def, iteratedTensorProductDesc_comp, Category.id_comp]
  have h2 := congrArg CommHopfAlgCat.Hom.hom (iteratedTensorProductDesc_id_comp_includeFactor R H)
  rw [← diagonalHom_def] at h2
  rw [h1]
  exact h.comp_of_bijective (Function.bijective_iff_has_inverse.mpr
    ⟨(includeFactor R (fun _ : Unit ↦ H) ()).hom, DFunLike.congr_fun h2,
      diagonalHom_includeFactor_apply (𝟙 H) ()⟩)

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
        (g := ((diagonalHom n Unit).hom : _ →ₐ[R] N)) (y := 1)
          (fun x ↦ (diagonalHom_includeFactor_apply n () (p.hom x)).trans (hn x)) 1
      rw [one_mul] at h1
      exact Comodule.mem_fixedSubcomodule.mpr h1

/-- The morphism `regularRepPoint` sends `1` to the element `1` of the group. -/
-- Not `simp`: `simp` first rewrites the application of `toLinearMap`.
theorem regularRepPoint_apply_one :
    (regularRepPoint hn).hom.hom.toLinearMap (1 : R) = inflatedRegularRepSingle p 1 :=
  (LinearMap.congr_fun (FGComoduleCat.ofFixed_hom_toLinearMap _ _ _) _).trans
    (LinearMap.toSpanSingleton_apply_one R R[Q] _)

/-- If `f` has the value `α 1` at `1`, then `f` composed with `regularRepPoint` is `α`. -/
theorem regularRepPoint_comp_map {M : PowerRep R (.of R (coordinateRing R Q)) Unit}
    (f : regularRep R Q ⟶ M)
    (α : 𝟙_ _ ⟶ (repRestrictProjective n).obj ((repInflateProjective R p Unit).obj M))
    (hf : f.hom.hom.toLinearMap (regularRepSingle R Q 1) = α.hom.hom.toLinearMap (1 : R)) :
    regularRepPoint hn ≫ (repRestrictProjective n).map ((repInflateProjective R p Unit).map f) =
      α :=
  isProjective_hom_ext <| LinearMap.ext_ring <|
    (congrArg ((repInflateProjective R p Unit).map f).hom.hom.toLinearMap
      (regularRepPoint_apply_one hn)).trans hf

/-- The insertion of `regularRepPoint` sends `v` to `v ⊗ 1`. -/
theorem tensorPoint_regularRepPoint_apply (V : PowerRep R H Unit) (v : V.obj) :
    ((repRestrictProjective n).tensorPoint V (regularRepPoint hn)).hom.hom.toLinearMap v =
      v ⊗ₜ[R] inflatedRegularRepSingle p 1 := by
  rw [Functor.tensorPoint_def]
  exact (repRestrictProjective_μ_apply n V _ _).trans <| (congrArg
    ((repRestrictProjective n).obj V ◁ regularRepPoint hn).hom.hom.toLinearMap
      (rightUnitor_inv_apply (M := ((repRestrictProjective n).obj V).obj) v)).trans
        (congrArg (v ⊗ₜ[R] ·) (regularRepPoint_apply_one hn))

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
      ((BialgHom.mapDomain (diagonalHom (𝟙 H) Unit).hom).comp s y).ofConv
        ((p ≫ includeFactor R (fun _ : Unit ↦ H) ()).hom x) = eval R Q y x :=
    (BialgHom.mapDomain_apply_apply _ (s y) _).trans <| (congrArg (s y).ofConv
      (diagonalHom_includeFactor_apply (𝟙 H) () (p.hom x))).trans (ofConv_apply_eq_eval hp y x)
  let a₀ : V.obj →ₗ[R] U.obj := a.hom.hom.toLinearMap
  have hb (b : V ⊗ inflatedRegularRep p ⟶ U) (v : V.obj) :
      ((repRestrictProjective n).tensorPoint V (regularRepPoint hn) ≫
        (repRestrictProjective n).map b).hom.hom.toLinearMap v =
          b.hom.hom.toLinearMap (v ⊗ₜ[R] inflatedRegularRepSingle p 1) :=
    congrArg b.hom.hom.toLinearMap (tensorPoint_regularRepPoint_apply hn V v)
  let := Comodule.tensor R (tensorPower R H Unit) V.obj (inflatedRegularRep p).obj
  refine ⟨ObjectProperty.homMk (FGComoduleCat.ofHom ⟨normalLift _ a₀,
    h.tensorPower_unit.normalLift_map_coact hs hC
      (fun x ↦ (diagonalHom_includeFactor_apply n () (p.hom x)).trans (hn x))
        a.hom.hom.map_coact⟩), ?_, fun b h' ↦ ?_⟩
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
    refine isProjective_hom_ext (LinearMap.ext_ring ?_)
    refine Eq.trans ?_ (repRestrictProjective_ε_apply n 1).symm
    exact (congrArg (inflatedRegularRepCounit p).hom.hom.toLinearMap
      (regularRepPoint_apply_one hn)).trans ((repInflateProjective_η_apply R p
        ((regularRepCounit R Q).hom.hom.toLinearMap (regularRepSingle R Q 1))).trans
          regularRepCounit_apply_one)
  comp_comul := by
    refine isProjective_hom_ext (LinearMap.ext_ring ?_)
    refine (congrArg (inflatedRegularRepComul p).hom.hom.toLinearMap
      (regularRepPoint_apply_one hn)).trans (((repInflateProjective_δ_apply R p _ _
        ((regularRepComul R Q).hom.hom.toLinearMap (regularRepSingle R Q 1))).trans
          regularRepComul_apply_one).trans ?_)
    refine Eq.trans ?_ (repRestrictProjective_μ_apply n _ _ _).symm
    refine Eq.trans ?_ (congrArg (regularRepPoint hn ⊗ₘ regularRepPoint hn).hom.hom.toLinearMap
      (FGComoduleCat.leftUnitor_inv_apply
        (M := (𝟙_ (FGComoduleCat.isProjective.{u, u, u} R N).FullSubcategory).obj) 1)).symm
    have h1 := (regularRepPoint_apply_one hn).symm
    exact congrArg₂ (· ⊗ₜ[R] ·) h1 h1
  comp_braiding Z := by
    refine isProjective_hom_ext (LinearMap.ext fun z ↦ ?_)
    refine Eq.trans ?_ (tensorPoint_regularRepPoint_apply hn Z z).symm
    refine Eq.trans (congrArg (β_ (inflatedRegularRep p) Z).hom.hom.hom.toLinearMap
      ((repRestrictProjective_μ_apply n _ _ _).trans
        (?_ : _ = inflatedRegularRepSingle p 1 ⊗ₜ[R] z))) ?_
    · exact (congrArg (regularRepPoint hn ▷ (repRestrictProjective n).obj Z).hom.hom.toLinearMap
        (leftUnitor_inv_apply (M := ((repRestrictProjective n).obj Z).obj) z)).trans
          (congrArg (· ⊗ₜ[R] z) (regularRepPoint_apply_one hn))
    · exact FGComoduleCat.braiding_hom_apply _ _

/-! ### Representations of the finite quotient -/

variable {I : Type} [Finite I]

include hn in
/-- The group `N` acts trivially on a representation of `Q^I`: each element is the image of `1`
under a morphism from the unit. -/
theorem exists_apply_one_eq (M : PowerRep R (.of R (coordinateRing R Q)) I) (m : M.obj) :
    ∃ α : 𝟙_ _ ⟶ (repDiagonalRestrictProjective n I).obj ((repInflateProjective R p I).obj M),
      α.hom.hom.toLinearMap (1 : R) = m := by
  let f := (regularRepHomEquiv ((repPullbackProjective R _ (fun _ : I ↦ ())).obj M)).symm m
  have hf : f.hom.hom.toLinearMap (regularRepSingle R Q 1) = m :=
    regularRepHomEquiv_symm_apply_one (M := (repPullbackProjective R _ (fun _ : I ↦ ())).obj M) m
  let j := (repInflateProjective R p Unit).map f ≫
    (repInflateProjectivePullbackIso R p (fun _ : I ↦ ())).hom.app M
  refine ⟨regularRepPoint hn ≫ (repRestrictProjective n).map j,
    (congrArg j.hom.hom.toLinearMap (regularRepPoint_apply_one hn)).trans ?_⟩
  exact (LinearMap.congr_fun (repInflateProjectivePullbackIso_hom_app_toLinearMap R p
    (fun _ : I ↦ ()) M) (f.hom.hom.toLinearMap (regularRepSingle R Q 1))).trans hf

end ConstantGroup

end TauCeti
