/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.SplitExtension.RepresentingPoint
public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.SplitExtension.TensorPower
public import TauCeti.Algebra.AlgebraicGroup.Representation.Power.Inflation
public import TauCeti.Algebra.AlgebraicGroup.Representation.Power.Restriction
import TauCeti.Algebra.Coalgebra.Comodule.Finite.Projective.Trivial

/-!
# The regular representation of a finite quotient

Let `G` be an affine group over `R` with a normal subgroup `N` and a homomorphism to the constant
group of a finite group `Q`; on coordinate rings these are maps `n` and `p`. Then `G` acts on the
group algebra `R[Q]`. This file studies the element `1` of `R[Q]` as a morphism `𝟙 ⟶ R[Q]` of
representations of `N`. It exists if `N` has the image `1` in `Q`.

If `G` is a split extension of `Q` by `N` and `p` is the coordinate map of `n * y ↦ y`, this
morphism represents the `N`-equivariant maps between representations of `G`. The file
`TauCeti/Algebra/AlgebraicGroup/Representation/Power/Excursion/Basic.lean` uses it for excursion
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
  groupAlgebraRep R Q (tensorPower R (.of R (coordinateRing R Q)) Unit)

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

omit [Finite Q] in
private theorem mapDomain_diagonalHom_apply {H : CommHopfAlgCat.{u} R}
    (s : Q →* WithConv (H →ₐ[R] R)) (y : Q) (x : H) :
    ((BialgHom.mapDomain (diagonalHom (𝟙 H) Unit).hom).comp s y).ofConv
      ((includeFactor R (fun _ : Unit ↦ H) ()).hom x) = (s y).ofConv x :=
  (BialgHom.mapDomain_apply_apply _ (s y) _).trans
    (congrArg (s y).ofConv (diagonalHom_includeFactor_apply (𝟙 H) () x))

private theorem bijective_apply_one (M : PowerRep R (.of R (coordinateRing R Q)) Unit) :
    Function.Bijective fun f : regularRep R Q ⟶ M ↦
      f.hom.hom.toLinearMap (regularRepSingle R Q 1) := by
  -- The constant group of `Q` is a split extension of itself by the trivial group. So the element
  -- `1` represents the linear maps between representations of `Q`.
  let n : CommHopfAlgCat.of R (coordinateRing R Q) ⟶ .of R R :=
    ofHom (Bialgebra.counitBialgHom R (coordinateRing R Q))
  let := regularComodule R Q
  have hC := isRegularCoaction_regularComodule R Q
  have hn (x : coordinateRing R Q) : (diagonalHom n Unit).hom
      ((includeFactor R (fun _ : Unit ↦ .of R (coordinateRing R Q)) ()).hom x) =
        algebraMap R R (eval R Q 1 x) :=
    (diagonalHom_includeFactor_apply n () x).trans
      (DFunLike.congr_fun (eval_one_eq_counitAlgHom R Q) x).symm
  have hb := ((isSplitExtension_counitBialgHom R Q).tensorPower_unit
    (n := n)).isRepresentingPoint_point hC (fun y x ↦ (mapDomain_diagonalHom_apply
      (H := .of R (coordinateRing R Q)) (toPoints R Q) y x).trans
      (DFunLike.congr_fun (toPoints_apply R Q y) x)) hn |>.bijective_comp_map M
  have h1 (f : regularRep R Q ⟶ M) := congrArg f.hom.hom.toLinearMap (hC.point_apply_one hn)
  refine ⟨fun f f' h ↦ hb.1 (isProjective_hom_ext (LinearMap.ext_ring
    ((h1 f).trans (h.trans (h1 f').symm)))), fun m ↦ ?_⟩
  obtain ⟨f, hf⟩ := hb.2 (ofLinearMap (LinearMap.toSpanSingleton R M.obj m))
  refine ⟨f, (h1 f).symm.trans ((congrArg (fun g ↦ g.hom.hom.toLinearMap (1 : R)) hf).trans ?_)⟩
  exact (LinearMap.congr_fun (ofLinearMap_hom_toLinearMap _) _).trans
    (LinearMap.toSpanSingleton_apply_one R M.obj m)

/-- **The universal property of the regular representation**: the morphisms from it to `M` are the
elements of `M`, by the value at the element `1` of the group. -/
noncomputable def regularRepHomEquiv (M : PowerRep R (.of R (coordinateRing R Q)) Unit) :
    (regularRep R Q ⟶ M) ≃ₗ[R] M.obj :=
  .ofBijective
    { toFun f := f.hom.hom.toLinearMap (regularRepSingle R Q 1)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl } (bijective_apply_one M)

variable {M : PowerRep R (.of R (coordinateRing R Q)) Unit}

/-- The equivalence `regularRepHomEquiv` is the evaluation at the element `1` of the group. -/
theorem regularRepHomEquiv_apply (f : regularRep R Q ⟶ M) :
    regularRepHomEquiv M f = f.hom.hom.toLinearMap (regularRepSingle R Q 1) :=
  (rfl)

/-- The morphism of the element `m` sends the element `1` of the group to `m`. -/
theorem regularRepHomEquiv_symm_apply_one (m : M.obj) :
    ((regularRepHomEquiv M).symm m).hom.hom.toLinearMap (regularRepSingle R Q 1) = m :=
  (regularRepHomEquiv M).apply_symm_apply m

/-- Two morphisms from the regular representation are equal if they agree at the element `1` of the
group. -/
theorem regularRep_hom_ext {f f' : regularRep R Q ⟶ M}
    (h : f.hom.hom.toLinearMap (regularRepSingle R Q 1) =
      f'.hom.hom.toLinearMap (regularRepSingle R Q 1)) : f = f' :=
  (regularRepHomEquiv M).injective h

-- For general `M`: with `𝟙_ _` for `M`, the instance search for the equivalence times out.
private noncomputable def homOfElement (m : M.obj) : regularRep R Q ⟶ M :=
  (regularRepHomEquiv M).symm m

private theorem homOfElement_apply_one (m : M.obj) :
    (homOfElement m).hom.hom.toLinearMap (regularRepSingle R Q 1) = m :=
  regularRepHomEquiv_symm_apply_one m

variable (R Q) in
/-- The counit of the group algebra, as a morphism from the regular representation: it sends the
element `1` of the group to `1`. -/
noncomputable def regularRepCounit : regularRep R Q ⟶ 𝟙_ _ :=
  homOfElement (M := 𝟙_ _) (1 : R)

/-- The counit sends the element `1` of the group to `1`. -/
theorem regularRepCounit_apply_one :
    (regularRepCounit R Q).hom.hom.toLinearMap (regularRepSingle R Q 1) = (1 : R) :=
  homOfElement_apply_one (M := 𝟙_ _) (1 : R)

variable (R Q) in
/-- The comultiplication of the group algebra, as a morphism from the regular representation: it
sends the element `1` of the group to `1 ⊗ 1`. -/
noncomputable def regularRepComul : regularRep R Q ⟶ regularRep R Q ⊗ regularRep R Q :=
  homOfElement (M := regularRep R Q ⊗ regularRep R Q)
    (regularRepSingle R Q 1 ⊗ₜ[R] regularRepSingle R Q 1)

/-- The comultiplication sends the element `1` of the group to `1 ⊗ 1`. -/
theorem regularRepComul_apply_one :
    (regularRepComul R Q).hom.hom.toLinearMap (regularRepSingle R Q 1) =
      regularRepSingle R Q 1 ⊗ₜ[R] regularRepSingle R Q 1 :=
  homOfElement_apply_one (M := regularRep R Q ⊗ regularRep R Q) _

/-! ### The regular representation as a representation of the extension -/

variable {H N : CommHopfAlgCat.{u} R}

/-- The left regular representation of `Q`, as a representation of `G`. -/
-- An abbreviation, because the lemmas on `repInflateProjective` must apply to it.
noncomputable abbrev inflatedRegularRep (p : .of R (coordinateRing R Q) ⟶ H) : PowerRep R H Unit :=
  (repInflateProjective R p Unit).obj (regularRep R Q)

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

include hn in
private theorem diagonalHom_includeFactor_eq (x : coordinateRing R Q) :
    (diagonalHom n Unit).hom ((p ≫ includeFactor R (fun _ : Unit ↦ H) ()).hom x) =
      algebraMap R N (eval R Q 1 x) :=
  (diagonalHom_includeFactor_apply n () (p.hom x)).trans (hn x)

/-- The element `1` of the group algebra of `Q`, as a morphism from the unit to the restriction of
the regular representation of `Q` to `N`. The hypothesis `hn` says that `N` has the image `1` in
`Q`. -/
noncomputable def regularRepPoint : 𝟙_ _ ⟶ (repRestrictProjective n).obj (inflatedRegularRep p) :=
  letI := inflatedRegularComodule p
  (isRegularCoaction_inflatedRegularComodule p).point (f := (diagonalHom n Unit).hom)
    (diagonalHom_includeFactor_eq hn)

/-- The morphism `regularRepPoint` sends `1` to the element `1` of the group. -/
-- Not `simp`: `simp` first rewrites the application of `toLinearMap`.
theorem regularRepPoint_apply_one :
    (regularRepPoint hn).hom.hom.toLinearMap (1 : R) = (MonoidAlgebra.single 1 (1 : R) : R[Q]) :=
  letI := inflatedRegularComodule p
  (isRegularCoaction_inflatedRegularComodule p).point_apply_one (diagonalHom_includeFactor_eq hn)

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

include h in
/-- Each `N`-equivariant map `V ⟶ U` comes from exactly one `G`-equivariant map from the tensor
product of `V` and the regular representation of `Q`. -/
theorem IsSplitExtension.isRepresentingPoint_regularRepPoint :
    (repRestrictProjective n).IsRepresentingPoint (regularRepPoint (apply_eq_eval_one hp)) :=
  letI := inflatedRegularComodule p
  h.tensorPower_unit.isRepresentingPoint_point (isRegularCoaction_inflatedRegularComodule p)
    (fun y x ↦ (mapDomain_diagonalHom_apply s y (p.hom x)).trans (ofConv_apply_eq_eval hp y x)) _

/-- The element `1` of the group algebra is compatible with the counit, the comultiplication and
the symmetry. -/
theorem isCentralPoint_regularRepPoint : (repRestrictProjective n).IsCentralPoint
    (inflatedRegularRepCounit p) (inflatedRegularRepComul p) (regularRepPoint hn) := by
  let := inflatedRegularComodule p
  have h1 := (repInflateProjective_η_apply R p (I := Unit)
    ((regularRepCounit R Q).hom.hom.toLinearMap (regularRepSingle R Q 1))).trans
      regularRepCounit_apply_one
  have h2 := (repInflateProjective_δ_apply R p (I := Unit) _ _
    ((regularRepComul R Q).hom.hom.toLinearMap (regularRepSingle R Q 1))).trans
      regularRepComul_apply_one
  exact (isRegularCoaction_inflatedRegularComodule p).isCentralPoint_point
    (f := (diagonalHom n Unit).hom) (diagonalHom_includeFactor_eq hn) h1 h2

end ConstantGroup

end TauCeti
