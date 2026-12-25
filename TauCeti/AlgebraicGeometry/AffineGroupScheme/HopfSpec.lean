/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import TauCeti.Algebra.Coalgebra.Convolution
public import TauCeti.AlgebraicGeometry.Morphisms.Finite.Basic
public import TauCeti.RingTheory.Flat.Projective
import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import TauCeti.CategoryTheory.Monoidal.Grp.Basic

/-!
# Infrastructure for Hopf spectra

This file computes the underlying scheme maps of Mathlib's `AlgebraicGeometry.hopfSpec` on an
arbitrary same-universe commutative Hopf algebra.  It identifies the underlying scheme with the
ordinary spectrum, the structural morphism with the algebra structure map, the multiplication
source with the standard affine fibre product, and the group operations with the counit,
comultiplication, and antipode.

It also records coordinate equality and extensionality lemmas obtained from the full faithfulness
of `hopfSpec`.

These lemmas provide the common projection boundary used by concrete affine group schemes.  The
same-universe restriction is inherited from Mathlib's current `hopfSpec` construction.

## Main declarations

* `TauCeti.hopfSpec_obj_X_left`: the underlying scheme of a Hopf spectrum.
* `TauCeti.hopfSpec_obj_X_hom`: its structural morphism.
* `TauCeti.hopfSpec_obj_eq_asOver`: its bundled identification with the group object on the
  ordinary spectrum.
* `TauCeti.hopfSpec_obj_tensor_X_left`: the source of its multiplication.
* `TauCeti.algSpec_map_left_ofAlgHom`: the underlying spectrum map of an algebra morphism.
* `TauCeti.comp_algSpec_map_eq_of_comp_eq`: `algSpec` maps rational points as composition of the
  corresponding algebra maps does.
* `TauCeti.hopfSpec_map_hom_hom_left`: the underlying spectrum map of a Hopf-algebra morphism.
* `CommHopfAlgCat.isSchemeTheoreticallyDominant_hopfSpec_map_iff`: schematic dominance
  of this map corresponds to injectivity of the Hopf-algebra morphism.
* `TauCeti.isIso_lift_hopfSpec_map`: if Hopf-algebra morphisms `A ⟶ C` and `B ⟶ C` induce a
  bijection `A ⊗[R] B → C`, then `Spec C` is the product of `Spec A` and `Spec B` as group
  schemes over `Spec R`.
* `TauCeti.hopfSpec_obj_one_left`, `TauCeti.hopfSpec_obj_mul_left`, and
  `TauCeti.hopfSpec_obj_inv_left`: its three group operations.
* `CommHopfAlgCat.preimage_unop_comp_eq_of_hopfSpec_map_comp_eq` and
  `CommHopfAlgCat.hom_ext_of_preimage_unop_eq`: coordinate equalities and
  extensionality transported through the full faithfulness of `hopfSpec`.
* `TauCeti.isCocomm_iff_isCommMonObj_hopfSpec`: cocommutativity corresponds to a commutative
  group object.
* `TauCeti.instIsCommMonObjHopfSpec`: a cocommutative Hopf algebra has a commutative Hopf
  spectrum.
* `TauCeti.moduleFinite_iff_isFinite_hopfSpec`: module-finiteness corresponds to a finite
  structural morphism.
* `TauCeti.moduleFlat_iff_flat_hopfSpec`: module-flatness corresponds to a flat structural
  morphism.
* `TauCeti.algebraFinitePresentation_iff_locallyOfFinitePresentation_hopfSpec`: finite
  presentation of an algebra corresponds to local finite presentation of its structural morphism.
* `TauCeti.moduleProjective_iff_flat_and_locallyOfFinitePresentation_hopfSpec`: a finite Hopf
  algebra is projective as a module exactly when its Hopf spectrum is flat and locally of finite
  presentation.
* `TauCeti.finrank_hopfSpec`: the rank function of a finite flat Hopf spectrum is the local rank
  of its coordinate algebra.
-/

public section

open CategoryTheory Opposite WithConv
open scoped CategoryTheory.MonObj

open AlgebraicGeometry MonObj MonoidalCategory

universe u

variable (R : Type u) [CommRing R]

namespace CommHopfAlgCat

variable {R : Type u} [CommRing R] {K Y : _root_.CommHopfAlgCat.{u} R}

/-- **Coordinate equalities transport through `hopfSpec`, one map at a time.** If two
homomorphisms of affine group schemes out of `Spec Q` agree after composing with the homomorphism
represented by a coordinate morphism `c : Q ⟶ K`, then their coordinate preimages agree after
composing with `c`. -/
theorem preimage_unop_comp_eq_of_hopfSpec_map_comp_eq {Q : _root_.CommHopfAlgCat.{u} R}
    (c : Q ⟶ K)
    (φ ψ : (hopfSpec (CommRingCat.of R)).obj (Opposite.op Q) ⟶
      (hopfSpec (CommRingCat.of R)).obj (Opposite.op Y))
    (hc : (hopfSpec (CommRingCat.of R)).map c.op ≫ φ =
      (hopfSpec (CommRingCat.of R)).map c.op ≫ ψ) :
    ((hopfSpec.fullyFaithful (R := CommRingCat.of R)).preimage φ).unop ≫ c =
      ((hopfSpec.fullyFaithful (R := CommRingCat.of R)).preimage ψ).unop ≫ c := by
  refine Quiver.Hom.op_inj
    ((hopfSpec.fullyFaithful (R := CommRingCat.of R)).map_injective ?_)
  rw [op_comp, op_comp, Functor.map_comp, Functor.map_comp, Quiver.Hom.op_unop,
    Quiver.Hom.op_unop, (hopfSpec.fullyFaithful (R := CommRingCat.of R)).map_preimage,
    (hopfSpec.fullyFaithful (R := CommRingCat.of R)).map_preimage]
  exact hc

/-- **Coordinate extensionality transports through `hopfSpec`.** Two homomorphisms of affine
group schemes between Hopf spectra are equal as soon as their coordinate preimages are. -/
theorem hom_ext_of_preimage_unop_eq {Q : _root_.CommHopfAlgCat.{u} R}
    (φ ψ : (hopfSpec (CommRingCat.of R)).obj (Opposite.op Q) ⟶
      (hopfSpec (CommRingCat.of R)).obj (Opposite.op Y))
    (h : ((hopfSpec.fullyFaithful (R := CommRingCat.of R)).preimage φ).unop =
      ((hopfSpec.fullyFaithful (R := CommRingCat.of R)).preimage ψ).unop) :
    φ = ψ := by
  have hop : (hopfSpec.fullyFaithful (R := CommRingCat.of R)).preimage φ =
      (hopfSpec.fullyFaithful (R := CommRingCat.of R)).preimage ψ := Quiver.Hom.unop_inj h
  rw [← (hopfSpec.fullyFaithful (R := CommRingCat.of R)).map_preimage φ,
    ← (hopfSpec.fullyFaithful (R := CommRingCat.of R)).map_preimage ψ, hop]

end CommHopfAlgCat

namespace TauCeti

/-- The scheme underlying the Hopf spectrum of `H` is its ordinary spectrum. -/
@[simp↓]
lemma hopfSpec_obj_X_left (H : CommHopfAlgCat.{u} R) :
    ((AlgebraicGeometry.hopfSpec (CommRingCat.of R)).obj
      (Opposite.op H)).X.left = Spec (CommRingCat.of H) :=
  rfl

/-- A Hopf spectrum is quasi-compact. The functor `hopfSpec` hides the spectrum from instance
search. -/
instance compactSpace_hopfSpec_obj_X_left (H : CommHopfAlgCat.{u} R) :
    CompactSpace ((AlgebraicGeometry.hopfSpec (CommRingCat.of R)).obj (Opposite.op H)).X.left := by
  rw [hopfSpec_obj_X_left]
  infer_instance

/-- The structural morphism of a Hopf spectrum is induced by its algebra structure map. -/
@[simp↓]
lemma hopfSpec_obj_X_hom (H : CommHopfAlgCat.{u} R) :
    ((AlgebraicGeometry.hopfSpec (CommRingCat.of R)).obj
      (Opposite.op H)).X.hom =
        eqToHom (hopfSpec_obj_X_left R H) ≫
          Spec.map (CommRingCat.ofHom (algebraMap R H)) := by
  simpa only [eqToHom_refl, Category.comp_id] using
    (conj_eqToHom_iff_heq
      ((AlgebraicGeometry.hopfSpec (CommRingCat.of R)).obj
        (Opposite.op H)).X.hom
      (Spec.map (CommRingCat.ofHom (algebraMap R H)))
      (hopfSpec_obj_X_left R H) rfl).2 (by
        exact heq_of_eq (AlgebraicGeometry.algSpec_obj_hom
          (R := CommRingCat.of R) (Opposite.op (CommAlgCat.of R H))))

/-- A morphism property holds for the structural morphism of a Hopf spectrum exactly when it holds
for the spectrum map induced by the algebra structure map. -/
theorem morphismProperty_hopfSpec_obj_X_hom_iff
    (P : MorphismProperty Scheme.{u}) (H : CommHopfAlgCat.{u} R) :
    P (((AlgebraicGeometry.hopfSpec (CommRingCat.of R)).obj (op H)).X.hom) ↔
      P (Spec.map (CommRingCat.ofHom (algebraMap R H))) := by
  have h : ((AlgebraicGeometry.hopfSpec (CommRingCat.of R)).obj (op H)).X.hom ≍
      Spec.map (CommRingCat.ofHom (algebraMap R H)) := by
    rw [hopfSpec_obj_X_hom]
    exact eqToHom_comp_heq _ _
  -- The two schemes agree by `hopfSpec_obj_X_left`, so the heterogeneous equality is an equality.
  cases hopfSpec_obj_X_left R H
  rw [eq_of_heq h]
  rfl

/-- The multiplication source of a Hopf spectrum is the standard affine fibre product of two
copies of its underlying spectrum over the base. -/
@[simp↓]
lemma hopfSpec_obj_tensor_X_left (H : CommHopfAlgCat.{u} R) :
    ((((AlgebraicGeometry.hopfSpec (CommRingCat.of R)).obj
      (Opposite.op H)).X ⊗
        ((AlgebraicGeometry.hopfSpec (CommRingCat.of R)).obj
          (Opposite.op H)).X).left) =
      Limits.pullback
        (Spec.map (CommRingCat.ofHom (algebraMap R H)))
        (Spec.map (CommRingCat.ofHom (algebraMap R H))) := by
  rw [Over.tensorObj_left]
  have h : ((AlgebraicGeometry.hopfSpec (CommRingCat.of R)).obj
      (Opposite.op H)).X.hom ≍
        Spec.map (CommRingCat.ofHom (algebraMap R H)) := by
    rw [hopfSpec_obj_X_hom]
    exact eqToHom_comp_heq _ _
  cases hopfSpec_obj_X_left R H
  exact congrArg (fun k ↦ Limits.pullback k k) (eq_of_heq h)

/-- Applying `algSpec` to an algebra homomorphism has underlying scheme map `Spec.map` of its
underlying ring homomorphism.

Mathlib's `algSpec_map_left` leaves this map expressed through the `CommAlgCat`/under-category
equivalence, and no public computation lemma exposes the resulting `Under.Hom.right`. The final
reduction is therefore definitional and is localized here. -/
@[simp↓]
lemma algSpec_map_left_ofAlgHom {A B : Type u} [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) :
    ((AlgebraicGeometry.algSpec (CommRingCat.of R)).map
      (CommAlgCat.ofHom f).op).left =
        Spec.map (CommRingCat.ofHom f) := by
  rw [AlgebraicGeometry.algSpec_map_left, ← AlgHom.toRingHom_eq_coe]
  rfl

open SemiCartesianMonoidalCategory CartesianMonoidalCategory in
/-- Let the rational points `x` and `x'` of `Spec A` and `Spec A'` correspond to the algebra maps
`p` and `p'`. If `p` is the composite of `t : A ⟶ A'` with `p'`, then `Spec t` maps `x'` to `x`. -/
lemma comp_algSpec_map_eq_of_comp_eq {A A' : CommAlgCat.{u} R} {t : A ⟶ A'} {p : A ⟶ .of R R}
    {p' : A' ⟶ .of R R} (h : t ≫ p' = p)
    {x : 𝟙_ (Over (Spec (CommRingCat.of R))) ⟶ (algSpec (CommRingCat.of R)).obj (op A)}
    {x' : 𝟙_ (Over (Spec (CommRingCat.of R))) ⟶ (algSpec (CommRingCat.of R)).obj (op A')}
    (hx : toUnit ((algSpec (CommRingCat.of R)).obj (op (.of R R))) ≫ x =
      (algSpec (CommRingCat.of R)).map p.op)
    (hx' : toUnit ((algSpec (CommRingCat.of R)).obj (op (.of R R))) ≫ x' =
      (algSpec (CommRingCat.of R)).map p'.op) :
    x' ≫ (algSpec (CommRingCat.of R)).map t.op = x := by
  -- The structure morphism of `Spec R` has the section `u`, so it can be cancelled.
  let u : 𝟙_ (Over (Spec (CommRingCat.of R))) ⟶
      (algSpec (CommRingCat.of R)).obj (op (.of R R)) :=
    x' ≫ (algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom (Algebra.ofId R A')).op
  have hsu : u ≫ toUnit _ = 𝟙 _ := toUnit_unique _ _
  have hm : toUnit ((algSpec (CommRingCat.of R)).obj (op (.of R R))) ≫
      x' ≫ (algSpec (CommRingCat.of R)).map t.op = toUnit _ ≫ x := by
    rw [hx, ← Category.assoc, hx']
    exact ((algSpec (CommRingCat.of R)).map_comp _ _).symm.trans
      (congrArg (fun q : A ⟶ .of R R ↦ (algSpec (CommRingCat.of R)).map q.op) h)
  simpa only [← Category.assoc, hsu, Category.id_comp] using congrArg (u ≫ ·) hm

/-- The scheme morphism underlying the `hopfSpec` image of a Hopf-algebra morphism `f` is
`Spec.map` of its underlying ring homomorphism, over any commutative base ring. -/
-- Mathlib has no computation lemma for the underlying scheme morphism of `hopfSpec.map`, so the
-- reduction is definitional and is localized here.
lemma hopfSpec_map_hom_hom_left {S : CommRingCat.{u}} {A B : _root_.CommHopfAlgCat.{u} S}
    (f : A ⟶ B) :
    ((AlgebraicGeometry.hopfSpec S).map f.op).hom.hom.left =
      Spec.map (CommRingCat.ofHom f.hom.toAlgHom.toRingHom) :=
  rfl

/-- The scheme map of `hopfSpec.map f.op` is schematically dominant exactly when the
Hopf-algebra morphism `f` is injective. -/
@[simp↓]
theorem _root_.CommHopfAlgCat.isSchemeTheoreticallyDominant_hopfSpec_map_iff {S : CommRingCat.{u}}
    {A B : _root_.CommHopfAlgCat.{u} S} {f : A ⟶ B} :
    IsSchemeTheoreticallyDominant ((hopfSpec S).map f.op).hom.hom.left ↔
      Function.Injective f.hom := by
  rw [hopfSpec_map_hom_hom_left]
  exact (isSchemeTheoreticallyDominant_SpecMap_iff
    (CommRingCat.ofHom f.hom.toAlgHom.toRingHom)).trans (by simp)

variable {R} in
/-- **Products of Hopf spectra.** Let `a : A ⟶ C` and `b : B ⟶ C` be morphisms of commutative
Hopf algebras over `R` such that the induced algebra map `A ⊗[R] B → C` is bijective. Then
`Spec C`, with the two homomorphisms induced by `a` and `b`, is the product of `Spec A` and
`Spec B` in group schemes over `Spec R`: the morphism `Spec C ⟶ Spec A ×_{Spec R} Spec B` is an
isomorphism. -/
theorem isIso_lift_hopfSpec_map {A B C : _root_.CommHopfAlgCat.{u} R} (a : A ⟶ C) (b : B ⟶ C)
    (h : Function.Bijective
      (Algebra.TensorProduct.lift a.hom.toAlgHom b.hom.toAlgHom fun _ _ ↦ .all _ _)) :
    IsIso (CartesianMonoidalCategory.lift ((hopfSpec (CommRingCat.of R)).map a.op)
      ((hopfSpec (CommRingCat.of R)).map b.op)) := by
  -- Instance search does not find Mathlib's `braidedAlgSpec` at the base `CommRingCat.of R`.
  let : (algSpec (CommRingCat.of R)).Braided := braidedAlgSpec
  -- On underlying schemes over `Spec R`, `hopfSpec` is `algSpec` of the underlying algebra map.
  have hspec {D : _root_.CommHopfAlgCat.{u} R} (d : D ⟶ C) :
      ((hopfSpec (CommRingCat.of R)).map d.op).hom.hom =
        (algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom d.hom.toAlgHom).op := by
    ext1
    rw [hopfSpec_map_hom_hom_left, algSpec_map_left_ofAlgHom, AlgHom.toRingHom_eq_coe]
  -- In `(CommAlgCat R)ᵒᵖ` the product is the tensor product, and the lift is the bijection.
  have hlift : CartesianMonoidalCategory.lift (CommAlgCat.ofHom a.hom.toAlgHom).op
      (CommAlgCat.ofHom b.hom.toAlgHom).op =
        (CommAlgCat.isoMk (AlgEquiv.ofBijective _ h)).op.hom := by
    apply Quiver.Hom.unop_inj
    ext1
    simp
  -- `algSpec` is monoidal, so it carries this lift to the lift of the two spectrum maps,
  -- up to the comparison isomorphism `μ`.
  have hℓ : IsIso (CartesianMonoidalCategory.lift
      ((algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom a.hom.toAlgHom).op)
      ((algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom b.hom.toAlgHom).op)) := by
    rw [(IsIso.eq_comp_inv _).mpr (Functor.Monoidal.lift_μ _ _ _), hlift]
    infer_instance
  -- A homomorphism of group schemes is an isomorphism once its underlying morphism is.
  suffices IsIso ((Grp.forget _).map (CartesianMonoidalCategory.lift
      ((hopfSpec (CommRingCat.of R)).map a.op) ((hopfSpec (CommRingCat.of R)).map b.op))) from
    isIso_of_reflects_iso _ (Grp.forget _)
  rwa [Grp.forget_map, Grp.lift_hom, Mon.lift_hom, hspec, hspec]

/-- Mathlib's `hopfSpec` object is the group object on the ordinary spectrum.

This bundled identification carries the group structure across the two instance paths.
Mathlib's operation computation lemmas are stated for `(Spec H).asOver (Spec R)`, while
`hopfSpec` reaches that group object through the Hopf-algebra/cogroup equivalence. -/
lemma hopfSpec_obj_eq_asOver (H : CommHopfAlgCat.{u} R) :
    (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).obj (Opposite.op H) =
      Grp.mk ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of R))) :=
  rfl

/-- The unit of a Hopf spectrum is induced by the counit of its coordinate Hopf algebra. -/
@[simp]
lemma hopfSpec_obj_one_left (H : CommHopfAlgCat.{u} R) :
    η[((AlgebraicGeometry.hopfSpec (CommRingCat.of R)).obj
      (Opposite.op H)).X].left =
      Spec.map (CommRingCat.ofHom (Bialgebra.counitAlgHom R H)) ≫
        eqToHom (hopfSpec_obj_X_left R H).symm := by
  simpa only [eqToHom_refl, Category.id_comp] using
    (conj_eqToHom_iff_heq
      η[((AlgebraicGeometry.hopfSpec (CommRingCat.of R)).obj
        (Opposite.op H)).X].left
      (Spec.map (CommRingCat.ofHom (Bialgebra.counitAlgHom R H)))
      rfl (hopfSpec_obj_X_left R H)).2 (by
        rw [hopfSpec_obj_eq_asOver]
        exact heq_of_eq (AlgebraicGeometry.one_spec_asOver_spec_left
          (R := CommRingCat.of R) (A := CommRingCat.of H)))

/-- Multiplication on a Hopf spectrum is induced by the comultiplication of its coordinate Hopf
algebra. -/
@[simp]
lemma hopfSpec_obj_mul_left (H : CommHopfAlgCat.{u} R) :
    μ[((AlgebraicGeometry.hopfSpec (CommRingCat.of R)).obj
      (Opposite.op H)).X].left =
      eqToHom (hopfSpec_obj_tensor_X_left R H) ≫
        (pullbackSpecIso R H H).hom ≫
        Spec.map (CommRingCat.ofHom (Bialgebra.comulAlgHom R H)) ≫
        eqToHom (hopfSpec_obj_X_left R H).symm := by
  simpa only [Category.assoc] using
    (conj_eqToHom_iff_heq
      μ[((AlgebraicGeometry.hopfSpec (CommRingCat.of R)).obj
        (Opposite.op H)).X].left
      ((pullbackSpecIso R H H).hom ≫
        Spec.map (CommRingCat.ofHom (Bialgebra.comulAlgHom R H)))
      (hopfSpec_obj_tensor_X_left R H) (hopfSpec_obj_X_left R H)).2 (by
        rw [hopfSpec_obj_eq_asOver]
        exact heq_of_eq (AlgebraicGeometry.mul_spec_asOver_spec_left
          (R := CommRingCat.of R) (A := CommRingCat.of H)))

/-- Inversion on a Hopf spectrum is induced by the antipode of its coordinate Hopf algebra. -/
@[simp]
lemma hopfSpec_obj_inv_left (H : CommHopfAlgCat.{u} R) :
    ι[((AlgebraicGeometry.hopfSpec (CommRingCat.of R)).obj
      (Opposite.op H)).X].left =
      eqToHom (hopfSpec_obj_X_left R H) ≫
        Spec.map (CommRingCat.ofHom (HopfAlgebra.antipodeAlgHom R H)) ≫
        eqToHom (hopfSpec_obj_X_left R H).symm := by
  apply (conj_eqToHom_iff_heq _ _
    (hopfSpec_obj_X_left R H) (hopfSpec_obj_X_left R H)).2
  rw [hopfSpec_obj_eq_asOver]
  exact heq_of_eq (algSpec_map_left_ofAlgHom R
    (HopfAlgebra.antipodeAlgHom R H))

/-- A Hopf spectrum is a commutative group object exactly when its coordinate Hopf algebra is
cocommutative. -/
theorem isCocomm_iff_isCommMonObj_hopfSpec
    (R : Type u) [CommRing R] (H : CommHopfAlgCat.{u} R) :
    Coalgebra.IsCocomm R H ↔
      IsCommMonObj
        (((AlgebraicGeometry.hopfSpec (CommRingCat.of R)).obj (op H)).X) := by
  constructor
  · intro h
    let _ := h
    rw [hopfSpec_obj_eq_asOver]
    infer_instance
  · intro h
    rw [hopfSpec_obj_eq_asOver] at h
    let _ := h
    constructor
    let leftPoint : WithConv (H →ₐ[R] TensorProduct R H H) :=
      toConv (Algebra.TensorProduct.includeLeft
        (R := R) (A := H) (B := H))
    let rightPoint : WithConv (H →ₐ[R] TensorProduct R H H) :=
      toConv (Algebra.TensorProduct.includeRight
        (R := R) (A := H) (B := H))
    have hcomm : leftPoint * rightPoint = rightPoint * leftPoint := by
      apply (AlgebraicGeometry.Spec.mapMulEquiv
        (R := R) (S := H) (T := TensorProduct R H H)).injective
      simpa only [map_mul] using mul_comm
        ((AlgebraicGeometry.Spec.mapMulEquiv
          (R := R) (S := H) (T := TensorProduct R H H)) leftPoint)
        ((AlgebraicGeometry.Spec.mapMulEquiv
          (R := R) (S := H) (T := TensorProduct R H H)) rightPoint)
    have hswap :
        toConv ((Algebra.TensorProduct.comm R H H).toAlgHom.comp
          (Bialgebra.comulAlgHom R H)) = rightPoint * leftPoint := by
      rw [AlgHom.toConv_comp_comulAlgHom]
      simp only [leftPoint, rightPoint,
        Algebra.TensorProduct.comm_comp_includeLeft,
        Algebra.TensorProduct.comm_comp_includeRight]
    have hcomul :
        toConv ((Algebra.TensorProduct.comm R H H).toAlgHom.comp
          (Bialgebra.comulAlgHom R H)) =
            toConv (Bialgebra.comulAlgHom R H) := by
      rw [hswap, ← hcomm]
      exact Bialgebra.comulPoint_eq_include_mul.symm
    have hlinear := congrArg
      (fun f : WithConv (H →ₐ[R] TensorProduct R H H) => f.ofConv.toLinearMap) hcomul
    simp only [AlgHom.comp_toLinearMap, Bialgebra.toLinearMap_comulAlgHom] at hlinear
    apply LinearMap.ext
    intro x
    exact LinearMap.congr_fun hlinear x

/-- The Hopf spectrum of a cocommutative Hopf algebra is a commutative group object. -/
instance instIsCommMonObjHopfSpec (H : CommHopfAlgCat.{u} R) [Coalgebra.IsCocomm R H] :
    IsCommMonObj (((AlgebraicGeometry.hopfSpec (CommRingCat.of R)).obj (op H)).X) :=
  (isCocomm_iff_isCommMonObj_hopfSpec R H).mp inferInstance

/-- A Hopf spectrum is finite over its base exactly when its coordinate algebra is
module-finite. -/
theorem moduleFinite_iff_isFinite_hopfSpec
    (R : Type u) [CommRing R] (H : CommHopfAlgCat.{u} R) :
    Module.Finite R H ↔
      IsFinite (((AlgebraicGeometry.hopfSpec (CommRingCat.of R)).obj (op H)).X.hom) := by
  rw [morphismProperty_hopfSpec_obj_X_hom_iff (P := @IsFinite) R H]
  rw [IsFinite.SpecMap_iff]
  -- `SpecMap_iff` leaves the algebra map behind the `CommRingCat.ofHom` projection.
  change Module.Finite R H ↔ (algebraMap R H).Finite
  exact RingHom.finite_algebraMap.symm

/-- A Hopf spectrum is flat over its base exactly when its coordinate algebra is flat as a
module. -/
theorem moduleFlat_iff_flat_hopfSpec
    (R : Type u) [CommRing R] (H : CommHopfAlgCat.{u} R) :
    Module.Flat R H ↔
      Flat (((AlgebraicGeometry.hopfSpec (CommRingCat.of R)).obj (op H)).X.hom) := by
  rw [morphismProperty_hopfSpec_obj_X_hom_iff (P := @Flat) R H]
  rw [Flat.SpecMap_iff]
  exact RingHom.flat_algebraMap_iff.symm

/-- A Hopf spectrum is locally of finite presentation over its base exactly when its coordinate
algebra is finitely presented. -/
theorem algebraFinitePresentation_iff_locallyOfFinitePresentation_hopfSpec
    (R : Type u) [CommRing R] (H : CommHopfAlgCat.{u} R) :
    Algebra.FinitePresentation R H ↔
      LocallyOfFinitePresentation
        (((AlgebraicGeometry.hopfSpec (CommRingCat.of R)).obj (op H)).X.hom) := by
  rw [morphismProperty_hopfSpec_obj_X_hom_iff
    (P := @LocallyOfFinitePresentation) R H]
  rw [LocallyOfFinitePresentation.SpecMap_iff]
  exact RingHom.finitePresentation_algebraMap.symm

/-- For a finite Hopf algebra over a commutative ring, projectivity of the coordinate algebra is
equivalent to flatness and local finite presentation of its Hopf spectrum over the base. -/
theorem moduleProjective_iff_flat_and_locallyOfFinitePresentation_hopfSpec
    (R : Type u) [CommRing R] (H : CommHopfAlgCat.{u} R) [Module.Finite R H] :
    Module.Projective R H ↔
      Flat (((hopfSpec (CommRingCat.of R)).obj (op H)).X.hom) ∧
        LocallyOfFinitePresentation
          (((hopfSpec (CommRingCat.of R)).obj (op H)).X.hom) := by
  rw [← moduleFlat_iff_flat_hopfSpec, ←
    algebraFinitePresentation_iff_locallyOfFinitePresentation_hopfSpec]
  exact moduleProjective_iff_flat_and_finitePresentation R H

/-- The rank function of a finite flat Hopf spectrum is the local rank of its coordinate
algebra. -/
@[simp↓]
theorem finrank_hopfSpec (R : Type u) [CommRing R] (H : CommHopfAlgCat.{u} R)
    [Module.Finite R H] [Module.Flat R H] (x : PrimeSpectrum R) :
    (((hopfSpec (CommRingCat.of R)).obj (op H)).X.hom).finrank x =
      Module.rankAtStalk (R := R) H x := by
  let _ : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap R H))) :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  let _ : Flat (Spec.map (CommRingCat.ofHom (algebraMap R H))) :=
    (Flat.SpecMap_iff).mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  rw [hopfSpec_obj_X_hom, Scheme.Hom.finrank_comp_left_of_isIso]
  exact Scheme.Hom.finrank_SpecMap_algebraMap R H x

end TauCeti
