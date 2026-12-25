/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.BaseChange
public import TauCeti.Algebra.HopfAlgebra.FiniteDual.BaseChange.Basic
public import TauCeti.Algebra.HopfAlgebra.FiniteDual.CartierDuality.Basic

/-!
# Base change of finite locally free Cartier duality

Extension of scalars carries a finite locally free bicommutative Hopf algebra over `R` to one
over an `R`-algebra `S`, and `TauCeti.ConvolutionDual.baseChangeBialgEquiv` says that it commutes
with finite dualization. This file records both facts in the category
`TauCeti.FiniteLocallyFreeBicommutativeHopfAlgCat`, where Cartier duality lives. Compatibility with
pullback of the base is what makes Cartier duality usable on fibres and after field extension.

## Main declarations

* `TauCeti.finiteLocallyFreeBicommutativeHopfAlgProperty_baseChange`: scalar extension preserves
  finite local freeness and cocommutativity.
* `TauCeti.FiniteLocallyFreeBicommutativeHopfAlgCat.baseChange` and
  `TauCeti.FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeFunctor`: scalar extension of
  finite locally free bicommutative Hopf algebras, on objects and functorially.
* `TauCeti.FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeDualIso`: the scalar extension of
  a finite dual is the finite dual of the scalar extension, naturally by
  `baseChangeDualIso_hom_naturality` and bundled as `baseChangeDualNatIso`.
  The forward map projects to `baseChangeBialgEquiv` by `toBialgHom_baseChangeDualIso_hom`.
* `baseChangeTowerIso` compares iterated and direct scalar extension, naturally by
  `baseChangeTowerIso_hom_naturality`.
  `baseChangeTowerIso_inv_baseChangeDualIso_hom` gives compatibility with duality,
  and `baseChangeMap_evalIso_hom_baseChangeDualIso_hom` gives compatibility with evaluation.

The tower comparison and its projections follow
`TauCeti.FiniteTypeCommHopfAlgCat.baseChangeTowerIso` and its lemmas in
`TauCeti.Algebra.AlgebraicGroup.FiniteType.BaseChange`, here for finite locally free
bicommutative Hopf algebras.

## References

* W. C. Waterhouse, *Introduction to Affine Group Schemes*, Chapter 2.
-/

public section

open CategoryTheory Opposite

open scoped TensorProduct

namespace TauCeti

universe u

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]

/-- Scalar extension preserves finite local freeness and cocommutativity. -/
theorem finiteLocallyFreeBicommutativeHopfAlgProperty_baseChange
    (H : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R) :
    finiteLocallyFreeBicommutativeHopfAlgProperty S
      (CommHopfAlgCat.baseChange (K := S)
        ((finiteLocallyFreeBicommutativeHopfAlgProperty R).ι.obj H)) :=
  (finiteLocallyFreeBicommutativeHopfAlgProperty_iff S _).2
    ⟨inferInstanceAs (Module.Finite S (S ⊗[R] H)),
      inferInstanceAs (Module.Projective S (S ⊗[R] H)),
      inferInstanceAs (Coalgebra.IsCocomm S (S ⊗[R] H))⟩

namespace FiniteLocallyFreeBicommutativeHopfAlgCat

variable {R} in
/-- Scalar extension of a single finite locally free bicommutative Hopf algebra. -/
noncomputable abbrev baseChange (H : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R) :
    FiniteLocallyFreeBicommutativeHopfAlgCat.{u} S :=
  ⟨CommHopfAlgCat.baseChange (K := S)
      ((finiteLocallyFreeBicommutativeHopfAlgProperty R).ι.obj H),
    finiteLocallyFreeBicommutativeHopfAlgProperty_baseChange R S H⟩

variable {R} in
/-- Scalar extension of a morphism of finite locally free bicommutative Hopf algebras. -/
noncomputable abbrev baseChangeMap {H K : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R}
    (f : H ⟶ K) : baseChange S H ⟶ baseChange S K :=
  ObjectProperty.homMk (CommHopfAlgCat.baseChangeMap (K := S) f.hom)

variable {R} in
/-- The bialgebra morphism underlying `baseChangeMap` tensors the morphism with the identity on
the new base. -/
@[simp]
theorem toBialgHom_baseChangeMap {H K : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R}
    (f : H ⟶ K) :
    toBialgHom (baseChangeMap S f) =
      Bialgebra.TensorProduct.map (BialgHom.id S S) (toBialgHom f) :=
  CommHopfAlgCat.hom_baseChangeMap (K := S) f.hom

/-- Scalar extension of finite locally free bicommutative Hopf algebras.

The body is exposed so that `baseChangeFunctor R S ⋙ dualFunctor.rightOp` reduces to the finite
dual of a scalar extension, without which the components of `baseChangeDualNatIso` do not
typecheck. No other declaration here depends on that reduction. -/
@[expose]
noncomputable def baseChangeFunctor :
    FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R ⥤
      FiniteLocallyFreeBicommutativeHopfAlgCat.{u} S :=
  (finiteLocallyFreeBicommutativeHopfAlgProperty S).lift
    ((finiteLocallyFreeBicommutativeHopfAlgProperty R).ι ⋙
      CommHopfAlgCat.baseChangeFunctor (K := S))
    (finiteLocallyFreeBicommutativeHopfAlgProperty_baseChange R S)

/-- The object part of `baseChangeFunctor` is scalar extension. -/
@[simp]
theorem baseChangeFunctor_obj (H : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R) :
    (baseChangeFunctor R S).obj H = baseChange S H :=
  (rfl)

variable {R S} in
/-- The morphism part of `baseChangeFunctor` is scalar extension of morphisms. -/
@[simp]
theorem baseChangeFunctor_map {H K : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R}
    (f : H ⟶ K) :
    (baseChangeFunctor R S).map f = baseChangeMap S f :=
  (rfl)

variable {R S} in
/-- The scalar-extension functor tensors underlying bialgebra morphisms with the identity. -/
@[simp↓]
theorem toBialgHom_baseChangeFunctor_map
    {H K : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R} (f : H ⟶ K) :
    toBialgHom ((baseChangeFunctor R S).map f) =
      Bialgebra.TensorProduct.map (BialgHom.id S S) (toBialgHom f) :=
  rfl

/-- Forgetting finite local freeness and cocommutativity turns the restricted scalar extension
into the scalar extension of commutative Hopf algebras. -/
noncomputable def baseChangeFunctorCompιIso :
    baseChangeFunctor R S ⋙ (finiteLocallyFreeBicommutativeHopfAlgProperty S).ι ≅
      (finiteLocallyFreeBicommutativeHopfAlgProperty R).ι ⋙
        CommHopfAlgCat.baseChangeFunctor (K := S) :=
  (finiteLocallyFreeBicommutativeHopfAlgProperty S).liftCompιIso _ _

variable {R} in
/-- Scalar extension preserves identity morphisms of Hopf algebras. -/
@[simp]
theorem baseChangeMap_id (H : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R) :
    baseChangeMap S (𝟙 H) = 𝟙 (baseChange S H) := by
  -- The implicit endpoints are the scalar extensions by baseChangeFunctor_obj.
  simpa only [baseChangeFunctor_map] using! (baseChangeFunctor R S).map_id H

variable {R} in
/-- Scalar extension preserves composition of Hopf algebra morphisms. -/
@[simp]
theorem baseChangeMap_comp {A B C : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R}
    (f : A ⟶ B) (g : B ⟶ C) :
    baseChangeMap S (f ≫ g) = baseChangeMap S f ≫ baseChangeMap S g := by
  -- The implicit endpoints are the scalar extensions by baseChangeFunctor_obj.
  simpa only [baseChangeFunctor_map] using! (baseChangeFunctor R S).map_comp f g

variable {R}

/-- **Finite dualization commutes with extension of scalars.** -/
noncomputable def baseChangeDualIso (H : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R) :
    baseChange S (dual H) ≅ dual (baseChange S H) :=
  ObjectProperty.isoMk (finiteLocallyFreeBicommutativeHopfAlgProperty S)
    (_root_.CommHopfAlgCat.isoMk (ConvolutionDual.baseChangeBialgEquiv R S H))

/-- The bialgebra map underlying the finite-dual comparison is scalar extension of functionals. -/
@[simp]
theorem toBialgHom_baseChangeDualIso_hom (H : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R) :
    toBialgHom (baseChangeDualIso S H).hom =
      (ConvolutionDual.baseChangeBialgEquiv R S H).toBialgHom := by
  simp only [toBialgHom, baseChangeDualIso, ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom,
    _root_.CommHopfAlgCat.isoMk_hom, _root_.CommHopfAlgCat.hom_ofHom]

/-- The forward map of `baseChangeDualIso` sends a scalar-extended functional to the
scalar-extended evaluation it defines. This is not a `simp` lemma: the scalar-extended carrier
`(baseChange S H).obj` and the tensor product `S ⊗[R] H` are the same type but not the same
normal form, so the left-hand side is not in `simp`-normal form. -/
theorem baseChangeDualIso_hom_apply_tmul_apply_tmul
    (H : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R)
    (a b : S) (phi : ConvolutionDual R H) (x : H) :
    (((baseChangeDualIso S H).hom (a ⊗ₜ[R] phi)) :
        ConvolutionDual S (S ⊗[R] H)).ofConv (b ⊗ₜ[R] x) =
      a * b * algebraMap R S (phi.ofConv x) :=
  ConvolutionDual.baseChangeBialgEquiv_tmul_apply_tmul a b phi x

/-- Finite dualization and scalar extension commute naturally. -/
@[reassoc (attr := simp)]
theorem baseChangeDualIso_hom_naturality
    {H K : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R} (f : H ⟶ K) :
    baseChangeMap S (dualMap f) ≫ (baseChangeDualIso S H).hom =
      (baseChangeDualIso S K).hom ≫ dualMap (baseChangeMap S f) := by
  apply hom_ext
  exact (ConvolutionDual.baseChangeBialgEquiv_naturality (K := S) (toBialgHom f)).symm

/-- The inverse form of `baseChangeDualIso_hom_naturality`. -/
@[reassoc (attr := simp)]
theorem baseChangeDualIso_inv_naturality
    {H K : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R} (f : H ⟶ K) :
    (baseChangeDualIso S K).inv ≫ baseChangeMap S (dualMap f) =
      dualMap (baseChangeMap S f) ≫ (baseChangeDualIso S H).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  exact baseChangeDualIso_hom_naturality S f

variable (R)

/-- Finite dualization commutes with scalar extension, as a natural isomorphism of functors
`FiniteLocallyFreeBicommutativeHopfAlgCat R ⥤ (FiniteLocallyFreeBicommutativeHopfAlgCat S)ᵒᵖ`. -/
noncomputable def baseChangeDualNatIso :
    (dualFunctor (k := R)).rightOp ⋙ (baseChangeFunctor R S).op ≅
      baseChangeFunctor R S ⋙ (dualFunctor (k := S)).rightOp :=
  NatIso.ofComponents (fun H => (baseChangeDualIso S H).symm.op) fun f =>
    Quiver.Hom.unop_inj (baseChangeDualIso_inv_naturality S f)

/-- The components of `baseChangeDualNatIso` are the objectwise comparisons `baseChangeDualIso`.
They appear inverted because the natural isomorphism lands in an opposite category. -/
@[simp]
theorem baseChangeDualNatIso_hom_app (H : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R) :
    (baseChangeDualNatIso R S).hom.app H = (baseChangeDualIso S H).inv.op :=
  (rfl)

/-- The inverse components of `baseChangeDualNatIso` are the objectwise comparisons
`baseChangeDualIso`. -/
@[simp]
theorem baseChangeDualNatIso_inv_app (H : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R) :
    (baseChangeDualNatIso R S).inv.app H = (baseChangeDualIso S H).hom.op :=
  (rfl)

variable {R}

section Tower

variable (T : Type u) [CommRing T] (H : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R)
  [Algebra S T] [Algebra R T] [IsScalarTower R S T]

/-- The tower comparison for scalar extension of finite locally free bicommutative
Hopf algebras. -/
noncomputable def baseChangeTowerIso : baseChange T (baseChange S H) ≅ baseChange T H :=
  ObjectProperty.isoMk _ (CommHopfAlgCat.baseChangeTowerIso (E := S) R T H.obj)

/-- Forgetting the full subcategory recovers the Hopf algebra tower comparison. -/
@[simp]
theorem baseChangeTowerIso_hom_hom :
    (baseChangeTowerIso S T H).hom.hom =
      (CommHopfAlgCat.baseChangeTowerIso (E := S) R T H.obj).hom := by
  simp only [baseChangeTowerIso, ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom]

/-- The inverse comparison also lifts the one on commutative Hopf algebras. -/
@[simp]
theorem baseChangeTowerIso_inv_hom :
    (baseChangeTowerIso S T H).inv.hom =
      (CommHopfAlgCat.baseChangeTowerIso (E := S) R T H.obj).inv := by
  simp only [baseChangeTowerIso, ObjectProperty.isoMk_inv, ObjectProperty.homMk_hom]

/-- The tower comparison is natural in the Hopf algebra. -/
@[reassoc (attr := simp)]
theorem baseChangeTowerIso_hom_naturality
    {A B : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R} (f : A ⟶ B) :
    baseChangeMap T (baseChangeMap S f) ≫ (baseChangeTowerIso S T B).hom =
      (baseChangeTowerIso S T A).hom ≫ baseChangeMap T f := by
  apply ObjectProperty.hom_ext
  simp only [ObjectProperty.FullSubcategory.comp_hom, baseChangeTowerIso_hom_hom,
    baseChangeMap, ObjectProperty.homMk_hom]
  exact f.hom.baseChangeTowerIso_hom_naturality (E := S) (K := T)

variable (R) in
/-- Successive scalar extensions are naturally isomorphic to direct scalar extension. -/
noncomputable def baseChangeFunctorTowerIso :
    baseChangeFunctor R S ⋙ baseChangeFunctor S T ≅ baseChangeFunctor R T :=
  NatIso.ofComponents (fun H ↦ baseChangeTowerIso S T H)
    (fun f ↦ baseChangeTowerIso_hom_naturality S T f)

/-- The forward component is the scalar tower comparison. -/
@[simp] theorem baseChangeFunctorTowerIso_hom_app :
    (baseChangeFunctorTowerIso R S T).hom.app H = (baseChangeTowerIso S T H).hom := (rfl)

/-- The inverse component is the inverse scalar tower comparison. -/
@[simp] theorem baseChangeFunctorTowerIso_inv_app :
    (baseChangeFunctorTowerIso R S T).inv.app H = (baseChangeTowerIso S T H).inv := (rfl)

/-- Extending the finite dual through an intermediate ring agrees with extending it
directly, after identifying both the source and the argument of evaluation. -/
@[reassoc]
theorem baseChangeTowerIso_inv_baseChangeDualIso_hom :
    (baseChangeTowerIso S T (dual H)).inv ≫ baseChangeMap T (baseChangeDualIso S H).hom ≫
      (baseChangeDualIso T (baseChange S H)).hom ≫ dualMap (baseChangeTowerIso S T H).inv =
        (baseChangeDualIso T H).hom := by
  apply hom_ext
  simp only [toBialgHom_comp, toBialgHom_dualMap, toBialgHom_baseChangeMap,
    toBialgHom_baseChangeDualIso_hom]
  simp only [toBialgHom, baseChangeTowerIso_inv_hom, CommHopfAlgCat.hom_baseChangeTowerIso_inv]
  exact ConvolutionDual.baseChangeBialgEquiv_tower R T H S

/-- Extending evaluation agrees with evaluating on the extended functional. -/
@[reassoc]
theorem baseChangeMap_evalIso_hom_baseChangeDualIso_hom :
    baseChangeMap S (evalIso H).hom ≫ (baseChangeDualIso S (dual H)).hom =
      (evalIso (baseChange S H)).hom ≫ dualMap (baseChangeDualIso S H).hom := by
  apply hom_ext
  simp only [toBialgHom_comp, toBialgHom_dualMap, toBialgHom_baseChangeMap,
    toBialgHom_baseChangeDualIso_hom, toBialgHom_evalIso_hom]
  exact ConvolutionDual.baseChangeBialgEquiv_comp_evalBialgEquiv R S H

end Tower

end FiniteLocallyFreeBicommutativeHopfAlgCat

end TauCeti
