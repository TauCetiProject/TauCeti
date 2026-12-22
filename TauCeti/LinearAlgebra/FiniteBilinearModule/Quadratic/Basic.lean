/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Wentao Li
-/
module

public import TauCeti.LinearAlgebra.FiniteBilinearModule.Orthogonal.Complement
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.LinearAlgebra.QuadraticForm.Prod
public import Mathlib.LinearAlgebra.QuadraticForm.Radical
import Mathlib.Algebra.Group.Shrink
import Mathlib.Data.Fintype.Shrink

/-!
# Finite quadratic modules

A finite quadratic module is a finite abelian group equipped with a quadratic map to `ℚ/ℤ`.
It extends the finite bilinear module of its symmetric pairing, and the field `polar_eq_pairing'`
requires that stored pairing to be the polar form of the quadratic map, so the quadratic map
determines it. This file develops restriction, form negation, orthogonal products, morphisms,
isometries, quadratic-isotropic subgroups, and quadratic Lagrangians.

The convention is the half-norm convention used for discriminant forms: for an even integral
lattice the quadratic value of a dual class represented by `x` is `B(x, x) / 2` modulo `ℤ`, and
the polar pairing is therefore `B(x, y)` modulo `ℤ`.

## Main definitions

* `TauCeti.FiniteQuadraticModule`: a finite abelian group with an `AddCircle (1 : ℚ)`-valued
  quadratic map.
* `TauCeti.FiniteQuadraticModule.ofQuadraticMap`: the finite quadratic module presented by a
  quadratic map on a finite abelian group.
* `TauCeti.FiniteQuadraticModule.toFiniteBilinearModule`: the canonical polar bilinear module.
* `TauCeti.FiniteQuadraticModule.Hom`: a quadratic-map-preserving additive homomorphism.
* `TauCeti.FiniteQuadraticModule.Isometry`: a quadratic-map isometric equivalence.
* `TauCeti.FiniteQuadraticModule.Isometry.ofEq`: the identity isometry between equal finite
  quadratic modules.
* `TauCeti.FiniteQuadraticModule.Isometry.ofSubsingleton`: the unique isometry between two trivial
  finite quadratic modules.
* `TauCeti.FiniteQuadraticModule.shrink` and `TauCeti.FiniteQuadraticModule.shrinkIsometry`:
  universe shrinking for finite quadratic modules and the canonical isometry back to the original
  module.
* `TauCeti.FiniteQuadraticModule.restrictTopIsometry`,
  `TauCeti.FiniteQuadraticModule.restrictCongr`,
  `TauCeti.FiniteQuadraticModule.restrictProdIsometry` and
  `TauCeti.FiniteQuadraticModule.Isometry.restrict`: the restriction to the whole group,
  restrictions to equal subgroups, the restriction of an orthogonal product to a product subgroup,
  and the restriction of an isometry to subgroups it carries onto each other.
* `TauCeti.FiniteQuadraticModule.Hom.toIsometryOfNondegenerate`: a morphism from a
  nondegenerate source of the same finite cardinality, packaged as an isometry.
* `TauCeti.FiniteQuadraticModule.two_nsmul_eq_zero_of_quadratic_add_self_eq_zero`: a
  nondegenerate module whose quadratic form takes values in `½ℤ/ℤ` is killed by `2`.
* `TauCeti.FiniteQuadraticModule.IsIsotropic`: quadratic isotropy of an additive subgroup.
* `TauCeti.FiniteQuadraticModule.isIsotropic_prod_iff`: quadratic isotropy of a product subgroup
  in an orthogonal direct sum is quadratic isotropy of each factor subgroup.
* `TauCeti.FiniteQuadraticModule.isIsotropic_zmultiples_iff`: a cyclic subgroup is quadratically
  isotropic exactly when its generator is.
* `TauCeti.FiniteQuadraticModule.IsLagrangian`: a quadratic-isotropic subgroup equal to its
  bilinear orthogonal complement.

## References

* V. V. Nikulin, *Integral symmetric bilinear forms and some of their applications*, §1.1.
* W. Ebeling, *Lattices and Codes*, Chapter 1.
-/

public section

universe u v

namespace TauCeti

/-- A finite abelian group equipped with a quadratic map to `ℚ/ℤ`.

The associated bilinear pairing is required to be the polar form, so the quadratic map determines
all pairing values. -/
structure FiniteQuadraticModule extends toFiniteBilinearModule : FiniteBilinearModule where
  /-- The `ℚ/ℤ`-valued quadratic map. -/
  quadratic : QuadraticMap ℤ toFiniteBilinearModule.carrier (AddCircle (1 : ℚ))
  /-- The polar form is the stored bilinear pairing. -/
  polar_eq_pairing' : ∀ x y,
    QuadraticMap.polar quadratic x y = toFiniteBilinearModule.pairing x y

namespace FiniteQuadraticModule

/-- A finite quadratic module coerces to its underlying type. -/
instance : CoeSort FiniteQuadraticModule (Type u) :=
  ⟨fun A ↦ A.toFiniteBilinearModule.carrier⟩

/-- **The finite quadratic module presented by a quadratic map** on a finite abelian group.  The
pairing is the polar form, which is what the structure demands anyway, so no data beyond the
quadratic map is needed.

The definition is exposed so its carrier reduces to the given group when defining maps. -/
@[expose] def ofQuadraticMap {C : Type u} [AddCommGroup C] [Finite C]
    (q : QuadraticMap ℤ C (AddCircle (1 : ℚ))) : FiniteQuadraticModule where
  toFiniteBilinearModule := {
    carrier := C
    pairing := LinearMap.toAddMonoidHom'.comp q.polarBilin.toAddMonoidHom
    pairing_comm := fun x y ↦ QuadraticMap.polar_comm q x y }
  quadratic := q
  polar_eq_pairing' := fun _ _ ↦ (rfl)

@[simp]
theorem ofQuadraticMap_quadratic {C : Type u} [AddCommGroup C] [Finite C]
    (q : QuadraticMap ℤ C (AddCircle (1 : ℚ))) (x : C) :
    (ofQuadraticMap q).quadratic x = q x := (rfl)

@[simp]
theorem ofQuadraticMap_pairing {C : Type u} [AddCommGroup C] [Finite C]
    (q : QuadraticMap ℤ C (AddCircle (1 : ℚ))) (x y : C) :
    (ofQuadraticMap q).toFiniteBilinearModule.pairing x y = QuadraticMap.polar q x y := (rfl)

variable (A : FiniteQuadraticModule)

/-- The polar of the quadratic map is the pairing of the underlying finite bilinear module. -/
@[simp]
theorem polar_eq_pairing (x y : A) :
    QuadraticMap.polar A.quadratic x y = A.toFiniteBilinearModule.pairing x y :=
  A.polar_eq_pairing' x y

/-- The quadratic value of an integral combination `m • x + n • y`, expanded in terms of the
quadratic values of `x` and `y` and their pairing. -/
theorem quadratic_zsmul_add_zsmul (x y : A) (m n : ℤ) :
    A.quadratic (m • x + n • y) = (m * m) • A.quadratic x +
      (m * n) • A.toFiniteBilinearModule.pairing x y + (n * n) • A.quadratic y := by
  rw [QuadraticMap.map_add A.quadratic, QuadraticMap.map_smul, QuadraticMap.map_smul,
    QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, polar_eq_pairing, smul_smul]
  abel

/-- If `n` kills an element, then `2 * n` kills its quadratic value. -/
theorem two_mul_nsmul_quadratic_of_nsmul_eq_zero {n : ℕ} (x : A) (hx : n • x = 0) :
    (2 * n) • A.quadratic x = 0 := by
  rw [mul_nsmul, ← QuadraticMap.polar_self, polar_eq_pairing, ← map_nsmul, hx, map_zero]

/-- Twice the order of the underlying group kills every quadratic value. -/
theorem two_mul_natCard_nsmul_quadratic (x : A) :
    (2 * Nat.card A) • A.quadratic x = 0 :=
  A.two_mul_nsmul_quadratic_of_nsmul_eq_zero x (card_nsmul_eq_zero' (x := x))

/-- An odd natural number killing an element also kills its quadratic value. -/
theorem nsmul_quadratic_of_odd {n : ℕ} (hn : Odd n) (x : A) (hx : n • x = 0) :
    n • A.quadratic x = 0 := by
  have hsq : n • (n • A.quadratic x) = 0 := by
    rw [← mul_nsmul, ← Nat.cast_smul_eq_nsmul ℤ, Nat.cast_mul,
      ← A.quadratic.map_smul, Nat.cast_smul_eq_nsmul ℤ, hx, A.quadratic.map_zero]
  have htwo : 2 • (n • A.quadratic x) = 0 := by
    simpa only [mul_nsmul'] using A.two_mul_nsmul_quadratic_of_nsmul_eq_zero x hx
  exact (nsmul_eq_zero_iff_of_coprime hn.coprime_two_right).mp ⟨hsq, htwo⟩

/-- If the underlying group has odd order, that order kills every quadratic value. -/
theorem natCard_nsmul_quadratic_of_odd (hm : Odd (Nat.card A)) (x : A) :
    Nat.card A • A.quadratic x = 0 :=
  A.nsmul_quadratic_of_odd hm x (card_nsmul_eq_zero' (x := x))

/-- The bilinear map of the underlying finite bilinear module is exactly the polar bilinear map. -/
theorem toFiniteBilinearModule_toBilin :
    A.toFiniteBilinearModule.toBilin = A.quadratic.polarBilin := by
  ext x y
  rw [FiniteBilinearModule.toBilin_apply, QuadraticMap.polarBilin_apply_apply,
    A.polar_eq_pairing]

/-- A finite quadratic module is nondegenerate when its polar pairing is nondegenerate. -/
abbrev IsNondegenerate : Prop := A.toFiniteBilinearModule.IsNondegenerate

variable {A} in
/-- The quadratic radical of a nondegenerate finite quadratic module is trivial: an element of the
radical pairs to zero with everything under the polar pairing. -/
theorem IsNondegenerate.quadratic_radical_eq_bot (hA : A.IsNondegenerate) :
    A.quadratic.radical = ⊥ := by
  refine eq_bot_iff.2 fun x hx => (Submodule.mem_bot _).2 ?_
  refine FiniteBilinearModule.IsNondegenerate.eq_zero_of_forall_pairing_eq_zero
    (A := A.toFiniteBilinearModule) hA fun y => ?_
  rw [← A.polar_eq_pairing, ← QuadraticMap.polarBilin_apply_apply,
    LinearMap.mem_ker.1 (QuadraticMap.radical_le_ker_polarBilin hx), LinearMap.zero_apply]

/-! ## Morphisms and isometries -/

/-- A morphism of finite quadratic modules is an additive homomorphism preserving the quadratic
map.

This is Mathlib's `QuadraticMap.Isometry` applied to the stored quadratic maps. -/
abbrev Hom (A : FiniteQuadraticModule.{u}) (B : FiniteQuadraticModule.{v}) : Type (max u v) :=
  A.quadratic.Isometry B.quadratic

namespace Hom

variable {A : FiniteQuadraticModule.{u}} {B : FiniteQuadraticModule.{v}}
  {C : FiniteQuadraticModule}

/-- The identity morphism of a finite quadratic module. -/
def id (A : FiniteQuadraticModule) : Hom A A :=
  QuadraticMap.Isometry.id A.quadratic

/-- The composite of two finite quadratic module morphisms. -/
def comp (g : Hom B C) (f : Hom A B) : Hom A C :=
  QuadraticMap.Isometry.comp g f

/-- Two finite quadratic module morphisms are equal when they agree on every element. -/
@[ext]
theorem ext {f g : Hom A B} (h : ∀ x, f x = g x) : f = g :=
  QuadraticMap.Isometry.ext h

@[simp]
theorem id_apply (A : FiniteQuadraticModule) (x : A) : id A x = x :=
  (rfl)

@[simp]
theorem comp_apply (g : Hom B C) (f : Hom A B) (x : A) : g.comp f x = g (f x) :=
  (rfl)

@[simp]
theorem id_comp (f : Hom A B) : (id B).comp f = f :=
  QuadraticMap.Isometry.id_comp f

@[simp]
theorem comp_id (f : Hom A B) : f.comp (id A) = f :=
  QuadraticMap.Isometry.comp_id f

@[simp]
theorem comp_assoc {D : FiniteQuadraticModule} (h : Hom C D) (g : Hom B C) (f : Hom A B) :
    (h.comp g).comp f = h.comp (g.comp f) :=
  QuadraticMap.Isometry.comp_assoc h g f

/-- A morphism of finite quadratic modules preserves the canonical polar pairing. -/
@[simp]
theorem map_pairing (f : Hom A B) (x y : A) :
    B.toFiniteBilinearModule.pairing (f x) (f y) =
      A.toFiniteBilinearModule.pairing x y := by
  rw [← B.polar_eq_pairing, ← A.polar_eq_pairing]
  simp only [QuadraticMap.polar]
  rw [← map_add f, f.map_app, f.map_app, f.map_app]

/-- A quadratic-module morphism induces a morphism of the canonical polar bilinear modules. -/
def toFiniteBilinearModule (f : Hom A B) :
    FiniteBilinearModule.Hom A.toFiniteBilinearModule B.toFiniteBilinearModule where
  toAddMonoidHom := f.toLinearMap.toAddMonoidHom
  map_pairing' := f.map_pairing

@[simp]
theorem toFiniteBilinearModule_apply (f : Hom A B) (x : A) :
    f.toFiniteBilinearModule x = f x := (rfl)

/-- Forgetting the identity quadratic morphism gives the identity bilinear morphism. -/
@[simp]
theorem toFiniteBilinearModule_id (A : FiniteQuadraticModule) :
    (id A).toFiniteBilinearModule = FiniteBilinearModule.Hom.id A.toFiniteBilinearModule := by
  ext x
  rw [toFiniteBilinearModule_apply, id_apply, FiniteBilinearModule.Hom.id_apply]

/-- Forgetting a composite quadratic morphism gives the composite bilinear morphism. -/
@[simp]
theorem toFiniteBilinearModule_comp (g : Hom B C) (f : Hom A B) :
    (g.comp f).toFiniteBilinearModule =
      g.toFiniteBilinearModule.comp f.toFiniteBilinearModule := by
  ext x
  rw [toFiniteBilinearModule_apply, comp_apply, FiniteBilinearModule.Hom.comp_apply,
    toFiniteBilinearModule_apply, toFiniteBilinearModule_apply]

end Hom

/-- An isometry of finite quadratic modules is Mathlib's isometric equivalence of their quadratic
maps. -/
abbrev Isometry (A : FiniteQuadraticModule.{u}) (B : FiniteQuadraticModule.{v}) : Type (max u v) :=
  A.quadratic.IsometryEquiv B.quadratic

namespace Isometry

variable {A : FiniteQuadraticModule.{u}} {B : FiniteQuadraticModule.{v}}

/-- Applying a composite quadratic isometry applies its two factors in order. -/
@[simp]
theorem trans_apply {C : FiniteQuadraticModule} (f : Isometry A B) (g : Isometry B C) (x : A) :
    (f.trans g) x = g (f x) :=
  rfl

/-- The identity isometry between two equal finite quadratic modules. -/
def ofEq {A' : FiniteQuadraticModule.{u}} (h : A = A') : Isometry A A' :=
  h ▸ QuadraticMap.IsometryEquiv.refl A.quadratic

/-- The identity isometry between equal finite quadratic modules is the cast of carriers. -/
theorem ofEq_apply {A' : FiniteQuadraticModule.{u}} (h : A = A') (x : A) :
    ofEq h x = cast (congrArg (fun C : FiniteQuadraticModule.{u} ↦ (C : Type u)) h) x := by
  subst h
  rfl

/-- The identity isometry of a reflexive equality is the identity. -/
@[simp]
theorem ofEq_rfl : ofEq (rfl : A = A) = QuadraticMap.IsometryEquiv.refl A.quadratic :=
  (rfl)

/-- Composing two identity isometries of equal finite quadratic modules gives the identity isometry
of the composite equality. -/
@[simp]
theorem ofEq_trans {A₁ A₂ A₃ : FiniteQuadraticModule.{u}} (h₁ : A₁ = A₂) (h₂ : A₂ = A₃) :
    (ofEq h₁).trans (ofEq h₂) = ofEq (h₁.trans h₂) := by
  subst h₁ h₂
  -- `ofEq rfl` is `QuadraticMap.IsometryEquiv.refl`, whose self-composition is itself.
  rfl

/-- Applying two identity isometries of equal finite quadratic modules in succession agrees with
applying the composite identity isometry. -/
@[simp]
theorem ofEq_ofEq {A₁ A₂ A₃ : FiniteQuadraticModule.{u}} (h₁ : A₁ = A₂) (h₂ : A₂ = A₃) (x : A₁) :
    ofEq h₂ (ofEq h₁ x) = ofEq (h₁.trans h₂) x := by
  subst h₁ h₂
  -- `ofEq rfl` is the identity isometry, which acts as the identity function.
  rfl

/-- The inverse of the identity isometry along an equality is the identity isometry along the
symmetric equality. -/
@[simp]
theorem symm_ofEq {A' : FiniteQuadraticModule.{u}} (h : A = A') :
    (ofEq h).symm = ofEq h.symm := by
  subst h
  -- The inverse of `QuadraticMap.IsometryEquiv.refl` is definitionally itself.
  rfl

/-- Identifying the modules of a dependent family at equal indices with the same target module
produces the same element. -/
theorem ofEq_apply_eq {ι : Sort*} {F : ι → FiniteQuadraticModule.{u}} (w : ∀ i, F i)
    {a b : ι} (hab : a = b) {C : FiniteQuadraticModule.{u}} (ha : F a = C) (hb : F b = C) :
    ofEq ha (w a) = ofEq hb (w b) := by
  subst hab
  -- `ha` and `hb` now have the same source and target, so they coincide by proof irrelevance.
  rfl

/-- The isometry between two finite quadratic modules with at most one element. -/
def ofSubsingleton [Subsingleton A] [Subsingleton B] : Isometry A B where
  toLinearEquiv := LinearEquiv.ofSubsingleton _ _
  map_app' x := by simp [Subsingleton.elim x 0]

/-- A quadratic isometry is, after forgetting bijectivity, a morphism. -/
def toHom (f : Isometry A B) : Hom A B :=
  f.toIsometry

@[simp]
theorem toHom_apply (f : Isometry A B) (x : A) : f.toHom x = f x := (rfl)

/-- The additive homomorphism underlying `f.toHom` is that of the additive equivalence of `f`. -/
@[simp]
theorem toHom_toAddMonoidHom (f : Isometry A B) :
    ((f.toHom : Hom A B) : A →+ B) = (f.toAddEquiv : A →+ B) := (rfl)

/-- Forgetting the identity quadratic isometry gives the identity quadratic morphism. -/
@[simp]
theorem refl_toHom (A : FiniteQuadraticModule) :
    toHom (QuadraticMap.IsometryEquiv.refl A.quadratic) = Hom.id A := by
  ext
  rfl

/-- Forgetting a composite quadratic isometry gives the composite quadratic morphism. -/
@[simp]
theorem trans_toHom {C : FiniteQuadraticModule} (f : Isometry A B) (g : Isometry B C) :
    toHom (f.trans g) = g.toHom.comp f.toHom := by
  ext
  rfl

/-- The underlying morphism of a quadratic isometry is bijective. -/
theorem toHom_bijective (f : Isometry A B) : Function.Bijective f.toHom := by
  simpa only [Function.Bijective, Function.Injective, Function.Surjective, toHom_apply,
    QuadraticMap.IsometryEquiv.coe_toLinearEquiv] using f.toLinearEquiv.bijective

/-- A quadratic isometry induces an isometry of the canonical polar bilinear modules. -/
def toFiniteBilinearModule (f : Isometry A B) :
    FiniteBilinearModule.Isometry A.toFiniteBilinearModule B.toFiniteBilinearModule where
  toAddEquiv := f.toLinearEquiv.toAddEquiv
  map_pairing' := f.toHom.map_pairing

/-- The induced bilinear isometry has the same underlying additive equivalence. -/
@[simp]
theorem toFiniteBilinearModule_toAddEquiv (f : Isometry A B) :
    f.toFiniteBilinearModule.toAddEquiv = f.toAddEquiv := (rfl)

/-- An element is orthogonal to the image of a subgroup under a quadratic isometry exactly
when its inverse image is orthogonal to the subgroup. -/
theorem mem_orthogonalComplement_map_iff (f : Isometry A B) {H : AddSubgroup A} {y : B} :
    y ∈ B.toFiniteBilinearModule.orthogonalComplement (H.map f.toAddEquiv) ↔
      f.symm y ∈ A.toFiniteBilinearModule.orthogonalComplement H := by
  have h := f.toFiniteBilinearModule.map_orthogonalComplement (H := H)
  rw [toFiniteBilinearModule_toAddEquiv] at h
  rw [← h]
  -- In the mapped subgroup, the coercion of `f.toAddEquiv` unfolds to its `toAddMonoidHom`,
  -- which is the homomorphism in `AddSubgroup.mem_map_equiv`.
  exact AddSubgroup.mem_map_equiv (f := f.toAddEquiv)
    (K := A.toFiniteBilinearModule.orthogonalComplement H) (x := y)

/-- Nondegeneracy transfers along a quadratic isometry. -/
theorem isNondegenerate (f : Isometry A B) (hA : A.IsNondegenerate) : B.IsNondegenerate :=
  f.toFiniteBilinearModule.isNondegenerate hA

/-- Nondegeneracy is invariant under quadratic isometry. -/
theorem isNondegenerate_iff (f : Isometry A B) : A.IsNondegenerate ↔ B.IsNondegenerate :=
  f.toFiniteBilinearModule.isNondegenerate_iff

end Isometry

namespace Hom

variable {A : FiniteQuadraticModule.{u}} {B : FiniteQuadraticModule.{v}}

/-- A quadratic morphism from a nondegenerate finite module is injective. -/
theorem injective (f : Hom A B) (hA : A.IsNondegenerate) : Function.Injective f :=
  fun x y hxy ↦ FiniteBilinearModule.Hom.injective f.toFiniteBilinearModule hA
    ((toFiniteBilinearModule_apply f x).trans
      (hxy.trans (toFiniteBilinearModule_apply f y).symm))

/-- A bijective morphism of finite quadratic modules is an isometry. -/
noncomputable def toIsometry (f : Hom A B) (hf : Function.Bijective f) : Isometry A B where
  toLinearEquiv := (AddEquiv.ofBijective f.toLinearMap.toAddMonoidHom hf).toIntLinearEquiv
  map_app' := f.map_app

@[simp]
theorem toIsometry_apply (f : Hom A B) (hf : Function.Bijective f) (x : A) :
    f.toIsometry hf x = f x := (rfl)

/-- Forgetting a bijective morphism after packaging it as an isometry recovers the morphism. -/
@[simp]
theorem toIsometry_toHom (f : Hom A B) (hf : Function.Bijective f) :
    (f.toIsometry hf).toHom = f := by
  ext
  rfl

/-- A quadratic morphism from a nondegenerate source is an isometry when the two
finite modules have the same cardinality. -/
noncomputable def toIsometryOfNondegenerate (f : Hom A B) (hA : A.IsNondegenerate)
    (hcard : Nat.card A = Nat.card B) : Isometry A B :=
  f.toIsometry ((Nat.bijective_iff_injective_and_card f).mpr ⟨f.injective hA, hcard⟩)

/-- Packaging the morphism with nondegeneracy and equal cardinality preserves its action. -/
@[simp]
theorem toIsometryOfNondegenerate_apply (f : Hom A B) (hA : A.IsNondegenerate)
    (hcard : Nat.card A = Nat.card B) (x : A) :
    f.toIsometryOfNondegenerate hA hcard x = f x :=
  toIsometry_apply f _ x

/-- Forgetting the isometry constructed from nondegeneracy recovers the morphism. -/
@[simp]
theorem toIsometryOfNondegenerate_toHom (f : Hom A B) (hA : A.IsNondegenerate)
    (hcard : Nat.card A = Nat.card B) :
    (f.toIsometryOfNondegenerate hA hcard).toHom = f :=
  toIsometry_toHom f _

end Hom

namespace Isometry

variable {A : FiniteQuadraticModule.{u}} {B : FiniteQuadraticModule.{v}}

/-- Packaging the underlying morphism of an isometry recovers the isometry. -/
@[simp]
theorem toHom_toIsometry (f : Isometry A B) :
    f.toHom.toIsometry f.toHom_bijective = f :=
  DFunLike.ext _ _ fun _ ↦ rfl

end Isometry

/-! ## Canonical constructions -/

/-- **Universe shrinking for finite quadratic modules.** Every finite quadratic module is finite
and therefore `Small` in any universe `v`, so its group and quadratic form transfer to
`Shrink.{v} A` in `Type v`. -/
noncomputable def shrink (A : FiniteQuadraticModule.{u}) : FiniteQuadraticModule.{v} :=
  ofQuadraticMap (A.quadratic.comp (Shrink.addEquiv.{v} (α := A)).toIntLinearEquiv.toLinearMap)

/-- The canonical isometry between the universe-shrunk module `A.shrink` and `A`. -/
noncomputable def shrinkIsometry (A : FiniteQuadraticModule.{u}) :
    Isometry (A.shrink : FiniteQuadraticModule.{v}) A where
  toLinearEquiv := Shrink.addEquiv.toIntLinearEquiv
  map_app' _ := rfl

/-- Restrict a finite quadratic module to an additive subgroup.

No nondegeneracy conclusion is asserted: the polar pairing can become degenerate after
restriction. -/
@[expose] def restrict (H : AddSubgroup A) : FiniteQuadraticModule where
  toFiniteBilinearModule := A.toFiniteBilinearModule.restrict H
  quadratic := A.quadratic.restrict H.toIntSubmodule
  polar_eq_pairing' x y := by
    rw [FiniteBilinearModule.restrict_pairing, ← A.polar_eq_pairing]
    rfl

@[simp]
theorem restrict_quadratic (H : AddSubgroup A) (x : H) :
    (A.restrict H).quadratic x = A.quadratic x.val := by
  rfl

@[simp]
theorem restrict_pairing (H : AddSubgroup A) (x y : H) :
    (A.restrict H).toFiniteBilinearModule.pairing x y =
      A.toFiniteBilinearModule.pairing x.val y.val := by
  rfl

/-- Taking the polar bilinear module commutes with restriction. -/
@[simp]
theorem restrict_toFiniteBilinearModule (H : AddSubgroup A) :
    (A.restrict H).toFiniteBilinearModule = A.toFiniteBilinearModule.restrict H := by
  rfl

/-- The inclusion of a restricted finite quadratic module into the original module. -/
def restrictHom (H : AddSubgroup A) : Hom (restrict A H) A where
  toLinearMap := H.toIntSubmodule.subtype
  map_app' _ := rfl

@[simp]
theorem restrictHom_apply (H : AddSubgroup A) (x : H) : A.restrictHom H x = x := (rfl)

/-- Forgetting the quadratic structure of a restriction inclusion gives the bilinear restriction
inclusion. -/
@[simp]
theorem restrictHom_toFiniteBilinearModule (H : AddSubgroup A) :
    (A.restrictHom H).toFiniteBilinearModule = A.toFiniteBilinearModule.restrictHom H := by
  ext x
  calc
    (A.restrictHom H).toFiniteBilinearModule x = A.restrictHom H x :=
      Hom.toFiniteBilinearModule_apply _ _
    _ = x.val := restrictHom_apply A H x
    _ = A.toFiniteBilinearModule.restrictHom H x :=
      (FiniteBilinearModule.restrictHom_apply _ H x).symm

/-- The restriction of a finite quadratic module to the whole group is isometric to the module,
through Mathlib's `AddSubgroup.topEquiv`. -/
def restrictTopIsometry : Isometry (A.restrict ⊤) A where
  toLinearEquiv := AddSubgroup.topEquiv.toIntLinearEquiv
  map_app' _ := rfl

@[simp]
theorem restrictTopIsometry_apply (x : A.restrict ⊤) :
    A.restrictTopIsometry x = A.restrictHom ⊤ x := (rfl)

/-- Restrictions of a finite quadratic module to equal subgroups are isometric, through Mathlib's
`AddEquiv.addSubgroupCongr`. -/
def restrictCongr {H K : AddSubgroup A} (h : H = K) : Isometry (A.restrict H) (A.restrict K) where
  toLinearEquiv := (AddEquiv.addSubgroupCongr h).toIntLinearEquiv
  map_app' _ := rfl

@[simp]
theorem restrictHom_restrictCongr_apply {H K : AddSubgroup A} (h : H = K) (x : A.restrict H) :
    A.restrictHom K (A.restrictCongr h x) = A.restrictHom H x := (rfl)

variable {A} in
/-- **Restriction of an isometry.** An isometry `f : A ≃ B` carrying the subgroup `H` onto the
subgroup `K`, in the sense that `f x ∈ K ↔ x ∈ H`, restricts to an isometry of the restrictions to
`H` and `K`. -/
def Isometry.restrict {B : FiniteQuadraticModule.{v}} (f : Isometry A B) {H : AddSubgroup A}
    {K : AddSubgroup B} (h : ∀ x, f x ∈ K ↔ x ∈ H) : Isometry (A.restrict H) (B.restrict K) where
  toLinearEquiv :=
    -- `f` maps `H` onto `K`: every `y ∈ K` is the image of `f.symm y ∈ H`.
    have hHK : H.map f.toLinearEquiv.toAddEquiv = K := AddSubgroup.ext fun y ↦ by
      rw [AddSubgroup.mem_map]
      exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (h x).2 hx,
        fun hy ↦ ⟨f.symm y, (h _).1 (by rwa [f.apply_symm_apply]), f.apply_symm_apply y⟩⟩
    ((f.toLinearEquiv.toAddEquiv.addSubgroupMap H).trans
      (AddEquiv.addSubgroupCongr hHK)).toIntLinearEquiv
  map_app' x := f.map_app x.val

variable {A} in
/-- The restriction of an isometry acts as the isometry on the underlying elements. -/
@[simp]
theorem Isometry.restrictHom_restrict_apply {B : FiniteQuadraticModule.{v}} (f : Isometry A B)
    {H : AddSubgroup A} {K : AddSubgroup B} (h : ∀ x, f x ∈ K ↔ x ∈ H) (x : A.restrict H) :
    B.restrictHom K (f.restrict h x) = f (A.restrictHom H x) := (rfl)

/-- Negate the quadratic map of a finite quadratic module. -/
@[expose] def neg : FiniteQuadraticModule where
  toFiniteBilinearModule := A.toFiniteBilinearModule.neg
  quadratic := -A.quadratic
  polar_eq_pairing' x y := by
    rw [FiniteBilinearModule.neg_pairing, ← A.polar_eq_pairing]
    exact QuadraticMap.polar_neg A.quadratic x y

@[simp]
theorem neg_quadratic (x : A) : A.neg.quadratic x = -A.quadratic x := by
  rfl

@[simp]
theorem neg_pairing (x y : A) :
    A.neg.toFiniteBilinearModule.pairing x y =
      -A.toFiniteBilinearModule.pairing x y := by
  rfl

/-- Taking the polar bilinear module commutes with form negation. -/
@[simp]
theorem neg_toFiniteBilinearModule :
    A.neg.toFiniteBilinearModule = A.toFiniteBilinearModule.neg := by
  rfl

/-- Form negation preserves nondegeneracy. -/
@[simp]
theorem isNondegenerate_neg : A.neg.IsNondegenerate ↔ A.IsNondegenerate :=
  A.toFiniteBilinearModule.isNondegenerate_neg

/-- The orthogonal product of two finite quadratic modules.

Reducible, exactly as `TauCeti.FiniteBilinearModule.prod` is, so that the carrier of an orthogonal
product reduces to the product of the carriers and a subgroup of that product is a subgroup of the
orthogonal product without further coercion. -/
abbrev prod (B : FiniteQuadraticModule) : FiniteQuadraticModule where
  toFiniteBilinearModule := A.toFiniteBilinearModule.prod B.toFiniteBilinearModule
  quadratic := A.quadratic.prod B.quadratic
  polar_eq_pairing' x y := by
    rw [FiniteBilinearModule.prod_pairing, ← A.polar_eq_pairing, ← B.polar_eq_pairing]
    exact QuadraticMap.polar_prod A.quadratic B.quadratic x y

theorem prod_quadratic (B : FiniteQuadraticModule) (x : A) (y : B) :
    (A.prod B).quadratic (x, y) = A.quadratic x + B.quadratic y := by
  rfl

theorem prod_pairing (B : FiniteQuadraticModule) (x y : A.carrier × B.carrier) :
    (A.prod B).toFiniteBilinearModule.pairing x y =
      A.toFiniteBilinearModule.pairing x.1 y.1 +
        B.toFiniteBilinearModule.pairing x.2 y.2 := by
  rfl

/-- Taking the polar bilinear module commutes with orthogonal products. -/
@[simp]
theorem prod_toFiniteBilinearModule (B : FiniteQuadraticModule) :
    (A.prod B).toFiniteBilinearModule =
      A.toFiniteBilinearModule.prod B.toFiniteBilinearModule := by
  rfl

/-- An orthogonal product is nondegenerate exactly when both factors are nondegenerate. -/
@[simp]
theorem isNondegenerate_prod (B : FiniteQuadraticModule) :
    (A.prod B).IsNondegenerate ↔ A.IsNondegenerate ∧ B.IsNondegenerate :=
  A.toFiniteBilinearModule.isNondegenerate_prod B.toFiniteBilinearModule

/-- **Restriction of an orthogonal product to a product subgroup.** The restriction of `A ⊕ B` to
`H × K` is the orthogonal product of the restrictions to `H` and to `K`, through Mathlib's
`AddSubgroup.prodEquiv`. -/
def restrictProdIsometry {B : FiniteQuadraticModule} (H : AddSubgroup A) (K : AddSubgroup B) :
    Isometry ((A.prod B).restrict (H.prod K)) ((A.restrict H).prod (B.restrict K)) where
  toLinearEquiv := (AddSubgroup.prodEquiv H K).toIntLinearEquiv
  map_app' _ := rfl

/-- The first component of `restrictProdIsometry` is the first coordinate. -/
@[simp]
theorem restrictHom_restrictProdIsometry_apply_fst {B : FiniteQuadraticModule} (H : AddSubgroup A)
    (K : AddSubgroup B) (x : (A.prod B).restrict (H.prod K)) :
    A.restrictHom H (A.restrictProdIsometry H K x).1 = ((A.prod B).restrictHom (H.prod K) x).1 :=
  (rfl)

/-- The second component of `restrictProdIsometry` is the second coordinate. -/
@[simp]
theorem restrictHom_restrictProdIsometry_apply_snd {B : FiniteQuadraticModule} (H : AddSubgroup A)
    (K : AddSubgroup B) (x : (A.prod B).restrict (H.prod K)) :
    B.restrictHom K (A.restrictProdIsometry H K x).2 = ((A.prod B).restrictHom (H.prod K) x).2 :=
  (rfl)

/-! ## Quadratic forms with values in `½ℤ/ℤ` -/

variable {A} in
/-- A nondegenerate module whose quadratic form takes values in `½ℤ/ℤ` is killed by `2`: the
pairing `q(x + y) - q(x) - q(y)` is then killed by `2`. -/
theorem two_nsmul_eq_zero_of_quadratic_add_self_eq_zero (hA : A.IsNondegenerate)
    (hq : ∀ x : A, A.quadratic x + A.quadratic x = 0) (x : A) : 2 • x = 0 := by
  refine FiniteBilinearModule.IsNondegenerate.eq_zero_of_forall_pairing_eq_zero hA fun y ↦ ?_
  rw [FiniteBilinearModule.pairing_nsmul_left, ← polar_eq_pairing, QuadraticMap.polar, two_nsmul]
  calc _ = (A.quadratic (x + y) + A.quadratic (x + y)) - (A.quadratic x + A.quadratic x) -
        (A.quadratic y + A.quadratic y) := by abel
    _ = 0 := by rw [hq, hq, hq, sub_zero, sub_zero]

variable {A} in
/-- Isometric modules have quadratic forms with values in `½ℤ/ℤ` together. -/
theorem Isometry.forall_quadratic_add_self_eq_zero_iff {B : FiniteQuadraticModule}
    (f : Isometry A B) :
    (∀ x : A, A.quadratic x + A.quadratic x = 0) ↔
      ∀ y : B, B.quadratic y + B.quadratic y = 0 := by
  refine ⟨fun h y ↦ ?_, fun h x ↦ ?_⟩
  · rw [← f.apply_symm_apply y, f.map_app]
    exact h _
  · rw [← f.map_app]
    exact h _

/-- An orthogonal product has quadratic form with values in `½ℤ/ℤ` exactly when both factors
do. -/
theorem forall_quadratic_add_self_eq_zero_prod_iff (B : FiniteQuadraticModule) :
    (∀ z : A.prod B, (A.prod B).quadratic z + (A.prod B).quadratic z = 0) ↔
      (∀ x : A, A.quadratic x + A.quadratic x = 0) ∧
        ∀ y : B, B.quadratic y + B.quadratic y = 0 := by
  refine ⟨fun h ↦ ⟨fun x ↦ ?_, fun y ↦ ?_⟩, fun h z ↦ ?_⟩
  · simpa [prod_quadratic] using h (x, 0)
  · simpa [prod_quadratic] using h (0, y)
  · rw [prod_quadratic, add_add_add_comm, h.1, h.2, add_zero]

/-! ## Quadratic isotropy -/

/-- An element of a finite quadratic module is isotropic when its quadratic value vanishes. -/
def IsIsotropicElem (x : A) : Prop := A.quadratic x = 0

/-- Quadratic isotropy of an element, unfolded to its defining property. -/
theorem isIsotropicElem_def (x : A) : A.IsIsotropicElem x ↔ A.quadratic x = 0 :=
  Iff.rfl

/-- Zero is quadratically isotropic. -/
@[simp]
theorem isIsotropicElem_zero : A.IsIsotropicElem 0 := by
  simp [IsIsotropicElem]

/-- Negating an element preserves quadratic isotropy. -/
@[simp]
theorem isIsotropicElem_neg (x : A) : A.IsIsotropicElem (-x) ↔ A.IsIsotropicElem x := by
  simp [IsIsotropicElem]

variable {A} in
/-- A morphism of finite quadratic modules preserves and reflects isotropic elements. -/
@[simp]
theorem Hom.isIsotropicElem_iff {B : FiniteQuadraticModule} (f : Hom A B) (x : A) :
    B.IsIsotropicElem (f x) ↔ A.IsIsotropicElem x := by
  simp [IsIsotropicElem]

variable {A} in
/-- A quadratic isometry preserves and reflects isotropic elements. -/
@[simp]
theorem Isometry.isIsotropicElem_iff {B : FiniteQuadraticModule} (f : Isometry A B) (x : A) :
    B.IsIsotropicElem (f x) ↔ A.IsIsotropicElem x := by
  rw [← f.toHom_apply]
  exact f.toHom.isIsotropicElem_iff x

/-- Form negation preserves quadratic isotropy. -/
@[simp]
theorem isIsotropicElem_neg_module (x : A) : A.neg.IsIsotropicElem x ↔ A.IsIsotropicElem x := by
  simp [IsIsotropicElem]

/-- An element of an orthogonal product is quadratically isotropic exactly when the sum of its
quadratic values vanishes. -/
@[simp]
theorem isIsotropicElem_prod (B : FiniteQuadraticModule) (x : A) (y : B) :
    (A.prod B).IsIsotropicElem (x, y) ↔ A.quadratic x + B.quadratic y = 0 := by
  simp [IsIsotropicElem]

/-- A subgroup is quadratically isotropic when the quadratic map vanishes on it. -/
def IsIsotropic (H : AddSubgroup A) : Prop := ∀ x ∈ H, A.quadratic x = 0

/-- Quadratic isotropy of a subgroup, unfolded to its defining property. -/
theorem isIsotropic_def {H : AddSubgroup A} :
    A.IsIsotropic H ↔ ∀ x ∈ H, A.quadratic x = 0 :=
  Iff.rfl

variable {A} in
/-- The image of a subgroup under a morphism of finite quadratic modules is quadratically
isotropic exactly when the subgroup is. -/
@[simp]
theorem Hom.isIsotropic_map_iff {B : FiniteQuadraticModule} (f : Hom A B) (H : AddSubgroup A) :
    B.IsIsotropic (H.map (f : A →+ B)) ↔ A.IsIsotropic H := by
  simp only [IsIsotropic]
  constructor
  · intro hH x hx
    rw [← f.map_app x]
    exact hH (f x) ⟨x, hx, rfl⟩
  · intro hH y hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact (f.map_app x).trans (hH x hx)

variable {A} in
/-- A quadratic isometry transports quadratic isotropy of a subgroup, stated for the image under
its additive equivalence. -/
@[simp]
theorem Isometry.isIsotropic_map_iff {B : FiniteQuadraticModule} (f : Isometry A B)
    (H : AddSubgroup A) :
    B.IsIsotropic (H.map f.toAddEquiv) ↔ A.IsIsotropic H := by
  rw [← f.toHom_toAddMonoidHom]
  exact f.toHom.isIsotropic_map_iff H

variable {A} in
/-- A quadratic isometry carrying `H` onto `K` transports quadratic isotropy from `H` to `K`. -/
theorem Isometry.isIsotropic_of_map_eq {B : FiniteQuadraticModule} (f : Isometry A B)
    {H : AddSubgroup A} {K : AddSubgroup B} (hH : A.IsIsotropic H) (h : H.map f.toAddEquiv = K) :
    B.IsIsotropic K := by
  rw [← h, f.isIsotropic_map_iff]
  exact hH

/-- An element of a quadratically isotropic subgroup is isotropic. -/
theorem isIsotropicElem_of_mem_isIsotropic {H : AddSubgroup A} (hH : A.IsIsotropic H)
    {x : A} (hx : x ∈ H) : A.IsIsotropicElem x :=
  hH x hx

variable {A} in
/-- Quadratic isotropy passes to additive subgroups. -/
theorem IsIsotropic.mono {H K : AddSubgroup A} (hK : A.IsIsotropic K) (h : H ≤ K) :
    A.IsIsotropic H := fun x hx ↦ hK x (h hx)

variable {A} in
/-- An isotropic subgroup remains isotropic upon restriction to any subgroup. -/
theorem IsIsotropic.addSubgroupOf {H : AddSubgroup A} (hH : A.IsIsotropic H) (K : AddSubgroup A) :
    (A.restrict K).IsIsotropic (H.addSubgroupOf K) := by
  refine (isIsotropic_def _).mpr fun x hx ↦ ?_
  rw [A.restrict_quadratic K (x : K)]
  exact A.isIsotropic_def.mp hH x.val (AddSubgroup.mem_addSubgroupOf.mp hx)

/-- The trivial subgroup is quadratically isotropic. -/
@[simp]
theorem isIsotropic_bot : A.IsIsotropic ⊥ := by
  simp [IsIsotropic]

/-- **The cyclic subgroup generated by `x` is quadratically isotropic if and only if `x` is**,
since `q(m • x) = m² q(x)`. -/
theorem isIsotropic_zmultiples_iff (x : A) :
    A.IsIsotropic (AddSubgroup.zmultiples x) ↔ A.IsIsotropicElem x := by
  refine ⟨fun h ↦ h x (AddSubgroup.mem_zmultiples x), fun h y hy ↦ ?_⟩
  obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hy
  rw [QuadraticMap.map_smul, (isIsotropicElem_def A x).mp h, smul_zero]

/-- **Quadratic isotropy of a product subgroup is componentwise.** -/
@[simp]
theorem isIsotropic_prod_iff (B : FiniteQuadraticModule) (H : AddSubgroup A)
    (K : AddSubgroup B) :
    (A.prod B).IsIsotropic (H.prod K) ↔ A.IsIsotropic H ∧ B.IsIsotropic K := by
  simp only [isIsotropic_def]
  constructor
  · intro h
    refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · have hx' := h (x, 0) (AddSubgroup.mem_prod.mpr ⟨hx, K.zero_mem⟩)
      rwa [A.prod_quadratic B, B.quadratic.map_zero, add_zero] at hx'
    · have hy' := h (0, y) (AddSubgroup.mem_prod.mpr ⟨H.zero_mem, hy⟩)
      rwa [A.prod_quadratic B, A.quadratic.map_zero, zero_add] at hy'
  · rintro ⟨hH, hK⟩ ⟨x, y⟩ hxy
    rw [AddSubgroup.mem_prod] at hxy
    rw [A.prod_quadratic B, hH x hxy.1, hK y hxy.2, add_zero]

/-- A subgroup is quadratically isotropic exactly when the restricted quadratic map is zero. -/
theorem isIsotropic_iff_restrict_eq_zero (H : AddSubgroup A) :
    A.IsIsotropic H ↔ (A.restrict H).quadratic = 0 := by
  constructor
  · intro hH
    ext x
    exact hH x.val x.property
  · intro h x hx
    rw [← A.restrict_quadratic H (⟨x, hx⟩ : H), h]
    rfl

variable {A} in
/-- Quadratic isotropy implies bilinear isotropy for the polar pairing. -/
theorem IsIsotropic.toFiniteBilinearModule {H : AddSubgroup A} (hH : A.IsIsotropic H) :
    A.toFiniteBilinearModule.IsIsotropic H := by
  rw [A.toFiniteBilinearModule.isIsotropic_iff_le_orthogonalComplement]
  intro x hx
  rw [A.toFiniteBilinearModule.mem_orthogonalComplement_iff]
  intro y hy
  rw [← A.polar_eq_pairing]
  simp only [QuadraticMap.polar, hH x hx, hH y hy,
    hH (x + y) (H.add_mem hx hy), sub_zero]

variable {A} in
/-- A quadratically isotropic subgroup is contained in its bilinear orthogonal complement. -/
theorem IsIsotropic.le_orthogonalComplement {H : AddSubgroup A} (hH : A.IsIsotropic H) :
    H ≤ A.toFiniteBilinearModule.orthogonalComplement H :=
  A.toFiniteBilinearModule.isIsotropic_iff_le_orthogonalComplement H |>.mp
    hH.toFiniteBilinearModule

/-- **The subgroup generated by a set is quadratically isotropic if and only if the generators
are isotropic and pairwise orthogonal**, since `q(x + y) = q(x) + q(y) + b(x, y)`. -/
theorem isIsotropic_closure_iff {S : Set A} :
    A.IsIsotropic (AddSubgroup.closure S) ↔
      (∀ x ∈ S, A.quadratic x = 0) ∧
        ∀ x ∈ S, ∀ y ∈ S, A.toFiniteBilinearModule.pairing x y = 0 := by
  rw [← A.toFiniteBilinearModule.isIsotropic_closure_iff]
  refine ⟨fun h ↦ ⟨fun x hx ↦ h x (AddSubgroup.subset_closure hx), h.toFiniteBilinearModule⟩,
    fun ⟨hq, hb⟩ x hx ↦ ?_⟩
  rw [FiniteBilinearModule.isIsotropic_def] at hb
  induction hx using AddSubgroup.closure_induction with
  | mem x hx => exact hq x hx
  | zero => exact A.quadratic.map_zero
  | add x y hx hy ihx ihy =>
    rw [QuadraticMap.map_add A.quadratic, ihx, ihy, polar_eq_pairing, hb x hx y hy, add_zero,
      add_zero]
  | neg x _ ih => rw [QuadraticMap.map_neg, ih]

/-- A quadratic Lagrangian is a quadratically isotropic subgroup which is Lagrangian for the
polar bilinear pairing. -/
def IsLagrangian (H : AddSubgroup A) : Prop :=
  A.IsIsotropic H ∧ A.toFiniteBilinearModule.IsLagrangian H

/-- The quadratic Lagrangian condition, unfolded to its two defining properties. -/
theorem isLagrangian_def (H : AddSubgroup A) :
    A.IsLagrangian H ↔
      A.IsIsotropic H ∧ A.toFiniteBilinearModule.IsLagrangian H := Iff.rfl

variable {A} in
/-- A quadratic isometry transports quadratic Lagrangian subgroups. -/
@[simp]
theorem Isometry.isLagrangian_map_iff {B : FiniteQuadraticModule} (f : Isometry A B)
    (H : AddSubgroup A) :
    B.IsLagrangian (H.map f.toAddEquiv) ↔ A.IsLagrangian H := by
  rw [IsLagrangian, IsLagrangian, f.isIsotropic_map_iff]
  rw [← f.toFiniteBilinearModule_toAddEquiv,
    f.toFiniteBilinearModule.isLagrangian_map_iff]

variable {A} in
/-- A quadratic Lagrangian is quadratically isotropic. -/
theorem IsLagrangian.isIsotropic {H : AddSubgroup A} (hH : A.IsLagrangian H) :
    A.IsIsotropic H := hH.1

variable {A} in
/-- A quadratic Lagrangian is Lagrangian for the polar bilinear pairing. -/
theorem IsLagrangian.toFiniteBilinearModule {H : AddSubgroup A} (hH : A.IsLagrangian H) :
    A.toFiniteBilinearModule.IsLagrangian H := hH.2

variable {A} in
/-- A quadratic Lagrangian equals its orthogonal complement for the polar pairing. -/
theorem IsLagrangian.eq_orthogonalComplement {H : AddSubgroup A} (hH : A.IsLagrangian H) :
    H = A.toFiniteBilinearModule.orthogonalComplement H :=
  A.toFiniteBilinearModule.isLagrangian_def H |>.mp hH.2

variable {A} in
/-- A quadratically isotropic subgroup of a nondegenerate finite quadratic module is Lagrangian
when its squared order is the order of the ambient module. -/
theorem IsIsotropic.isLagrangian_of_card_sq_eq {H : AddSubgroup A}
    (hH : A.IsIsotropic H) (hA : A.IsNondegenerate)
    (hcard : Nat.card H ^ 2 = Nat.card A) : A.IsLagrangian H :=
  ⟨hH, FiniteBilinearModule.IsIsotropic.isLagrangian_of_card_sq_eq
    hH.toFiniteBilinearModule hA hcard⟩

end FiniteQuadraticModule

end TauCeti
