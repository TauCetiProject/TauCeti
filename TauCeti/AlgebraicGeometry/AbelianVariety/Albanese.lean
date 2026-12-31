/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Rigidity
public import TauCeti.AlgebraicGeometry.AbelianVariety.Trivial
public import TauCeti.CategoryTheory.Monoidal.Grp.Difference

/-!
# The Albanese property of a pointed morphism to an abelian variety

Let `X` be a scheme over a field `K` with a `K`-rational point `x₀ : Spec K ⟶ X`, written as a
morphism `𝟙_ (Over (Spec K)) ⟶ X` over `Spec K`. A pointed morphism `a : X ⟶ J` to an abelian
variety `J` (one sending `x₀` to the identity of `J`) has the **Albanese property** if every
pointed morphism `f : X ⟶ A` to an abelian variety `A` factors as `f = a ≫ φ` through a *unique
homomorphism* `φ : J ⟶ A` of abelian varieties. This is the universal property characterizing the
Jacobian `Jac X = Pic⁰ X` of a smooth proper geometrically connected curve together with its
Abel–Jacobi morphism `aj : X ⟶ Jac X`, `x₀ ↦ 0`: for curves the Jacobian is the Albanese variety.

The universal property makes any two solutions canonically isomorphic
(`IsAlbanese.uniqueUpToIso`), so independently built Jacobians are compared through it rather than
through their constructions. A pointed isomorphism onto an abelian variety has the Albanese property
(`isAlbanese_of_isIso`), because pointed morphisms between abelian varieties are homomorphisms
(`AbelianVariety.Hom.equivPointed`, a consequence of the rigidity lemma); in particular every
abelian variety `A`, pointed at its identity, is its own Albanese variety via the identity
morphism (`isAlbanese_id`). Combined with `IsAlbanese.uniqueUpToIso`, any Albanese morphism
`a : A ⟶ J` for `(A, 0)` therefore identifies `J` with `A`; this is the form of the genus-one
comparison `Jac (E, O) ≅ E` once an elliptic curve is known to be an abelian variety.

## Main declarations

* `AbelianVariety.IsAlbanese x₀ a`: the pointed morphism `a : X ⟶ J.toOver` has the Albanese
  property;
* `AbelianVariety.IsAlbanese.existsUnique_fac_toOver`,
  `AbelianVariety.isAlbanese_iff_existsUnique_fac_toOver`: the universal property can equivalently
  quantify over all morphisms of schemes over `K`, since any factorization is pointed;
* `AbelianVariety.IsAlbanese.homEquiv`: homomorphisms `J ⟶ A` are in bijection with pointed
  morphisms `X ⟶ A.toOver`, by composition with `a`;
* `AbelianVariety.IsAlbanese.lift`, `AbelianVariety.IsAlbanese.fac`,
  `AbelianVariety.IsAlbanese.hom_ext`: the factorization of a pointed morphism through `a` and its
  uniqueness;
* `AbelianVariety.IsAlbanese.uniqueUpToIso`: two Albanese morphisms from the same pointed scheme
  have isomorphic targets, compatibly with the morphisms;
* `AbelianVariety.IsAlbanese.of_iso`: the Albanese property is transported along isomorphisms of
  the target;
* `AbelianVariety.IsAlbanese.pointedTranslate`: an Albanese morphism for `x₀` translated to `x₁`
  (`TauCeti.GrpObj.pointedTranslate x₁ a`) has the Albanese property for `x₁`;
* `AbelianVariety.IsAlbanese.inducedHom`: the homomorphism `J ⟶ A` through which the translate
  `x ↦ f(x) − f(x₀)` of an arbitrary morphism `f : X ⟶ A.toOver` factors; it does not depend on
  the base point (`AbelianVariety.IsAlbanese.inducedHom_pointedTranslate`);
* `AbelianVariety.IsAlbanese.inducedHom_comp_inducedHom`: functoriality of the Albanese variety,
  for arbitrary morphisms of schemes over `K` and arbitrary base points;
* `AbelianVariety.isAlbanese_of_isIso`: a pointed isomorphism onto an abelian variety has the
  Albanese property;
* `AbelianVariety.isAlbanese_id`: an abelian variety pointed at its identity is its own Albanese
  variety;
* `AbelianVariety.isAlbanese_trivial`: the Albanese variety of `Spec K` is the trivial abelian
  variety.

## References

* J. S. Milne, *Jacobian varieties*, in *Arithmetic Geometry* (G. Cornell and J. H. Silverman,
  eds.), Springer, 1986, Section 6 (the universal property of the Abel–Jacobi map).
* J. S. Milne, *Abelian Varieties*, Corollary 1.2 (pointed morphisms of abelian varieties are
  homomorphisms).

The scheme-morphism formulation is adapted from Axel Delaval, Jie Xu and Shitan Xu's
Jacobian library, release `baef7723da528551b7d2f93bd9a9a53303b04dbc`,
`Jacobian/AlgebraicGeometry/AbelianVariety/Albanese/UniversalProperty.lean`,
`AlgebraicGeometry.IsAlbanese.existsUnique_schemeMap`. It uses Tau Ceti's `IsAlbanese` and
`Hom.equivPointed` in place of the source library's abelian-variety and rigidity interfaces.
-/

public section

open CategoryTheory MonoidalCategory MonObj

open scoped CategoryTheory.MonObj

namespace TauCeti

namespace AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

namespace AbelianVariety

variable {K : Type u} [Field K]

open Hom CartesianMonoidalCategory

/-- A pointed morphism `a : X ⟶ J.toOver` from a scheme `X` over `K` with a `K`-rational point
`x₀` to an abelian variety `J` has the **Albanese property** if every morphism `f : X ⟶ A.toOver`
to an abelian variety sending `x₀` to the identity factors as `f = a ≫ φ` through a unique
homomorphism `φ : J ⟶ A` of abelian varieties. -/
structure IsAlbanese {X : Over (Spec (.of K))} (x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X)
    {J : AbelianVariety K} (a : X ⟶ J.toOver) : Prop where
  /-- The morphism `a` sends the base point `x₀` to the identity of `J`. -/
  comp_eq_one : x₀ ≫ a = η[J.toOver]
  /-- Every pointed morphism to an abelian variety factors uniquely through `a` by a
  homomorphism. -/
  existsUnique_fac (A : AbelianVariety K) (f : X ⟶ A.toOver) (hf : x₀ ≫ f = η[A.toOver]) :
    ∃! φ : J ⟶ A, a ≫ toOverHom φ = f

variable {X : Over (Spec (.of K))} {x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X}

/-- A pointed constant morphism to an abelian variety has value the identity. -/
lemma eq_one_of_toUnit_comp_eq {A : AbelianVariety K} {f : X ⟶ A.toOver}
    (hf : x₀ ≫ f = η[A.toOver])
    (c : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver) (hc : toUnit X ≫ c = f) : f = 1 := by
  have h := congrArg (x₀ ≫ ·) hc
  rw [← Category.assoc, comp_toUnit, toUnit_unit, Category.id_comp, hf] at h
  rw [← hc, h, CategoryTheory.Hom.one_def]

/-- If all pointed morphisms to abelian varieties are trivial, the constant identity map to
the trivial abelian variety has the Albanese property. -/
theorem isAlbanese_one_of_forall_eq_one
    (h : ∀ (A : AbelianVariety K) (f : X ⟶ A.toOver), x₀ ≫ f = η[A.toOver] → f = 1) :
    IsAlbanese x₀ (1 : X ⟶ (trivial K).toOver) where
  comp_eq_one := by
    rw [MonObj.comp_one, CategoryTheory.Hom.one_def, toUnit_unit, Category.id_comp]
  existsUnique_fac A f hf := by
    refine ⟨1, ?_, fun φ _ ↦ Subsingleton.elim _ _⟩
    simp [h A f hf]

/-- Composing a pointed morphism with a homomorphism of abelian varieties gives a pointed
morphism. -/
lemma comp_toOverHom_eq_one {J A : AbelianVariety K} {a : X ⟶ J.toOver}
    (ha : x₀ ≫ a = η[J.toOver]) (φ : J ⟶ A) : x₀ ≫ a ≫ toOverHom φ = η[A.toOver] := by
  rw [reassoc_of% ha, one_hom]

/-- A factorization of a pointed morphism through another pointed morphism preserves the
identity. -/
lemma one_comp_eq_one_of_comp_eq {J A : AbelianVariety K} {a : X ⟶ J.toOver}
    {f : X ⟶ A.toOver} {φ : J.toOver ⟶ A.toOver}
    (ha : x₀ ≫ a = η[J.toOver]) (hf : x₀ ≫ f = η[A.toOver]) (hφ : a ≫ φ = f) :
    η[J.toOver] ≫ φ = η[A.toOver] := by
  rw [← ha, Category.assoc, hφ, hf]

namespace IsAlbanese

variable {J : AbelianVariety K} {a : X ⟶ J.toOver} (h : IsAlbanese x₀ a)

include h

/-- Every pointed morphism factors uniquely through the Albanese morphism, even among all
morphisms of schemes over `K`. Any competing factorization sends the identity to the identity,
so rigidity makes it a homomorphism of abelian varieties. -/
lemma existsUnique_fac_toOver {A : AbelianVariety K} (f : X ⟶ A.toOver)
    (hf : x₀ ≫ f = η[A.toOver]) :
    ∃! φ : J.toOver ⟶ A.toOver, a ≫ φ = f := by
  obtain ⟨φ, hφ, huniq⟩ := h.existsUnique_fac A f hf
  refine ⟨toOverHom φ, hφ, fun ψ hψ ↦ ?_⟩
  have hψ₀ := one_comp_eq_one_of_comp_eq h.comp_eq_one hf hψ
  let ψ' : J ⟶ A := (equivPointed J A).symm ⟨ψ, hψ₀⟩
  have hψ' : a ≫ toOverHom ψ' = f := by
    simpa only [ψ', toOverHom_equivPointed_symm_apply] using hψ
  simpa only [ψ', toOverHom_equivPointed_symm_apply] using
    congrArg toOverHom (huniq ψ' hψ')

/-- Homomorphisms out of the Albanese variety `J` are the pointed morphisms out of `X`: a
homomorphism `φ : J ⟶ A` corresponds to `a ≫ φ`. -/
noncomputable def homEquiv (A : AbelianVariety K) :
    (J ⟶ A) ≃ {f : X ⟶ A.toOver // x₀ ≫ f = η[A.toOver]} :=
  Equiv.ofBijective (fun φ ↦ ⟨a ≫ toOverHom φ, comp_toOverHom_eq_one h.comp_eq_one φ⟩)
    ⟨fun _ ψ e ↦ (h.existsUnique_fac A _ (comp_toOverHom_eq_one h.comp_eq_one ψ)).unique
        (congrArg Subtype.val e) rfl,
      fun f ↦ (h.existsUnique_fac A f.val f.property).exists.imp fun _ hφ ↦ Subtype.ext hφ⟩

/-- `homEquiv` sends a homomorphism `φ : J ⟶ A` to the pointed morphism `a ≫ φ`. -/
@[simp]
lemma coe_homEquiv_apply {A : AbelianVariety K} (φ : J ⟶ A) :
    (h.homEquiv A φ : X ⟶ A.toOver) = a ≫ toOverHom φ :=
  (rfl)

/-- The homomorphism `J ⟶ A` through which a pointed morphism `f : X ⟶ A.toOver` factors. -/
noncomputable def lift {A : AbelianVariety K} (f : X ⟶ A.toOver) (hf : x₀ ≫ f = η[A.toOver]) :
    J ⟶ A :=
  (h.homEquiv A).symm ⟨f, hf⟩

/-- The inverse of `homEquiv` is `lift`. -/
@[simp]
lemma homEquiv_symm_apply {A : AbelianVariety K}
    (f : {f : X ⟶ A.toOver // x₀ ≫ f = η[A.toOver]}) :
    (h.homEquiv A).symm f = h.lift f.val f.property :=
  (rfl)

/-- The homomorphism `lift f` factors `f` through the Albanese morphism. -/
@[reassoc (attr := simp)]
lemma fac {A : AbelianVariety K} (f : X ⟶ A.toOver) (hf : x₀ ≫ f = η[A.toOver]) :
    a ≫ toOverHom (h.lift f hf) = f :=
  congrArg Subtype.val ((h.homEquiv A).apply_symm_apply ⟨f, hf⟩)

/-- Two homomorphisms out of the Albanese variety agree once they agree after composition with
the Albanese morphism. -/
lemma hom_ext {A : AbelianVariety K} {φ ψ : J ⟶ A} (e : a ≫ toOverHom φ = a ≫ toOverHom ψ) :
    φ = ψ :=
  (h.homEquiv A).injective (Subtype.ext e)

/-- A homomorphism out of the Albanese variety is the lift of a pointed morphism exactly when it
factors that morphism. -/
lemma eq_lift_iff {A : AbelianVariety K} {f : X ⟶ A.toOver} (hf : x₀ ≫ f = η[A.toOver])
    {φ : J ⟶ A} : φ = h.lift f hf ↔ a ≫ toOverHom φ = f :=
  ⟨fun e ↦ e ▸ h.fac f hf, fun e ↦ h.hom_ext (e.trans (h.fac f hf).symm)⟩

/-- Lifting the composite of the Albanese morphism with a homomorphism recovers the
homomorphism. -/
@[simp]
lemma lift_comp_toOverHom {A : AbelianVariety K} (φ : J ⟶ A) :
    h.lift (a ≫ toOverHom φ) (comp_toOverHom_eq_one h.comp_eq_one φ) = φ :=
  ((h.eq_lift_iff _).2 rfl).symm

/-- The lift of the Albanese morphism itself is the identity. -/
@[simp]
lemma lift_self : h.lift a h.comp_eq_one = 𝟙 J :=
  ((h.eq_lift_iff _).2 (by rw [toOverHom_id, Category.comp_id])).symm

/-- Lifting is compatible with composition by a homomorphism on the target. -/
lemma lift_comp {A B : AbelianVariety K} (f : X ⟶ A.toOver) (hf : x₀ ≫ f = η[A.toOver])
    (ψ : A ⟶ B) :
    h.lift f hf ≫ ψ = h.lift (f ≫ toOverHom ψ) (comp_toOverHom_eq_one hf ψ) :=
  (h.eq_lift_iff _).2 (by rw [toOverHom_comp, fac_assoc])

/-- The Albanese variety is unique up to unique isomorphism: if `a : X ⟶ J` and `a' : X ⟶ J'`
both have the Albanese property for the base point `x₀`, then `J ≅ J'` by the isomorphism
carrying `a` to `a'`. -/
noncomputable def uniqueUpToIso {J' : AbelianVariety K} {a' : X ⟶ J'.toOver}
    (h' : IsAlbanese x₀ a') : J ≅ J' where
  hom := h.lift a' h'.comp_eq_one
  inv := h'.lift a h.comp_eq_one
  hom_inv_id := by simp [h.lift_comp]
  inv_hom_id := by simp [h'.lift_comp]

/-- The isomorphism `uniqueUpToIso` carries the first Albanese morphism to the second. -/
@[reassoc (attr := simp)]
lemma comp_uniqueUpToIso_hom {J' : AbelianVariety K} {a' : X ⟶ J'.toOver}
    (h' : IsAlbanese x₀ a') :
    a ≫ toOverHom (h.uniqueUpToIso h').hom = a' :=
  h.fac a' h'.comp_eq_one

/-- The inverse of `uniqueUpToIso` carries the second Albanese morphism to the first. -/
@[reassoc (attr := simp)]
lemma comp_uniqueUpToIso_inv {J' : AbelianVariety K} {a' : X ⟶ J'.toOver}
    (h' : IsAlbanese x₀ a') :
    a' ≫ toOverHom (h.uniqueUpToIso h').inv = a :=
  h'.fac a h.comp_eq_one

/-- The isomorphism `uniqueUpToIso` is the only homomorphism carrying the first Albanese morphism to
the second. -/
lemma eq_uniqueUpToIso_hom {J' : AbelianVariety K} {a' : X ⟶ J'.toOver} (h' : IsAlbanese x₀ a')
    {φ : J ⟶ J'} (e : a ≫ toOverHom φ = a') : φ = (h.uniqueUpToIso h').hom :=
  (h.eq_lift_iff h'.comp_eq_one).2 e

/-- The Albanese property is transported along an isomorphism of the target abelian variety. -/
lemma of_iso {J' : AbelianVariety K} (e : J ≅ J') : IsAlbanese x₀ (a ≫ toOverHom e.hom) where
  comp_eq_one := comp_toOverHom_eq_one h.comp_eq_one e.hom
  existsUnique_fac A f hf := by
    refine ⟨e.inv ≫ h.lift f hf, ?_, fun ψ (hψ : _ = f) ↦ ?_⟩
    · beta_reduce
      rw [Category.assoc, ← toOverHom_comp, e.hom_inv_id_assoc, fac]
    · rw [Category.assoc, ← toOverHom_comp] at hψ
      rw [← (h.eq_lift_iff hf).2 hψ, e.inv_hom_id_assoc]

/-! ### The homomorphism induced by an arbitrary morphism -/

section inducedHom

variable {A B : AbelianVariety K}

/-- Changing the base point of an Albanese morphism: if `a` has the Albanese property for `x₀`,
then its translate `x ↦ a(x) − a(x₁)` has the Albanese property for any other rational point
`x₁`, with the same Albanese variety. -/
theorem pointedTranslate (x₁ : 𝟙_ (Over (Spec (.of K))) ⟶ X) :
    IsAlbanese x₁ (GrpObj.pointedTranslate x₁ a) where
  comp_eq_one := GrpObj.comp_pointedTranslate_eq_one x₁ a
  existsUnique_fac A f hf := by
    refine ⟨h.lift (GrpObj.pointedTranslate x₀ f) (GrpObj.comp_pointedTranslate_eq_one x₀ f), ?_,
      fun ψ (hψ : _ = f) ↦ ?_⟩
    · beta_reduce
      rw [← GrpObj.pointedTranslate_comp, fac, GrpObj.pointedTranslate_pointedTranslate,
        GrpObj.pointedTranslate_eq_self hf]
    · have hψ₀ := comp_toOverHom_eq_one h.comp_eq_one ψ
      rw [h.eq_lift_iff, ← GrpObj.pointedTranslate_eq_self hψ₀, ← hψ,
        GrpObj.pointedTranslate_comp, GrpObj.pointedTranslate_comp,
        GrpObj.pointedTranslate_pointedTranslate]

/-- The homomorphism from the Albanese variety `J` to `A` induced by a morphism `f : X ⟶ A.toOver`
and the base point: it factors the translate `x ↦ f(x) − f(x₀)` through the Albanese
morphism (`fac_inducedHom`). For a curve and its Jacobian, its image is the abelian subvariety
generated by the curve. -/
noncomputable def inducedHom (f : X ⟶ A.toOver) : J ⟶ A :=
  h.lift (GrpObj.pointedTranslate x₀ f) (GrpObj.comp_pointedTranslate_eq_one x₀ f)

/-- The induced homomorphism factors the translate of `f` through the Albanese morphism. -/
@[reassoc (attr := simp)]
lemma fac_inducedHom (f : X ⟶ A.toOver) :
    a ≫ toOverHom (h.inducedHom f) = GrpObj.pointedTranslate x₀ f :=
  h.fac _ _

/-- The induced homomorphism is the only homomorphism factoring the translate of `f` through the
Albanese morphism. -/
lemma eq_inducedHom_iff {f : X ⟶ A.toOver} {φ : J ⟶ A} :
    φ = h.inducedHom f ↔ a ≫ toOverHom φ = GrpObj.pointedTranslate x₀ f :=
  h.eq_lift_iff _

/-- For a morphism sending `x₀` to the identity, the induced homomorphism is its lift. -/
lemma inducedHom_eq_lift {f : X ⟶ A.toOver} (hf : x₀ ≫ f = η[A.toOver]) :
    h.inducedHom f = h.lift f hf :=
  (h.eq_lift_iff hf).2 (by rw [fac_inducedHom, GrpObj.pointedTranslate_eq_self hf])

/-- The homomorphism induced by the Albanese morphism itself is the identity. -/
@[simp]
lemma inducedHom_self : h.inducedHom a = 𝟙 J := by
  rw [h.inducedHom_eq_lift h.comp_eq_one, lift_self]

/-- Inducing homomorphisms is compatible with composition by a homomorphism on the target. -/
lemma inducedHom_comp_toOverHom (f : X ⟶ A.toOver) (φ : A ⟶ B) :
    h.inducedHom (f ≫ toOverHom φ) = h.inducedHom f ≫ φ :=
  ((h.eq_inducedHom_iff).2 (by
    rw [toOverHom_comp, fac_inducedHom_assoc, GrpObj.pointedTranslate_comp])).symm

/-- The induced homomorphism does not depend on the base point: translating the Albanese morphism
to the base point `x₁` (`pointedTranslate`) and inducing from `x₁` gives the same homomorphism. -/
lemma inducedHom_pointedTranslate (x₁ : 𝟙_ (Over (Spec (.of K))) ⟶ X) (f : X ⟶ A.toOver) :
    (h.pointedTranslate x₁).inducedHom f = h.inducedHom f :=
  ((h.pointedTranslate x₁).eq_inducedHom_iff.2 (by
    rw [← GrpObj.pointedTranslate_comp, fac_inducedHom,
      GrpObj.pointedTranslate_pointedTranslate])).symm

/-- Translating a morphism `c : Y ⟶ A.toOver` to a base point of `Y` does not change the
homomorphism induced by its composite with a morphism `φ : X ⟶ Y`. -/
@[simp]
lemma inducedHom_comp_pointedTranslate {Y : Over (Spec (.of K))} (φ : X ⟶ Y)
    (y₀ : 𝟙_ (Over (Spec (.of K))) ⟶ Y) (c : Y ⟶ A.toOver) :
    h.inducedHom (φ ≫ GrpObj.pointedTranslate y₀ c) = h.inducedHom (φ ≫ c) :=
  h.eq_inducedHom_iff.2 (by
    rw [fac_inducedHom, ← GrpObj.comp_pointedTranslate, GrpObj.pointedTranslate_pointedTranslate,
      GrpObj.comp_pointedTranslate])

/-- **Functoriality of the Albanese variety.** Let `a : X ⟶ J.toOver` and `b : Y ⟶ B.toOver` have
the Albanese property for `x₀` and `y₀`. For a morphism `φ : X ⟶ Y`, which need not carry `x₀` to
`y₀`, the homomorphism `J ⟶ B` induced by `φ ≫ b`, followed by the homomorphism induced by
`c : Y ⟶ A.toOver`, is the homomorphism induced by `φ ≫ c`. -/
@[reassoc]
lemma inducedHom_comp_inducedHom {Y : Over (Spec (.of K))} {y₀ : 𝟙_ (Over (Spec (.of K))) ⟶ Y}
    {b : Y ⟶ B.toOver} (h' : IsAlbanese y₀ b) (φ : X ⟶ Y) (c : Y ⟶ A.toOver) :
    h.inducedHom (φ ≫ b) ≫ h'.inducedHom c = h.inducedHom (φ ≫ c) := by
  rw [← inducedHom_comp_toOverHom, Category.assoc, fac_inducedHom, inducedHom_comp_pointedTranslate]

omit h in
/-- The induced homomorphism does not depend on the Albanese morphism: the homomorphisms induced
through two Albanese morphisms differ by the comparison isomorphism `uniqueUpToIso`. -/
@[reassoc (attr := simp)]
lemma uniqueUpToIso_hom_inducedHom {J' : AbelianVariety K} {a' : X ⟶ J'.toOver}
    (h : IsAlbanese x₀ a) (h' : IsAlbanese x₀ a') (f : X ⟶ A.toOver) :
    (h.uniqueUpToIso h').hom ≫ h'.inducedHom f = h.inducedHom f :=
  h.eq_inducedHom_iff.2 (by rw [toOverHom_comp, comp_uniqueUpToIso_hom_assoc, fac_inducedHom])

end inducedHom

end IsAlbanese

/-- The Albanese property is equivalent to unique factorization by arbitrary morphisms of
schemes over `K`; the factorization automatically preserves the identity. -/
lemma isAlbanese_iff_existsUnique_fac_toOver {J : AbelianVariety K} {a : X ⟶ J.toOver} :
    IsAlbanese x₀ a ↔ x₀ ≫ a = η[J.toOver] ∧
      ∀ (A : AbelianVariety K) (f : X ⟶ A.toOver), x₀ ≫ f = η[A.toOver] →
        ∃! φ : J.toOver ⟶ A.toOver, a ≫ φ = f := by
  constructor
  · intro h
    exact ⟨h.comp_eq_one, fun _ f hf ↦ h.existsUnique_fac_toOver f hf⟩
  · rintro ⟨ha, h⟩
    refine ⟨ha, fun A f hf ↦ ?_⟩
    obtain ⟨φ, hφ, huniq⟩ := h A f hf
    have hφ₀ := one_comp_eq_one_of_comp_eq ha hf hφ
    refine ⟨(equivPointed J A).symm ⟨φ, hφ₀⟩, ?_, fun ψ hψ ↦ ?_⟩
    · simpa only [toOverHom_equivPointed_symm_apply] using hφ
    · apply toOverHom_injective
      simpa only [toOverHom_equivPointed_symm_apply] using huniq (toOverHom ψ) hψ

/-- A pointed isomorphism `a : X ⟶ A.toOver` onto an abelian variety has the Albanese property:
for a pointed morphism `f : X ⟶ B.toOver`, the composite `inv a ≫ f` is a pointed morphism of
abelian varieties, hence a homomorphism by rigidity. -/
theorem isAlbanese_of_isIso {A : AbelianVariety K} (a : X ⟶ A.toOver) [IsIso a]
    (ha : x₀ ≫ a = η[A.toOver]) : IsAlbanese x₀ a where
  comp_eq_one := ha
  existsUnique_fac B f hf := by
    have hf' := one_comp_eq_one_of_comp_eq ha hf (IsIso.hom_inv_id_assoc a f)
    refine ⟨(equivPointed A B).symm ⟨inv a ≫ f, hf'⟩, by simp,
      fun φ (hφ : _ = f) ↦ (equivPointed A B).eq_symm_apply.2 (Subtype.ext ?_)⟩
    rw [coe_equivPointed_apply, ← IsIso.inv_hom_id_assoc a (toOverHom φ), hφ]

/-- An abelian variety, pointed at its identity, is its own Albanese variety via the identity
morphism: by rigidity, every pointed morphism `A ⟶ B` to an abelian variety is a homomorphism. -/
theorem isAlbanese_id (A : AbelianVariety K) : IsAlbanese η[A.toOver] (𝟙 A.toOver) :=
  isAlbanese_of_isIso _ (Category.comp_id _)

/-- The Albanese variety of `Spec K`, pointed by the identity, is the trivial abelian variety:
the unit section of the trivial abelian variety is an isomorphism, both its source and target
being terminal. -/
theorem isAlbanese_trivial :
    IsAlbanese (𝟙 (𝟙_ (Over (Spec (.of K))))) η[(trivial K).toOver] :=
  have := Limits.isIso_of_isTerminal CartesianMonoidalCategory.isTerminalTensorUnit
    (isTerminalTrivialToOver K) η[(trivial K).toOver]
  isAlbanese_of_isIso _ (Category.id_comp _)

/-- For an abelian variety `B` pointed at its identity, with the identity as Albanese morphism,
the homomorphism induced by a homomorphism `φ : B ⟶ A` is `φ` itself. So the abelian subvariety
generated by `B` inside `A` is the image of `φ`. -/
@[simp]
lemma inducedHom_isAlbanese_id {A B : AbelianVariety K} (φ : B ⟶ A) :
    (isAlbanese_id B).inducedHom (toOverHom φ) = φ :=
  ((isAlbanese_id B).eq_inducedHom_iff.2 (by
    rw [Category.id_comp, GrpObj.pointedTranslate_eq_self (one_hom φ)])).symm

end AbelianVariety

end AlgebraicGeometry

end TauCeti
