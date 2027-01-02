/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import TauCeti.Algebra.Algebra.ULift

/-!
# The spectrum of ring and algebra homomorphisms

For a ring map `f : R ⟶ S`, the map `Spec.map f` on global functions is `f`, up to the
isomorphisms `AlgebraicGeometry.Scheme.ΓSpecIso` between the global functions of `Spec R` and `R`.
This is Mathlib's naturality square `AlgebraicGeometry.Scheme.ΓSpecIso_naturality` solved for
`(Spec.map f).appTop`. It transfers properties of `f` to `(Spec.map f).appTop`.

For commutative `R`-algebras `A` and `B`, an `R`-algebra homomorphism `f : A →ₐ[R] B` commutes with
the structure maps, `f ∘ algebraMap R A = algebraMap R B`. Hence `Spec f : Spec B ⟶ Spec A`
commutes with the structure morphisms to `Spec R`. In particular, for a scalar tower `R → S → T`
the structure morphisms `Spec T ⟶ Spec S ⟶ Spec R` compose to `Spec T ⟶ Spec R`. Hence, for a
morphism `X ⟶ Y` over `Spec R`, an `A`-point of `Y` over `Spec R` and an `A`-algebra `B` whose
`R`-algebra structure is compatible with `R → A → B`, every lift `Spec B ⟶ X` of the induced
`B`-point lies over `Spec R` through `Spec.algebraMap R B`.

A map to an affine scheme is determined by the induced map to global sections.

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.specHomRingHom`: pullback from the affine coordinate ring.
* `AlgebraicGeometry.Scheme.Hom.comp_specHomRingHom`: composition on global sections.

* `AlgebraicGeometry.Spec.map_appTop`: `(Spec.map f).appTop` is `f` conjugated by `ΓSpecIso`.
* `AlgebraicGeometry.Spec.map_appTop_ΓSpecIso_inv`: this map evaluates on the section
  corresponding to `x` as the section corresponding to `f x`.
* `AlgebraicGeometry.Scheme.Hom.appTop_ΓSpecIso_inv_algebraMap`: pulling back a section
  obtained from the algebra map is pullback from the base spectrum.
* `AlgebraicGeometry.Scheme.ΓSpec_eq_zero_or_isUnit`: every global function on the spectrum of a
  field is zero or a unit.
* `AlgebraicGeometry.Spec.map_appTop_surjective_iff`: `(Spec.map f).appTop` is surjective if and
  only if `f` is.
* `AlgebraicGeometry.Spec.map_toLRSHom`: as a morphism of locally ringed spaces, `Spec.map f` is
  `Spec.locallyRingedSpaceMap f`.
* `AlgebraicGeometry.Spec.algebraMap_ulift_toLRSHom`: for universe lifts of an `R`-algebra `A`, the
  structure morphism `Spec (ULift A) ⟶ Spec (ULift R)` is `Spec` of the lifted algebra map.
* `AlgebraicGeometry.Spec.map_algHom_comp_map_algebraMap`: `Spec f` followed by the structure
  morphism `Spec A ⟶ Spec R` is the structure morphism `Spec B ⟶ Spec R`, for any `f` in a type of
  `R`-algebra homomorphisms (such as `A →ₐ[R] B` or `A ≃ₐ[R] B`).
* `AlgebraicGeometry.Spec.exists_algHom_eq_of_comp_map_algebraMap_eq_id`: conversely, a section
  of the structure morphism `Spec A ⟶ Spec R` is `Spec` of an `R`-algebra homomorphism `A → R`.
* `AlgebraicGeometry.Spec.algebraMap_comp_algebraMap`: for a scalar tower `R → S → T`, the
  structure morphisms compose, `Spec T ⟶ Spec S ⟶ Spec R` is `Spec T ⟶ Spec R`.
* `AlgebraicGeometry.Spec.map_comp_algebraMap_eq`: a ring homomorphism `A → B` over `R → S` gives a
  commutative square of spectra.
* `AlgebraicGeometry.Spec.comp_hom_eq_algebraMap_of_comp_eq`: over an `A`-algebra `B` with a
  compatible `R`-algebra structure, a lift of an `A`-point through a morphism over `Spec R` lies
  over `Spec R` through `Spec.algebraMap R B`.

The lemma on lifts is adapted from Richard Eager's `Grassmannians.Refinement.Family`.
-/

public section

open CategoryTheory

namespace AlgebraicGeometry.Spec

universe u

section appTop

variable {R S : CommRingCat.{u}} (f : R ⟶ S)

/-- On global functions, `Spec.map f` is `f` conjugated by the isomorphisms `Scheme.ΓSpecIso`. -/
theorem map_appTop :
    (Spec.map f).appTop = (Scheme.ΓSpecIso R).hom ≫ f ≫ (Scheme.ΓSpecIso S).inv := by
  rw [← Scheme.ΓSpecIso_naturality_assoc, Iso.hom_inv_id, Category.comp_id]

/-- A global section coming from a ring element pulls back to the section of its image. -/
@[simp]
theorem map_appTop_ΓSpecIso_inv (x : R) :
    (Spec.map f).appTop ((Scheme.ΓSpecIso R).inv x) = (Scheme.ΓSpecIso S).inv (f x) := by
  simpa only [CommRingCat.comp_apply] using
    (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality f) x).symm

/-- `Spec.map f` is surjective on global functions if and only if `f` is surjective. -/
theorem map_appTop_surjective_iff :
    Function.Surjective (Spec.map f).appTop ↔ Function.Surjective f := by
  rw [map_appTop]
  exact (EquivLike.comp_surjective _ (Scheme.ΓSpecIso S).commRingCatIsoToRingEquiv.symm).trans
    (EquivLike.surjective_comp (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv _)

end appTop

/-- As a morphism of locally ringed spaces, `Spec.map f` is `Spec.locallyRingedSpaceMap f`. -/
theorem map_toLRSHom {R S : CommRingCat.{u}} (f : R ⟶ S) :
    (Spec.map f).toLRSHom = Spec.locallyRingedSpaceMap f :=
  rfl

section ULift

universe v

attribute [local instance] ULift.algebra'

/-- For universe lifts of an `R`-algebra `A`, the structure morphism of `Spec (ULift A)` over
`Spec (ULift R)` is, as a morphism of locally ringed spaces, `Spec` of the lifted algebra map. -/
theorem algebraMap_ulift_toLRSHom (R A : Type u) [CommRing R] [CommRing A] [Algebra R A] :
    (Spec.algebraMap (ULift.{v} R) (ULift.{v} A)).toLRSHom =
      Spec.locallyRingedSpaceMap (CommRingCat.ofHom (algebraMap R A).ulift) := by
  rw [Spec.algebraMap, ULift.algebraMap_ulift, Spec.map_toLRSHom]

end ULift

/-- An `R`-algebra map `f : A → B` gives a morphism `Spec f : Spec B ⟶ Spec A` over `Spec R`. In
particular, every `σ ∈ Gal(Ω/K)` gives an automorphism `Spec σ` of the geometric point
`Spec Ω ⟶ Spec K` over `Spec K`. -/
@[reassoc (attr := simp)]
theorem map_algHom_comp_map_algebraMap {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] {F : Type*} [FunLike F A B] [AlgHomClass F R A B] (f : F) :
    Spec.map (CommRingCat.ofHom (f : A →+* B)) ≫ Spec.map (CommRingCat.ofHom (algebraMap R A)) =
      Spec.map (CommRingCat.ofHom (algebraMap R B)) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg _ (congrArg _ (RingHom.ext (AlgHomClass.commutes f)))

/-- The structure morphism of `Spec R` as a scheme over itself is the identity. -/
@[simp]
theorem algebraMap_self (R : Type u) [CommRing R] : Spec.algebraMap R R = 𝟙 (Spec (.of R)) := by
  rw [Spec.algebraMap, Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]

/-- A rational point of an affine scheme over `R` splits its structure morphism. -/
theorem map_algHom_comp_map_algebraMap_self {R A : Type u} [CommRing R] [CommRing A]
    [Algebra R A] (p : A →ₐ[R] R) :
    Spec.map (CommRingCat.ofHom (p : A →+* R)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R A)) = 𝟙 _ := by
  simpa only [Algebra.algebraMap_self, CommRingCat.ofHom_id,
    Spec.map_id] using Spec.map_algHom_comp_map_algebraMap p

/-- **A rational point of an affine scheme is the spectrum of a character.** A section
`x : Spec R ⟶ Spec A` of the structure morphism of an `R`-algebra `A` is `Spec p` for an
`R`-algebra homomorphism `p : A →ₐ[R] R`. This is the converse of
`AlgebraicGeometry.Spec.map_algHom_comp_map_algebraMap_self`. -/
theorem exists_algHom_eq_of_comp_map_algebraMap_eq_id {R A : Type u} [CommRing R] [CommRing A]
    [Algebra R A] (x : Spec (.of R) ⟶ Spec (.of A))
    (hx : x ≫ Spec.map (CommRingCat.ofHom (algebraMap R A)) = 𝟙 _) :
    ∃ p : A →ₐ[R] R, x = Spec.map (CommRingCat.ofHom (p : A →+* R)) := by
  obtain ⟨f, rfl⟩ := Spec.map_surjective x
  have hf : CommRingCat.ofHom (algebraMap R A) ≫ f = 𝟙 _ :=
    Spec.map_injective (by rw [Spec.map_comp, hx, Spec.map_id])
  exact ⟨{ f.hom with commutes' := fun r ↦ congr($hf r) }, rfl⟩

/-- For a scalar tower `R → S → T`, the morphism `Spec T ⟶ Spec S`, followed by
`Spec S ⟶ Spec R`, is `Spec T ⟶ Spec R`. Applied to fields `K → L → Ω`, this says the geometric
point `Spec Ω ⟶ Spec L` lies over the geometric point `Spec Ω ⟶ Spec K`. -/
@[reassoc (attr := simp)]
theorem algebraMap_comp_algebraMap (R S T : Type u) [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T] :
    Spec.algebraMap S T ≫ Spec.algebraMap R S = Spec.algebraMap R T := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]

/-- A ring homomorphism `f : A → B` over a ring homomorphism `R → S` gives a commutative square of
spectra: `Spec B ⟶ Spec A ⟶ Spec R` is `Spec B ⟶ Spec S ⟶ Spec R`. -/
@[reassoc]
theorem map_comp_algebraMap_eq {R S A B : Type u} [CommRing R] [CommRing S] [CommRing A]
    [CommRing B] [Algebra R S] [Algebra R A] [Algebra S B] (f : A →+* B)
    (hf : f.comp (algebraMap R A) = (algebraMap S B).comp (algebraMap R S)) :
    Spec.map (CommRingCat.ofHom f) ≫ Spec.algebraMap R A =
      Spec.algebraMap S B ≫ Spec.algebraMap R S := by
  rw [Spec.algebraMap, Spec.algebraMap, Spec.algebraMap, ← Spec.map_comp, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, hf]

/-- Let `f : X ⟶ Y` be a morphism over `Spec R`, `y` an `A`-point of `Y` over `Spec R`, and `B`
an `A`-algebra whose `R`-algebra structure is compatible with `R → A → B`. A lift `b` of `y`
through `f` lies over `Spec R` through the canonical map: `b ≫ X.hom = Spec.algebraMap R B`. -/
theorem comp_hom_eq_algebraMap_of_comp_eq {R A B : Type u} [CommRing R] [CommRing A]
    [CommRing B] [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
    {X Y : Over (Spec (.of R))} (f : X ⟶ Y) (y : Over.mk (Spec.algebraMap R A) ⟶ Y)
    (b : Spec (.of B) ⟶ X.left) (hb : b ≫ f.left = Spec.algebraMap A B ≫ y.left) :
    b ≫ X.hom = Spec.algebraMap R B := by
  rw [← Over.w f, reassoc_of% hb, Over.w y]
  simp only [Over.mk_hom, algebraMap_comp_algebraMap]

end AlgebraicGeometry.Spec

namespace AlgebraicGeometry

universe u

section

variable (k : Type u) [CommRing k]

/-- Global functions on the spectrum identify with the coefficient ring. -/
noncomputable def ΓSpecRingEquiv : Γ(Spec (.of k), ⊤) ≃+* k :=
  (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv

@[simp] theorem ΓSpecRingEquiv_apply (x : Γ(Spec (.of k), ⊤)) :
    ΓSpecRingEquiv k x = (Scheme.ΓSpecIso (.of k)).hom x := (rfl)

@[simp] theorem ΓSpecRingEquiv_symm_apply (x : k) :
    (ΓSpecRingEquiv k).symm x = (Scheme.ΓSpecIso (.of k)).inv x := (rfl)

@[simp] theorem ofHom_ΓSpecRingEquiv :
    CommRingCat.ofHom (ΓSpecRingEquiv k : Γ(Spec (.of k), ⊤) →+* k) =
      (Scheme.ΓSpecIso (.of k)).hom := by
  exact (congrArg CommRingCat.ofHom
    (Iso.commRingCatIsoToRingEquiv_toRingHom (Scheme.ΓSpecIso (.of k)))).trans
      (CommRingCat.ofHom_hom _)

instance :
    RingHomInvPair (ΓSpecRingEquiv k : Γ(Spec (.of k), ⊤) →+* k)
      ((ΓSpecRingEquiv k).symm : k →+* Γ(Spec (.of k), ⊤)) :=
  RingHomInvPair.of_ringEquiv (ΓSpecRingEquiv k)

instance :
    RingHomInvPair ((ΓSpecRingEquiv k).symm : k →+* Γ(Spec (.of k), ⊤))
      (ΓSpecRingEquiv k : Γ(Spec (.of k), ⊤) →+* k) :=
  RingHomInvPair.of_ringEquiv_symm (ΓSpecRingEquiv k)

end

end AlgebraicGeometry

namespace AlgebraicGeometry.Scheme

universe u

/-- Pullback of a section obtained from the algebra map is pullback from the base spectrum. -/
theorem Hom.appTop_ΓSpecIso_inv_algebraMap {X : Scheme.{u}} {A B : Type u}
    [CommRing A] [CommRing B] [Algebra A B] (f : X ⟶ Spec (.of B)) (a : A) :
    f.appTop ((Scheme.ΓSpecIso (.of B)).inv (algebraMap A B a)) =
      (f ≫ Spec.algebraMap A B).appTop ((Scheme.ΓSpecIso (.of A)).inv a) := by
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, Spec.algebraMap,
    Spec.map_appTop_ΓSpecIso_inv]
  simp

/-- Every global function on the spectrum of a field is zero or a unit: `Γ(Spec K, ⊤)` is
isomorphic to `K` by `ΓSpecRingEquiv`. -/
theorem ΓSpec_eq_zero_or_isUnit {K : Type u} [Field K] (a : Γ(Spec (.of K), ⊤)) :
    a = 0 ∨ IsUnit a :=
  (eq_or_ne (ΓSpecRingEquiv K a) 0).imp ((map_eq_zero_iff _ (ΓSpecRingEquiv K).injective).1)
    fun ha ↦ (isUnit_map_iff (ΓSpecRingEquiv K) a).1 ha.isUnit

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Scheme.Hom

universe u

/-- Pull a function on an affine target back to a global section. -/
noncomputable def specHomRingHom {A : Type u} [CommRing A] {P : Scheme.{u}}
    (f : P ⟶ Spec (.of A)) : A →+* Γ(P, ⊤) :=
  ((Scheme.ΓSpecIso (.of A)).inv ≫ f.appTop).hom

theorem specHomRingHom_def {A : Type u} [CommRing A] {P : Scheme.{u}}
    (f : P ⟶ Spec (.of A)) :
    specHomRingHom f = ((Scheme.ΓSpecIso (.of A)).inv ≫ f.appTop).hom := (rfl)

/-- Maps to an affine spectrum are determined by their coordinate ring homomorphisms. -/
theorem ext_of_specHomRingHom_eq {A : Type u} [CommRing A] {P : Scheme.{u}}
    {f g : P ⟶ Spec (.of A)} (h : f.specHomRingHom = g.specHomRingHom) : f = g := by
  apply ext_to_Spec
  apply CommRingCat.hom_ext
  rw [specHomRingHom_def, specHomRingHom_def] at h
  rw [Scheme.Γ_map, Scheme.Γ_map]
  exact h

/-- Pullback along a composite acts on global sections in reverse order. -/
@[simp] theorem comp_specHomRingHom {A : Type u} [CommRing A] {P Q : Scheme.{u}}
    (g : Q ⟶ P) (f : P ⟶ Spec (.of A)) :
    specHomRingHom (g ≫ f) = g.appTop.hom.comp (specHomRingHom f) := by
  rw [specHomRingHom_def, Scheme.Hom.comp_appTop, ← Category.assoc, specHomRingHom_def,
    CommRingCat.hom_comp]

/-- Pulling back along a composite with `Spec.map` precomposes with the given ring map. -/
-- Use the coordinate ring map before expanding arbitrary compositions.
@[simp↓] theorem comp_SpecMap_specHomRingHom {A B : Type u} [CommRing A] [CommRing B]
    {P : Scheme.{u}} (f : P ⟶ Spec (.of B)) (φ : A →+* B) :
    specHomRingHom (f ≫ Spec.map (CommRingCat.ofHom φ)) = (specHomRingHom f).comp φ :=
  congrArg CommRingCat.Hom.hom <| by
    -- Express ring hom composition as categorical composition to apply naturality.
    change (Scheme.ΓSpecIso (.of A)).inv ≫ (f ≫ Spec.map (CommRingCat.ofHom φ)).appTop =
      CommRingCat.ofHom φ ≫ (Scheme.ΓSpecIso (.of B)).inv ≫ f.appTop
    rw [Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc]

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.Scheme

/-- The canonical morphism to the spectrum of global sections induces the identity on those
sections. -/
@[simp] theorem toSpecΓ_specHomRingHom (P : Scheme.{u}) :
    P.toSpecΓ.specHomRingHom = RingHom.id Γ(P, ⊤) := by
  rw [Hom.specHomRingHom_def, toSpecΓ_appTop, Iso.inv_hom_id]
  rfl

end AlgebraicGeometry.Scheme
