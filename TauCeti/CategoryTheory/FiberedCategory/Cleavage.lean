/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.FiberedCategory.Fiber
public import Mathlib.CategoryTheory.FiberedCategory.Fibered

/-!
# Cleavages and pullback functors between fibres

Let `p : 𝒳 ⥤ 𝒮` be a functor. A *cleavage* of `p` is a choice, for every `f : R ⟶ S` in `𝒮` and
every object `a` of the fibre `Fiber p S`, of a cartesian morphism over `f` with codomain `a`
(Vistoli, Definition 3.9). A cleavage induces pullback functors `Fiber p S ⥤ Fiber p R`. When `p`
is fibred, these come with identity and composition isomorphisms satisfying the unit and
associativity laws of a pseudofunctor, and they do not depend on the cleavage up to isomorphisms
compatible with all of this structure.

## Main declarations

* `CategoryTheory.Functor.Fiber.isoOfIsCartesian`: the isomorphism in a fibre between the domains of
  two cartesian morphisms over the same base morphism with the same codomain.
* `CategoryTheory.Functor.Cleavage`: a choice of cartesian lifts for `p`.
* `CategoryTheory.Functor.IsPreFibered.cleavage`: the cleavage given by choice when `p` is
  prefibred.
* `CategoryTheory.Functor.Cleavage.homEquiv`: morphisms in the fibre over `R` into the chosen
  pullback along `f : R ⟶ S` correspond to morphisms lying over `f`; this is the factorization
  of a morphism over `f` as a vertical morphism followed by the chosen cartesian morphism.
* `CategoryTheory.Functor.Cleavage.pullback`: the pullback functor `Fiber p S ⥤ Fiber p R`.
* `CategoryTheory.Functor.Cleavage.pullbackId`: pullback along `𝟙 S` is isomorphic to the identity.
* `CategoryTheory.Functor.Cleavage.pullbackComp'`: pullback along a composite is the composite of
  the pullbacks, when `p` is fibred.
* `CategoryTheory.Functor.Cleavage.pullbackComp'_hom_app_pullbackId_hom_app`,
  `CategoryTheory.Functor.Cleavage.pullbackComp'_hom_app_map_pullbackId_hom_app` and
  `CategoryTheory.Functor.Cleavage.pullbackComp'_hom_app_map_pullbackComp'_hom_app`: the left
  unit, right unit and associativity laws.
* `CategoryTheory.Functor.Cleavage.pullbackIso`: the pullback functors of two cleavages are
  isomorphic, compatibly with the identity and composition isomorphisms
  (`pullbackIso_hom_app_pullbackId_hom_app`, `pullbackIso_hom_app_pullbackComp'_hom_app`), and
  these comparison isomorphisms are reflexive and transitive.

Mathlib's `HasFibers.fiber_factorization` gives the existence of the vertical-cartesian
factorization; `Cleavage.homEquiv` makes it functorial in the chosen lift. Natural
transformations over the identity of `𝒮` are Mathlib's `BasedNatTrans`.

## References

* [Stacks Project, Section 02XJ](https://stacks.math.columbia.edu/tag/02XJ)
* [A. Vistoli, *Notes on Grothendieck topologies, fibered categories and descent
  theory*][vistoli2004]
-/

@[expose] public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

open Category

variable {𝒮 : Type u₁} {𝒳 : Type u₂} [Category.{v₁} 𝒮] [Category.{v₂} 𝒳] {p : 𝒳 ⥤ 𝒮}

namespace Fiber

variable {R S : 𝒮}

/-- The morphism in the fibre over `S` given by a morphism between the underlying objects lying
over `𝟙 S`. Unlike `Fiber.homMk`, its endpoints are the given objects of the fibre. -/
def homOfLift {a b : Fiber p S} (φ : fiberInclusion.obj a ⟶ fiberInclusion.obj b)
    [hφ : IsHomLift p (𝟙 S) φ] : a ⟶ b :=
  ⟨φ, hφ⟩

instance isHomLift_id (a : Fiber p S) : IsHomLift p (𝟙 S) (𝟙 (fiberInclusion.obj a)) :=
  IsHomLift.id a.property

@[simp]
lemma fiberInclusion_map_homOfLift {a b : Fiber p S}
    (φ : fiberInclusion.obj a ⟶ fiberInclusion.obj b) [IsHomLift p (𝟙 S) φ] :
    fiberInclusion.map (homOfLift φ) = φ :=
  rfl

/-- Morphisms in the fibre over `R` into the domain of a cartesian morphism are determined by
their composites with it. -/
lemma hom_ext_of_isCartesian {a b : Fiber p R} {c : 𝒳} (f : R ⟶ S)
    (φ : fiberInclusion.obj b ⟶ c) [IsCartesian p f φ] {ψ ψ' : a ⟶ b}
    (h : fiberInclusion.map ψ ≫ φ = fiberInclusion.map ψ' ≫ φ) : ψ = ψ' :=
  hom_ext (IsCartesian.ext p f φ _ _ h)

/-- The isomorphism in the fibre over `R` between the domains of two cartesian morphisms over
`f : R ⟶ S` with the same codomain. -/
noncomputable def isoOfIsCartesian {a b : Fiber p R} {c : 𝒳} (f : R ⟶ S)
    (φ : fiberInclusion.obj a ⟶ c) (ψ : fiberInclusion.obj b ⟶ c) [IsCartesian p f φ]
    [IsCartesian p f ψ] : a ≅ b where
  hom := homOfLift (IsCartesian.domainUniqueUpToIso p f ψ φ).hom
  inv := homOfLift (IsCartesian.domainUniqueUpToIso p f ψ φ).inv
  hom_inv_id := hom_ext (IsCartesian.domainUniqueUpToIso p f ψ φ).hom_inv_id
  inv_hom_id := hom_ext (IsCartesian.domainUniqueUpToIso p f ψ φ).inv_hom_id

section isoOfIsCartesian

variable {a b : Fiber p R} {c : 𝒳} (f : R ⟶ S) (φ : fiberInclusion.obj a ⟶ c)
  (ψ : fiberInclusion.obj b ⟶ c) [IsCartesian p f φ] [IsCartesian p f ψ]

@[reassoc (attr := simp)]
lemma isoOfIsCartesian_hom_fac : fiberInclusion.map (isoOfIsCartesian f φ ψ).hom ≫ ψ = φ :=
  IsCartesian.fac p f ψ φ

@[reassoc (attr := simp)]
lemma isoOfIsCartesian_inv_fac : fiberInclusion.map (isoOfIsCartesian f φ ψ).inv ≫ φ = ψ :=
  IsCartesian.fac p f φ ψ

/-- A form of `isoOfIsCartesian_hom_fac` for a composite cartesian morphism, in the shape
produced by reassociating. -/
@[reassoc]
lemma isoOfIsCartesian_hom_fac_comp {d : 𝒳} (ψ₁ : fiberInclusion.obj b ⟶ d) (ψ₂ : d ⟶ c)
    [IsCartesian p f (ψ₁ ≫ ψ₂)] :
    fiberInclusion.map (isoOfIsCartesian f φ (ψ₁ ≫ ψ₂)).hom ≫ ψ₁ ≫ ψ₂ = φ :=
  isoOfIsCartesian_hom_fac f φ (ψ₁ ≫ ψ₂)

@[simp]
lemma isoOfIsCartesian_hom_id (φ' : fiberInclusion.obj a ⟶ fiberInclusion.obj b)
    [IsCartesian p f φ'] [IsCartesian p f (𝟙 (fiberInclusion.obj b))] :
    fiberInclusion.map (isoOfIsCartesian f φ' (𝟙 _)).hom = φ' :=
  (comp_id _).symm.trans (isoOfIsCartesian_hom_fac f φ' (𝟙 _))

end isoOfIsCartesian

end Fiber

open Fiber

variable (p) in
/-- A *cleavage* of `p : 𝒳 ⥤ 𝒮`: for every `f : R ⟶ S` and every `a` in the fibre over `S`, a
chosen object of the fibre over `R` together with a cartesian morphism over `f` from it to `a`
(Vistoli, Definition 3.9). -/
structure Cleavage where
  /-- The domain of the chosen cartesian lift of `f` with codomain `a`. -/
  obj {R S : 𝒮} (f : R ⟶ S) (a : Fiber p S) : Fiber p R
  /-- The chosen cartesian lift of `f` with codomain `a`. -/
  hom {R S : 𝒮} (f : R ⟶ S) (a : Fiber p S) : fiberInclusion.obj (obj f a) ⟶ fiberInclusion.obj a
  isCartesian {R S : 𝒮} (f : R ⟶ S) (a : Fiber p S) : IsCartesian p f (hom f a)

variable (p) in
/-- The cleavage of a prefibred functor given by `IsPreFibered.pullbackObj` and
`IsPreFibered.pullbackMap`. -/
noncomputable def IsPreFibered.cleavage [p.IsPreFibered] : p.Cleavage where
  obj f a := Fiber.mk (IsPreFibered.pullbackObj_proj a.property f)
  hom f a := IsPreFibered.pullbackMap a.property f
  isCartesian f a := inferInstanceAs (IsCartesian p f (IsPreFibered.pullbackMap a.property f))

namespace Cleavage

variable (L : p.Cleavage)

instance {R S : 𝒮} (f : R ⟶ S) (a : Fiber p S) : IsCartesian p f (L.hom f a) :=
  L.isCartesian f a

section lift

variable {R S : 𝒮} (f : R ⟶ S) {a : Fiber p R} {b : Fiber p S}

/-- The morphism in the fibre over `R` into the chosen pullback of `b` along `f` induced by a
morphism lying over `f`. -/
noncomputable def lift (φ : fiberInclusion.obj a ⟶ fiberInclusion.obj b) [IsHomLift p f φ] :
    a ⟶ L.obj f b :=
  homOfLift (IsCartesian.map p f (L.hom f b) φ)

@[reassoc (attr := simp)]
lemma lift_fac (φ : fiberInclusion.obj a ⟶ fiberInclusion.obj b) [IsHomLift p f φ] :
    fiberInclusion.map (L.lift f φ) ≫ L.hom f b = φ :=
  IsCartesian.fac p f (L.hom f b) φ

variable {f} in
/-- Morphisms in the fibre into the chosen pullback are determined by their composites with the
chosen cartesian morphism. -/
lemma hom_ext {ψ ψ' : a ⟶ L.obj f b}
    (h : fiberInclusion.map ψ ≫ L.hom f b = fiberInclusion.map ψ' ≫ L.hom f b) : ψ = ψ' :=
  hom_ext_of_isCartesian f (L.hom f b) h

lemma lift_uniq (φ : fiberInclusion.obj a ⟶ fiberInclusion.obj b) [IsHomLift p f φ]
    (ψ : a ⟶ L.obj f b) (h : fiberInclusion.map ψ ≫ L.hom f b = φ) : ψ = L.lift f φ :=
  L.hom_ext (by rw [h, lift_fac])

/-- Morphisms in the fibre over `R` into the chosen pullback of `b` along `f` correspond to
morphisms lying over `f`. In other words, every morphism over `f` factors uniquely as a vertical
morphism followed by the chosen cartesian morphism. -/
noncomputable def homEquiv :
    (a ⟶ L.obj f b) ≃ { φ : fiberInclusion.obj a ⟶ fiberInclusion.obj b // IsHomLift p f φ } where
  toFun ψ := ⟨fiberInclusion.map ψ ≫ L.hom f b, inferInstance⟩
  invFun φ := haveI := φ.property; L.lift f φ.val
  left_inv ψ := by
    have : IsHomLift p f (fiberInclusion.map ψ ≫ L.hom f b) := inferInstance
    exact (L.lift_uniq f _ ψ rfl).symm
  right_inv φ := by
    have := φ.property
    exact Subtype.ext (L.lift_fac f φ.val)

@[simp]
lemma homEquiv_apply_coe (ψ : a ⟶ L.obj f b) :
    (L.homEquiv f ψ).val = fiberInclusion.map ψ ≫ L.hom f b :=
  rfl

end lift

/-- The pullback functor `Fiber p S ⥤ Fiber p R` along `f : R ⟶ S` determined by a cleavage. -/
@[implicit_reducible]
noncomputable def pullback {R S : 𝒮} (f : R ⟶ S) : Fiber p S ⥤ Fiber p R where
  obj := L.obj f
  map {a _} φ := L.lift f (L.hom f a ≫ fiberInclusion.map φ)
  map_id a := L.hom_ext (by simp)
  map_comp φ ψ := L.hom_ext (by simp)

@[simp]
lemma pullback_obj {R S : 𝒮} (f : R ⟶ S) (a : Fiber p S) : (L.pullback f).obj a = L.obj f a :=
  rfl

@[reassoc (attr := simp)]
lemma pullback_map_fac {R S : 𝒮} (f : R ⟶ S) {a b : Fiber p S} (φ : a ⟶ b) :
    fiberInclusion.map ((L.pullback f).map φ) ≫ L.hom f b = L.hom f a ≫ fiberInclusion.map φ :=
  L.lift_fac f (L.hom f a ≫ fiberInclusion.map φ)

section pullbackId

variable (S : 𝒮)

/-- Pullback along the identity is isomorphic to the identity functor. -/
noncomputable def pullbackId : L.pullback (𝟙 S) ≅ 𝟭 (Fiber p S) :=
  NatIso.ofComponents
    (fun a ↦ isoOfIsCartesian (𝟙 S) (L.hom (𝟙 S) a) (𝟙 _))
    (fun φ ↦ Fiber.hom_ext (by simp))

@[simp]
lemma pullbackId_hom_app (a : Fiber p S) :
    fiberInclusion.map ((L.pullbackId S).hom.app a) = L.hom (𝟙 S) a :=
  (comp_id _).symm.trans (isoOfIsCartesian_hom_fac (𝟙 S) (L.hom (𝟙 S) a) (𝟙 _))

@[reassoc (attr := simp)]
lemma pullbackId_inv_app_fac (a : Fiber p S) :
    fiberInclusion.map ((L.pullbackId S).inv.app a) ≫ L.hom (𝟙 S) a = 𝟙 _ :=
  isoOfIsCartesian_inv_fac (𝟙 S) (L.hom (𝟙 S) a) (𝟙 _)

end pullbackId

section pullbackComp

variable [p.IsFibered] {R S T : 𝒮}

/-- Pullback along a composite `f ≫ g = fg` is isomorphic to pullback along `g` followed by
pullback along `f`. -/
noncomputable def pullbackComp' (f : R ⟶ S) (g : S ⟶ T) (fg : R ⟶ T) (h : f ≫ g = fg) :
    L.pullback fg ≅ L.pullback g ⋙ L.pullback f :=
  NatIso.ofComponents
    (fun a ↦ have : IsCartesian p fg (L.hom f (L.obj g a) ≫ L.hom g a) := h ▸ inferInstance
      isoOfIsCartesian fg (L.hom fg a) (L.hom f (L.obj g a) ≫ L.hom g a))
    (fun {a b} φ ↦ by
      have : IsCartesian p fg (L.hom f (L.obj g a) ≫ L.hom g a) := h ▸ inferInstance
      have : IsCartesian p fg (L.hom f (L.obj g b) ≫ L.hom g b) := h ▸ inferInstance
      apply hom_ext_of_isCartesian fg (L.hom f (L.obj g b) ≫ L.hom g b)
      simp [isoOfIsCartesian_hom_fac_comp_assoc])

/-- Pullback along `f ≫ g` is isomorphic to pullback along `g` followed by pullback along `f`. -/
noncomputable abbrev pullbackComp (f : R ⟶ S) (g : S ⟶ T) :
    L.pullback (f ≫ g) ≅ L.pullback g ⋙ L.pullback f :=
  L.pullbackComp' f g _ rfl

variable (f : R ⟶ S) (g : S ⟶ T) (fg : R ⟶ T) (h : f ≫ g = fg) (a : Fiber p T)

@[reassoc (attr := simp)]
lemma pullbackComp'_hom_app_fac :
    fiberInclusion.map ((L.pullbackComp' f g fg h).hom.app a) ≫ L.hom f (L.obj g a) ≫
      L.hom g a = L.hom fg a := by
  have : IsCartesian p fg (L.hom f (L.obj g a) ≫ L.hom g a) := h ▸ inferInstance
  exact isoOfIsCartesian_hom_fac fg (L.hom fg a) (L.hom f (L.obj g a) ≫ L.hom g a)

@[reassoc (attr := simp)]
lemma pullbackComp'_inv_app_fac :
    fiberInclusion.map ((L.pullbackComp' f g fg h).inv.app a) ≫ L.hom fg a =
      L.hom f (L.obj g a) ≫ L.hom g a := by
  have : IsCartesian p fg (L.hom f (L.obj g a) ≫ L.hom g a) := h ▸ inferInstance
  exact isoOfIsCartesian_inv_fac fg (L.hom fg a) (L.hom f (L.obj g a) ≫ L.hom g a)

end pullbackComp

section coherence

variable [p.IsFibered] {R S T U : 𝒮}

/-- The left unit law: the composition isomorphism for `𝟙 R ≫ f = f` followed by the identity
isomorphism of `𝟙 R` is the identity. -/
@[reassoc]
lemma pullbackComp'_hom_app_pullbackId_hom_app (f : R ⟶ S) (h : 𝟙 R ≫ f = f) (a : Fiber p S) :
    (L.pullbackComp' (𝟙 R) f f h).hom.app a ≫ (L.pullbackId R).hom.app (L.obj f a) =
      𝟙 _ := by
  apply L.hom_ext
  simp

/-- The right unit law: the composition isomorphism for `f ≫ 𝟙 S = f` followed by the pullback
along `f` of the identity isomorphism of `𝟙 S` is the identity. -/
@[reassoc (attr := simp)]
lemma pullbackComp'_hom_app_map_pullbackId_hom_app (f : R ⟶ S) (h : f ≫ 𝟙 S = f)
    (a : Fiber p S) :
    (L.pullbackComp' f (𝟙 S) f h).hom.app a ≫ (L.pullback f).map ((L.pullbackId S).hom.app a) =
      𝟙 _ := by
  apply L.hom_ext
  simp

/-- The associativity law for the composition isomorphisms of a cleavage. -/
@[reassoc]
lemma pullbackComp'_hom_app_map_pullbackComp'_hom_app (f : R ⟶ S) (g : S ⟶ T) (h : T ⟶ U)
    (fg : R ⟶ T) (gh : S ⟶ U) (fgh : R ⟶ U) (hfg : f ≫ g = fg) (hgh : g ≫ h = gh)
    (hfgh : f ≫ gh = fgh) (a : Fiber p U) :
    (L.pullbackComp' f gh fgh hfgh).hom.app a ≫
        (L.pullback f).map ((L.pullbackComp' g h gh hgh).hom.app a) =
      (L.pullbackComp' fg h fgh (by rw [← hfgh, ← hgh, ← hfg, assoc])).hom.app a ≫
        (L.pullbackComp' f g fg hfg).hom.app ((L.pullback h).obj a) := by
  apply hom_ext_of_isCartesian (f ≫ g ≫ h)
    (L.hom f (L.obj g (L.obj h a)) ≫ L.hom g (L.obj h a) ≫ L.hom h a)
  simp

end coherence

section pullbackIso

variable (L' L'' : p.Cleavage)

/-- The pullback functors of two cleavages are isomorphic. -/
noncomputable def pullbackIso {R S : 𝒮} (f : R ⟶ S) : L.pullback f ≅ L'.pullback f :=
  NatIso.ofComponents (fun a ↦ (isoOfIsCartesian f (L.hom f a) (L'.hom f a) :))
    (fun _ ↦ L'.hom_ext (by simp))

@[reassoc (attr := simp)]
lemma pullbackIso_hom_app_fac {R S : 𝒮} (f : R ⟶ S) (a : Fiber p S) :
    fiberInclusion.map ((L.pullbackIso L' f).hom.app a) ≫ L'.hom f a = L.hom f a :=
  isoOfIsCartesian_hom_fac f (L.hom f a) (L'.hom f a)

@[reassoc (attr := simp)]
lemma pullbackIso_inv_app_fac {R S : 𝒮} (f : R ⟶ S) (a : Fiber p S) :
    fiberInclusion.map ((L.pullbackIso L' f).inv.app a) ≫ L.hom f a = L'.hom f a :=
  isoOfIsCartesian_inv_fac f (L.hom f a) (L'.hom f a)

@[simp]
lemma pullbackIso_self {R S : 𝒮} (f : R ⟶ S) : L.pullbackIso L f = Iso.refl _ :=
  Iso.ext <| NatTrans.ext <| funext fun _ ↦ L.hom_ext (by simp)

@[simp]
lemma pullbackIso_trans {R S : 𝒮} (f : R ⟶ S) :
    L.pullbackIso L' f ≪≫ L'.pullbackIso L'' f = L.pullbackIso L'' f :=
  Iso.ext <| NatTrans.ext <| funext fun _ ↦ L''.hom_ext (by simp)

/-- The comparison isomorphisms between cleavages are compatible with the identity
isomorphisms. -/
@[reassoc (attr := simp)]
lemma pullbackIso_hom_app_pullbackId_hom_app (S : 𝒮) (a : Fiber p S) :
    (L.pullbackIso L' (𝟙 S)).hom.app a ≫ (L'.pullbackId S).hom.app a =
      (L.pullbackId S).hom.app a :=
  Fiber.hom_ext (by simp)

/-- The comparison isomorphisms between cleavages are compatible with the composition
isomorphisms. -/
@[reassoc]
lemma pullbackIso_hom_app_pullbackComp'_hom_app [p.IsFibered] {R S T : 𝒮} (f : R ⟶ S)
    (g : S ⟶ T) (fg : R ⟶ T) (h : f ≫ g = fg) (a : Fiber p T) :
    (L.pullbackIso L' fg).hom.app a ≫ (L'.pullbackComp' f g fg h).hom.app a =
      (L.pullbackComp' f g fg h).hom.app a ≫ (L.pullbackIso L' f).hom.app ((L.pullback g).obj a) ≫
        (L'.pullback f).map ((L.pullbackIso L' g).hom.app a) := by
  subst h
  apply hom_ext_of_isCartesian (f ≫ g) (L'.hom f (L'.obj g a) ≫ L'.hom g a)
  simp

end pullbackIso

end Cleavage

end CategoryTheory.Functor
