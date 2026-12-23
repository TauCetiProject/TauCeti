/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.Composition
public import Mathlib.CategoryTheory.MorphismProperty.IsInvertedBy
public import TauCeti.CategoryTheory.FiberedCategory.Cocleavage
public import TauCeti.CategoryTheory.FiberedCategory.Fibered.Comma

/-!
# The reflection of costructured arrows onto a fibre

Let `p : 𝒳 ⥤ 𝒮` be a functor and `S` an object of `𝒮`. The fibre `Fiber p S` embeds into
`CostructuredArrow p S` by `a ↦ (a, 𝟙 S)` (`Functor.Fiber.toCostructuredArrow`), and this functor
has a left adjoint when every morphism of `𝒮` has cocartesian lifts. This file shows that the
embedding is fully faithful, so that the fibre is then a reflective subcategory, that the unit of
the reflection consists of cocartesian morphisms, and that a cocleavage gives an explicit left
adjoint, sending `(x, f : p.obj x ⟶ S)` to the chosen pushforward of `x` along `f`.

It then determines what the left adjoint `G` does to a class of *marked* morphisms. Let `W` be a
class of morphisms of `𝒳` lying over identities of `𝒮` and stable under pushforward along the
morphisms of `𝒮` to `S`. A morphism of `CostructuredArrow p S` is marked when its underlying
morphism in `𝒳` belongs to `W` or is strongly cocartesian. The left adjoint sends a strongly
cocartesian morphism to an isomorphism, and a morphism in `W` to a morphism of the fibre isomorphic
to one in `W`. So a functor out of the fibre that inverts the morphisms in `W` inverts, after
composition with `G`, all marked morphisms. This is the input needed to compare localizations of
`CostructuredArrow p S` at the marked morphisms with localizations of the fibre at `W`.

## Main definitions

* `CategoryTheory.Functor.Fiber.toCostructuredArrowHomEquiv`: morphisms `X ⟶ (a, 𝟙 S)` are the
  morphisms `X.left ⟶ a` lying over `X.hom`.
* `CategoryTheory.Functor.Fiber.fullyFaithfulToCostructuredArrow`: the inclusion of the fibre into
  the costructured arrows is fully faithful.
* `CategoryTheory.Functor.Cocleavage.costructuredArrowPushforward K S`: the left adjoint of
  `Fiber.toCostructuredArrow p S` given by a cocleavage `K`, with the adjunction
  `CategoryTheory.Functor.Cocleavage.costructuredArrowAdjunction K S`.
* `CategoryTheory.Functor.costructuredArrowMarking p W S`: the marked morphisms of
  `CostructuredArrow p S`.

## Main results

* `CategoryTheory.Functor.Fiber.isCocartesian_iff_nonempty_isInitial`: the underlying morphism of
  `u : X ⟶ (a, 𝟙 S)` is cocartesian over `X.hom` exactly when `u` is a universal arrow.
* `CategoryTheory.Functor.Fiber.isCocartesian_unit_app_left` and
  `CategoryTheory.Functor.Fiber.isStronglyCocartesian_unit_app_left`: the unit of any left adjoint
  of `Fiber.toCostructuredArrow p S` consists of cocartesian morphisms, which are strongly
  cocartesian when `p.op` is fibred.
* `CategoryTheory.Functor.Fiber.isIso_map_of_isStronglyCocartesian_left` and
  `CategoryTheory.Functor.Fiber.isoClosure_map_of_left`: the values of a left adjoint on the two
  kinds of marked morphisms.
* `CategoryTheory.Functor.costructuredArrowMarking_isInvertedBy_comp`: a functor out of the fibre
  that inverts the morphisms in `W` inverts the images of all marked morphisms.

## References

* D. Quillen, *Higher algebraic K-theory: I*, Lecture Notes in Math. 341 (1973), §1, p. 93.
* [A. Grothendieck, M. Raynaud, *SGA 1*](https://arxiv.org/abs/math/0206203), Exposé VI
-/

public section

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.Functor

open Category Limits

variable {𝒮 : Type u₁} {𝒳 : Type u₂} [Category.{v₁} 𝒮] [Category.{v₂} 𝒳] {p : 𝒳 ⥤ 𝒮}

/-- Being cocartesian over `f` is unchanged by composing `f` with an equality of objects of `𝒮`. -/
@[simp]
lemma isCocartesian_eqToHom_comp_iff {R' R S : 𝒮} {x y : 𝒳} (h : R' = R) (f : R ⟶ S) (φ : x ⟶ y) :
    IsCocartesian p (eqToHom h ≫ f) φ ↔ IsCocartesian p f φ := by
  subst h
  simp

namespace Fiber

variable {S : 𝒮}

/-! ### Morphisms into the fibre inclusion -/

/-- The underlying morphism of a morphism `X ⟶ (a, 𝟙 S)` of `p ↓ S` lies over the structure arrow
of `X`. -/
instance isHomLift_hom_left {X : CostructuredArrow p S} {a : Fiber p S}
    (u : X ⟶ (toCostructuredArrow p S).obj a) : IsHomLift p X.hom u.left := by
  rw [← CostructuredArrow.w u]
  simp

/-- Morphisms `X ⟶ (a, 𝟙 S)` of `p ↓ S` are the morphisms `X.left ⟶ a` of `𝒳` lying over the
structure arrow of `X`. -/
def toCostructuredArrowHomEquiv (X : CostructuredArrow p S) (a : Fiber p S) :
    (X ⟶ (toCostructuredArrow p S).obj a) ≃
      { φ : X.left ⟶ fiberInclusion.obj a // IsHomLift p X.hom φ } where
  toFun u := ⟨u.left, isHomLift_hom_left u⟩
  invFun φ := CostructuredArrow.homMk φ.val (by
    obtain ⟨φ, hφ⟩ := φ
    dsimp only
    rw [IsHomLift.fac p X.hom φ]
    simp)
  left_inv u := by
    ext
    simp
  right_inv φ := by
    ext
    simp

@[simp]
lemma toCostructuredArrowHomEquiv_apply_coe {X : CostructuredArrow p S} {a : Fiber p S}
    (u : X ⟶ (toCostructuredArrow p S).obj a) :
    (toCostructuredArrowHomEquiv X a u).val = u.left := by
  simp [toCostructuredArrowHomEquiv]

@[simp]
lemma toCostructuredArrowHomEquiv_symm_apply_left {X : CostructuredArrow p S} {a : Fiber p S}
    (φ : { φ : X.left ⟶ fiberInclusion.obj a // IsHomLift p X.hom φ }) :
    ((toCostructuredArrowHomEquiv X a).symm φ).left = φ.val := by
  simp [toCostructuredArrowHomEquiv]

variable (p S) in
/-- The inclusion `Fiber.toCostructuredArrow p S` of the fibre over `S` into `p ↓ S` is fully
faithful: a morphism `(a, 𝟙 S) ⟶ (b, 𝟙 S)` lies over `𝟙 S`. -/
def fullyFaithfulToCostructuredArrow : (toCostructuredArrow p S).FullyFaithful where
  preimage {a b} u :=
    have : IsHomLift p (𝟙 S) u.left := by
      have h : IsHomLift p (eqToHom (IsHomLift.domain_eq p (𝟙 S) (𝟙 (fiberInclusion.obj a))) ≫ 𝟙 S)
          u.left := by
        rw [comp_id]
        exact isHomLift_hom_left u
      rwa [IsHomLift.lift_eqToHom_comp_iff] at h
    homOfLift u.left

/-- The morphism of the fibre corresponding to `u : (a, 𝟙 S) ⟶ (b, 𝟙 S)` has the same underlying
morphism in `𝒳` as `u`. -/
@[simp]
lemma fiberInclusion_map_fullyFaithfulToCostructuredArrow_preimage {a b : Fiber p S}
    (u : (toCostructuredArrow p S).obj a ⟶ (toCostructuredArrow p S).obj b) :
    fiberInclusion.map ((fullyFaithfulToCostructuredArrow p S).preimage u) = u.left := by
  simp [fullyFaithfulToCostructuredArrow]

instance : (toCostructuredArrow p S).Full :=
  (fullyFaithfulToCostructuredArrow p S).full

instance : (toCostructuredArrow p S).Faithful :=
  (fullyFaithfulToCostructuredArrow p S).faithful

/-- When `𝒮` is discrete, for example when it has one object and one morphism, every costructured
arrow `p.obj x ⟶ S` is an identity, so the inclusion of the fibre is an equivalence. -/
instance isEquivalence_toCostructuredArrow [IsDiscrete 𝒮] :
    (toCostructuredArrow p S).IsEquivalence where
  essSurj := ⟨fun X ↦ ⟨mk (IsDiscrete.eq_of_hom X.hom),
    ⟨CostructuredArrow.isoMk
      (eqToIso (fiberInclusion_mk (IsDiscrete.eq_of_hom X.hom))) (Subsingleton.elim _ _)⟩⟩⟩

/-! ### Universal arrows to the fibre inclusion -/

/-- If the underlying morphism of `u : X ⟶ (a, 𝟙 S)` is cocartesian over the structure arrow of
`X`, then `u` is a universal arrow from `X` to `Fiber.toCostructuredArrow p S`, that is, an initial
object of `StructuredArrow X (Fiber.toCostructuredArrow p S)`. -/
noncomputable def isInitialOfIsCocartesian {X : CostructuredArrow p S} {a : Fiber p S}
    (u : X ⟶ (toCostructuredArrow p S).obj a) [IsCocartesian p X.hom u.left] :
    IsInitial (StructuredArrow.mk u) := by
  have hs (s : StructuredArrow X (toCostructuredArrow p S)) : IsHomLift p X.hom s.hom.left :=
    isHomLift_hom_left s.hom
  refine IsInitial.ofUniqueHom (fun s ↦ StructuredArrow.homMk
    (homOfLift (hφ := IsCocartesian.map_isHomLift p X.hom u.left s.hom.left)
      (IsCocartesian.map p X.hom u.left s.hom.left)) ?_) fun s m ↦ ?_
  · ext
    simp
  · apply StructuredArrow.ext
    apply hom_ext_of_isCocartesian X.hom u.left
    simpa using congr_arg CostructuredArrow.Hom.left (StructuredArrow.w m)

/-- If `u : X ⟶ (a, 𝟙 S)` is a universal arrow from `X` to `Fiber.toCostructuredArrow p S`, then
its underlying morphism is cocartesian over the structure arrow of `X`. -/
lemma isCocartesian_of_isInitial {X : CostructuredArrow p S} {a : Fiber p S}
    (u : X ⟶ (toCostructuredArrow p S).obj a) (t : IsInitial (StructuredArrow.mk u)) :
    IsCocartesian p X.hom u.left := by
  refine ⟨fun {b'} φ' hφ' ↦ ?_⟩
  obtain ⟨b, rfl⟩ : ∃ b : Fiber p S, fiberInclusion.obj b = b' :=
    ⟨mk (IsHomLift.codomain_eq p X.hom φ'), fiberInclusion_mk _⟩
  let v : X ⟶ (toCostructuredArrow p S).obj b := (toCostructuredArrowHomEquiv X b).symm ⟨φ', hφ'⟩
  have hv : u.left ≫ fiberInclusion.map (t.to (.mk v)).right = φ' := by
    simpa [v] using congr_arg CostructuredArrow.Hom.left (StructuredArrow.w (t.to (.mk v)))
  refine ⟨fiberInclusion.map (t.to (.mk v)).right,
    ⟨(inferInstance : IsHomLift p (𝟙 S) (fiberInclusion.map (t.to (.mk v)).right)), hv⟩, ?_⟩
  rintro χ ⟨hχ, hfac⟩
  let m : StructuredArrow.mk u ⟶ StructuredArrow.mk v :=
    StructuredArrow.homMk (homOfLift (hφ := hχ) χ) (by ext; simpa [v] using hfac)
  simpa [m] using congr_arg (fun n ↦ fiberInclusion.map n.right) (t.hom_ext m (t.to _))

/-- The underlying morphism of `u : X ⟶ (a, 𝟙 S)` is cocartesian over the structure arrow of `X`
if and only if `u` is a universal arrow from `X` to `Fiber.toCostructuredArrow p S`, that is, an
initial object of `StructuredArrow X (Fiber.toCostructuredArrow p S)`. -/
theorem isCocartesian_iff_nonempty_isInitial {X : CostructuredArrow p S} {a : Fiber p S}
    (u : X ⟶ (toCostructuredArrow p S).obj a) :
    IsCocartesian p X.hom u.left ↔ Nonempty (IsInitial (StructuredArrow.mk u)) :=
  ⟨fun _ ↦ ⟨isInitialOfIsCocartesian u⟩, fun ⟨t⟩ ↦ isCocartesian_of_isInitial u t⟩

section Adjunction

variable {G : CostructuredArrow p S ⥤ Fiber p S} (adj : G ⊣ toCostructuredArrow p S)

include adj

/-- The underlying morphisms of the unit of any adjunction `G ⊣ toCostructuredArrow p S` are
cocartesian over the structure arrows. -/
theorem isCocartesian_unit_app_left (X : CostructuredArrow p S) :
    IsCocartesian p X.hom (adj.unit.app X).left :=
  isCocartesian_of_isInitial _ (mkInitialOfLeftAdjoint _ adj X)

/-- When `p.op` is fibred, the underlying morphisms of the unit of any adjunction
`G ⊣ toCostructuredArrow p S` are strongly cocartesian over the structure arrows. -/
theorem isStronglyCocartesian_unit_app_left [p.op.IsFibered] (X : CostructuredArrow p S) :
    IsStronglyCocartesian p X.hom (adj.unit.app X).left :=
  have := isCocartesian_unit_app_left adj X
  inferInstance

/-- The naturality of the unit of an adjunction `G ⊣ toCostructuredArrow p S`, in `𝒳`. -/
@[reassoc (attr := simp)]
lemma unit_app_left_comp_fiberInclusion_map {X Y : CostructuredArrow p S} (w : X ⟶ Y) :
    (adj.unit.app X).left ≫ fiberInclusion.map (G.map w) = w.left ≫ (adj.unit.app Y).left := by
  have h := congr_arg CostructuredArrow.Hom.left (adj.unit.naturality w)
  simpa only [Functor.id_map, Functor.comp_map, CostructuredArrow.comp_left,
    toCostructuredArrow_map_left] using h.symm

/-! ### The values of the left adjoint -/

/-- A left adjoint `G` of `toCostructuredArrow p S` computed on a morphism `w : X ⟶ Y` through
cocartesian lifts `φ` and `φ'` of the structure arrows of `X` and `Y`: if `ψ` is the morphism of
the fibre with `φ ≫ ψ = w.left ≫ φ'`, then `G.map w` is `ψ` up to the isomorphisms given by the
uniqueness of cocartesian lifts. -/
theorem map_eq_of_isCocartesian {X Y : CostructuredArrow p S} (w : X ⟶ Y) {a b : Fiber p S}
    (φ : X.left ⟶ fiberInclusion.obj a) (φ' : Y.left ⟶ fiberInclusion.obj b)
    [IsCocartesian p X.hom φ] [IsCocartesian p Y.hom φ'] (ψ : a ⟶ b)
    (h : φ ≫ fiberInclusion.map ψ = w.left ≫ φ') :
    haveI := isCocartesian_unit_app_left adj
    G.map w = (isoOfIsCocartesian X.hom (adj.unit.app X).left φ).hom ≫ ψ ≫
      (isoOfIsCocartesian Y.hom (adj.unit.app Y).left φ').inv := by
  have := isCocartesian_unit_app_left adj
  apply hom_ext_of_isCocartesian X.hom (adj.unit.app X).left
  simp [reassoc_of% h]

/-- A left adjoint of `toCostructuredArrow p S` sends the morphisms whose underlying morphism in
`𝒳` is strongly cocartesian to isomorphisms. -/
theorem isIso_map_of_isStronglyCocartesian_left {X Y : CostructuredArrow p S} (w : X ⟶ Y)
    {R R' : 𝒮} (f : R ⟶ R') [IsStronglyCocartesian p f w.left] : IsIso (G.map w) := by
  subst_hom_lift p f w.left
  have := isCocartesian_unit_app_left adj
  refine isIso_of_coyoneda_map_bijective _ fun b ↦ ⟨fun x y hxy ↦ ?_, fun z ↦ ?_⟩
  · apply hom_ext_of_isCocartesian Y.hom (adj.unit.app Y).left
    apply IsStronglyCocartesian.ext p (p.map w.left) w.left Y.hom
    simpa using
      congr_arg (fun x ↦ (adj.unit.app X).left ≫ fiberInclusion.map x) hxy
  · let χ : Y.left ⟶ fiberInclusion.obj b := IsStronglyCocartesian.map p (p.map w.left) w.left
      (CostructuredArrow.w w).symm ((adj.unit.app X).left ≫ fiberInclusion.map z)
    refine ⟨homOfLift (IsCocartesian.map p Y.hom (adj.unit.app Y).left χ), ?_⟩
    apply hom_ext_of_isCocartesian X.hom (adj.unit.app X).left
    simp [χ]

/-- Let `W` be a class of morphisms of `𝒳` such that, for every member `w : x ⟶ x'` over the
identity of an object `R` and every `f : R ⟶ S`, there are cocartesian lifts of `f` out of `x` and
`x'` along which the pushforward of `w` is again in `W`. A left adjoint of `toCostructuredArrow p S`
sends a morphism whose underlying morphism in `𝒳` is in `W` and lies over an identity to the
composite of an isomorphism, a morphism of the fibre whose underlying morphism is in `W`, and an
isomorphism. -/
theorem isoClosure_map_of_left {W : MorphismProperty 𝒳}
    (hW : ∀ ⦃R : 𝒮⦄ ⦃x x' : 𝒳⦄ (w : x ⟶ x'), W w → p.IsHomLift (𝟙 R) w → ∀ f : R ⟶ S,
      ∃ (y y' : 𝒳) (φ : x ⟶ y) (φ' : x' ⟶ y') (ψ : y ⟶ y'), p.IsCocartesian f φ ∧
        p.IsCocartesian f φ' ∧ p.IsHomLift (𝟙 S) ψ ∧ φ ≫ ψ = w ≫ φ' ∧ W ψ)
    {X Y : CostructuredArrow p S} (w : X ⟶ Y) (hw : W w.left) (R : 𝒮)
    [hR : p.IsHomLift (𝟙 R) w.left] :
    (W.inverseImage (fiberInclusion (p := p) (S := S))).isoClosure (G.map w) := by
  obtain rfl : p.obj X.left = R := IsHomLift.domain_eq p (𝟙 R) w.left
  obtain ⟨y, y', φ, φ', ψ, hφ, hφ', hψ, h, hWψ⟩ := hW w.left hw hR X.hom
  obtain ⟨a, rfl⟩ : ∃ a : Fiber p S, fiberInclusion.obj a = y :=
    ⟨mk (IsHomLift.codomain_eq p X.hom φ), fiberInclusion_mk _⟩
  obtain ⟨b, rfl⟩ : ∃ b : Fiber p S, fiberInclusion.obj b = y' :=
    ⟨mk (IsHomLift.codomain_eq p X.hom φ'), fiberInclusion_mk _⟩
  -- `w.left` lies over an identity, so a lift of `X.hom` is also a lift of `Y.hom`.
  have hφ'' : IsCocartesian p Y.hom φ' := by
    have hR' := (IsHomLift.codomain_eq p (𝟙 (p.obj X.left)) w.left).symm
    have hXY : X.hom = eqToHom hR' ≫ Y.hom := by
      rw [← CostructuredArrow.w w, IsHomLift.fac' p (𝟙 (p.obj X.left)) w.left]
      simp
    rwa [hXY, isCocartesian_eqToHom_comp_iff] at hφ'
  rw [map_eq_of_isCocartesian adj w φ φ' (homOfLift ψ) (by simpa using h)]
  refine MorphismProperty.RespectsIso.precomp _ _ _
    (MorphismProperty.RespectsIso.postcomp _ _ _ (MorphismProperty.le_isoClosure _ _ ?_))
  simpa using hWψ

end Adjunction

end Fiber

/-! ### The left adjoint given by a cocleavage -/

namespace Cocleavage

variable (K : p.Cocleavage) {S : 𝒮}

/-- Given a cocleavage `K`, morphisms in the fibre from the chosen pushforward of `X.left` along
`X.hom` to `a` correspond to morphisms `X ⟶ (a, 𝟙 S)` of `p ↓ S`: both are the morphisms
`X.left ⟶ a` over `X.hom` (`Cocleavage.homEquiv` and `Fiber.toCostructuredArrowHomEquiv`). -/
noncomputable def costructuredArrowHomEquiv (X : CostructuredArrow p S) (a : Fiber p S) :
    (K.obj X.hom (Fiber.mk rfl) ⟶ a) ≃ (X ⟶ (Fiber.toCostructuredArrow p S).obj a) :=
  (K.homEquiv X.hom (a := Fiber.mk rfl)).trans (Fiber.toCostructuredArrowHomEquiv X a).symm

/-- The underlying morphism of `K.costructuredArrowHomEquiv X a ψ` is the chosen cocartesian
morphism followed by `ψ`. -/
@[simp]
lemma costructuredArrowHomEquiv_apply_left {X : CostructuredArrow p S} {a : Fiber p S}
    (ψ : K.obj X.hom (Fiber.mk rfl) ⟶ a) :
    (K.costructuredArrowHomEquiv X a ψ).left =
      K.hom X.hom (Fiber.mk rfl) ≫ Fiber.fiberInclusion.map ψ :=
  -- The two subtypes agree since `fiberInclusion.obj (Fiber.mk rfl)` is `X.left` by `rfl`, which
  -- `rw` does not see through, so the two lemmas are chained here.
  (Fiber.toCostructuredArrowHomEquiv_symm_apply_left _).trans (K.homEquiv_apply_coe X.hom ψ)

/-- The chosen cocartesian morphism followed by the morphism of the fibre corresponding to
`u : X ⟶ (a, 𝟙 S)` is the underlying morphism of `u`. -/
@[reassoc (attr := simp)]
lemma costructuredArrowHomEquiv_symm_fac {X : CostructuredArrow p S} {a : Fiber p S}
    (u : X ⟶ (Fiber.toCostructuredArrow p S).obj a) :
    K.hom X.hom (Fiber.mk rfl) ≫
      Fiber.fiberInclusion.map ((K.costructuredArrowHomEquiv X a).symm u) = u.left := by
  rw [← costructuredArrowHomEquiv_apply_left, Equiv.apply_symm_apply]

/-- `K.costructuredArrowHomEquiv` is natural in the fibre variable. -/
lemma costructuredArrowHomEquiv_naturality {X : CostructuredArrow p S} {a a' : Fiber p S}
    (g : a ⟶ a') (ψ : K.obj X.hom (Fiber.mk rfl) ⟶ a) :
    K.costructuredArrowHomEquiv X a' (ψ ≫ g) =
      K.costructuredArrowHomEquiv X a ψ ≫ (Fiber.toCostructuredArrow p S).map g := by
  ext
  simp only [costructuredArrowHomEquiv_apply_left, Functor.map_comp, CostructuredArrow.comp_left,
    Fiber.toCostructuredArrow_map_left]
  -- `simp` does not rewrite with `assoc` here, as `fiberInclusion.obj (Fiber.mk rfl)` is `X.left`
  -- only by `rfl`.
  exact (assoc _ _ _).symm

variable (S) in
/-- The left adjoint of `Fiber.toCostructuredArrow p S` given by a cocleavage `K`: it sends
`(x, f : p.obj x ⟶ S)` to the chosen pushforward of `x` along `f`. -/
-- Exposed: the statement of `costructuredArrowAdjunction_unit_app_left` only typechecks when
-- `costructuredArrowPushforward` unfolds. It is `implicit_reducible`, like
-- `Cleavage.structuredArrowPullback`.
@[expose, implicit_reducible, simps! obj]
noncomputable def costructuredArrowPushforward : CostructuredArrow p S ⥤ Fiber p S :=
  Adjunction.leftAdjointOfEquiv K.costructuredArrowHomEquiv
    fun _ _ _ g ψ ↦ K.costructuredArrowHomEquiv_naturality g ψ

variable (S) in
/-- The adjunction `K.costructuredArrowPushforward S ⊣ Fiber.toCostructuredArrow p S` given by a
cocleavage `K`. -/
noncomputable def costructuredArrowAdjunction :
    K.costructuredArrowPushforward S ⊣ Fiber.toCostructuredArrow p S :=
  Adjunction.adjunctionOfEquivLeft _ _

/-- The underlying morphisms of the unit of `K.costructuredArrowAdjunction S` are the chosen
cocartesian morphisms. -/
@[simp]
lemma costructuredArrowAdjunction_unit_app_left (X : CostructuredArrow p S) :
    ((K.costructuredArrowAdjunction S).unit.app X).left = K.hom X.hom (Fiber.mk rfl) := by
  simp only [costructuredArrowAdjunction, Adjunction.adjunctionOfEquivLeft_unit_app,
    costructuredArrowHomEquiv_apply_left, Functor.map_id]
  -- `simp` does not apply `comp_id` for the reason given in `costructuredArrowHomEquiv_naturality`.
  exact comp_id _

/-- The value of `K.costructuredArrowPushforward S` on `w : X ⟶ Y` is the morphism between the
chosen pushforwards induced by `w.left`. -/
@[reassoc (attr := simp)]
lemma costructuredArrowPushforward_map_fac {X Y : CostructuredArrow p S} (w : X ⟶ Y) :
    K.hom X.hom (Fiber.mk rfl) ≫
        Fiber.fiberInclusion.map ((K.costructuredArrowPushforward S).map w) =
      w.left ≫ K.hom Y.hom (Fiber.mk rfl) := by
  have h := Fiber.unit_app_left_comp_fiberInclusion_map (K.costructuredArrowAdjunction S) w
  simp only [costructuredArrowAdjunction_unit_app_left] at h
  -- The two sides are morphisms out of `X.left`, which is `fiberInclusion.obj (Fiber.mk rfl)` by
  -- `rfl`.
  exact h

end Cocleavage

/-! ### Marked costructured arrows -/

section Marking

variable (p) in
/-- The *marked* morphisms of `CostructuredArrow p S`, for a class `W` of morphisms of `𝒳`: those
whose underlying morphism in `𝒳` is in `W` or is strongly cocartesian. -/
def costructuredArrowMarking (W : MorphismProperty 𝒳) (S : 𝒮) :
    MorphismProperty (CostructuredArrow p S) :=
  fun _ _ w ↦ W w.left ∨ p.IsStronglyCocartesian (p.map w.left) w.left

variable {W : MorphismProperty 𝒳} {S : 𝒮}

lemma costructuredArrowMarking_iff {X Y : CostructuredArrow p S} (w : X ⟶ Y) :
    p.costructuredArrowMarking W S w ↔
      W w.left ∨ p.IsStronglyCocartesian (p.map w.left) w.left :=
  Iff.rfl

lemma costructuredArrowMarking_of_left {X Y : CostructuredArrow p S} (w : X ⟶ Y)
    (hw : W w.left) : p.costructuredArrowMarking W S w :=
  Or.inl hw

/-- A morphism of `CostructuredArrow p S` whose underlying morphism is strongly cocartesian over
some morphism of `𝒮` is marked. -/
lemma costructuredArrowMarking_of_isStronglyCocartesian_left {X Y : CostructuredArrow p S}
    (w : X ⟶ Y) {R R' : 𝒮} (f : R ⟶ R') [p.IsStronglyCocartesian f w.left] :
    p.costructuredArrowMarking W S w := by
  subst_hom_lift p f w.left
  exact Or.inr inferInstance

/-- Isomorphisms of `CostructuredArrow p S` are marked. -/
lemma isomorphisms_le_costructuredArrowMarking :
    MorphismProperty.isomorphisms _ ≤ p.costructuredArrowMarking W S := fun _ _ w hw ↦
  have : IsIso w := hw
  costructuredArrowMarking_of_isStronglyCocartesian_left w (p.map w.left)

instance : MorphismProperty.ContainsIdentities (p.costructuredArrowMarking W S) where
  id_mem _ := isomorphisms_le_costructuredArrowMarking _ (.infer_property _)

variable (p W) in
/-- The functors `CostructuredArrow.map g` preserve and reflect marked morphisms. -/
@[simp]
lemma costructuredArrowMarking_inverseImage_map {S' : 𝒮} (g : S ⟶ S') :
    (p.costructuredArrowMarking W S').inverseImage (CostructuredArrow.map g) =
      p.costructuredArrowMarking W S := by
  ext X Y w
  simp [costructuredArrowMarking_iff]

/-- The inclusion of the fibre sends the morphisms whose underlying morphism is in `W` to marked
morphisms. -/
lemma inverseImage_fiberInclusion_le_costructuredArrowMarking :
    W.inverseImage (Fiber.fiberInclusion (p := p) (S := S)) ≤
      (p.costructuredArrowMarking W S).inverseImage (Fiber.toCostructuredArrow p S) :=
  fun _ _ _ hψ ↦ costructuredArrowMarking_of_left _ (by simpa using hψ)

variable {G : CostructuredArrow p S ⥤ Fiber p S} (adj : G ⊣ Fiber.toCostructuredArrow p S)

include adj

/-- When `p.op` is fibred, the components of the unit of any adjunction
`G ⊣ Fiber.toCostructuredArrow p S` are marked. -/
theorem costructuredArrowMarking_unit_app [p.op.IsFibered] (X : CostructuredArrow p S) :
    p.costructuredArrowMarking W S (adj.unit.app X) :=
  have := Fiber.isStronglyCocartesian_unit_app_left adj X
  costructuredArrowMarking_of_isStronglyCocartesian_left _ X.hom

/-- Let `W` be a class of morphisms of `𝒳` that lies over identities of `𝒮` and is stable under
pushforward to the fibre over `S`: for every member `w : x ⟶ x'` over the identity of `R` and every
`f : R ⟶ S`, there are cocartesian lifts of `f` out of `x` and `x'` along which the pushforward of
`w` is again in `W`. Let `G` be a left adjoint of the inclusion of the fibre over `S`. If a
functor `F` out of the fibre inverts the morphisms whose underlying morphism is in `W`, then
`G ⋙ F` inverts all marked morphisms of `CostructuredArrow p S`. -/
theorem costructuredArrowMarking_isInvertedBy_comp
    (hWp : ∀ ⦃x x' : 𝒳⦄ (w : x ⟶ x'), W w → p.IsHomLift (𝟙 (p.obj x)) w)
    (hW : ∀ ⦃R : 𝒮⦄ ⦃x x' : 𝒳⦄ (w : x ⟶ x'), W w → p.IsHomLift (𝟙 R) w → ∀ f : R ⟶ S,
      ∃ (y y' : 𝒳) (φ : x ⟶ y) (φ' : x' ⟶ y') (ψ : y ⟶ y'), p.IsCocartesian f φ ∧
        p.IsCocartesian f φ' ∧ p.IsHomLift (𝟙 S) ψ ∧ φ ≫ ψ = w ≫ φ' ∧ W ψ)
    {D : Type u₃} [Category.{v₃} D] {F : Fiber p S ⥤ D}
    (hF : (W.inverseImage Fiber.fiberInclusion).IsInvertedBy F) :
    (p.costructuredArrowMarking W S).IsInvertedBy (G ⋙ F) := by
  rintro X Y w (hw | hw)
  · have := hWp w.left hw
    exact (MorphismProperty.IsInvertedBy.isoClosure_iff _ F).mpr hF _
      (Fiber.isoClosure_map_of_left adj hW w hw (p.obj X.left))
  · have := Fiber.isIso_map_of_isStronglyCocartesian_left adj w (p.map w.left)
    rw [Functor.comp_map]
    infer_instance

/-- When only the strongly cocartesian morphisms are marked, a left adjoint of the inclusion of the
fibre inverts all marked morphisms. -/
theorem costructuredArrowMarking_bot_isInvertedBy :
    (p.costructuredArrowMarking ⊥ S).IsInvertedBy G := by
  rintro X Y w (hw | hw)
  · exact hw.elim
  · exact Fiber.isIso_map_of_isStronglyCocartesian_left adj w (p.map w.left)

end Marking

end CategoryTheory.Functor
