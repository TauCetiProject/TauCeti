/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.ModuliProblem
import TauCeti.AlgebraicGeometry.AffineSpace.Basic

/-!
# Coarse moduli schemes of moduli problems on elliptic curves

A moduli problem `𝒫` on `Ell/B` which is not rigid is not representable, for instance because an
elliptic curve with level structure may have automorphisms. Katz and Mazur attach to it a *coarse
moduli scheme* `M(𝒫)`: a scheme over `B` with a morphism `S ⟶ M(𝒫)` for every elliptic curve `E/S`
with a level structure `α ∈ 𝒫(E/S)`, naturally in `(E/S, α)`, which is universal among schemes with
such a family of morphisms, and whose points over an algebraically closed field are the isomorphism
classes of elliptic curves with level structure over that field.

## Main definitions

* `TauCeti.AlgebraicGeometry.CoarseModuliData P`: a coarse moduli scheme for `P`, with its
  classifying morphisms.
* `TauCeti.AlgebraicGeometry.CoarseModuliData.desc`: the morphism out of the coarse moduli scheme
  given by a natural family of morphisms.
* `TauCeti.AlgebraicGeometry.CoarseModuliData.map`: the morphism of coarse moduli schemes induced by
  a morphism of moduli problems. It is compatible with identities and composition, so an isomorphism
  of moduli problems induces an isomorphism (`CoarseModuliData.mapIso`). In particular two coarse
  moduli schemes for the same problem are isomorphic, compatibly with the classifying morphisms.
* `TauCeti.AlgebraicGeometry.CoarseModuliData.ofIso`: transport of coarse moduli data along an
  isomorphism of schemes.
* `TauCeti.AlgebraicGeometry.CoarseModuliData.mapAut`: the action of the automorphisms of a moduli
  problem on its coarse moduli scheme. This is an action over `B`
  (`CoarseModuliData.mapAutOver`).
* `TauCeti.AlgebraicGeometry.CoarseModuliData.IsZariskiLocal`: the universal property holds over
  every open subscheme of the coarse moduli scheme.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, §8.1.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry

variable {B : Scheme.{u}}

/-- **Coarse moduli data** for a moduli problem `P` on `Ell/B` (Katz–Mazur 8.1.1–8.1.3): a scheme
`M` over `B`, natural classifying morphisms to `M` from the bases of elliptic curves with level
structure, the universal property among such families of morphisms, and the description of the
points of `M` over algebraically closed fields. -/
structure CoarseModuliData (P : ModuliProblem B) where
  /-- The coarse moduli scheme. -/
  M : Scheme.{u}
  /-- The structure morphism of the coarse moduli scheme. -/
  structureMap : M ⟶ B
  /-- The morphism to the coarse moduli scheme classifying a level structure `α` on `X`. -/
  classify (X : EllObj B) (α : P.obj (op X)) : X.base ⟶ M
  /-- Classifying morphisms are morphisms over `B`. -/
  classify_over (X : EllObj B) (α : P.obj (op X)) : classify X α ≫ structureMap = X.structureMap
  /-- Classifying morphisms are compatible with pullback of level structures. -/
  classify_natural {X Y : EllObj B} (f : X ⟶ Y) (α : P.obj (op Y)) :
    classify X (P.map f.op α) = f.base ≫ classify Y α
  /-- A natural family of morphisms to a scheme `Z` factors uniquely through `M`. -/
  universal (Z : Scheme.{u}) (g : ∀ X : EllObj B, P.obj (op X) → (X.base ⟶ Z)) :
    (∀ {X Y : EllObj B} (f : X ⟶ Y) (α : P.obj (op Y)), g X (P.map f.op α) = f.base ≫ g Y α) →
      ∃! φ : M ⟶ Z, ∀ X α, classify X α ≫ φ = g X α
  /-- Every point of `M` over an algebraically closed field classifies a level structure on an
  elliptic curve over that field. -/
  surjective_algClosed (k : Type u) [Field k] [IsAlgClosed k] (t : Spec (.of k) ⟶ M) :
    ∃ (s : Spec (.of k) ⟶ B) (E : EllipticCurveGeom (Spec (.of k))) (α : P.obj (op ⟨_, s, E⟩)),
      classify ⟨_, s, E⟩ α = t
  /-- Two elliptic curves with level structure over an algebraically closed field which are
  classified by the same point of `M` are isomorphic. -/
  injective_algClosed (k : Type u) [Field k] [IsAlgClosed k] (s : Spec (.of k) ⟶ B)
    (E E' : EllipticCurveGeom (Spec (.of k)))
    (α : P.obj (op ⟨_, s, E⟩)) (α' : P.obj (op ⟨_, s, E'⟩)) :
    classify ⟨_, s, E⟩ α = classify ⟨_, s, E'⟩ α' →
      ∃ σ : (⟨_, s, E⟩ : EllObj B) ≅ ⟨_, s, E'⟩, σ.hom.base = 𝟙 _ ∧ P.map σ.hom.op α' = α

namespace CoarseModuliData

variable {P P' P'' : ModuliProblem B} (C : CoarseModuliData P) (C' : CoarseModuliData P')
  (C'' : CoarseModuliData P'')

attribute [reassoc (attr := simp)] classify_over

attribute [reassoc, simp] classify_natural

/-- Morphisms out of a coarse moduli scheme are determined by their composites with the classifying
morphisms. -/
theorem hom_ext {Z : Scheme.{u}} {φ ψ : C.M ⟶ Z}
    (h : ∀ X α, C.classify X α ≫ φ = C.classify X α ≫ ψ) : φ = ψ :=
  (C.universal Z (fun X α ↦ C.classify X α ≫ ψ) fun f α ↦ by
    rw [C.classify_natural, Category.assoc]).unique h fun _ _ ↦ rfl

/-- Functions on a coarse moduli scheme are determined by their pullbacks along the classifying
morphisms. -/
theorem function_ext {x y : Γ(C.M, ⊤)}
    (h : ∀ X α, (C.classify X α).appTop x = (C.classify X α).appTop y) : x = y := by
  -- a function is a morphism to the affine line over `ℤ`
  have h' := C.hom_ext (φ := (AffineSpace.toSpecMvPolyIntEquiv PUnit).symm fun _ ↦ x)
    (ψ := (AffineSpace.toSpecMvPolyIntEquiv PUnit).symm fun _ ↦ y) fun X α ↦ by
      simp only [AffineSpace.comp_toSpecMvPolyIntEquiv_symm, Function.comp_def, h]
  exact Function.const_injective ((AffineSpace.toSpecMvPolyIntEquiv PUnit).symm.injective h')

section Desc

variable {Z : Scheme.{u}} (g : ∀ X : EllObj B, P.obj (op X) → (X.base ⟶ Z))
  (hg : ∀ {X Y : EllObj B} (f : X ⟶ Y) (α : P.obj (op Y)), g X (P.map f.op α) = f.base ≫ g Y α)

/-- The morphism out of the coarse moduli scheme given by a natural family of morphisms `g`. -/
noncomputable def desc : C.M ⟶ Z := (C.universal Z g hg).choose

/-- The defining property of `desc`. -/
@[reassoc (attr := simp)]
theorem classify_desc (X : EllObj B) (α : P.obj (op X)) : C.classify X α ≫ C.desc g hg = g X α :=
  (C.universal Z g hg).choose_spec.1 X α

end Desc

/-- **Functoriality of coarse moduli schemes**: the morphism induced by a morphism of moduli
problems. It sends the point classifying `α` to the point classifying `φ(α)`. -/
noncomputable def map (φ : P ⟶ P') : C.M ⟶ C'.M :=
  C.desc (fun X α ↦ C'.classify X (φ.app (op X) α)) fun f α ↦ by
    rw [NatTrans.naturality_apply, C'.classify_natural]

/-- The defining property of `map`. -/
@[reassoc (attr := simp)]
theorem classify_map (φ : P ⟶ P') (X : EllObj B) (α : P.obj (op X)) :
    C.classify X α ≫ C.map C' φ = C'.classify X (φ.app (op X) α) := by
  rw [map, classify_desc]
  intro _ _ f α
  rw [NatTrans.naturality_apply, C'.classify_natural]

/-- The induced morphism is a morphism over `B`. -/
@[reassoc (attr := simp)]
theorem map_structureMap (φ : P ⟶ P') : C.map C' φ ≫ C'.structureMap = C.structureMap :=
  C.hom_ext fun X α ↦ by simp

/-- The identity of a moduli problem induces the identity of its coarse moduli scheme. -/
@[simp]
theorem map_id : C.map C (𝟙 P) = 𝟙 C.M := C.hom_ext fun X α ↦ by simp

/-- Induced morphisms are compatible with composition. -/
@[reassoc (attr := simp)]
theorem map_comp_map (φ : P ⟶ P') (ψ : P' ⟶ P'') : C.map C' φ ≫ C'.map C'' ψ = C.map C'' (φ ≫ ψ) :=
  C.hom_ext fun X α ↦ by simp

/-- **Coarse moduli schemes only see isomorphism classes.** Let `φ` and `ψ` be morphisms `𝒫 ⟶ 𝒫'`
such that `φ(α)` and `ψ(α)` differ by an automorphism of the elliptic curve over the identity of its
base, for every `𝒫`-structure `α`. Then `φ` and `ψ` induce the same morphism of coarse moduli
schemes. -/
theorem map_eq_map_of_forall_exists {φ ψ : P ⟶ P'}
    (h : ∀ (X : EllObj B) (α : P.obj (op X)), ∃ σ : X ⟶ X, σ.base = 𝟙 X.base ∧
      P'.map σ.op (φ.app _ α) = ψ.app _ α) : C.map C' φ = C.map C' ψ :=
  C.hom_ext fun X α ↦ by
    obtain ⟨σ, hσ, e⟩ := h X α
    rw [classify_map, classify_map, ← e, classify_natural, hσ, Category.id_comp]

/-- An isomorphism of moduli problems induces an isomorphism of coarse moduli schemes. For the
identity of `𝒫`, this is the uniqueness of the coarse moduli scheme of `𝒫`. -/
noncomputable def mapIso (e : P ≅ P') : C.M ≅ C'.M where
  hom := C.map C' e.hom
  inv := C'.map C e.inv

/-- The isomorphism `mapIso e` is induced by `e.hom`. -/
@[simp]
theorem mapIso_hom (e : P ≅ P') : (C.mapIso C' e).hom = C.map C' e.hom := (rfl)

/-- The inverse of `mapIso e` is induced by `e.inv`. -/
@[simp]
theorem mapIso_inv (e : P ≅ P') : (C.mapIso C' e).inv = C'.map C e.inv := (rfl)

/-- **Transport of coarse moduli data** along an isomorphism `e : C.M ≅ M`: a scheme isomorphic to a
coarse moduli scheme is one, with the classifying morphisms followed by `e`. -/
@[expose, simps]
noncomputable def ofIso {M : Scheme.{u}} (e : C.M ≅ M) : CoarseModuliData P where
  M := M
  structureMap := e.inv ≫ C.structureMap
  classify X α := C.classify X α ≫ e.hom
  classify_over X α := by simp
  classify_natural f α := by simp
  universal Z g hg := by
    refine ⟨e.inv ≫ C.desc g hg, fun X α ↦ by simp, fun φ hφ ↦ ?_⟩
    rw [Iso.eq_inv_comp]
    exact C.hom_ext fun X α ↦ by simpa using hφ X α
  surjective_algClosed k _ _ t := by
    obtain ⟨s, E, α, h⟩ := C.surjective_algClosed k (t ≫ e.inv)
    exact ⟨s, E, α, by simp [h]⟩
  injective_algClosed k _ _ s E E' α α' h :=
    C.injective_algClosed k s E E' α α' ((cancel_mono e.hom).mp h)

/-- The morphism to a transported coarse moduli scheme induced by a morphism of moduli problems. -/
@[simp]
theorem map_ofIso {M : Scheme.{u}} (e : C'.M ≅ M) (φ : P ⟶ P') :
    C.map (C'.ofIso e) φ = C.map C' φ ≫ e.hom :=
  C.hom_ext fun X α ↦
    (C.classify_map _ φ X α).trans (C.classify_map_assoc C' φ X α e.hom).symm

/-- Automorphisms of a moduli problem act on its coarse moduli scheme by functoriality. An action
`ρ : H →* Aut 𝒫` of a group on `𝒫` thus induces the action `C.mapAut.comp ρ` on `C.M`. -/
noncomputable def mapAut : Aut P →* Aut C.M where
  toFun σ := .of (C.mapIso C σ.asIso)
  map_one' := by ext1; ext1; simp
  map_mul' σ τ := by ext1; ext1; simp

/-- The automorphism `mapAut σ` of the coarse moduli scheme is the one induced by `σ`. -/
@[simp]
theorem mapAut_apply_asIso (σ : Aut P) : (C.mapAut σ).asIso = C.mapIso C σ.asIso := (rfl)

/-- The action `mapAut` of the automorphisms of a moduli problem on its coarse moduli scheme, as an
action by automorphisms over `B`. -/
noncomputable def mapAutOver : Aut P →* Aut (Over.mk C.structureMap) where
  toFun σ := .of (Over.isoMk (C.mapIso C σ.asIso))
  map_one' := by ext1; ext1; ext1; simp
  map_mul' σ τ := by ext1; ext1; ext1; simp

/-- The morphism underlying the automorphism `mapAutOver σ` is the one induced by `σ`. -/
@[simp]
theorem mapAutOver_apply_asIso_hom_left (σ : Aut P) :
    (C.mapAutOver σ).asIso.hom.left = C.map C σ.asIso.hom := (rfl)

/-- The morphism underlying the inverse of `mapAutOver σ` is the one induced by the inverse of
`σ`. -/
@[simp]
theorem mapAutOver_apply_asIso_inv_left (σ : Aut P) :
    (C.mapAutOver σ).asIso.inv.left = C.map C σ.asIso.inv := (rfl)

/-- Forgetting the structure morphism to `B` takes `mapAutOver` to `mapAut`. -/
@[simp]
theorem forget_mapAut_comp_mapAutOver :
    ((Over.forget B).mapAut (Over.mk C.structureMap)).comp C.mapAutOver = C.mapAut := (rfl)

/-- Coarse moduli data are **Zariski-local** if the universal property holds over every open
subscheme `i : O ⟶ C.M`. Consider the elliptic curves with level structure whose classifying
morphism factors as `c ≫ i` for some `c : X.base ⟶ O`. The condition is that every natural family of
morphisms `g` from the bases of these to a scheme `Z` factors uniquely through `O`. For `i = 𝟙 C.M`
this is the field `universal`. The condition is what is needed to glue coarse moduli schemes. -/
def IsZariskiLocal : Prop :=
  ∀ ⦃O Z : Scheme.{u}⦄ (i : O ⟶ C.M) [IsOpenImmersion i]
    (g : ∀ (X : EllObj B) (α : P.obj (op X)) (c : X.base ⟶ O),
      c ≫ i = C.classify X α → (X.base ⟶ Z)),
    (∀ {X Y : EllObj B} (f : X ⟶ Y) (α : P.obj (op Y)) (c : Y.base ⟶ O)
      (hc : c ≫ i = C.classify Y α),
      g X (P.map f.op α) (f.base ≫ c)
        (by rw [Category.assoc, hc, C.classify_natural]) = f.base ≫ g Y α c hc) →
    ∃! φ : O ⟶ Z, ∀ (X : EllObj B) (α : P.obj (op X)) (c : X.base ⟶ O)
      (hc : c ≫ i = C.classify X α), c ≫ φ = g X α c hc

variable {C} in
/-- The defining condition of `IsZariskiLocal`. -/
theorem isZariskiLocal_iff : C.IsZariskiLocal ↔
    ∀ ⦃O Z : Scheme.{u}⦄ (i : O ⟶ C.M) [IsOpenImmersion i]
      (g : ∀ (X : EllObj B) (α : P.obj (op X)) (c : X.base ⟶ O),
        c ≫ i = C.classify X α → (X.base ⟶ Z)),
      (∀ {X Y : EllObj B} (f : X ⟶ Y) (α : P.obj (op Y)) (c : Y.base ⟶ O)
        (hc : c ≫ i = C.classify Y α),
        g X (P.map f.op α) (f.base ≫ c)
          (by rw [Category.assoc, hc, C.classify_natural]) = f.base ≫ g Y α c hc) →
      ∃! φ : O ⟶ Z, ∀ (X : EllObj B) (α : P.obj (op X)) (c : X.base ⟶ O)
        (hc : c ≫ i = C.classify X α), c ≫ φ = g X α c hc :=
  Iff.rfl

variable {C} in
/-- The universal property of Zariski-local coarse moduli data over an open subscheme
`i : O ⟶ C.M`. -/
theorem IsZariskiLocal.existsUnique (hC : C.IsZariskiLocal) {O Z : Scheme.{u}} (i : O ⟶ C.M)
    [IsOpenImmersion i]
    (g : ∀ (X : EllObj B) (α : P.obj (op X)) (c : X.base ⟶ O),
      c ≫ i = C.classify X α → (X.base ⟶ Z))
    (hg : ∀ {X Y : EllObj B} (f : X ⟶ Y) (α : P.obj (op Y)) (c : Y.base ⟶ O)
      (hc : c ≫ i = C.classify Y α),
      g X (P.map f.op α) (f.base ≫ c)
        (by rw [Category.assoc, hc, C.classify_natural]) = f.base ≫ g Y α c hc) :
    ∃! φ : O ⟶ Z, ∀ (X : EllObj B) (α : P.obj (op X)) (c : X.base ⟶ O)
      (hc : c ≫ i = C.classify X α), c ≫ φ = g X α c hc :=
  isZariskiLocal_iff.mp hC i g hg

variable {C} in
/-- If `C` is Zariski-local, then morphisms out of an open subscheme `i : O ⟶ C.M` are determined
by their composites with the classifying morphisms which factor through `i`. -/
theorem IsZariskiLocal.hom_ext (hC : C.IsZariskiLocal) {O Z : Scheme.{u}} (i : O ⟶ C.M)
    [IsOpenImmersion i] {φ ψ : O ⟶ Z}
    (h : ∀ (X : EllObj B) (α : P.obj (op X)) (c : X.base ⟶ O),
      c ≫ i = C.classify X α → c ≫ φ = c ≫ ψ) : φ = ψ :=
  (hC.existsUnique i (fun _ _ c _ ↦ c ≫ ψ) fun _ _ _ _ ↦ Category.assoc _ _ _).unique h
    fun _ _ _ _ ↦ rfl

end CoarseModuliData

end TauCeti.AlgebraicGeometry
