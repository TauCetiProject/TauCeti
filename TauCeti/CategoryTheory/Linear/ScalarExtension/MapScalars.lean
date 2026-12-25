/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Linear.DeligneProduct.Functoriality
public import TauCeti.CategoryTheory.Linear.ScalarExtension

/-!
# Change of coefficients of an extension of scalars

Let `C` be a `k`-linear category and `φ : k →+* E` a ring homomorphism, so that
`TauCeti.LinearScalarExtension φ C` has the objects of `C` and the morphisms `E ⊗[k] (X ⟶ Y)`.
A ring homomorphism `g : E →+* E'` with `g ∘ φ = φ'` induces the functor
`TauCeti.LinearScalarExtension.mapScalars C g hg`, the identity on objects and
`a ⊗ f ↦ g a ⊗ f` on morphisms. It is additive and `g`-semilinear, it is compatible with
identities and composites of ring homomorphisms, and a ring isomorphism induces an equivalence
`TauCeti.LinearScalarExtension.mapScalarsEquiv`.

## Main definitions

* `TauCeti.LinearScalarExtension.mapScalars`: the change of coefficients along `g : E →+* E'`.
* `TauCeti.LinearScalarExtension.mapScalarsEquiv`: the equivalence induced by a ring isomorphism.

## References

* T. Feng, *Smith theory and cyclic base change functoriality*, Forum Math. Pi **12** (2024),
  e1, Construction 4.17.
-/

public section

noncomputable section

open CategoryTheory TensorProduct

universe w w' w'' w''' v₁ u₁

namespace TauCeti.LinearScalarExtension

variable {k : Type w} [CommSemiring k] {E : Type w'} [CommRing E] {E' : Type w''} [CommRing E']
  {E'' : Type w'''} [CommRing E''] {φ : k →+* E} {φ' : k →+* E'} {φ'' : k →+* E''}
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]

variable (C) in
/-- The **change of coefficients** of the extension of scalars along a ring homomorphism
`g : E →+* E'` with `g ∘ φ = φ'`: the identity on objects, and `a ⊗ f ↦ g a ⊗ f` on morphisms. It
is additive and `g`-semilinear (`TauCeti.LinearScalarExtension.mapScalars_map_smul`). On morphisms
it is the functor `TauCeti.LinearTensor.map` of the linear tensor products
`LinearTensor k (SingleObj E) C ⥤ LinearTensor k (SingleObj E') C` induced by `g`, regarded as a
`k`-algebra homomorphism through `φ` and `φ'`, and the identity of `C`. -/
@[expose] def mapScalars (g : E →+* E') (hg : g.comp φ = φ') :
    LinearScalarExtension φ C ⥤ LinearScalarExtension φ' C :=
  letI := φ.toAlgebra
  letI := φ'.toAlgebra
  let gₐ : E →ₐ[k] E' := { g with commutes' := RingHom.congr_fun hg }
  { obj X := mk X.obj
    map t := (LinearTensor.map k (SingleObj.mapHom E E' (gₐ : E →* E')) (𝟭 C)).map t
    map_id _ := (LinearTensor.map k (SingleObj.mapHom E E' (gₐ : E →* E')) (𝟭 C)).map_id _
    map_comp t t' :=
      (LinearTensor.map k (SingleObj.mapHom E E' (gₐ : E →* E')) (𝟭 C)).map_comp t t' }

@[simp]
theorem mapScalars_obj (g : E →+* E') (hg : g.comp φ = φ') (X : LinearScalarExtension φ C) :
    (mapScalars C g hg).obj X = mk X.obj :=
  (rfl)

@[simp]
theorem mapScalars_map_tmul (g : E →+* E') (hg : g.comp φ = φ') {X Y : C} (a : E) (f : X ⟶ Y) :
    (mapScalars C g hg).map (tmul (φ := φ) a f) = tmul (g a) f :=
  letI := φ.toAlgebra
  letI := φ'.toAlgebra
  (congrArg _ (tmul_def a f)).trans <|
    (LinearTensor.map_map_tmul _ (𝟭 C) (X := SingleObj.star E) (X' := SingleObj.star E) a f).trans
      (tmul_def (g a) f).symm

instance (g : E →+* E') (hg : g.comp φ = φ') : (mapScalars C g hg).Additive :=
  letI := φ.toAlgebra
  letI := φ'.toAlgebra
  -- on morphisms, `mapScalars C g hg` is a functor of linear tensor products, see `mapScalars`
  { map_add {_ _} t t' := Functor.map_add (LinearTensor.map k (SingleObj.mapHom E E'
      (({ g with commutes' := RingHom.congr_fun hg } : E →ₐ[k] E') : E →* E')) (𝟭 C)) (f := t)
        (g := t') }

/-- The change of coefficients along `g` is `g`-semilinear. -/
@[simp]
theorem mapScalars_map_smul (g : E →+* E') (hg : g.comp φ = φ') {X Y : LinearScalarExtension φ C}
    (a : E) (t : X ⟶ Y) : (mapScalars C g hg).map (a • t) = g a • (mapScalars C g hg).map t := by
  induction t using hom_induction_on with
  | tmul b f =>
    rw [smul_tmul', mapScalars_map_tmul, mapScalars_map_tmul, map_mul, ← smul_tmul']
    -- the two sides are the same morphism, typed between `mk X.obj` and `mk Y.obj` on the left
    -- and between their images under `mapScalars C g hg` on the right, equal by `mapScalars_obj`
    rfl
  | add t t' ht ht' => rw [smul_add, Functor.map_add, Functor.map_add, ht, ht', smul_add]

/-- The change of coefficients restricts to the functor from `C`, up to the identity
isomorphism. -/
def inclCompMapScalarsIso (g : E →+* E') (hg : g.comp φ = φ') :
    incl φ C ⋙ mapScalars C g hg ≅ incl φ' C :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦
    -- the components are identities, and `(incl φ C ⋙ mapScalars C g hg).map f` is
    -- `(mapScalars C g hg).map (tmul 1 f)`, both by definition
    have h : (mapScalars C g hg).map (tmul 1 f) = tmul 1 f :=
      (mapScalars_map_tmul g hg 1 f).trans (by rw [map_one])
    (Category.comp_id _).trans (h.trans (Category.id_comp _).symm)

@[simp]
theorem inclCompMapScalarsIso_hom_app (g : E →+* E') (hg : g.comp φ = φ') (X : C) :
    (inclCompMapScalarsIso g hg).hom.app X = 𝟙 _ :=
  (rfl)

@[simp]
theorem inclCompMapScalarsIso_inv_app (g : E →+* E') (hg : g.comp φ = φ') (X : C) :
    (inclCompMapScalarsIso g hg).inv.app X = 𝟙 _ :=
  (rfl)

/-- Two successive changes of coefficients send `a ⊗ f` to `g' (g a) ⊗ f`. -/
private theorem mapScalars_map_mapScalars_map_tmul (g : E →+* E') (hg : g.comp φ = φ')
    (g' : E' →+* E'') (hg' : g'.comp φ' = φ'') {X Y : C} (a : E) (f : X ⟶ Y) :
    (mapScalars C g' hg').map ((mapScalars C g hg).map (tmul (φ := φ) a f)) = tmul (g' (g a)) f :=
  -- `(mapScalars C g hg).obj (mk X)` is `mk X` by definition, see `mapScalars_obj`
  (congrArg (mapScalars C g' hg').map (mapScalars_map_tmul g hg a f)).trans
    (mapScalars_map_tmul g' hg' (g a) f)

variable (C) in
/-- The change of coefficients along the identity is the identity functor. -/
def mapScalarsId : mapScalars C (RingHom.id E) (RingHom.id_comp φ) ≅ 𝟭 _ :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun t ↦
    naturality_of_tmul (F := mapScalars C (RingHom.id E) (RingHom.id_comp φ)) (G := 𝟭 _)
      (fun _ ↦ 𝟙 _) (fun a f ↦ by
        -- the components are identities, and both sides are the same pure tensor between objects
        -- which agree by definition
        refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
        exact mapScalars_map_tmul _ _ a f) t

@[simp]
theorem mapScalarsId_hom_app (X : LinearScalarExtension φ C) :
    (mapScalarsId C).hom.app X = 𝟙 _ :=
  (rfl)

@[simp]
theorem mapScalarsId_inv_app (X : LinearScalarExtension φ C) :
    (mapScalarsId C).inv.app X = 𝟙 _ :=
  (rfl)

variable (C) in
/-- The change of coefficients along a composite is the composite of the changes of
coefficients. -/
def mapScalarsComp (g : E →+* E') (hg : g.comp φ = φ') (g' : E' →+* E'') (hg' : g'.comp φ' = φ'') :
    mapScalars C (g'.comp g) (by rw [RingHom.comp_assoc, hg, hg']) ≅
      mapScalars C g hg ⋙ mapScalars C g' hg' :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun t ↦
    naturality_of_tmul (F := mapScalars C (g'.comp g) (by rw [RingHom.comp_assoc, hg, hg']))
      (G := mapScalars C g hg ⋙ mapScalars C g' hg') (fun _ ↦ 𝟙 _) (fun a f ↦ by
        -- the components are identities, and both sides are the same pure tensor between objects
        -- which agree by definition
        refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
        exact (mapScalars_map_tmul _ _ a f).trans
          (mapScalars_map_mapScalars_map_tmul g hg g' hg' a f).symm) t

@[simp]
theorem mapScalarsComp_hom_app (g : E →+* E') (hg : g.comp φ = φ') (g' : E' →+* E'')
    (hg' : g'.comp φ' = φ'') (X : LinearScalarExtension φ C) :
    (mapScalarsComp C g hg g' hg').hom.app X = 𝟙 _ :=
  (rfl)

@[simp]
theorem mapScalarsComp_inv_app (g : E →+* E') (hg : g.comp φ = φ') (g' : E' →+* E'')
    (hg' : g'.comp φ' = φ'') (X : LinearScalarExtension φ C) :
    (mapScalarsComp C g hg g' hg').inv.app X = 𝟙 _ :=
  (rfl)

variable (C) in
/-- The change of coefficients along a ring isomorphism `e : E ≃+* E'` with `e ∘ φ = φ'` is an
equivalence, with inverse the change of coefficients along `e⁻¹`. -/
@[expose] def mapScalarsEquiv (e : E ≃+* E') (he : (e : E →+* E').comp φ = φ') :
    LinearScalarExtension φ C ≌ LinearScalarExtension φ' C :=
  have he' : (e.symm : E' →+* E).comp φ' = φ := by
    rw [← he, ← RingHom.comp_assoc, RingEquiv.symm_comp, RingHom.id_comp]
  { functor := mapScalars C (e : E →+* E') he
    inverse := mapScalars C (e.symm : E' →+* E) he'
    unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) fun t ↦
      naturality_of_tmul (F := 𝟭 _)
        (G := mapScalars C (e : E →+* E') he ⋙ mapScalars C (e.symm : E' →+* E) he')
        (fun _ ↦ 𝟙 _) (fun a f ↦ by
          -- the components are identities, and both sides are the same pure tensor between
          -- objects which agree by definition
          refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
          exact ((mapScalars_map_mapScalars_map_tmul _ he _ he' a f).trans
            (congrArg (tmul (φ := φ) · f) (e.symm_apply_apply a))).symm) t
    counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) fun t ↦
      naturality_of_tmul
        (F := mapScalars C (e.symm : E' →+* E) he' ⋙ mapScalars C (e : E →+* E') he) (G := 𝟭 _)
        (fun _ ↦ 𝟙 _) (fun a f ↦ by
          -- the components are identities, and both sides are the same pure tensor between
          -- objects which agree by definition
          refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
          exact (mapScalars_map_mapScalars_map_tmul _ he' _ he a f).trans
            (congrArg (tmul (φ := φ') · f) (e.apply_symm_apply a))) t
    -- the components of the unit and the counit are identities
    functor_unitIso_comp X :=
      (Category.comp_id _).trans ((mapScalars C (e : E →+* E') he).map_id X) }

@[simp]
theorem mapScalarsEquiv_functor (e : E ≃+* E') (he : (e : E →+* E').comp φ = φ') :
    (mapScalarsEquiv C e he).functor = mapScalars C (e : E →+* E') he :=
  (rfl)

@[simp]
theorem mapScalarsEquiv_inverse (e : E ≃+* E') (he : (e : E →+* E').comp φ = φ') :
    (mapScalarsEquiv C e he).inverse =
      mapScalars C (e.symm : E' →+* E)
        (by rw [← he, ← RingHom.comp_assoc, RingEquiv.symm_comp, RingHom.id_comp]) :=
  (rfl)

/-- The functor of `TauCeti.LinearScalarExtension.mapScalarsEquiv` is additive; its inverse is then
additive by `CategoryTheory.Equivalence.inverse_additive`. -/
instance (e : E ≃+* E') (he : (e : E →+* E').comp φ = φ') :
    (mapScalarsEquiv C e he).functor.Additive :=
  inferInstanceAs (mapScalars C (e : E →+* E') he).Additive

@[simp]
theorem mapScalarsEquiv_unitIso_hom_app (e : E ≃+* E') (he : (e : E →+* E').comp φ = φ')
    (X : LinearScalarExtension φ C) : (mapScalarsEquiv C e he).unitIso.hom.app X = 𝟙 _ :=
  (rfl)

@[simp]
theorem mapScalarsEquiv_unitIso_inv_app (e : E ≃+* E') (he : (e : E →+* E').comp φ = φ')
    (X : LinearScalarExtension φ C) : (mapScalarsEquiv C e he).unitIso.inv.app X = 𝟙 _ :=
  (rfl)

@[simp]
theorem mapScalarsEquiv_counitIso_hom_app (e : E ≃+* E') (he : (e : E →+* E').comp φ = φ')
    (X : LinearScalarExtension φ' C) : (mapScalarsEquiv C e he).counitIso.hom.app X = 𝟙 _ :=
  (rfl)

@[simp]
theorem mapScalarsEquiv_counitIso_inv_app (e : E ≃+* E') (he : (e : E →+* E').comp φ = φ')
    (X : LinearScalarExtension φ' C) : (mapScalarsEquiv C e he).counitIso.inv.app X = 𝟙 _ :=
  (rfl)

end TauCeti.LinearScalarExtension
