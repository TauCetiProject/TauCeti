/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Linear.ScalarExtension

/-!
# Change of coefficients and linearization along a form

Let `C` be a `k`-linear category and `φ : k →+* E` a ring homomorphism, so that
`TauCeti.LinearScalarExtension φ C` has the objects of `C` and the morphisms `E ⊗[k] (X ⟶ Y)`.
A ring homomorphism `g : E →+* E'` with `g ∘ φ = φ'` induces the functor
`TauCeti.LinearScalarExtension.mapScalars C g hg`, the identity on objects and
`a ⊗ f ↦ g a ⊗ f` on morphisms. It is additive and `g`-semilinear, it is compatible with
identities and composites of ring homomorphisms, and a ring isomorphism induces an equivalence
`TauCeti.LinearScalarExtension.mapScalarsEquiv`.

The main application is to a *form*. Let `C₀` be an `R`-linear category, `k` an `R`-algebra and
`C = k ⊗[R] C₀` the extension of scalars `LinearScalarExtension (algebraMap R k) C₀`. An
`R`-algebra endomorphism `ψ` of `k` induces the `ψ`-semilinear endofunctor
`Fr_{C₀} = mapScalars C₀ ψ _` of `C`, which fixes the morphisms of `C₀` and applies `ψ` to
scalars. When `ψ` is an automorphism, for instance the Frobenius
`FiniteField.frobeniusAlgEquiv (ZMod p) k p` of a perfect field `k` of characteristic `p`, it is
a self-equivalence with the specified inverse `mapScalars C₀ ψ⁻¹ _`.

* The twist `C^(ψ) = LinearScalarExtension ψ C` of `C` along `ψ` is identified with `C` by the
  `k`-linear equivalence `TauCeti.LinearScalarExtension.formEquivalence`, under which the
  tautological functor `C ⥤ C^(ψ)` becomes `Fr_{C₀}`
  (`TauCeti.LinearScalarExtension.inclCompFormEquivalenceFunctorIso`). Without a form only the
  twist is canonical.
* A `ψ`-semilinear additive functor `F` out of `C` is linearized to the `k`-linear functor
  `TauCeti.LinearScalarExtension.linearize F hF`, which has the same objects as `F` and sends
  `a ⊗ f` to `a • F (1 ⊗ f)`. It is the unique `k`-linear functor `L` with `Fr_{C₀} ⋙ L ≅ F`
  (`TauCeti.LinearScalarExtension.mapScalarsCompLinearizeIso` and
  `TauCeti.LinearScalarExtension.linearizeUnique`), and for an automorphism `ψ` it is
  `Fr_{C₀}⁻¹ ⋙ F`: the inverse of `ψ` is applied on the source
  (`TauCeti.LinearScalarExtension.linearizeIsoOfAlgEquiv`).

This is the categorical counterpart of the linearization of semilinear ring homomorphisms along a
form of an algebra, `TauCeti.AlgebraTwist.linearize`.

## Main definitions

* `TauCeti.LinearScalarExtension.mapScalars`: the change of coefficients along `g : E →+* E'`.
* `TauCeti.LinearScalarExtension.mapScalarsEquiv`: the equivalence induced by a ring isomorphism.
* `TauCeti.LinearScalarExtension.formEquivalence`: for an `R`-algebra endomorphism `ψ` of `k`, the
  `k`-linear equivalence `(k ⊗[R] C₀)^(ψ) ≌ k ⊗[R] C₀`.
* `TauCeti.LinearScalarExtension.linearize`: the linearization along the form `C₀` of a
  `ψ`-semilinear functor out of `k ⊗[R] C₀`.

## References

* T. Feng, *Smith theory and cyclic base change functoriality*, Forum Math. Pi **12** (2024),
  e1, Construction 4.17 and display (4.6).
-/

public section

noncomputable section

open CategoryTheory TensorProduct

universe w w' w'' w''' v₁ v₂ u₁ u₂

namespace TauCeti.LinearScalarExtension

section MapScalars

variable {k : Type w} [CommSemiring k] {E : Type w'} [CommRing E] {E' : Type w''} [CommRing E']
  {E'' : Type w'''} [CommRing E''] {φ : k →+* E} {φ' : k →+* E'} {φ'' : k →+* E''}
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]

/-- The map `a ⊗ f ↦ g a ⊗ f` on a morphism group of the extension of scalars: `g ⊗ id` for `g`
regarded as a `k`-linear map through `φ` and `φ'`. It is the action on morphisms of
`TauCeti.LinearScalarExtension.mapScalars`. -/
def mapScalarsHom (g : E →+* E') (hg : g.comp φ = φ') (X Y : C) :
    ((mk X : LinearScalarExtension φ C) ⟶ mk Y) →+ ((mk X : LinearScalarExtension φ' C) ⟶ mk Y) :=
  letI := φ.toAlgebra
  letI := φ'.toAlgebra
  let gₗ : E →ₗ[k] E' :=
    { toFun := g
      map_add' := map_add g
      map_smul' := fun r a ↦ by
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, RingHom.algebraMap_toAlgebra,
          RingHom.algebraMap_toAlgebra, ← RingHom.comp_apply, hg, RingHom.id_apply] }
  { toFun t := (homEquiv (φ := φ') (mk X) (mk Y)).symm
      (gₗ.rTensor (X ⟶ Y) (homEquiv (φ := φ) (mk X) (mk Y) t))
    map_zero' := by rw [map_zero, map_zero, map_zero]
    map_add' t t' := by rw [map_add, map_add, map_add] }

@[simp]
theorem mapScalarsHom_tmul (g : E →+* E') (hg : g.comp φ = φ') {X Y : C} (a : E)
    (f : X ⟶ Y) : mapScalarsHom g hg X Y (tmul a f) = tmul (g a) f := by
  let := φ.toAlgebra
  let := φ'.toAlgebra
  rw [mapScalarsHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, homEquiv_tmul (φ := φ) a f,
    LinearMap.rTensor_tmul, LinearMap.coe_mk, AddHom.coe_mk,
    homEquiv_symm_tmul (φ := φ') (g a) f]

private theorem mapScalarsHom_comp (g : E →+* E') (hg : g.comp φ = φ') {X Y Z : C}
    (t : (mk X : LinearScalarExtension φ C) ⟶ mk Y)
    (t' : (mk Y : LinearScalarExtension φ C) ⟶ mk Z) :
    mapScalarsHom g hg X Z (t ≫ t') = mapScalarsHom g hg X Y t ≫ mapScalarsHom g hg Y Z t' := by
  induction t using hom_induction_on with
  | add t₁ t₂ h₁ h₂ => simp only [Preadditive.add_comp, map_add, h₁, h₂]
  | tmul a f =>
    induction t' using hom_induction_on with
    | add t₁ t₂ h₁ h₂ => simp only [Preadditive.comp_add, map_add, h₁, h₂]
    | tmul b f' => simp only [tmul_comp_tmul, mapScalarsHom_tmul, map_mul]

variable (C) in
/-- The **change of coefficients** of the extension of scalars along a ring homomorphism
`g : E →+* E'` with `g ∘ φ = φ'`: the identity on objects, and `a ⊗ f ↦ g a ⊗ f` on morphisms. It
is additive and `g`-semilinear (`TauCeti.LinearScalarExtension.mapScalars_map_smul`). -/
@[expose] def mapScalars (g : E →+* E') (hg : g.comp φ = φ') :
    LinearScalarExtension φ C ⥤ LinearScalarExtension φ' C where
  obj X := mk X.obj
  map {X Y} t := mapScalarsHom g hg X.obj Y.obj t
  map_id X := by rw [← tmul_one_id, mapScalarsHom_tmul, map_one, tmul_one_id]
  -- an object `X` is `mk X.obj` by definition, see `mk_obj`
  map_comp {X Y Z} t t' := by
    exact mapScalarsHom_comp g hg (X := X.obj) (Y := Y.obj) (Z := Z.obj) t t'

@[simp]
theorem mapScalars_obj (g : E →+* E') (hg : g.comp φ = φ') (X : LinearScalarExtension φ C) :
    (mapScalars C g hg).obj X = mk X.obj :=
  (rfl)

@[simp]
theorem mapScalars_map_tmul (g : E →+* E') (hg : g.comp φ = φ') {X Y : C} (a : E) (f : X ⟶ Y) :
    (mapScalars C g hg).map (tmul (φ := φ) a f) = tmul (g a) f :=
  mapScalarsHom_tmul g hg a f

instance (g : E →+* E') (hg : g.comp φ = φ') : (mapScalars C g hg).Additive where
  -- on the morphisms from `X` to `Y`, `mapScalars C g hg` is an additive homomorphism by definition
  map_add {_ _} t t' := by exact AddMonoidHom.map_add _ t t'

/-- The change of coefficients along `g` is `g`-semilinear. -/
theorem mapScalars_map_smul (g : E →+* E') (hg : g.comp φ = φ') {X Y : LinearScalarExtension φ C}
    (a : E) (t : X ⟶ Y) : (mapScalars C g hg).map (a • t) = g a • (mapScalars C g hg).map t := by
  induction t using hom_induction_on with
  | tmul b f =>
    rw [smul_tmul', mapScalars_map_tmul, mapScalars_map_tmul, map_mul]
    exact (smul_tmul' _ _ _).symm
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

variable (C) in
/-- The change of coefficients along the identity is the identity functor. -/
def mapScalarsId : mapScalars C (RingHom.id E) (RingHom.id_comp φ) ≅ 𝟭 _ :=
  natIsoOfComponents (fun _ ↦ Iso.refl _) fun a f ↦ by
    -- the components are identities, and both sides are the same pure tensor between objects
    -- which agree by definition
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    exact mapScalars_map_tmul _ _ a f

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
  natIsoOfComponents (fun _ ↦ Iso.refl _) fun a f ↦ by
    -- the components are identities, and both sides are the same pure tensor between objects
    -- which agree by definition
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    exact (mapScalars_map_tmul _ _ a f).trans ((congrArg (mapScalars C g' hg').map
      (mapScalars_map_tmul g hg a f)).trans (mapScalars_map_tmul g' hg' (g a) f)).symm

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
    LinearScalarExtension φ C ≌ LinearScalarExtension φ' C where
  functor := mapScalars C (e : E →+* E') he
  inverse := mapScalars C (e.symm : E' →+* E)
    (by rw [← he, ← RingHom.comp_assoc, RingEquiv.symm_comp, RingHom.id_comp])
  unitIso := natIsoOfComponents (fun _ ↦ Iso.refl _) fun a f ↦ by
    -- the components are identities, and both sides are the same pure tensor between objects
    -- which agree by definition
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    exact (((congrArg (mapScalars C (e.symm : E' →+* E) _).map
      (mapScalars_map_tmul _ he a f)).trans (mapScalars_map_tmul _ _ (e a) f)).trans
        (congrArg (tmul (φ := φ) · f) (e.symm_apply_apply a))).symm
  counitIso := natIsoOfComponents (fun _ ↦ Iso.refl _) fun a f ↦ by
    -- the components are identities, and both sides are the same pure tensor between objects
    -- which agree by definition
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    exact ((congrArg (mapScalars C (e : E →+* E') he).map
      (mapScalars_map_tmul _ _ a f)).trans (mapScalars_map_tmul _ he (e.symm a) f)).trans
        (congrArg (tmul (φ := φ') · f) (e.apply_symm_apply a))
  -- the components of the unit and the counit are identities
  functor_unitIso_comp X := (Category.comp_id _).trans ((mapScalars C (e : E →+* E') he).map_id X)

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

@[simp]
theorem mapScalarsEquiv_unitIso_hom_app (e : E ≃+* E') (he : (e : E →+* E').comp φ = φ')
    (X : LinearScalarExtension φ C) : (mapScalarsEquiv C e he).unitIso.hom.app X = 𝟙 _ :=
  (rfl)

@[simp]
theorem mapScalarsEquiv_counitIso_hom_app (e : E ≃+* E') (he : (e : E →+* E').comp φ = φ')
    (X : LinearScalarExtension φ' C) : (mapScalarsEquiv C e he).counitIso.hom.app X = 𝟙 _ :=
  (rfl)

end MapScalars

section Form

variable {R : Type w} [CommSemiring R] {k : Type w'} [CommRing k] [Algebra R k]
  {C₀ : Type u₁} [Category.{v₁} C₀] [Preadditive C₀] [Linear R C₀] (ψ : k →ₐ[R] k)

/-- The composite of the functors `C₀ ⥤ k ⊗[R] C₀ ⥤ (k ⊗[R] C₀)^(ψ)` is semilinear along
`algebraMap R k`, because `ψ` fixes the image of `R`. -/
theorem incl_comp_incl_map_smul {X Y : C₀} (r : R) (f : X ⟶ Y) :
    (incl (algebraMap R k) C₀ ⋙ incl (ψ : k →+* k) _).map (r • f) =
      algebraMap R k r • (incl (algebraMap R k) C₀ ⋙ incl (ψ : k →+* k) _).map f := by
  rw [Functor.comp_map, Functor.comp_map, incl_map_smul, incl_map_smul, AlgHom.coe_toRingHom,
    ψ.commutes]

/-- On a pure tensor `a ⊗ f`, the `k`-linear extension of `C₀ ⥤ (k ⊗[R] C₀)^(ψ)` after the
semilinear endofunctor `Fr_{C₀}` agrees with the tautological functor: both give
`ψ a • (1 ⊗ (1 ⊗ f))`. -/
theorem lift_map_mapScalars_map_tmul {X Y : C₀} (a : k) (f : X ⟶ Y) :
    (lift (incl (algebraMap R k) C₀ ⋙ incl (ψ : k →+* k) _) (incl_comp_incl_map_smul ψ)).map
        ((mapScalars C₀ (ψ : k →+* k) ψ.comp_algebraMap).map (tmul a f)) =
      (incl (ψ : k →+* k) _).map (tmul a f) := by
  have h : (incl (ψ : k →+* k) (LinearScalarExtension (algebraMap R k) C₀)).map (tmul a f) =
      (ψ : k →+* k) a • (incl (ψ : k →+* k) _).map (tmul 1 f) := by
    rw [← incl_map_smul, smul_tmul', mul_one]
  rw [h]
  -- `(incl _ C₀ ⋙ incl ψ _).map f` is `(incl ψ _).map (tmul 1 f)` by definition
  exact (congrArg _ (mapScalars_map_tmul _ _ a f)).trans (lift_map_tmul _ _ _ f)

variable (C₀) in
/-- **The twist of a form is the form.** For an `R`-algebra endomorphism `ψ` of `k`, the twist
`LinearScalarExtension ψ C` of `C = k ⊗[R] C₀` along `ψ` is equivalent to `C` as a `k`-linear
category. The functor sends `b ⊗ t` to `b • Fr_{C₀} t` for the `ψ`-semilinear endofunctor
`Fr_{C₀} = mapScalars C₀ ψ _` of `C`, and the inverse sends `a ⊗ f` to `a • (1 ⊗ (1 ⊗ f))`. Under
this equivalence the tautological functor `C ⥤ C^(ψ)` becomes `Fr_{C₀}`
(`TauCeti.LinearScalarExtension.inclCompFormEquivalenceFunctorIso`). -/
@[expose] def formEquivalence :
    LinearScalarExtension (ψ : k →+* k) (LinearScalarExtension (algebraMap R k) C₀) ≌
      LinearScalarExtension (algebraMap R k) C₀ :=
  CategoryTheory.Equivalence.mk
    (lift (mapScalars C₀ (ψ : k →+* k) ψ.comp_algebraMap) (mapScalars_map_smul _ _))
    (lift (incl (algebraMap R k) C₀ ⋙ incl (ψ : k →+* k) _) (incl_comp_incl_map_smul ψ))
    -- on the twist, both functors restrict to the tautological functor
    (ext <| Functor.rightUnitor _ ≪≫
      (natIsoOfComponents
        (F := mapScalars C₀ (ψ : k →+* k) ψ.comp_algebraMap ⋙
          lift (incl (algebraMap R k) C₀ ⋙ incl (ψ : k →+* k) _) (incl_comp_incl_map_smul ψ))
        (G := incl (ψ : k →+* k) _) (fun _ ↦ Iso.refl _) fun a f ↦
          (Category.comp_id _).trans ((lift_map_mapScalars_map_tmul ψ a f).trans
            (Category.id_comp _).symm)).symm ≪≫
      Functor.isoWhiskerRight (inclCompLiftIso (mapScalars C₀ (ψ : k →+* k) ψ.comp_algebraMap)
        (mapScalars_map_smul _ _)).symm
        (lift (incl (algebraMap R k) C₀ ⋙ incl (ψ : k →+* k) _) (incl_comp_incl_map_smul ψ)) ≪≫
      Functor.associator _ _ _)
    -- on `C`, both functors restrict to the functor from `C₀`
    (ext <| (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (inclCompLiftIso _ _) _ ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (inclCompLiftIso _ _) ≪≫ inclCompMapScalarsIso _ _ ≪≫
      (Functor.rightUnitor _).symm)

@[simp]
theorem formEquivalence_functor_obj
    (X : LinearScalarExtension (ψ : k →+* k) (LinearScalarExtension (algebraMap R k) C₀)) :
    (formEquivalence C₀ ψ).functor.obj X = mk X.obj.obj :=
  (rfl)

@[simp]
theorem formEquivalence_inverse_obj (X : LinearScalarExtension (algebraMap R k) C₀) :
    (formEquivalence C₀ ψ).inverse.obj X = mk (mk X.obj) :=
  (rfl)

/-- The functor of `formEquivalence` sends `b ⊗ t` to `b • Fr_{C₀} t`. -/
@[simp]
theorem formEquivalence_functor_map_tmul {X Y : LinearScalarExtension (algebraMap R k) C₀} (b : k)
    (t : X ⟶ Y) :
    (formEquivalence C₀ ψ).functor.map (tmul b t) =
      b • (mapScalars C₀ (ψ : k →+* k) ψ.comp_algebraMap).map t :=
  lift_map_tmul (mapScalars C₀ (ψ : k →+* k) ψ.comp_algebraMap)
    (mapScalars_map_smul _ _) b t

/-- The inverse of `formEquivalence` sends `a ⊗ f` to `a • (1 ⊗ (1 ⊗ f))`. -/
@[simp]
theorem formEquivalence_inverse_map_tmul {X Y : C₀} (a : k) (f : X ⟶ Y) :
    (formEquivalence C₀ ψ).inverse.map (tmul a f) = a • tmul 1 (tmul 1 f) :=
  lift_map_tmul (incl (algebraMap R k) C₀ ⋙ incl (ψ : k →+* k) _) (incl_comp_incl_map_smul ψ) a f

instance : (formEquivalence C₀ ψ).functor.Additive :=
  inferInstanceAs
    (lift (mapScalars C₀ (ψ : k →+* k) ψ.comp_algebraMap) (mapScalars_map_smul _ _)).Additive

instance : (formEquivalence C₀ ψ).functor.Linear k :=
  inferInstanceAs
    ((lift (mapScalars C₀ (ψ : k →+* k) ψ.comp_algebraMap) (mapScalars_map_smul _ _)).Linear k)

instance : (formEquivalence C₀ ψ).inverse.Additive :=
  inferInstanceAs
    (lift (incl (algebraMap R k) C₀ ⋙ incl (ψ : k →+* k) _) (incl_comp_incl_map_smul ψ)).Additive

instance : (formEquivalence C₀ ψ).inverse.Linear k :=
  inferInstanceAs
    ((lift (incl (algebraMap R k) C₀ ⋙ incl (ψ : k →+* k) _) (incl_comp_incl_map_smul ψ)).Linear k)

/-- Under `formEquivalence`, the tautological functor `C ⥤ C^(ψ)` becomes the semilinear
endofunctor `Fr_{C₀}` of `C = k ⊗[R] C₀`. -/
def inclCompFormEquivalenceFunctorIso :
    incl (ψ : k →+* k) _ ⋙ (formEquivalence C₀ ψ).functor ≅
      mapScalars C₀ (ψ : k →+* k) ψ.comp_algebraMap :=
  inclCompLiftIso (mapScalars C₀ (ψ : k →+* k) ψ.comp_algebraMap)
    (mapScalars_map_smul _ _)

@[simp]
theorem inclCompFormEquivalenceFunctorIso_hom_app (X : LinearScalarExtension (algebraMap R k) C₀) :
    (inclCompFormEquivalenceFunctorIso ψ).hom.app X = 𝟙 _ :=
  inclCompLiftIso_hom_app (mapScalars C₀ (ψ : k →+* k) ψ.comp_algebraMap)
    (mapScalars_map_smul _ _) X

@[simp]
theorem inclCompFormEquivalenceFunctorIso_inv_app (X : LinearScalarExtension (algebraMap R k) C₀) :
    (inclCompFormEquivalenceFunctorIso ψ).inv.app X = 𝟙 _ :=
  inclCompLiftIso_inv_app (mapScalars C₀ (ψ : k →+* k) ψ.comp_algebraMap)
    (mapScalars_map_smul _ _) X

/-- Equivalently, the inverse of `formEquivalence` after `Fr_{C₀}` is the tautological functor
`C ⥤ C^(ψ)`. -/
def mapScalarsCompFormEquivalenceInverseIso :
    mapScalars C₀ (ψ : k →+* k) ψ.comp_algebraMap ⋙ (formEquivalence C₀ ψ).inverse ≅
      incl (ψ : k →+* k) _ :=
  natIsoOfComponents (fun _ ↦ Iso.refl _) fun a f ↦
    (Category.comp_id _).trans ((lift_map_mapScalars_map_tmul ψ a f).trans
      (Category.id_comp _).symm)

@[simp]
theorem mapScalarsCompFormEquivalenceInverseIso_hom_app
    (X : LinearScalarExtension (algebraMap R k) C₀) :
    (mapScalarsCompFormEquivalenceInverseIso ψ).hom.app X = 𝟙 _ :=
  (rfl)

@[simp]
theorem mapScalarsCompFormEquivalenceInverseIso_inv_app
    (X : LinearScalarExtension (algebraMap R k) C₀) :
    (mapScalarsCompFormEquivalenceInverseIso ψ).inv.app X = 𝟙 _ :=
  (rfl)

section Linearize

variable {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] {ψ}
  (F : LinearScalarExtension (algebraMap R k) C₀ ⥤ D) [F.Additive]
  (hF : ∀ {X Y : LinearScalarExtension (algebraMap R k) C₀} (a : k) (t : X ⟶ Y),
    F.map (a • t) = ψ a • F.map t)

/-- The **linearization** along the form `C₀` of a `ψ`-semilinear additive functor `F` out of
`C = k ⊗[R] C₀`: the `k`-linear functor sending `a ⊗ f` to `a • F (1 ⊗ f)`. It is the unique
`k`-linear functor `L` with `Fr_{C₀} ⋙ L ≅ F` (`TauCeti.LinearScalarExtension.linearizeUnique`),
and for an automorphism `ψ` it is `Fr_{C₀}⁻¹ ⋙ F`
(`TauCeti.LinearScalarExtension.linearizeIsoOfAlgEquiv`). -/
@[expose] def linearize : LinearScalarExtension (algebraMap R k) C₀ ⥤ D :=
  lift (incl (algebraMap R k) C₀ ⋙ F) fun r f ↦ by
    rw [Functor.comp_map, Functor.comp_map, incl_map_smul, hF, ψ.commutes]

@[simp]
theorem linearize_obj (X : LinearScalarExtension (algebraMap R k) C₀) :
    (linearize F hF).obj X = F.obj X :=
  (rfl)

@[simp]
theorem linearize_map_tmul {X Y : C₀} (a : k) (f : X ⟶ Y) :
    (linearize F hF).map (tmul a f) = a • F.map (tmul 1 f) :=
  lift_map_tmul _ _ a f

instance : (linearize F hF).Additive :=
  inferInstanceAs (lift (incl (algebraMap R k) C₀ ⋙ F) _).Additive

instance : (linearize F hF).Linear k :=
  inferInstanceAs ((lift (incl (algebraMap R k) C₀ ⋙ F) _).Linear k)

/-- The linearization recovers `F` after the semilinear endofunctor `Fr_{C₀}`. -/
def mapScalarsCompLinearizeIso :
    mapScalars C₀ (ψ : k →+* k) ψ.comp_algebraMap ⋙ linearize F hF ≅ F :=
  natIsoOfComponents (fun _ ↦ Iso.refl _) fun a f ↦ by
    -- the components are identities: both functors send `a ⊗ f` to `ψ a • F (1 ⊗ f)`
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    have h : F.map (tmul a f) = ψ a • F.map (tmul 1 f) := by rw [← hF, smul_tmul', mul_one]
    rw [h]
    exact (congrArg _ (mapScalars_map_tmul _ _ a f)).trans (linearize_map_tmul F hF _ f)

@[simp]
theorem mapScalarsCompLinearizeIso_hom_app (X : LinearScalarExtension (algebraMap R k) C₀) :
    (mapScalarsCompLinearizeIso F hF).hom.app X = 𝟙 _ :=
  (rfl)

@[simp]
theorem mapScalarsCompLinearizeIso_inv_app (X : LinearScalarExtension (algebraMap R k) C₀) :
    (mapScalarsCompLinearizeIso F hF).inv.app X = 𝟙 _ :=
  (rfl)

/-- **Uniqueness of the linearization**: a `k`-linear functor `L` with `Fr_{C₀} ⋙ L ≅ F` is
isomorphic to the linearization of `F`. -/
def linearizeUnique (L : LinearScalarExtension (algebraMap R k) C₀ ⥤ D) [L.Additive] [L.Linear k]
    (α : mapScalars C₀ (ψ : k →+* k) ψ.comp_algebraMap ⋙ L ≅ F) : L ≅ linearize F hF :=
  liftUnique _ _ <| Functor.isoWhiskerRight (inclCompMapScalarsIso _ _).symm L ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ α

/-- The isomorphism `linearizeUnique F hF L α` is `α` on the objects of `C₀`. -/
@[simp]
theorem linearizeUnique_hom_app (L : LinearScalarExtension (algebraMap R k) C₀ ⥤ D) [L.Additive]
    [L.Linear k] (α : mapScalars C₀ (ψ : k →+* k) ψ.comp_algebraMap ⋙ L ≅ F)
    (X : LinearScalarExtension (algebraMap R k) C₀) :
    (linearizeUnique F hF L α).hom.app X = α.hom.app X := by
  rw [linearizeUnique, liftUnique_hom_app]
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app, Iso.symm_hom, inclCompMapScalarsIso_inv_app,
    Functor.associator_hom_app,
    Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, Category.id_comp]
  exact (congrArg (· ≫ α.hom.app X) (L.map_id _)).trans (Category.id_comp _)

end Linearize

section LinearizeAlgEquiv

variable {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] (e : k ≃ₐ[R] k)
  (F : LinearScalarExtension (algebraMap R k) C₀ ⥤ D) [F.Additive]
  (hF : ∀ {X Y : LinearScalarExtension (algebraMap R k) C₀} (a : k) (t : X ⟶ Y),
    F.map (a • t) = (e : k →ₐ[R] k) a • F.map t)

/-- For an automorphism `e` of `k`, the linearization of an `e`-semilinear functor `F` is
`Fr_{C₀}⁻¹ ⋙ F`: the inverse of `e` is applied on the source. -/
def linearizeIsoOfAlgEquiv :
    linearize F hF ≅
      mapScalars C₀ ((e.symm : k →ₐ[R] k) : k →+* k) (e.symm : k →ₐ[R] k).comp_algebraMap ⋙ F :=
  natIsoOfComponents (fun _ ↦ Iso.refl _) fun a f ↦ by
    -- the components are identities: both functors send `a ⊗ f` to `a • F (1 ⊗ f)`
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    have h := hF (e.symm a) (tmul (φ := algebraMap R k) 1 f)
    rw [smul_tmul', mul_one, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply] at h
    rw [linearize_map_tmul, ← h]
    exact (congrArg F.map (mapScalars_map_tmul ((e.symm : k →ₐ[R] k) : k →+* k) _ a f)).symm

@[simp]
theorem linearizeIsoOfAlgEquiv_hom_app (X : LinearScalarExtension (algebraMap R k) C₀) :
    (linearizeIsoOfAlgEquiv e F hF).hom.app X = 𝟙 _ :=
  (rfl)

@[simp]
theorem linearizeIsoOfAlgEquiv_inv_app (X : LinearScalarExtension (algebraMap R k) C₀) :
    (linearizeIsoOfAlgEquiv e F hF).inv.app X = 𝟙 _ :=
  (rfl)

end LinearizeAlgEquiv

end Form

end TauCeti.LinearScalarExtension
