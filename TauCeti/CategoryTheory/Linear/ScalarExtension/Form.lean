/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Linear.ScalarExtension.MapScalars

/-!
# Base change cancellation and linearization along a form

Let `C₀` be an `R`-linear category, `ρ : R →+* k` a ring homomorphism and `C = k ⊗[R] C₀` the
extension of scalars `LinearScalarExtension ρ C₀`. Let `φ : k →+* E` be a ring homomorphism and
`φ' = φ ∘ ρ`. The change of coefficients
`TauCeti.LinearScalarExtension.mapScalars C₀ φ hφ : C ⥤ E ⊗[R] C₀` is `φ`-semilinear.

The main case is `ρ = algebraMap R k` for an `R`-algebra `k`, `E = k` and `φ = ψ` an `R`-algebra
endomorphism of `k`, for instance the Frobenius `FiniteField.frobeniusAlgEquiv (ZMod p) k p` of a
perfect field `k` of characteristic `p`. Then `φ' = algebraMap R k` (`AlgHom.comp_algebraMap`),
and `Fr_{C₀} = mapScalars C₀ ψ _` is the `ψ`-semilinear endofunctor of `C` which fixes the
morphisms of `C₀` and applies `ψ` to scalars. When `ψ` is an automorphism it is a
self-equivalence with the specified inverse `mapScalars C₀ ψ⁻¹ _`. For `R = k` and `ρ = ψ` an
endomorphism of `k`, `C` is itself the twist `C₀^(ψ)`, and base change cancellation below is the
equivalence of iterated twists `(C₀^(ψ))^(ψ') ≌ C₀^(ψ' ∘ ψ)`.

* **Base change cancellation.** The extension of scalars `LinearScalarExtension φ C` of `C`
  along `φ` is identified with `E ⊗[R] C₀` by the `E`-linear equivalence
  `TauCeti.LinearScalarExtension.cancelBaseChange`, under which the tautological functor
  `C ⥤ LinearScalarExtension φ C` becomes `mapScalars C₀ φ hφ`
  (`TauCeti.LinearScalarExtension.inclCompCancelBaseChangeFunctorIso`). For `φ = ψ` this
  identifies the twist `C^(ψ) = LinearScalarExtension ψ C` with `C`, under which the tautological
  functor `C ⥤ C^(ψ)` becomes `Fr_{C₀}`: the twist of a form is the form. Without a form only the
  twist is canonical.
* **Linearization.** A `φ`-semilinear additive functor `F` out of `C` to an `E`-linear category
  is linearized to the `E`-linear functor `TauCeti.LinearScalarExtension.linearize hφ F hF` out
  of `E ⊗[R] C₀`, which has the same objects as `F` and sends `a ⊗ f` to `a • F (1 ⊗ f)`. It is
  the unique `E`-linear functor `L` with `mapScalars C₀ φ hφ ⋙ L ≅ F`
  (`TauCeti.LinearScalarExtension.mapScalarsCompLinearizeIso` and
  `TauCeti.LinearScalarExtension.linearizeUnique`). For a ring isomorphism `φ` it is
  `mapScalars C₀ φ⁻¹ _ ⋙ F` (`TauCeti.LinearScalarExtension.linearizeIsoOfRingEquiv`); for an
  automorphism `ψ` this is `Fr_{C₀}⁻¹ ⋙ F`, so the inverse of `ψ` is applied on the source.

The inverse of `cancelBaseChange` is the linearization of the tautological functor
`C ⥤ LinearScalarExtension φ C`. This is the categorical counterpart of the linearization of
semilinear ring homomorphisms along a form of an algebra, `TauCeti.AlgebraTwist.linearize`.

## Main definitions

* `TauCeti.LinearScalarExtension.linearize`: the linearization along the form `C₀` of a
  `φ`-semilinear functor out of `k ⊗[R] C₀`.
* `TauCeti.LinearScalarExtension.cancelBaseChange`: the `E`-linear equivalence
  `LinearScalarExtension φ (k ⊗[R] C₀) ≌ E ⊗[R] C₀`; for an `R`-algebra endomorphism `ψ` of `k`,
  the equivalence `(k ⊗[R] C₀)^(ψ) ≌ k ⊗[R] C₀`.

## References

* T. Feng, *Smith theory and cyclic base change functoriality*, Forum Math. Pi **12** (2024),
  e1, Construction 4.17 and display (4.6).
-/

public section

noncomputable section

open CategoryTheory TensorProduct

universe w w' w'' v₁ v₂ u₁ u₂

namespace TauCeti.LinearScalarExtension

variable {R : Type w} [CommSemiring R] {k : Type w'} [CommRing k] {ρ : R →+* k}
  {E : Type w''} [CommRing E] {C₀ : Type u₁} [Category.{v₁} C₀] [Preadditive C₀] [Linear R C₀]

section Linearize

variable {φ : k →+* E} {φ' : R →+* E} (hφ : φ.comp ρ = φ')
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear E D]
  (F : LinearScalarExtension ρ C₀ ⥤ D) [F.Additive]
  (hF : ∀ {X Y : LinearScalarExtension ρ C₀} (a : k) (t : X ⟶ Y),
    F.map (a • t) = φ a • F.map t)

/-- The **linearization** along the form `C₀` of a `φ`-semilinear additive functor `F` out of
`C = k ⊗[R] C₀`: the `E`-linear functor out of `E ⊗[R] C₀` sending `a ⊗ f` to `a • F (1 ⊗ f)`.
It is the unique `E`-linear functor `L` with `mapScalars C₀ φ hφ ⋙ L ≅ F`
(`TauCeti.LinearScalarExtension.linearizeUnique`), and for a ring isomorphism `φ` it is
`mapScalars C₀ φ⁻¹ _ ⋙ F` (`TauCeti.LinearScalarExtension.linearizeIsoOfRingEquiv`). -/
@[expose] def linearize : LinearScalarExtension φ' C₀ ⥤ D :=
  lift (incl ρ C₀ ⋙ F) fun r f ↦ by
    rw [Functor.comp_map, Functor.comp_map, incl_map_smul, hF, ← hφ, RingHom.comp_apply]

@[simp]
theorem linearize_obj (X : LinearScalarExtension φ' C₀) :
    (linearize hφ F hF).obj X = F.obj (mk X.obj) :=
  (rfl)

@[simp]
theorem linearize_map_tmul {X Y : C₀} (a : E) (f : X ⟶ Y) :
    (linearize hφ F hF).map (tmul (φ := φ') a f) = a • F.map (tmul (φ := ρ) 1 f) :=
  lift_map_tmul _ _ a f

instance : (linearize hφ F hF).Additive :=
  inferInstanceAs (lift (incl ρ C₀ ⋙ F) _).Additive

instance : (linearize hφ F hF).Linear E :=
  inferInstanceAs ((lift (incl ρ C₀ ⋙ F) _).Linear E)

/-- The linearization recovers `F` after the semilinear change of coefficients
`mapScalars C₀ φ hφ`. -/
def mapScalarsCompLinearizeIso : mapScalars C₀ φ hφ ⋙ linearize hφ F hF ≅ F :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun t ↦
    naturality_of_tmul (F := mapScalars C₀ φ hφ ⋙ linearize hφ F hF) (G := F) (fun _ ↦ 𝟙 _)
      (fun a f ↦ by
        -- the components are identities: both functors send `a ⊗ f` to `φ a • F (1 ⊗ f)`
        refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
        have h : F.map (tmul a f) = φ a • F.map (tmul 1 f) := by rw [← hF, smul_tmul', mul_one]
        rw [h]
        exact (congrArg _ (mapScalars_map_tmul _ _ a f)).trans (linearize_map_tmul hφ F hF _ f))
      t

@[simp]
theorem mapScalarsCompLinearizeIso_hom_app (X : LinearScalarExtension ρ C₀) :
    (mapScalarsCompLinearizeIso hφ F hF).hom.app X = 𝟙 _ :=
  (rfl)

@[simp]
theorem mapScalarsCompLinearizeIso_inv_app (X : LinearScalarExtension ρ C₀) :
    (mapScalarsCompLinearizeIso hφ F hF).inv.app X = 𝟙 _ :=
  (rfl)

/-- **Uniqueness of the linearization**: an `E`-linear functor `L` with
`mapScalars C₀ φ hφ ⋙ L ≅ F` is isomorphic to the linearization of `F`. -/
def linearizeUnique (L : LinearScalarExtension φ' C₀ ⥤ D) [L.Additive] [L.Linear E]
    (α : mapScalars C₀ φ hφ ⋙ L ≅ F) : L ≅ linearize hφ F hF :=
  liftUnique _ _ <| Functor.isoWhiskerRight (inclCompMapScalarsIso _ _).symm L ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ α

/-- The isomorphism `linearizeUnique hφ F hF L α` is `α` on the objects of `C₀`. -/
@[simp]
theorem linearizeUnique_hom_app (L : LinearScalarExtension φ' C₀ ⥤ D) [L.Additive] [L.Linear E]
    (α : mapScalars C₀ φ hφ ⋙ L ≅ F) (X : LinearScalarExtension φ' C₀) :
    (linearizeUnique hφ F hF L α).hom.app X = α.hom.app (mk X.obj) := by
  rw [linearizeUnique, liftUnique_hom_app]
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app, Iso.symm_hom, inclCompMapScalarsIso_inv_app,
    Functor.associator_hom_app, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app,
    Category.id_comp]
  -- the goal is `L.map (𝟙 ((incl φ' C₀).obj X.obj)) ≫ α.hom.app ((incl ρ C₀).obj X.obj) = _`,
  -- whose composite only typechecks because `incl_obj` and `mapScalars_obj` hold by definition:
  -- `simp` cannot rewrite these objects inside the composite, so `L.map_id` is applied by hand
  exact (congrArg (· ≫ α.hom.app (mk X.obj)) (L.map_id _)).trans (Category.id_comp _)

/-- The inverse of `linearizeUnique hφ F hF L α` is the inverse of `α` on the objects of `C₀`. -/
@[simp]
theorem linearizeUnique_inv_app (L : LinearScalarExtension φ' C₀ ⥤ D) [L.Additive] [L.Linear E]
    (α : mapScalars C₀ φ hφ ⋙ L ≅ F) (X : LinearScalarExtension φ' C₀) :
    (linearizeUnique hφ F hF L α).inv.app X = α.inv.app (mk X.obj) := by
  rw [linearizeUnique, liftUnique_inv_app]
  simp only [Iso.trans_inv, NatTrans.comp_app, Functor.isoWhiskerRight_inv,
    Functor.whiskerRight_app, Iso.symm_inv, inclCompMapScalarsIso_hom_app,
    Functor.associator_inv_app, Functor.isoWhiskerLeft_inv, Functor.whiskerLeft_app,
    Category.comp_id]
  -- as in `linearizeUnique_hom_app`, the objects of the composite agree only by definition, so
  -- `L.map_id` is applied by hand
  exact (congrArg (α.inv.app (mk X.obj) ≫ ·) (L.map_id _)).trans (Category.comp_id _)

end Linearize

section CancelBaseChange

variable {φ : k →+* E} {φ' : R →+* E} (hφ : φ.comp ρ = φ')

/-- The composite of the functor and the inverse of
`TauCeti.LinearScalarExtension.cancelBaseChange` fixes a pure tensor `b ⊗ t`. -/
private theorem linearize_map_lift_map_tmul {X Y : LinearScalarExtension ρ C₀}
    (b : E) (t : X ⟶ Y) :
    (linearize hφ (incl φ _) incl_map_smul).map
      ((lift (mapScalars C₀ φ hφ) (mapScalars_map_smul _ _)).map (tmul b t)) = tmul b t := by
  -- `linearize (incl φ _) _` after `mapScalars C₀ φ hφ` is `incl φ _`, with identity components
  have h : (linearize hφ (incl φ _) incl_map_smul).map ((mapScalars C₀ φ hφ).map t) =
      (incl φ _).map t :=
    (Category.comp_id _).symm.trans
      (((mapScalarsCompLinearizeIso hφ (incl φ _) incl_map_smul).hom.naturality t).trans
        (Category.id_comp _))
  -- the rewrites are along objects which agree only by definition, so the steps are composed
  exact (congrArg _ (lift_map_tmul _ _ b t)).trans
    (((linearize hφ (incl φ _) incl_map_smul).map_smul b _).trans
      ((congrArg (b • ·) h).trans ((smul_tmul' b 1 t).trans (congrArg (tmul · t) (mul_one b)))))

/-- The composite of the inverse and the functor of
`TauCeti.LinearScalarExtension.cancelBaseChange` fixes a pure tensor `a ⊗ f`. -/
private theorem lift_map_linearize_map_tmul {X Y : C₀} (a : E) (f : X ⟶ Y) :
    (lift (mapScalars C₀ φ hφ) (mapScalars_map_smul _ _)).map
      ((linearize hφ (incl φ _) incl_map_smul).map (tmul (φ := φ') a f)) = tmul a f := by
  have h : (lift (mapScalars C₀ φ hφ) (mapScalars_map_smul _ _)).map
      (tmul (φ := φ) 1 (tmul 1 f)) = tmul 1 f := by
    rw [lift_map_tmul, one_smul, mapScalars_map_tmul, map_one]
  -- the rewrites are along objects which agree only by definition, so the steps are composed
  exact (congrArg _ (linearize_map_tmul hφ (incl φ _) incl_map_smul a f)).trans
    (((lift (mapScalars C₀ φ hφ) (mapScalars_map_smul _ _)).map_smul a _).trans
      ((congrArg (a • ·) h).trans ((smul_tmul' a 1 f).trans (congrArg (tmul · f) (mul_one a)))))

variable (C₀) in
/-- **Base change cancellation**, and for `φ = ψ` an `R`-algebra endomorphism of `k`, **the twist
of a form is the form**. The extension of scalars `LinearScalarExtension φ C` of
`C = k ⊗[R] C₀` along `φ : k →+* E` is equivalent to `E ⊗[R] C₀` as an `E`-linear category. The
functor sends `b ⊗ t` to `b • mapScalars C₀ φ hφ t`, and the inverse is the linearization of the
tautological functor `C ⥤ LinearScalarExtension φ C`, sending `a ⊗ f` to `a • (1 ⊗ (1 ⊗ f))`.
Under this equivalence the tautological functor becomes `mapScalars C₀ φ hφ`
(`TauCeti.LinearScalarExtension.inclCompCancelBaseChangeFunctorIso`). -/
@[expose] def cancelBaseChange :
    LinearScalarExtension φ (LinearScalarExtension ρ C₀) ≌
      LinearScalarExtension φ' C₀ where
  functor := lift (mapScalars C₀ φ hφ) (mapScalars_map_smul _ _)
  inverse := linearize hφ (incl φ _) incl_map_smul
  -- the components of the unit and the counit are identities
  unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) fun t ↦
    naturality_of_tmul (F := 𝟭 _) (G := lift (mapScalars C₀ φ hφ) (mapScalars_map_smul _ _) ⋙
      linearize hφ (incl φ _) incl_map_smul) (fun _ ↦ 𝟙 _) (fun b t ↦ by
        exact (Category.comp_id _).trans
          ((linearize_map_lift_map_tmul hφ b t).symm.trans (Category.id_comp _).symm)) t
  counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) fun t ↦
    naturality_of_tmul (F := linearize hφ (incl φ _) incl_map_smul ⋙
      lift (mapScalars C₀ φ hφ) (mapScalars_map_smul _ _)) (G := 𝟭 _) (fun _ ↦ 𝟙 _)
      (fun a f ↦ by
        exact (Category.comp_id _).trans
          ((lift_map_linearize_map_tmul hφ a f).trans (Category.id_comp _).symm)) t
  functor_unitIso_comp X := (Category.comp_id _).trans
    ((lift (mapScalars C₀ φ hφ) (mapScalars_map_smul _ _)).map_id X)

@[simp]
theorem cancelBaseChange_functor_obj
    (X : LinearScalarExtension φ (LinearScalarExtension ρ C₀)) :
    (cancelBaseChange C₀ hφ).functor.obj X = mk X.obj.obj :=
  (rfl)

@[simp]
theorem cancelBaseChange_inverse_obj (X : LinearScalarExtension φ' C₀) :
    (cancelBaseChange C₀ hφ).inverse.obj X = mk (mk X.obj) :=
  (rfl)

/-- The functor of `cancelBaseChange` sends `b ⊗ t` to `b • mapScalars C₀ φ hφ t`. -/
@[simp]
theorem cancelBaseChange_functor_map_tmul {X Y : LinearScalarExtension ρ C₀}
    (b : E) (t : X ⟶ Y) :
    (cancelBaseChange C₀ hφ).functor.map (tmul b t) = b • (mapScalars C₀ φ hφ).map t :=
  lift_map_tmul (mapScalars C₀ φ hφ) (mapScalars_map_smul _ _) b t

/-- The inverse of `cancelBaseChange` sends `a ⊗ f` to `a • (1 ⊗ (1 ⊗ f))`. -/
@[simp]
theorem cancelBaseChange_inverse_map_tmul {X Y : C₀} (a : E) (f : X ⟶ Y) :
    (cancelBaseChange C₀ hφ).inverse.map (tmul (φ := φ') a f) = a • tmul 1 (tmul 1 f) :=
  linearize_map_tmul hφ (incl φ _) incl_map_smul a f

instance : (cancelBaseChange C₀ hφ).functor.Additive :=
  inferInstanceAs (lift (mapScalars C₀ φ hφ) (mapScalars_map_smul _ _)).Additive

instance : (cancelBaseChange C₀ hφ).functor.Linear E :=
  inferInstanceAs ((lift (mapScalars C₀ φ hφ) (mapScalars_map_smul _ _)).Linear E)

@[simp]
theorem cancelBaseChange_unitIso_hom_app
    (X : LinearScalarExtension φ (LinearScalarExtension ρ C₀)) :
    (cancelBaseChange C₀ hφ).unitIso.hom.app X = 𝟙 _ :=
  (rfl)

@[simp]
theorem cancelBaseChange_unitIso_inv_app
    (X : LinearScalarExtension φ (LinearScalarExtension ρ C₀)) :
    (cancelBaseChange C₀ hφ).unitIso.inv.app X = 𝟙 _ :=
  (rfl)

@[simp]
theorem cancelBaseChange_counitIso_hom_app (X : LinearScalarExtension φ' C₀) :
    (cancelBaseChange C₀ hφ).counitIso.hom.app X = 𝟙 _ :=
  (rfl)

@[simp]
theorem cancelBaseChange_counitIso_inv_app (X : LinearScalarExtension φ' C₀) :
    (cancelBaseChange C₀ hφ).counitIso.inv.app X = 𝟙 _ :=
  (rfl)

/-- Under `cancelBaseChange`, the tautological functor `C ⥤ LinearScalarExtension φ C` becomes
the semilinear change of coefficients `mapScalars C₀ φ hφ`; for `φ = ψ`, it becomes `Fr_{C₀}`. -/
def inclCompCancelBaseChangeFunctorIso :
    incl φ _ ⋙ (cancelBaseChange C₀ hφ).functor ≅ mapScalars C₀ φ hφ :=
  inclCompLiftIso (mapScalars C₀ φ hφ) (mapScalars_map_smul _ _)

@[simp]
theorem inclCompCancelBaseChangeFunctorIso_hom_app
    (X : LinearScalarExtension ρ C₀) :
    (inclCompCancelBaseChangeFunctorIso (C₀ := C₀) hφ).hom.app X = 𝟙 _ :=
  inclCompLiftIso_hom_app (mapScalars C₀ φ hφ) (mapScalars_map_smul _ _) X

@[simp]
theorem inclCompCancelBaseChangeFunctorIso_inv_app
    (X : LinearScalarExtension ρ C₀) :
    (inclCompCancelBaseChangeFunctorIso (C₀ := C₀) hφ).inv.app X = 𝟙 _ :=
  inclCompLiftIso_inv_app (mapScalars C₀ φ hφ) (mapScalars_map_smul _ _) X

end CancelBaseChange

section LinearizeRingEquiv

variable {φ' : R →+* E} {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear E D]
  (e : k ≃+* E) (he : (e : k →+* E).comp ρ = φ')
  (F : LinearScalarExtension ρ C₀ ⥤ D) [F.Additive]
  (hF : ∀ {X Y : LinearScalarExtension ρ C₀} (a : k) (t : X ⟶ Y),
    F.map (a • t) = (e : k →+* E) a • F.map t)

omit [F.Additive] in
include hF in
/-- For a ring isomorphism `e : k ≃+* E` and an `e`-semilinear functor `F`, the functor
`mapScalars C₀ e⁻¹ _ ⋙ F` is `E`-linear. -/
private theorem linear_mapScalars_symm_comp :
    (mapScalars (φ := φ') C₀ (e.symm : E →+* k)
      (by rw [← he, ← RingHom.comp_assoc, RingEquiv.symm_comp, RingHom.id_comp]) ⋙ F).Linear E where
  map_smul t a := by
    rw [Functor.comp_map, Functor.comp_map, mapScalars_map_smul, hF]
    exact congrArg (· • _) (e.apply_symm_apply a)

/-- For a ring isomorphism `e : k ≃+* E`, the linearization of an `e`-semilinear functor `F` is
`mapScalars C₀ e⁻¹ _ ⋙ F`: the inverse of `e` is applied on the source. For an `R`-algebra
automorphism `ψ` of `k`, this is `Fr_{C₀}⁻¹ ⋙ F`. It is the uniqueness of the linearization,
`TauCeti.LinearScalarExtension.linearizeUnique`, applied to the isomorphism
`mapScalars C₀ e _ ⋙ mapScalars C₀ e⁻¹ _ ⋙ F ≅ F` given by `mapScalarsEquiv C₀ e he`. -/
def linearizeIsoOfRingEquiv :
    linearize he F hF ≅
      mapScalars C₀ (e.symm : E →+* k)
        (by rw [← he, ← RingHom.comp_assoc, RingEquiv.symm_comp, RingHom.id_comp]) ⋙ F :=
  have he' : (e.symm : E →+* k).comp φ' = ρ := by
    rw [← he, ← RingHom.comp_assoc, RingEquiv.symm_comp, RingHom.id_comp]
  haveI := linear_mapScalars_symm_comp e he F hF
  (linearizeUnique he F hF (mapScalars C₀ (e.symm : E →+* k) he' ⋙ F)
    ((mapScalarsEquiv C₀ e he).funInvIdAssoc F)).symm

@[simp]
theorem linearizeIsoOfRingEquiv_hom_app (X : LinearScalarExtension φ' C₀) :
    (linearizeIsoOfRingEquiv e he F hF).hom.app X = 𝟙 _ := by
  have := linear_mapScalars_symm_comp e he F hF
  refine (linearizeUnique_inv_app he F hF _ _ X).trans ?_
  simp only [Equivalence.funInvIdAssoc_inv_app, Equivalence.unit, mapScalarsEquiv_unitIso_hom_app]
  -- `F.map_id` is stated at `F.obj (mk X.obj)`, which is the target only by definition
  exact F.map_id _

@[simp]
theorem linearizeIsoOfRingEquiv_inv_app (X : LinearScalarExtension φ' C₀) :
    (linearizeIsoOfRingEquiv e he F hF).inv.app X = 𝟙 _ := by
  have := linear_mapScalars_symm_comp e he F hF
  refine (linearizeUnique_hom_app he F hF _ _ X).trans ?_
  simp only [Equivalence.funInvIdAssoc_hom_app, Equivalence.unitInv,
    mapScalarsEquiv_unitIso_inv_app]
  -- `F.map_id` is stated at `F.obj (mk X.obj)`, which is the target only by definition
  exact F.map_id _

end LinearizeRingEquiv

end TauCeti.LinearScalarExtension
