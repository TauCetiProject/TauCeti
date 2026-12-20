/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic
public import TauCeti.AlgebraicGeometry.Modules.Tilde.Monoidal
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Pushforward
import TauCeti.LinearAlgebra.TensorProduct.Quotient

/-!
# Affine base change of global sections

For a ring map `φ : R ⟶ S`, the canonical map
`S ⊗_R Γ(Spec R, M) ⟶ Γ(Spec S, (Spec φ)^* M)` is natural in the sheaf of modules `M`.
It is an isomorphism when `M` is quasicoherent, with no flatness or finiteness hypothesis.
The comparison sends `1 ⊗ m` to the pullback of the section `m`.

This is the affine section calculation underlying cohomology and base change. The map is
defined for arbitrary coefficient sheaves; quasicoherence is used only for its invertibility.
It also supplies the section-module comparison used to transport invariants of modules,
such as Fitting ideals, under scheme pullback.

For a surjective ring map `φ : R ⟶ S` with kernel `I`, i.e. a closed immersion
`Spec S ⟶ Spec R`, it follows that restricting global sections of a quasicoherent module `M` is
surjective with kernel `I Γ(M)` (`moduleSpecΓFunctor_map_unit_surjective`,
`ker_moduleSpecΓFunctor_map_unit`), as `S ⊗_R Γ(M) = Γ(M) ⧸ I Γ(M)`.

Through the extension/restriction-of-scalars adjunction, a morphism `φ^* N ⟶ N'` of modules on
`Spec S` gives an `R`-linear map of global sections `Γ(N) ⟶ Γ(N')`
(`moduleSpecΓPullbackAdjoint`); when `N` is quasicoherent, a square of such morphisms commutes
exactly when the induced square of global sections does
(`moduleSpecΓPullbackAdjoint_naturality_iff`), also after further restriction of scalars along a
ring map into `R` (`restrictScalars_moduleSpecΓPullbackAdjoint_naturality_iff`).

The construction uses `tildeFunctorCompPullbackIso`, the tilde/global-sections adjunction,
and the extension/restriction-of-scalars adjunction. The characteristic equation identifies
it with the map adjoint to pulling back global sections.

Both the affine base-change comparison `moduleSpecΓPullback φ` and the sheafification
comparison `tildeFunctorCompPullbackIso φ` respect monoidal structures.

## References

* R. Hartshorne, *Algebraic Geometry*, Proposition II.5.2(e).
* The Stacks Project, [Tag 01I9](https://stacks.math.columbia.edu/tag/01I9)
  (pullback of quasicoherent sheaves on affine schemes).
-/

public section

open CategoryTheory Functor AlgebraicGeometry
open scoped ChangeOfRings
open TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

namespace CommRingCat.Hom

universe u

noncomputable section

variable {R S : CommRingCat.{u}} (φ : R ⟶ S)

/-- The natural affine base-change map from scalar extension of global sections to global
sections of the pulled-back module sheaf. -/
def moduleSpecΓPullback :
    moduleSpecΓFunctor (R := R) ⋙ ModuleCat.extendScalars φ.hom ⟶
      pullback (Spec.map φ) ⋙ moduleSpecΓFunctor (R := S) :=
  whiskerLeft (moduleSpecΓFunctor (R := R))
    ((Functor.rightUnitor (ModuleCat.extendScalars φ.hom)).inv ≫
      whiskerLeft (ModuleCat.extendScalars φ.hom) (tilde.toTildeΓNatIso (R := S)).hom ≫
      (Functor.associator _ _ _).inv) ≫
    (Functor.associator _ _ _).inv ≫
    whiskerRight
      (whiskerLeft (moduleSpecΓFunctor (R := R)) (tildeFunctorCompPullbackIso φ).inv)
      (moduleSpecΓFunctor (R := S)) ≫
    whiskerRight
      ((Functor.associator _ _ _).inv ≫
        whiskerRight (tilde.adjunction (R := R)).counit (pullback (Spec.map φ)) ≫
        (Functor.leftUnitor (pullback (Spec.map φ))).hom)
      (moduleSpecΓFunctor (R := S))

/-- Affine base change is the composite of the whiskered unit, associators, the inverse
tilde pullback comparison and the whiskered counit. -/
theorem moduleSpecΓPullback_def :
    moduleSpecΓPullback φ =
      whiskerLeft (moduleSpecΓFunctor (R := R))
        ((Functor.rightUnitor (ModuleCat.extendScalars φ.hom)).inv ≫
          whiskerLeft (ModuleCat.extendScalars φ.hom) (tilde.toTildeΓNatIso (R := S)).hom ≫
          (Functor.associator _ _ _).inv) ≫
        (Functor.associator _ _ _).inv ≫
        whiskerRight
          (whiskerLeft (moduleSpecΓFunctor (R := R)) (tildeFunctorCompPullbackIso φ).inv)
          (moduleSpecΓFunctor (R := S)) ≫
        whiskerRight
          ((Functor.associator _ _ _).inv ≫
            whiskerRight (tilde.adjunction (R := R)).counit (pullback (Spec.map φ)) ≫
            (Functor.leftUnitor (pullback (Spec.map φ))).hom)
          (moduleSpecΓFunctor (R := S)) := (rfl)

/-- The affine comparison is obtained by sheafifying the extended section module and then
pulling back the tilde/global-sections counit. -/
lemma moduleSpecΓPullback_app (M : (Spec R).Modules) :
    (moduleSpecΓPullback φ).app M =
      (tilde.toTildeΓNatIso (R := S)).hom.app _ ≫
        (moduleSpecΓFunctor (R := S)).map
          ((tildeFunctorCompPullbackIso φ).inv.app (moduleSpecΓFunctor.obj M)) ≫
        (moduleSpecΓFunctor (R := S)).map
          ((pullback (Spec.map φ)).map ((tilde.adjunction (R := R)).counit.app M)) := by
  simp [moduleSpecΓPullback]

private lemma moduleSpecΓPullback_app_aux (M : (Spec R).Modules) :
    (tilde.adjunction (R := R)).unit.app (moduleSpecΓFunctor.obj M) ≫
        (moduleSpecΓFunctor (R := R)).map ((tilde.adjunction (R := R)).counit.app M) ≫
        (moduleSpecΓFunctor (R := R)).map
          ((pullbackPushforwardAdjunction (Spec.map φ)).unit.app M) ≫
        (pushforwardCompModuleSpecΓFunctorIso φ).hom.app _ =
      (ModuleCat.extendRestrictScalarsAdj φ.hom).unit.app (moduleSpecΓFunctor.obj M) ≫
        (ModuleCat.restrictScalars φ.hom).map ((moduleSpecΓPullback φ).app M) := by
  let G := moduleSpecΓFunctor (R := S)
  let U := ModuleCat.restrictScalars φ.hom
  let P := pullback (Spec.map φ)
  let ε := (tilde.adjunction (R := R)).counit.app M
  have h := congrArg (fun a ↦ a ≫
      U.map (G.map ((tildeFunctorCompPullbackIso φ).inv.app (moduleSpecΓFunctor.obj M))) ≫
      U.map (G.map (P.map ε)))
    (unit_tildeFunctorCompPullbackIso_hom_app φ (moduleSpecΓFunctor.obj M))
  have hi := congrArg U.map (congrArg G.map
    ((tildeFunctorCompPullbackIso φ).hom_inv_id_app (moduleSpecΓFunctor.obj M)))
  have hn := (pushforwardCompModuleSpecΓFunctorIso φ).hom.naturality (P.map ε)
  have hu := (pullbackPushforwardAdjunction (Spec.map φ)).unit.naturality ε
  dsimp only [G, U, P, Functor.comp_map, Functor.id_map] at hi hn hu h
  simp only [Functor.map_comp] at hi
  simp only [Category.assoc] at h
  -- Default transparency identifies the module functor's section wrappers.
  erw [reassoc_of% hi, Category.id_comp, ← hn,
    ← Functor.map_comp_assoc, ← hu, Functor.map_comp] at h
  rw [moduleSpecΓPullback_app]
  simp only [Functor.map_comp]
  dsimp only [ε, Functor.id_obj, Functor.comp_obj] at h
  simp only [Category.assoc] at h
  exact h

/-- The affine comparison is adjoint to pulling back sections along `Spec φ`. -/
@[reassoc]
lemma unit_moduleSpecΓPullback_app (M : (Spec R).Modules) :
    (ModuleCat.extendRestrictScalarsAdj φ.hom).unit.app (moduleSpecΓFunctor.obj M) ≫
        (ModuleCat.restrictScalars φ.hom).map ((moduleSpecΓPullback φ).app M) =
      (moduleSpecΓFunctor (R := R)).map
          ((pullbackPushforwardAdjunction (Spec.map φ)).unit.app M) ≫
        (pushforwardCompModuleSpecΓFunctorIso φ).hom.app _ := by
  have h := moduleSpecΓPullback_app_aux φ M
  rw [← Category.assoc _ _ ((moduleSpecΓFunctor (R := R)).map
      ((pullbackPushforwardAdjunction (Spec.map φ)).unit.app M) ≫
      (pushforwardCompModuleSpecΓFunctorIso φ).hom.app _),
    (tilde.adjunction (R := R)).right_triangle_components] at h
  erw [Category.id_comp] at h
  exact h.symm

/-- The affine base-change map sends `1 ⊗ m` to the pullback of the global section `m`. -/
@[simp]
lemma moduleSpecΓPullback_app_one_tmul (M : (Spec R).Modules)
    (m : moduleSpecΓFunctor.obj M) :
    dsimp% only [Functor.comp_obj]
      ((moduleSpecΓPullback φ).app M) ((1 : S) ⊗ₜ[R,φ.hom] m) =
      (moduleSpecΓFunctor (R := R)).map
        ((pullbackPushforwardAdjunction (Spec.map φ)).unit.app M) m := by
  -- The section comparison changes only the scalar action on the target group.
  erw [← ModuleCat.extendRestrictScalarsAdj_homEquiv_apply,
    Adjunction.homEquiv_unit, unit_moduleSpecΓPullback_app, ModuleCat.comp_apply]
  exact pushforwardCompModuleSpecΓFunctorIso_hom_app_apply φ _ _

/-- Affine base change of global sections is invertible for quasicoherent coefficients.
The ring map need not be flat. -/
lemma isIso_moduleSpecΓPullback_app (M : (Spec R).Modules) [M.IsQuasicoherent] :
    IsIso ((moduleSpecΓPullback φ).app M) := by
  rw [moduleSpecΓPullback_app]
  have : IsIso ((tilde.adjunction (R := R)).counit.app M) :=
    isIso_fromTildeΓ_of_isQuasicoherent M
  infer_instance

/-- Scalar extension of the global sections of a quasicoherent sheaf agrees with the global
sections of its pullback. The forward map is `moduleSpecΓPullback`. -/
def moduleSpecΓPullbackIso (M : (Spec R).Modules) [M.IsQuasicoherent] :
    (ModuleCat.extendScalars φ.hom).obj (moduleSpecΓFunctor.obj M) ≅
      moduleSpecΓFunctor.obj ((pullback (Spec.map φ)).obj M) :=
  letI := isIso_moduleSpecΓPullback_app φ M
  asIso ((moduleSpecΓPullback φ).app M)

/-- The forward affine section isomorphism is the canonical base-change map. -/
@[simp]
lemma moduleSpecΓPullbackIso_hom (M : (Spec R).Modules) [M.IsQuasicoherent] :
    (moduleSpecΓPullbackIso φ M).hom = (moduleSpecΓPullback φ).app M :=
  (rfl)

/-- A morphism `e : φ^* N ⟶ N'` of modules on `Spec S`, read on global sections as an `R`-linear
map `Γ(N) ⟶ Γ(N')`: the map adjoint to the base change `S ⊗_R Γ(N) ⟶ Γ(φ^* N)` followed by
`Γ(e)`. It sends a section to its pullback followed by `e` (`moduleSpecΓPullbackAdjoint_apply`). -/
def moduleSpecΓPullbackAdjoint {N : (Spec R).Modules} {N' : (Spec S).Modules}
    (e : (pullback (Spec.map φ)).obj N ⟶ N') :
    moduleSpecΓFunctor.obj N ⟶ (ModuleCat.restrictScalars φ.hom).obj (moduleSpecΓFunctor.obj N') :=
  (ModuleCat.extendRestrictScalarsAdj φ.hom).homEquiv _ _
    ((moduleSpecΓPullback φ).app N ≫ moduleSpecΓFunctor.map e)

/-- `moduleSpecΓPullbackAdjoint φ e` pulls a section back along `Spec φ` and then applies `e`. -/
lemma moduleSpecΓPullbackAdjoint_apply {N : (Spec R).Modules} {N' : (Spec S).Modules}
    (e : (pullback (Spec.map φ)).obj N ⟶ N') (m : moduleSpecΓFunctor.obj N) :
    moduleSpecΓPullbackAdjoint φ e m =
      moduleSpecΓFunctor.map e
        (dsimp% only [Functor.comp_obj] (moduleSpecΓFunctor (R := R)).map
          ((pullbackPushforwardAdjunction (Spec.map φ)).unit.app N) m) := by
  -- The adjoint map evaluates the base change at `1 ⊗ m`, then applies `e`.
  exact congrArg (moduleSpecΓFunctor.map e).hom (moduleSpecΓPullback_app_one_tmul φ N m)

/-- A square of module maps over `Spec φ` commutes exactly when the square of global sections it
induces through `moduleSpecΓPullbackAdjoint` commutes. -/
lemma moduleSpecΓPullbackAdjoint_naturality_iff {N₁ N₂ : (Spec R).Modules}
    {N₁' N₂' : (Spec S).Modules} [N₁.IsQuasicoherent]
    (e₁ : (pullback (Spec.map φ)).obj N₁ ⟶ N₁') (e₂ : (pullback (Spec.map φ)).obj N₂ ⟶ N₂')
    (g : N₁ ⟶ N₂) (g' : N₁' ⟶ N₂') :
    moduleSpecΓPullbackAdjoint φ e₁ ≫
          (ModuleCat.restrictScalars φ.hom).map (moduleSpecΓFunctor.map g') =
        moduleSpecΓFunctor.map g ≫ moduleSpecΓPullbackAdjoint φ e₂ ↔
      (pullback (Spec.map φ)).map g ≫ e₂ = e₁ ≫ g' := by
  have := isIso_moduleSpecΓPullback_app φ N₁
  have hP := (moduleSpecΓPullback φ).naturality g
  dsimp only [Functor.comp_map] at hP
  calc
    _ ↔ (moduleSpecΓPullback φ).app N₁ ≫ moduleSpecΓFunctor.map (e₁ ≫ g') =
        (moduleSpecΓPullback φ).app N₁ ≫ moduleSpecΓFunctor.map ((pullback _).map g ≫ e₂) := by
      -- Both squares are adjoint to squares out of `S ⊗_R Γ(N₁)`.
      rw [moduleSpecΓPullbackAdjoint, moduleSpecΓPullbackAdjoint,
        ← Adjunction.homEquiv_naturality_right, ← Adjunction.homEquiv_naturality_left,
        Equiv.apply_eq_iff_eq, reassoc_of% hP]
      simp only [Category.assoc, Functor.map_comp]
    _ ↔ moduleSpecΓFunctor.map (e₁ ≫ g') =
        moduleSpecΓFunctor.map ((pullback (Spec.map φ)).map g ≫ e₂) := cancel_epi _
    _ ↔ _ := (moduleSpecΓFunctor_map_bijective _ _).1.eq_iff.trans eq_comm

/-- `moduleSpecΓPullbackAdjoint_naturality_iff` after further restriction of scalars along
`f : A →+* R` and `f' = φ ∘ f`: the restricted square of global sections still commutes exactly
when the square of module maps does. -/
lemma restrictScalars_moduleSpecΓPullbackAdjoint_naturality_iff {A : Type u} [CommRing A]
    (f : A →+* R) (f' : A →+* S) (hf : f' = φ.hom.comp f)
    {N₁ N₂ : (Spec R).Modules} {N₁' N₂' : (Spec S).Modules} [hN₁ : N₁.IsQuasicoherent]
    (e₁ : (pullback (Spec.map φ)).obj N₁ ⟶ N₁') (e₂ : (pullback (Spec.map φ)).obj N₂ ⟶ N₂')
    (g : N₁ ⟶ N₂) (g' : N₁' ⟶ N₂') :
    ((ModuleCat.restrictScalars f).map (moduleSpecΓPullbackAdjoint φ e₁) ≫
          (ModuleCat.restrictScalarsComp'App f φ.hom f' hf _).inv) ≫
          (ModuleCat.restrictScalars f').map (moduleSpecΓFunctor.map g') =
        (ModuleCat.restrictScalars f).map (moduleSpecΓFunctor.map g) ≫
          (ModuleCat.restrictScalars f).map (moduleSpecΓPullbackAdjoint φ e₂) ≫
          (ModuleCat.restrictScalarsComp'App f φ.hom f' hf _).inv ↔
      (pullback (Spec.map φ)).map g ≫ e₂ = e₁ ≫ g' := by
  rw [Category.assoc, ← ModuleCat.restrictScalarsComp'App_inv_naturality, ← Functor.map_comp_assoc,
    ← Functor.map_comp_assoc, cancel_mono, (ModuleCat.restrictScalars f).map_injective.eq_iff,
    moduleSpecΓPullbackAdjoint_naturality_iff]

variable {φ}

/-- **Restriction of sections to a closed subscheme of an affine scheme is surjective.** For a
surjective ring map `φ : R ⟶ S`, every global section of the pullback of a quasicoherent module
`M` along the closed immersion `Spec S ⟶ Spec R` is the pullback of a global section of `M`. -/
lemma moduleSpecΓFunctor_map_unit_surjective (hφ : Function.Surjective φ.hom)
    (M : (Spec R).Modules) [M.IsQuasicoherent] :
    Function.Surjective
      (moduleSpecΓFunctor.map ((pullbackPushforwardAdjunction (Spec.map φ)).unit.app M)) := by
  let := φ.hom.toAlgebra
  have := isIso_moduleSpecΓPullback_app φ M
  intro y
  obtain ⟨z, hz⟩ := (ConcreteCategory.bijective_of_isIso ((moduleSpecΓPullback φ).app M)).2 y
  obtain ⟨m, rfl⟩ := TensorProduct.mk_surjective R (moduleSpecΓFunctor.obj M) S hφ z
  exact ⟨m, (moduleSpecΓPullback_app_one_tmul φ M m).symm.trans hz⟩

/-- **The kernel of restricting sections to a closed subscheme of an affine scheme.** For a
surjective ring map `φ : R ⟶ S` with kernel `I`, a global section of a quasicoherent module `M`
pulls back to zero along the closed immersion `Spec S ⟶ Spec R` exactly when it lies in
`I Γ(M)`. -/
lemma ker_moduleSpecΓFunctor_map_unit (hφ : Function.Surjective φ.hom)
    (M : (Spec R).Modules) [M.IsQuasicoherent] :
    LinearMap.ker
        (moduleSpecΓFunctor.map ((pullbackPushforwardAdjunction (Spec.map φ)).unit.app M)).hom =
      RingHom.ker φ.hom • ⊤ := by
  let := φ.hom.toAlgebra
  have := isIso_moduleSpecΓPullback_app φ M
  refine Eq.trans ?_ (TensorProduct.ker_mk_one_of_surjective (M := moduleSpecΓFunctor.obj M) hφ)
  ext m
  rw [LinearMap.mem_ker, LinearMap.mem_ker, ← moduleSpecΓPullback_app_one_tmul φ M m]
  exact (ConcreteCategory.bijective_of_isIso ((moduleSpecΓPullback φ).app M)).1.eq_iff' (map_zero _)

section Monoidal

open MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

/-- Compatibility of `tildeFunctorCompPullbackIso` with the oplax unit comparison `η`. -/
private lemma tildeFunctorCompPullbackIso_hom_app_comp_η (φ : R ⟶ S) :
    (tildeFunctorCompPullbackIso φ).hom.app (𝟙_ (ModuleCat.{u} R)) ≫
        η (ModuleCat.extendScalars φ.hom ⋙ tilde.functor S) =
      η (tilde.functor R ⋙ pullback (Spec.map φ)) := by
  let adj₁ := (tilde.adjunction (R := R)).comp (pullbackPushforwardAdjunction (Spec.map φ))
  apply (adj₁.homEquiv _ _).injective
  refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
  have hunit := tildeFunctorCompPullbackIso_hom_app_unit_toOpen φ (ModuleCat.of R R) (1 : R)
  have hto : ((tilde.functor S).map (η (ModuleCat.extendScalars φ.hom))).app ⊤
        (tilde.toOpen ((ModuleCat.extendScalars φ.hom).obj (ModuleCat.of R R)) ⊤
          ((1 : S) ⊗ₜ[R,φ.hom] (1 : R))) =
      tilde.toOpen (ModuleCat.of S S) ⊤ (1 : S) := by
    refine (moduleSpecΓFunctor_map_tilde_map (η (ModuleCat.extendScalars φ.hom))
      ((1 : S) ⊗ₜ[R,φ.hom] (1 : R))).trans (congrArg (tilde.toOpen (ModuleCat.of S S) ⊤) ?_)
    let : Algebra R S := φ.hom.toAlgebra
    rw [ModuleCat.extendScalars_η]
    exact (TensorProduct.AlgebraTensorModule.rid_tmul (R := R) (A := S) (M := S) 1 1).trans
      (one_smul R (1 : S))
  have hL : (adj₁.homEquiv _ _ ((tildeFunctorCompPullbackIso φ).hom.app (𝟙_ (ModuleCat.{u} R)) ≫
        η (ModuleCat.extendScalars φ.hom ⋙ tilde.functor S))) (1 : R) = (1 : Γ(Spec S, ⊤)) := by
    rw [Adjunction.homEquiv_unit]
    simp only [adj₁, Adjunction.comp_unit_app, Functor.comp_map, Functor.OplaxMonoidal.comp_η,
      tilde_η, ModuleCat.comp_apply, Functor.map_comp]
    refine Eq.trans ?_
      ((congrArg ((tildeSelf (R := S)).hom.app ⊤) hto).trans (tilde_toOpen_one S ⊤))
    exact congrArg (fun x ↦ (tildeSelf (R := S)).hom.app ⊤
      (((tilde.functor S).map (η (ModuleCat.extendScalars φ.hom))).app ⊤ x)) hunit
  have hR : (adj₁.homEquiv _ _ (η (tilde.functor R ⋙ pullback (Spec.map φ)))) (1 : R) =
      (1 : Γ(Spec S, ⊤)) := by
    rw [Functor.OplaxMonoidal.comp_η, tilde_η, Scheme.Modules.pullback_η,
      Adjunction.homEquiv_unit]
    simp only [adj₁, Adjunction.comp_unit_app, Functor.comp_map, Functor.map_comp,
      ModuleCat.comp_apply]
    have hu := Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitIso_hom
      (Spec.map φ)
    rw [Adjunction.homEquiv_unit] at hu
    have hcomp : (pullbackPushforwardAdjunction (Spec.map φ)).unit.app (tilde (ModuleCat.of R R)) ≫
        (pushforward (Spec.map φ)).map ((pullback (Spec.map φ)).map (tildeSelf (R := R)).hom) ≫
        (pushforward (Spec.map φ)).map (Scheme.Modules.pullbackObjUnitIso (Spec.map φ)).hom =
      (tildeSelf (R := R)).hom ≫
        _root_.SheafOfModules.unitToPushforwardObjUnit (Spec.map φ).toRingCatSheafHom := by
      have hn := (pullbackPushforwardAdjunction (Spec.map φ)).unit_naturality
        (tildeSelf (R := R)).hom
      refine ((reassoc_of% hn) _).trans ?_
      exact (Category.assoc _ _ _).trans (congrArg (tildeSelf.hom ≫ ·) hu)
    exact (congrArg (fun k ↦ k.val.app (.op ⊤) (tilde.toOpen (ModuleCat.of R R) ⊤ (1 : R)))
      hcomp).trans <| (congrArg ((_root_.SheafOfModules.unitToPushforwardObjUnit
        (Spec.map φ).toRingCatSheafHom).val.app (.op ⊤)) (tilde_toOpen_one R ⊤)).trans
          (map_one (Spec.map φ).appTop.hom)
  exact hL.trans hR.symm

private lemma tildeFunctorCompPullbackIso_δ_lhs (φ : R ⟶ S) (M N : ModuleCat.{u} R)
    (m : M) (n : N) :
    (((tilde.adjunction (R := R)).comp (pullbackPushforwardAdjunction (Spec.map φ))).homEquiv _ _
      ((tildeFunctorCompPullbackIso φ).hom.app (M ⊗ N) ≫
        δ (ModuleCat.extendScalars φ.hom ⋙ tilde.functor S) M N)) (m ⊗ₜ n) =
      (μ (_root_.SheafOfModules.forget (Spec S).ringCatSheaf)
        (tilde ((ModuleCat.extendScalars φ.hom).obj M))
        (tilde ((ModuleCat.extendScalars φ.hom).obj N))).app' (.op ⊤)
        (tilde.toOpen _ ⊤ ((1 : S) ⊗ₜ[R,φ.hom] m) ⊗ₜ
          tilde.toOpen _ ⊤ ((1 : S) ⊗ₜ[R,φ.hom] n)) := by
  let : Algebra R S := φ.hom.toAlgebra
  have hδext : δ (ModuleCat.extendScalars φ.hom) M N ((1 : S) ⊗ₜ[R,φ.hom] (m ⊗ₜ n)) =
      ((1 : S) ⊗ₜ[R,φ.hom] m) ⊗ₜ[S] ((1 : S) ⊗ₜ[R,φ.hom] n) :=
    ModuleCat.extendScalars_δ_tmul φ.hom M N m n
  have h2 := (moduleSpecΓFunctor_map_tilde_map (δ (ModuleCat.extendScalars φ.hom) M N)
    ((1 : S) ⊗ₜ[R,φ.hom] (m ⊗ₜ n))).trans (congrArg (tilde.toOpen _ ⊤) hδext)
  rw [Adjunction.homEquiv_unit]
  simp only [Adjunction.comp_unit_app, Functor.comp_map, Functor.OplaxMonoidal.comp_δ,
    Functor.map_comp, ModuleCat.comp_apply]
  have h1 := tildeFunctorCompPullbackIso_hom_app_unit_toOpen φ (M ⊗ N) (m ⊗ₜ n)
  refine (congrArg (fun x ↦ (δ (tilde.functor S) _ _).app ⊤
    (((tilde.functor S).map (δ (ModuleCat.extendScalars φ.hom) M N)).app ⊤ x)) h1).trans ?_
  refine (congrArg ((δ (tilde.functor S) _ _).app ⊤) h2).trans ?_
  exact tilde_δ_app_top_toOpen
    ((ModuleCat.extendScalars φ.hom).obj M) ((ModuleCat.extendScalars φ.hom).obj N)
    ((1 : S) ⊗ₜ[R,φ.hom] m) ((1 : S) ⊗ₜ[R,φ.hom] n)

private lemma tildeFunctorCompPullbackIso_δ_rhs (φ : R ⟶ S) (M N : ModuleCat.{u} R)
    (m : M) (n : N) :
    (((tilde.adjunction (R := R)).comp (pullbackPushforwardAdjunction (Spec.map φ))).homEquiv _ _
      (δ (tilde.functor R ⋙ pullback (Spec.map φ)) M N ≫
        ((tildeFunctorCompPullbackIso φ).hom.app M ⊗ₘ
          (tildeFunctorCompPullbackIso φ).hom.app N))) (m ⊗ₜ n) =
      (μ (_root_.SheafOfModules.forget (Spec S).ringCatSheaf)
        (tilde ((ModuleCat.extendScalars φ.hom).obj M))
        (tilde ((ModuleCat.extendScalars φ.hom).obj N))).app' (.op ⊤)
        (tilde.toOpen _ ⊤ ((1 : S) ⊗ₜ[R,φ.hom] m) ⊗ₜ
          tilde.toOpen _ ⊤ ((1 : S) ⊗ₜ[R,φ.hom] n)) := by
  let F := _root_.SheafOfModules.forget (Spec S).ringCatSheaf
  let gM := (tildeFunctorCompPullbackIso φ).hom.app M
  let gN := (tildeFunctorCompPullbackIso φ).hom.app N
  let pM := (pullback (Spec.map φ)).obj (tilde M)
  let pN := (pullback (Spec.map φ)).obj (tilde N)
  let uM : pM.val.obj (.op ⊤) :=
    ((pullbackPushforwardAdjunction (Spec.map φ)).unit.app (tilde M)).val.app (.op ⊤)
      (tilde.toOpen M ⊤ m)
  let uN : pN.val.obj (.op ⊤) :=
    ((pullbackPushforwardAdjunction (Spec.map φ)).unit.app (tilde N)).val.app (.op ⊤)
      (tilde.toOpen N ⊤ n)
  have hnat : ((gM ⊗ₘ gN).val.app (.op ⊤)) ((μ F pM pN).app' (.op ⊤) (uM ⊗ₜ uN)) =
      (μ F (tilde ((ModuleCat.extendScalars φ.hom).obj M))
        (tilde ((ModuleCat.extendScalars φ.hom).obj N))).app' (.op ⊤)
        ((gM.val.app (.op ⊤) uM) ⊗ₜ (gN.val.app (.op ⊤) uN)) :=
    congrArg (fun k ↦ k.app' (.op ⊤) (uM ⊗ₜ uN)) (μ_natural F gM gN).symm
  have h2p : (δ (pullback (Spec.map φ)) (tilde M) (tilde N)).val.app (.op ⊤)
        (((pullbackPushforwardAdjunction (Spec.map φ)).unit.app (tilde M ⊗ tilde N)).val.app
          (.op ⊤) ((δ (tilde.functor R) M N).app ⊤ (tilde.toOpen (M ⊗ N) ⊤ (m ⊗ₜ n)))) =
      (μ F pM pN).app' (.op ⊤) (uM ⊗ₜ uN) :=
    (congrArg (fun x ↦ (δ (pullback (Spec.map φ)) (tilde M) (tilde N)).val.app (.op ⊤)
      (((pullbackPushforwardAdjunction (Spec.map φ)).unit.app (tilde M ⊗ tilde N)).val.app
        (.op ⊤) x)) (tilde_δ_app_top_toOpen M N m n)).trans
      (_root_.SheafOfModules.pullback_δ_app_unit_tmul
        (Spec.map φ).toRingCatSheafHom (tilde M) (tilde N) (.op ⊤)
        (tilde.toOpen M ⊤ m) (tilde.toOpen N ⊤ n))
  have hnu := congrArg (fun k ↦ (gM ⊗ₘ gN).val.app (.op ⊤)
    ((δ (pullback (Spec.map φ)) (tilde M) (tilde N)).val.app (.op ⊤)
      (k.val.app (.op ⊤) (tilde.toOpen (M ⊗ N) ⊤ (m ⊗ₜ n)))))
    ((pullbackPushforwardAdjunction (Spec.map φ)).unit_naturality (δ (tilde.functor R) M N))
  rw [Adjunction.homEquiv_unit]
  simp only [Adjunction.comp_unit_app, Functor.comp_map, Functor.OplaxMonoidal.comp_δ,
    Functor.map_comp, ModuleCat.comp_apply]
  refine hnu.trans ((congrArg ((gM ⊗ₘ gN).val.app (.op ⊤)) h2p).trans (hnat.trans ?_))
  exact congrArg ((μ F _ _).app' (.op ⊤))
    (congrArg₂ (· ⊗ₜ ·) (tildeFunctorCompPullbackIso_hom_app_unit_toOpen φ M m)
      (tildeFunctorCompPullbackIso_hom_app_unit_toOpen φ N n))

/-- `tildeFunctorCompPullbackIso φ` is a monoidal natural isomorphism. -/
instance isMonoidal_tildeFunctorCompPullbackIso_hom (φ : R ⟶ S) :
    NatTrans.IsMonoidal (tildeFunctorCompPullbackIso φ).hom where
  unit := by
    rw [← cancel_mono (η (ModuleCat.extendScalars φ.hom ⋙ tilde.functor S)),
      Category.assoc, tildeFunctorCompPullbackIso_hom_app_comp_η,
      Functor.Monoidal.ε_η, Functor.Monoidal.ε_η]
  tensor M N := by
    have hδ : (tildeFunctorCompPullbackIso φ).hom.app (M ⊗ N) ≫
          δ (ModuleCat.extendScalars φ.hom ⋙ tilde.functor S) M N =
        δ (tilde.functor R ⋙ pullback (Spec.map φ)) M N ≫
          ((tildeFunctorCompPullbackIso φ).hom.app M ⊗ₘ
            (tildeFunctorCompPullbackIso φ).hom.app N) :=
      (((tilde.adjunction (R := R)).comp (pullbackPushforwardAdjunction (Spec.map φ))).homEquiv
        _ _).injective <| ModuleCat.MonoidalCategory.tensor_ext fun m n ↦
          (tildeFunctorCompPullbackIso_δ_lhs φ M N m n).trans
            (tildeFunctorCompPullbackIso_δ_rhs φ M N m n).symm
    rw [← cancel_epi (δ (tilde.functor R ⋙ pullback (Spec.map φ)) M N),
      ← cancel_mono (δ (ModuleCat.extendScalars φ.hom ⋙ tilde.functor S) M N)]
    simp only [Category.assoc, Functor.Monoidal.δ_μ_assoc, Functor.Monoidal.μ_δ,
      Category.comp_id]
    exact hδ

/-- Affine base change of global sections `moduleSpecΓPullback φ` is monoidal. -/
instance isMonoidal_moduleSpecΓPullback (φ : R ⟶ S) :
    NatTrans.IsMonoidal (moduleSpecΓPullback φ) := by
  have : NatTrans.IsMonoidal (tilde.toTildeΓNatIso (R := S)).hom :=
    inferInstanceAs (NatTrans.IsMonoidal (tilde.adjunction (R := S)).unit)
  have _ : NatTrans.IsMonoidal
      (whiskerLeft (moduleSpecΓFunctor (R := R))
        ((Functor.rightUnitor (ModuleCat.extendScalars φ.hom)).inv ≫
          whiskerLeft (ModuleCat.extendScalars φ.hom) (tilde.toTildeΓNatIso (R := S)).hom ≫
          (Functor.associator _ _ _).inv)) := by infer_instance
  have _ : NatTrans.IsMonoidal
      ((Functor.associator (moduleSpecΓFunctor (R := R))
        (ModuleCat.extendScalars φ.hom ⋙ tilde.functor S) (moduleSpecΓFunctor (R := S))).inv) :=
    inferInstance
  have _ : NatTrans.IsMonoidal
      (whiskerRight
        (whiskerLeft (moduleSpecΓFunctor (R := R)) (tildeFunctorCompPullbackIso φ).inv)
        (moduleSpecΓFunctor (R := S))) :=
    inferInstance
  have _ : NatTrans.IsMonoidal
      (whiskerRight
        ((Functor.associator _ _ _).inv ≫
          whiskerRight (tilde.adjunction (R := R)).counit (pullback (Spec.map φ)) ≫
          (Functor.leftUnitor (pullback (Spec.map φ))).hom)
        (moduleSpecΓFunctor (R := S))) :=
    inferInstance
  rw [moduleSpecΓPullback_def]
  repeat' apply NatTrans.IsMonoidal.comp

end Monoidal

end

end CommRingCat.Hom
