/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic
public import TauCeti.AlgebraicGeometry.Modules.Tilde.Monoidal
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Pushforward
import TauCeti.CategoryTheory.Monoidal.NaturalTransformation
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
The comparison `moduleSpecΓPullbackTildeIso φ M` identifies
`S ⊗_R M` with the global sections of the pullback of `M~`, for an arbitrary `R`-module `M`.

## References

* R. Hartshorne, *Algebraic Geometry*, Proposition II.5.2(e).
* The Stacks Project, [Tag 01I9](https://stacks.math.columbia.edu/tag/01I9)
  (pullback of quasicoherent sheaves on affine schemes).
-/

public section

open CategoryTheory Functor AlgebraicGeometry
open scoped ChangeOfRings TensorProduct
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
  -- Composition of functors acts by the two successive maps on the counit.
  rfl

/-- The comparison is the mate of the tilde pullback isomorphism. -/
lemma moduleSpecΓPullback_eq_mate :
    φ.moduleSpecΓPullback =
      mateEquiv (tilde.adjunction (R := R)) (tilde.adjunction (R := S))
        (tildeFunctorCompPullbackIso φ).inv := by
  refine NatTrans.ext (funext fun M ↦ ?_)
  rw [moduleSpecΓPullback_app]
  simp [mateEquiv_apply]
  -- The mate has the same counit component, written using the composite functor.
  rfl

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

/-- `tilde.toTildeΓNatIso` intertwines `extendScalars φ` with `tildeFunctorCompPullbackIso φ` and
`moduleSpecΓPullback φ`. -/
lemma extendScalars_toTildeΓNatIso_comp_moduleSpecΓPullback (M : ModuleCat.{u} R) :
    (ModuleCat.extendScalars φ.hom).map ((tilde.toTildeΓNatIso (R := R)).hom.app M) ≫
        φ.moduleSpecΓPullback.app ((tilde.functor R).obj M) =
      (tilde.toTildeΓNatIso (R := S)).hom.app ((ModuleCat.extendScalars φ.hom).obj M) ≫
        moduleSpecΓFunctor.map ((tildeFunctorCompPullbackIso φ).inv.app M) := by
  rw [moduleSpecΓPullback_eq_mate]
  exact unit_mateEquiv (tilde.adjunction (R := R)) (tilde.adjunction (R := S))
    (tildeFunctorCompPullbackIso φ).inv M

/-- The base-change isomorphism sends an elementary tensor with coefficient one to pullback. -/
lemma moduleSpecΓPullbackIso_hom_one_tmul {A B : CommRingCat.{u}} (φ : A ⟶ B)
    (M : (Spec A).Modules) [M.IsQuasicoherent] (m : moduleSpecΓFunctor.obj M) :
    (φ.moduleSpecΓPullbackIso M).hom ((1 : B) ⊗ₜ[A, φ.hom] m) =
      (Spec.map φ).pullbackSections M ⊤ m := by
  rw [CommRingCat.Hom.moduleSpecΓPullbackIso_hom]
  exact (φ.moduleSpecΓPullback_app_one_tmul M m).trans
    ((AlgebraicGeometry.moduleSpecΓFunctor_map_apply _ _).trans
      (Scheme.Hom.pullbackSections_apply (Spec.map φ) M ⊤ m).symm)

/-- The comparison of the extension of scalars of an arbitrary `R`-module `M` with the global
sections of the pullback of `M~` along `Spec S ⟶ Spec R`. -/
noncomputable def moduleSpecΓPullbackTildeIso (M : ModuleCat.{u} R) :
    letI : Algebra R S := φ.hom.toAlgebra
    ModuleCat.of S (S ⊗[R] M) ≅
      (moduleSpecΓFunctor (R := S)).obj ((pullback (Spec.map φ)).obj (tilde M)) := by
  letI : Algebra R S := φ.hom.toAlgebra
  let tildeIso : M ≅ (moduleSpecΓFunctor (R := R)).obj (tilde M) :=
    (tilde.toTildeΓNatIso (R := R)).app M
  exact (ModuleCat.extendScalarsAlgebraMapIso (R := R) (S := S) M).symm ≪≫
    (ModuleCat.extendScalars φ.hom).mapIso tildeIso ≪≫
    φ.moduleSpecΓPullbackIso (tilde M)

/-- The forward map of `moduleSpecΓPullbackTildeIso` sends `1 ⊗ m` to the pullback of the
associated global section of `m`. -/
@[simp]
lemma moduleSpecΓPullbackTildeIso_hom_one_tmul (M : ModuleCat.{u} R) (m : M) :
    letI : Algebra R S := φ.hom.toAlgebra
    (φ.moduleSpecΓPullbackTildeIso M).hom ((1 : S) ⊗ₜ[R] m) =
      (Spec.map φ).pullbackSections (tilde M) ⊤
        ((tilde.toTildeΓNatIso (R := R)).hom.app M m :
          (moduleSpecΓFunctor (R := R)).obj (tilde M)) := by
  let := φ.hom.toAlgebra
  let m₀ : (moduleSpecΓFunctor (R := R)).obj (tilde M) :=
    (tilde.toTildeΓNatIso (R := R)).hom.app M m
  change (φ.moduleSpecΓPullbackTildeIso M).hom ((1 : S) ⊗ₜ[R] m) =
    (Spec.map φ).pullbackSections (tilde M) ⊤ m₀
  let tildeIso : M ≅ (moduleSpecΓFunctor (R := R)).obj (tilde M) :=
    (tilde.toTildeΓNatIso (R := R)).app M
  have hcomp : (φ.moduleSpecΓPullbackTildeIso M).hom =
      (ModuleCat.extendScalarsAlgebraMapIso (R := R) (S := S) M).inv ≫
        ((ModuleCat.extendScalars φ.hom).map tildeIso.hom ≫
          (φ.moduleSpecΓPullbackIso (tilde M)).hom) := rfl
  have hstep : (φ.moduleSpecΓPullbackTildeIso M).hom ((1 : S) ⊗ₜ[R] m) =
      (φ.moduleSpecΓPullbackIso (tilde M)).hom
        (ModuleCat.ExtendScalars.oneTmul φ.hom
          ((moduleSpecΓFunctor (R := R)).obj (tilde M)) m₀) := by
    rw [hcomp]
    change (φ.moduleSpecΓPullbackIso (tilde M)).hom
      ((ConcreteCategory.hom ((ModuleCat.extendScalars φ.hom).map tildeIso.hom))
        ((ConcreteCategory.hom
          (ModuleCat.extendScalarsAlgebraMapIso (R := R) (S := S) M).inv)
          ((1 : S) ⊗ₜ[R] m))) =
        (φ.moduleSpecΓPullbackIso (tilde M)).hom
          (ModuleCat.ExtendScalars.oneTmul φ.hom
            ((moduleSpecΓFunctor (R := R)).obj (tilde M)) m₀)
    have hmap : (ConcreteCategory.hom ((ModuleCat.extendScalars φ.hom).map tildeIso.hom))
        ((ConcreteCategory.hom
          (ModuleCat.extendScalarsAlgebraMapIso (R := R) (S := S) M).inv)
          ((1 : S) ⊗ₜ[R] m)) =
        ModuleCat.ExtendScalars.oneTmul φ.hom
          ((moduleSpecΓFunctor (R := R)).obj (tilde M)) m₀ := by
      have hM : (ConcreteCategory.hom
          (ModuleCat.extendScalarsAlgebraMapIso (R := R) (S := S) M).inv)
          ((1 : S) ⊗ₜ[R] m) = ModuleCat.ExtendScalars.oneTmul φ.hom M m := by
        rw [ModuleCat.ExtendScalars.oneTmul_apply]
        simpa only [RingHom.algebraMap_toAlgebra] using
          @ModuleCat.extendScalarsAlgebraMapIso_inv_tmul ↑R ↑S _ _
            (φ.hom.toAlgebra) M 1 m
      refine (congrArg (ConcreteCategory.hom
        ((ModuleCat.extendScalars φ.hom).map tildeIso.hom)) hM).trans ?_
      rw [ModuleCat.ExtendScalars.map_oneTmul]
      rfl
    exact congrArg (φ.moduleSpecΓPullbackIso (tilde M)).hom hmap
  refine hstep.trans ?_
  rw [ModuleCat.ExtendScalars.oneTmul_apply]
  exact CommRingCat.Hom.moduleSpecΓPullbackIso_hom_one_tmul φ (tilde M) m₀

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

/-- The global-sections comparison for affine pushforward is monoidal. -/
instance isMonoidal_pushforwardCompModuleSpecΓFunctorIso_hom (φ : R ⟶ S) :
    NatTrans.IsMonoidal (pushforwardCompModuleSpecΓFunctorIso φ).hom :=
  NatTrans.IsMonoidal.of_tensor _ fun A B ↦
    ModuleCat.MonoidalCategory.tensor_ext fun a b ↦ by
      simp only [Functor.LaxMonoidal.comp_μ, ModuleCat.comp_apply,
        ModuleCat.MonoidalCategory.tensorHom_tmul]
      let P := pushforward (Spec.map φ)
      let ΓR := moduleSpecΓFunctor (R := R)
      let ΓS := moduleSpecΓFunctor (R := S)
      -- The composite functors evaluate to `ΓR` on pushforward and restricted `ΓS`.
      -- Write their maps as module homomorphisms to apply the pure tensor formulas.
      change ((pushforwardCompModuleSpecΓFunctorIso φ).hom.app (A ⊗ B)).hom
        ((ΓR.map (μ P A B)).hom (μ ΓR (P.obj A) (P.obj B) (a ⊗ₜ b))) =
          (μ ΓS A B).hom (μ (ModuleCat.restrictScalars φ.hom) (ΓS.obj A) (ΓS.obj B)
            (((pushforwardCompModuleSpecΓFunctorIso φ).hom.app A).hom a ⊗ₜ
              ((pushforwardCompModuleSpecΓFunctorIso φ).hom.app B).hom b))
      rw [pushforwardCompModuleSpecΓFunctorIso_hom_app_apply,
        pushforwardCompModuleSpecΓFunctorIso_hom_app_apply,
        pushforwardCompModuleSpecΓFunctorIso_hom_app_apply]
      have h := moduleSpecΓFunctor_μ_tmul (P.obj A) (P.obj B) a b
      have hW := ModuleCat.restrictScalars_μ_tmul φ.hom (ΓS.obj A) (ΓS.obj B) a b
      rw [moduleSpecΓFunctor_map_apply, h, hW]
      exact (_root_.SheafOfModules.pushforward_μ_app_tmul
        (Spec.map φ).toRingCatSheafHom A B (.op ⊤) a b).trans
          (moduleSpecΓFunctor_μ_tmul A B a b).symm

/-- `tildeFunctorCompPullbackIso φ` is a monoidal natural isomorphism. -/
instance isMonoidal_tildeFunctorCompPullbackIso_hom (φ : R ⟶ S) :
    NatTrans.IsMonoidal (tildeFunctorCompPullbackIso φ).hom := by
  let adj₁ := (tilde.adjunction (R := R)).comp (pullbackPushforwardAdjunction (Spec.map φ))
  let adj₂ := (ModuleCat.extendRestrictScalarsAdj φ.hom).comp (tilde.adjunction (R := S))
  have hconj := conjugateEquiv_tildeFunctorCompPullbackIso_inv φ
  let e := (tildeFunctorCompPullbackIso φ).symm
  have : NatTrans.IsMonoidal e.hom :=
    NatTrans.IsMonoidal.of_oplax _
      (Adjunction.app_tensorUnit_comp_η_of_conjugateEquiv adj₁ adj₂ hconj)
      (Adjunction.app_tensor_comp_δ_of_conjugateEquiv adj₁ adj₂ hconj)
  exact Iso.instIsMonoidalInvFunctor e

/-- Affine base change of global sections `moduleSpecΓPullback φ` is monoidal. -/
instance isMonoidal_moduleSpecΓPullback (φ : R ⟶ S) :
    NatTrans.IsMonoidal (moduleSpecΓPullback φ) := by
  unfold moduleSpecΓPullback
  repeat' apply NatTrans.IsMonoidal.comp

end Monoidal

end

end CommRingCat.Hom
