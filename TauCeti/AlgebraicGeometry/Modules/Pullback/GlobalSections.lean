/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import Mathlib.AlgebraicGeometry.Group.Affine
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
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

section AlgebraMap

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

local notation "α" => CommRingCat.ofHom (algebraMap A B)

/-- The affine base-change isomorphism for a quasicoherent module, expressed as a linear
equivalence of its scalar-extended global sections with the global sections of its pullback. -/
def _root_.AlgebraicGeometry.Scheme.Modules.globalSectionsPullbackLinearEquiv
    (N : (Spec (.of A)).Modules) [N.IsQuasicoherent] :
    letI : (Spec (.of A)).Over (Spec (.of A)) := specOverSpec
    letI : (Spec (.of B)).Over (Spec (.of B)) := specOverSpec
    B ⊗[A] Γ(N, ⊤) ≃ₗ[B] Γ((pullback (Spec.map α)).obj N, ⊤) :=
  (N.globalSectionsModuleSpecΓLinearEquiv.baseChange A B _ _).trans
    ((ModuleCat.extendScalarsAlgebraMapIso _).symm.toLinearEquiv.trans
      ((moduleSpecΓPullbackIso α N).toLinearEquiv.trans
        ((pullback (Spec.map α)).obj N).globalSectionsModuleSpecΓLinearEquiv.symm))

/-- The affine global-sections comparison sends a unit tensor to the pullback of its section. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.globalSectionsPullbackLinearEquiv_one_tmul
    (N : (Spec (.of A)).Modules) [N.IsQuasicoherent] (x : Γ(N, ⊤)) :
    letI : (Spec (.of A)).Over (Spec (.of A)) := specOverSpec
    N.globalSectionsPullbackLinearEquiv (B := B) (1 ⊗ₜ x) =
      (Spec.map α).pullbackSections N ⊤ x := by
  let : (Spec (.of A)).Over (Spec (.of A)) := specOverSpec
  let : (Spec (.of B)).Over (Spec (.of B)) := specOverSpec
  let η := N.globalSectionsModuleSpecΓLinearEquiv
  let P := (pullback (Spec.map α)).obj N
  let e :=
    (ModuleCat.extendScalarsAlgebraMapIso (S := B) (moduleSpecΓFunctor.obj N)).symm.toLinearEquiv
  -- The next map uses the tensor product for the explicit ring homomorphism.
  have ht : e ((1 : B) ⊗ₜ η x) = (1 : B) ⊗ₜ[A, algebraMap A B] η x :=
    ModuleCat.extendScalarsAlgebraMapIso_inv_tmul _ _ _
  have happ := moduleSpecΓPullback_app_one_tmul α N (η x)
  simp only [Scheme.Modules.globalSectionsPullbackLinearEquiv, LinearEquiv.trans_apply,
    LinearEquiv.baseChange_tmul, Iso.toLinearEquiv_apply, moduleSpecΓPullbackIso_hom]
  rw [ht]
  refine (congrArg P.globalSectionsModuleSpecΓLinearEquiv.symm happ).trans ?_
  simp only [η, globalSectionsModuleSpecΓLinearEquiv_apply, moduleSpecΓAddEquiv_symm_apply]
  let ψ := (pullbackPushforwardAdjunction (Spec.map α)).unit.app N
  -- Name the evaluation at the target section-module type so the equivalence lemmas match.
  let s : (moduleSpecΓFunctor (R := .of B)).obj P :=
    (moduleSpecΓFunctor (R := .of A)).map ψ x
  change P.globalSectionsModuleSpecΓLinearEquiv.symm s = _
  simp only [globalSectionsModuleSpecΓLinearEquiv_symm_apply, moduleSpecΓAddEquiv_apply]
  -- Top sections of the pushforward are top sections of the pullback.
  simp only [Scheme.Hom.pullbackSections_apply]
  exact moduleSpecΓFunctor_map_apply ψ x

/-- The affine global-sections comparison sends a pure tensor to the scaled pullback section. -/
@[simp]
theorem _root_.AlgebraicGeometry.Scheme.Modules.globalSectionsPullbackLinearEquiv_tmul
    (N : (Spec (.of A)).Modules) [N.IsQuasicoherent] (b : B) (x : Γ(N, ⊤)) :
    letI : (Spec (.of A)).Over (Spec (.of A)) := specOverSpec
    letI : (Spec (.of B)).Over (Spec (.of B)) := specOverSpec
    N.globalSectionsPullbackLinearEquiv (b ⊗ₜ x) =
      HSMul.hSMul (β := Γ((pullback (Spec.map α)).obj N, ⊤))
        b ((Spec.map α).pullbackSections N ⊤ x) := by
  let : (Spec (.of A)).Over (Spec (.of A)) := specOverSpec
  let : (Spec (.of B)).Over (Spec (.of B)) := specOverSpec
  calc
    N.globalSectionsPullbackLinearEquiv (b ⊗ₜ x) =
        N.globalSectionsPullbackLinearEquiv (b • (1 ⊗ₜ x)) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    _ = HSMul.hSMul (β := Γ((pullback (Spec.map α)).obj N, ⊤))
        b ((Spec.map α).pullbackSections N ⊤ x) := by
      rw [LinearEquiv.map_smul, N.globalSectionsPullbackLinearEquiv_one_tmul]

end AlgebraMap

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

end

end CommRingCat.Hom
