/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.ScalarChange
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.StableEquivalent

/-!
# Scalar change on split `K₀` of finitely generated projective modules

For a ring homomorphism `f : R →+* S` of possibly noncommutative rings, this file records the
induced homomorphisms on `TauCeti.SplitK0` of finitely generated projective modules:

* functoriality (`TauCeti.SplitK0.map_finiteProjectiveModulesExtendScalars_{congr,id,comp}`),
* class of an extended module (`TauCeti.SplitK0.of_extendScalars_obj`,
  `TauCeti.SplitK0.of_extendScalars_obj_finiteProjectiveModulesRegular`),
* action on reduced classes `classOf Λ M n = [M] - n[Λ]`
  (`TauCeti.FiniteProjectiveModules.map_extendScalars_classOf`),
* agreement of extension of scalars along a ring isomorphism with restriction of scalars along its
  inverse (`RingEquiv.splitK0Map_finiteProjectiveModulesExtendScalars_eq_restrictScalars`), and
* restriction-extension compositions
  (`TauCeti.SplitK0.map_extendScalars_comp_restrictScalars_eq_id`,
  `TauCeti.SplitK0.map_extendScalars_comp_restrictScalars_eq_zero`).

## References

* C. A. Weibel, *The K-book*, Chapter II, §2.8, pp. 12–13.
-/

public section

open CategoryTheory

universe u

namespace TauCeti.SplitK0

variable {R S : Type u} [Ring R] [Ring S] {f : R →+* S}

/-- The class of `S ⊗_R P` is the class of any module isomorphic to it. -/
theorem of_extendScalars_obj {P : (finiteProjectiveModules R).FullSubcategory}
    {Q : (finiteProjectiveModules S).FullSubcategory}
    (θ : BalancedExtension f P.obj ≃ₗ[S] Q.obj) :
    SplitK0.of.{u} (f.finiteProjectiveModulesExtendScalars.obj P) = SplitK0.of.{u} Q :=
  SplitK0.of_congr (ObjectProperty.isoMk _
    (eqToIso (f.finiteProjectiveModulesExtendScalars_obj_obj P) ≪≫ θ.toModuleIso))

/-- Equal ring homomorphisms induce equal extension-of-scalars maps on split `K₀`. -/
theorem map_finiteProjectiveModulesExtendScalars_congr {f₁ f₂ : R →+* S} (h : f₁ = f₂) :
    SplitK0.map.{u, u} f₁.finiteProjectiveModulesExtendScalars =
      SplitK0.map.{u, u} f₂.finiteProjectiveModulesExtendScalars :=
  SplitK0.map_congr.{u, u} fun P ↦ ⟨(RingHom.finiteProjectiveModulesExtendScalarsCongr h).app P⟩

/-- Extension of scalars along `RingHom.id` induces the identity on split `K₀`. -/
@[simp] theorem map_finiteProjectiveModulesExtendScalars_id :
    SplitK0.map.{u, u} (RingHom.id R).finiteProjectiveModulesExtendScalars = AddMonoidHom.id _ :=
  (SplitK0.map_congr.{u, u} fun P ↦
    ⟨(RingHom.finiteProjectiveModulesExtendScalarsId R).app P⟩).trans SplitK0.map_id.{u}

/-- Extension of scalars along a composite `g ∘ f` induces the composite on split `K₀`. -/
theorem map_finiteProjectiveModulesExtendScalars_comp {T : Type u} [Ring T] (g : S →+* T) :
    SplitK0.map.{u, u} (g.comp f).finiteProjectiveModulesExtendScalars =
      (SplitK0.map.{u, u} g.finiteProjectiveModulesExtendScalars).comp
        (SplitK0.map.{u, u} f.finiteProjectiveModulesExtendScalars) :=
  (SplitK0.map_congr.{u, u} fun P ↦ ⟨(f.finiteProjectiveModulesExtendScalarsComp g).app P⟩).trans
    (SplitK0.map_comp.{u, u, u} _ _)

/-- Applying extension of scalars along `f` and then along `g` on split `K₀` agrees with extending
along the composite `g.comp f`. -/
@[simp] theorem map_finiteProjectiveModulesExtendScalars_apply_map {T : Type u} [Ring T]
    (g : S →+* T) (x) : SplitK0.map.{u, u} g.finiteProjectiveModulesExtendScalars
      (SplitK0.map.{u, u} f.finiteProjectiveModulesExtendScalars x) =
    SplitK0.map.{u, u} (g.comp f).finiteProjectiveModulesExtendScalars x :=
  (DFunLike.congr_fun (map_finiteProjectiveModulesExtendScalars_comp (f := f) g) x).symm

variable (f) in
/-- The class of `S ⊗_R R` is the class `[S]` of the free module of rank one. -/
@[simp]
theorem of_extendScalars_obj_finiteProjectiveModulesRegular :
    SplitK0.of.{u} (f.finiteProjectiveModulesExtendScalars.obj (finiteProjectiveModulesRegular R)) =
      SplitK0.of.{u} (finiteProjectiveModulesRegular S) :=
  of_extendScalars_obj (BalancedExtension.rid f)

/-- Along a surjective `p : E →+* A` making `A` finite projective over `E`, extending scalars after
restricting scalars induces the identity on `SplitK0`. -/
theorem map_extendScalars_comp_restrictScalars_eq_id {E A : Type u} [Ring E] [Ring A] (p : E →+* A)
    (hp : Function.Surjective p) (hfin : letI := p.toModule; Module.Finite E A)
    (hproj : letI := p.toModule; Module.Projective E A) :
    (SplitK0.map.{u, u} p.finiteProjectiveModulesExtendScalars).comp
      (SplitK0.map.{u, u} (p.finiteProjectiveModulesRestrictScalars hfin hproj)) =
        AddMonoidHom.id _ :=
  SplitK0.hom_ext fun M ↦ by
    rw [AddMonoidHom.comp_apply, SplitK0.map_of, SplitK0.map_of, AddMonoidHom.id_apply]
    have := p.full_restrictScalars.{u} hp
    exact of_extendScalars_obj <| (BalancedExtension.congr p
      (eqToIso (p.finiteProjectiveModulesRestrictScalars_obj_obj hfin hproj M)).toLinearEquiv).trans
        (asIso ((BalancedExtension.adjunction.{u, u, u} p).counit.app M.obj)).toLinearEquiv

/-- If `p : E →+* A`, `p' : E →+* B` satisfy `p e = 1` and `p' e = 0`, and `B` viewed as an
`E`-module through `p'` is finitely generated and projective, then extending along `p` after
restricting along `p'` induces the zero map on `SplitK0`. -/
theorem map_extendScalars_comp_restrictScalars_eq_zero {E A B : Type u} [Ring E] [Ring A] [Ring B]
    (p : E →+* A) (p' : E →+* B) (hfin : letI := p'.toModule; Module.Finite E B)
    (hproj : letI := p'.toModule; Module.Projective E B) (e : E) (hp : p e = 1) (hp' : p' e = 0) :
    (SplitK0.map.{u, u} p.finiteProjectiveModulesExtendScalars).comp
      (SplitK0.map.{u, u} (p'.finiteProjectiveModulesRestrictScalars hfin hproj)) = 0 :=
  SplitK0.hom_ext fun N ↦ by
    rw [AddMonoidHom.comp_apply, SplitK0.map_of, SplitK0.map_of, AddMonoidHom.zero_apply]
    have : Subsingleton ((BalancedExtension.functor p).obj
        ((ModuleCat.restrictScalars.{u} p').obj N.obj)) :=
      BalancedExtension.subsingleton_extendScalars_restrictScalars_of_map_eq_one_of_map_eq_zero
        p p' e hp hp' _
    exact of_eq_zero_of_isZero <| Limits.IsZero.of_full_of_faithful_of_isZero
      (finiteProjectiveModules A).ι _ <| (ModuleCat.isZero_of_subsingleton _).of_iso <|
        eqToIso ((p.finiteProjectiveModulesExtendScalars_obj_obj _).trans <| congrArg
          (BalancedExtension.functor p).obj
          (p'.finiteProjectiveModulesRestrictScalars_obj_obj _ _ N))

end TauCeti.SplitK0

namespace TauCeti.FiniteProjectiveModules

/-- Extension of scalars on split `K₀` sends `[M] - n[Λ]` to `[Λ' ⊗_Λ M] - n[Λ']`, for every
finitely generated projective `Λ`-module `M`. -/
@[simp]
theorem map_extendScalars_classOf {Λ Λ' : Type u} [Ring Λ] [Ring Λ']
    (M : Type u) [AddCommGroup M] [Module Λ M] [Module.Finite Λ M] [Module.Projective Λ M]
    (f : Λ →+* Λ') (n : ℕ) :
    SplitK0.map.{u, u} f.finiteProjectiveModulesExtendScalars (classOf Λ M n) =
      classOf Λ' (BalancedExtension f M) n := by
  rw [classOf_def, classOf_def, map_sub, map_nsmul,
    SplitK0.map_of, SplitK0.map_of,
    SplitK0.of_extendScalars_obj (Q := of Λ' (BalancedExtension f M)) (.refl _ _),
    SplitK0.of_extendScalars_obj (Q := of Λ' Λ') (BalancedExtension.rid f)]

end TauCeti.FiniteProjectiveModules

namespace RingEquiv

open TauCeti

variable {R S : Type u} [Ring R] [Ring S]

/-- On `SplitK0`, extension of scalars along a ring isomorphism `e : R ≃+* S` agrees with
restriction of scalars along `e.symm`. -/
theorem splitK0Map_finiteProjectiveModulesExtendScalars_eq_restrictScalars (e : R ≃+* S) :
    SplitK0.map.{u, u} e.toRingHom.finiteProjectiveModulesExtendScalars =
      ((ModuleCat.restrictScalarsEquivalenceOfRingEquiv e).symm.finiteProjectiveModulesSplitK0Equiv
        : SplitK0.{u} (finiteProjectiveModules R).FullSubcategory →+
          SplitK0.{u} (finiteProjectiveModules S).FullSubcategory) :=
  SplitK0.hom_ext fun P ↦ by
    simpa using SplitK0.of_congr.{u} <| ObjectProperty.isoMk _ <|
      eqToIso (e.toRingHom.finiteProjectiveModulesExtendScalars_obj_obj P) ≪≫
        (BalancedExtension.functorRingEquivIso.{u, u, u} e).app P.obj ≪≫
        eqToIso ((ModuleCat.restrictScalarsEquivalenceOfRingEquiv
          e).symm.finiteProjectiveModulesEquivalence_functor_obj_obj P).symm

end RingEquiv
