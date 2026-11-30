/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Big.Sheaf.Basic
public import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic

/-!
# Example: `F ↦ F^a` is not left exact

On `S = Spec k[t]`, multiplication by `t` on `𝒪_S = k[t]~` is a monomorphism of quasi-coherent
modules, since `t` is a nonzerodivisor of `k[t]`. Its image under `F ↦ F^a`
(`AlgebraicGeometry.Scheme.bigPresheafFunctor`), evaluated at the origin `h : Spec k ⟶ S`
(`t ↦ 0`), is the pullback `h^* (t·)`. Since pullback along `Spec` of a ring map is base change
(`AlgebraicGeometry.tildeFunctorCompPullbackIso`), this is `k ⊗_{k[t]} (t·)`, which is zero as
`t` acts on `k` as `0`. The source `Γ(Spec k, h^* 𝒪_S) ≅ k ⊗_{k[t]} k[t] ≅ k` is nonzero, so
`(t·)^a` is not injective at the origin: the functor `F ↦ F^a` is right exact but not left exact,
and its left-exactness assertion needs a flat quotient (here `k[t]/(t)` is not flat).

## Main declarations

* `TauCeti.AlgebraicGeometry.BigSheafMulByTExample.mono_tilde_map_mulT`: multiplication by `t`
  on `𝒪_S` is a monomorphism.
* `TauCeti.AlgebraicGeometry.BigSheafMulByTExample.bigPresheafFunctor_map_app_origin_eq_zero`:
  its image under `F ↦ F^a` vanishes on sections over the origin.
* `TauCeti.AlgebraicGeometry.BigSheafMulByTExample.nontrivial_bigPresheaf_obj_origin`: those
  sections, `Γ(Spec k, h^* 𝒪_S) ≅ k`, are nonzero.
* `TauCeti.AlgebraicGeometry.BigSheafMulByTExample.not_mono_bigPresheafFunctor_map_mulT`: so the
  image of multiplication by `t` under `F ↦ F^a` is not a monomorphism.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme Polynomial

universe u

namespace TauCeti.AlgebraicGeometry.BigSheafMulByTExample

variable (k : Type u) [Field k]

/-- The ring `k[t]`, as a commutative ring. -/
noncomputable abbrev R : CommRingCat.{u} := CommRingCat.of k[X]

/-- The evaluation `k[t] ⟶ k` at `t = 0`. -/
noncomputable abbrev evalZero : R k ⟶ CommRingCat.of k :=
  CommRingCat.ofHom (Polynomial.evalRingHom 0)

/-- The origin `Spec k ⟶ Spec k[t]`, given by `t ↦ 0`, as a scheme over `Spec k[t]`. -/
noncomputable abbrev origin : Over (Spec (R k)) :=
  Over.mk (Spec.map (evalZero k))

/-- Multiplication by `t` on the free `k[t]`-module `k[t]`. -/
noncomputable abbrev mulT : ModuleCat.of (R k) (R k) ⟶ ModuleCat.of (R k) (R k) :=
  ModuleCat.ofHom (LinearMap.lsmul (R k) (R k) X)

/-- Multiplication by `t` on `k[t]` is injective. -/
theorem injective_mulT : Function.Injective (mulT k) := fun _ _ h ↦
  mul_left_cancel₀ X_ne_zero h

/-- **Multiplication by `t` on `𝒪_S` is a monomorphism**, as the sheaf associated with an
injective map of `k[t]`-modules. -/
instance mono_tilde_map_mulT : Mono (tilde.map (mulT k)) :=
  have : Mono (mulT k) := (ModuleCat.mono_iff_injective _).mpr (injective_mulT k)
  inferInstance

/-- Base change of multiplication by `t` along `t ↦ 0` is zero. -/
theorem extendScalars_map_mulT :
    (ModuleCat.extendScalars (evalZero k).hom).map (mulT k) = 0 := by
  ext x
  let M := (ModuleCat.restrictScalars (evalZero k).hom).obj (ModuleCat.of k k)
  let one : M := (1 : k)
  change one ⊗ₜ[R k] ((X : R k) * x) = (0 : TensorProduct (R k) M (R k))
  have h : (X : R k) • one = 0 := by
    change Polynomial.eval 0 X * 1 = (0 : k)
    simp
  rw [← smul_eq_mul, ← TensorProduct.smul_tmul, h, TensorProduct.zero_tmul]

/-- **The pullback of multiplication by `t` to the origin is zero**: under
`tildeFunctorCompPullbackIso` it is the sheaf associated with the base change
`k ⊗_{k[t]} (t·) = 0`. -/
theorem pullback_map_tilde_map_mulT :
    (Modules.pullback (Spec.map (evalZero k))).map (tilde.map (mulT k)) = 0 := by
  have h := (tildeFunctorCompPullbackIso (evalZero k)).hom.naturality (mulT k)
  have h0 : tilde.map ((ModuleCat.extendScalars (evalZero k).hom).map (mulT k)) = 0 := by
    rw [extendScalars_map_mulT, tilde.map_zero]
  refine (cancel_mono ((tildeFunctorCompPullbackIso (evalZero k)).hom.app _)).1 (h.trans ?_)
  exact (congrArg (_ ≫ ·) h0).trans (Limits.comp_zero.trans Limits.zero_comp.symm)

/-- **`(t·)^a` vanishes at the origin.** The map of `F ↦ F^a` applied to multiplication by `t` on
`𝒪_S` is zero on the sections `Γ(Spec k, h^* 𝒪_S)` over the origin `h`. -/
theorem bigPresheafFunctor_map_app_origin_eq_zero :
    ((bigPresheafFunctor _).map (tilde.map (mulT k))).app (op (origin k)) = 0 := by
  ext s
  change ((Modules.pullback (Spec.map (evalZero k))).map (tilde.map (mulT k))).app ⊤ s = 0
  rw [pullback_map_tilde_map_mulT]
  rfl

/-- **The sections of `𝒪_S^a` over the origin are nonzero**: `Γ(Spec k, h^* 𝒪_S)` is the base
change `k ⊗_{k[t]} k[t] ≅ k`. -/
theorem nontrivial_bigPresheaf_obj_origin :
    Nontrivial ((tilde (ModuleCat.of (R k) (R k))).bigPresheaf.obj (op (origin k))) := by
  let e := (tildeFunctorCompPullbackIso (evalZero k)).app (ModuleCat.of (R k) (R k))
  let eTop := (SheafOfModules.toSheaf _ ⋙ sheafToPresheaf _ _).mapIso e |>.app (op ⊤)
  have h₁ : Nontrivial ((ModuleCat.extendScalars (evalZero k).hom).obj
      (ModuleCat.of (R k) (R k))) :=
    haveI : Nontrivial ((ModuleCat.restrictScalars (evalZero k).hom).obj (ModuleCat.of k k)) :=
      inferInstanceAs (Nontrivial k)
    (TensorProduct.rid (R k)
      ((ModuleCat.restrictScalars (evalZero k).hom).obj (ModuleCat.of k k))).toEquiv.nontrivial
  have h₂ := @Equiv.nontrivial _ _ ((forget _).mapIso (tilde.isoTop
    ((ModuleCat.extendScalars (evalZero k).hom).obj (ModuleCat.of (R k) (R k))))).toEquiv.symm h₁
  exact @Equiv.nontrivial _ _ ((forget _).mapIso eTop).toEquiv h₂

/-- **`F ↦ F^a` is not left exact**: it sends the monomorphism of multiplication by `t` on `𝒪_S`
to a morphism of big presheaves of modules that is not a monomorphism, since on the nonzero
sections over the origin it is zero. -/
theorem not_mono_bigPresheafFunctor_map_mulT :
    ¬ Mono ((bigPresheafFunctor _).map (tilde.map (mulT k))) := by
  intro hm
  have := nontrivial_bigPresheaf_obj_origin k
  have hm' := (PresheafOfModules.evaluation _ (op (origin k))).map_mono
    ((bigPresheafFunctor _).map (tilde.map (mulT k)))
  rw [ModuleCat.mono_iff_injective] at hm'
  obtain ⟨s, hs⟩ := exists_ne (0 : (tilde (ModuleCat.of (R k) (R k))).bigPresheaf.obj
    (op (origin k)))
  refine hs (hm' ?_)
  change ((bigPresheafFunctor _).map (tilde.map (mulT k))).app (op (origin k)) s =
    ((bigPresheafFunctor _).map (tilde.map (mulT k))).app (op (origin k)) 0
  rw [bigPresheafFunctor_map_app_origin_eq_zero]
  rfl

end TauCeti.AlgebraicGeometry.BigSheafMulByTExample
