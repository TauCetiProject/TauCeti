/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Big.Sheaf.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.RightExact
public import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic

/-!
# Example: `F ↦ F^a` is not left exact; right exactness of `t·` at the origin

On `S = Spec k[t]`, multiplication by `t` on `𝒪_S = k[t]~` is a monomorphism of quasi-coherent
modules, since `t` is a nonzerodivisor of `k[t]`. Its image under `F ↦ F^a`
(`AlgebraicGeometry.Scheme.bigPresheafFunctor`), evaluated at the origin `h : Spec k ⟶ S`
(`t ↦ 0`), is the pullback `h^* (t·)`. Since pullback along `Spec` of a ring map is base change
(`AlgebraicGeometry.tildeFunctorCompPullbackIso`), this is `k ⊗_{k[t]} (t·)`, which is zero as
`t` acts on `k` as `0`. The source `Γ(Spec k, h^* 𝒪_S) ≅ k ⊗_{k[t]} k[t] ≅ k` is nonzero, so
`(t·)^a` is not injective at the origin: the functor `F ↦ F^a` is not left exact. An exact
sequence `0 → F' → F → F''` stays exact after applying `F ↦ F^a` when `F''` is flat; here
`F'' = (k[t]/(t))~` is not flat.

Right exactness survives. The sequence `𝒪_S --t--> 𝒪_S ⟶ (k[t]/(t))~ ⟶ 0` is exact, so is its
pullback to the origin (`AlgebraicGeometry.Scheme.Modules.exact_map_pullback`). As the first map
of the pulled-back sequence is zero, the second is a monomorphism, hence an isomorphism. On the
sections over the origin the sequence is therefore `k → k → k → 0`, with maps zero and an
isomorphism.

## Main declarations

* `TauCeti.AlgebraicGeometry.BigSheafMulByTExample.mono_tilde_map_mulT`: multiplication by `t`
  on `𝒪_S` is a monomorphism.
* `TauCeti.AlgebraicGeometry.BigSheafMulByTExample.bigPresheafFunctor_map_app_origin_eq_zero`:
  its image under `F ↦ F^a` vanishes on sections over the origin.
* `TauCeti.AlgebraicGeometry.BigSheafMulByTExample.nontrivial_bigPresheaf_obj_origin`: those
  sections, `Γ(Spec k, h^* 𝒪_S) ≅ k`, are nonzero.
* `TauCeti.AlgebraicGeometry.BigSheafMulByTExample.not_mono_bigPresheafFunctor_map_mulT`: so the
  image of multiplication by `t` under `F ↦ F^a` is not a monomorphism.
* `TauCeti.AlgebraicGeometry.BigSheafMulByTExample.isIso_bigPresheafFunctor_map_app_origin_quotT`:
  the image of the quotient map `𝒪_S ⟶ (k[t]/(t))~` under `F ↦ F^a` is an isomorphism on the
  sections over the origin.
* `exact_bigPresheafFunctor_map_app_origin_mulTComplex` (in the same namespace): on the sections
  over the origin, the image of `𝒪_S --t--> 𝒪_S ⟶ (k[t]/(t))~` is the exact sequence `k → k → k`
  with maps zero and an isomorphism.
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
theorem extendScalars_map_mulT_eq_zero :
    (ModuleCat.extendScalars (evalZero k).hom).map (mulT k) = 0 := by
  ext x
  let M := (ModuleCat.restrictScalars (evalZero k).hom).obj (ModuleCat.of k k)
  let one : M := (1 : k)
  -- `ModuleCat.ExtendScalars.hom_ext` states the goal at `(1 : k) ⊗ₜ x`, whose `1` is not
  -- syntactically an element of `M`, so `ModuleCat.ExtendScalars.map_tmul` does not rewrite it;
  -- restate the goal in `M ⊗[k[t]] k[t]`.
  change one ⊗ₜ[R k] ((X : R k) * x) = (0 : TensorProduct (R k) M (R k))
  have h : (X : R k) • one = 0 := by
    rw [ModuleCat.restrictScalars.smul_def, CommRingCat.hom_ofHom, Polynomial.coe_evalRingHom,
      Polynomial.eval_X]
    exact zero_smul k _
  rw [← smul_eq_mul, ← TensorProduct.smul_tmul, h, TensorProduct.zero_tmul]

/-- **The pullback of multiplication by `t` to the origin is zero**: under
`tildeFunctorCompPullbackIso` it is the sheaf associated with the base change
`k ⊗_{k[t]} (t·) = 0`. -/
theorem pullback_map_tilde_map_mulT_eq_zero :
    (Modules.pullback (Spec.map (evalZero k))).map (tilde.map (mulT k)) = 0 := by
  have h := (tildeFunctorCompPullbackIso (evalZero k)).hom.naturality (mulT k)
  have h0 : tilde.map ((ModuleCat.extendScalars (evalZero k).hom).map (mulT k)) = 0 := by
    rw [extendScalars_map_mulT_eq_zero, tilde.map_zero]
  refine (cancel_mono ((tildeFunctorCompPullbackIso (evalZero k)).hom.app _)).1 (h.trans ?_)
  exact (congrArg (_ ≫ ·) h0).trans (Limits.comp_zero.trans Limits.zero_comp.symm)

/-- **`(t·)^a` vanishes at the origin.** The map of `F ↦ F^a` applied to multiplication by `t` on
`𝒪_S` is zero on the sections `Γ(Spec k, h^* 𝒪_S)` over the origin `h`. -/
theorem bigPresheafFunctor_map_app_origin_eq_zero :
    ((bigPresheafFunctor _).map (tilde.map (mulT k))).app (op (origin k)) = 0 := by
  ext s
  exact (bigPresheafFunctor_map_app_apply _ (origin k) s).trans
    congr($(pullback_map_tilde_map_mulT_eq_zero k).app ⊤ s)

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
  have : Mono (((bigPresheafFunctor _).map (tilde.map (mulT k))).app (op (origin k))) :=
    (PresheafOfModules.evaluation _ (op (origin k))).map_mono
      ((bigPresheafFunctor _).map (tilde.map (mulT k)))
  have hz := (IsZero.iff_id_eq_zero _).2 ((cancel_mono
    (((bigPresheafFunctor _).map (tilde.map (mulT k))).app (op (origin k)))).1
    (by rw [bigPresheafFunctor_map_app_origin_eq_zero, Limits.comp_zero, Limits.zero_comp]))
  have := nontrivial_bigPresheaf_obj_origin k
  exact not_subsingleton ((tilde (ModuleCat.of (R k) (R k))).bigPresheaf.obj (op (origin k)))
    (ModuleCat.isZero_iff_subsingleton.1 hz)

/-! ### Right exactness at the origin -/

-- Run instance search over an abstract ring before specializing to `k[t]`.
local instance : (tilde.functor (R k)).Additive := by
  have h (A : CommRingCat.{u}) : (tilde.functor A).Additive := inferInstance
  exact h _

local instance : (tilde.functor (R k)).PreservesEpimorphisms := by
  have h (A : CommRingCat.{u}) : (tilde.functor A).PreservesEpimorphisms := inferInstance
  exact h _

local instance : PreservesFiniteColimits (tilde.functor (R k)) := by
  have h (A : CommRingCat.{u}) : PreservesFiniteColimits (tilde.functor A) := inferInstance
  exact h _

/-- The quotient map `k[t] ⟶ k[t]/(t)`. -/
noncomputable abbrev quotT :
    ModuleCat.of (R k) (R k) ⟶ ModuleCat.of (R k) ((R k) ⧸ Ideal.span {(X : R k)}) :=
  ModuleCat.ofHom (Submodule.mkQ _)

/-- The sequence `k[t] --t--> k[t] ⟶ k[t]/(t)` of `k[t]`-modules. -/
noncomputable abbrev mulTComplex : ShortComplex (ModuleCat.{u} (R k)) :=
  ShortComplex.mk (mulT k) (quotT k) (by
    ext
    exact (Submodule.Quotient.mk_eq_zero _).2
      (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)))

/-- The sequence `k[t] --t--> k[t] ⟶ k[t]/(t)` is exact. -/
theorem exact_mulTComplex : (mulTComplex k).Exact := by
  rw [ShortComplex.moduleCat_exact_iff_ker_sub_range]
  intro x hx
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 ((Submodule.Quotient.mk_eq_zero _).1 hx)
  exact ⟨y, mul_comm _ _⟩

/-- The quotient map `k[t] ⟶ k[t]/(t)` is an epimorphism. -/
instance epi_quotT : Epi (quotT k) :=
  (ModuleCat.epi_iff_surjective _).2 (Submodule.mkQ_surjective _)

/-- The quotient map `𝒪_S ⟶ (k[t]/(t))~` is an epimorphism. -/
instance epi_tilde_map_quotT : Epi (tilde.map (quotT k)) :=
  (tilde.functor (R k)).map_epi (quotT k)

/-- The sequence `𝒪_S --t--> 𝒪_S ⟶ (k[t]/(t))~` is exact, as `M ↦ M~` is right exact. -/
theorem exact_map_tilde_mulTComplex : ((mulTComplex k).map (tilde.functor (R k))).Exact :=
  (exact_mulTComplex k).map_of_epi_of_preservesCokernel _ inferInstance inferInstance

/-- **The pullback of the quotient map to the origin is an isomorphism.** Pullback to the origin
keeps `𝒪_S --t--> 𝒪_S ⟶ (k[t]/(t))~ ⟶ 0` right exact, and its first map becomes zero
(`pullback_map_tilde_map_mulT_eq_zero`), so its second map is a monomorphism as well as an
epimorphism. -/
theorem isIso_pullback_map_tilde_map_quotT :
    IsIso ((Modules.pullback (Spec.map (evalZero k))).map (tilde.map (quotT k))) := by
  have : Epi ((mulTComplex k).map (tilde.functor (R k))).g := (tilde.functor (R k)).map_epi _
  have hK := Scheme.Modules.exact_map_pullback (Spec.map (evalZero k))
    (exact_map_tilde_mulTComplex k)
  have : Mono ((Modules.pullback (Spec.map (evalZero k))).map (tilde.map (quotT k))) :=
    hK.mono_g (pullback_map_tilde_map_mulT_eq_zero k)
  exact isIso_of_mono_of_epi _

/-- **`(k[t] ⟶ k[t]/(t))^a` is an isomorphism at the origin.** The map of `F ↦ F^a` applied to
the quotient map `𝒪_S ⟶ (k[t]/(t))~` is bijective on the sections over the origin `h`. -/
instance isIso_bigPresheafFunctor_map_app_origin_quotT :
    IsIso (((bigPresheafFunctor _).map (tilde.map (quotT k))).app (op (origin k))) := by
  have := isIso_pullback_map_tilde_map_quotT k
  rw [ConcreteCategory.isIso_iff_bijective,
    show ⇑(((bigPresheafFunctor _).map (tilde.map (quotT k))).app (op (origin k))) =
      ⇑(((Modules.pullback (Spec.map (evalZero k))).map (tilde.map (quotT k))).app ⊤) from
      funext (bigPresheafFunctor_map_app_apply _ (origin k))]
  exact ConcreteCategory.bijective_of_isIso _

/-- The sections of `((k[t]/(t))~)^a` over the origin are nonzero: they are isomorphic to those of
`𝒪_S^a`, which are `k`. -/
theorem nontrivial_bigPresheaf_obj_origin_quotient :
    Nontrivial ((tilde (ModuleCat.of (R k) ((R k) ⧸ Ideal.span {(X : R k)}))).bigPresheaf.obj
      (op (origin k))) :=
  @Equiv.nontrivial _ _ ((forget _).mapIso
    (asIso (((bigPresheafFunctor _).map (tilde.map (quotT k))).app (op (origin k))))).toEquiv.symm
    (nontrivial_bigPresheaf_obj_origin k)

/-- **The image of `𝒪_S --t--> 𝒪_S ⟶ (k[t]/(t))~` is exact at the origin**: on the sections
over the origin, the image of `𝒪_S --t--> 𝒪_S ⟶ (k[t]/(t))~ ⟶ 0` under `F ↦ F^a` is the exact
sequence `k → k → k → 0` whose first map is zero (`bigPresheafFunctor_map_app_origin_eq_zero`)
and whose second map is an isomorphism (`isIso_bigPresheafFunctor_map_app_origin_quotT`). -/
theorem exact_bigPresheafFunctor_map_app_origin_mulTComplex :
    (ShortComplex.mk (((bigPresheafFunctor _).map (tilde.map (mulT k))).app (op (origin k)))
      (((bigPresheafFunctor _).map (tilde.map (quotT k))).app (op (origin k)))
      (by rw [bigPresheafFunctor_map_app_origin_eq_zero, Limits.zero_comp])).Exact :=
  (ShortComplex.exact_iff_mono _ (bigPresheafFunctor_map_app_origin_eq_zero k)).2 inferInstance

end TauCeti.AlgebraicGeometry.BigSheafMulByTExample
