/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.LinearHom.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Abelian
import TauCeti.Algebra.Coalgebra.Comodule.CodRestrictOfInjective

/-!
# The linear Hom functor on comodules

For a finite projective comodule `W` over the base ring, postcomposition makes `Hom(W, -)`
an additive functor. It preserves short exact sequences over a flat Hopf algebra.

## Main definitions

* `TauCeti.ComoduleCat.linearHomFunctor` acts on morphisms by postcomposition.
* `TauCeti.Comodule.Cohomology.fixedId` is the identity as an invariant linear map.

## Main results

* `TauCeti.ComoduleCat.shortExact_map_linearHomFunctor` proves exactness.
-/

public section

open CategoryTheory Limits
open scoped TensorProduct

universe u v w x

namespace TauCeti

attribute [local instance] Comodule.linearHom

namespace ComoduleCat

variable {R : Type u} [CommRing R] {H : Type v} [Semiring H] [HopfAlgebra R H]

/-- The functor `V ↦ Hom_R(W, V)` on comodules over a Hopf algebra, for a comodule `W`
that is finite and projective over the base. -/
-- Expose the carrier, because the statements below speak about linear maps `W → V`.
@[expose, implicit_reducible]
noncomputable def linearHomFunctor (W : ComoduleCat.{u, v, w} R H) [Module.Finite R W]
    [Module.Projective R W] : ComoduleCat.{u, v, x} R H ⥤ ComoduleCat.{u, v, max w x} R H where
  obj V := of R H (W →ₗ[R] V)
  map f := ofHom (R := R) (C := H) (Comodule.Hom.linearHomPostcomp (M := W) f)
  map_id _ := Comodule.Hom.linearHomPostcomp_id
  map_comp f g := Comodule.Hom.linearHomPostcomp_comp f g

variable (W : ComoduleCat.{u, v, w} R H) [Module.Finite R W] [Module.Projective R W]

/-- The functor `V ↦ Hom_R(W, V)` acts by postcomposition. -/
@[simp]
theorem linearHomFunctor_map_apply {V V' : ComoduleCat.{u, v, x} R H} (f : V ⟶ V')
    (q : W →ₗ[R] V) :
    (hom R H ((linearHomFunctor W).map f)) q = f.toLinearMap ∘ₗ q :=
  Comodule.Hom.linearHomPostcomp_apply (M := W) f q

/-- Evaluation of postcomposition on a vector. -/
-- The carrier of the image object is the module of linear maps, so we ascribe its type.
-- The preceding simp lemma and LinearMap.comp_apply already simplify this expression.
theorem linearHomFunctor_map_apply_apply {V V' : ComoduleCat.{u, v, x} R H} (f : V ⟶ V')
    (q : W →ₗ[R] V) (w : W) :
    (show W →ₗ[R] V' from hom R H ((linearHomFunctor W).map f) q) w = f (q w) :=
  LinearMap.congr_fun (linearHomFunctor_map_apply W f q) w

instance : (linearHomFunctor.{u, v, w, x} W).Additive where
  map_add {V V' f g} := by
    apply Comodule.Hom.ext
    intro q
    apply LinearMap.ext
    intro w
    exact (linearHomFunctor_map_apply_apply W (f + g) q w).trans
      (congrArg₂ (· + ·) (linearHomFunctor_map_apply_apply W f q w)
        (linearHomFunctor_map_apply_apply W g q w)).symm

/-- The functor `V ↦ Hom_R(W, V)` is exact if `W` is finite and projective over the base. -/
theorem shortExact_map_linearHomFunctor [Module.Flat R H]
    {S : ShortComplex (ComoduleCat.{u, v, x} R H)} (hS : S.ShortExact) :
    (S.map (linearHomFunctor W)).ShortExact := by
  have hf := hS.comoduleCat_injective_f
  have hfg := S.comoduleCat_exact_iff_function_exact.mp hS.exact
  refine shortComplex_shortExact _ (fun q ↦ ⟨fun hq ↦ ?_, ?_⟩) (fun q q' hq ↦ ?_)
    (Comodule.Hom.linearHomPostcomp_surjective (M := W) S.g hS.comoduleCat_surjective_g)
  · -- A linear map killed by `g` factors through the injective map `f`.
    -- The carrier annotation lets Lean elaborate evaluation of a linear map.
    let q₂ : W →ₗ[R] S.X₂ := q
    have hq' (w : W) : q₂ w ∈ LinearMap.range S.f.toLinearMap :=
      (hfg _).mp ((linearHomFunctor_map_apply_apply W S.g q₂ w).symm.trans
        (LinearMap.congr_fun (f := show W →ₗ[R] S.X₃ from (linearHomFunctor W).map S.g q₂) hq w))
    refine ⟨LinearMap.codRestrictOfInjective q₂ S.f.toLinearMap hf hq', LinearMap.ext fun w ↦ ?_⟩
    exact (linearHomFunctor_map_apply_apply W S.f _ w).trans
      (LinearMap.codRestrictOfInjective_comp_apply ..)
  · rintro ⟨q₁, rfl⟩
    refine LinearMap.ext fun w ↦ (linearHomFunctor_map_apply_apply W S.g _ w).trans ?_
    exact (congrArg S.g (linearHomFunctor_map_apply_apply W S.f q₁ w)).trans ((hfg _).mpr ⟨_, rfl⟩)
  · -- The type annotation below identifies the image object with a module of maps.
    refine LinearMap.ext fun w ↦ hf ?_
    exact (linearHomFunctor_map_apply_apply W S.f q w).symm.trans
      ((LinearMap.congr_fun (f := show W →ₗ[R] S.X₂ from (linearHomFunctor W).map S.f q) hq w).trans
        (linearHomFunctor_map_apply_apply W S.f q' w))

end ComoduleCat

namespace Comodule.Cohomology

variable {R : Type u} [CommRing R] {H : Type v} [CommRing H] [HopfAlgebra R H]

/-- The identity of `W`, as an invariant vector of `Hom_R(W, W)`. -/
noncomputable def fixedId (W : ComoduleCat.{u, v, max v w} R H) [Module.Finite R W]
    [Module.Projective R W] : fixedSubcomodule R H ((ComoduleCat.linearHomFunctor W).obj W) :=
  (fixedLinearHomEquiv (R := R) (H := H) (M := W) (N := W)).symm (Hom.id R H W)

/-- The invariant identity corresponds to the identity comodule morphism. -/
theorem fixedId_def (W : ComoduleCat.{u, v, max v w} R H) [Module.Finite R W]
    [Module.Projective R W] : fixedId W =
      (fixedLinearHomEquiv (R := R) (H := H) (M := W) (N := W)).symm (𝟙 W) := (rfl)

/-- The invariant vector `fixedId W` is the identity map of `W`. -/
@[simp]
theorem coe_fixedId (W : ComoduleCat.{u, v, max v w} R H) [Module.Finite R W]
    [Module.Projective R W] : (fixedId W).val = (LinearMap.id : W →ₗ[R] W) :=
  (fixedLinearHomEquiv_symm_coe (Hom.id R H W)).trans (Hom.id_toLinearMap ..)

end Comodule.Cohomology

end TauCeti
