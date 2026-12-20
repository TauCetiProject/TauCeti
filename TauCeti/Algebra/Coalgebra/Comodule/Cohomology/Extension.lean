/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Cohomology.LongExactSequence
public import TauCeti.Algebra.Coalgebra.Comodule.LinearHom
public import TauCeti.Algebra.Coalgebra.Comodule.EnoughInjectives
public import TauCeti.Algebra.Homology.Ext.Basic
import TauCeti.Algebra.Coalgebra.Comodule.CodRestrictOfInjective

/-!
# The cohomology class of an extension of comodules

Let `H` be a commutative Hopf algebra over `R`, flat over `R`, for example the coordinate ring of
an affine group scheme `G`. Let `0 → V → M → W → 0` be a short exact sequence of `H`-comodules, with
`W` finite and projective over `R`. The functor `Hom_R(W, -)` is exact, so the sequence
`0 → Hom_R(W, V) → Hom_R(W, M) → Hom_R(W, W) → 0` of comodules is exact. The image of the identity
of `W` under the connecting map is a class in `H¹(H, Hom_R(W, V))`. This file proves that the
extension splits if and only if this class is zero.

Thus the vanishing of `H¹(G, Hom(W, V))` implies that every extension of `W` by `V` splits. This is
the step that translates conditions on extensions into conditions on rational cohomology, for
example in Donkin's criterion for good filtrations.

## Main definitions

* `TauCeti.ComoduleCat.linearHomFunctor`: the functor `V ↦ Hom_R(W, V)`.
* `TauCeti.Comodule.Cohomology.extensionClass`: the cohomology class of an extension.

## Main results

* `TauCeti.ComoduleCat.shortExact_map_linearHomFunctor`: the functor `Hom_R(W, -)` is exact.
* `TauCeti.Comodule.Cohomology.extensionClass_eq_zero_iff`: an extension splits if and only if its
  class is zero.
* `TauCeti.Comodule.Cohomology.nonempty_splitting_of_isZero_cohomology`: every extension of `W` by
  `V` splits if `H¹(H, Hom_R(W, V)) = 0`.
* `TauCeti.Comodule.Cohomology.exists_comp_eq_of_isZero_cohomology`: in this case morphisms out of
  `W` lift along every surjection with kernel `V`.
* `TauCeti.Comodule.Cohomology.subsingleton_ext_one_of_isZero_cohomology`: in this case
  `Ext¹(W, V) = 0` in the category of comodules.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., I.4.2, I.4.4 and II.4.16.
-/

public section

open CategoryTheory Limits
open scoped TensorProduct

universe u v w x

namespace TauCeti

attribute [local instance] Comodule.linearHom

namespace ComoduleCat

variable {R : Type u} [CommRing R] {H : Type v} [CommRing H] [HopfAlgebra R H]

/-- The functor `V ↦ Hom_R(W, V)` on comodules over a commutative Hopf algebra, for a comodule `W`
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
theorem linearHomFunctor_map_apply {V V' : ComoduleCat.{u, v, x} R H} (f : V ⟶ V')
    (q : W →ₗ[R] V) : (linearHomFunctor W).map f q = f.toLinearMap ∘ₗ q :=
  Comodule.Hom.linearHomPostcomp_apply (M := W) f q

private theorem linearHomFunctor_map_apply_apply {V V' : ComoduleCat.{u, v, x} R H} (f : V ⟶ V')
    (q : W →ₗ[R] V) (w : W) : (show W →ₗ[R] V' from (linearHomFunctor W).map f q) w = f (q w) :=
  LinearMap.congr_fun (linearHomFunctor_map_apply W f q) w

instance : (linearHomFunctor.{u, v, w, x} W).Additive where
  map_add {V V' f g} := by
    apply Comodule.Hom.ext
    intro q
    refine LinearMap.ext fun w ↦ (linearHomFunctor_map_apply_apply W (f + g) q w).trans ?_
    exact (congrArg₂ (· + ·) (linearHomFunctor_map_apply_apply W f q w)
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
  · refine LinearMap.ext fun w ↦ hf ?_
    exact (linearHomFunctor_map_apply_apply W S.f q w).symm.trans
      ((LinearMap.congr_fun (f := show W →ₗ[R] S.X₂ from (linearHomFunctor W).map S.f q) hq w).trans
        (linearHomFunctor_map_apply_apply W S.f q' w))

end ComoduleCat

namespace Comodule.Cohomology

variable {R : Type u} [CommRing R] {H : Type v} [CommRing H] [HopfAlgebra R H] [Module.Flat R H]
variable {S : ShortComplex (ComoduleCat.{u, v, max v w} R H)} (hS : S.ShortExact)
variable [Module.Finite R S.X₃] [Module.Projective R S.X₃]

omit [Module.Flat R H] in
/-- The identity of `W`, as an invariant vector of `Hom_R(W, W)`. -/
noncomputable def fixedId (W : ComoduleCat.{u, v, max v w} R H) [Module.Finite R W]
    [Module.Projective R W] : fixedSubcomodule R H ((ComoduleCat.linearHomFunctor W).obj W) :=
  (fixedLinearHomEquiv (R := R) (H := H) (M := W) (N := W)).symm (Hom.id R H W)

omit [Module.Flat R H] in
/-- The invariant vector `fixedId W` is the identity map of `W`. -/
@[simp]
theorem coe_fixedId (W : ComoduleCat.{u, v, max v w} R H) [Module.Finite R W]
    [Module.Projective R W] : (fixedId W).val = (LinearMap.id : W →ₗ[R] W) :=
  (fixedLinearHomEquiv_symm_coe (Hom.id R H W)).trans (Hom.id_toLinearMap ..)

/-- The **cohomology class of an extension** `0 → V → M → W → 0` of comodules, with `W` finite and
projective over the base. It is the image of the identity of `W` under the connecting map
`Hom_R(W, W)ᴴ → H¹(H, Hom_R(W, V))`. -/
noncomputable def extensionClass :
    cohomology.{u, v, max v w} R H ((ComoduleCat.linearHomFunctor S.X₃).obj S.X₁) 1 :=
  (δ (ComoduleCat.shortExact_map_linearHomFunctor S.X₃ hS) 0 1 rfl).hom
    ((cohomologyZeroIso R H ((ComoduleCat.linearHomFunctor S.X₃).obj S.X₃)).inv.hom
      (fixedId S.X₃))

/-- **An extension of comodules splits if and only if its cohomology class is zero.** -/
theorem extensionClass_eq_zero_iff : extensionClass hS = 0 ↔ Nonempty S.Splitting := by
  refine (δ_zero_eq_zero_iff (ComoduleCat.shortExact_map_linearHomFunctor S.X₃ hS)
    (fixedId S.X₃)).trans ⟨fun ⟨y, hy⟩ ↦ ?_, fun ⟨s⟩ ↦ ?_⟩
  · -- An invariant linear map `W → M` over the identity is an equivariant section.
    let s : S.X₃ ⟶ S.X₂ := fixedLinearHomEquiv (R := R) (H := H) (M := S.X₃) (N := S.X₂) y
    refine ⟨ShortComplex.Splitting.ofExactOfSection S hS.exact s (Comodule.Hom.ext fun w ↦ ?_)
      hS.mono_f⟩
    have h : S.g.toLinearMap ∘ₗ (show S.X₃ →ₗ[R] S.X₂ from y.val) = LinearMap.id :=
      (ComoduleCat.linearHomFunctor_map_apply S.X₃ S.g y.val).symm.trans
        ((Hom.fixedMap_apply (S.map (ComoduleCat.linearHomFunctor S.X₃)).g y).symm.trans
          ((congrArg Subtype.val hy).trans (coe_fixedId S.X₃)))
    have hs : s.toLinearMap = y.val := fixedLinearHomEquiv_toLinearMap y
    exact (congrArg S.g (LinearMap.congr_fun hs w)).trans (LinearMap.congr_fun h w)
  · have h : S.g.toLinearMap ∘ₗ s.s.toLinearMap = LinearMap.id :=
      LinearMap.ext fun w ↦ congrArg (fun g : S.X₃ ⟶ S.X₃ ↦ g w) s.s_g
    refine ⟨(fixedLinearHomEquiv (R := R) (H := H) (M := S.X₃) (N := S.X₂)).symm s.s,
      Subtype.ext ?_⟩
    refine (Hom.fixedMap_apply (S.map (ComoduleCat.linearHomFunctor S.X₃)).g _).trans ?_
    refine (congrArg ((ComoduleCat.linearHomFunctor S.X₃).map S.g)
      (fixedLinearHomEquiv_symm_coe s.s)).trans ?_
    exact (ComoduleCat.linearHomFunctor_map_apply S.X₃ S.g s.s.toLinearMap).trans
      (h.trans (coe_fixedId S.X₃).symm)

include hS in
/-- If `H¹(H, Hom_R(W, V)) = 0`, then every extension of `W` by `V` splits. -/
theorem nonempty_splitting_of_isZero_cohomology
    (h : IsZero (cohomology.{u, v, max v w} R H
      ((ComoduleCat.linearHomFunctor S.X₃).obj S.X₁) 1)) : Nonempty S.Splitting :=
  (extensionClass_eq_zero_iff hS).mp
    ((ModuleCat.isZero_iff_subsingleton.mp h).elim _ _)

omit [Module.Finite R S.X₃] [Module.Projective R S.X₃] in
include hS in
/-- If `H¹(H, Hom_R(W, V)) = 0` and `0 → V → M → N → 0` is exact, then every morphism `W → N` lifts
to a morphism `W → M`. -/
theorem exists_comp_eq_of_isZero_cohomology (W : ComoduleCat.{u, v, max v w} R H)
    [Module.Finite R W] [Module.Projective R W]
    (h : IsZero (cohomology.{u, v, max v w} R H ((ComoduleCat.linearHomFunctor W).obj S.X₁) 1))
    (c : W ⟶ S.X₃) : ∃ b : W ⟶ S.X₂, b ≫ S.g = c := by
  let z : fixedSubcomodule R H ((ComoduleCat.linearHomFunctor W).obj S.X₃) :=
    (fixedLinearHomEquiv (R := R) (H := H) (M := W) (N := S.X₃)).symm c
  obtain ⟨y, hy⟩ := (δ_zero_eq_zero_iff (ComoduleCat.shortExact_map_linearHomFunctor W hS) z).mp
    ((ModuleCat.isZero_iff_subsingleton.mp h).elim _ _)
  let b : W ⟶ S.X₂ := fixedLinearHomEquiv (R := R) (H := H) (M := W) (N := S.X₂) y
  have hb : b.toLinearMap = y.val := fixedLinearHomEquiv_toLinearMap y
  have hg : S.g.toLinearMap ∘ₗ (show W →ₗ[R] S.X₂ from y.val) = c.toLinearMap :=
    (ComoduleCat.linearHomFunctor_map_apply W S.g y.val).symm.trans
      ((Hom.fixedMap_apply (S.map (ComoduleCat.linearHomFunctor W)).g y).symm.trans
        ((congrArg Subtype.val hy).trans (fixedLinearHomEquiv_symm_coe c)))
  exact ⟨b, Comodule.Hom.ext fun w ↦
    (congrArg S.g (LinearMap.congr_fun hb w)).trans (LinearMap.congr_fun hg w)⟩

open Abelian in
/-- **If `H¹(H, Hom_R(W, V)) = 0`, then `Ext¹(W, V) = 0`** in the category of comodules. -/
theorem subsingleton_ext_one_of_isZero_cohomology (V W : ComoduleCat.{u, v, max u v w} R H)
    [Module.Finite R W] [Module.Projective R W] [HasExt.{x} (ComoduleCat.{u, v, max u v w} R H)]
    (h : IsZero (cohomology.{u, v, max u v w} R H ((ComoduleCat.linearHomFunctor W).obj V) 1)) :
    Subsingleton (Ext.{x} W V 1) := by
  refine subsingleton_of_forall_eq 0 fun α ↦ ?_
  -- Embed `V` into an injective comodule `I`. Then `α` comes from a morphism `W → I / V`.
  have hT := injectiveCokernelSequence_shortExact V
  have : Injective (injectiveCokernelSequence V).X₂ :=
    inferInstanceAs (Injective (Injective.under V))
  obtain ⟨c, hc⟩ := Ext.covariant_sequence_exact₁ W hT α (Ext.eq_zero_of_injective _) (zero_add 1)
  obtain ⟨c, rfl⟩ := Ext.homEquiv₀.symm.surjective c
  obtain ⟨b, hb⟩ := exists_comp_eq_of_isZero_cohomology.{u, v, max u w} hT W h c
  rw [← hc]
  exact (hT.mk₀_comp_extClass_eq_zero_iff c).mpr ⟨b, hb⟩

end Comodule.Cohomology

end TauCeti
